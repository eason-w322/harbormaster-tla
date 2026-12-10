# HarborMaster in TLA+

Formal models of the rollback-detection protocol from

> Shubham Mishra, Alexander Thomas, Nurzhan Abdrassilov, Kaiyuan Chen, Natacha Crooks, John Kubiatowicz.
> **HarborMaster: Rollback Detection for Trusted Distributed Computing.** PVLDB 19(9): 2126–2139, 2026.

The protocol is specified in pure TLA+ and checked exhaustively with the TLC model checker. The model is built in stages. Each stage is a separate, self-contained spec with its own checked result. The goal is to check whether the paper's claims hold, not to make the models pass.

---

## TL;DR

| Stage | Spec | What it models | Result |
|---|---|---|---|
| 1 | `RDCommit.tla` | Logging and RD-Commit on f+1 votes (§4.2) | ✅ Holds (227 states) |
| 1b | `RDCommitFaults.tla` | + message loss, crashes, restarts | ✅ Holds (3,081,312 states) |
| 2a | `Rollback.tla` | + storage-server rollback attacks and detection (§3.3, §4.3) | ✅ Holds with at most f simultaneous failures (93,512 states) |
| 3 | `Auditor.tla` | Vector clocks, causal delivery, `max` merge, auditor replay (§4.4) | ✅ Holds (4,233,775 states) |
| 3b | `WorkerRestartBug.tla` | Worker restart (§4.5) **exactly as the paper describes it** | ❌ **`ReadsMatch` violated in 6 steps** |
| 3b | `WorkerRestartFix.tla` | §4.5 plus the authors' two-part fix | ✅ Holds (202,500 states) |
| 3b | `WorkerRestartFixAttack.tla` | The fix, plus an attacker who rolls back a crashed worker's store | ✅ No false alarms, and exposed rollbacks are detected (2,245,967 states) |

### Main finding: a gap in the worker-restart protocol (§4.5)

A worker applies updates received from other workers to its key-value store and its vector clock, but only its **own** operations are written to its log. §4.5 recovers a restarted worker's state from the log. After an honest crash and restart, the recovered vector clock can therefore be **behind** the store.

A later read then returns a value that looks too new for its clock. The auditor sees a causality violation and reports a **rollback that never happened** (a false alarm, which violates the auditor's no-false-positive property, Invariant 3).

Shortest trace TLC found (two workers `w1`, `w2`):

1. `w1` writes value 1.
2. `w2` receives that update. Its store and vector clock advance, but nothing is logged.
3. `w2` crashes.
4. `w2` restarts. It recovers its vector clock from its latest log entry, which predates the update it received.
5. `w2` reads. The read returns 1, but its logged clock says it has not seen `w1`'s write. `ReadsMatch` fails.

The authors (Shubham Mishra) confirmed the issue and proposed a two-part fix:

1. Whenever a worker receives an update, its local vector clock and KV store are updated **atomically**.
2. On restart, the worker asks N−f storage servers for the vector clock and takes the **max** of its local clock and the ones it receives.

`WorkerRestartFix.tla` models this fix and TLC finds no violation. In earlier experiments (not saved as files), each half of the fix was necessary:

- Without the atomic update, the false alarm returns (6 steps).
- Without the storage-server clock, a restarted worker can reuse a sequence number (`NoSeqReuse` violated, 5 steps).

### The fix still detects real rollbacks

`WorkerRestartFixAttack.tla` adds an attacker who, while a worker is down, replaces its persistent store (`val`, `lvc`) with an older state it really held. It checks two properties:

- **Soundness**: the auditor flags something only if an attack happened (no false alarms).
- **Completeness**: if a worker later returns a value older than one it already gave a client (or wrote itself), the auditor flags it.

Both hold. The check is not vacuous: each weakened version below fails.

- Weaken the auditor to check only `VCMonotonic`: Completeness fails in 6 steps.
- Remove the storage-server clock from restart: sequence numbers are reused (4 steps).
- Restart with the clock from the log only (the original bug): Soundness fails in 5 steps.

**One case the auditor cannot see, and it is arguably fine.** If a worker receives an update, crashes, and is rolled back before it logs *anything* that reflects that update, the update disappears silently. Its later log is still a legal causal history, because no log entry or client answer ever showed the update. The first version of the Completeness check flagged this, so I narrowed the property to rollbacks of state the worker had already exposed. This narrowing is my modeling choice. It is worth asking the authors whether the paper intends to cover that case.

### Retracted: an earlier claim about Stage 2a

An earlier version of this README claimed that the guarantee fails under the paper's crash assumption. **That was a modeling error and is retracted.** The assumption is at most f storage servers failed *at the same time*, and a recovered server cannot vote again until reconfiguration. `Rollback.tla` now encodes exactly that (`Failed` set, see the `Crash` action), and the spec passes. With f+1 simultaneous failures it breaks, as expected.

---

## Background

HarborMaster protects applications running in Trusted Execution Environments (TEEs). A TEE protects **memory** but not **disk**, so a malicious cloud provider can replace a node's persistent state with a stale copy: a **rollback attack**.

HarborMaster's defense:

1. Before every read or write to persistent state, a **worker** creates a hash-chained log entry and sends it to **N = 2f + 1 storage servers**.
2. Each server stores the entry only if it directly extends its chain, then replies with a **vote**.
3. After **f + 1 votes**, the entry is **RD-Committed** (Rollback-Detectable Committed), and only then is the operation performed.
4. Each server remembers its latest entry in **TEE memory**. If its disk is missing an entry that memory says exists, it reports a rollback.
5. An **auditor** replays the workers' logs and checks causal consistency to detect rollbacks of worker state (§4.4).

The paper's key distinction (§3.4):

- **Retrievable**: an entry's contents can still be read from some server.
- **Provable**: some non-crashed server can still prove the entry existed.

**Definition 1.** An entry is RD-Committed when it and all entries before it are provable. The goal is that a committed entry can never disappear **without a trace**.

---

## What each stage checks

| Spec | Properties checked | Break test (the check can fail) |
|---|---|---|
| `RDCommit` | `TypeOK`, `Provable` (committed implies provable) | Commit on `>= F` votes: `Provable` fails in 4 steps |
| `RDCommitFaults` | + `ProvableByLiveServer` | F+1 servers down: fails in 7 steps |
| `Rollback` | `TypeOK`, `Soundness` (detected implies an attack happened), `NoSilentLoss` | Commit on F votes: `NoSilentLoss` fails. F+1 simultaneous failures: fails in 9 steps. Detect without the memory guard: `Soundness` fails |
| `Auditor` | `VCMonotonic`, `ReadsMatchWithoutAttack`, `AuditorReconstructsHonest`, `Soundness`, `Completeness` | Non-causal delivery, a non-commutative merge, or replaying only own writes each cause a false alarm |
| `WorkerRestartBug` | `NoSeqReuse`, `VCMonotonic`, `ReadsMatch` | The spec itself is the counterexample: `ReadsMatch` fails |
| `WorkerRestartFix` | same as above | Removing either half of the fix breaks it (see above) |
| `WorkerRestartFixAttack` | `NoSeqReuse`, `Soundness`, `Completeness` | See "The fix still detects real rollbacks" |

Every spec was also run with a deliberately weakened rule to confirm the properties can fail. A property that cannot fail would prove nothing.

---

## What this does NOT cover

Please read these before relying on the results.

- **Small configurations.** N = 3 servers, f = 1; two workers and one key in `Auditor` and `WorkerRestart*`; a few operations (`MaxOps = 2`) and at most one worker crash. TLC checks these exhaustively, but nothing is proven for larger systems.
- **Safety only.** No liveness is checked, for example "a rollback is eventually detected".
- **Hash chain abstracted** as consecutive sequence numbers. Hash collisions and forged chains are out of scope.
- **`Rollback.tla` assumption of mine.** A server votes only if `disk = mem`. A disk is modeled as a single number, so it cannot have holes. This is not stated in the paper.
- **`Auditor.tla`**: workers' vector clocks are never rolled back there, so `VCMonotonic` is vacuous in that spec. Worker restart is handled in `WorkerRestart*`.
- **Attacker in `WorkerRestartFixAttack`** can roll back only the worker's own persistent store, once per worker, to a state it really held. It cannot roll back the log on the storage servers (that is Stage 2a), forge states, or attack twice.
- **Completeness is defined by me.** "Stale" means a read returns a value older than one the worker already returned or wrote. The paper states no formal completeness property for worker rollback.
- **Reconfiguration** and **quorum recovery** after server failures are not modeled.
- Modeling choices are mine. Where the paper is ambiguous I chose one reading and noted it in the spec's comments.

---

## Repository layout

```
harbormaster-tla/
├── harbormaster/
│   ├── RDCommit.tla / .cfg           Stage 1:  logging + RD-Commit
│   ├── RDCommitFaults.tla / .cfg     Stage 1b: + message loss, crashes, restarts
│   ├── Rollback.tla / .cfg           Stage 2a: + storage rollback attacks and detection
│   ├── Auditor.tla / .cfg            Stage 3:  vector clocks, causal delivery, auditor
│   ├── WorkerRestartBug.tla / .cfg   Stage 3b: §4.5 as written (violates ReadsMatch)
│   ├── WorkerRestartFix.tla / .cfg   Stage 3b: §4.5 with the authors' fix (holds)
│   ├── WorkerRestartFixAttack.tla / .cfg  Stage 3b: the fix plus a store-rollback attacker
│   └── NOTES.md                      Working notes
├── learning/
│   └── wire/
│       └── WireTransfer.tla / .cfg   Warm-up: the learntla.com bank-transfer race
└── README.md
```

---

## Reproduce everything with one command

```
./run_all.sh                      # every spec
./run_all.sh Rollback Auditor     # only the ones you name
```

The script finds `tla2tools.jar` automatically (repo root, your home folder, or the VS Code TLA+ extension). If it can't, run `TLA_JAR=/path/to/tla2tools.jar ./run_all.sh`. It runs each spec with its `.cfg`, compares the result to the expected one, prints a table, and exits non-zero if anything differs. `WorkerRestartBug` is expected to **fail** with `ReadsMatch` violated, so that counts as a match.

Timing on a 2-core machine: about 3 minutes for all specs (`Auditor` ~105 s, `WorkerRestartFixAttack` ~40 s, `RDCommitFaults` ~40 s). It is faster on more cores.

The stages are checked separately. There is no single model of the whole system, because merging them would make the state space too large for TLC and would make failures hard to read. The script does not run the weakened "break test" variants, since those are not saved as files yet.

---

## Running a single check

Install the TLA+ extension for VS Code, or download `tla2tools.jar` from the TLA+ releases page. From the `harbormaster/` folder:

```
java -cp tla2tools.jar tlc2.TLC -workers auto -config WorkerRestartBug.cfg WorkerRestartBug.tla
```

Use the `.cfg` that matches each spec (for example `WorkerRestartBug.cfg`). In VS Code, run **TLA+: Check model with TLC** on the open spec. Add `-workers 1` when you want the shortest counterexample, because parallel runs do not always return the shortest.

- `WorkerRestartBug` is **expected to fail** with `ReadsMatch` violated. That is the finding.
- All other specs are expected to finish with "No error has been found".

---

## Next steps

- Save the weakened variants (the break tests above) as separate specs.
- Ask the authors about the unexposed-rollback case.
- Check liveness of detection.
