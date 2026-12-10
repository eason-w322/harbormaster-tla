---- MODULE WorkerRestartFixAttack ----
\* Stage 3b (fix + attacker): the restart protocol of WorkerRestartFix.tla, plus
\* an attacker who rolls back a crashed worker's persistent store (val, lvc)
\* to an older state it really held (Sec. 2 threat model; Sec. 4.4).
\* Question: with the authors' fix, does the auditor still catch real
\* rollbacks (Completeness), and still raise no false alarm (Soundness)?
\* Everything else is identical to WorkerRestartFix.tla.
\* Expected: Soundness holds. Completeness is what we are testing: a
\* counterexample would mean the fix lets a real rollback go unnoticed.

EXTENDS Integers, Sequences, FiniteSets

\* Constants
Workers    == {"w1", "w2"}
Vals       == {1, 2}    \* values a write can store (0 = initial value)
MaxOps     == 2         \* max log entries per worker (keeps the model finite)
MaxCrashes == 1         \* max crashes per worker (keeps the model finite)
MaxAttacks == 1         \* max rollback attacks per worker (0 = no attacker)

\* Helpers
Max(a, b)   == IF a >= b THEN a ELSE b
MaxOf(S)    == CHOOSE x \in S : \A y \in S : x >= y
VCLeq(a, b) == \A u \in Workers : a[u] <= b[u]
Tick(c, w)  == [c EXCEPT ![w] = @ + 1]
VCMax(a, b) == [u \in Workers |-> Max(a[u], b[u])]
Zero        == [u \in Workers |-> 0]

\* State
VARIABLES
    logs,     \* logs[w] = w's committed log entries
    vc,       \* vc[w] = w's vector clock, in TEE memory (Alg. 1)
    val,      \* val[w] = value of key x in w's persistent store (Sec. 2, 4)
    lvc,      \* lvc[w] = vector clock persisted with the store (fix 1)
    ci,       \* ci[w] = commit index w last persisted to disk (Sec. 4.2)
    up,       \* up[w] = w is running
    crashes,  \* crashes[w] = how many times w has crashed
    net,      \* committed writes shared with other workers (Sec. 4.2, 5.1)
    \* Ghost variables: record what an honest run would hold; the protocol never reads them
    hval,     \* hval[w] = value of x in w's store had it never been attacked
    hist,     \* hist[w] = (val, lvc) states w's store has really held
    attacks,  \* attacks[w] = rollback attacks on w so far
    seen,     \* seen[w] = largest value w has returned to a client or written itself
    stale     \* TRUE once w reads a value older than one it already exposed

vars == <<logs, vc, val, lvc, ci, up, crashes, net, hval, hist, attacks, seen, stale>>

\* A log entry: read or write, author, value, vector clock (Sec. 4.1)
Entry(t, w, v, c) == [type |-> t, src |-> w, val |-> v, vc |-> c]

Init ==
    /\ logs    = [w \in Workers |-> << >>]
    /\ vc      = [w \in Workers |-> Zero]
    /\ val     = [w \in Workers |-> 0]
    /\ lvc     = [w \in Workers |-> Zero]
    /\ ci      = [w \in Workers |-> 0]
    /\ up      = [w \in Workers |-> TRUE]
    /\ crashes = [w \in Workers |-> 0]
    /\ net     = {}
    /\ hval    = [w \in Workers |-> 0]
    /\ hist    = [w \in Workers |-> {[val |-> 0, lvc |-> Zero]}]
    /\ attacks = [w \in Workers |-> 0]
    /\ seen    = [w \in Workers |-> 0]
    /\ stale   = FALSE

\* Worker actions (only while running)

\* Sec. 4.2 step 0: w increments its own vc entry, logs the write, applies it
\* with the commutative merge (max, Fig. 4), and shares it (Sec. 4.2 step 3)
Write(w, v) ==
    LET c == Tick(vc[w], w)
        e == Entry("W", w, v, c)
    IN  /\ up[w]
        /\ Len(logs[w]) < MaxOps
        /\ logs' = [logs EXCEPT ![w] = Append(@, e)]
        /\ vc'   = [vc   EXCEPT ![w] = c]
        /\ val'  = [val  EXCEPT ![w] = Max(@, v)]
        /\ net'  = net \cup {e}
        /\ hval' = [hval EXCEPT ![w] = Max(@, v)]
        /\ hist' = [hist EXCEPT ![w] = @ \cup {[val |-> Max(val[w], v), lvc |-> lvc[w]]}]
        /\ seen' = [seen EXCEPT ![w] = Max(@, v)]
        /\ UNCHANGED <<lvc, ci, up, crashes, attacks, stale>>

\* Sec. 4.1, footnote 1: w reads key x from its persistent store and logs it
Read(w) ==
    LET c == Tick(vc[w], w)
    IN  /\ up[w]
        /\ Len(logs[w]) < MaxOps
        /\ logs' = [logs EXCEPT ![w] = Append(@, Entry("R", w, val[w], c))]
        /\ vc'   = [vc   EXCEPT ![w] = c]
        /\ stale' = (stale \/ val[w] < seen[w])
        /\ seen'  = [seen EXCEPT ![w] = Max(@, val[w])]
        /\ UNCHANGED <<val, lvc, ci, up, crashes, net, hval, hist, attacks>>

\* Sec. 4.2 step 3: "On receiving a state update from another worker, a
\* worker updates its own vc accordingly." Updates arrive in causal order
\* (Sec. 5.1) and are merged into the store (Sec. 5.3). They are logged only
\* where they originated (Sec. 4.5), so receiving adds nothing to w's log.
\* Fix 1: the vector clock and the store are updated in one atomic step.
Receive(w) ==
    \E e \in net :
        LET c == [vc[w] EXCEPT ![e.src] = e.vc[e.src]] IN
        /\ up[w]
        /\ e.src # w
        /\ e.vc[e.src] = vc[w][e.src] + 1
        /\ \A u \in Workers \ {e.src} : e.vc[u] <= vc[w][u]
        /\ vc'  = [vc  EXCEPT ![w] = c]
        /\ val' = [val EXCEPT ![w] = Max(@, e.val)]
        /\ lvc' = [lvc EXCEPT ![w] = c]
        /\ hval' = [hval EXCEPT ![w] = Max(@, e.val)]
        /\ hist' = [hist EXCEPT ![w] = @ \cup {[val |-> Max(val[w], e.val), lvc |-> c]}]
        /\ UNCHANGED <<logs, ci, up, crashes, net, attacks, seen, stale>>

\* Sec. 4.2 step 3: w periodically persists its commit index
Persist(w) ==
    /\ up[w]
    /\ ci[w] # Len(logs[w])
    /\ ci' = [ci EXCEPT ![w] = Len(logs[w])]
    /\ UNCHANGED <<logs, vc, val, lvc, up, crashes, net, hval, hist, attacks, seen, stale>>

\* Sec. 2: workers may crash at any point; TEE memory (vc) is lost,
\* the persistent store (val, ci) survives
CrashWorker(w) ==
    /\ up[w]
    /\ crashes[w] < MaxCrashes
    /\ up'      = [up      EXCEPT ![w] = FALSE]
    /\ vc'      = [vc      EXCEPT ![w] = Zero]
    /\ crashes' = [crashes EXCEPT ![w] = @ + 1]
    /\ UNCHANGED <<logs, val, lvc, ci, net, hval, hist, attacks, seen, stale>>

\* Sec. 4.5: "the worker requests N-f storage servers to return the latest
\* log entry they have seen from it. It then takes the one with the largest
\* sequence number." With every entry committed, that is w's last log entry.
LatestEntryVC(w) == IF Len(logs[w]) = 0 THEN Zero ELSE logs[w][Len(logs[w])].vc

\* Sec. 4.5: w restarts, then "retrieves and replays the log entries from
\* [ci] onwards." Fix 2: its vector clock is the max of the local one and
\* the one from N-f storage servers.
RestartWorker(w) ==
    LET later == {i \in (ci[w] + 1)..Len(logs[w]) : logs[w][i].type = "W"}
    IN  /\ ~up[w]
        /\ up'  = [up  EXCEPT ![w] = TRUE]
        /\ vc'  = [vc  EXCEPT ![w] = VCMax(lvc[w], LatestEntryVC(w))]
        /\ val' = [val EXCEPT ![w] = MaxOf({@} \cup {logs[w][i].val : i \in later})]
        /\ UNCHANGED <<logs, lvc, ci, crashes, net, hval, hist, attacks, seen, stale>>

\* Attacker (Sec. 2): while w is down, the cloud provider replaces w's
\* persistent store with an older state it really held. The log lives on the
\* storage servers (protected by Sec. 4.2), so it cannot be rolled back here;
\* server rollbacks are covered in Rollback.tla.
RollbackStore(w) ==
    /\ ~up[w]
    /\ attacks[w] < MaxAttacks
    /\ \E p \in hist[w] :
          /\ p # [val |-> val[w], lvc |-> lvc[w]]
          /\ val' = [val EXCEPT ![w] = p.val]
          /\ lvc' = [lvc EXCEPT ![w] = p.lvc]
    /\ attacks' = [attacks EXCEPT ![w] = @ + 1]
    /\ UNCHANGED <<logs, vc, ci, up, crashes, net, hval, hist, seen, stale>>

\* Auditor (Sec. 4.4)

AllEntries == UNION {{logs[w][i] : i \in 1..Len(logs[w])} : w \in Workers}
Writes     == {e \in AllEntries : e.type = "W"}

\* State recreation: replay every write in the causal history named by vector
\* clock c; max commutes, so any causal order gives this value
ValueAt(c) == MaxOf({0} \cup {x.val : x \in {y \in Writes : y.vc[y.src] <= c[y.src]}})

\* Spec
Next ==
    \/ \E w \in Workers, v \in Vals : Write(w, v)
    \/ \E w \in Workers : Read(w) \/ Receive(w) \/ Persist(w)
    \/ \E w \in Workers : CrashWorker(w) \/ RestartWorker(w) \/ RollbackStore(w)

Spec == Init /\ [][Next]_vars

\* Properties

\* Sec. 4.5: a restarted worker resumes at the right sequence number,
\* so its log never forks
NoSeqReuse ==
    \A w \in Workers : \A i \in 2..Len(logs[w]) :
        logs[w][i].vc[w] = logs[w][i-1].vc[w] + 1

\* Invariant 2 (Sec. 4.4): "Under no rollback attack, all workers' state
\* evolve monotonically"
VCMonotonic ==
    \A w \in Workers : \A i \in 2..Len(logs[w]) :
        VCLeq(logs[w][i-1].vc, logs[w][i].vc)

\* Invariant 3 (Sec. 4.4): "Under no rollback attack, for a read log entry
\* ... and for re-created state S_A for the causal history referred to by
\* vc, S_A[key] = value"
ReadsMatch ==
    \A w \in Workers : \A i \in 1..Len(logs[w]) :
        logs[w][i].type = "R" => logs[w][i].val = ValueAt(logs[w][i].vc)

\* The auditor flags a rollback when Invariant 2 or 3 is violated (Sec. 4.4)
Detected == ~VCMonotonic \/ ~ReadsMatch

Attacked == \E w \in Workers : attacks[w] > 0

\* Soundness (no false alarm): the auditor flags only when an attack happened
Soundness == Detected => Attacked

\* Completeness: once w returns a value older than one it already gave a
\* client (or wrote itself), the auditor flags it. Rolling back an update
\* that w received but never exposed is not counted: nothing observable
\* regressed, and w's later log is a legal causal history.
Completeness == stale => Detected

====
