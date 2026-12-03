---- MODULE WorkerRestart ----
\* Stage 3b: worker crash, restart and recovery (Sec. 4.5) under the auditor

EXTENDS Integers, Sequences, FiniteSets

\* Constants
Workers == {"w1", "w2"}
Vals    == {1, 2}       \* values a write can store (0 = initial value)
MaxOps  == 2            \* max log entries per worker
MaxCrashes == 1         \* max crashes per worker (keeps the model finite)
Victims == {"w2"}       \* workers that can crash and be rolled back

\* How a restarted worker recovers its vector clock:
\* "log":  from its latest committed log entry, fetched from N-f servers (Sec. 4.5)
\* "disk": from the copy saved with its store (attacker can roll back)
\* "both": the larger of the two, entry by entry
RecoverFrom == "both"

\* Helpers
Max(a, b)   == IF a >= b THEN a ELSE b
MaxOf(S)    == CHOOSE x \in S : \A y \in S : x >= y
VCLeq(a, b) == \A u \in Workers : a[u] <= b[u]
VCMax(a, b) == [u \in Workers |-> Max(a[u], b[u])]
Tick(c, w)  == [c EXCEPT ![w] = @ + 1]
Zero        == [u \in Workers |-> 0]

\* State
VARIABLES
    logs,      \* logs[w] = w's committed log entries (what the auditor sees)
    vc,        \* vc[w] = w's vector clock, in TEE memory
    store,     \* store[w] = w's disk: [val, vc, ci] (attacker can roll back)
    hist,      \* hist[w] = disk states w has had (attacker restores one)
    up,        \* up[w] = w is running
    crashes,   \* crashes[w] = how many times w has crashed
    net,       \* write entries shared with other workers
    attacked   \* ghost: the attacker restored an older disk

vars == <<logs, vc, store, hist, up, crashes, net, attacked>>

\* A log entry: read or write, author, value, vector clock
Entry(t, w, v, c) == [type |-> t, src |-> w, val |-> v, vc |-> c]

\* Disk contents: value of key x, vc saved with it, persisted commit index
Disk(v, c, i) == [val |-> v, vc |-> c, ci |-> i]

Init ==
    /\ logs     = [w \in Workers |-> << >>]
    /\ vc       = [w \in Workers |-> Zero]
    /\ store    = [w \in Workers |-> Disk(0, Zero, 0)]
    /\ hist     = [w \in Workers |-> {Disk(0, Zero, 0)}]
    /\ up       = [w \in Workers |-> TRUE]
    /\ crashes  = [w \in Workers |-> 0]
    /\ net      = {}
    /\ attacked = FALSE

\* Write a new disk state for w and remember it
SetDisk(w, d) ==
    /\ store' = [store EXCEPT ![w] = d]
    /\ hist'  = [hist  EXCEPT ![w] = @ \cup {d}]

\* Worker actions (only while running)

\* w writes v, logs it and shares it; max is the commutative merge
Write(w, v) ==
    LET c == Tick(vc[w], w)
        e == Entry("W", w, v, c)
    IN  /\ up[w]
        /\ Len(logs[w]) < MaxOps
        /\ logs' = [logs EXCEPT ![w] = Append(@, e)]
        /\ vc'   = [vc   EXCEPT ![w] = c]
        /\ SetDisk(w, Disk(Max(store[w].val, v), c, store[w].ci))
        /\ net'  = net \cup {e}
        /\ UNCHANGED <<up, crashes, attacked>>

\* w reads key x from its store and logs the value it saw
Read(w) ==
    LET c == Tick(vc[w], w)
    IN  /\ up[w]
        /\ Len(logs[w]) < MaxOps
        /\ logs' = [logs EXCEPT ![w] = Append(@, Entry("R", w, store[w].val, c))]
        /\ vc'   = [vc   EXCEPT ![w] = c]
        /\ UNCHANGED <<store, hist, up, crashes, net, attacked>>

\* w applies another worker's write, in causal order. The update is only
\* logged where it originated (Sec. 4.5), so w saves its new vc with the store
Receive(w) ==
    \E e \in net :
        LET c == [vc[w] EXCEPT ![e.src] = e.vc[e.src]] IN
        /\ up[w]
        /\ e.src # w
        /\ e.vc[e.src] = vc[w][e.src] + 1
        /\ \A u \in Workers \ {e.src} : e.vc[u] <= vc[w][u]
        /\ vc' = [vc EXCEPT ![w] = c]
        /\ SetDisk(w, Disk(Max(store[w].val, e.val), c, store[w].ci))
        /\ UNCHANGED <<logs, up, crashes, net, attacked>>

\* w periodically persists its commit index (Sec. 4.2)
Persist(w) ==
    /\ up[w]
    /\ store[w].ci # Len(logs[w])
    /\ SetDisk(w, [store[w] EXCEPT !.ci = Len(logs[w])])
    /\ UNCHANGED <<logs, vc, up, crashes, net, attacked>>

\* w crashes and loses its TEE memory
CrashWorker(w) ==
    /\ up[w]
    /\ crashes[w] < MaxCrashes
    /\ up'      = [up      EXCEPT ![w] = FALSE]
    /\ vc'      = [vc      EXCEPT ![w] = Zero]
    /\ crashes' = [crashes EXCEPT ![w] = @ + 1]
    /\ UNCHANGED <<logs, store, hist, net, attacked>>

\* The vector clock in w's latest committed log entry
LoggedVC(w) == IF Len(logs[w]) = 0 THEN Zero ELSE logs[w][Len(logs[w])].vc

\* The vector clock w recovers on restart
RecoveredVC(w) ==
    CASE RecoverFrom = "log"  -> LoggedVC(w)
      [] RecoverFrom = "disk" -> store[w].vc
      [] RecoverFrom = "both" -> VCMax(LoggedVC(w), store[w].vc)

\* Sec. 4.5: w restarts, recovers its vector clock, then replays its own
\* logged writes from the persisted ci onwards into its store
RestartWorker(w) ==
    LET later  == {i \in (store[w].ci + 1)..Len(logs[w]) : logs[w][i].type = "W"}
        newVal == MaxOf({store[w].val} \cup {logs[w][i].val : i \in later})
        c      == RecoveredVC(w)
    IN  /\ ~up[w]
        /\ up' = [up EXCEPT ![w] = TRUE]
        /\ vc' = [vc EXCEPT ![w] = c]
        /\ SetDisk(w, Disk(newVal, VCMax(c, store[w].vc), store[w].ci))
        /\ UNCHANGED <<logs, crashes, net, attacked>>

\* Attacker

\* While w is down, the provider restores an older version of w's disk
RollbackWorker(w) ==
    \E d \in hist[w] :
        /\ ~up[w]
        /\ d # store[w]
        /\ store'    = [store EXCEPT ![w] = d]
        /\ attacked' = TRUE
        /\ UNCHANGED <<logs, vc, hist, up, crashes, net>>

\* Auditor

AllEntries == UNION {{logs[w][i] : i \in 1..Len(logs[w])} : w \in Workers}
Writes     == {e \in AllEntries : e.type = "W"}

\* The largest value written in the causal history described by vector clock c
ValueAt(c) == MaxOf({0} \cup {x.val : x \in {y \in Writes : y.vc[y.src] <= c[y.src]}})

\* Invariant 2 for consecutive entries i-1 and i of worker w
VCGrows(w, i) == i = 1 \/ VCLeq(logs[w][i-1].vc, logs[w][i].vc)

\* The auditor's two checks on entry i of worker w
Flagged(w, i) ==
    \/ logs[w][i].type = "R" /\ logs[w][i].val # ValueAt(logs[w][i].vc)
    \/ ~VCGrows(w, i)

\* The auditor flags some entry in the logs
Detected == \E w \in Workers : \E i \in 1..Len(logs[w]) : Flagged(w, i)

\* Spec
Next ==
    \/ \E w \in Workers, v \in Vals : Write(w, v)
    \/ \E w \in Workers : Read(w) \/ Receive(w) \/ Persist(w)
    \/ \E w \in Victims : CrashWorker(w) \/ RestartWorker(w) \/ RollbackWorker(w)

Spec == Init /\ [][Next]_vars

\* Properties

\* Read i of w returned less than the writes w had already committed to
\* having seen (the causal history of its previous log entry)
Stale(w, i) ==
    /\ logs[w][i].type = "R"
    /\ i > 1
    /\ logs[w][i].val < ValueAt(logs[w][i-1].vc)

\* A restarted worker never reuses a sequence number, so its log never forks
NoSeqReuse ==
    \A w \in Workers : \A i \in 2..Len(logs[w]) :
        logs[w][i].vc[w] = logs[w][i-1].vc[w] + 1

\* Invariant 2: each worker's vector clock only grows along its log,
\* even across crashes, restarts and rollbacks
VCMonotonic ==
    \A w \in Workers : \A i \in 1..Len(logs[w]) : VCGrows(w, i)

\* Invariant 3: with no attack, every read matches the replayed state,
\* even across honest crashes and restarts
ReadsMatchWithoutAttack ==
    ~attacked => \A w \in Workers : \A i \in 1..Len(logs[w]) :
        logs[w][i].type = "R" => logs[w][i].val = ValueAt(logs[w][i].vc)

\* Soundness: the auditor never flags without a real attack
Soundness == Detected => attacked

\* Completeness: a read that "un-sees" writes the worker had already
\* committed to seeing is always flagged
Completeness ==
    \A w \in Workers : \A i \in 1..Len(logs[w]) : Stale(w, i) => Flagged(w, i)

====
