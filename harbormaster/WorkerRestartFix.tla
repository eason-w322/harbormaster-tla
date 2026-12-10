---- MODULE WorkerRestartFix ----
\* Stage 3b (fix): worker restart (Sec. 4.5) with the fix from the authors:
\*  (1) on receive, the worker updates its vector clock and KV store
\*      atomically, so the vector clock is persisted with the store;
\*  (2) on restart, its vector clock is the max of that local vector clock
\*      and the vector clock from N-f storage servers.
\* There is no attacker: every crash is honest, so the auditor must never flag.
\* Expected result: all invariants hold. Compare with WorkerRestartBug.tla.

EXTENDS Integers, Sequences, FiniteSets

\* Constants
Workers    == {"w1", "w2"}
Vals       == {1, 2}    \* values a write can store (0 = initial value)
MaxOps     == 2         \* max log entries per worker (keeps the model finite)
MaxCrashes == 1         \* max crashes per worker (keeps the model finite)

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
    net       \* committed writes shared with other workers (Sec. 4.2, 5.1)

vars == <<logs, vc, val, lvc, ci, up, crashes, net>>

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
        /\ UNCHANGED <<lvc, ci, up, crashes>>

\* Sec. 4.1, footnote 1: w reads key x from its persistent store and logs it
Read(w) ==
    LET c == Tick(vc[w], w)
    IN  /\ up[w]
        /\ Len(logs[w]) < MaxOps
        /\ logs' = [logs EXCEPT ![w] = Append(@, Entry("R", w, val[w], c))]
        /\ vc'   = [vc   EXCEPT ![w] = c]
        /\ UNCHANGED <<val, lvc, ci, up, crashes, net>>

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
        /\ UNCHANGED <<logs, ci, up, crashes, net>>

\* Sec. 4.2 step 3: w periodically persists its commit index
Persist(w) ==
    /\ up[w]
    /\ ci[w] # Len(logs[w])
    /\ ci' = [ci EXCEPT ![w] = Len(logs[w])]
    /\ UNCHANGED <<logs, vc, val, lvc, up, crashes, net>>

\* Sec. 2: workers may crash at any point; TEE memory (vc) is lost,
\* the persistent store (val, ci) survives
CrashWorker(w) ==
    /\ up[w]
    /\ crashes[w] < MaxCrashes
    /\ up'      = [up      EXCEPT ![w] = FALSE]
    /\ vc'      = [vc      EXCEPT ![w] = Zero]
    /\ crashes' = [crashes EXCEPT ![w] = @ + 1]
    /\ UNCHANGED <<logs, val, lvc, ci, net>>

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
        /\ UNCHANGED <<logs, lvc, ci, crashes, net>>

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
    \/ \E w \in Workers : CrashWorker(w) \/ RestartWorker(w)

Spec == Init /\ [][Next]_vars

\* Properties (there is no attacker in this model)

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

====
