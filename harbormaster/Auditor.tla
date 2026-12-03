---- MODULE Auditor ----
\* Stage 3: auditor detects worker rollbacks as causality violations (Sec. 2, 4.4)

EXTENDS Integers, Sequences, FiniteSets

\* Constants
Workers == {"w1", "w2"}
Vals    == {1, 2}       \* values a write can store (0 = initial value)
MaxOps  == 3            \* max log entries per worker

\* Helpers
Max(a, b)      == IF a >= b THEN a ELSE b
MaxOf(S)       == CHOOSE x \in S : \A y \in S : x >= y
VCLeq(a, b)    == \A u \in Workers : a[u] <= b[u]
Tick(c, w)     == [c EXCEPT ![w] = @ + 1]

\* State
VARIABLES
    logs,      \* logs[w] = w's committed log entries, as the auditor sees them
    vc,        \* vc[w] = w's vector clock (Alg. 1)
    val,       \* val[w] = value of key x in w's persistent store
    hist,      \* hist[w] = values w's store has held (attacker can restore one)
    net,       \* write entries shared with other workers
    detected,  \* the auditor has flagged a rollback
    honest,    \* ghost: value w's store would hold with no rollback
    attacked   \* ghost: a rollback changed some worker's state

vars == <<logs, vc, val, hist, net, detected, honest, attacked>>

\* A log entry: type, author, value read or written, vector clock,
\* and a ghost copy of the honest value (only meaningful for reads)
Entry(t, w, v, c, h) == [type |-> t, src |-> w, val |-> v, vc |-> c, honest |-> h]

Init ==
    /\ logs     = [w \in Workers |-> << >>]
    /\ vc       = [w \in Workers |-> [u \in Workers |-> 0]]
    /\ val      = [w \in Workers |-> 0]
    /\ hist     = [w \in Workers |-> {0}]
    /\ net      = {}
    /\ detected = FALSE
    /\ honest   = [w \in Workers |-> 0]
    /\ attacked = FALSE

\* Worker actions

\* w writes v to key x, logs it, and shares it. Values merge with max,
\* a commutative merge, so the app is convergent (Sec. 2, Fig. 4)
Write(w, v) ==
    LET c == Tick(vc[w], w)
        e == Entry("W", w, v, c, 0)
    IN  /\ Len(logs[w]) < MaxOps
        /\ logs'   = [logs   EXCEPT ![w] = Append(@, e)]
        /\ vc'     = [vc     EXCEPT ![w] = c]
        /\ val'    = [val    EXCEPT ![w] = Max(@, v)]
        /\ honest' = [honest EXCEPT ![w] = Max(@, v)]
        /\ hist'   = [hist   EXCEPT ![w] = @ \cup {Max(val[w], v)}]
        /\ net'    = net \cup {e}
        /\ UNCHANGED <<detected, attacked>>

\* w reads key x from its persistent store and logs the value it saw
Read(w) ==
    LET c == Tick(vc[w], w)
    IN  /\ Len(logs[w]) < MaxOps
        /\ logs' = [logs EXCEPT ![w] = Append(@, Entry("R", w, val[w], c, honest[w]))]
        /\ vc'   = [vc   EXCEPT ![w] = c]
        /\ UNCHANGED <<val, hist, net, detected, honest, attacked>>

\* w applies another worker's write, in causal order
Receive(w) ==
    \E e \in net :
        /\ e.src # w
        /\ e.vc[e.src] = vc[w][e.src] + 1
        /\ \A u \in Workers \ {e.src} : e.vc[u] <= vc[w][u]
        /\ vc'     = [vc     EXCEPT ![w][e.src] = e.vc[e.src]]
        /\ val'    = [val    EXCEPT ![w] = Max(@, e.val)]
        /\ honest' = [honest EXCEPT ![w] = Max(@, e.val)]
        /\ hist'   = [hist   EXCEPT ![w] = @ \cup {Max(val[w], e.val)}]
        /\ UNCHANGED <<logs, net, detected, attacked>>

\* Attacker

\* On a restart, the provider restores an older version of w's store.
\* w's vector clock is recovered from its log on the storage servers (Sec. 4.5)
RollbackWorker(w) ==
    \E v \in hist[w] :
        /\ v < val[w]
        /\ val'      = [val EXCEPT ![w] = v]
        /\ attacked' = TRUE
        /\ UNCHANGED <<logs, vc, hist, net, detected, honest>>

\* Auditor

\* Every committed entry from every worker
AllEntries == UNION {{logs[w][i] : i \in 1..Len(logs[w])} : w \in Workers}
Writes     == {e \in AllEntries : e.type = "W"}

\* Replay every write in the causal history of e (any causal order works,
\* since max commutes) and return the value e should have seen
Expected(e) == MaxOf({0} \cup {x.val : x \in {y \in Writes : y.vc[y.src] <= e.vc[y.src]}})

\* Invariant 2 for consecutive entries i-1 and i of worker w
VCGrows(w, i) == i = 1 \/ VCLeq(logs[w][i-1].vc, logs[w][i].vc)

\* Flag a read that does not match the replayed state, or a log whose
\* vector clock goes backwards
Audit ==
    /\ \E w \in Workers, i \in 1..MaxOps :
        /\ i <= Len(logs[w])
        /\ \/ logs[w][i].type = "R" /\ logs[w][i].val # Expected(logs[w][i])
           \/ ~VCGrows(w, i)
    /\ detected' = TRUE
    /\ UNCHANGED <<logs, vc, val, hist, net, honest, attacked>>

\* Spec
Next ==
    \/ \E w \in Workers, v \in Vals : Write(w, v)
    \/ \E w \in Workers : Read(w) \/ Receive(w) \/ RollbackWorker(w)
    \/ Audit

Spec == Init /\ [][Next]_vars

\* Properties

Reads == {e \in AllEntries : e.type = "R"}

\* Invariant 2: each worker's vector clock only grows along its log
VCMonotonic ==
    \A w \in Workers : \A i \in 1..Len(logs[w]) : VCGrows(w, i)

\* Invariant 3: with no rollback, every read matches the replayed state
ReadsMatchWithoutAttack ==
    ~attacked => \A e \in Reads : e.val = Expected(e)

\* Key lemma: replaying the causal history gives exactly the value an
\* unattacked worker would have read
AuditorReconstructsHonest ==
    \A e \in Reads : Expected(e) = e.honest

\* Soundness: the auditor never flags without a real rollback
Soundness == detected => attacked

\* Completeness: every read made stale by a rollback is flagged by the check
Completeness ==
    \A e \in Reads : e.val # e.honest => e.val # Expected(e)

====
