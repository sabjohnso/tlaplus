--------------------------- MODULE TokenRing ---------------------------
(**************************************************************************)
(* Token Ring Mutual Exclusion                                            *)
(*                                                                        *)
(* N processes arranged in a ring share a single token. A process may     *)
(* enter the critical section only when it holds the token. When it       *)
(* finishes, it passes the token to the next process in the ring.         *)
(*                                                                        *)
(* Safety:  At most one process is in the critical section at any time.   *)
(* Liveness: Every waiting process eventually enters the critical section.*)
(**************************************************************************)

EXTENDS Naturals, FiniteSets

CONSTANT N
ASSUME NAssumption == N \in Nat \ {0}

Procs == 0 .. N-1

VARIABLES pc, token
vars == <<pc, token>>

(**************************************************************************)
(* Type invariant: constrains every variable to its expected domain.      *)
(**************************************************************************)
TypeOK ==
    /\ pc \in [Procs -> {"idle", "waiting", "cs"}]
    /\ token \in Procs

(**************************************************************************)
(* Initial state: all processes idle, token at process 0.                 *)
(**************************************************************************)
Init ==
    /\ pc = [i \in Procs |-> "idle"]
    /\ token = 0

(**************************************************************************)
(* Request: an idle process declares it wants the critical section.       *)
(**************************************************************************)
Request(i) ==
    /\ pc[i] = "idle"
    /\ pc' = [pc EXCEPT ![i] = "waiting"]
    /\ UNCHANGED token

(**************************************************************************)
(* Enter: a waiting process that holds the token enters critical section. *)
(**************************************************************************)
Enter(i) ==
    /\ pc[i] = "waiting"
    /\ token = i
    /\ pc' = [pc EXCEPT ![i] = "cs"]
    /\ UNCHANGED token

(**************************************************************************)
(* Exit: a process leaves the critical section and passes the token.      *)
(**************************************************************************)
Exit(i) ==
    /\ pc[i] = "cs"
    /\ pc' = [pc EXCEPT ![i] = "idle"]
    /\ token' = (i + 1) % N

(**************************************************************************)
(* PassToken: the token holder is idle, so it forwards the token.         *)
(**************************************************************************)
PassToken(i) ==
    /\ pc[i] = "idle"
    /\ token = i
    /\ token' = (i + 1) % N
    /\ UNCHANGED pc

(**************************************************************************)
(* Next-state relation: any process may take any enabled action.          *)
(**************************************************************************)
Next ==
    \E i \in Procs :
        \/ Request(i)
        \/ Enter(i)
        \/ Exit(i)
        \/ PassToken(i)

(**************************************************************************)
(* Fairness: every continuously enabled action eventually happens.        *)
(* This prevents starvation — the token keeps moving and waiting          *)
(* processes eventually get served.                                       *)
(**************************************************************************)
Fairness == \A i \in Procs :
    /\ WF_vars(Enter(i))
    /\ WF_vars(Exit(i))
    /\ WF_vars(PassToken(i))

Spec == Init /\ [][Next]_vars /\ Fairness

(**************************************************************************)
(* SAFETY: Mutual exclusion — at most one process in critical section.    *)
(**************************************************************************)
MutualExclusion ==
    \A i, j \in Procs : (pc[i] = "cs" /\ pc[j] = "cs") => i = j

(**************************************************************************)
(* SAFETY: Only the token holder can be in the critical section.          *)
(**************************************************************************)
TokenHolderInCS ==
    \A i \in Procs : pc[i] = "cs" => token = i

(**************************************************************************)
(* LIVENESS: Every waiting process eventually enters the critical section.*)
(**************************************************************************)
Liveness ==
    \A i \in Procs : pc[i] = "waiting" ~> pc[i] = "cs"

=========================================================================
