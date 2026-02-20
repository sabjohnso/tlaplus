------------------------ MODULE TurnTaking -------------------------
(************************************************************************)
(* Two-Process Turn-Taking Mutual Exclusion                             *)
(*                                                                      *)
(* Two processes (0 and 1) share a resource.  A "turn" variable says    *)
(* whose turn it is.  A process may enter the critical section only     *)
(* when it is its turn.  On exit it passes the turn to the other.       *)
(*                                                                      *)
(* This is the Token Ring pattern at the smallest scale (N=2).          *)
(*                                                                      *)
(* Concepts introduced:                                                 *)
(*   - Process-indexed state: [Procs -> States]                          *)
(*   - \E i \in S : ... in the Next relation                               *)
(*   - Fairness (WF_vars) for preventing starvation                     *)
(*   - Liveness (~>) — every waiting process eventually enters CS        *)
(*   - Mutual exclusion as a safety property                            *)
(************************************************************************)

EXTENDS Naturals

Procs == {0, 1}

VARIABLES pc, turn
vars == <<pc, turn>>

(************************************************************************)
(* TypeOK: pc maps each process to one of three states; turn is 0 or 1  *)
(************************************************************************)
TypeOK ==
    /\ pc \in [Procs -> {"idle", "waiting", "cs"}]
    /\ turn \in Procs

(************************************************************************)
(* Init: both processes idle, turn starts at 0.                         *)
(************************************************************************)
Init ==
    /\ pc = [i \in Procs |-> "idle"]
    /\ turn = 0

(************************************************************************)
(* Request(i): an idle process declares it wants the CS.                *)
(************************************************************************)
Request(i) ==
    /\ pc[i] = "idle"
    /\ pc' = [pc EXCEPT ![i] = "waiting"]
    /\ UNCHANGED turn

(************************************************************************)
(* Enter(i): a waiting process whose turn it is enters the CS.          *)
(************************************************************************)
Enter(i) ==
    /\ pc[i] = "waiting"
    /\ turn = i
    /\ pc' = [pc EXCEPT ![i] = "cs"]
    /\ UNCHANGED turn

(************************************************************************)
(* Exit(i): leave the CS and pass the turn to the other process.        *)
(************************************************************************)
Exit(i) ==
    /\ pc[i] = "cs"
    /\ pc' = [pc EXCEPT ![i] = "idle"]
    /\ turn' = 1 - i

(************************************************************************)
(* PassTurn(i): the turn holder is idle, so it forwards the turn.       *)
(* Without this, a process that never requests could starve the other.  *)
(************************************************************************)
PassTurn(i) ==
    /\ pc[i] = "idle"
    /\ turn = i
    /\ turn' = 1 - i
    /\ UNCHANGED pc

(************************************************************************)
(* Next: any process may take any enabled action.                       *)
(************************************************************************)
Next ==
    \E i \in Procs :
        \/ Request(i)
        \/ Enter(i)
        \/ Exit(i)
        \/ PassTurn(i)

(************************************************************************)
(* Fairness: every continuously enabled action eventually fires.        *)
(************************************************************************)
Fairness == \A i \in Procs :
    /\ WF_vars(Enter(i))
    /\ WF_vars(Exit(i))
    /\ WF_vars(PassTurn(i))

Spec == Init /\ [][Next]_vars /\ Fairness

(************************************************************************)
(* SAFETY: At most one process in the critical section.                 *)
(************************************************************************)
MutualExclusion ==
    \A i, j \in Procs : (pc[i] = "cs" /\ pc[j] = "cs") => i = j

(************************************************************************)
(* SAFETY: Only the turn holder can be in the CS.                       *)
(************************************************************************)
TurnHolderInCS ==
    \A i \in Procs : pc[i] = "cs" => turn = i

(************************************************************************)
(* LIVENESS: Every waiting process eventually enters the CS.            *)
(************************************************************************)
Liveness ==
    \A i \in Procs : pc[i] = "waiting" ~> pc[i] = "cs"

=======================================================================
