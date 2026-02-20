----------------------- MODULE BoundedCounter -----------------------
(************************************************************************)
(* Bounded Counter                                                      *)
(*                                                                      *)
(* A counter that starts at 0, increments up to a maximum N, and can    *)
(* be reset to 0 at any time.                                           *)
(*                                                                      *)
(* Concepts introduced:                                                 *)
(*   - CONSTANT and ASSUME for parameterization                         *)
(*   - EXTENDS for importing standard modules (Naturals)                *)
(*   - Multiple actions combined with \/ in Next                        *)
(*   - Guards (preconditions) on actions                                *)
(*   - Richer TypeOK over a numeric range                               *)
(************************************************************************)

EXTENDS Naturals

CONSTANT N
ASSUME NAssumption == N \in Nat \ {0}

VARIABLE count

TypeOK == count \in 0..N

Init == count = 0

(************************************************************************)
(* Increment: increase count by 1, but only when below the maximum.     *)
(************************************************************************)
Increment ==
    /\ count < N
    /\ count' = count + 1

(************************************************************************)
(* Reset: set count back to 0 from any value.                           *)
(************************************************************************)
Reset ==
    /\ count' = 0

Next == Increment \/ Reset

Spec == Init /\ [][Next]_<<count>>

(************************************************************************)
(* SAFETY: The counter never exceeds N.                                 *)
(************************************************************************)
BoundedAbove == count <= N

=======================================================================
