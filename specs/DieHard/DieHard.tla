---------------------------- MODULE DieHard ----------------------------
(************************************************************************)
(* Die Hard Water Jugs                                                  *)
(*                                                                      *)
(* Two jugs: one holds 3 gallons ("small"), one holds 5 gallons         *)
(* ("big").  You can fill, empty, or pour between them.  Goal: get      *)
(* exactly 4 gallons in the big jug.                                    *)
(*                                                                      *)
(* We do NOT write an algorithm to solve this.  Instead we describe     *)
(* all legal moves and ask TLC to check the "invariant" that big /= 4. *)
(* TLC will find a counterexample — a sequence of moves that reaches    *)
(* big = 4.  The counterexample IS the solution.                        *)
(*                                                                      *)
(* Concepts introduced:                                                 *)
(*   - Multiple variables interacting in a single action                *)
(*   - More complex guards involving two variables                      *)
(*   - Using invariant violation as a goal (TLC as puzzle solver)       *)
(*   - Reading a TLC counterexample trace                               *)
(************************************************************************)

EXTENDS Naturals, FiniteSets

VARIABLES small, big
vars == <<small, big>>

SmallCap == 3
BigCap   == 5

TypeOK ==
    /\ small \in 0..SmallCap
    /\ big   \in 0..BigCap

Init ==
    /\ small = 0
    /\ big   = 0

(************************************************************************)
(* FillSmall: fill the small jug to the top.                            *)
(************************************************************************)
FillSmall ==
    /\ small' = SmallCap
    /\ UNCHANGED big

(************************************************************************)
(* FillBig: fill the big jug to the top.                                *)
(************************************************************************)
FillBig ==
    /\ big' = BigCap
    /\ UNCHANGED small

(************************************************************************)
(* EmptySmall: pour out the small jug.                                  *)
(************************************************************************)
EmptySmall ==
    /\ small' = 0
    /\ UNCHANGED big

(************************************************************************)
(* EmptyBig: pour out the big jug.                                      *)
(************************************************************************)
EmptyBig ==
    /\ big' = 0
    /\ UNCHANGED small

(************************************************************************)
(* SmallToBig: pour the small jug into the big jug.                     *)
(* Stop when the small jug is empty OR the big jug is full.             *)
(************************************************************************)
SmallToBig ==
    LET amount == IF small + big <= BigCap
                  THEN small                  \* all of small fits
                  ELSE BigCap - big           \* only fill big to top
    IN  /\ small' = small - amount
        /\ big'   = big + amount

(************************************************************************)
(* BigToSmall: pour the big jug into the small jug.                     *)
(* Stop when the big jug is empty OR the small jug is full.             *)
(************************************************************************)
BigToSmall ==
    LET amount == IF big + small <= SmallCap
                  THEN big                    \* all of big fits
                  ELSE SmallCap - small       \* only fill small to top
    IN  /\ small' = small + amount
        /\ big'   = big - amount

Next ==
    \/ FillSmall
    \/ FillBig
    \/ EmptySmall
    \/ EmptyBig
    \/ SmallToBig
    \/ BigToSmall

Spec == Init /\ [][Next]_vars

(************************************************************************)
(* "Invariant" — we EXPECT this to be violated.  The counterexample     *)
(* trace TLC produces is the solution to the puzzle.                    *)
(************************************************************************)
NotSolved == big /= 4

=======================================================================
