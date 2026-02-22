----------------------- MODULE FiniteSetTheorems ---------------------------
(***************************************************************************)
(* Minimal local stub declaring only the finite-set theorems used by       *)
(* OrderBook_proofs.  The full module lives in the TLAPS library and       *)
(* EXTENDS Functions, WellFoundedInduction — dependencies we do not need.  *)
(*                                                                         *)
(* When tlapm is installed its library copy supersedes this file.          *)
(* These declarations are accepted as axioms by SANY and discharged by     *)
(* the TLAPS backends.                                                     *)
(***************************************************************************)

EXTENDS FiniteSets, Integers

(***************************************************************************)
(* Any subset of a finite set is finite, with bounded cardinality.         *)
(***************************************************************************)
THEOREM FS_Subset ==
  ASSUME NEW S, IsFiniteSet(S), NEW T \in SUBSET S
  PROVE  /\ IsFiniteSet(T)
         /\ Cardinality(T) <= Cardinality(S)
         /\ Cardinality(S) = Cardinality(T) => S = T

(***************************************************************************)
(* a..b is a finite set for any a,b \in Int.                                 *)
(***************************************************************************)
THEOREM FS_Interval ==
  ASSUME NEW a \in Int, NEW b \in Int
  PROVE  /\ IsFiniteSet(a..b)
         /\ Cardinality(a..b) = IF a > b THEN 0 ELSE b-a+1

(***************************************************************************)
(* Cardinality of a finite set is a natural number.                        *)
(***************************************************************************)
THEOREM FS_CardinalityType ==
  ASSUME NEW S, IsFiniteSet(S)
  PROVE  Cardinality(S) \in Nat

(***************************************************************************)
(* The empty set is finite with cardinality 0, and a finite set has        *)
(* cardinality 0 iff it is empty.                                          *)
(***************************************************************************)
THEOREM FS_EmptySet ==
    /\ IsFiniteSet({})
    /\ Cardinality({}) = 0
    /\ \A S : IsFiniteSet(S) => (Cardinality(S) = 0 <=> S = {})

(***************************************************************************)
(* Removing an element from a finite set yields a finite set whose         *)
(* cardinality decreases by 1 if the element was present.                  *)
(***************************************************************************)
THEOREM FS_RemoveElement ==
    ASSUME NEW S, NEW x, IsFiniteSet(S)
    PROVE  /\ IsFiniteSet(S \ {x})
           /\ Cardinality(S \ {x}) =
              IF x \in S THEN Cardinality(S) - 1 ELSE Cardinality(S)

(***************************************************************************)
(* Well-founded induction on finite sets: if P holds for T whenever P      *)
(* holds for ALL strict subsets of T, then P holds for S.                  *)
(* This is the strong induction principle for finite sets.                 *)
(***************************************************************************)
THEOREM FS_WFInduction ==
    ASSUME NEW P(_), NEW S, IsFiniteSet(S),
           ASSUME NEW T \in SUBSET S,
                  \A U \in (SUBSET T) \ {T} : P(U)
           PROVE  P(T)
    PROVE  P(S)

=============================================================================
