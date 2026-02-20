(* Die Hard Water Jugs — implementation derived from DieHard.tla *)

(* TLA+: VARIABLES small, big *)
type state = { small : int; big : int }

let small s = s.small
let big s = s.big

(* TLA+: SmallCap == 3, BigCap == 5 *)
let small_cap = 3
let big_cap = 5

(* TLA+: Init == small = 0 /\ big = 0 *)
let init = { small = 0; big = 0 }

(* TLA+: FillSmall == small' = SmallCap /\ UNCHANGED big *)
let fill_small s = { s with small = small_cap }

(* TLA+: FillBig == big' = BigCap /\ UNCHANGED small *)
let fill_big s = { s with big = big_cap }

(* TLA+: EmptySmall == small' = 0 /\ UNCHANGED big *)
let empty_small s = { s with small = 0 }

(* TLA+: EmptyBig == big' = 0 /\ UNCHANGED small *)
let empty_big s = { s with big = 0 }

(* TLA+: SmallToBig ==
     LET amount == IF small + big <= BigCap THEN small ELSE BigCap - big
     IN small' = small - amount /\ big' = big + amount *)
let small_to_big s =
  let amount =
    if s.small + s.big <= big_cap then s.small
    else big_cap - s.big
  in
  { small = s.small - amount; big = s.big + amount }

(* TLA+: BigToSmall ==
     LET amount == IF big + small <= SmallCap THEN big ELSE SmallCap - small
     IN small' = small + amount /\ big' = big - amount *)
let big_to_small s =
  let amount =
    if s.big + s.small <= small_cap then s.big
    else small_cap - s.small
  in
  { small = s.small + amount; big = s.big - amount }

(* TLA+: TypeOK == small \in 0..SmallCap /\ big \in 0..BigCap *)
let type_ok s =
  0 <= s.small && s.small <= small_cap &&
  0 <= s.big   && s.big   <= big_cap

(* TLA+: NotSolved == big /= 4 *)
let not_solved s = s.big <> 4
