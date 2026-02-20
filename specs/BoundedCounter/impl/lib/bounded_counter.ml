(* Bounded Counter — implementation derived from BoundedCounter.tla *)

(* TLA+: VARIABLE count  (plus CONSTANT N stored alongside) *)
type state = { count : int; n : int }

let count s = s.count
let max s = s.n

(* TLA+: Init == count = 0 *)
let init ~n = { count = 0; n }

(* TLA+: Increment == /\ count < N /\ count' = count + 1 *)
let increment s =
  if s.count < s.n then Some { s with count = s.count + 1 }
  else None

(* TLA+: Reset == count' = 0 *)
let reset s = { s with count = 0 }

(* TLA+: TypeOK == count \in 0..N *)
let type_ok s = 0 <= s.count && s.count <= s.n

(* TLA+: BoundedAbove == count <= N *)
let bounded_above s = s.count <= s.n
