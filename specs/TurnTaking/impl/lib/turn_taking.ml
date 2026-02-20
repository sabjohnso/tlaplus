(* Two-Process Turn-Taking — implementation derived from TurnTaking.tla *)

type proc = int
type phase = Idle | Waiting | Cs

(* TLA+: VARIABLES pc, turn
   pc is [Procs -> {"idle","waiting","cs"}], turn is in Procs *)
type state = { pc : phase array; turn : proc }

(* Accessors *)
let pc s i = s.pc.(i)
let turn s = s.turn

(* Helper: copy pc array with one entry changed.
   TLA+: [pc EXCEPT ![i] = v] *)
let with_pc s i v =
  let a = Array.copy s.pc in
  a.(i) <- v;
  { s with pc = a }

(* TLA+: Init == pc = [i \in Procs |-> "idle"] /\ turn = 0 *)
let init = { pc = [| Idle; Idle |]; turn = 0 }

(* TLA+: Request(i) == pc[i] = "idle"
                     /\ pc' = [pc EXCEPT ![i] = "waiting"]
                     /\ UNCHANGED turn *)
let request s i =
  if s.pc.(i) = Idle then Some (with_pc s i Waiting)
  else None

(* TLA+: Enter(i) == pc[i] = "waiting" /\ turn = i
                   /\ pc' = [pc EXCEPT ![i] = "cs"]
                   /\ UNCHANGED turn *)
let enter s i =
  if s.pc.(i) = Waiting && s.turn = i then Some (with_pc s i Cs)
  else None

(* TLA+: Exit(i) == pc[i] = "cs"
                  /\ pc' = [pc EXCEPT ![i] = "idle"]
                  /\ turn' = 1 - i *)
let exit_cs s i =
  if s.pc.(i) = Cs then Some { (with_pc s i Idle) with turn = 1 - i }
  else None

(* TLA+: PassTurn(i) == pc[i] = "idle" /\ turn = i
                      /\ turn' = 1 - i /\ UNCHANGED pc *)
let pass_turn s i =
  if s.pc.(i) = Idle && s.turn = i then Some { s with turn = 1 - i }
  else None

(* TLA+: TypeOK == pc \in [Procs -> {"idle","waiting","cs"}]
                /\ turn \in Procs *)
let type_ok s =
  Array.length s.pc = 2 &&
  Array.for_all (fun p -> p = Idle || p = Waiting || p = Cs) s.pc &&
  (s.turn = 0 || s.turn = 1)

(* TLA+: MutualExclusion ==
     \A i, j \in Procs : (pc[i] = "cs" /\ pc[j] = "cs") => i = j *)
let mutual_exclusion s =
  not (s.pc.(0) = Cs && s.pc.(1) = Cs)

(* TLA+: TurnHolderInCS ==
     \A i \in Procs : pc[i] = "cs" => turn = i *)
let turn_holder_in_cs s =
  (s.pc.(0) <> Cs || s.turn = 0) &&
  (s.pc.(1) <> Cs || s.turn = 1)
