type status = Idle | Waiting | InCS

type state = {
  n : int;
  pc : status array;
  token : int;
}

let n s = s.n

(** TLA+: Init == pc = [i \in Procs |-> "idle"] /\ token = 0 *)
let init n = { n; pc = Array.make n Idle; token = 0 }

let pc s i = s.pc.(i)
let token s = s.token

(** Copy pc array so the original state is not mutated. *)
let with_pc s i status =
  let pc = Array.copy s.pc in
  pc.(i) <- status;
  { s with pc }

(** TLA+: Request(i) == pc[i] = "idle"
                      /\ pc' = [pc EXCEPT ![i] = "waiting"]
                      /\ UNCHANGED token *)
let request s i =
  if s.pc.(i) = Idle then Some (with_pc s i Waiting)
  else None

(** TLA+: Enter(i) == pc[i] = "waiting" /\ token = i
                    /\ pc' = [pc EXCEPT ![i] = "cs"]
                    /\ UNCHANGED token *)
let enter s i =
  if s.pc.(i) = Waiting && s.token = i then Some (with_pc s i InCS)
  else None

(** TLA+: Exit(i) == pc[i] = "cs"
                   /\ pc' = [pc EXCEPT ![i] = "idle"]
                   /\ token' = (i + 1) % N *)
let exit_cs s i =
  if s.pc.(i) = InCS then
    Some { (with_pc s i Idle) with token = (i + 1) mod s.n }
  else None

(** TLA+: PassToken(i) == pc[i] = "idle" /\ token = i
                        /\ token' = (i + 1) % N
                        /\ UNCHANGED pc *)
let pass_token s i =
  if s.pc.(i) = Idle && s.token = i then
    Some { s with token = (i + 1) mod s.n }
  else None

(** TLA+: TypeOK == pc \in [Procs -> {"idle","waiting","cs"}]
                 /\ token \in Procs *)
let type_ok s =
  s.token >= 0 && s.token < s.n
  && Array.for_all (fun st -> match st with Idle | Waiting | InCS -> true) s.pc

(** TLA+: MutualExclusion ==
      \A i, j \in Procs : (pc[i] = "cs" /\ pc[j] = "cs") => i = j *)
let mutual_exclusion s =
  let count = Array.fold_left
    (fun acc st -> if st = InCS then acc + 1 else acc) 0 s.pc in
  count <= 1

(** TLA+: TokenHolderInCS ==
      \A i \in Procs : pc[i] = "cs" => token = i *)
let token_holder_in_cs s =
  let ok = ref true in
  Array.iteri (fun i st -> if st = InCS && s.token <> i then ok := false) s.pc;
  !ok
