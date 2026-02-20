open Turn_taking

(* ── Helpers ─────────────────────────────────────────────────────── *)

let phase_to_string = function Idle -> "idle" | Waiting -> "waiting" | Cs -> "cs"

let check_pc msg proc expected s =
  Alcotest.(check string) msg expected (phase_to_string (pc s proc))

let check_turn msg expected s =
  Alcotest.(check int) msg expected (turn s)

(** Apply an action, failing the test if it returns None. *)
let must msg f s i =
  match f s i with
  | Some s' -> s'
  | None -> Alcotest.fail (msg ^ " should succeed")

(** Assert an action returns None. *)
let must_fail msg f s i =
  Alcotest.(check bool) msg true (f s i = None)

(* All guarded actions for random trace generation. *)
let actions : (state -> proc -> state option) array =
  [| request; enter; exit_cs; pass_turn |]

let procs = [| 0; 1 |]

let apply_random_action s rng =
  let ai = QCheck.Gen.generate1 ~rand:rng QCheck.Gen.(int_range 0 3) in
  let pi = QCheck.Gen.generate1 ~rand:rng QCheck.Gen.(int_range 0 1) in
  match actions.(ai) s procs.(pi) with
  | Some s' -> s'
  | None -> s

(* ── Init tests ──────────────────────────────────────────────────── *)

let test_init_pc () =
  check_pc "proc 0 idle" 0 "idle" init;
  check_pc "proc 1 idle" 1 "idle" init

let test_init_turn () =
  check_turn "turn starts at 0" 0 init

let test_init_type_ok () =
  Alcotest.(check bool) "init TypeOK" true (type_ok init)

let test_init_mutex () =
  Alcotest.(check bool) "init mutex" true (mutual_exclusion init)

(* ── Request tests ───────────────────────────────────────────────── *)

let test_request_idle () =
  let s = must "request 0" request init 0 in
  check_pc "0 waiting" 0 "waiting" s;
  check_pc "1 unchanged" 1 "idle" s;
  check_turn "turn unchanged" 0 s

let test_request_not_idle () =
  let s = must "request 0" request init 0 in
  must_fail "request 0 again" request s 0

(* ── Enter tests ─────────────────────────────────────────────────── *)

let test_enter_with_turn () =
  (* proc 0 requests, has turn → enters *)
  let s = must "request 0" request init 0 in
  let s = must "enter 0" enter s 0 in
  check_pc "0 in cs" 0 "cs" s;
  check_turn "turn still 0" 0 s

let test_enter_without_turn () =
  (* proc 1 requests, but turn is 0 → cannot enter *)
  let s = must "request 1" request init 1 in
  must_fail "enter 1 no turn" enter s 1

let test_enter_not_waiting () =
  must_fail "enter idle" enter init 0

(* ── Exit tests ──────────────────────────────────────────────────── *)

let test_exit_passes_turn () =
  let s = must "request 0" request init 0 in
  let s = must "enter 0" enter s 0 in
  let s = must "exit 0" exit_cs s 0 in
  check_pc "0 idle" 0 "idle" s;
  check_turn "turn now 1" 1 s

let test_exit_not_in_cs () =
  must_fail "exit idle" exit_cs init 0

(* ── PassTurn tests ──────────────────────────────────────────────── *)

let test_pass_turn_idle_holder () =
  let s = must "pass 0" pass_turn init 0 in
  check_turn "turn now 1" 1 s;
  check_pc "0 still idle" 0 "idle" s

let test_pass_turn_not_holder () =
  must_fail "pass 1 no turn" pass_turn init 1

let test_pass_turn_not_idle () =
  let s = must "request 0" request init 0 in
  must_fail "pass waiting" pass_turn s 0

(* ── Full scenario: both processes take turns ────────────────────── *)

let test_full_scenario () =
  let s = init in                              (* idle,idle  turn=0 *)
  let s = must "req 0"  request  s 0 in        (* wait,idle  turn=0 *)
  let s = must "req 1"  request  s 1 in        (* wait,wait  turn=0 *)
  let s = must "ent 0"  enter    s 0 in        (* cs,wait    turn=0 *)
  let s = must "exit 0" exit_cs  s 0 in        (* idle,wait  turn=1 *)
  let s = must "ent 1"  enter    s 1 in        (* idle,cs    turn=1 *)
  let s = must "exit 1" exit_cs  s 1 in        (* idle,idle  turn=0 *)
  check_pc "0 idle" 0 "idle" s;
  check_pc "1 idle" 1 "idle" s;
  check_turn "back to 0" 0 s

(* ── Property: TypeOK after random actions ───────────────────────── *)

let test_type_ok_always =
  QCheck.Test.make ~count:3000 ~name:"TypeOK after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref init in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       type_ok !s)

(* ── Property: MutualExclusion after random actions ──────────────── *)

let test_mutex_always =
  QCheck.Test.make ~count:3000 ~name:"MutualExclusion after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref init in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       mutual_exclusion !s)

(* ── Property: TurnHolderInCS after random actions ───────────────── *)

let test_turn_holder_always =
  QCheck.Test.make ~count:3000 ~name:"TurnHolderInCS after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref init in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       turn_holder_in_cs !s)

(* ── Test runner ─────────────────────────────────────────────────── *)

let () =
  let open Alcotest in
  run "Turn_taking"
    [ "init", [
        test_case "pc"      `Quick test_init_pc;
        test_case "turn"    `Quick test_init_turn;
        test_case "type_ok" `Quick test_init_type_ok;
        test_case "mutex"   `Quick test_init_mutex;
      ];
      "request", [
        test_case "idle"     `Quick test_request_idle;
        test_case "not idle" `Quick test_request_not_idle;
      ];
      "enter", [
        test_case "with turn"    `Quick test_enter_with_turn;
        test_case "without turn" `Quick test_enter_without_turn;
        test_case "not waiting"  `Quick test_enter_not_waiting;
      ];
      "exit", [
        test_case "passes turn" `Quick test_exit_passes_turn;
        test_case "not in cs"   `Quick test_exit_not_in_cs;
      ];
      "pass_turn", [
        test_case "idle holder"  `Quick test_pass_turn_idle_holder;
        test_case "not holder"   `Quick test_pass_turn_not_holder;
        test_case "not idle"     `Quick test_pass_turn_not_idle;
      ];
      "scenario", [
        test_case "full round" `Quick test_full_scenario;
      ];
      "properties",
        List.map QCheck_alcotest.to_alcotest
          [ test_type_ok_always;
            test_mutex_always;
            test_turn_holder_always ];
    ]
