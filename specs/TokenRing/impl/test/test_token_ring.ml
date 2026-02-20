open Token_ring

(* ------------------------------------------------------------------ *)
(* QCheck generators: random sequences of actions simulate TLC's      *)
(* state-space exploration. After every action, all invariants must    *)
(* hold — mirroring TLC checking INVARIANT at every reachable state.  *)
(* ------------------------------------------------------------------ *)

let n = 4

(** Pick a random enabled action and apply it, or return the state unchanged
    if nothing is enabled (stuttering step). *)
let random_step state rs =
  let i = QCheck.Gen.generate1 ~rand:rs (QCheck.Gen.int_bound (n - 1)) in
  let actions = [ request; enter; exit_cs; pass_token ] in
  let action = List.nth actions (QCheck.Gen.generate1 ~rand:rs (QCheck.Gen.int_bound 3)) in
  match action state i with
  | Some s -> s
  | None -> state

(** Apply [k] random steps starting from [init n]. *)
let random_trace k =
  let rs = Random.State.make_self_init () in
  let s0 = init n in
  let rec go s remaining =
    if remaining = 0 then s
    else go (random_step s rs) (remaining - 1)
  in
  go s0 k

(* ------------------------------------------------------------------ *)
(* Property tests: invariants hold after arbitrary action sequences.   *)
(* These correspond to TLC checking:                                   *)
(*   INVARIANT TypeOK                                                  *)
(*   INVARIANT MutualExclusion                                         *)
(*   INVARIANT TokenHolderInCS                                         *)
(* ------------------------------------------------------------------ *)

let test_type_ok_after_random_trace =
  QCheck.Test.make ~count:1000 ~name:"TypeOK holds after random trace"
    QCheck.(int_range 0 50)
    (fun steps -> type_ok (random_trace steps))

let test_mutual_exclusion_after_random_trace =
  QCheck.Test.make ~count:1000 ~name:"MutualExclusion holds after random trace"
    QCheck.(int_range 0 50)
    (fun steps -> mutual_exclusion (random_trace steps))

let test_token_holder_after_random_trace =
  QCheck.Test.make ~count:1000 ~name:"TokenHolderInCS holds after random trace"
    QCheck.(int_range 0 50)
    (fun steps -> token_holder_in_cs (random_trace steps))

(* ------------------------------------------------------------------ *)
(* Unit tests: action preconditions and postconditions.                 *)
(* These test each TLA+ action individually.                           *)
(* ------------------------------------------------------------------ *)

let s0 = init n

let test_init_type_ok () =
  Alcotest.(check bool) "TypeOK on init" true (type_ok s0)

let test_init_mutual_exclusion () =
  Alcotest.(check bool) "MutualExclusion on init" true (mutual_exclusion s0)

let test_init_all_idle () =
  let all_idle = List.init n (fun i -> pc s0 i = Idle) |> List.for_all Fun.id in
  Alcotest.(check bool) "all processes idle" true all_idle

let test_init_token_at_zero () =
  Alcotest.(check int) "token starts at 0" 0 (token s0)

(* Request: idle -> waiting *)
let test_request_idle_succeeds () =
  Alcotest.(check bool) "request from idle succeeds"
    true (Option.is_some (request s0 0))

let test_request_changes_pc () =
  let s = request s0 0 |> Option.get in
  Alcotest.(check bool) "pc becomes Waiting" true (pc s 0 = Waiting)

let test_request_preserves_token () =
  let s = request s0 0 |> Option.get in
  Alcotest.(check int) "token unchanged" (token s0) (token s)

let test_request_waiting_fails () =
  let s = request s0 0 |> Option.get in
  Alcotest.(check bool) "request from waiting fails"
    true (Option.is_none (request s 0))

(* Enter: waiting + holds token -> cs *)
let test_enter_waiting_with_token () =
  let s = request s0 0 |> Option.get in (* process 0 waiting, holds token *)
  let s = enter s 0 |> Option.get in
  Alcotest.(check bool) "pc becomes InCS" true (pc s 0 = InCS)

let test_enter_without_token_fails () =
  let s = request s0 1 |> Option.get in (* process 1 waiting, token at 0 *)
  Alcotest.(check bool) "enter without token fails"
    true (Option.is_none (enter s 1))

(* Exit: cs -> idle, token passes to next *)
let test_exit_passes_token () =
  let s = request s0 0 |> Option.get in
  let s = enter s 0 |> Option.get in
  let s = exit_cs s 0 |> Option.get in
  Alcotest.(check int) "token moves to next" 1 (token s)

let test_exit_returns_to_idle () =
  let s = request s0 0 |> Option.get in
  let s = enter s 0 |> Option.get in
  let s = exit_cs s 0 |> Option.get in
  Alcotest.(check bool) "pc becomes Idle" true (pc s 0 = Idle)

let test_exit_wraps_around () =
  (* Get token to last process, have it enter and exit *)
  let s = List.fold_left (fun s i ->
    pass_token s i |> Option.get
  ) s0 (List.init (n - 1) Fun.id) in
  let s = request s (n - 1) |> Option.get in
  let s = enter s (n - 1) |> Option.get in
  let s = exit_cs s (n - 1) |> Option.get in
  Alcotest.(check int) "token wraps to 0" 0 (token s)

(* PassToken: idle + holds token -> token moves *)
let test_pass_token_moves () =
  let s = pass_token s0 0 |> Option.get in
  Alcotest.(check int) "token moves to 1" 1 (token s)

let test_pass_token_without_token_fails () =
  Alcotest.(check bool) "pass without token fails"
    true (Option.is_none (pass_token s0 1))

let test_pass_token_waiting_fails () =
  let s = request s0 0 |> Option.get in
  Alcotest.(check bool) "pass while waiting fails"
    true (Option.is_none (pass_token s 0))

(* ------------------------------------------------------------------ *)
(* Test suite registration                                             *)
(* ------------------------------------------------------------------ *)

let () =
  let open Alcotest in
  run "TokenRing" [
    "invariants (property)", List.map QCheck_alcotest.to_alcotest [
      test_type_ok_after_random_trace;
      test_mutual_exclusion_after_random_trace;
      test_token_holder_after_random_trace;
    ];
    "init", [
      test_case "TypeOK"            `Quick test_init_type_ok;
      test_case "MutualExclusion"   `Quick test_init_mutual_exclusion;
      test_case "all idle"          `Quick test_init_all_idle;
      test_case "token at 0"        `Quick test_init_token_at_zero;
    ];
    "request", [
      test_case "idle succeeds"     `Quick test_request_idle_succeeds;
      test_case "changes pc"        `Quick test_request_changes_pc;
      test_case "preserves token"   `Quick test_request_preserves_token;
      test_case "waiting fails"     `Quick test_request_waiting_fails;
    ];
    "enter", [
      test_case "with token"        `Quick test_enter_waiting_with_token;
      test_case "without token"     `Quick test_enter_without_token_fails;
    ];
    "exit", [
      test_case "passes token"      `Quick test_exit_passes_token;
      test_case "returns to idle"   `Quick test_exit_returns_to_idle;
      test_case "wraps around"      `Quick test_exit_wraps_around;
    ];
    "pass_token", [
      test_case "moves token"       `Quick test_pass_token_moves;
      test_case "without token"     `Quick test_pass_token_without_token_fails;
      test_case "waiting fails"     `Quick test_pass_token_waiting_fails;
    ];
  ]
