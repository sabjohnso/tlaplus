open Bounded_counter

(* ── Helpers ─────────────────────────────────────────────────────── *)

(** Build a state at a specific count by applying [increment] from
    [init].  This is the only way to reach interior states now that
    the type is abstract — mirroring TLC's reachability. *)
let reach ~n target =
  let s = ref (init ~n) in
  for _ = 1 to target do
    match increment !s with
    | Some s' -> s := s'
    | None -> failwith "reach: increment failed before target"
  done;
  !s

let check_count msg expected s =
  Alcotest.(check int) msg expected (count s)

(* ── Init tests (TLA+: Init == count = 0) ───────────────────────── *)

let test_init_value () =
  check_count "count starts at 0" 0 (init ~n:5)

let test_init_max () =
  Alcotest.(check int) "max is N" 5 (max (init ~n:5))

let test_init_type_ok () =
  Alcotest.(check bool) "init satisfies TypeOK" true
    (type_ok (init ~n:5))

let test_init_bounded () =
  Alcotest.(check bool) "init satisfies BoundedAbove" true
    (bounded_above (init ~n:5))

(* ── Increment tests (TLA+: count < N /\ count' = count + 1) ──── *)

let test_increment_from_zero () =
  let s = init ~n:5 in
  match increment s with
  | Some s' -> check_count "0 -> 1" 1 s'
  | None -> Alcotest.fail "increment should succeed at count=0"

let test_increment_mid () =
  let s = reach ~n:5 3 in
  match increment s with
  | Some s' -> check_count "3 -> 4" 4 s'
  | None -> Alcotest.fail "increment should succeed at count=3"

let test_increment_to_max () =
  let s = reach ~n:5 4 in
  match increment s with
  | Some s' -> check_count "4 -> 5 (reaches N)" 5 s'
  | None -> Alcotest.fail "increment should succeed at count=4"

let test_increment_at_max () =
  let s = reach ~n:5 5 in
  Alcotest.(check bool) "5 -> None (guard fails)" true
    (increment s = None)

(* ── Reset tests (TLA+: count' = 0) ─────────────────────────────── *)

let test_reset_from_max () =
  check_count "5 -> 0" 0 (reset (reach ~n:5 5))

let test_reset_from_zero () =
  check_count "0 -> 0" 0 (reset (init ~n:5))

let test_reset_from_mid () =
  check_count "3 -> 0" 0 (reset (reach ~n:5 3))

(* ── Property: TypeOK holds after arbitrary action sequences ─────── *)

let apply_random_action s rng =
  if QCheck.Gen.generate1 ~rand:rng QCheck.Gen.bool then
    match increment s with Some s' -> s' | None -> s
  else
    reset s

let test_type_ok_after_random_actions =
  QCheck.Test.make ~count:2000 ~name:"TypeOK after random actions"
    QCheck.(pair (int_range 1 20) (int_range 0 200))
    (fun (n, steps) ->
       let rng = Random.State.make [| steps |] in
       let s = ref (init ~n) in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       type_ok !s)

(* ── Property: BoundedAbove holds after arbitrary action sequences ── *)

let test_bounded_after_random_actions =
  QCheck.Test.make ~count:2000 ~name:"BoundedAbove after random actions"
    QCheck.(pair (int_range 1 20) (int_range 0 200))
    (fun (n, steps) ->
       let rng = Random.State.make [| steps |] in
       let s = ref (init ~n) in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       bounded_above !s)

(* ── Property: Increment is monotone (when enabled) ─────────────── *)

let test_increment_monotone =
  QCheck.Test.make ~count:2000 ~name:"increment increases count by 1"
    QCheck.(pair (int_range 1 20) (int_range 0 200))
    (fun (n, steps) ->
       let rng = Random.State.make [| steps |] in
       let s = ref (init ~n) in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       match increment !s with
       | Some s' -> count s' = count !s + 1
       | None -> count !s = n (* guard fails iff at max *))

(* ── Test runner ─────────────────────────────────────────────────── *)

let () =
  let open Alcotest in
  run "Bounded_counter"
    [ "init", [
        test_case "value"   `Quick test_init_value;
        test_case "max"     `Quick test_init_max;
        test_case "type_ok" `Quick test_init_type_ok;
        test_case "bounded" `Quick test_init_bounded;
      ];
      "increment", [
        test_case "from_zero" `Quick test_increment_from_zero;
        test_case "mid"       `Quick test_increment_mid;
        test_case "to_max"    `Quick test_increment_to_max;
        test_case "at_max"    `Quick test_increment_at_max;
      ];
      "reset", [
        test_case "from_max"  `Quick test_reset_from_max;
        test_case "from_zero" `Quick test_reset_from_zero;
        test_case "from_mid"  `Quick test_reset_from_mid;
      ];
      "properties",
        List.map QCheck_alcotest.to_alcotest
          [ test_type_ok_after_random_actions;
            test_bounded_after_random_actions;
            test_increment_monotone ];
    ]
