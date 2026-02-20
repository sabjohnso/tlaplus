open Die_hard

(* ── Helpers ─────────────────────────────────────────────────────── *)

let check_jugs msg exp_small exp_big s =
  Alcotest.(check int) (msg ^ " small") exp_small (small s);
  Alcotest.(check int) (msg ^ " big")   exp_big   (big s)

let actions = [| fill_small; fill_big; empty_small; empty_big;
                 small_to_big; big_to_small |]

(* ── Init tests ──────────────────────────────────────────────────── *)

let test_init () =
  check_jugs "init" 0 0 init

let test_init_type_ok () =
  Alcotest.(check bool) "init TypeOK" true (type_ok init)

(* ── Fill tests ──────────────────────────────────────────────────── *)

let test_fill_small () =
  check_jugs "fill small" small_cap 0 (fill_small init)

let test_fill_big () =
  check_jugs "fill big" 0 big_cap (fill_big init)

(* ── Empty tests ─────────────────────────────────────────────────── *)

let test_empty_small () =
  check_jugs "empty small" 0 0
    (empty_small (fill_small init))

let test_empty_big () =
  check_jugs "empty big" 0 0
    (empty_big (fill_big init))

(* ── Pour tests ──────────────────────────────────────────────────── *)

let test_small_to_big_all_fits () =
  (* small=3, big=0 → small=0, big=3 — all of small fits *)
  check_jugs "s→b all fits" 0 3
    (small_to_big (fill_small init))

let test_small_to_big_partial () =
  (* small=3, big=3 → small=1, big=5 — only 2 fits *)
  let s = fill_small (small_to_big (fill_small (fill_big init))) in
  (* at this point: fill_big → (0,5), fill_small → (3,5),
     small_to_big → (3,5) no, let me build it step by step *)
  ignore s;
  (* Better: build small=3, big=3 via known path *)
  let s = small_to_big (fill_small init) in  (* (0,3) *)
  let s = fill_small s in                     (* (3,3) *)
  check_jugs "s→b partial" 1 5 (small_to_big s)

let test_big_to_small_all_fits () =
  (* small=0, big=2 → small=2, big=0 — all of big fits *)
  let s = big_to_small (fill_big init) in (* (3,2) *)
  let s = empty_small s in                (* (0,2) *)
  check_jugs "b→s all fits" 2 0 (big_to_small s)

let test_big_to_small_partial () =
  (* small=0, big=5 → small=3, big=2 — only 3 fits *)
  check_jugs "b→s partial" 3 2
    (big_to_small (fill_big init))

(* ── Conservation: total water is preserved across pours ─────────── *)

let test_conservation_small_to_big () =
  let s = fill_small (fill_big init) in  (* 3, 5 — but can't pour *)
  let s = empty_big s in                 (* 3, 0 *)
  let s' = small_to_big s in
  Alcotest.(check int) "conserved"
    (small s + big s) (small s' + big s')

let test_conservation_big_to_small () =
  let s = fill_big init in  (* 0, 5 *)
  let s' = big_to_small s in
  Alcotest.(check int) "conserved"
    (small s + big s) (small s' + big s')

(* ── The known solution (from TLC counterexample) ────────────────── *)

let test_solution () =
  let s = init in                         (* 0, 0 *)
  let s = fill_big s in                   (* 0, 5 *)
  let s = big_to_small s in               (* 3, 2 *)
  let s = empty_small s in                (* 0, 2 *)
  let s = big_to_small s in               (* 2, 0 *)
  let s = fill_big s in                   (* 2, 5 *)
  let s = big_to_small s in               (* 3, 4 *)
  Alcotest.(check bool) "solved" false (not_solved s);
  check_jugs "solution" 3 4 s

(* ── Property: TypeOK after arbitrary action sequences ───────────── *)

let test_type_ok_always =
  QCheck.Test.make ~count:3000 ~name:"TypeOK after random actions"
    QCheck.(int_range 0 200)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref init in
       for _ = 1 to steps do
         let i = QCheck.Gen.generate1 ~rand:rng
                   QCheck.Gen.(int_range 0 5) in
         s := actions.(i) !s
       done;
       type_ok !s)

(* ── Property: water conservation on pours ───────────────────────── *)

let test_pour_conserves =
  QCheck.Test.make ~count:3000 ~name:"pours conserve water"
    QCheck.(int_range 0 200)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref init in
       for _ = 1 to steps do
         let i = QCheck.Gen.generate1 ~rand:rng
                   QCheck.Gen.(int_range 0 5) in
         s := actions.(i) !s
       done;
       let before = small !s + big !s in
       let after_stb = let s' = small_to_big !s in small s' + big s' in
       let after_bts = let s' = big_to_small !s in small s' + big s' in
       before = after_stb && before = after_bts)

(* ── Test runner ─────────────────────────────────────────────────── *)

let () =
  let open Alcotest in
  run "Die_hard"
    [ "init", [
        test_case "value"   `Quick test_init;
        test_case "type_ok" `Quick test_init_type_ok;
      ];
      "fill", [
        test_case "small" `Quick test_fill_small;
        test_case "big"   `Quick test_fill_big;
      ];
      "empty", [
        test_case "small" `Quick test_empty_small;
        test_case "big"   `Quick test_empty_big;
      ];
      "pour", [
        test_case "s→b all fits"  `Quick test_small_to_big_all_fits;
        test_case "s→b partial"   `Quick test_small_to_big_partial;
        test_case "b→s all fits"  `Quick test_big_to_small_all_fits;
        test_case "b→s partial"   `Quick test_big_to_small_partial;
      ];
      "conservation", [
        test_case "s→b" `Quick test_conservation_small_to_big;
        test_case "b→s" `Quick test_conservation_big_to_small;
      ];
      "solution", [
        test_case "TLC trace" `Quick test_solution;
      ];
      "properties",
        List.map QCheck_alcotest.to_alcotest
          [ test_type_ok_always;
            test_pour_conserves ];
    ]
