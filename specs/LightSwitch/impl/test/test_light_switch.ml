open Light_switch

(* ── Helpers ─────────────────────────────────────────────────────── *)

let light_to_string = function On -> "On" | Off -> "Off"

let state_to_string s = light_to_string s.light

let state_eq a b = a.light = b.light

let state_testable = Alcotest.testable
    (fun fmt s -> Format.pp_print_string fmt (state_to_string s))
    state_eq

(* ── Init tests (TLA+: Init == light = "off") ───────────────────── *)

let test_init_value () =
  Alcotest.(check state_testable) "light starts off"
    { light = Off } init

let test_init_type_ok () =
  Alcotest.(check bool) "init satisfies TypeOK" true (type_ok init)

(* ── Toggle tests (TLA+: Toggle == light' = IF ... ) ────────────── *)

let test_toggle_off_to_on () =
  Alcotest.(check state_testable) "off -> on"
    { light = On } (toggle { light = Off })

let test_toggle_on_to_off () =
  Alcotest.(check state_testable) "on -> off"
    { light = Off } (toggle { light = On })

let test_toggle_roundtrip () =
  Alcotest.(check state_testable) "toggle twice = identity"
    init (toggle (toggle init))

(* ── TypeOK tests ────────────────────────────────────────────────── *)

let test_type_ok_on () =
  Alcotest.(check bool) "On satisfies TypeOK" true
    (type_ok { light = On })

let test_type_ok_off () =
  Alcotest.(check bool) "Off satisfies TypeOK" true
    (type_ok { light = Off })

(* ── Property: TypeOK holds after arbitrary toggle sequences ─────── *)

let test_type_ok_after_random_toggles =
  QCheck.Test.make ~count:1000 ~name:"TypeOK after random toggles"
    QCheck.(int_range 0 100)
    (fun n ->
       let s = ref init in
       for _ = 1 to n do s := toggle !s done;
       type_ok !s)

(* ── Property: Toggle is an involution (toggle . toggle = id) ───── *)

let test_toggle_involution =
  QCheck.Test.make ~count:1000 ~name:"toggle is an involution"
    QCheck.(int_range 0 100)
    (fun n ->
       let s = ref init in
       for _ = 1 to n do s := toggle !s done;
       let s' = toggle (toggle !s) in
       state_eq !s s')

(* ── Test runner ─────────────────────────────────────────────────── *)

let () =
  let open Alcotest in
  run "Light_switch"
    [ "init", [
        test_case "value"   `Quick test_init_value;
        test_case "type_ok" `Quick test_init_type_ok;
      ];
      "toggle", [
        test_case "off->on"   `Quick test_toggle_off_to_on;
        test_case "on->off"   `Quick test_toggle_on_to_off;
        test_case "roundtrip" `Quick test_toggle_roundtrip;
      ];
      "type_ok", [
        test_case "on"  `Quick test_type_ok_on;
        test_case "off" `Quick test_type_ok_off;
      ];
      "properties",
        List.map QCheck_alcotest.to_alcotest
          [ test_type_ok_after_random_toggles;
            test_toggle_involution ];
    ]
