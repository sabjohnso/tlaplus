open Disruptor

(* ── Helpers ─────────────────────────────────────────────────────── *)

(** Standard test parameters: BufSize=3, NumConsumers=2, MaxEvents=6. *)
let s0 = init ~buf_size:3 ~num_consumers:2
let max = 6

(** Apply a publish, failing if it returns None. *)
let must_publish msg s =
  match publish s ~max_events:max with
  | Some s' -> s'
  | None -> Alcotest.fail (msg ^ " should succeed")

(** Apply a consume, failing if it returns None. *)
let must_consume msg s c =
  match consume s c with
  | Some s' -> s'
  | None -> Alcotest.fail (msg ^ " should succeed")

let check_int msg expected actual =
  Alcotest.(check int) msg expected actual

let check_opt msg expected actual =
  Alcotest.(check (option int)) msg expected actual

let check_bool msg expected actual =
  Alcotest.(check bool) msg expected actual

(* Random action generation for property tests. *)
(* Actions: 0 = publish, 1..num_consumers = consume(c) *)
let apply_random_action s rng =
  let nc = num_consumers s in
  let choice = QCheck.Gen.generate1 ~rand:rng QCheck.Gen.(int_range 0 nc) in
  if choice = 0 then
    match publish s ~max_events:max with Some s' -> s' | None -> s
  else
    match consume s (choice - 1) with Some s' -> s' | None -> s

(* ── Init tests ──────────────────────────────────────────────────── *)

let test_init_published () =
  check_int "published starts at 0" 0 (published s0)

let test_init_consumed () =
  check_int "consumed 0 starts at 0" 0 (consumed s0 0);
  check_int "consumed 1 starts at 0" 0 (consumed s0 1)

let test_init_buffer_empty () =
  check_opt "slot 0 empty" None (buffer_at s0 0);
  check_opt "slot 1 empty" None (buffer_at s0 1);
  check_opt "slot 2 empty" None (buffer_at s0 2)

let test_init_type_ok () =
  check_bool "init TypeOK" true (type_ok s0 ~max_events:max)

let test_init_no_overwrite () =
  check_bool "init NoOverwrite" true (no_overwrite s0)

let test_init_no_read_ahead () =
  check_bool "init NoReadAhead" true (no_read_ahead s0)

let test_init_read_correctness () =
  check_bool "init ReadCorrectness" true (read_correctness s0)

(* ── Publish tests ───────────────────────────────────────────────── *)

let test_publish_empty_buffer () =
  let s = must_publish "pub 0" s0 in
  check_int "published = 1" 1 (published s);
  check_opt "slot 0 = 0" (Some 0) (buffer_at s 0);
  check_opt "slot 1 unchanged" None (buffer_at s 1);
  check_int "consumed 0 unchanged" 0 (consumed s 0)

let test_publish_partial_fill () =
  let s = must_publish "pub 0" s0 in
  let s = must_publish "pub 1" s in
  check_int "published = 2" 2 (published s);
  check_opt "slot 0 = 0" (Some 0) (buffer_at s 0);
  check_opt "slot 1 = 1" (Some 1) (buffer_at s 1);
  check_opt "slot 2 empty" None (buffer_at s 2)

let test_publish_fills_buffer () =
  let s = must_publish "pub 0" s0 in
  let s = must_publish "pub 1" s in
  let s = must_publish "pub 2" s in
  check_int "published = 3" 3 (published s);
  check_opt "slot 0 = 0" (Some 0) (buffer_at s 0);
  check_opt "slot 1 = 1" (Some 1) (buffer_at s 1);
  check_opt "slot 2 = 2" (Some 2) (buffer_at s 2)

let test_publish_blocked_when_full () =
  (* Fill the buffer (3 events, consumers at 0) *)
  let s = must_publish "pub 0" s0 in
  let s = must_publish "pub 1" s in
  let s = must_publish "pub 2" s in
  (* Now published=3, min_consumed=0, gap=3=BufSize → blocked *)
  check_bool "blocked" true (publish s ~max_events:max = None)

(* ── Consume tests ───────────────────────────────────────────────── *)

let test_consume_available () =
  let s = must_publish "pub 0" s0 in
  let s = must_consume "con 0" s 0 in
  check_int "consumed 0 = 1" 1 (consumed s 0);
  check_int "consumed 1 unchanged" 0 (consumed s 1);
  check_int "published unchanged" 1 (published s)

let test_consume_nothing_to_read () =
  check_bool "blocked" true (consume s0 0 = None)

let test_consume_two_independent () =
  let s = must_publish "pub 0" s0 in
  let s = must_consume "con 0" s 0 in
  let s = must_consume "con 1" s 1 in
  check_int "consumed 0 = 1" 1 (consumed s 0);
  check_int "consumed 1 = 1" 1 (consumed s 1)

(* ── Scenario: two consumers at different speeds with wrap-around ── *)

let test_wrap_around_scenario () =
  (* BufSize=3, MaxEvents=6: two full wrap-arounds.
     Consumer 0 is fast, consumer 1 is slow. *)
  let s = s0 in
  (* Fill buffer: publish 0,1,2 *)
  let s = must_publish "pub 0" s in
  let s = must_publish "pub 1" s in
  let s = must_publish "pub 2" s in
  (* Buffer full. Consumer 0 reads all 3. *)
  let s = must_consume "con0 read 0" s 0 in
  let s = must_consume "con0 read 1" s 0 in
  let s = must_consume "con0 read 2" s 0 in
  (* Still blocked: consumer 1 at 0, published=3, gap=3=BufSize *)
  check_bool "still blocked" true (publish s ~max_events:max = None);
  (* Consumer 1 reads one event → gap drops to 2 *)
  let s = must_consume "con1 read 0" s 1 in
  (* Now producer can write: published=3 → slot 0, wrapping around *)
  let s = must_publish "pub 3" s in
  check_opt "slot 0 wrapped to 3" (Some 3) (buffer_at s 0);
  check_int "published = 4" 4 (published s);
  (* Consumer 1 catches up more *)
  let s = must_consume "con1 read 1" s 1 in
  let s = must_consume "con1 read 2" s 1 in
  (* Producer writes events 4 and 5 *)
  let s = must_publish "pub 4" s in
  let s = must_publish "pub 5" s in
  check_int "published = 6 = max" 6 (published s);
  (* All published. Consumer 0 reads remaining 3. *)
  let s = must_consume "con0 read 3" s 0 in
  let s = must_consume "con0 read 4" s 0 in
  let s = must_consume "con0 read 5" s 0 in
  (* Consumer 1 reads remaining 3. *)
  let s = must_consume "con1 read 3" s 1 in
  let s = must_consume "con1 read 4" s 1 in
  let s = must_consume "con1 read 5" s 1 in
  check_int "all consumed 0" 6 (consumed s 0);
  check_int "all consumed 1" 6 (consumed s 1)

(* ── Property: TypeOK after random actions ───────────────────────── *)

let test_type_ok_always =
  QCheck.Test.make ~count:3000 ~name:"TypeOK after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref s0 in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       type_ok !s ~max_events:max)

(* ── Property: NoOverwrite after random actions ──────────────────── *)

let test_no_overwrite_always =
  QCheck.Test.make ~count:3000 ~name:"NoOverwrite after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref s0 in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       no_overwrite !s)

(* ── Property: NoReadAhead after random actions ──────────────────── *)

let test_no_read_ahead_always =
  QCheck.Test.make ~count:3000 ~name:"NoReadAhead after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref s0 in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       no_read_ahead !s)

(* ── Property: ReadCorrectness after random actions ──────────────── *)

let test_read_correctness_always =
  QCheck.Test.make ~count:3000 ~name:"ReadCorrectness after random actions"
    QCheck.(int_range 0 300)
    (fun steps ->
       let rng = Random.State.make [| steps |] in
       let s = ref s0 in
       for _ = 1 to steps do s := apply_random_action !s rng done;
       read_correctness !s)

(* ── Test runner ─────────────────────────────────────────────────── *)

let () =
  let open Alcotest in
  run "Disruptor"
    [ "init", [
        test_case "published"        `Quick test_init_published;
        test_case "consumed"         `Quick test_init_consumed;
        test_case "buffer empty"     `Quick test_init_buffer_empty;
        test_case "type_ok"          `Quick test_init_type_ok;
        test_case "no_overwrite"     `Quick test_init_no_overwrite;
        test_case "no_read_ahead"    `Quick test_init_no_read_ahead;
        test_case "read_correctness" `Quick test_init_read_correctness;
      ];
      "publish", [
        test_case "empty buffer"     `Quick test_publish_empty_buffer;
        test_case "partial fill"     `Quick test_publish_partial_fill;
        test_case "fills buffer"     `Quick test_publish_fills_buffer;
        test_case "blocked when full" `Quick test_publish_blocked_when_full;
      ];
      "consume", [
        test_case "available"          `Quick test_consume_available;
        test_case "nothing to read"    `Quick test_consume_nothing_to_read;
        test_case "two independent"    `Quick test_consume_two_independent;
      ];
      "scenario", [
        test_case "wrap-around" `Quick test_wrap_around_scenario;
      ];
      "properties",
        List.map QCheck_alcotest.to_alcotest
          [ test_type_ok_always;
            test_no_overwrite_always;
            test_no_read_ahead_always;
            test_read_correctness_always ];
    ]
