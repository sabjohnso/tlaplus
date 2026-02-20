(* SPMC Ring Buffer — implementation derived from Disruptor.tla *)

(* TLA+: VARIABLES buffer, published, consumed *)
type state = {
  buffer : int option array;
  published : int;
  consumed : int array;
  buf_size : int;
}

(* TLA+: Init == buffer = [i \in 0..BufSize-1 |-> Empty]
              /\ published = 0
              /\ consumed = [c \in Consumers |-> 0] *)
let init ~buf_size ~num_consumers =
  { buffer = Array.make buf_size None;
    published = 0;
    consumed = Array.make num_consumers 0;
    buf_size }

let published s = s.published
let consumed s c = s.consumed.(c)
let buffer_at s i = s.buffer.(i)
let buf_size s = s.buf_size
let num_consumers s = Array.length s.consumed

(* TLA+: MinConsumed == LET S == {consumed[c] : c \in Consumers}
                        IN CHOOSE x \in S : \A y \in S : x <= y *)
let min_consumed s =
  Array.fold_left min s.consumed.(0) s.consumed

(* TLA+: Slot(seq) == seq % BufSize *)
let slot s seq = seq mod s.buf_size

(* TLA+: Publish == /\ published < MaxEvents
                    /\ published - MinConsumed < BufSize
                    /\ buffer' = [buffer EXCEPT ![Slot(published)] = published]
                    /\ published' = published + 1
                    /\ UNCHANGED consumed *)
let publish s ~max_events =
  if s.published < max_events && s.published - min_consumed s < s.buf_size then
    let buf = Array.copy s.buffer in
    buf.(slot s s.published) <- Some s.published;
    Some { s with buffer = buf; published = s.published + 1 }
  else
    None

(* TLA+: Consume(c) == /\ consumed[c] < published
                       /\ consumed' = [consumed EXCEPT ![c] = consumed[c] + 1]
                       /\ UNCHANGED <<buffer, published>> *)
let consume s c =
  if s.consumed.(c) < s.published then
    let cons = Array.copy s.consumed in
    cons.(c) <- cons.(c) + 1;
    Some { s with consumed = cons }
  else
    None

(* TLA+: TypeOK == /\ buffer \in [0..BufSize-1 -> 0..MaxEvents]
                   /\ published \in 0..MaxEvents
                   /\ consumed \in [Consumers -> 0..MaxEvents] *)
let type_ok s ~max_events =
  Array.length s.buffer = s.buf_size
  && Array.for_all
       (fun v -> match v with None -> true | Some x -> 0 <= x && x < max_events)
       s.buffer
  && 0 <= s.published && s.published <= max_events
  && Array.for_all (fun c -> 0 <= c && c <= max_events) s.consumed

(* TLA+: NoOverwrite == \A c \in Consumers : published - consumed[c] <= BufSize *)
let no_overwrite s =
  Array.for_all (fun c -> s.published - c <= s.buf_size) s.consumed

(* TLA+: NoReadAhead == \A c \in Consumers : consumed[c] <= published *)
let no_read_ahead s =
  Array.for_all (fun c -> c <= s.published) s.consumed

(* TLA+: ReadCorrectness ==
     published > 0 =>
       \A seq \in MinConsumed .. published - 1 :
         buffer[Slot(seq)] = seq *)
let read_correctness s =
  if s.published = 0 then true
  else
    let mc = min_consumed s in
    let rec check seq =
      if seq >= s.published then true
      else
        s.buffer.(slot s seq) = Some seq && check (seq + 1)
    in
    check mc
