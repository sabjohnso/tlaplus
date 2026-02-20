(** SPMC Ring Buffer — interface derived from Disruptor.tla

    A single producer writes events into a fixed-size ring buffer.
    Multiple independent consumers read at their own pace.  The gating
    mechanism prevents the producer from overwriting slots the slowest
    consumer has not yet consumed.

    [max_events] is a model-checking bound, not part of the protocol.
    It is passed as a parameter where needed rather than stored in state. *)

(** Abstract state.  Encapsulates VARIABLES buffer, published, consumed. *)
type state

(** [init ~buf_size ~num_consumers] — all slots empty, all cursors at 0. *)
val init : buf_size:int -> num_consumers:int -> state

(** Observe the producer cursor (next sequence number to write). *)
val published : state -> int

(** Observe consumer [c]'s cursor (next sequence number to read). *)
val consumed : state -> int -> int

(** Observe the value in buffer slot [i].  [None] for empty slots. *)
val buffer_at : state -> int -> int option

(** Buffer capacity. *)
val buf_size : state -> int

(** Number of consumers. *)
val num_consumers : state -> int

(** Minimum of all consumer cursors. *)
val min_consumed : state -> int

(** [Publish] — write next event if not past MaxEvents and not blocked
    by the slowest consumer.  Returns [None] when guard fails. *)
val publish : state -> max_events:int -> state option

(** [Consume(c)] — advance consumer [c] past one event.
    Returns [None] when [consumed[c] >= published]. *)
val consume : state -> int -> state option

(** [TypeOK] — all variables within expected domains. *)
val type_ok : state -> max_events:int -> bool

(** [NoOverwrite] — producer never more than BufSize ahead of any consumer. *)
val no_overwrite : state -> bool

(** [NoReadAhead] — no consumer cursor exceeds the producer cursor. *)
val no_read_ahead : state -> bool

(** [ReadCorrectness] — every slot in the active range holds the correct
    sequence number. *)
val read_correctness : state -> bool
