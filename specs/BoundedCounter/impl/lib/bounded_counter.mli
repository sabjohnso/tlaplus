(** Bounded Counter — interface derived from BoundedCounter.tla

    A counter from 0 to [n] (the CONSTANT N).  Two actions: increment
    (guarded by count < N) and reset (always enabled).

    The state type is abstract: the only way to create a state is
    [init], and the only way to transform it is [increment] or
    [reset].  This mirrors the TLA+ spec, where invariants hold
    because only [Init] and [Next] can produce states. *)

(** Abstract state.  Encapsulates VARIABLE count and CONSTANT N. *)
type state

(** Observe the current count. *)
val count : state -> int

(** Observe the maximum (CONSTANT N). *)
val max : state -> int

(** [Init] — [count = 0], parameterised by CONSTANT N. *)
val init : n:int -> state

(** [Increment] — guarded by [count < N].
    Returns [None] when the guard is false. *)
val increment : state -> state option

(** [Reset] — always enabled, sets count to 0. *)
val reset : state -> state

(** [TypeOK] — [count \in 0..N] *)
val type_ok : state -> bool

(** [BoundedAbove] — [count <= N] *)
val bounded_above : state -> bool
