(** Token Ring Mutual Exclusion.

    Direct translation of the TLA+ specification in TokenRing.tla.
    N processes in a ring share a single token. A process may enter
    the critical section only when it holds the token. *)

(** Process status, corresponding to TLA+ pc domain: {"idle", "waiting", "cs"} *)
type status = Idle | Waiting | InCS

(** System state, corresponding to TLA+ VARIABLES pc, token *)
type state

(** {1 Construction} *)

(** Number of processes in the ring. Corresponds to TLA+ CONSTANT N. *)
val n : state -> int

(** [init n] creates the initial state with [n] processes.
    Corresponds to TLA+ Init:
      pc = [i \in Procs |-> "idle"]  /\  token = 0 *)
val init : int -> state

(** {1 Observers} *)

(** [pc state i] returns the status of process [i].
    Corresponds to TLA+ pc[i]. *)
val pc : state -> int -> status

(** [token state] returns which process holds the token.
    Corresponds to TLA+ variable token. *)
val token : state -> int

(** {1 Actions}

    Each action returns [Some new_state] when its precondition is met,
    or [None] when it is not. This corresponds to the TLA+ pattern where
    an action's conjunction of guards determines whether it is enabled. *)

(** [request state i] — idle process [i] declares it wants the CS.
    Corresponds to TLA+ Request(i). *)
val request : state -> int -> state option

(** [enter state i] — waiting process [i] that holds the token enters the CS.
    Corresponds to TLA+ Enter(i). *)
val enter : state -> int -> state option

(** [exit_cs state i] — process [i] leaves the CS and passes the token.
    Corresponds to TLA+ Exit(i). *)
val exit_cs : state -> int -> state option

(** [pass_token state i] — idle token holder [i] forwards the token.
    Corresponds to TLA+ PassToken(i). *)
val pass_token : state -> int -> state option

(** {1 Invariants}

    These correspond directly to the TLA+ invariants checked by TLC. *)

(** Corresponds to TLA+ TypeOK. *)
val type_ok : state -> bool

(** Corresponds to TLA+ MutualExclusion:
    at most one process in the critical section. *)
val mutual_exclusion : state -> bool

(** Corresponds to TLA+ TokenHolderInCS:
    only the token holder can be in the CS. *)
val token_holder_in_cs : state -> bool
