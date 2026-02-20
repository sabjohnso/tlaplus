(** Two-Process Turn-Taking — interface derived from TurnTaking.tla

    Two processes (0 and 1) share a resource protected by a turn
    variable.  Four actions: request, enter (guarded), exit, pass_turn
    (guarded).  The state type is abstract. *)

(** Process identifier: 0 or 1. *)
type proc = int

(** Per-process phase. *)
type phase = Idle | Waiting | Cs

(** Abstract state.  Encapsulates VARIABLES pc, turn. *)
type state

(** Observe the phase of process [i]. *)
val pc : state -> proc -> phase

(** Observe whose turn it is. *)
val turn : state -> proc

(** [Init] — both idle, turn = 0. *)
val init : state

(** [Request(i)] — idle process declares interest.
    Returns [None] when pc[i] /= idle. *)
val request : state -> proc -> state option

(** [Enter(i)] — waiting process whose turn it is enters CS.
    Returns [None] when pc[i] /= waiting or turn /= i. *)
val enter : state -> proc -> state option

(** [Exit(i)] — leave CS, pass turn to other process.
    Returns [None] when pc[i] /= cs. *)
val exit_cs : state -> proc -> state option

(** [PassTurn(i)] — idle turn holder forwards the turn.
    Returns [None] when pc[i] /= idle or turn /= i. *)
val pass_turn : state -> proc -> state option

(** [TypeOK] *)
val type_ok : state -> bool

(** [MutualExclusion] — at most one process in CS. *)
val mutual_exclusion : state -> bool

(** [TurnHolderInCS] — only the turn holder can be in CS. *)
val turn_holder_in_cs : state -> bool
