(** Die Hard Water Jugs — interface derived from DieHard.tla

    Two jugs (small: 3 gallons, big: 5 gallons).  Six actions: fill,
    empty, or pour between them.  The state type is abstract: the only
    way to create a state is [init] and the only way to transform it
    is through the six actions. *)

(** Abstract state.  Encapsulates VARIABLES small, big. *)
type state

(** Observe the small jug level. *)
val small : state -> int

(** Observe the big jug level. *)
val big : state -> int

(** Capacity constants. *)
val small_cap : int
val big_cap : int

(** [Init] — both jugs empty. *)
val init : state

(** [FillSmall] — fill the small jug to the top. *)
val fill_small : state -> state

(** [FillBig] — fill the big jug to the top. *)
val fill_big : state -> state

(** [EmptySmall] — pour out the small jug. *)
val empty_small : state -> state

(** [EmptyBig] — pour out the big jug. *)
val empty_big : state -> state

(** [SmallToBig] — pour small into big, stopping when source empty
    or target full. *)
val small_to_big : state -> state

(** [BigToSmall] — pour big into small, stopping when source empty
    or target full. *)
val big_to_small : state -> state

(** [TypeOK] — [small \in 0..3 /\ big \in 0..5] *)
val type_ok : state -> bool

(** [NotSolved] — [big /= 4].  Returns [false] when solved. *)
val not_solved : state -> bool
