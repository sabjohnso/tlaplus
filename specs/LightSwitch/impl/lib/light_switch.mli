(** Light Switch — interface derived from LightSwitch.tla

    The spec has one variable [light], one action [Toggle], and one
    invariant [TypeOK].  This interface maps each to an OCaml type or
    function. *)

(** The domain of [light]: {"on", "off"} *)
type light = On | Off

(** The full state.  A single variable here, but we use a record so
    the pattern matches larger specs (TokenRing, etc.). *)
type state = { light : light }

(** [Init] — [light = "off"] *)
val init : state

(** [Toggle] — flip light to its opposite value.
    Unlike TokenRing actions this one has no guard, so it always succeeds. *)
val toggle : state -> state

(** [TypeOK] — [light \in {"on", "off"}].
    Trivially true by construction (the type system enforces it), but we
    include it to mirror the spec and show the mapping. *)
val type_ok : state -> bool
