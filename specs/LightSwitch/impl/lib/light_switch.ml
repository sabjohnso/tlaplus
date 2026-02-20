(* Light Switch — implementation derived from LightSwitch.tla *)

(* TLA+: light \in {"on", "off"} *)
type light = On | Off

(* TLA+: VARIABLE light *)
type state = { light : light }

(* TLA+: Init == light = "off" *)
let init = { light = Off }

(* TLA+: Toggle == light' = IF light = "off" THEN "on" ELSE "off" *)
let toggle s =
  { light = (match s.light with Off -> On | On -> Off) }

(* TLA+: TypeOK == light \in {"on", "off"} *)
let type_ok _s = true  (* enforced by the type system *)
