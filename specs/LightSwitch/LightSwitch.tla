------------------------- MODULE LightSwitch -------------------------
(************************************************************************)
(* Light Switch                                                         *)
(*                                                                      *)
(* The simplest possible state machine: a light is either on or off.    *)
(* The only action is toggling the switch.                              *)
(*                                                                      *)
(* Concepts introduced:                                                 *)
(*   - Module structure (header, VARIABLE, Init, Next, footer)          *)
(*   - TypeOK invariant                                                 *)
(*   - A single named action                                            *)
(*   - The specification formula: Init /\ [][Next]_vars                 *)
(************************************************************************)

VARIABLE light

TypeOK == light \in {"on", "off"}

Init == light = "off"

Toggle == light' = IF light = "off" THEN "on" ELSE "off"

Next == Toggle

Spec == Init /\ [][Next]_<<light>>

=======================================================================
