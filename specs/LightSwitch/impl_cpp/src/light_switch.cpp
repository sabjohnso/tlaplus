// Light Switch -- implementation derived from LightSwitch.tla

#include "light_switch.h"

namespace light_switch {

// TLA+: Init == light = "off"
State State::init() { return State(Light::Off); }

// TLA+: Toggle == light' = IF light = "off" THEN "on" ELSE "off"
State State::toggle() const {
    return State(light_ == Light::Off ? Light::On : Light::Off);
}

// TLA+: TypeOK == light \in {"on", "off"}
// Enforced by the type system (enum class), trivially true.
bool State::type_ok() const { return true; }

} // namespace light_switch
