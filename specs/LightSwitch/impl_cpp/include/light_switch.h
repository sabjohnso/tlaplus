// Light Switch -- interface derived from LightSwitch.tla

#ifndef LIGHT_SWITCH_H
#define LIGHT_SWITCH_H

namespace light_switch {

// TLA+: light \in {"on", "off"}
enum class Light { On, Off };

// Abstract state. The only way to create a state is init(), and the
// only way to transform it is toggle(). This mirrors TLC's closed
// state space: only Init and Next can produce states.
class State {
  public:
    // TLA+: Init == light = "off"
    static State init();

    // TLA+: Toggle == light' = IF light = "off" THEN "on" ELSE "off"
    State toggle() const;

    // Observe the light value.
    Light light() const { return light_; }

    // TLA+: TypeOK == light \in {"on", "off"}
    bool type_ok() const;

    bool operator==(const State& other) const { return light_ == other.light_; }
    bool operator!=(const State& other) const { return !(*this == other); }

  private:
    explicit State(Light l) : light_(l) {}
    Light light_;
};

} // namespace light_switch

#endif
