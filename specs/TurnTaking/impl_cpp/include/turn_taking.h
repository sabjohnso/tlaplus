// Two-Process Turn-Taking -- interface derived from TurnTaking.tla

#ifndef TURN_TAKING_H
#define TURN_TAKING_H

#include <array>
#include <optional>

namespace turn_taking {

// Per-process phase.
enum class Phase { Idle, Waiting, Cs };

// Abstract state. Encapsulates VARIABLES pc, turn.
class State {
  public:
    // TLA+: Init == pc = [i \in Procs |-> "idle"] /\ turn = 0
    static State init();

    // TLA+: Request(i) == pc[i] = "idle"
    //   /\ pc' = [pc EXCEPT ![i] = "waiting"] /\ UNCHANGED turn
    std::optional<State> request(int i) const;

    // TLA+: Enter(i) == pc[i] = "waiting" /\ turn = i
    //   /\ pc' = [pc EXCEPT ![i] = "cs"] /\ UNCHANGED turn
    std::optional<State> enter(int i) const;

    // TLA+: Exit(i) == pc[i] = "cs"
    //   /\ pc' = [pc EXCEPT ![i] = "idle"] /\ turn' = 1 - i
    std::optional<State> exit_cs(int i) const;

    // TLA+: PassTurn(i) == pc[i] = "idle" /\ turn = i
    //   /\ turn' = 1 - i /\ UNCHANGED pc
    std::optional<State> pass_turn(int i) const;

    // Observe the phase of process i.
    Phase pc(int i) const { return pc_[i]; }

    // Observe whose turn it is.
    int turn() const { return turn_; }

    // TLA+: TypeOK
    bool type_ok() const;

    // TLA+: MutualExclusion
    bool mutual_exclusion() const;

    // TLA+: TurnHolderInCS
    bool turn_holder_in_cs() const;

    bool operator==(const State& other) const {
        return pc_ == other.pc_ && turn_ == other.turn_;
    }

  private:
    State(std::array<Phase, 2> pc, int turn) : pc_(pc), turn_(turn) {}
    State with_pc(int i, Phase v) const;

    std::array<Phase, 2> pc_;
    int turn_;
};

} // namespace turn_taking

#endif
