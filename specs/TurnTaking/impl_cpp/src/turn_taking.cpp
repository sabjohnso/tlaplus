// Two-Process Turn-Taking -- implementation derived from TurnTaking.tla

#include "turn_taking.h"

namespace turn_taking {

// TLA+: Init == pc = [i \in Procs |-> "idle"] /\ turn = 0
State State::init() { return State({Phase::Idle, Phase::Idle}, 0); }

// Helper: copy pc array with one entry changed.
// TLA+: [pc EXCEPT ![i] = v]
State State::with_pc(int i, Phase v) const {
    auto new_pc = pc_;
    new_pc[i] = v;
    return State(new_pc, turn_);
}

// TLA+: Request(i) == pc[i] = "idle"
//   /\ pc' = [pc EXCEPT ![i] = "waiting"] /\ UNCHANGED turn
std::optional<State> State::request(int i) const {
    if (pc_[i] == Phase::Idle) return with_pc(i, Phase::Waiting);
    return std::nullopt;
}

// TLA+: Enter(i) == pc[i] = "waiting" /\ turn = i
//   /\ pc' = [pc EXCEPT ![i] = "cs"] /\ UNCHANGED turn
std::optional<State> State::enter(int i) const {
    if (pc_[i] == Phase::Waiting && turn_ == i) return with_pc(i, Phase::Cs);
    return std::nullopt;
}

// TLA+: Exit(i) == pc[i] = "cs"
//   /\ pc' = [pc EXCEPT ![i] = "idle"] /\ turn' = 1 - i
std::optional<State> State::exit_cs(int i) const {
    if (pc_[i] == Phase::Cs) {
        auto new_pc = pc_;
        new_pc[i] = Phase::Idle;
        return State(new_pc, 1 - i);
    }
    return std::nullopt;
}

// TLA+: PassTurn(i) == pc[i] = "idle" /\ turn = i
//   /\ turn' = 1 - i /\ UNCHANGED pc
std::optional<State> State::pass_turn(int i) const {
    if (pc_[i] == Phase::Idle && turn_ == i) return State(pc_, 1 - i);
    return std::nullopt;
}

// TLA+: TypeOK == pc \in [Procs -> {"idle","waiting","cs"}]
//   /\ turn \in Procs
bool State::type_ok() const {
    for (auto p : pc_) {
        if (p != Phase::Idle && p != Phase::Waiting && p != Phase::Cs)
            return false;
    }
    return turn_ == 0 || turn_ == 1;
}

// TLA+: MutualExclusion ==
//   \A i, j \in Procs : (pc[i] = "cs" /\ pc[j] = "cs") => i = j
bool State::mutual_exclusion() const {
    return !(pc_[0] == Phase::Cs && pc_[1] == Phase::Cs);
}

// TLA+: TurnHolderInCS ==
//   \A i \in Procs : pc[i] = "cs" => turn = i
bool State::turn_holder_in_cs() const {
    return (pc_[0] != Phase::Cs || turn_ == 0)
        && (pc_[1] != Phase::Cs || turn_ == 1);
}

} // namespace turn_taking
