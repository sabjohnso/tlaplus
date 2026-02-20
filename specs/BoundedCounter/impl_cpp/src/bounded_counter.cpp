// Bounded Counter -- implementation derived from BoundedCounter.tla

#include "bounded_counter.h"

namespace bounded_counter {

// TLA+: Init == count = 0
State State::init(int n) { return State(0, n); }

// TLA+: Increment == /\ count < N /\ count' = count + 1
std::optional<State> State::increment() const {
    if (count_ < n_) return State(count_ + 1, n_);
    return std::nullopt;
}

// TLA+: Reset == count' = 0
State State::reset() const { return State(0, n_); }

// TLA+: TypeOK == count \in 0..N
bool State::type_ok() const { return 0 <= count_ && count_ <= n_; }

// TLA+: BoundedAbove == count <= N
bool State::bounded_above() const { return count_ <= n_; }

} // namespace bounded_counter
