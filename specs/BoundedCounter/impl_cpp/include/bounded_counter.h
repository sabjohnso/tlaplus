// Bounded Counter -- interface derived from BoundedCounter.tla

#ifndef BOUNDED_COUNTER_H
#define BOUNDED_COUNTER_H

#include <optional>

namespace bounded_counter {

// Abstract state. Encapsulates VARIABLE count and CONSTANT N.
// Private constructor enforces that only init() can create states
// and only increment()/reset() can transform them.
class State {
  public:
    // TLA+: Init == count = 0
    static State init(int n);

    // TLA+: Increment == /\ count < N /\ count' = count + 1
    std::optional<State> increment() const;

    // TLA+: Reset == count' = 0
    State reset() const;

    // Observe the current count.
    int count() const { return count_; }

    // Observe the maximum (CONSTANT N).
    int max() const { return n_; }

    // TLA+: TypeOK == count \in 0..N
    bool type_ok() const;

    // TLA+: BoundedAbove == count <= N
    bool bounded_above() const;

    bool operator==(const State& other) const {
        return count_ == other.count_ && n_ == other.n_;
    }

  private:
    State(int count, int n) : count_(count), n_(n) {}
    int count_;
    int n_;
};

} // namespace bounded_counter

#endif
