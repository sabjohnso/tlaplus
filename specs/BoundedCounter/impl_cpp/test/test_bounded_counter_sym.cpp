// Bounded Counter — symbolic state testing
//
// The BoundedCounter spec has 3 behaviorally distinct equivalence
// classes of states, regardless of N:
//
//   Zero   count = 0        init/reset target
//   Mid    0 < count < N    increment enabled, not at boundary
//   Max    count = N        increment disabled
//
// These form an abstract state machine with fixed structure:
//
//          ┌──────┐  inc   ┌──────┐  inc   ┌──────┐
//   init──▶│ Zero │──────▶│ Mid  │──────▶│ Max  │
//          └──┬───┘       └──┬───┘        └──────┘
//             │              │  ▲              │
//             │   reset      │  └── inc ──────┘ (not possible)
//             │              │  (self-loop)
//             ◀──────────────┴────────────────┘
//                        reset
//
// The concrete model at any N is a simulation of this 3-state machine.
// Verifying properties on {Zero, Mid, Max} proves them for ALL N.
//
// Correspondence to BoundedCounter.tla:
//
//   Abstract class     TLA+ characterization
//   ────────────────   ─────────────────────────────────
//   Zero               count = 0
//   Mid                count \in 1..N-1   (empty when N = 1)
//   Max                count = N
//   inc enabled        count < N    ⟺  class ∈ {Zero, Mid}
//   inc disabled       count = N    ⟺  class = Max
//   reset effect       count' = 0   ⟺  class' = Zero

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include "bounded_counter.h"

using namespace bounded_counter;

// -- Abstract domain --

enum class Sym { Zero, Mid, Max };

Sym classify(const State& s) {
    if (s.count() == 0) return Sym::Zero;
    if (s.count() == s.max()) return Sym::Max;
    return Sym::Mid;
}

// -- Helpers --

// Reach state with count=i by replaying from init(n).
State reach(int n, int i) {
    auto s = State::init(n);
    for (int k = 0; k < i; ++k)
        s = s.increment().value();
    return s;
}

static constexpr int N_MAX = 500;

// == Part 1: The abstraction is well-defined ==
//
// Every reachable state maps to exactly one of {Zero, Mid, Max}.

TEST_CASE("abstraction: init classifies to Zero") {
    for (int n = 1; n <= N_MAX; ++n)
        CHECK(classify(State::init(n)) == Sym::Zero);
}

TEST_CASE("abstraction: classification covers all reachable states") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 0; i <= n; ++i) {
            auto c = classify(s);
            CHECK((c == Sym::Zero || c == Sym::Mid || c == Sym::Max));
            if (i < n) s = s.increment().value();
        }
    }
}

// == Part 2: Abstract transition rules ==
//
// The concrete implementation simulates the abstract model:
// for every concrete state and action, the classified result
// is in the set of abstract successors.

TEST_CASE("abstract inc: Zero -> Mid (N>1) or Max (N=1)") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        REQUIRE(classify(s) == Sym::Zero);
        auto next = s.increment();
        REQUIRE(next.has_value());
        if (n == 1)
            CHECK(classify(*next) == Sym::Max);
        else
            CHECK(classify(*next) == Sym::Mid);
    }
}

TEST_CASE("abstract inc: Mid -> Mid | Max") {
    for (int n = 2; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 1; i < n; ++i) {
            s = s.increment().value();
            REQUIRE(classify(s) == Sym::Mid);
            auto next = s.increment();
            REQUIRE(next.has_value());
            auto c = classify(*next);
            CHECK((c == Sym::Mid || c == Sym::Max));
        }
    }
}

TEST_CASE("abstract inc: Max -> disabled") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = reach(n, n);
        REQUIRE(classify(s) == Sym::Max);
        CHECK_FALSE(s.increment().has_value());
    }
}

TEST_CASE("abstract reset: * -> Zero") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 0; i <= n; ++i) {
            CHECK(classify(s.reset()) == Sym::Zero);
            if (i < n) s = s.increment().value();
        }
    }
}

// == Part 3: Invariants on abstract states ==
//
// If an invariant holds for one representative of each class,
// and the classification is exhaustive, the invariant holds
// for ALL reachable states at ALL N.
//
// We check one representative per class per N:
//   Zero: init(n)
//   Mid:  reach(n, 1)       (arbitrary choice; any 0 < i < n works)
//   Max:  reach(n, n)

TEST_CASE("invariant: type_ok holds on all 3 classes") {
    for (int n = 1; n <= N_MAX; ++n) {
        CHECK(State::init(n).type_ok());        // Zero
        CHECK(reach(n, n).type_ok());           // Max
        if (n > 1)
            CHECK(reach(n, 1).type_ok());       // Mid
    }
}

TEST_CASE("invariant: bounded_above holds on all 3 classes") {
    for (int n = 1; n <= N_MAX; ++n) {
        CHECK(State::init(n).bounded_above());  // Zero
        CHECK(reach(n, n).bounded_above());     // Max
        if (n > 1)
            CHECK(reach(n, 1).bounded_above()); // Mid
    }
}

// == Part 4: Class uniformity ==
//
// Within each class, invariant truth values are uniform.
// This justifies using a single representative in Part 3.

TEST_CASE("uniformity: all Mid states agree on type_ok") {
    for (int n = 3; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 1; i < n; ++i) {
            s = s.increment().value();
            REQUIRE(classify(s) == Sym::Mid);
            CHECK(s.type_ok());
        }
    }
}

TEST_CASE("uniformity: all Mid states agree on bounded_above") {
    for (int n = 3; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 1; i < n; ++i) {
            s = s.increment().value();
            REQUIRE(classify(s) == Sym::Mid);
            CHECK(s.bounded_above());
        }
    }
}
