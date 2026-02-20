// Bounded Counter -- tests ported from test_bounded_counter.ml

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include <random>
#include "bounded_counter.h"

using namespace bounded_counter;

// -- Helpers --

// Build a state at a specific count by applying increment() from init().
// This is the only way to reach interior states -- mirroring TLC's reachability.
State reach(int n, int target) {
    State s = State::init(n);
    for (int i = 0; i < target; ++i) {
        auto next = s.increment();
        REQUIRE(next.has_value());
        s = *next;
    }
    return s;
}

// Apply a random action (increment or reset).
State apply_random_action(const State& s, std::mt19937& rng) {
    std::uniform_int_distribution<int> coin(0, 1);
    if (coin(rng)) {
        auto next = s.increment();
        return next.value_or(s);
    }
    return s.reset();
}

// -- Init tests (TLA+: Init == count = 0) --

TEST_CASE("init: value") {
    CHECK_EQ(State::init(5).count(), 0);
}

TEST_CASE("init: max") {
    CHECK_EQ(State::init(5).max(), 5);
}

TEST_CASE("init: type_ok") {
    CHECK(State::init(5).type_ok());
}

TEST_CASE("init: bounded") {
    CHECK(State::init(5).bounded_above());
}

// -- Increment tests (TLA+: count < N /\ count' = count + 1) --

TEST_CASE("increment: from zero") {
    auto s = State::init(5);
    auto next = s.increment();
    REQUIRE(next.has_value());
    CHECK_EQ(next->count(), 1);
}

TEST_CASE("increment: mid") {
    auto s = reach(5, 3);
    auto next = s.increment();
    REQUIRE(next.has_value());
    CHECK_EQ(next->count(), 4);
}

TEST_CASE("increment: to max") {
    auto s = reach(5, 4);
    auto next = s.increment();
    REQUIRE(next.has_value());
    CHECK_EQ(next->count(), 5);
}

TEST_CASE("increment: at max") {
    auto s = reach(5, 5);
    CHECK_FALSE(s.increment().has_value());
}

// -- Reset tests (TLA+: count' = 0) --

TEST_CASE("reset: from max") {
    CHECK_EQ(reach(5, 5).reset().count(), 0);
}

TEST_CASE("reset: from zero") {
    CHECK_EQ(State::init(5).reset().count(), 0);
}

TEST_CASE("reset: from mid") {
    CHECK_EQ(reach(5, 3).reset().count(), 0);
}

// -- Property: TypeOK holds after arbitrary action sequences --

TEST_CASE("property: TypeOK after random actions") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> n_dist(1, 20);
    std::uniform_int_distribution<int> steps_dist(0, 200);
    for (int trial = 0; trial < 2000; ++trial) {
        int n = n_dist(rng);
        int steps = steps_dist(rng);
        State s = State::init(n);
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.type_ok());
    }
}

// -- Property: BoundedAbove holds after arbitrary action sequences --

TEST_CASE("property: BoundedAbove after random actions") {
    std::mt19937 rng(123);
    std::uniform_int_distribution<int> n_dist(1, 20);
    std::uniform_int_distribution<int> steps_dist(0, 200);
    for (int trial = 0; trial < 2000; ++trial) {
        int n = n_dist(rng);
        int steps = steps_dist(rng);
        State s = State::init(n);
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.bounded_above());
    }
}

// -- Property: Increment increases count by 1 --

TEST_CASE("property: increment increases count by 1") {
    std::mt19937 rng(99);
    std::uniform_int_distribution<int> n_dist(1, 20);
    std::uniform_int_distribution<int> steps_dist(0, 200);
    for (int trial = 0; trial < 2000; ++trial) {
        int n = n_dist(rng);
        int steps = steps_dist(rng);
        State s = State::init(n);
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        auto next = s.increment();
        if (next.has_value()) {
            CHECK_EQ(next->count(), s.count() + 1);
        } else {
            CHECK_EQ(s.count(), s.max()); // guard fails iff at max
        }
    }
}
