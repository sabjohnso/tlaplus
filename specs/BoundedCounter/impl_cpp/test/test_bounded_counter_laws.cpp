// Bounded Counter — algebraic law tests
//
// Each TEST_CASE states one algebraic law of the BoundedCounter state
// machine and verifies it exhaustively for N = 1..N_MAX and every
// reachable state (count in 0..N) for each N.
//
// Together these laws completely characterise the state machine.  You
// can derive every concrete transition that TLC discovers (at any N)
// from these equations alone.  They are the "symbolic" version of the
// TLC-generated concrete tests (which only cover N = 5).
//
// Correspondence to BoundedCounter.tla:
//
//   Law                       TLA+ Formula
//   ────────────────────────  ──────────────────────────────
//   init_count                Init == count = 0
//   increment_enablement      count < N  (Increment guard)
//   increment_effect          count' = count + 1
//   reset_effect              count' = 0
//   type_ok_inductive         INVARIANT TypeOK == count \in 0..N
//   bounded_above_inductive   INVARIANT BoundedAbove == count <= N

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include "bounded_counter.h"

using namespace bounded_counter;

static constexpr int N_MAX = 500;

// -- Law 1: Init --
// TLA+:  Init == count = 0
//
// forall n > 0:  init(n).count() = 0  /\  init(n).max() = n

TEST_CASE("law: init(n).count() = 0, init(n).max() = n") {
    for (int n = 1; n <= N_MAX; ++n) {
        CHECK(State::init(n).count() == 0);
        CHECK(State::init(n).max() == n);
    }
}

// -- Law 2: Increment enablement --
// TLA+:  Increment guard is  count < N
//
// forall reachable s:  enabled(increment, s)  <=>  s.count() < s.max()

TEST_CASE("law: increment enabled iff count < max") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 0; i <= n; ++i) {
            CHECK(s.increment().has_value() == (i < n));
            if (i < n) s = s.increment().value();
        }
    }
}

// -- Law 3: Increment effect --
// TLA+:  count' = count + 1  (when guard holds)
//
// forall reachable s where count < max:
//   increment(s).count() = s.count() + 1
//   increment(s).max()   = s.max()

TEST_CASE("law: increment advances count by 1, preserves max") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 0; i < n; ++i) {
            auto next = s.increment().value();
            CHECK(next.count() == i + 1);
            CHECK(next.max() == n);
            s = next;
        }
    }
}

// -- Law 4: Reset effect --
// TLA+:  Reset == count' = 0
//
// forall reachable s:
//   reset(s).count() = 0
//   reset(s).max()   = s.max()

TEST_CASE("law: reset sends count to 0, preserves max") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        for (int i = 0; i <= n; ++i) {
            CHECK(s.reset().count() == 0);
            CHECK(s.reset().max() == n);
            if (i < n) s = s.increment().value();
        }
    }
}

// -- Law 5: TypeOK is inductive --
// TLA+:  TypeOK == count \in 0..N
//
// Base:  type_ok(init(n))
// Step:  type_ok(s) => type_ok(increment(s)) /\ type_ok(reset(s))

TEST_CASE("law: type_ok is inductive") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        CHECK(s.type_ok());                        // base
        for (int i = 0; i <= n; ++i) {
            REQUIRE(s.type_ok());                  // inductive hypothesis
            if (auto next = s.increment())
                CHECK(next->type_ok());            // step: increment
            CHECK(s.reset().type_ok());            // step: reset
            if (i < n) s = s.increment().value();
        }
    }
}

// -- Law 6: BoundedAbove is inductive --
// TLA+:  BoundedAbove == count <= N
//
// Base:  bounded_above(init(n))
// Step:  bounded_above(s) => bounded_above(increment(s)) /\ bounded_above(reset(s))

TEST_CASE("law: bounded_above is inductive") {
    for (int n = 1; n <= N_MAX; ++n) {
        auto s = State::init(n);
        CHECK(s.bounded_above());                  // base
        for (int i = 0; i <= n; ++i) {
            REQUIRE(s.bounded_above());            // inductive hypothesis
            if (auto next = s.increment())
                CHECK(next->bounded_above());      // step: increment
            CHECK(s.reset().bounded_above());      // step: reset
            if (i < n) s = s.increment().value();
        }
    }
}
