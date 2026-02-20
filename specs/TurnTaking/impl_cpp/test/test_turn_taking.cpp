// Two-Process Turn-Taking -- tests ported from test_turn_taking.ml

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include <random>
#include <functional>
#include "turn_taking.h"

using namespace turn_taking;

// -- Helpers --

const char* phase_to_string(Phase p) {
    switch (p) {
        case Phase::Idle: return "idle";
        case Phase::Waiting: return "waiting";
        case Phase::Cs: return "cs";
    }
    return "?";
}

void check_pc(const char* msg, int proc, const char* expected, const State& s) {
    INFO(msg);
    CHECK_EQ(std::string(phase_to_string(s.pc(proc))), std::string(expected));
}

void check_turn(const char* msg, int expected, const State& s) {
    INFO(msg);
    CHECK_EQ(s.turn(), expected);
}

// Apply an action, failing the test if it returns None.
State must(const char* msg,
           std::optional<State>(State::*f)(int) const,
           const State& s, int i) {
    auto result = (s.*f)(i);
    INFO(msg);
    REQUIRE(result.has_value());
    return *result;
}

// Assert an action returns None.
void must_fail(const char* msg,
               std::optional<State>(State::*f)(int) const,
               const State& s, int i) {
    INFO(msg);
    CHECK_FALSE((s.*f)(i).has_value());
}

// All guarded actions for random trace generation.
using GuardedAction = std::optional<State>(State::*)(int) const;
GuardedAction guarded_actions[] = {
    &State::request, &State::enter, &State::exit_cs, &State::pass_turn
};

State apply_random_action(const State& s, std::mt19937& rng) {
    std::uniform_int_distribution<int> action_dist(0, 3);
    std::uniform_int_distribution<int> proc_dist(0, 1);
    int ai = action_dist(rng);
    int pi = proc_dist(rng);
    auto result = (s.*guarded_actions[ai])(pi);
    return result.value_or(s);
}

// -- Init tests --

TEST_CASE("init: pc") {
    check_pc("proc 0 idle", 0, "idle", State::init());
    check_pc("proc 1 idle", 1, "idle", State::init());
}

TEST_CASE("init: turn") {
    check_turn("turn starts at 0", 0, State::init());
}

TEST_CASE("init: type_ok") {
    CHECK(State::init().type_ok());
}

TEST_CASE("init: mutex") {
    CHECK(State::init().mutual_exclusion());
}

// -- Request tests --

TEST_CASE("request: idle") {
    auto s = must("request 0", &State::request, State::init(), 0);
    check_pc("0 waiting", 0, "waiting", s);
    check_pc("1 unchanged", 1, "idle", s);
    check_turn("turn unchanged", 0, s);
}

TEST_CASE("request: not idle") {
    auto s = must("request 0", &State::request, State::init(), 0);
    must_fail("request 0 again", &State::request, s, 0);
}

// -- Enter tests --

TEST_CASE("enter: with turn") {
    auto s = must("request 0", &State::request, State::init(), 0);
    s = must("enter 0", &State::enter, s, 0);
    check_pc("0 in cs", 0, "cs", s);
    check_turn("turn still 0", 0, s);
}

TEST_CASE("enter: without turn") {
    auto s = must("request 1", &State::request, State::init(), 1);
    must_fail("enter 1 no turn", &State::enter, s, 1);
}

TEST_CASE("enter: not waiting") {
    must_fail("enter idle", &State::enter, State::init(), 0);
}

// -- Exit tests --

TEST_CASE("exit: passes turn") {
    auto s = must("request 0", &State::request, State::init(), 0);
    s = must("enter 0", &State::enter, s, 0);
    s = must("exit 0", &State::exit_cs, s, 0);
    check_pc("0 idle", 0, "idle", s);
    check_turn("turn now 1", 1, s);
}

TEST_CASE("exit: not in cs") {
    must_fail("exit idle", &State::exit_cs, State::init(), 0);
}

// -- PassTurn tests --

TEST_CASE("pass_turn: idle holder") {
    auto s = must("pass 0", &State::pass_turn, State::init(), 0);
    check_turn("turn now 1", 1, s);
    check_pc("0 still idle", 0, "idle", s);
}

TEST_CASE("pass_turn: not holder") {
    must_fail("pass 1 no turn", &State::pass_turn, State::init(), 1);
}

TEST_CASE("pass_turn: not idle") {
    auto s = must("request 0", &State::request, State::init(), 0);
    must_fail("pass waiting", &State::pass_turn, s, 0);
}

// -- Full scenario: both processes take turns --

TEST_CASE("scenario: full round") {
    auto s = State::init();                              // idle,idle  turn=0
    s = must("req 0",  &State::request,  s, 0);         // wait,idle  turn=0
    s = must("req 1",  &State::request,  s, 1);         // wait,wait  turn=0
    s = must("ent 0",  &State::enter,    s, 0);         // cs,wait    turn=0
    s = must("exit 0", &State::exit_cs,  s, 0);         // idle,wait  turn=1
    s = must("ent 1",  &State::enter,    s, 1);         // idle,cs    turn=1
    s = must("exit 1", &State::exit_cs,  s, 1);         // idle,idle  turn=0
    check_pc("0 idle", 0, "idle", s);
    check_pc("1 idle", 1, "idle", s);
    check_turn("back to 0", 0, s);
}

// -- Property: TypeOK after random actions --

TEST_CASE("property: TypeOK after random actions") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = State::init();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.type_ok());
    }
}

// -- Property: MutualExclusion after random actions --

TEST_CASE("property: MutualExclusion after random actions") {
    std::mt19937 rng(123);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = State::init();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.mutual_exclusion());
    }
}

// -- Property: TurnHolderInCS after random actions --

TEST_CASE("property: TurnHolderInCS after random actions") {
    std::mt19937 rng(99);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = State::init();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.turn_holder_in_cs());
    }
}
