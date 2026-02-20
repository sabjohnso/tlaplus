// Die Hard Water Jugs -- tests ported from test_die_hard.ml

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include <random>
#include <functional>
#include "die_hard.h"

using namespace die_hard;

// -- Helpers --

void check_jugs(const char* msg, int exp_small, int exp_big, const State& s) {
    INFO(msg);
    CHECK_EQ(s.small(), exp_small);
    CHECK_EQ(s.big(), exp_big);
}

using Action = std::function<State(const State&)>;

Action actions[] = {
    [](const State& s) { return s.fill_small(); },
    [](const State& s) { return s.fill_big(); },
    [](const State& s) { return s.empty_small(); },
    [](const State& s) { return s.empty_big(); },
    [](const State& s) { return s.small_to_big(); },
    [](const State& s) { return s.big_to_small(); },
};

// -- Init tests --

TEST_CASE("init: value") {
    check_jugs("init", 0, 0, State::init());
}

TEST_CASE("init: type_ok") {
    CHECK(State::init().type_ok());
}

// -- Fill tests --

TEST_CASE("fill: small") {
    check_jugs("fill small", small_cap, 0, State::init().fill_small());
}

TEST_CASE("fill: big") {
    check_jugs("fill big", 0, big_cap, State::init().fill_big());
}

// -- Empty tests --

TEST_CASE("empty: small") {
    check_jugs("empty small", 0, 0,
               State::init().fill_small().empty_small());
}

TEST_CASE("empty: big") {
    check_jugs("empty big", 0, 0,
               State::init().fill_big().empty_big());
}

// -- Pour tests --

TEST_CASE("pour: s->b all fits") {
    // small=3, big=0 -> small=0, big=3
    check_jugs("s->b all fits", 0, 3,
               State::init().fill_small().small_to_big());
}

TEST_CASE("pour: s->b partial") {
    // Build small=3, big=3 -> small=1, big=5
    auto s = State::init().fill_small().small_to_big(); // (0,3)
    s = s.fill_small();                                  // (3,3)
    check_jugs("s->b partial", 1, 5, s.small_to_big());
}

TEST_CASE("pour: b->s all fits") {
    // small=0, big=2 -> small=2, big=0
    auto s = State::init().fill_big().big_to_small(); // (3,2)
    s = s.empty_small();                               // (0,2)
    check_jugs("b->s all fits", 2, 0, s.big_to_small());
}

TEST_CASE("pour: b->s partial") {
    // small=0, big=5 -> small=3, big=2
    check_jugs("b->s partial", 3, 2,
               State::init().fill_big().big_to_small());
}

// -- Conservation: total water is preserved across pours --

TEST_CASE("conservation: s->b") {
    auto s = State::init().fill_small().fill_big().empty_big(); // (3,0)
    auto s2 = s.small_to_big();
    CHECK_EQ(s.small() + s.big(), s2.small() + s2.big());
}

TEST_CASE("conservation: b->s") {
    auto s = State::init().fill_big(); // (0,5)
    auto s2 = s.big_to_small();
    CHECK_EQ(s.small() + s.big(), s2.small() + s2.big());
}

// -- The known solution (from TLC counterexample) --

TEST_CASE("solution: TLC trace") {
    auto s = State::init();            // (0,0)
    s = s.fill_big();                  // (0,5)
    s = s.big_to_small();              // (3,2)
    s = s.empty_small();               // (0,2)
    s = s.big_to_small();              // (2,0)
    s = s.fill_big();                  // (2,5)
    s = s.big_to_small();              // (3,4)
    CHECK_FALSE(s.not_solved());
    check_jugs("solution", 3, 4, s);
}

// -- Property: TypeOK after arbitrary action sequences --

TEST_CASE("property: TypeOK after random actions") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> steps_dist(0, 200);
    std::uniform_int_distribution<int> action_dist(0, 5);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = State::init();
        for (int i = 0; i < steps; ++i) {
            s = actions[action_dist(rng)](s);
        }
        CHECK(s.type_ok());
    }
}

// -- Property: water conservation on pours --

TEST_CASE("property: pours conserve water") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> steps_dist(0, 200);
    std::uniform_int_distribution<int> action_dist(0, 5);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = State::init();
        for (int i = 0; i < steps; ++i) {
            s = actions[action_dist(rng)](s);
        }
        int before = s.small() + s.big();
        auto stb = s.small_to_big();
        auto bts = s.big_to_small();
        CHECK_EQ(before, stb.small() + stb.big());
        CHECK_EQ(before, bts.small() + bts.big());
    }
}
