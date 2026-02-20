// Light Switch -- tests ported from test_light_switch.ml
//
// All states are reached through init() and toggle() only.
// No direct construction of State -- the state space is closed.

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include <random>
#include "light_switch.h"

using namespace light_switch;

// -- Init tests (TLA+: Init == light = "off") --

TEST_CASE("init: value") {
    CHECK(State::init().light() == Light::Off);
}

TEST_CASE("init: type_ok") {
    CHECK(State::init().type_ok());
}

// -- Toggle tests (TLA+: Toggle == light' = IF ...) --

TEST_CASE("toggle: off -> on") {
    // init() gives Off; toggling gives On
    CHECK(State::init().toggle().light() == Light::On);
}

TEST_CASE("toggle: on -> off") {
    // toggle(init()) gives On; toggling again gives Off
    CHECK(State::init().toggle().toggle().light() == Light::Off);
}

TEST_CASE("toggle: roundtrip") {
    CHECK(State::init().toggle().toggle() == State::init());
}

// -- TypeOK tests --

TEST_CASE("type_ok: on") {
    CHECK(State::init().toggle().type_ok());
}

TEST_CASE("type_ok: off") {
    CHECK(State::init().type_ok());
}

// -- Property: TypeOK holds after arbitrary toggle sequences --

TEST_CASE("property: TypeOK after random toggles") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> dist(0, 100);
    for (int trial = 0; trial < 1000; ++trial) {
        int n = dist(rng);
        State s = State::init();
        for (int i = 0; i < n; ++i) s = s.toggle();
        CHECK(s.type_ok());
    }
}

// -- Property: Toggle is an involution (toggle . toggle = id) --

TEST_CASE("property: toggle is an involution") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> dist(0, 100);
    for (int trial = 0; trial < 1000; ++trial) {
        int n = dist(rng);
        State s = State::init();
        for (int i = 0; i < n; ++i) s = s.toggle();
        CHECK(s.toggle().toggle() == s);
    }
}
