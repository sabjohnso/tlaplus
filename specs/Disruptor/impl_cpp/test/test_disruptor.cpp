// SPMC Ring Buffer -- tests ported from test_disruptor.ml

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <doctest/doctest.h>
#include <random>
#include "disruptor.h"

using namespace disruptor;

// -- Helpers --

// Standard test parameters: BufSize=3, NumConsumers=2, MaxEvents=6.
static State s0() { return State::init(3, 2); }
static constexpr int max_events = 6;

// Apply a publish, failing if it returns None.
State must_publish(const char* msg, const State& s) {
    auto next = s.publish(max_events);
    INFO(msg);
    REQUIRE(next.has_value());
    return *next;
}

// Apply a consume, failing if it returns None.
State must_consume(const char* msg, const State& s, int c) {
    auto next = s.consume(c);
    INFO(msg);
    REQUIRE(next.has_value());
    return *next;
}

// Random action generation for property tests.
State apply_random_action(const State& s, std::mt19937& rng) {
    int nc = s.num_consumers();
    std::uniform_int_distribution<int> dist(0, nc);
    int choice = dist(rng);
    if (choice == 0) {
        auto next = s.publish(max_events);
        return next.value_or(s);
    }
    auto next = s.consume(choice - 1);
    return next.value_or(s);
}

// -- Init tests --

TEST_CASE("init: published") {
    CHECK_EQ(s0().published(), 0);
}

TEST_CASE("init: consumed") {
    CHECK_EQ(s0().consumed(0), 0);
    CHECK_EQ(s0().consumed(1), 0);
}

TEST_CASE("init: buffer empty") {
    CHECK_EQ(s0().buffer_at(0), std::nullopt);
    CHECK_EQ(s0().buffer_at(1), std::nullopt);
    CHECK_EQ(s0().buffer_at(2), std::nullopt);
}

TEST_CASE("init: type_ok") {
    CHECK(s0().type_ok(max_events));
}

TEST_CASE("init: no_overwrite") {
    CHECK(s0().no_overwrite());
}

TEST_CASE("init: no_read_ahead") {
    CHECK(s0().no_read_ahead());
}

TEST_CASE("init: read_correctness") {
    CHECK(s0().read_correctness());
}

// -- Publish tests --

TEST_CASE("publish: empty buffer") {
    auto s = must_publish("pub 0", s0());
    CHECK_EQ(s.published(), 1);
    CHECK_EQ(s.buffer_at(0), std::optional<int>(0));
    CHECK_EQ(s.buffer_at(1), std::nullopt);
    CHECK_EQ(s.consumed(0), 0);
}

TEST_CASE("publish: partial fill") {
    auto s = must_publish("pub 0", s0());
    s = must_publish("pub 1", s);
    CHECK_EQ(s.published(), 2);
    CHECK_EQ(s.buffer_at(0), std::optional<int>(0));
    CHECK_EQ(s.buffer_at(1), std::optional<int>(1));
    CHECK_EQ(s.buffer_at(2), std::nullopt);
}

TEST_CASE("publish: fills buffer") {
    auto s = must_publish("pub 0", s0());
    s = must_publish("pub 1", s);
    s = must_publish("pub 2", s);
    CHECK_EQ(s.published(), 3);
    CHECK_EQ(s.buffer_at(0), std::optional<int>(0));
    CHECK_EQ(s.buffer_at(1), std::optional<int>(1));
    CHECK_EQ(s.buffer_at(2), std::optional<int>(2));
}

TEST_CASE("publish: blocked when full") {
    auto s = must_publish("pub 0", s0());
    s = must_publish("pub 1", s);
    s = must_publish("pub 2", s);
    CHECK_FALSE(s.publish(max_events).has_value());
}

// -- Consume tests --

TEST_CASE("consume: available") {
    auto s = must_publish("pub 0", s0());
    s = must_consume("con 0", s, 0);
    CHECK_EQ(s.consumed(0), 1);
    CHECK_EQ(s.consumed(1), 0);
    CHECK_EQ(s.published(), 1);
}

TEST_CASE("consume: nothing to read") {
    CHECK_FALSE(s0().consume(0).has_value());
}

TEST_CASE("consume: two independent") {
    auto s = must_publish("pub 0", s0());
    s = must_consume("con 0", s, 0);
    s = must_consume("con 1", s, 1);
    CHECK_EQ(s.consumed(0), 1);
    CHECK_EQ(s.consumed(1), 1);
}

// -- Scenario: two consumers at different speeds with wrap-around --

TEST_CASE("scenario: wrap-around") {
    auto s = s0();
    // Fill buffer: publish 0,1,2
    s = must_publish("pub 0", s);
    s = must_publish("pub 1", s);
    s = must_publish("pub 2", s);
    // Buffer full. Consumer 0 reads all 3.
    s = must_consume("con0 read 0", s, 0);
    s = must_consume("con0 read 1", s, 0);
    s = must_consume("con0 read 2", s, 0);
    // Still blocked: consumer 1 at 0, published=3, gap=3=BufSize
    CHECK_FALSE(s.publish(max_events).has_value());
    // Consumer 1 reads one event -> gap drops to 2
    s = must_consume("con1 read 0", s, 1);
    // Now producer can write: published=3 -> slot 0, wrapping around
    s = must_publish("pub 3", s);
    CHECK_EQ(s.buffer_at(0), std::optional<int>(3));
    CHECK_EQ(s.published(), 4);
    // Consumer 1 catches up more
    s = must_consume("con1 read 1", s, 1);
    s = must_consume("con1 read 2", s, 1);
    // Producer writes events 4 and 5
    s = must_publish("pub 4", s);
    s = must_publish("pub 5", s);
    CHECK_EQ(s.published(), 6);
    // All published. Consumer 0 reads remaining 3.
    s = must_consume("con0 read 3", s, 0);
    s = must_consume("con0 read 4", s, 0);
    s = must_consume("con0 read 5", s, 0);
    // Consumer 1 reads remaining 3.
    s = must_consume("con1 read 3", s, 1);
    s = must_consume("con1 read 4", s, 1);
    s = must_consume("con1 read 5", s, 1);
    CHECK_EQ(s.consumed(0), 6);
    CHECK_EQ(s.consumed(1), 6);
}

// -- Property: TypeOK after random actions --

TEST_CASE("property: TypeOK after random actions") {
    std::mt19937 rng(42);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = s0();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.type_ok(max_events));
    }
}

// -- Property: NoOverwrite after random actions --

TEST_CASE("property: NoOverwrite after random actions") {
    std::mt19937 rng(123);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = s0();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.no_overwrite());
    }
}

// -- Property: NoReadAhead after random actions --

TEST_CASE("property: NoReadAhead after random actions") {
    std::mt19937 rng(99);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = s0();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.no_read_ahead());
    }
}

// -- Property: ReadCorrectness after random actions --

TEST_CASE("property: ReadCorrectness after random actions") {
    std::mt19937 rng(77);
    std::uniform_int_distribution<int> steps_dist(0, 300);
    for (int trial = 0; trial < 3000; ++trial) {
        int steps = steps_dist(rng);
        State s = s0();
        for (int i = 0; i < steps; ++i) s = apply_random_action(s, rng);
        CHECK(s.read_correctness());
    }
}
