// SPMC Ring Buffer -- implementation derived from Disruptor.tla

#include "disruptor.h"

#include <algorithm>

namespace disruptor {

// TLA+: Init == buffer = [i \in 0..BufSize-1 |-> Empty]
//   /\ published = 0 /\ consumed = [c \in Consumers |-> 0]
State State::init(int buf_size, int num_consumers) {
    return State(
        std::vector<std::optional<int>>(buf_size, std::nullopt),
        0,
        std::vector<int>(num_consumers, 0),
        buf_size
    );
}

// TLA+: MinConsumed == CHOOSE x \in S : \A y \in S : x <= y
int State::min_consumed() const {
    return *std::min_element(consumed_.begin(), consumed_.end());
}

// TLA+: Publish == /\ published < MaxEvents
//   /\ published - MinConsumed < BufSize
//   /\ buffer' = [buffer EXCEPT ![Slot(published)] = published]
//   /\ published' = published + 1 /\ UNCHANGED consumed
std::optional<State> State::publish(int max_events) const {
    if (published_ < max_events && published_ - min_consumed() < buf_size_) {
        auto buf = buffer_;
        buf[slot(published_)] = published_;
        return State(std::move(buf), published_ + 1, consumed_, buf_size_);
    }
    return std::nullopt;
}

// TLA+: Consume(c) == /\ consumed[c] < published
//   /\ consumed' = [consumed EXCEPT ![c] = consumed[c] + 1]
//   /\ UNCHANGED <<buffer, published>>
std::optional<State> State::consume(int c) const {
    if (consumed_[c] < published_) {
        auto cons = consumed_;
        cons[c] += 1;
        return State(buffer_, published_, std::move(cons), buf_size_);
    }
    return std::nullopt;
}

// TLA+: TypeOK == buffer \in [0..BufSize-1 -> 0..MaxEvents]
//   /\ published \in 0..MaxEvents
//   /\ consumed \in [Consumers -> 0..MaxEvents]
bool State::type_ok(int max_events) const {
    if (static_cast<int>(buffer_.size()) != buf_size_) return false;
    for (auto& v : buffer_) {
        if (v.has_value() && (*v < 0 || *v >= max_events)) return false;
    }
    if (published_ < 0 || published_ > max_events) return false;
    for (auto c : consumed_) {
        if (c < 0 || c > max_events) return false;
    }
    return true;
}

// TLA+: NoOverwrite == \A c \in Consumers : published - consumed[c] <= BufSize
bool State::no_overwrite() const {
    return std::all_of(consumed_.begin(), consumed_.end(),
        [this](int c) { return published_ - c <= buf_size_; });
}

// TLA+: NoReadAhead == \A c \in Consumers : consumed[c] <= published
bool State::no_read_ahead() const {
    return std::all_of(consumed_.begin(), consumed_.end(),
        [this](int c) { return c <= published_; });
}

// TLA+: ReadCorrectness ==
//   published > 0 =>
//     \A seq \in MinConsumed .. published - 1 :
//       buffer[Slot(seq)] = seq
bool State::read_correctness() const {
    if (published_ == 0) return true;
    int mc = min_consumed();
    for (int seq = mc; seq < published_; ++seq) {
        if (buffer_[slot(seq)] != std::optional<int>(seq)) return false;
    }
    return true;
}

} // namespace disruptor
