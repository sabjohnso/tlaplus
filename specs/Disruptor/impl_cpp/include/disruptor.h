// SPMC Ring Buffer -- interface derived from Disruptor.tla

#ifndef DISRUPTOR_H
#define DISRUPTOR_H

#include <optional>
#include <vector>

namespace disruptor {

// Abstract state. Encapsulates VARIABLES buffer, published, consumed.
class State {
  public:
    // TLA+: Init == buffer = [i \in 0..BufSize-1 |-> Empty]
    //   /\ published = 0 /\ consumed = [c \in Consumers |-> 0]
    static State init(int buf_size, int num_consumers);

    // TLA+: Publish
    std::optional<State> publish(int max_events) const;

    // TLA+: Consume(c)
    std::optional<State> consume(int c) const;

    // Observe the producer cursor.
    int published() const { return published_; }

    // Observe consumer c's cursor.
    int consumed(int c) const { return consumed_[c]; }

    // Observe the value in buffer slot i.
    std::optional<int> buffer_at(int i) const { return buffer_[i]; }

    // Buffer capacity.
    int buf_size() const { return buf_size_; }

    // Number of consumers.
    int num_consumers() const { return static_cast<int>(consumed_.size()); }

    // Minimum of all consumer cursors.
    int min_consumed() const;

    // TLA+: TypeOK
    bool type_ok(int max_events) const;

    // TLA+: NoOverwrite
    bool no_overwrite() const;

    // TLA+: NoReadAhead
    bool no_read_ahead() const;

    // TLA+: ReadCorrectness
    bool read_correctness() const;

  private:
    State(std::vector<std::optional<int>> buffer, int published,
          std::vector<int> consumed, int buf_size)
        : buffer_(std::move(buffer)), published_(published),
          consumed_(std::move(consumed)), buf_size_(buf_size) {}

    int slot(int seq) const { return seq % buf_size_; }

    std::vector<std::optional<int>> buffer_;
    int published_;
    std::vector<int> consumed_;
    int buf_size_;
};

} // namespace disruptor

#endif
