# Step definitions for Disruptor.feature
#
# Contains a small Disruptor class mirroring the TLA+ spec, plus all
# Given/When/Then implementations.  The class structure follows the same
# decomposition as the OCaml implementation (disruptor.ml) and maps
# directly to the TLA+ operators in Disruptor.tla.

from behave import given, when, then


# ---------------------------------------------------------------------------
# Disruptor model — mirrors Disruptor.tla
# ---------------------------------------------------------------------------

class Disruptor:
    """SPMC ring buffer model matching the TLA+ specification.

    TLA+ VARIABLES: buffer, published, consumed
    TLA+ CONSTANTS: BufSize, NumConsumers, MaxEvents
    """

    def __init__(self, buf_size, num_consumers, max_events):
        self.buf_size = buf_size
        self.num_consumers = num_consumers
        self.max_events = max_events
        # TLA+: Init
        self.buffer = [max_events] * buf_size  # Empty sentinel = MaxEvents
        self.published = 0
        self.consumed = [0] * num_consumers

    # -- Derived operators --------------------------------------------------

    def min_consumed(self):
        """TLA+: MinConsumed == CHOOSE x \\in {consumed[c] : c \\in Consumers}
                                   : \\A y \\in ... : x <= y"""
        return min(self.consumed)

    def slot(self, seq):
        """TLA+: Slot(seq) == seq % BufSize"""
        return seq % self.buf_size

    # -- Guards -------------------------------------------------------------

    def can_publish(self):
        """True when the Publish action's guard is satisfied."""
        return (self.published < self.max_events
                and self.published - self.min_consumed() < self.buf_size)

    def can_consume(self, c):
        """True when the Consume(c) action's guard is satisfied."""
        return self.consumed[c] < self.published

    # -- Actions ------------------------------------------------------------

    def publish(self):
        """TLA+: Publish — write next event into the ring buffer."""
        assert self.can_publish(), "Publish guard failed"
        self.buffer[self.slot(self.published)] = self.published
        self.published += 1

    def consume(self, c):
        """TLA+: Consume(c) — advance consumer c past one event."""
        assert self.can_consume(c), f"Consume({c}) guard failed"
        self.consumed[c] += 1

    # -- Invariants ---------------------------------------------------------

    def type_ok(self):
        """TLA+: TypeOK"""
        return (len(self.buffer) == self.buf_size
                and all(0 <= v <= self.max_events for v in self.buffer)
                and 0 <= self.published <= self.max_events
                and all(0 <= c <= self.max_events for c in self.consumed))

    def no_overwrite(self):
        """TLA+: NoOverwrite"""
        return all(self.published - c <= self.buf_size for c in self.consumed)

    def no_read_ahead(self):
        """TLA+: NoReadAhead"""
        return all(c <= self.published for c in self.consumed)

    def read_correctness(self):
        """TLA+: ReadCorrectness"""
        if self.published == 0:
            return True
        mc = self.min_consumed()
        return all(self.buffer[self.slot(seq)] == seq
                   for seq in range(mc, self.published))


# ---------------------------------------------------------------------------
# Helper: get or create the Disruptor instance on the context
# ---------------------------------------------------------------------------

def get_disruptor(context):
    """Return the current Disruptor instance, creating one if needed."""
    if not hasattr(context, 'disruptor'):
        context.disruptor = Disruptor(
            context.buf_size, context.num_consumers, context.max_events)
    return context.disruptor


# ---------------------------------------------------------------------------
# Background steps
# ---------------------------------------------------------------------------

@given('a ring buffer of size {n:d}')
def step_ring_buffer_size(context, n):
    context.buf_size = n


@given('{n:d} independent consumers')
def step_num_consumers(context, n):
    context.num_consumers = n


@given('a maximum of {n:d} events to produce')
def step_max_events(context, n):
    context.max_events = n


@given('the buffer is initialized with all slots empty')
def step_buffer_initialized(context):
    context.disruptor = Disruptor(
        context.buf_size, context.num_consumers, context.max_events)
    d = context.disruptor
    assert all(v == d.max_events for v in d.buffer)


@given('the producer cursor published is 0')
def step_published_is_zero(context):
    assert get_disruptor(context).published == 0


@given('every consumer cursor consumed is 0')
def step_all_consumed_zero(context):
    d = get_disruptor(context)
    assert all(c == 0 for c in d.consumed)


# ---------------------------------------------------------------------------
# Publish action steps
# ---------------------------------------------------------------------------

@given('the producer has not yet published MaxEvents events')
def step_not_yet_max_published(context):
    d = get_disruptor(context)
    assert d.published < d.max_events


@given('the gap between published and the slowest consumer is less than BufSize')
def step_gap_less_than_bufsize(context):
    d = get_disruptor(context)
    assert d.published - d.min_consumed() < d.buf_size


@when('the producer publishes an event')
def step_publish_one(context):
    d = get_disruptor(context)
    context.pre_published = d.published
    context.pre_consumed = list(d.consumed)
    d.publish()


@then('the buffer slot at published mod BufSize holds the sequence number')
def step_buffer_slot_holds_seq(context):
    d = get_disruptor(context)
    seq = context.pre_published
    assert d.buffer[d.slot(seq)] == seq


@then('published is incremented by 1')
def step_published_incremented(context):
    d = get_disruptor(context)
    assert d.published == context.pre_published + 1


@then('all consumer cursors are unchanged')
def step_consumed_unchanged(context):
    d = get_disruptor(context)
    assert d.consumed == context.pre_consumed


# ---------------------------------------------------------------------------
# Publish guard steps
# ---------------------------------------------------------------------------

@given('every consumer cursor equals 0')
def step_every_consumer_zero(context):
    d = get_disruptor(context)
    assert all(c == 0 for c in d.consumed)


@given('published equals BufSize')
def step_published_equals_bufsize(context):
    d = get_disruptor(context)
    # Drive state: publish BufSize events from init
    while d.published < d.buf_size:
        d.publish()
    assert d.published == d.buf_size


@given('published equals MaxEvents')
def step_published_equals_maxevents(context):
    d = get_disruptor(context)
    # Drive state: publish all events, consuming as needed to unblock
    while d.published < d.max_events:
        if d.can_publish():
            d.publish()
        else:
            for c in range(d.num_consumers):
                if d.can_consume(c):
                    d.consume(c)
    assert d.published == d.max_events


@then('the producer cannot publish')
def step_cannot_publish(context):
    d = get_disruptor(context)
    assert not d.can_publish()


# ---------------------------------------------------------------------------
# Consume action steps
# ---------------------------------------------------------------------------

@given('consumer {c:d} has not yet consumed all published events')
def step_consumer_behind_published(context, c):
    d = get_disruptor(context)
    # Ensure there's something to consume: publish one event if needed
    if d.published == 0:
        d.publish()
    assert d.can_consume(c)


@when('consumer {c:d} consumes an event')
def step_consume_one(context, c):
    d = get_disruptor(context)
    context.pre_consumed_c = d.consumed[c]
    context.pre_buffer = list(d.buffer)
    context.pre_published_consume = d.published
    d.consume(c)


@then('the cursor for consumer {c:d} is incremented by 1')
def step_cursor_incremented(context, c):
    d = get_disruptor(context)
    assert d.consumed[c] == context.pre_consumed_c + 1


@then('the buffer is unchanged')
def step_buffer_unchanged(context):
    d = get_disruptor(context)
    assert d.buffer == context.pre_buffer


@then('published is unchanged')
def step_published_unchanged(context):
    d = get_disruptor(context)
    assert d.published == context.pre_published_consume


# ---------------------------------------------------------------------------
# Consume guard steps
# ---------------------------------------------------------------------------

@given('consumer {c:d} has consumed equal to published')
def step_consumer_caught_up(context, c):
    d = get_disruptor(context)
    # In init state, consumed[c] == published == 0
    assert d.consumed[c] == d.published


@then('consumer {c:d} cannot consume')
def step_cannot_consume(context, c):
    d = get_disruptor(context)
    assert not d.can_consume(c)


# ---------------------------------------------------------------------------
# Safety invariant steps
# ---------------------------------------------------------------------------

@then('for every consumer published minus consumed is at most BufSize')
def step_no_overwrite(context):
    d = get_disruptor(context)
    assert d.no_overwrite()


@then('for every consumer consumed is at most published')
def step_no_read_ahead(context):
    d = get_disruptor(context)
    assert d.no_read_ahead()


# ---------------------------------------------------------------------------
# TypeOK steps
# ---------------------------------------------------------------------------

@then('every buffer slot holds a value in 0 to MaxEvents')
def step_buffer_values_in_range(context):
    d = get_disruptor(context)
    assert all(0 <= v <= d.max_events for v in d.buffer)


@then('published is in 0 to MaxEvents')
def step_published_in_range(context):
    d = get_disruptor(context)
    assert 0 <= d.published <= d.max_events


@then('every consumer cursor is in 0 to MaxEvents')
def step_consumed_in_range(context):
    d = get_disruptor(context)
    assert all(0 <= c <= d.max_events for c in d.consumed)


# ---------------------------------------------------------------------------
# ReadCorrectness steps
# ---------------------------------------------------------------------------

@given('at least one event has been published')
def step_at_least_one_published(context):
    d = get_disruptor(context)
    if d.published == 0:
        d.publish()
    assert d.published > 0


@then('every visible slot holds the correct sequence number')
def step_read_correctness(context):
    d = get_disruptor(context)
    assert d.read_correctness()


# ---------------------------------------------------------------------------
# Liveness steps
# ---------------------------------------------------------------------------

@given('fair scheduling of Publish and each Consume')
def step_fair_scheduling(context):
    # Marker step — the actual scheduling happens in the When step
    pass


@when('the system runs to completion')
def step_run_to_completion(context):
    d = get_disruptor(context)
    # Round-robin fair scheduler: Publish, Consume(0), Consume(1), ...
    # This guarantees weak fairness for every action.
    max_steps = (d.max_events * (d.num_consumers + 1)) * 2
    for _ in range(max_steps):
        if d.can_publish():
            d.publish()
        for c in range(d.num_consumers):
            if d.can_consume(c):
                d.consume(c)
        # Check if done
        if (d.published == d.max_events
                and all(d.consumed[c] == d.max_events
                        for c in range(d.num_consumers))):
            return
    raise AssertionError("System did not reach AllConsumed within bound")


@then('every consumer has consumed all MaxEvents events')
def step_all_consumed(context):
    d = get_disruptor(context)
    assert all(c == d.max_events for c in d.consumed)


# ---------------------------------------------------------------------------
# Derived operator steps
# ---------------------------------------------------------------------------

@given('consumer {c:d} has consumed {n:d} events')
def step_consumer_consumed_n(context, c, n):
    d = get_disruptor(context)
    # Drive state: publish and consume target consumer c up to n.
    # Only advance other consumers when needed to unblock the producer.
    bound = d.max_events * (d.num_consumers + 1) * 2
    for _ in range(bound):
        if d.consumed[c] >= n:
            break
        if d.can_consume(c):
            d.consume(c)
        elif d.can_publish():
            d.publish()
        else:
            # Unblock producer by advancing the slowest other consumer
            for other in range(d.num_consumers):
                if other != c and d.can_consume(other):
                    d.consume(other)
                    break
    assert d.consumed[c] == n


@then('MinConsumed equals {n:d}')
def step_min_consumed_equals(context, n):
    d = get_disruptor(context)
    assert d.min_consumed() == n


# ---------------------------------------------------------------------------
# Multi-step scenario steps
# ---------------------------------------------------------------------------

@when('the producer publishes {n:d} events')
def step_publish_n(context, n):
    d = get_disruptor(context)
    for _ in range(n):
        d.publish()


@when('consumer {c:d} consumes {n:d} events')
def step_consume_n(context, c, n):
    d = get_disruptor(context)
    for _ in range(n):
        d.consume(c)


@when('consumer {c:d} consumes {n:d} event')
def step_consume_n_singular(context, c, n):
    d = get_disruptor(context)
    for _ in range(n):
        d.consume(c)


@when('the producer publishes {n:d} more event')
def step_publish_n_more(context, n):
    d = get_disruptor(context)
    for _ in range(n):
        d.publish()


@when('the slowest consumer consumes {n:d} event')
def step_slowest_consumes(context, n):
    d = get_disruptor(context)
    mc = d.min_consumed()
    # Advance ALL consumers at the minimum level (there may be ties)
    for c in range(d.num_consumers):
        if d.consumed[c] == mc:
            for _ in range(n):
                d.consume(c)


@then('the producer can publish again')
def step_can_publish_again(context):
    d = get_disruptor(context)
    assert d.can_publish()


@then('TypeOK holds')
def step_typeok_holds(context):
    d = get_disruptor(context)
    assert d.type_ok()


@then('NoOverwrite holds')
def step_nooverwrite_holds(context):
    d = get_disruptor(context)
    assert d.no_overwrite()


@then('NoReadAhead holds')
def step_noreadahead_holds(context):
    d = get_disruptor(context)
    assert d.no_read_ahead()


@then('ReadCorrectness holds')
def step_readcorrectness_holds(context):
    d = get_disruptor(context)
    assert d.read_correctness()


@then('published equals {n:d}')
def step_published_equals_n(context, n):
    d = get_disruptor(context)
    assert d.published == n


@then('consumed for consumer {c:d} equals {n:d}')
def step_consumed_for_consumer_equals(context, c, n):
    d = get_disruptor(context)
    assert d.consumed[c] == n
