# behave environment — hooks for Disruptor BDD scenarios
#
# Initializes shared configuration constants and fresh Disruptor state
# before each scenario, matching the TLC config:
#   CONSTANT BufSize = 3, NumConsumers = 2, MaxEvents = 6
#
# Tags mirror TLC's checking behavior:
#
#   @invariant  — after_scenario checks all invariants (defense in depth:
#                 even a scenario testing TypeOK also verifies NoOverwrite etc.)
#   @action     — after_scenario checks all invariants, mirroring TLC checking
#                 INVARIANT declarations after every state transition
#   @multi-step — same as @action
#   @liveness   — after_scenario checks all invariants AND verifies AllConsumed
#   @derived    — after_scenario checks all invariants
#
# Tags also enable behave's built-in filtering:
#   behave --tags=@invariant     run only invariant scenarios
#   behave --tags=@safety        run only safety invariant scenarios
#   behave --tags=@action        run only action scenarios
#   behave --tags=@liveness      run only the liveness scenario
#   behave --tags='not @liveness' skip liveness


def before_scenario(context, scenario):
    """Reset configuration and state before each scenario."""
    context.buf_size = 3
    context.num_consumers = 2
    context.max_events = 6


def after_scenario(context, scenario):
    """Check all TLA+ invariants after every scenario.

    Mirrors TLC: INVARIANT declarations are checked after every reachable
    state.  Any scenario that exercises the Disruptor model must leave it
    in a state satisfying all four invariants.
    """
    if scenario.status == "failed":
        return  # don't pile additional failures onto an already-failed scenario

    d = getattr(context, 'disruptor', None)
    if d is None:
        return

    # -- TLC INVARIANT checks (every reachable state) -----------------------
    assert d.type_ok(), \
        f"TypeOK violated after: {scenario.name}"
    assert d.no_overwrite(), \
        f"NoOverwrite violated after: {scenario.name}"
    assert d.no_read_ahead(), \
        f"NoReadAhead violated after: {scenario.name}"
    assert d.read_correctness(), \
        f"ReadCorrectness violated after: {scenario.name}"

    # -- @liveness: also verify the temporal property's consequent -----------
    if 'liveness' in scenario.tags:
        assert all(c == d.max_events for c in d.consumed), \
            f"AllConsumed not reached after: {scenario.name}"
