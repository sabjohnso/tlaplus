# Derived from specs/Disruptor/Disruptor.tla
#
# TLA+ Concept      -> Gherkin Concept
# -----------------     ----------------
# CONSTANTS          -> Background configuration
# Init               -> Given initial state
# Action guard       -> Given precondition (enabling condition)
# Action effect      -> When step + Then postcondition
# INVARIANT          -> Then invariant (checked after every step)
# PROPERTY (liveness)-> Scenario describing eventual progress

Feature: LMAX Disruptor Ring Buffer
  A single producer writes events sequentially into a fixed-size ring buffer
  while multiple independent consumers read at their own pace. The producer
  must not overwrite slots that the slowest consumer has not yet consumed.

  Background:
    Given a ring buffer of size <BufSize>
    And <NumConsumers> independent consumers
    And a maximum of <MaxEvents> events to produce

    # TLA+: Init
    And the buffer is initialized with all slots empty
    And the producer cursor (published) is 0
    And every consumer cursor (consumed) is 0

  # --------------------------------------------------------------------------
  # TypeOK: constrains every variable to its expected domain
  # --------------------------------------------------------------------------

  @invariant @TypeOK
  Scenario: Type invariant holds in every reachable state
    Then every buffer slot holds a value in 0 .. MaxEvents
    And published is in 0 .. MaxEvents
    And every consumer cursor is in 0 .. MaxEvents

  # --------------------------------------------------------------------------
  # Publish action
  # --------------------------------------------------------------------------

  @action @Publish
  Scenario: Producer publishes an event when the buffer has room
    # Guard: published < MaxEvents /\ published - MinConsumed < BufSize
    Given the producer has not yet published MaxEvents events
    And the gap between published and the slowest consumer is less than BufSize
    When the producer publishes an event
    Then the buffer slot at (published % BufSize) holds the sequence number
    And published is incremented by 1
    And all consumer cursors are unchanged

  @action @Publish @guard
  Scenario: Producer is blocked when the buffer is full
    Given every consumer cursor equals 0
    And published equals BufSize
    Then the producer cannot publish

  @action @Publish @guard
  Scenario: Producer is blocked when all events have been published
    Given published equals MaxEvents
    Then the producer cannot publish

  # --------------------------------------------------------------------------
  # Consume action
  # --------------------------------------------------------------------------

  @action @Consume
  Scenario: A consumer reads the next available event
    # Guard: consumed[c] < published
    Given consumer <c> has not yet consumed all published events
    When consumer <c> consumes an event
    Then the cursor for consumer <c> is incremented by 1
    And the buffer is unchanged
    And published is unchanged

  @action @Consume @guard
  Scenario: A consumer is blocked when it has caught up to the producer
    Given consumer <c> has consumed[c] equal to published
    Then consumer <c> cannot consume

  # --------------------------------------------------------------------------
  # Safety: NoOverwrite
  # --------------------------------------------------------------------------

  @invariant @safety @NoOverwrite
  Scenario: The producer never overwrites an unconsumed slot
    # TLA+: \A c \in Consumers : published - consumed[c] <= BufSize
    Then for every consumer c, published minus consumed[c] is at most BufSize

  # --------------------------------------------------------------------------
  # Safety: NoReadAhead
  # --------------------------------------------------------------------------

  @invariant @safety @NoReadAhead
  Scenario: No consumer reads ahead of the producer
    # TLA+: \A c \in Consumers : consumed[c] <= published
    Then for every consumer c, consumed[c] is at most published

  # --------------------------------------------------------------------------
  # Safety: ReadCorrectness
  # --------------------------------------------------------------------------

  @invariant @safety @ReadCorrectness
  Scenario: Every visible slot holds the correct event value
    # TLA+: published > 0 =>
    #          \A seq \in MinConsumed .. published - 1 :
    #              buffer[Slot(seq)] = seq
    Given at least one event has been published
    Then for every sequence number from MinConsumed to published - 1
    the buffer slot at (seq % BufSize) holds the value seq

  # --------------------------------------------------------------------------
  # Liveness: eventual consumption
  # --------------------------------------------------------------------------

  @liveness
  Scenario: All consumers eventually process all events
    # TLA+: (published = MaxEvents) ~> AllConsumed
    #   where AllConsumed == \A c \in Consumers : consumed[c] = MaxEvents
    Given fair scheduling of Publish and each Consume(c)
    When the producer has published all MaxEvents events
    Then eventually every consumer has consumed all MaxEvents events

  # --------------------------------------------------------------------------
  # Derived operator: MinConsumed
  # --------------------------------------------------------------------------

  @derived
  Scenario: MinConsumed tracks the slowest consumer
    # TLA+: MinConsumed == CHOOSE x \in {consumed[c] : c \in Consumers} :
    #                         \A y \in {consumed[c] : c \in Consumers} : x <= y
    Given consumer 0 has consumed 3 events
    And consumer 1 has consumed 5 events
    Then MinConsumed equals 3

  # --------------------------------------------------------------------------
  # Multi-step scenarios: sequences of actions preserve invariants
  # --------------------------------------------------------------------------

  @scenario @multi-step
  Scenario: Publish-consume interleaving preserves all invariants
    When the producer publishes 3 events
    And consumer 0 consumes 2 events
    And consumer 1 consumes 1 event
    And the producer publishes 1 more event
    Then TypeOK holds
    And NoOverwrite holds
    And NoReadAhead holds
    And ReadCorrectness holds

  @scenario @multi-step
  Scenario: Full buffer forces producer to wait for slowest consumer
    When the producer publishes BufSize events
    Then the producer cannot publish
    When the slowest consumer consumes 1 event
    Then the producer can publish 1 more event
    And NoOverwrite holds

  @scenario @multi-step
  Scenario: Consumers may read at different rates
    When the producer publishes 4 events
    And consumer 0 consumes 4 events
    And consumer 1 consumes 1 event
    Then published equals 4
    And consumed[0] equals 4
    And consumed[1] equals 1
    And MinConsumed equals 1
    And NoOverwrite holds
    And ReadCorrectness holds
