---- MODULE OrderBook ----
\* L3-to-L2 Order Book Feed Translator
\*
\* Models a feed handler that receives a Coinbase Exchange FIX L3
\* (order-by-order) market data stream, maintains an L3 order book,
\* derives an L2 (price-level aggregated) view, detects sequence gaps
\* and locked/crossed books, and recovers by re-snapshotting.
\*
\* The handler infers transaction boundaries: standalone events are
\* immediately checked for book health, while match sequences (fills
\* signaled by Delete/Change messages followed by a Trade) defer the
\* health check until the Trade message arrives.

EXTENDS Naturals, FiniteSets

CONSTANTS MaxPrice,    \* Price levels: 1..MaxPrice
          MaxOrderId,  \* Order IDs: 1..MaxOrderId
          MaxSize,     \* Order sizes: 1..MaxSize
          MaxSeq,      \* Maximum sequence number
          MaxEvents    \* Model-checking bound on total messages

ASSUME MaxPrice > 0 /\ MaxOrderId > 0 /\ MaxSize > 0
ASSUME MaxSeq > 0 /\ MaxEvents > 0

\* ---- Domains -----------------------------------------------------------

Prices   == 1 .. MaxPrice
OrderIds == 1 .. MaxOrderId
Sizes    == 1 .. MaxSize
Sides    == {"Bid", "Ask"}
Phases   == {"Disconnected", "Snapshotting", "Streaming", "Recovering"}

\* ---- Order records -----------------------------------------------------

\* Sentinel: slot is empty.  Field values are outside the live domains
\* (side = "None", price = 0, size = 0), so NoOrder is disjoint from
\* every valid OrderRecord.
NoOrder == [side |-> "None", price |-> 0, size |-> 0]

\* ---- Variables ---------------------------------------------------------

VARIABLES phase,        \* Lifecycle state
          l3book,       \* L3 book: [OrderIds -> record ∪ {NoOrder}]
          expectedSeq,  \* Next expected RptSeq
          exchSeq,      \* Exchange's current sequence number
          inMatch,      \* TRUE during a match sequence
          totalMsgs,    \* Model-checking bound counter
          snapshots,    \* Ghost: snapshot count
          recoveries    \* Ghost: recovery trigger count

vars == <<phase, l3book, expectedSeq, exchSeq, inMatch,
          totalMsgs, snapshots, recoveries>>

\* ---- L3 Book helpers ---------------------------------------------------

LiveOrders == {oid \in OrderIds : l3book[oid] /= NoOrder}

\* Does any order in the given book exist at (side, price)?
HasOrdersAt(book, side, price) ==
    \E oid \in OrderIds : book[oid].side = side /\ book[oid].price = price

\* ---- L2 derivation (pure function of L3 book) -------------------------

\* Aggregate size at a price level, computed by summing over all orders.
RECURSIVE SetSum(_, _, _, _)
SetSum(S, side, price, book) ==
    IF S = {} THEN 0
    ELSE LET oid == CHOOSE o \in S : TRUE
         IN (IF book[oid].side = side /\ book[oid].price = price
             THEN book[oid].size ELSE 0)
            + SetSum(S \ {oid}, side, price, book)

L2(side, price) == SetSum(OrderIds, side, price, l3book)

\* ---- Best bid / ask ----------------------------------------------------

\* Best bid: highest price with bid orders (0 if no bids).
BestBidOf(book) ==
    IF \E p \in Prices : HasOrdersAt(book, "Bid", p)
    THEN CHOOSE p \in Prices :
        HasOrdersAt(book, "Bid", p) /\
        \A q \in Prices : HasOrdersAt(book, "Bid", q) => q <= p
    ELSE 0

\* Best ask: lowest price with ask orders (MaxPrice + 1 if no asks).
BestAskOf(book) ==
    IF \E p \in Prices : HasOrdersAt(book, "Ask", p)
    THEN CHOOSE p \in Prices :
        HasOrdersAt(book, "Ask", p) /\
        \A q \in Prices : HasOrdersAt(book, "Ask", q) => q >= p
    ELSE MaxPrice + 1

BestBid == BestBidOf(l3book)
BestAsk == BestAskOf(l3book)

\* ---- Book health -------------------------------------------------------

\* Locked: best bid equals best ask (both sides present at same price).
\* Crossed: best bid exceeds best ask (bid side above ask side).
\* Both conditions use 0 / MaxPrice+1 sentinels so that an empty side
\* never triggers a false positive.

BookIsLockedWith(book)  == BestBidOf(book) = BestAskOf(book)
BookIsCrossedWith(book) == BestBidOf(book) > BestAskOf(book)
IsHealthy(book)         == ~BookIsLockedWith(book) /\ ~BookIsCrossedWith(book)

BookIsLocked  == BookIsLockedWith(l3book)
BookIsCrossed == BookIsCrossedWith(l3book)

\* ---- Initial state -----------------------------------------------------

Init ==
    /\ phase       = "Disconnected"
    /\ l3book      = [oid \in OrderIds |-> NoOrder]
    /\ expectedSeq = 1
    /\ exchSeq     = 0
    /\ inMatch     = FALSE
    /\ totalMsgs   = 0
    /\ snapshots   = 0
    /\ recoveries  = 0

\* ---- Lifecycle actions -------------------------------------------------

\* Disconnected -> Snapshotting
Connect ==
    /\ phase = "Disconnected"
    /\ phase' = "Snapshotting"
    /\ UNCHANGED <<l3book, expectedSeq, exchSeq, inMatch,
                   totalMsgs, snapshots, recoveries>>

\* Snapshotting -> Streaming: install a nondeterministic valid book.
\* The snapshot is any book that is not locked and not crossed —
\* more general than tracking the exchange's shadow state.
ReceiveSnapshot ==
    /\ phase = "Snapshotting"
    /\ \E book \in [OrderIds -> {NoOrder} \cup
                    [side : Sides, price : Prices, size : Sizes]] :
        /\ IsHealthy(book)
        /\ l3book' = book
    /\ phase'       = "Streaming"
    /\ expectedSeq' = exchSeq + 1
    /\ inMatch'     = FALSE
    /\ snapshots'   = snapshots + 1
    /\ UNCHANGED <<exchSeq, totalMsgs, recoveries>>

\* Recovering -> Snapshotting: clear stale book, request new snapshot.
RequestRecovery ==
    /\ phase = "Recovering"
    /\ phase'   = "Snapshotting"
    /\ l3book'  = [oid \in OrderIds |-> NoOrder]
    /\ inMatch' = FALSE
    /\ UNCHANGED <<expectedSeq, exchSeq, totalMsgs, snapshots, recoveries>>

\* ---- Reusable action fragments -----------------------------------------

\* Guard shared by all streaming receive actions.
StreamingGuard ==
    /\ phase = "Streaming"
    /\ expectedSeq <= MaxSeq
    /\ totalMsgs < MaxEvents

\* Health check: determine next phase based on book state.
\* Sets phase' and recoveries'; caller sets everything else.
HealthCheck(book) ==
    /\ phase' = IF IsHealthy(book) THEN "Streaming" ELSE "Recovering"
    /\ recoveries' = IF IsHealthy(book) THEN recoveries ELSE recoveries + 1

\* Advance sequence counters (each received message increments).
AdvanceSeq ==
    /\ expectedSeq' = expectedSeq + 1
    /\ exchSeq'     = exchSeq + 1
    /\ totalMsgs'   = totalMsgs + 1

\* ---- Standalone events (inMatch = FALSE) -------------------------------

\* New order: add an order to an empty slot.
ReceiveNew(oid, side, price, size) ==
    LET newBook == [l3book EXCEPT ![oid] =
                    [side |-> side, price |-> price, size |-> size]]
    IN
    /\ StreamingGuard
    /\ inMatch = FALSE
    /\ l3book[oid] = NoOrder
    /\ l3book' = newBook
    /\ HealthCheck(newBook)
    /\ AdvanceSeq
    /\ UNCHANGED <<inMatch, snapshots>>

\* Cancel: remove an order (standalone cancel, not part of a match).
ReceiveCancel(oid) ==
    LET newBook == [l3book EXCEPT ![oid] = NoOrder]
    IN
    /\ StreamingGuard
    /\ inMatch = FALSE
    /\ l3book[oid] /= NoOrder
    /\ l3book' = newBook
    /\ HealthCheck(newBook)
    /\ AdvanceSeq
    /\ UNCHANGED <<inMatch, snapshots>>

\* Change: modify order size (standalone modification, not a fill).
ReceiveChangeStandalone(oid, newSize) ==
    LET newBook == [l3book EXCEPT ![oid].size = newSize]
    IN
    /\ StreamingGuard
    /\ inMatch = FALSE
    /\ l3book[oid] /= NoOrder
    /\ l3book[oid].size /= newSize
    /\ l3book' = newBook
    /\ HealthCheck(newBook)
    /\ AdvanceSeq
    /\ UNCHANGED <<inMatch, snapshots>>

\* ---- Match sequence events ---------------------------------------------
\* The exchange nondeterministically chooses whether a Delete/Change is
\* part of a match (fill) or standalone.  Match events defer the health
\* check until the Trade message arrives (end of transaction).

\* Match delete: remove a resting order as part of a fill.
ReceiveMatchDelete(oid) ==
    /\ StreamingGuard
    /\ l3book[oid] /= NoOrder
    /\ l3book'  = [l3book EXCEPT ![oid] = NoOrder]
    /\ inMatch' = TRUE
    /\ AdvanceSeq
    /\ UNCHANGED <<phase, snapshots, recoveries>>

\* Match change: partial fill of a resting order.
ReceiveMatchChange(oid, newSize) ==
    /\ StreamingGuard
    /\ l3book[oid] /= NoOrder
    /\ l3book[oid].size /= newSize
    /\ l3book'  = [l3book EXCEPT ![oid].size = newSize]
    /\ inMatch' = TRUE
    /\ AdvanceSeq
    /\ UNCHANGED <<phase, snapshots, recoveries>>

\* Trade: end of match sequence.  Now check book health.
ReceiveTrade ==
    /\ StreamingGuard
    /\ inMatch = TRUE
    /\ inMatch' = FALSE
    /\ HealthCheck(l3book)
    /\ AdvanceSeq
    /\ UNCHANGED <<l3book, snapshots>>

\* ---- Gap detection -----------------------------------------------------

\* Handler detects a sequence gap (received seq /= expectedSeq).
\* Modeled as nondeterministic: abstracts the network-level cause.
DetectGap ==
    /\ phase = "Streaming"
    /\ totalMsgs < MaxEvents
    /\ phase'       = "Recovering"
    /\ inMatch'     = FALSE
    /\ recoveries'  = recoveries + 1
    /\ totalMsgs'   = totalMsgs + 1
    /\ UNCHANGED <<l3book, expectedSeq, exchSeq, snapshots>>

\* ---- Environment -------------------------------------------------------

\* Exchange advances its sequence counter while handler is not streaming.
\* Models the exchange sending messages the handler will sync to on the
\* next snapshot.
ExchangeAdvance ==
    /\ phase /= "Streaming"
    /\ exchSeq < MaxSeq
    /\ exchSeq' = exchSeq + 1
    /\ UNCHANGED <<phase, l3book, expectedSeq, inMatch,
                   totalMsgs, snapshots, recoveries>>

\* ---- Termination -------------------------------------------------------

Terminated == totalMsgs = MaxEvents

\* ---- Next-state relation -----------------------------------------------

Next ==
    \/ Connect
    \/ ReceiveSnapshot
    \/ RequestRecovery
    \/ \E oid \in OrderIds, side \in Sides,
          price \in Prices, size \in Sizes :
        ReceiveNew(oid, side, price, size)
    \/ \E oid \in OrderIds : ReceiveCancel(oid)
    \/ \E oid \in OrderIds, newSize \in Sizes :
        ReceiveChangeStandalone(oid, newSize)
    \/ \E oid \in OrderIds : ReceiveMatchDelete(oid)
    \/ \E oid \in OrderIds, newSize \in Sizes :
        ReceiveMatchChange(oid, newSize)
    \/ ReceiveTrade
    \/ DetectGap
    \/ ExchangeAdvance
    \/ Terminated /\ UNCHANGED vars

\* ---- Fairness ----------------------------------------------------------

Fairness ==
    /\ WF_vars(Connect)
    /\ WF_vars(ReceiveSnapshot)
    /\ WF_vars(RequestRecovery)
    /\ \A oid \in OrderIds, side \in Sides,
          price \in Prices, size \in Sizes :
        WF_vars(ReceiveNew(oid, side, price, size))
    /\ \A oid \in OrderIds : WF_vars(ReceiveCancel(oid))
    /\ \A oid \in OrderIds, newSize \in Sizes :
        WF_vars(ReceiveChangeStandalone(oid, newSize))
    /\ \A oid \in OrderIds : WF_vars(ReceiveMatchDelete(oid))
    /\ \A oid \in OrderIds, newSize \in Sizes :
        WF_vars(ReceiveMatchChange(oid, newSize))
    /\ WF_vars(ReceiveTrade)
    /\ WF_vars(ExchangeAdvance)

Spec == Init /\ [][Next]_vars /\ Fairness

\* ---- Type invariant ----------------------------------------------------

TypeOK ==
    /\ phase       \in Phases
    /\ l3book      \in [OrderIds -> {NoOrder} \cup
                        [side : Sides, price : Prices, size : Sizes]]
    /\ expectedSeq \in 1 .. MaxSeq + 1
    /\ exchSeq     \in 0 .. MaxSeq
    /\ inMatch     \in BOOLEAN
    /\ totalMsgs   \in 0 .. MaxEvents
    /\ snapshots   \in 0 .. MaxEvents + 1
    /\ recoveries  \in 0 .. MaxEvents

\* ---- Safety invariants -------------------------------------------------

\* L2 aggregate at any price level is bounded.
L2WellDefined ==
    \A side \in Sides, price \in Prices :
        L2(side, price) \in 0 .. MaxOrderId * MaxSize

\* KEY INVARIANT: when streaming and not mid-match, the book is never
\* locked (best bid = best ask) or crossed (best bid > best ask).
\* The book may be transiently invalid mid-match; the health check at
\* the Trade message (EndOfTransaction) catches it.
BookHealthAtRest ==
    (phase = "Streaming" /\ ~inMatch) =>
        (~BookIsLocked /\ ~BookIsCrossed)

\* Exchange sequence leads handler expectation during streaming.
ExchangeLeads ==
    phase = "Streaming" => exchSeq + 1 >= expectedSeq

\* Number of live orders is bounded by the order ID space.
OrderBound == Cardinality(LiveOrders) <= MaxOrderId

\* ---- Liveness properties -----------------------------------------------

\* Recovery eventually completes: the handler always reaches Streaming.
RecoveryCompletes ==
    (phase = "Recovering") ~> (phase = "Streaming")

\* Initial connection eventually succeeds.
ConnectionEstablishes ==
    (phase = "Disconnected") ~> (phase = "Streaming")

====
