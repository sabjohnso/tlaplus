---- MODULE BoundedQueue ----
\* MPMC (Multiple Producers, Multiple Consumers) bounded FIFO queue.
\* A fixed-capacity queue where multiple producers enqueue items at the tail
\* and multiple consumers dequeue items from the head.  Producers block when
\* the queue is full; consumers block when it is empty.
\*
\* Items are pairs <<producer_id, seq_no>> — globally unique without a shared
\* counter.  Ghost variables enqHistory and deqHistory record the global
\* enqueue/dequeue order for specifying FIFO ordering and conservation.

EXTENDS Naturals, Sequences

CONSTANTS BufSize,        \* Queue capacity                     (positive Nat)
          NumProducers,   \* Number of producer processes       (positive Nat)
          NumConsumers,   \* Number of consumer processes       (positive Nat)
          MaxEvents       \* Model-checking bound on total enqueues

ASSUME BufSize > 0 /\ NumProducers > 0 /\ NumConsumers > 0 /\ MaxEvents > 0

Producers == 0 .. NumProducers - 1
Consumers == 0 .. NumConsumers - 1

VARIABLES queue,       \* The bounded FIFO buffer: Seq(Items)
          pSeqNo,      \* Per-producer sequence number
          totalEnq,    \* Total enqueues so far
          enqHistory,  \* Ghost: all enqueued items in global order
          deqHistory   \* Ghost: all dequeued items in global order

vars == <<queue, pSeqNo, totalEnq, enqHistory, deqHistory>>

\* ---- Initial state ------------------------------------------------------

Init ==
    /\ queue      = <<>>
    /\ pSeqNo     = [p \in Producers |-> 0]
    /\ totalEnq   = 0
    /\ enqHistory = <<>>
    /\ deqHistory = <<>>

\* ---- Actions ------------------------------------------------------------

\* Producer p appends <<p, pSeqNo[p]>> to the tail of the queue.
Enqueue(p) ==
    /\ Len(queue) < BufSize
    /\ totalEnq < MaxEvents
    /\ LET item == <<p, pSeqNo[p]>>
       IN /\ queue'      = Append(queue, item)
          /\ pSeqNo'     = [pSeqNo EXCEPT ![p] = pSeqNo[p] + 1]
          /\ totalEnq'   = totalEnq + 1
          /\ enqHistory' = Append(enqHistory, item)
          /\ UNCHANGED deqHistory

\* Consumer c removes the head of the queue.
Dequeue(c) ==
    /\ queue # <<>>
    /\ deqHistory' = Append(deqHistory, Head(queue))
    /\ queue'      = Tail(queue)
    /\ UNCHANGED <<pSeqNo, totalEnq, enqHistory>>

\* The system has terminated: all events enqueued and drained.
Terminated ==
    /\ totalEnq = MaxEvents
    /\ queue = <<>>

\* ---- Next-state relation ------------------------------------------------

Next ==
    \/ \E p \in Producers : Enqueue(p)
    \/ \E c \in Consumers : Dequeue(c)
    \/ Terminated /\ UNCHANGED vars

\* ---- Fairness -----------------------------------------------------------

Fairness ==
    /\ \A p \in Producers : WF_vars(Enqueue(p))
    /\ \A c \in Consumers : WF_vars(Dequeue(c))

Spec == Init /\ [][Next]_vars /\ Fairness

\* ---- Type invariant -----------------------------------------------------

\* Items are <<producer_id, seq_no>> pairs.
Items == Producers \X Nat

TypeOK ==
    /\ queue      \in Seq(Items)
    /\ Len(queue) <= BufSize
    /\ pSeqNo     \in [Producers -> 0 .. MaxEvents]
    /\ totalEnq   \in 0 .. MaxEvents
    /\ enqHistory \in Seq(Items)
    /\ deqHistory \in Seq(Items)

\* ---- Safety invariants --------------------------------------------------

\* Master invariant: the queue holds exactly the enqueued-but-not-yet-dequeued
\* items, in order.  enqHistory = deqHistory \o queue.
Conservation ==
    enqHistory = deqHistory \o queue

\* Dequeue order matches enqueue order (prefix property).
FIFOOrdering ==
    \A i \in 1 .. Len(deqHistory) :
        deqHistory[i] = enqHistory[i]

\* Every item in deqHistory is unique.
NoDuplicates ==
    \A i, j \in 1 .. Len(deqHistory) :
        (deqHistory[i] = deqHistory[j]) => (i = j)

\* Every enqueued item is either still in the queue or already dequeued.
NoLoss ==
    \A i \in 1 .. Len(enqHistory) :
        \/ \E j \in 1 .. Len(deqHistory) : deqHistory[j] = enqHistory[i]
        \/ \E j \in 1 .. Len(queue) : queue[j] = enqHistory[i]

\* ---- Liveness -----------------------------------------------------------

\* Once producers stop, everything is eventually consumed.
EventualDrain ==
    (totalEnq = MaxEvents) ~> (Len(deqHistory) = Len(enqHistory))

====
