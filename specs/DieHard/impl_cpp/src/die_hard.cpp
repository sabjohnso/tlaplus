// Die Hard Water Jugs -- implementation derived from DieHard.tla

#include "die_hard.h"

#include <algorithm>

namespace die_hard {

// TLA+: Init == small = 0 /\ big = 0
State State::init() { return State(0, 0); }

// TLA+: FillSmall == small' = SmallCap /\ UNCHANGED big
State State::fill_small() const { return State(small_cap, big_); }

// TLA+: FillBig == big' = BigCap /\ UNCHANGED small
State State::fill_big() const { return State(small_, big_cap); }

// TLA+: EmptySmall == small' = 0 /\ UNCHANGED big
State State::empty_small() const { return State(0, big_); }

// TLA+: EmptyBig == big' = 0 /\ UNCHANGED small
State State::empty_big() const { return State(small_, 0); }

// TLA+: SmallToBig ==
//   LET amount == IF small + big <= BigCap THEN small ELSE BigCap - big
//   IN small' = small - amount /\ big' = big + amount
State State::small_to_big() const {
    int amount = (small_ + big_ <= big_cap) ? small_ : big_cap - big_;
    return State(small_ - amount, big_ + amount);
}

// TLA+: BigToSmall ==
//   LET amount == IF big + small <= SmallCap THEN big ELSE SmallCap - small
//   IN small' = small + amount /\ big' = big - amount
State State::big_to_small() const {
    int amount = (big_ + small_ <= small_cap) ? big_ : small_cap - small_;
    return State(small_ + amount, big_ - amount);
}

// TLA+: TypeOK == small \in 0..SmallCap /\ big \in 0..BigCap
bool State::type_ok() const {
    return 0 <= small_ && small_ <= small_cap
        && 0 <= big_   && big_   <= big_cap;
}

// TLA+: NotSolved == big /= 4
bool State::not_solved() const { return big_ != 4; }

} // namespace die_hard
