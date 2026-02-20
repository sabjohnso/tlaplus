// Die Hard Water Jugs -- interface derived from DieHard.tla

#ifndef DIE_HARD_H
#define DIE_HARD_H

namespace die_hard {

// TLA+: SmallCap == 3, BigCap == 5
constexpr int small_cap = 3;
constexpr int big_cap = 5;

// Abstract state. Encapsulates VARIABLES small, big.
class State {
  public:
    // TLA+: Init == small = 0 /\ big = 0
    static State init();

    // TLA+: FillSmall == small' = SmallCap /\ UNCHANGED big
    State fill_small() const;

    // TLA+: FillBig == big' = BigCap /\ UNCHANGED small
    State fill_big() const;

    // TLA+: EmptySmall == small' = 0 /\ UNCHANGED big
    State empty_small() const;

    // TLA+: EmptyBig == big' = 0 /\ UNCHANGED small
    State empty_big() const;

    // TLA+: SmallToBig
    State small_to_big() const;

    // TLA+: BigToSmall
    State big_to_small() const;

    // Observe the small jug level.
    int small() const { return small_; }

    // Observe the big jug level.
    int big() const { return big_; }

    // TLA+: TypeOK == small \in 0..SmallCap /\ big \in 0..BigCap
    bool type_ok() const;

    // TLA+: NotSolved == big /= 4
    bool not_solved() const;

    bool operator==(const State& other) const {
        return small_ == other.small_ && big_ == other.big_;
    }

  private:
    State(int s, int b) : small_(s), big_(b) {}
    int small_;
    int big_;
};

} // namespace die_hard

#endif
