import MCHammer.ModelCheck

/-!
# Transfers between two accounts: unbounded integers

Two `integer` accounts start with 10 and 0, and each step moves an `integer` amount `t` from one
to the other, never more than the paying account holds. No circuit stores an unbounded integer,
so `mc_hammer bounds` checks the program with each `integer` name in an interval, after proving
in Lean (`smv_bounded`, per bound) that every step from the intervals stays in them; the input
`t` needs its interval only on the steps, where its guard gives it.

An account alone is not bounded by 10: that needs the other account. So `within` gives the box
`0..10` of both accounts, which rIC3 checks as an invariant, and Lean proves only that a step
from the box stays in the wider intervals `0..20`. `mc_hammer bounds` alone infers the bounds.
`overdrawn`, whose guard forgets the receiving account, is refuted through bounds: rIC3 finds
the counterexample in the bounded program, and `mc_hammer` checks it against the program itself.
-/

open MCHammer Smv

namespace MCHammer.Examples.Accounts

def accounts : Program := smv {
  MODULE main
  IVAR t : integer;             -- moved from a to b, or from b to a when negative
  VAR a : integer; b : integer;
  ASSIGN
    init(a) := 10; init(b) := 0;
    next(a) := a - t; next(b) := b + t;
  TRANS -b <= t & t <= a
  INVARSPEC NAME solvent := 0 <= a & 0 <= b
  INVARSPEC NAME conserved := a + b = 10
}

theorem correct : accounts.Correct := by
  mc_hammer bounds [("a", 0, 20), ("b", 0, 20), ("t", -10, 10)]
    within [("a", 0, 10), ("b", 0, 10)]

theorem correct' : accounts.Correct := by
  mc_hammer bounds

def overdrawn : Program := smv {
  MODULE main
  IVAR t : integer;
  VAR a : integer; b : integer;
  ASSIGN
    init(a) := 10; init(b) := 0;
    next(a) := a - t; next(b) := b + t;
  TRANS t <= a
  INVARSPEC NAME solvent := 0 <= a & 0 <= b
}

theorem overdrawn_insolvent : overdrawn.Violates (overdrawn.spec "solvent") := by
  mc_hammer bounds [("a", 0, 20), ("b", -10, 10), ("t", -10, 10)]

end MCHammer.Examples.Accounts

#print axioms MCHammer.Examples.Accounts.correct
#print axioms MCHammer.Examples.Accounts.correct'
#print axioms MCHammer.Examples.Accounts.overdrawn_insolvent
