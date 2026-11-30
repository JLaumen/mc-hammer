import MCHammer.ModelCheck

/-!
# A railway crossing: `G a → G b`

A train approaches a crossing a free number of cells per step; a sensor three cells out starts
closing the gate, which takes two steps. A fast train can find the gate half closed, never open.
An LTL specification `G a → G b`, with `a` and `b` without temporal operators, is checked as the
invariant `b` of the states in which `a` has held so far; when it fails, a second rIC3 run
continues the trace to a lasso on which `a` holds on, which `mc_hammer` checks against the program.
-/

open MCHammer Smv

namespace MCHammer.Examples.Crossing

def crossing : Program := smv {
  MODULE main
  VAR
    speed : 0..2;               -- cells the train moves in this step (unassigned: free)
    dist : 0..7;                -- cells between the train and the crossing
    gate : {up, closing, down};
  ASSIGN
    init(dist) := 7;
    next(dist) := case
        dist = 0 : 7;           -- the train has passed; the next one approaches
        dist <= speed : 0;
        TRUE : dist - speed;
      esac;
    init(gate) := up;
    next(gate) := case
        dist > 3 : up;
        gate = up : closing;
        TRUE : down;
      esac;
  INVARSPEC NAME never_open := dist = 0 -> gate != up
  LTLSPEC NAME slow_train := G speed <= 1 -> G (dist = 0 -> gate = down)
  LTLSPEC NAME any_train := G (dist = 0 -> gate = down)
}

theorem never_open : crossing.Satisfies (crossing.spec "never_open") := by
  mc_hammer

theorem slow_train : crossing.Satisfies (crossing.spec "slow_train") := by
  mc_hammer

theorem fast_train : crossing.Violates (crossing.spec "any_train") := by
  mc_hammer

end MCHammer.Examples.Crossing

#print axioms MCHammer.Examples.Crossing.never_open
#print axioms MCHammer.Examples.Crossing.slow_train
#print axioms MCHammer.Examples.Crossing.fast_train
