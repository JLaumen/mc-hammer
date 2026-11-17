import MCHammer.ModelCheck

/-!
# A round-robin scheduler: specifications proved apart

A scheduler gives three tasks a turn each in round-robin order, unless an interrupt holds it;
interrupts stop infinitely often. Each task runs one unit of its job in its turn. The proof first
shows that every task gets turns infinitely often (`visits`), then that every job finishes
(`done`): a specification `G F c` proved apart is a fact, the fairness condition `c` of the
remaining check. With every specification proved apart, `mc_hammer` would not run rIC3 at all.
-/

open MCHammer Smv

namespace MCHammer.Examples.Scheduler

def scheduler : Program := smv {
  MODULE main
  IVAR irq : boolean;         -- an interrupt holds the scheduler in this step
  VAR
    turn : 0..2;
    t0 : task(!irq & turn = 0);
    t1 : task(!irq & turn = 1);
    t2 : task(!irq & turn = 2);
  ASSIGN
    init(turn) := 0;
    next(turn) := irq ? turn : (turn + 1) mod 3;
  FAIRNESS !irq
  LTLSPEC NAME visits0 := G F (!irq & turn = 0)
  LTLSPEC NAME visits1 := G F (!irq & turn = 1)
  LTLSPEC NAME visits2 := G F (!irq & turn = 2)
  LTLSPEC NAME done0 := G (t0.left > 0 -> F t0.left = 0)
  LTLSPEC NAME done1 := G (t1.left > 0 -> F t1.left = 0)
  LTLSPEC NAME done2 := G (t2.left > 0 -> F t2.left = 0)

  -- A job of up to three units arrives at an idle task.
  MODULE task(run)
  VAR left : 0..3;            -- units of the job left
  ASSIGN
    init(left) := 0;
    next(left) := case
        left = 0 : 0..3;
        run : left - 1;
        TRUE : left;
      esac;
}

theorem correct : scheduler.Correct := by
  have visits0 : scheduler.Satisfies (scheduler.spec "visits0") := by mc_hammer
  have visits1 : scheduler.Satisfies (scheduler.spec "visits1") := by mc_hammer
  have visits2 : scheduler.Satisfies (scheduler.spec "visits2") := by mc_hammer
  mc_hammer

end MCHammer.Examples.Scheduler

#print axioms MCHammer.Examples.Scheduler.correct
