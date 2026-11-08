import MCHammer.ModelCheck

/-!
# SMV programs

Peterson's mutual exclusion protocol, written in place, meets its invariant and LTL
specifications. Without the `turn` variable (`examples/smv/mutex_starve.smv`) both processes can
wait for each other forever: the invariant still holds, but rIC3 finds a lasso that starves a
process, which `mc_hammer` checks against the program.
-/

open MCHammer Smv

namespace MCHammer.SmvDemo

/-- Two processes, each cycling through `idle`, `req`, `wait`, and `crit`; the input `sel`
chooses the one that moves, and fairness moves both infinitely often. -/
def mutex : Program := smv {
  MODULE main
  IVAR sel : boolean;
  VAR
    turn : boolean;  -- TRUE: process 1 may enter
    p0 : proc(p1.flag, turn, FALSE, !sel);
    p1 : proc(p0.flag, turn, TRUE, sel);
  ASSIGN
    init(turn) := FALSE;
    next(turn) := case
        !sel & p0.state = req : TRUE;
        sel & p1.state = req : FALSE;
        TRUE : turn;
      esac;
  FAIRNESS sel
  FAIRNESS !sel
  INVARSPEC NAME mutual_exclusion := !(p0.state = crit & p1.state = crit)
  LTLSPEC NAME no_starvation0 := G (p0.state = req -> F p0.state = crit)
  LTLSPEC NAME no_starvation1 := G (p1.state = req -> F p1.state = crit)
  LTLSPEC NAME exclusive_until_exit :=
    G (p0.state = crit -> X (p1.state != crit U p0.state != crit))

  -- A process enters when the other has no request (`flag`) or the turn is its own (`me`).
  MODULE proc(other, turn, me, move)
  VAR
    state : {idle, req, wait, crit};
    flag : boolean;
  ASSIGN
    init(state) := idle;
    next(state) := case
        !move : state;
        state = idle : {idle, req};
        state = req : wait;
        state = wait & (!other | turn = me) : crit;
        state = crit : idle;
        TRUE : state;
      esac;
    init(flag) := FALSE;
    next(flag) := case
        move & state = idle : next(state) = req;
        move & state = crit : FALSE;
        TRUE : flag;
      esac;
}

theorem mutex_correct : mutex.Correct := by
  mc_hammer

def starve : Program := by
  load_smv "examples/smv/mutex_starve.smv"

theorem starve_incorrect : starve.Incorrect := by
  mc_hammer

theorem starve_exclusive : starve.Satisfies (starve.spec "mutual_exclusion") := by
  mc_hammer

theorem starve_starves : starve.Violates (starve.spec "no_starvation0") := by
  mc_hammer

end MCHammer.SmvDemo

#print axioms MCHammer.SmvDemo.mutex_correct
#print axioms MCHammer.SmvDemo.starve_incorrect
#print axioms MCHammer.SmvDemo.starve_exclusive
#print axioms MCHammer.SmvDemo.starve_starves
