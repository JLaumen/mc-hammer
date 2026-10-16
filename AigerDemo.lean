import MCHammer.ModelCheck

/-!
# AIGER circuits

`mc_hammer` on each kind of circuit goal (`examples/aiger/`, ASCII; binary files load alike): a
two-client arbiter that is safe and live under its fairness constraint, two dining philosophers
that never eat with the same fork, a faulty arbiter that grants the wrong client, and three
naive philosophers who can starve. rIC3's certificates are checked by nine LRAT refutations, its
counterexamples against the circuit.
-/

open MCHammer

namespace MCHammer.AigerDemo

def arbiter : Aiger.Circuit := by
  load_aiger "examples/aiger/arbiter.aag"

theorem arbiter_safe_live : arbiter.IsSafe ∧ arbiter.IsLive := by
  mc_hammer

def philosophers : Aiger.Circuit := by
  load_aiger "examples/aiger/philosophers.aag"

theorem philosophers_safe : philosophers.IsSafe := by
  mc_hammer

def arbiterUnsafe : Aiger.Circuit := by
  load_aiger "examples/aiger/arbiter_unsafe.aag"

theorem arbiter_unsafe : arbiterUnsafe.IsUnsafe := by
  mc_hammer

def philosophersNaive : Aiger.Circuit := by
  load_aiger "examples/aiger/philosophers_naive.aag"

theorem philosophers_starve : philosophersNaive.IsNotLive := by
  mc_hammer

end MCHammer.AigerDemo

#print axioms MCHammer.AigerDemo.arbiter_safe_live
#print axioms MCHammer.AigerDemo.philosophers_safe
#print axioms MCHammer.AigerDemo.arbiter_unsafe
#print axioms MCHammer.AigerDemo.philosophers_starve
