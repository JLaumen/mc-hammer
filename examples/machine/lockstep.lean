import MCHammer.ModelCheck

/-!
# A lockstep multiplier: a fact proved in Lean

A main and a shadow unit multiply the same 16-bit operands, in opposite orders, and an alarm
latches when their results differ. That the alarm never fires rests on commutativity, which
rIC3 does not prove for 16-bit multipliers within a minute. Lean proves by induction over the run
that the results agree; a theorem `m.Always H` in the local context joins the goal's assumption,
so rIC3 checks only the alarm.
-/

open MCHammer

namespace MCHammer.Examples.Lockstep

structure Units where
  main : BitVec 16    -- a * b
  shadow : BitVec 16  -- b * a
  alarm : Bool        -- the units have disagreed

def lockstep : Machine Units (BitVec 16 × BitVec 16) :=
  ⟨⟨0, 0, false⟩, fun s i => ⟨i.1 * i.2, i.2 * i.1, s.alarm || s.main != s.shadow⟩⟩

theorem agree : lockstep.Always fun s _ => s.main = s.shadow := by
  intro s i run n
  cases n with
  | zero => rw [run.1]; rfl
  | succ n => rw [run.2]; exact BitVec.mul_comm _ _

theorem no_alarm : lockstep.Always fun s _ => s.alarm = false := by
  have := agree
  mc_hammer

end MCHammer.Examples.Lockstep

#print axioms MCHammer.Examples.Lockstep.agree
#print axioms MCHammer.Examples.Lockstep.no_alarm
