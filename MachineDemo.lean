import MCHammer.ModelCheck

/-!
# Lean machines

A machine is a reset state and a transition function over bit-representable types (`Machine`);
`mc_hammer` reflects it into a circuit for rIC3. Here, a pedestrian crossing: cars have green until
someone presses the button; after a timer runs out the pedestrians get three cycles, and the cars
at least five before the next. Every press is answered, and the pedestrians may walk, but need not:
`mc_hammer` proves `Reaches` and `Violates` from the run that rIC3 finds (a lasso for an LTL
property), which the kernel checks against the machine. The opposite goal, `Always` or
`Satisfies`, fails with that run, cycle by cycle.
-/

open MCHammer Machine.Ltl

namespace MCHammer.MachineDemo

structure Crossing where
  walk : Bool       -- pedestrians have green, cars red
  waiting : Bool    -- the button was pressed since the last walk phase
  timer : BitVec 3  -- cycles before the lights may change
  deriving Repr

def step (s : Crossing) (button : Bool) : Crossing :=
  let waiting := s.waiting || button
  if s.timer != 0 then { s with waiting, timer := s.timer - 1 }
  else if s.walk then { walk := false, waiting, timer := 4 }
  else if waiting then { walk := true, waiting := false, timer := 2 }
  else { s with waiting }

def crossing : Machine Crossing Bool := ⟨⟨false, false, 0⟩, step⟩

/-- A walk phase lasts three cycles. -/
theorem walk_short : crossing.Always fun s _ => s.walk → s.timer ≤ 2 := by
  mc_hammer

/-- No walk phase without a press of the button: as long as nobody presses it. -/
theorem no_press : crossing.AlwaysUnder (fun _ button => button = false)
    fun s _ => s.walk = false := by
  mc_hammer

/-- Every press of the button is followed by a walk phase. -/
theorem answered : crossing.Satisfies
    (always (implies (atom fun _ button => button) (eventually (atom fun s _ => s.walk)))) := by
  mc_hammer

/-- The cars get green again, however often the button is pressed. -/
theorem cars_drive : crossing.Satisfies (always (eventually (atom fun s _ => !s.walk))) := by
  mc_hammer

/-- Someone presses the button, and the pedestrians walk. -/
theorem walks : crossing.Reaches fun s _ => s.walk := by
  mc_hammer

/-- Nobody presses the button. -/
theorem idle : crossing.Violates (always (eventually (atom fun s _ => s.walk))) := by
  mc_hammer

end MCHammer.MachineDemo

#print axioms MCHammer.MachineDemo.walk_short
#print axioms MCHammer.MachineDemo.no_press
#print axioms MCHammer.MachineDemo.answered
#print axioms MCHammer.MachineDemo.cars_drive
#print axioms MCHammer.MachineDemo.walks
#print axioms MCHammer.MachineDemo.idle
