import MCHammer.ModelCheck

/-!
# Lean machines

A machine is a reset state and a transition function over bit-representable types (`Machine`);
`mc_hammer` reflects it into a circuit for rIC3. Here, a pedestrian crossing: cars have green until
someone presses the button; after a timer runs out the pedestrians get three cycles, and the cars
at least five before the next. A goal that a run violates fails with that run, cycle by cycle.
-/

open MCHammer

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

end MCHammer.MachineDemo

#print axioms MCHammer.MachineDemo.walk_short
#print axioms MCHammer.MachineDemo.no_press
