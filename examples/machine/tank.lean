import MCHammer.ModelCheck

/-!
# A tank and its valve: composition

A tank rises by one when it is filled, and stays at most 10 when it is filled only below 10. A
valve opens every other cycle and fills the tank when it is open and the tank reports room.
`tank.compose valve hasRoom fills` runs both: the tank's input completed by the valve's output
`fills`, the valve's by the tank's output `hasRoom`.

`(m.compose c om oc).Always G'` follows from `m.AlwaysUnder A G` in the local context, `G'`
being `G` on the composition, and from `c`, fed `m`'s state, keeping `A`
(`Machine.alwaysUnder_compose`): `mc_hammer` checks only the component. An LTL property follows in
the same way from `m.Satisfies (implies α φ)` and the component meeting `α`.
`mc_hammer [defs]` unfolds the definitions `defs` when it reflects the machines.
-/

open MCHammer Machine.Ltl

namespace MCHammer.Examples.Tank

def tank : Machine (BitVec 4) (Unit × Bool) := ⟨0, fun s x => if x.2 then s + 1 else s⟩

def valve : Machine Bool (Unit × Bool) := ⟨false, fun t _ => !t⟩
def hasRoom (s : BitVec 4) : Bool := decide (s < 10)
def fills (t : Bool) (_ : Unit) (room : Bool) : Bool := room && t

/-- The tank's assumption: it is filled only below 10. -/
def belowTen (s : BitVec 4) (x : Unit × Bool) : Prop := x.2 = true → s < 10

theorem tank_le_ten : tank.AlwaysUnder belowTen fun s _ => s ≤ 10 := by
  mc_hammer [belowTen]

theorem tank_valve_le_ten : (tank.compose valve hasRoom fills).Always fun p _ => p.1 ≤ 10 := by
  have := tank_le_ten
  mc_hammer [belowTen, hasRoom, fills]

/-- Filled only below 10, and infinitely often while below, the tank reaches 10. -/
theorem tank_fills : tank.Satisfies (implies (always (atom belowTen))
    (implies (always (eventually (atom fun s x => s < 10 → x.2 = true)))
      (eventually (atom fun s _ => s = 10)))) := by
  mc_hammer [belowTen]

/-- The valve opens every other cycle, so the tank reaches 10. -/
theorem tank_valve_fills : (tank.compose valve hasRoom fills).Satisfies
    (eventually (atom fun p _ => p.1 = 10)) := by
  have := tank_fills
  mc_hammer [belowTen, hasRoom, fills]

end MCHammer.Examples.Tank

#print axioms MCHammer.Examples.Tank.tank_le_ten
#print axioms MCHammer.Examples.Tank.tank_valve_le_ten
#print axioms MCHammer.Examples.Tank.tank_fills
#print axioms MCHammer.Examples.Tank.tank_valve_fills
