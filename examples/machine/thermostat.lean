import MCHammer.ModelCheck

/-!
# A thermostat: integers and naturals

The heater runs below 19 degrees and, once running, until the room is warmer than 21; it adds the
power its controller chooses, and the room loses one or two degrees a cycle. If the controller
heats by at least 3 degrees without heating past 25, the room stays between 17 and 24 degrees and
the heater runs at most five cycles in a row.

An `Int` or `Nat` field needs an interval, `mc_hammer bounds [("path", lo, hi), …]` with the
field's path (`fst`, `snd` in a pair, `input…` in the input), and is stored in the bits it needs.
rIC3 proves, with the property, that no run leaves the intervals of the state, here the range of
the temperature sensor; `omega` proves that the assumption keeps the input in its intervals. The
power's interval follows only in the states of the box `within`, which rIC3 checks too.
-/

open MCHammer

namespace MCHammer.Examples.Thermostat

structure Room where
  temp : Int    -- degrees
  burst : Nat   -- cycles the heater has run in a row
  deriving Repr

/-- A cycle, with the heater's power and the room's loss as the input. -/
def step (s : Room) (i : Nat × Int) : Room :=
  let on := s.temp < 19 || (0 < s.burst && s.temp ≤ 21)
  { temp := s.temp - i.2 + (if on then i.1 else 0), burst := if on then s.burst + 1 else 0 }

def room : Machine Room (Nat × Int) := ⟨⟨20, 0⟩, step⟩

theorem comfortable :
    room.AlwaysUnder (fun s i => 3 ≤ i.1 ∧ s.temp + i.1 ≤ 25 ∧ 1 ≤ i.2 ∧ i.2 ≤ 2)
      fun s _ => 17 ≤ s.temp ∧ s.temp ≤ 24 ∧ s.burst ≤ 5 := by
  mc_hammer bounds [("temp", -40, 85), ("burst", 0, 5), ("input.fst", 3, 8), ("input.snd", 1, 2)]
    within [("temp", 17, 24)]

end MCHammer.Examples.Thermostat

#print axioms MCHammer.Examples.Thermostat.comfortable
