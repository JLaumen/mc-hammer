module

public import MCHammer.Aiger
public import MCHammer.TransitionSystem

@[expose] public section

/-!
# Semantics of AIGER circuits

This module is the specification that mc-hammer's theorems are stated
against. A circuit state is a total valuation of its variables, including AND
gate outputs. A state is admissible when every AND equation and every state
constraint holds; traces start in an admissible reset state and consist of
admissible states. The circuit denotes the transition system
`Circuit.system`, and the public properties are

* `Circuit.IsSafe`: no reachable state asserts a safety literal (the bad
  literals, or the outputs when the circuit has no bad or justice section);
* `Circuit.IsLive`: on every infinite trace, each justice group has a fairness
  or justice literal that is eventually always false; equivalently, no trace
  asserts all of a group's literals infinitely often;
* `Circuit.IsUnsafe`: `¬ IsSafe`;
* `Circuit.IsNotLive`: `¬ IsLive`, the liveness counterpart of `IsUnsafe`.

Liveness signals follow the Certifaiger convention: the signal for a fairness
or justice literal holds on an edge when the literal is false in its source
state.
-/

namespace MCHammer
namespace Aiger

/-- A total valuation of the variables declared by `c` (including variable 0). -/
abbrev Circuit.Assignment (c : Circuit) := BitVec (c.maxVar + 1)

namespace Lit

/-- The value of `lit` in the state `s`, with variable 0 false. -/
@[inline] def evalAt (s : BitVec width) (lit : Lit) : Bool :=
  eval s.getLsbD lit

theorem evalAt_of_pos {s : BitVec width} {lit : Lit} (h : 0 < lit / 2) :
    evalAt s lit = (s.getLsbD (lit / 2) ^^ (lit % 2 == 1)) := by
  simp [evalAt, eval, var, inverted, Nat.pos_iff_ne_zero.mp h]

end Lit

namespace Circuit

/-- Every AND-gate output equals the conjunction of its inputs. -/
def CombinationalAt (c : Circuit) (s : c.Assignment) : Prop :=
  ∀ gate ∈ c.ands, Lit.evalAt s gate.lhs = (Lit.evalAt s gate.rhs0 && Lit.evalAt s gate.rhs1)

/-- Every state-constraint literal is true. -/
def ConstraintsHoldAt (c : Circuit) (s : c.Assignment) : Prop :=
  ∀ lit ∈ c.constraints, Lit.evalAt s lit = true

/-- The properties interpreted as safety outputs by this circuit. -/
def safetyProperties (c : Circuit) : Array Lit :=
  if c.bad.isEmpty && c.justice.isEmpty then c.outputs else c.bad

/-- Every safety property literal is false. -/
def SafeAtAssignment (c : Circuit) (s : c.Assignment) : Prop :=
  ∀ lit ∈ c.safetyProperties, Lit.evalAt s lit = false

/-- Every latch takes the value of its next-state literal. -/
def IsTransitionAt (c : Circuit) (s t : c.Assignment) : Prop :=
  ∀ latch ∈ c.latches, t.getLsbD latch.current.var = Lit.evalAt s latch.next

/-- Every latch agrees with its (possibly generalized) reset literal. -/
def IsResetAt (c : Circuit) (s : c.Assignment) : Prop :=
  ∀ latch ∈ c.latches, s.getLsbD latch.current.var = Lit.evalAt s latch.reset

/-- Interpret a circuit as a constrained transition system with the given
liveness signals. `Circuit.system` fixes the signals for the circuit's own
properties; certificate witnesses use other signal readings. -/
def toTransitionSystem (c : Circuit)
    (live : List (List (EdgePred c.Assignment))) :
    TransitionSystem c.Assignment where
  initial s := c.CombinationalAt s ∧ c.IsResetAt s
  step := c.IsTransitionAt
  constraint s := c.CombinationalAt s ∧ c.ConstraintsHoldAt s
  safe := c.SafeAtAssignment
  live := live

/-- Liveness signal groups: one group per justice property, containing every
fairness signal followed by the justice row's signals. The signal for literal
`lit` holds on edge `(s, t)` when `value s t lit = false`. -/
def liveGroupsBy (c : Circuit) (value : σ → σ → Lit → Bool) :
    List (List (EdgePred σ)) :=
  c.justice.toList.map fun row =>
    c.fairness.toList.map (fun lit s t => value s t lit = false) ++
    row.toList.map (fun lit s t => value s t lit = false)

/-- A circuit reads its own fairness and justice literals in the source state
of each edge. -/
def sourceValue (c : Circuit) (s _t : c.Assignment) (lit : Lit) : Bool :=
  Lit.evalAt s lit

/-- The circuit's own liveness signal groups. -/
def liveGroups (c : Circuit) : List (List (EdgePred c.Assignment)) :=
  c.liveGroupsBy c.sourceValue

/-- The transition system denoted by a circuit. -/
def system (c : Circuit) : TransitionSystem c.Assignment :=
  c.toTransitionSystem c.liveGroups

/-- Every reachable admissible state satisfies the circuit's safety properties. -/
def IsSafe (c : Circuit) : Prop :=
  c.system.IsSafe

/-- Some reachable admissible state violates a safety property. -/
def IsUnsafe (c : Circuit) : Prop :=
  ¬ c.IsSafe

/-- On every infinite admissible trace, each justice group has a signal that
eventually holds forever. -/
def IsLive (c : Circuit) : Prop :=
  c.system.IsLive

/-- Some infinite admissible trace violates liveness: one justice group has all
its signals holding infinitely often. -/
def IsNotLive (c : Circuit) : Prop :=
  ¬ c.IsLive

/-- The circuit with its liveness properties (justice and fairness) removed. -/
def safetyPart (c : Circuit) : Circuit :=
  { c with justice := #[], fairness := #[] }

/-- The circuit with its bad properties removed. -/
def livenessPart (c : Circuit) : Circuit :=
  { c with bad := #[] }

/-- Safety is decided by the safety part, which keeps the safety properties
of `c` as long as `c` has bad properties or no justice properties. -/
theorem isSafe_of_safetyPart {c : Circuit}
    (keeps : c.bad.isEmpty = false ∨ c.justice.isEmpty = true)
    (safe : c.safetyPart.IsSafe) : c.IsSafe := by
  have properties : c.safetyPart.safetyProperties = c.safetyProperties := by
    rcases keeps with bad | justice <;> simp [safetyProperties, safetyPart, bad, justice]
  intro trace n htrace lit member
  exact safe trace n htrace lit (properties ▸ member)

/-- Liveness is decided by the liveness part, which has the same transition
system and the same justice and fairness properties as `c`. -/
theorem isLive_of_livenessPart {c : Circuit}
    (live : c.livenessPart.IsLive) : c.IsLive :=
  live

/-- A circuit without safety properties is safe. -/
theorem isSafe_of_safetyProperties_isEmpty {c : Circuit}
    (empty : c.safetyProperties.isEmpty = true) : c.IsSafe := by
  intro trace n _ lit member
  simp [Array.isEmpty_iff.mp empty] at member

/-- A circuit without justice properties is live. -/
theorem isLive_of_justice_isEmpty {c : Circuit}
    (empty : c.justice.isEmpty = true) : c.IsLive := by
  intro trace _ signals member
  simp [system, toTransitionSystem, liveGroups, liveGroupsBy, Array.isEmpty_iff.mp empty] at member

/-- On an infinite trace of a live circuit, some fairness or justice literal of each justice
group is eventually always false. -/
theorem IsLive.not_infOften {c : Circuit} (h : c.IsLive) {trace : Nat → c.Assignment}
    (ht : c.system.InfiniteTrace trace) {row : Array Lit} (hrow : row ∈ c.justice.toList) :
    ¬ ∀ lit ∈ c.fairness.toList ++ row.toList, ∀ k, ∃ j, k ≤ j ∧ Lit.evalAt (trace j) lit := by
  intro hall
  obtain ⟨k, signal, msig, always⟩ := h trace ht _ (List.mem_map_of_mem hrow)
  rw [← List.map_append, List.mem_map] at msig
  obtain ⟨lit, mlit, rfl⟩ := msig
  obtain ⟨j, hkj, hj⟩ := hall lit mlit k
  simpa [sourceValue, hj] using always j hkj

/-- Circuit states are fixed-width bit vectors, so every trace eventually recurs. -/
theorem eventuallyRecurrent (c : Circuit) (trace : Nat → c.Assignment) :
    EventuallyRecurrent trace :=
  eventuallyRecurrent_of_finite trace (List.ofFn BitVec.ofFin) fun n =>
    List.mem_ofFn.mpr ⟨_, BitVec.ofFin_toFin (trace n)⟩

end Circuit

end Aiger
end MCHammer
