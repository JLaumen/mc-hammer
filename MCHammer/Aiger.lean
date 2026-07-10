module

@[expose] public section

/-!
# AIGER circuits

The data of an AIGER 1.9 circuit (`Circuit`), part of the specification (`Aiger/Semantics`).
Literals keep their on-disk form: `2 * v` is variable `v`, `2 * v + 1` its negation, and
variable 0 is the constant false. `Circuit.binary` decides the binary order, which the reader
produces and the checker requires.
-/

namespace MCHammer
namespace Aiger

/-- An AIGER literal in its standard unsigned encoding. -/
abbrev Lit := Nat

namespace Lit

/-- The variable of `lit`. -/
@[inline] def var (lit : Lit) : Nat := lit / 2

/-- Whether `lit` is a negation. -/
@[inline] def inverted (lit : Lit) : Bool := lit % 2 == 1

/-- The value of `lit` under the valuation `σ`, with variable 0 false; in a state, `Lit.evalAt`. -/
@[inline] def eval (σ : Nat → Bool) (lit : Lit) : Bool :=
  let value := if lit.var = 0 then false else σ lit.var
  value ^^ lit.inverted

@[simp] theorem eval_zero (σ : Nat → Bool) : eval σ 0 = false := by
  simp [eval, var, inverted]

@[simp] theorem eval_one (σ : Nat → Bool) : eval σ 1 = true := by
  simp [eval, var, inverted]

theorem eval_two_mul {σ : Nat → Bool} {v : Nat} (h : 0 < v) : eval σ (2 * v) = σ v := by
  simp [eval, var, inverted, Nat.pos_iff_ne_zero.mp h]

end Lit

/-- A latch declaration (`current`, `next`, `reset`). -/
structure Latch where
  current : Lit
  next : Lit
  reset : Lit
  deriving Repr, DecidableEq, Inhabited

/-- An AND declaration (`lhs = rhs0 ∧ rhs1`). -/
structure AndGate where
  lhs : Lit
  rhs0 : Lit
  rhs1 : Lit
  deriving Repr, DecidableEq, Inhabited

/-- The semantic sections of an AIGER 1.9 model or witness. -/
structure Circuit where
  maxVar : Nat
  inputs : Array Lit := #[]
  latches : Array Latch := #[]
  outputs : Array Lit := #[]
  ands : Array AndGate := #[]
  bad : Array Lit := #[]
  constraints : Array Lit := #[]
  justice : Array (Array Lit) := #[]
  fairness : Array Lit := #[]
  deriving Repr, DecidableEq, Inhabited

/-- Binary AIGER order: input `i` is variable `i + 1`, latch `k` variable `I + 1 + k`, and gate
`k` defines variable `I + L + 1 + k` from smaller literals; `Circuit.Binary` (`Aig`) states it. -/
def Circuit.binary (c : Circuit) : Bool :=
  c.maxVar == c.inputs.size + c.latches.size + c.ands.size &&
    (c.inputs.zipIdx.all fun (l, i) => l == 2 * (i + 1)) &&
    (c.latches.zipIdx.all fun (l, k) => l.current == 2 * (c.inputs.size + 1 + k)) &&
    c.ands.zipIdx.all fun (g, k) =>
      g.lhs == 2 * (c.inputs.size + c.latches.size + 1 + k) && g.rhs0 < g.lhs && g.rhs1 < g.lhs

end Aiger
end MCHammer
