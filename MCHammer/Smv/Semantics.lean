module

public import MCHammer.Smv.Syntax

@[expose] public section

/-!
# Semantics of SMV programs

This module is the specification that the SMV theorems are stated against.
A state assigns an integer to every name. A program denotes a transition
system:

* a path starts in a state satisfying the `INIT` constraints and the
  assignments `init(x) := c`;
* every state gives every declared name a value of its type and satisfies the
  `INVAR` constraints and the assignments `x := c`;
* consecutive states satisfy the `TRANS` constraints and the assignments
  `next(x) := c`;
* an infinite path is fair when every fairness condition holds infinitely
  often.

An assignment holds when its variable, in the state it constrains (the
successor for `next(x) := c`), takes one of the values of its right side
(`Choice.has`); a `case` without a matching condition has no value. A
condition holds when its value is nonzero. Names that nothing restricts take
arbitrary values of their types in every state; names that are not declared
are Boolean. An input (`Program.ivars`, the `IVAR`s) is a name like any other:
the transition out of a state reads its value in that state, which makes it
NuSMV's input that labels the transition when `INIT`, `INVAR`, the invariant
specifications, and `next` do not read it; the reader has rejected every
other use that NuSMV rejects. `next x` outside a transition reads the current
state. Division and `mod` round toward zero, as in NuSMV; a division by zero,
which NuSMV reports as an error, has `Int.tdiv`'s value `0` and `mod` by zero
returns the dividend.

* `Program.InvariantsHold`: every invariant specification holds in every
  state of every finite path;
* `Program.LtlHolds`: every LTL specification holds at the start of every
  fair infinite path;
* `Program.Correct`: both; `Program.Incorrect`: `¬ Correct`;
  `Program.Satisfies s` and `Program.Violates s` for one specification.
-/

namespace MCHammer
namespace Smv

/-- A valuation of every name. -/
abbrev State := Name → Int

/-- A value read as a condition: nonzero values are true. -/
def truth (v : Int) : Bool := v != 0

/-- A truth value as an integer. -/
def ofBool (b : Bool) : Int := if b then 1 else 0

@[simp] theorem truth_ofBool (b : Bool) : truth (ofBool b) = b := by cases b <;> rfl

@[simp] theorem truth_zero : truth 0 = false := rfl

@[simp] theorem truth_one : truth 1 = true := rfl

/-- The value of a unary operator. -/
def UnOp.eval : UnOp → Int → Int
  | not, a => ofBool !truth a
  | neg, a => -a

/-- The value of a binary operator. -/
def BinOp.eval : BinOp → Int → Int → Int
  | and, a, b => ofBool (truth a && truth b)
  | or, a, b => ofBool (truth a || truth b)
  | xor, a, b => ofBool (truth a ^^ truth b)
  | implies, a, b => ofBool (!truth a || truth b)
  | iff, a, b => ofBool (truth a == truth b)
  | eq, a, b => ofBool (decide (a = b))
  | lt, a, b => ofBool (decide (a < b))
  | le, a, b => ofBool (decide (a ≤ b))
  | add, a, b => a + b
  | sub, a, b => a - b
  | mul, a, b => a * b
  | div, a, b => a.tdiv b
  | mod, a, b => a.tmod b

namespace Expr

/-- Evaluate an expression in a state `s` with successor `t`. -/
def eval (s t : State) : Expr → Int
  | const value => value
  | var name => s name
  | next name => t name
  | un op arg => op.eval (arg.eval s t)
  | bin op left right => op.eval (left.eval s t) (right.eval s t)
  | ite cond thenExpr elseExpr =>
      if truth (cond.eval s t) then thenExpr.eval s t else elseExpr.eval s t

/-- An expression holds when its value is nonzero. -/
def holds (s t : State) (e : Expr) : Bool := truth (e.eval s t)

/-- Evaluate an expression in a single state. -/
abbrev evalAt (s : State) (e : Expr) : Int := e.eval s s

/-- An expression holds in a single state. -/
abbrev holdsAt (s : State) (e : Expr) : Bool := e.holds s s

end Expr

/-- The values of a type. -/
def Ty.mem : Ty → Int → Bool
  | bool, v => v == 0 || v == 1
  | range lo hi, v => decide (lo ≤ v) && decide (v ≤ hi)
  | enum values, v => values.contains v
  | integer, _ => true

namespace Ltl

/-- Satisfaction of an LTL formula at position `k` of an infinite sequence of
states. -/
def Holds (π : Nat → State) : Ltl → Nat → Prop
  | atom expr, k => expr.holdsAt (π k) = true
  | not arg, k => ¬ arg.Holds π k
  | and left right, k => left.Holds π k ∧ right.Holds π k
  | or left right, k => left.Holds π k ∨ right.Holds π k
  | implies left right, k => left.Holds π k → right.Holds π k
  | iff left right, k => (left.Holds π k ↔ right.Holds π k)
  | next arg, k => arg.Holds π (k + 1)
  | eventually arg, k => ∃ j, k ≤ j ∧ arg.Holds π j
  | always arg, k => ∀ j, k ≤ j → arg.Holds π j
  | «until» left right, k =>
      ∃ j, k ≤ j ∧ right.Holds π j ∧ ∀ i, k ≤ i → i < j → left.Holds π i
  | release left right, k =>
      ∀ j, k ≤ j → right.Holds π j ∨ ∃ i, k ≤ i ∧ i < j ∧ left.Holds π i

end Ltl

/-- `v` is one of the values of a right side in a state `s` with successor
`t`. -/
def Choice.has (s t : State) (v : Int) : Choice → Bool
  | expr e => decide (v = e.eval s t)
  | set choices => choices.any fun e => decide (v = e.eval s t)
  | ite cond thenChoice elseChoice =>
      if truth (cond.eval s t) then thenChoice.has s t v else elseChoice.has s t v

/-- An assignment holds in a state `s` with successor `t`: its variable, in
`t` for `next(x) := c` and in `s` otherwise, is one of the values of `c`. -/
def Assign.holds (s t : State) (assign : Assign) : Bool :=
  assign.rhs.has s t (match assign.kind with
    | .next => t assign.var
    | _ => s assign.var)

namespace Program

variable (P : Program)

/-- The type of a name: its declared type, and Boolean for an undeclared
name. -/
def typeOf (x : Name) : Ty := ((P.vars ++ P.ivars).lookup x).getD .bool

/-- Every name has a value of its type. -/
def Typed (s : State) : Prop :=
  ∀ x, (P.typeOf x).mem (s x) = true

/-- `s` can start a path: it satisfies the `INIT` constraints and the assignments `init(x) := c`. -/
def InitialAt (s : State) : Prop :=
  (∀ e ∈ P.init, e.holdsAt s = true) ∧ ∀ a ∈ P.assigns, a.kind = .init → a.holds s s = true

/-- `s` can be a state of a path: every name has a value of its type, and `s` satisfies the
`INVAR` constraints and the assignments `x := c`. -/
def InvarAt (s : State) : Prop :=
  P.Typed s ∧ (∀ e ∈ P.invar, e.holdsAt s = true) ∧
    ∀ a ∈ P.assigns, a.kind = .invar → a.holds s s = true

/-- `s` can step to `t`: they satisfy the `TRANS` constraints and the assignments
`next(x) := c`. -/
def TransAt (s t : State) : Prop :=
  (∀ e ∈ P.trans, e.holds s t = true) ∧ ∀ a ∈ P.assigns, a.kind = .next → a.holds s t = true

/-- `π 0, …, π n` is a path of the program. -/
def FinitePath (π : Nat → State) (n : Nat) : Prop :=
  P.InitialAt (π 0) ∧ (∀ i, i ≤ n → P.InvarAt (π i)) ∧
    ∀ i, i < n → P.TransAt (π i) (π (i + 1))

/-- `π` is an infinite path of the program. -/
def InfinitePath (π : Nat → State) : Prop :=
  P.InitialAt (π 0) ∧ (∀ i, P.InvarAt (π i)) ∧ ∀ i, P.TransAt (π i) (π (i + 1))

/-- Every fairness condition holds infinitely often on `π`. -/
def Fair (π : Nat → State) : Prop :=
  ∀ e ∈ P.fairness, ∀ k, ∃ j, k ≤ j ∧ e.holdsAt (π j) = true

/-- Every invariant specification holds in every reachable state. -/
def InvariantsHold : Prop :=
  ∀ p ∈ P.invarSpecs, ∀ π n, P.FinitePath π n → p.holdsAt (π n) = true

/-- Every LTL specification holds on every fair infinite path. -/
def LtlHolds : Prop :=
  ∀ φ ∈ P.ltlSpecs, ∀ π, P.InfinitePath π → P.Fair π → φ.Holds π 0

/-- The program satisfies all its specifications. -/
def Correct : Prop :=
  P.InvariantsHold ∧ P.LtlHolds

/-- The program violates one of its specifications. -/
def Incorrect : Prop :=
  ¬ P.Correct

/-- Specification `s` holds. A reference to no specification holds
vacuously. -/
def Satisfies : Spec → Prop
  | .invar i => ∀ p ∈ P.invarSpecs[i]?, ∀ π n, P.FinitePath π n → p.holdsAt (π n) = true
  | .ltl i => ∀ φ ∈ P.ltlSpecs[i]?, ∀ π, P.InfinitePath π → P.Fair π → φ.Holds π 0

/-- Specification `s` fails. -/
def Violates (s : Spec) : Prop :=
  ¬ P.Satisfies s

/-- The specification with `NAME` `name`. An unknown name refers to no
specification. -/
def spec (name : String) : Spec :=
  (P.specNames.lookup name).getD (.invar P.invarSpecs.length)

end Program

end Smv
end MCHammer
