module

public import MCHammer.Smv.Semantics
public import MCHammer.Aig

@[expose] public section

/-!
# Symbolic LTL tableau

The translation to AIGER checks an LTL specification `φ` by searching for a path that satisfies
`¬ φ`, with a symbolic tableau of `¬ φ` in negation normal form. `Ltl.toNnf` rewrites a formula,
or its negation, into `Nnf` (`Ltl.holds_toNnf_true`), whose temporal operators are `next`,
`until`, and `release`, and whose negations sit on atoms. Every temporal node owns a guess,
numbered in preorder from a base index, that predicts that the node holds in the next state.
`Nnf.eval` evaluates a formula in one state from its atoms and guesses.

All subformulas of an `Nnf` formula occur positively, so a run of guesses only has to keep the
predictions that it makes: a run is *consistent* when every guess that is true comes true
(`Nnf.Step` on every pair of consecutive states), and *accepting* when for every until node the
until is false or its right side holds infinitely often. Release nodes need no acceptance condition.
`Nnf.holds_of_eval` shows that on consistent accepting runs every node that evaluates to true holds;
`Nnf.canonical` gives every sequence a consistent and accepting run on which the nodes evaluate to
their truth (`Nnf.faithful_canonical`).

The tableau's gates (`Nnf.tableau`, `Nnf.tableau_means`) and the check of a lasso's guesses
(`Nnf.lassoB`, `Nnf.holds_of_lassoB`) take the atoms' literals and values as arguments, so that
programs (`Smv/Translate`, `Smv/Witness`) and Lean machines share them.
-/

namespace MCHammer
namespace Smv

/-- LTL in negation normal form, with `next`, `until`, and `release` as the temporal operators.
Negations are part of the atoms. -/
inductive Nnf where
  | atom (expr : Expr)
  | and (left right : Nnf)
  | or (left right : Nnf)
  | next (arg : Nnf)
  | «until» (left right : Nnf)
  | release (left right : Nnf)

/-- `φ` in negation normal form, or `¬ φ` when `neg` holds. -/
def Ltl.toNnf : Bool → Ltl → Nnf
  | false, atom e => .atom e
  | true, atom e => .atom (.un .not e)
  | neg, not arg => toNnf (!neg) arg
  | false, and left right => .and (toNnf false left) (toNnf false right)
  | true, and left right => .or (toNnf true left) (toNnf true right)
  | false, or left right => .or (toNnf false left) (toNnf false right)
  | true, or left right => .and (toNnf true left) (toNnf true right)
  | false, implies left right => .or (toNnf true left) (toNnf false right)
  | true, implies left right => .and (toNnf false left) (toNnf true right)
  | false, iff left right =>
      .or (.and (toNnf false left) (toNnf false right)) (.and (toNnf true left) (toNnf true right))
  | true, iff left right =>
      .or (.and (toNnf false left) (toNnf true right)) (.and (toNnf true left) (toNnf false right))
  | neg, next arg => .next (toNnf neg arg)
  | false, eventually arg => .until (.atom (.const 1)) (toNnf false arg)
  | true, eventually arg => .release (.atom (.const 0)) (toNnf true arg)
  | false, always arg => .release (.atom (.const 0)) (toNnf false arg)
  | true, always arg => .until (.atom (.const 1)) (toNnf true arg)
  | false, «until» left right => .until (toNnf false left) (toNnf false right)
  | true, «until» left right => .release (toNnf true left) (toNnf true right)
  | false, release left right => .release (toNnf false left) (toNnf false right)
  | true, release left right => .until (toNnf true left) (toNnf true right)

namespace Nnf

/-- The number of temporal nodes, which is the number of guesses. -/
def count : Nnf → Nat
  | atom _ => 0
  | and left right | or left right => left.count + right.count
  | next arg => arg.count + 1
  | «until» left right | release left right => left.count + right.count + 1

/-- Satisfaction over a sequence of atom valuations `a e k`. -/
def Holds (a : Expr → Nat → Bool) : Nnf → Nat → Prop
  | atom expr, k => a expr k = true
  | and left right, k => left.Holds a k ∧ right.Holds a k
  | or left right, k => left.Holds a k ∨ right.Holds a k
  | next arg, k => arg.Holds a (k + 1)
  | «until» left right, k =>
      ∃ j, k ≤ j ∧ right.Holds a j ∧ ∀ i, k ≤ i → i < j → left.Holds a i
  | release left right, k =>
      ∀ j, k ≤ j → right.Holds a j ∨ ∃ i, k ≤ i ∧ i < j ∧ left.Holds a i

/-- Evaluate a formula whose guesses are numbered from `base` in one state. -/
def eval (atom : Expr → Bool) (guess : Nat → Bool) : Nat → Nnf → Bool
  | _, .atom expr => atom expr
  | base, and left right => eval atom guess base left && eval atom guess (base + left.count) right
  | base, or left right => eval atom guess base left || eval atom guess (base + left.count) right
  | base, next _ => guess base
  | base, «until» left right =>
      eval atom guess (base + 1 + left.count) right ||
        (eval atom guess (base + 1) left && guess base)
  | base, release left right =>
      eval atom guess (base + 1 + left.count) right &&
        (eval atom guess (base + 1) left || guess base)

/-- Every guess that `prev` made true in the previous state came true in the current state, whose
atoms and guesses are `atom` and `guess`. -/
def Step (prev : Nat → Bool) (atom : Expr → Bool) (guess : Nat → Bool) : Nat → Nnf → Prop
  | _, .atom _ => True
  | base, and left right | base, or left right =>
      Step prev atom guess base left ∧ Step prev atom guess (base + left.count) right
  | base, next arg =>
      (prev base = true → eval atom guess (base + 1) arg = true) ∧
        Step prev atom guess (base + 1) arg
  | base, «until» left right =>
      (prev base = true → eval atom guess base (.until left right) = true) ∧
        Step prev atom guess (base + 1) left ∧ Step prev atom guess (base + 1 + left.count) right
  | base, release left right =>
      (prev base = true → eval atom guess base (.release left right) = true) ∧
        Step prev atom guess (base + 1) left ∧ Step prev atom guess (base + 1 + left.count) right

/-- `f` holds infinitely often. -/
def InfOften (f : Nat → Bool) : Prop :=
  ∀ k, ∃ j, k ≤ j ∧ f j = true

variable (a : Expr → Nat → Bool) (g : Nat → Nat → Bool)

/-- The value of a node at time `k`. -/
abbrev evalAt (k base : Nat) (φ : Nnf) : Bool :=
  eval (a · k) (g · k) base φ

/-- The acceptance condition of an until node in one state. -/
def acceptValue (atom : Expr → Bool) (guess : Nat → Bool) (base : Nat) (left right : Nnf) : Bool :=
  !eval atom guess base (.until left right) || eval atom guess (base + 1 + left.count) right

/-- Every until node is false or has its right side true infinitely often. -/
def Accepting : Nat → Nnf → Prop
  | _, .atom _ => True
  | base, and left right | base, or left right =>
      Accepting base left ∧ Accepting (base + left.count) right
  | base, next arg => Accepting (base + 1) arg
  | base, «until» left right =>
      InfOften (fun k => acceptValue (a · k) (g · k) base left right) ∧
        Accepting (base + 1) left ∧ Accepting (base + 1 + left.count) right
  | base, release left right => Accepting (base + 1) left ∧ Accepting (base + 1 + left.count) right

/-- The acceptance conditions of the until nodes, in preorder. -/
def acceptFns : Nat → Nnf → List ((Expr → Bool) → (Nat → Bool) → Bool)
  | _, .atom _ => []
  | base, and left right | base, or left right =>
      acceptFns base left ++ acceptFns (base + left.count) right
  | base, next arg => acceptFns (base + 1) arg
  | base, «until» left right =>
      (fun atom guess => acceptValue atom guess base left right) ::
        (acceptFns (base + 1) left ++ acceptFns (base + 1 + left.count) right)
  | base, release left right => acceptFns (base + 1) left ++ acceptFns (base + 1 + left.count) right

/-- Every guess that is true comes true. -/
def Consistent (base : Nat) (φ : Nnf) : Prop :=
  ∀ k, Step (g · k) (a · (k + 1)) (g · (k + 1)) base φ

variable {a g}

theorem accepting_iff : ∀ (base : Nat) (φ : Nnf), Accepting a g base φ ↔
    ∀ f ∈ acceptFns base φ, InfOften (fun k => f (a · k) (g · k))
  | _, .atom _ => by simp [Accepting, acceptFns]
  | base, .and left right | base, .or left right | base, .release left right
  | base, .until left right => by
      simp only [Accepting, acceptFns, List.forall_mem_cons, List.forall_mem_append,
        accepting_iff _ left, accepting_iff _ right]
  | base, .next arg => accepting_iff (base + 1) arg

private theorem holds_until_iff {left right : Nnf} {k : Nat} :
    (Nnf.until left right).Holds a k ↔
      right.Holds a k ∨ (left.Holds a k ∧ (Nnf.until left right).Holds a (k + 1)) := by
  simp only [Holds]; grind

private theorem holds_release_iff {left right : Nnf} {k : Nat} :
    (Nnf.release left right).Holds a k ↔
      right.Holds a k ∧ (left.Holds a k ∨ (Nnf.release left right).Holds a (k + 1)) := by
  simp only [Holds]; grind

/-! ## Consistent accepting runs are sound -/

/-- On a consistent accepting run, every node that evaluates to true holds. -/
theorem holds_of_eval : ∀ (φ : Nnf) (base : Nat),
    Consistent a g base φ → Accepting a g base φ →
      ∀ k, evalAt a g k base φ = true → φ.Holds a k
  | .atom _, _, _, _, _, h => h
  | .and left right, base, hc, ha, k, h => by
      simp only [evalAt, eval, Bool.and_eq_true] at h
      exact ⟨holds_of_eval left base (fun k => (hc k).1) ha.1 k h.1,
        holds_of_eval right _ (fun k => (hc k).2) ha.2 k h.2⟩
  | .or left right, base, hc, ha, k, h => by
      simp only [evalAt, eval, Bool.or_eq_true] at h
      exact h.elim (fun h => .inl (holds_of_eval left base (fun k => (hc k).1) ha.1 k h))
        (fun h => .inr (holds_of_eval right _ (fun k => (hc k).2) ha.2 k h))
  | .next arg, base, hc, ha, k, h =>
      holds_of_eval arg (base + 1) (fun k => (hc k).2) ha (k + 1) ((hc k).1 h)
  | .until left right, base, hc, ha, k, hu => by
      have ihl := holds_of_eval left (base + 1) (fun k => (hc k).2.1) ha.2.1
      have ihr := holds_of_eval right (base + 1 + left.count) (fun k => (hc k).2.2) ha.2.2
      obtain ⟨j, hkj, hj⟩ := ha.1 k
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      clear hkj
      induction d generalizing k with
      | zero => exact holds_until_iff.mpr (.inl (ihr k (by simpa [acceptValue, hu] using hj)))
      | succ d ih =>
          -- A true until node that is not fulfilled now is true in the next state.
          simp only [evalAt, eval, Bool.or_eq_true, Bool.and_eq_true] at hu
          rcases hu with hr | ⟨hl, hg⟩
          · exact holds_until_iff.mpr (.inl (ihr k hr))
          · exact holds_until_iff.mpr (.inr ⟨ihl k hl,
              ih (k + 1) ((hc k).1 hg) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hj)⟩)
  | .release left right, base, hc, ha, k, hr => by
      have ihl := holds_of_eval left (base + 1) (fun k => (hc k).2.1) ha.1
      have ihr := holds_of_eval right (base + 1 + left.count) (fun k => (hc k).2.2) ha.2
      -- A true release node stays true until its left side holds.
      have stays : ∀ d, (∀ i, i < d → evalAt a g (k + i) (base + 1) left = false) →
          evalAt a g (k + d) base (.release left right) = true := by
        intro d
        induction d with
        | zero => intro _; simpa using hr
        | succ d ih =>
            intro hl
            have h := ih fun i hi => hl i (by omega)
            simp only [evalAt, eval, Bool.and_eq_true, Bool.or_eq_true] at h
            exact (hc (k + d)).1 (h.2.resolve_left (by simpa using hl d (by omega)))
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      by_cases some : ∃ i, i < d ∧ evalAt a g (k + i) (base + 1) left = true
      · obtain ⟨i, hi, h⟩ := some
        exact .inr ⟨k + i, by omega, by omega, ihl _ h⟩
      · have h := stays d fun i hi => Bool.eq_false_iff.mpr fun h => some ⟨i, hi, h⟩
        simp only [evalAt, eval, Bool.and_eq_true] at h
        exact .inl (ihr _ h.1)

/-! ## Faithful runs

A run is faithful when every guess is the truth of its prediction. Faithful runs exist for every
sequence, are consistent and accepting, and evaluate every node to its truth. -/

variable (a g) in
/-- Every guess is the truth of what it predicts. -/
def Faithful : Nat → Nnf → Prop
  | _, .atom _ => True
  | base, and left right | base, or left right =>
      Faithful base left ∧ Faithful (base + left.count) right
  | base, next arg => (∀ k, g base k = true ↔ arg.Holds a (k + 1)) ∧ Faithful (base + 1) arg
  | base, «until» left right =>
      (∀ k, g base k = true ↔ (Nnf.until left right).Holds a (k + 1)) ∧
        Faithful (base + 1) left ∧ Faithful (base + 1 + left.count) right
  | base, release left right =>
      (∀ k, g base k = true ↔ (Nnf.release left right).Holds a (k + 1)) ∧
        Faithful (base + 1) left ∧ Faithful (base + 1 + left.count) right

/-- Faithfulness only reads the guesses of the formula's own nodes. -/
theorem Faithful.congr {g' : Nat → Nat → Bool} : ∀ {φ : Nnf} {base : Nat},
    (∀ i, base ≤ i → i < base + φ.count → g i = g' i) →
      Faithful a g base φ → Faithful a g' base φ
  | .atom _, _, _, h => h
  | .and left right, base, same, h | .or left right, base, same, h =>
      ⟨Faithful.congr (fun i h1 h2 => same i h1 (by simp [count] at *; omega)) h.1,
        Faithful.congr (fun i h1 h2 => same i (by omega) (by simp [count] at *; omega)) h.2⟩
  | .next arg, base, same, h =>
      ⟨fun k => by rw [← same base (Nat.le_refl _) (by simp [count])]; exact h.1 k,
        Faithful.congr (fun i h1 h2 => same i (by omega) (by simp [count] at *; omega)) h.2⟩
  | .until left right, base, same, h | .release left right, base, same, h =>
      ⟨fun k => by rw [← same base (Nat.le_refl _) (by simp [count])]; exact h.1 k,
        Faithful.congr (fun i h1 h2 => same i (by omega) (by simp [count] at *; omega)) h.2.1,
        Faithful.congr (fun i h1 h2 => same i (by omega) (by simp [count] at *; omega)) h.2.2⟩

theorem Faithful.evalAt_iff : ∀ {φ : Nnf} {base : Nat}, Faithful a g base φ →
    ∀ k, (evalAt a g k base φ = true ↔ φ.Holds a k)
  | .atom _, _, _, k => Iff.rfl
  | .and _ _, _, h, k => by
      simp only [evalAt, eval, Bool.and_eq_true]
      exact and_congr (h.1.evalAt_iff k) (h.2.evalAt_iff k)
  | .or _ _, _, h, k => by
      simp only [evalAt, eval, Bool.or_eq_true]
      exact or_congr (h.1.evalAt_iff k) (h.2.evalAt_iff k)
  | .next _, _, h, k => h.1 k
  | .until _ _, _, h, k => by
      simp only [evalAt, eval, Bool.or_eq_true, Bool.and_eq_true]
      exact (or_congr (h.2.2.evalAt_iff k) (and_congr (h.2.1.evalAt_iff k) (h.1 k))).trans
        holds_until_iff.symm
  | .release _ _, _, h, k => by
      simp only [evalAt, eval, Bool.or_eq_true, Bool.and_eq_true]
      exact (and_congr (h.2.2.evalAt_iff k) (or_congr (h.2.1.evalAt_iff k) (h.1 k))).trans
        holds_release_iff.symm

theorem Faithful.step : ∀ {φ : Nnf} {base : Nat}, Faithful a g base φ →
    ∀ k, Step (g · k) (a · (k + 1)) (g · (k + 1)) base φ
  | .atom _, _, _, _ => trivial
  | .and _ _, _, h, k | .or _ _, _, h, k => ⟨h.1.step k, h.2.step k⟩
  | .next _, _, h, k => ⟨fun hg => (h.2.evalAt_iff (k + 1)).mpr ((h.1 k).mp hg), h.2.step k⟩
  | .until _ _, _, h, k | .release _ _, _, h, k =>
      ⟨fun hg => (h.evalAt_iff (k + 1)).mpr ((h.1 k).mp hg), h.2.1.step k, h.2.2.step k⟩

theorem Faithful.accepting : ∀ {φ : Nnf} {base : Nat}, Faithful a g base φ →
    Accepting a g base φ
  | .atom _, _, _ => trivial
  | .and _ _, _, h | .or _ _, _, h => ⟨h.1.accepting, h.2.accepting⟩
  | .next _, _, h => h.2.accepting
  | .release _ _, _, h => ⟨h.2.1.accepting, h.2.2.accepting⟩
  | .until left right, base, h => by
      refine ⟨fun k => ?_, h.2.1.accepting, h.2.2.accepting⟩
      have hu := h.evalAt_iff
      have hr := h.2.2.evalAt_iff
      simp only [evalAt] at hu hr
      by_cases holds : (Nnf.until left right).Holds a k
      · obtain ⟨j, hkj, hrj, _⟩ := id holds
        exact ⟨j, hkj, by simp [acceptValue, (hr j).mpr hrj]⟩
      · exact ⟨k, Nat.le_refl _, by simp [acceptValue, mt (hu k).mp holds]⟩

open Classical in
variable (a) in
/-- The faithful run of `φ` with guesses numbered from `base`. -/
noncomputable def canonical : Nat → Nnf → Nat → Nat → Bool
  | _, .atom _, _, _ => false
  | base, and left right, i, k | base, or left right, i, k =>
      if i < base + left.count then canonical base left i k
      else canonical (base + left.count) right i k
  | base, next arg, i, k =>
      if i = base then decide (arg.Holds a (k + 1)) else canonical (base + 1) arg i k
  | base, «until» left right, i, k =>
      if i = base then decide ((Nnf.until left right).Holds a (k + 1))
      else if i < base + 1 + left.count then canonical (base + 1) left i k
      else canonical (base + 1 + left.count) right i k
  | base, release left right, i, k =>
      if i = base then decide ((Nnf.release left right).Holds a (k + 1))
      else if i < base + 1 + left.count then canonical (base + 1) left i k
      else canonical (base + 1 + left.count) right i k

/-- The canonical run is faithful. -/
theorem faithful_canonical : ∀ (φ : Nnf) (base : Nat), Faithful a (canonical a base φ) base φ
  | .atom _, _ => trivial
  | .and left right, base | .or left right, base =>
      ⟨(faithful_canonical left base).congr fun i _ h2 => by simp [canonical, h2],
        (faithful_canonical right _).congr fun i h1 _ => by
          simp [canonical, Nat.not_lt.mpr h1]⟩
  | .next arg, base =>
      ⟨fun k => by simp [canonical],
        (faithful_canonical arg _).congr fun i h1 _ => by
          simp [canonical, show i ≠ base by omega]⟩
  | .until left right, base | .release left right, base =>
      ⟨fun k => by simp [canonical],
        (faithful_canonical left _).congr fun i h1 h2 => by
          simp [canonical, show i ≠ base by omega, show i < base + 1 + left.count by omega],
        (faithful_canonical right _).congr fun i h1 _ => by
          simp [canonical, show i ≠ base by omega, show ¬ i < base + 1 + left.count by omega]⟩

end Nnf

/-! ## Rewriting into negation normal form -/

/-- The atom valuation of a sequence of states. -/
def atomsOf (π : Nat → State) (e : Expr) (k : Nat) : Bool := e.holdsAt (π k)

private theorem Ltl.holds_toNnf (π : Nat → State) (φ : Ltl) : ∀ (neg : Bool) (k : Nat),
    (φ.toNnf neg).Holds (atomsOf π) k ↔ (if neg then ¬ φ.Holds π k else φ.Holds π k) := by
  induction φ <;> intro neg k <;> cases neg <;>
    simp [toNnf, Nnf.Holds, Holds, atomsOf, Expr.holds, Expr.eval, UnOp.eval, *] <;> grind

/-- The negation normal form of `¬ φ` holds exactly when `φ` does not. -/
theorem Ltl.holds_toNnf_true (π : Nat → State) (φ : Ltl) (k : Nat) :
    (φ.toNnf true).Holds (atomsOf π) k ↔ ¬ φ.Holds π k := by
  simpa using holds_toNnf π φ true k

/-! ## Gates -/

namespace Nnf

open Aiger Aig

/-- The gates of a formula in negation normal form whose guesses are numbered from `base`, with the
atoms' literals built by `atom`, the guesses `guess`, and their previous values `prev`: its value,
its constraints `prev → prediction`, and the acceptance literals of its until nodes
(`tableau_means`). -/
def tableau (atom : Expr → StateM Aig Lit) (guess prev : Nat → Lit) :
    Nat → Nnf → StateM Aig (Lit × List Lit × List Lit)
  | _, .atom e => do return (← atom e, [], [])
  | base, .and l r => do
      let (a, cs, as) ← tableau atom guess prev base l
      let (b, cs', as') ← tableau atom guess prev (base + l.count) r
      return (← mkAnd a b, cs ++ cs', as ++ as')
  | base, .or l r => do
      let (a, cs, as) ← tableau atom guess prev base l
      let (b, cs', as') ← tableau atom guess prev (base + l.count) r
      return (← mkOr a b, cs ++ cs', as ++ as')
  | base, .next a => do
      let (v, cs, as) ← tableau atom guess prev (base + 1) a
      return (guess base, (← mkOr (neg (prev base)) v) :: cs, as)
  | base, .until l r => do
      let (a, cs, as) ← tableau atom guess prev (base + 1) l
      let (b, cs', as') ← tableau atom guess prev (base + 1 + l.count) r
      let u ← mkOr b (← mkAnd a (guess base))
      return (u, (← mkOr (neg (prev base)) u) :: (cs ++ cs'), (← mkOr (neg u) b) :: (as ++ as'))
  | base, .release l r => do
      let (a, cs, as) ← tableau atom guess prev (base + 1) l
      let (b, cs', as') ← tableau atom guess prev (base + 1 + l.count) r
      let u ← mkAnd b (← mkOr a (guess base))
      return (u, (← mkOr (neg (prev base)) u) :: (cs ++ cs'), as ++ as')

/-- The tableau's literals mean its value, its consistency, and its acceptance conditions over
the atoms' values `val`, which their literals mean, and the guesses `guess`, with previous guesses
`prev`. -/
theorem tableau_means {σ : Nat → Bool} {atom : Expr → StateM Aig Lit} {val : Expr → Bool}
    (hatom : ∀ e, Means σ (atom e) fun l => Lit.eval σ l = val e) (guess prev : Nat → Lit) :
    ∀ (base : Nat) (φ : Nnf), Means σ (tableau atom guess prev base φ) fun r =>
      Lit.eval σ r.1 =
        φ.eval val (fun i => Lit.eval σ (guess i)) base ∧
      (Nnf.Step (fun i => Lit.eval σ (prev i)) val
          (fun i => Lit.eval σ (guess i)) base φ → ∀ c ∈ r.2.1, Lit.eval σ c = true) ∧
      r.2.2.map (Lit.eval σ) = (acceptFns base φ).map
        fun f => f val (fun i => Lit.eval σ (guess i))
  | _, .atom e => by
      simp only [tableau]
      exact .bind (hatom e) fun _ =>
        .pure fun h => ⟨h, fun _ _ m => (by cases m), by simp [acceptFns]⟩
  | base, .and l r | base, .or l r => by
      simp only [tableau]
      refine .bind (tableau_means hatom guess prev base l) fun ⟨a, cs, as⟩ => ?_
      refine .bind (tableau_means hatom guess prev (base + l.count) r) fun ⟨b, cs', as'⟩ => ?_
      first
        | refine .bind mkAnd_means fun _ => .pure fun h hr hl => ⟨?_, ?_, ?_⟩
        | refine .bind mkOr_means fun _ => .pure fun h hr hl => ⟨?_, ?_, ?_⟩
      all_goals first
        | (rw [h, hl.1, hr.1]; rfl)
        | exact fun ⟨sl, sr⟩ => List.forall_mem_append.mpr ⟨hl.2.1 sl, hr.2.1 sr⟩
        | simp only [acceptFns, List.map_append, hl.2.2, hr.2.2]
  | base, .next a => by
      simp only [tableau]
      refine .bind (tableau_means hatom guess prev (base + 1) a) fun ⟨v, cs, as⟩ => ?_
      refine .bind mkOr_means fun _ =>
        .pure fun h ha => ⟨rfl, ?_, by simp only [acceptFns, ha.2.2]⟩
      rintro ⟨sn, sa⟩ c m
      rcases List.mem_cons.mp m with rfl | m
      · simpa [h, eval_neg, ha.1, Decidable.imp_iff_not_or] using sn
      · exact ha.2.1 sa c m
  | base, .until l r => by
      simp only [tableau]
      refine .bind (tableau_means hatom guess prev (base + 1) l) fun ⟨a, cs, as⟩ => ?_
      refine .bind (tableau_means hatom guess prev (base + 1 + l.count) r) fun ⟨b, cs', as'⟩ => ?_
      refine .bind mkAnd_means fun _ => .bind mkOr_means fun u => .bind mkOr_means fun _ =>
        .bind mkOr_means fun _ => .pure fun hacc hc hu hab hr hl => ?_
      have hval : Lit.eval σ u = (Nnf.until l r).eval val
          (fun i => Lit.eval σ (guess i)) base := by
        rw [hu, hab, hl.1, hr.1]; rfl
      refine ⟨hval, ?_, ?_⟩
      · rintro ⟨su, sl, sr⟩ c m
        rcases List.mem_cons.mp m with rfl | m
        · simpa [hc, eval_neg, hval, Decidable.imp_iff_not_or] using su
        · exact List.forall_mem_append.mpr ⟨hl.2.1 sl, hr.2.1 sr⟩ c m
      · simp only [acceptFns, List.map_cons, List.map_append, hl.2.2, hr.2.2, hacc, eval_neg,
          hval, hr.1]
        rfl
  | base, .release l r => by
      simp only [tableau]
      refine .bind (tableau_means hatom guess prev (base + 1) l) fun ⟨a, cs, as⟩ => ?_
      refine .bind (tableau_means hatom guess prev (base + 1 + l.count) r) fun ⟨b, cs', as'⟩ => ?_
      refine .bind mkOr_means fun _ => .bind mkAnd_means fun u => .bind mkOr_means fun _ =>
        .pure fun hc hu hab hr hl => ?_
      have hval : Lit.eval σ u = (Nnf.release l r).eval val
          (fun i => Lit.eval σ (guess i)) base := by
        rw [hu, hab, hl.1, hr.1]; rfl
      refine ⟨hval, ?_, ?_⟩
      · rintro ⟨su, sl, sr⟩ c m
        rcases List.mem_cons.mp m with rfl | m
        · simpa [hc, eval_neg, hval, Decidable.imp_iff_not_or] using su
        · exact List.forall_mem_append.mpr ⟨hl.2.1 sl, hr.2.1 sr⟩ c m
      · simp only [acceptFns, List.map_append, hl.2.2, hr.2.2]

/-! ## Lassos -/

/-- Without previous predictions, every step is consistent. -/
theorem step_false (atom : Expr → Bool) (guess : Nat → Bool) : ∀ (base : Nat) (φ : Nnf),
    Step (fun _ => false) atom guess base φ
  | _, .atom _ => trivial
  | _, .and l r | _, .or l r => ⟨step_false atom guess _ l, step_false atom guess _ r⟩
  | _, .next a => ⟨nofun, step_false atom guess _ a⟩
  | _, .until l r | _, .release l r => ⟨nofun, step_false atom guess _ l, step_false atom guess _ r⟩

/-- `Nnf.Step` as a Boolean (`stepB_iff`). -/
def stepB (prev : Nat → Bool) (atom : Expr → Bool) (guess : Nat → Bool) :
    Nat → Nnf → Bool
  | _, .atom _ => true
  | base, .and left right | base, .or left right =>
      stepB prev atom guess base left && stepB prev atom guess (base + left.count) right
  | base, .next arg =>
      (!prev base || eval atom guess (base + 1) arg) && stepB prev atom guess (base + 1) arg
  | base, .until left right =>
      (!prev base || eval atom guess base (.until left right)) &&
        stepB prev atom guess (base + 1) left && stepB prev atom guess (base + 1 + left.count) right
  | base, .release left right =>
      (!prev base || eval atom guess base (.release left right)) &&
        stepB prev atom guess (base + 1) left && stepB prev atom guess (base + 1 + left.count) right

theorem stepB_iff {prev : Nat → Bool} {atom : Expr → Bool} {guess : Nat → Bool} :
    ∀ (base : Nat) (φ : Nnf), stepB prev atom guess base φ = true ↔ Step prev atom guess base φ
  | _, .atom _ => by simp [stepB, Step]
  | base, .and l r | base, .or l r => by
      simp only [stepB, Step, Bool.and_eq_true, stepB_iff base l, stepB_iff (base + l.count) r]
  | base, .next a => by simp [stepB, Step, stepB_iff (base + 1) a, Decidable.imp_iff_not_or]
  | base, .until l r | base, .release l r => by
      simp [stepB, Step, stepB_iff (base + 1) l, stepB_iff (base + 1 + l.count) r,
        Decidable.imp_iff_not_or, and_assoc]

/-- Whether the atom values `a k` and guesses `g k` of the positions `k` of a lasso of `len`
positions that returns to `loop` make `φ` true at position 0: the guesses step on every pair of
positions, `φ` evaluates to true at 0, and every until node's acceptance holds in the loop
(`holds_of_lassoB`). -/
def lassoB (len loop : Nat) (a : Nat → Expr → Bool) (g : Nat → Nat → Bool) (φ : Nnf) : Bool :=
  (List.range len).all (fun k =>
    stepB (g k) (a (lassoNext len loop k)) (g (lassoNext len loop k)) 0 φ) &&
  eval (a 0) (g 0) 0 φ &&
  (acceptFns 0 φ).all fun f => (List.range len).any fun k => decide (loop ≤ k) && f (a k) (g k)

/-- A lasso that `lassoB` accepts satisfies `φ` on the infinite sequence it unrolls to. -/
theorem holds_of_lassoB {len loop : Nat} {a : Nat → Expr → Bool} {g : Nat → Nat → Bool}
    {φ : Nnf} (inRange : loop < len) (h : lassoB len loop a g φ = true) :
    φ.Holds (fun e k => a (lassoIndex len loop k) e) 0 := by
  simp only [lassoB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨steps, eval0⟩, accept⟩ := h
  have nonempty : 0 < len := by omega
  have hidx := lassoIndex_lt nonempty inRange
  refine holds_of_eval (g := fun j k => g (lassoIndex len loop k) j) φ 0
    (fun k => (stepB_iff 0 φ).mp (steps _ (hidx k))) ((accepting_iff 0 φ).mpr fun f mf K => ?_) 0
    eval0
  obtain ⟨p, hp, hloop, hf⟩ := accept f mf
  obtain ⟨j, hj, hjp⟩ := lassoIndex_hits nonempty inRange K p hloop hp
  exact ⟨j, hj, by simpa [hjp] using hf⟩

end Nnf

end Smv
end MCHammer
