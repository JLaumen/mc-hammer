module

@[expose] public section

/-!
# Lean machines

A deterministic machine written in Lean (`Machine`): a reset state and a transition function that
reads the current state and an input. This module is the specification that `mc_hammer`'s
theorems about machines are stated against, beside `Aiger/Semantics` and `Smv/Semantics`:

* `Machine.Run m s i`: `s` is the run of `m` on the inputs `i`;
* `Machine.AlwaysUnder m A G`: on every run, `G` holds of the state and the input of every cycle
  up to which the assumption `A` has held, that cycle included;
* `Machine.Always m G`: `G` holds of every cycle of every run;
* `Machine.Reaches m P`: some run reaches a cycle of which `P` holds;
* `Machine.Satisfies m φ`: the LTL formula `φ` (`Machine.Ltl`, `Ltl.Holds`) holds at cycle 0 of
  every run; `Machine.Violates m φ`: `¬ Satisfies`.

A property, and an atom of `φ`, reads a cycle's state and input; an output of the machine is a
function of them.
-/

namespace MCHammer

/-- A deterministic machine: its reset state and its transition function. -/
structure Machine (σ ι : Type) where
  init : σ
  next : σ → ι → σ

namespace Machine

variable {σ ι : Type}

/-- `s` is the run of `m` on the inputs `i`: the state of cycle `n` is `s n`, its input `i n`. -/
def Run (m : Machine σ ι) (s : Nat → σ) (i : Nat → ι) : Prop :=
  s 0 = m.init ∧ ∀ n, s (n + 1) = m.next (s n) (i n)

/-- On every run, `G` holds in every cycle up to which `A` has held, that cycle included. -/
def AlwaysUnder (m : Machine σ ι) (A G : σ → ι → Prop) : Prop :=
  ∀ s i, m.Run s i → ∀ n, (∀ k, k ≤ n → A (s k) (i k)) → G (s n) (i n)

/-- On every run, `G` holds in every cycle. -/
def Always (m : Machine σ ι) (G : σ → ι → Prop) : Prop :=
  ∀ s i, m.Run s i → ∀ n, G (s n) (i n)

/-- Some run reaches a cycle of which `P` holds. -/
def Reaches (m : Machine σ ι) (P : σ → ι → Prop) : Prop :=
  ∃ s i, m.Run s i ∧ ∃ n, P (s n) (i n)

/-- A run reaches `P` unless `¬ P` always holds. -/
theorem reaches_of_not_always {m : Machine σ ι} {P : σ → ι → Prop}
    (h : ¬ m.Always fun s i => ¬ P s i) : m.Reaches P :=
  Classical.byContradiction fun hn => h fun s i run n hP => hn ⟨s, i, run, n, hP⟩

/-- A guarantee under the trivial assumption is unconditional. -/
theorem always_of_alwaysUnder {m : Machine σ ι} {G : σ → ι → Prop}
    (h : m.AlwaysUnder (fun _ _ => True) G) : m.Always G :=
  fun s i run n => h s i run n fun _ _ => trivial

/-- A weaker guarantee. -/
theorem alwaysUnder_mono {m : Machine σ ι} {A G G' : σ → ι → Prop} (h : m.AlwaysUnder A G)
    (hG : ∀ s i, G s i → G' s i) : m.AlwaysUnder A G' :=
  fun s i run n hA => hG _ _ (h s i run n hA)

/-- A fact `m.Always H` can join the assumption. -/
theorem alwaysUnder_of_and {m : Machine σ ι} {A H G : σ → ι → Prop}
    (h : m.AlwaysUnder (fun s i => A s i ∧ H s i) G) (hH : m.Always H) : m.AlwaysUnder A G :=
  fun s i run n hA => h s i run n fun k hk => ⟨hA k hk, hH s i run k⟩

/-- An LTL formula over the cycles of a machine, with the operators of `Smv.Ltl`; an atom reads a
cycle's state and input. -/
inductive Ltl (σ ι : Type) where
  | atom (p : σ → ι → Prop)
  | not (arg : Ltl σ ι)
  | and (left right : Ltl σ ι)
  | or (left right : Ltl σ ι)
  | implies (left right : Ltl σ ι)
  | iff (left right : Ltl σ ι)
  | next (arg : Ltl σ ι)
  | eventually (arg : Ltl σ ι)
  | always (arg : Ltl σ ι)
  | «until» (left right : Ltl σ ι)
  | release (left right : Ltl σ ι)

namespace Ltl

/-- Satisfaction of an LTL formula at cycle `k` of the run with states `s` and inputs `i`. -/
def Holds (s : Nat → σ) (i : Nat → ι) : Ltl σ ι → Nat → Prop
  | atom p, k => p (s k) (i k)
  | not arg, k => ¬ arg.Holds s i k
  | and left right, k => left.Holds s i k ∧ right.Holds s i k
  | or left right, k => left.Holds s i k ∨ right.Holds s i k
  | implies left right, k => left.Holds s i k → right.Holds s i k
  | iff left right, k => (left.Holds s i k ↔ right.Holds s i k)
  | next arg, k => arg.Holds s i (k + 1)
  | eventually arg, k => ∃ j, k ≤ j ∧ arg.Holds s i j
  | always arg, k => ∀ j, k ≤ j → arg.Holds s i j
  | «until» left right, k =>
      ∃ j, k ≤ j ∧ right.Holds s i j ∧ ∀ n, k ≤ n → n < j → left.Holds s i n
  | release left right, k =>
      ∀ j, k ≤ j → right.Holds s i j ∨ ∃ n, k ≤ n ∧ n < j ∧ left.Holds s i n

end Ltl

/-- On every run, `φ` holds at cycle 0. -/
def Satisfies (m : Machine σ ι) (φ : Ltl σ ι) : Prop :=
  ∀ s i, m.Run s i → φ.Holds s i 0

/-- Some run violates `φ`. -/
def Violates (m : Machine σ ι) (φ : Ltl σ ι) : Prop :=
  ¬ m.Satisfies φ

/-- `G p` for an atom `p` is `Always p`. -/
theorem satisfies_always_iff {m : Machine σ ι} {p : σ → ι → Prop} :
    m.Satisfies (.always (.atom p)) ↔ m.Always p :=
  ⟨fun h s i run n => h s i run n n.zero_le, fun h s i run n _ => h s i run n⟩

/-- A fact `m.Satisfies ψ` can be the antecedent of `φ`. -/
theorem satisfies_of_implies {m : Machine σ ι} {ψ φ : Ltl σ ι} (h : m.Satisfies (.implies ψ φ))
    (hψ : m.Satisfies ψ) : m.Satisfies φ :=
  fun s i run => h s i run (hψ s i run)

end Machine

end MCHammer
