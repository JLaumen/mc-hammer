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
* `Machine.Always m G`: `G` holds of every cycle of every run.

A property reads a cycle's state and input; an output of the machine is a function of them.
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

/-- A guarantee under the trivial assumption is unconditional. -/
theorem always_of_alwaysUnder {m : Machine σ ι} {G : σ → ι → Prop}
    (h : m.AlwaysUnder (fun _ _ => True) G) : m.Always G :=
  fun s i run n => h s i run n fun _ _ => trivial

/-- A weaker guarantee. -/
theorem alwaysUnder_mono {m : Machine σ ι} {A G G' : σ → ι → Prop} (h : m.AlwaysUnder A G)
    (hG : ∀ s i, G s i → G' s i) : m.AlwaysUnder A G' :=
  fun s i run n hA => hG _ _ (h s i run n hA)

end Machine

end MCHammer
