module

public import MCHammer.Machine.Semantics

@[expose] public section

/-!
# Machines proved in parts

`m.compose c om oc` runs a machine `m` together with a component `c` on the environment's input:
`c` reads `m`'s output `om s`, a function of `m`'s state, and `m` reads `c`'s output
`oc t i (om s)`. `Machine.alwaysUnder_compose` proves that `m`'s guarantee `G` holds on the
composition, up to where an assumption `B` on its input has held, from `m.AlwaysUnder A G` (`m`
under its assumption `A` about its input) and from `c` with `m`'s state free (`c.feed om`): its
output meets `A` whatever that state is. `satisfies_compose` does the same for an LTL property `φ`
from `m.Satisfies (.implies α φ)` and `c` meeting `α`; `…_of_always` and `…_of` take a property
that `m` has on every input. As in `Smv/Compose`, each part is checked without the other's
transitions.
-/

namespace MCHammer.Machine

variable {σ τ ι α β : Type}

/-- `m` and the component `c` on the environment's input: `c` reads `m`'s output `om s`, `m` reads
`c`'s output `oc t i (om s)`. -/
def compose (m : Machine σ (ι × β)) (c : Machine τ (ι × α)) (om : σ → α)
    (oc : τ → ι → α → β) : Machine (σ × τ) ι where
  init := (m.init, c.init)
  next p i := (m.next p.1 (i, oc p.2 i (om p.1)), c.next p.2 (i, om p.1))

/-- The component `c` with the state of the machine whose output `om` it reads as a free input. -/
def feed (c : Machine τ (ι × α)) (om : σ → α) : Machine τ (ι × σ) where
  init := c.init
  next t x := c.next t (x.1, om x.2)

variable {m : Machine σ (ι × β)} {c : Machine τ (ι × α)} {om : σ → α} {oc : τ → ι → α → β}
  {s : Nat → σ × τ} {i : Nat → ι}

/-- `m`'s part of a run of the composition. -/
private theorem run_left (run : (m.compose c om oc).Run s i) :
    m.Run (fun k => (s k).1) (fun k => (i k, oc (s k).2 (i k) (om (s k).1))) :=
  ⟨congrArg Prod.fst run.1, fun k => congrArg Prod.fst (run.2 k)⟩

/-- `c`'s part of a run of the composition, `m`'s state as its free input. -/
private theorem run_right (run : (m.compose c om oc).Run s i) :
    (c.feed om).Run (fun k => (s k).2) (fun k => (i k, (s k).1)) :=
  ⟨congrArg Prod.snd run.1, fun k => congrArg Prod.snd (run.2 k)⟩

/-- `m`'s guarantee holds on the composition, up to where its assumption `B` has held, when `m`
obeys it under the assumption `A`, and `c` meets `A` with `m`'s state free, up to where `B` has
held. -/
theorem alwaysUnder_compose {A G : σ → ι × β → Prop} {B : σ × τ → ι → Prop}
    (hm : m.AlwaysUnder A G)
    (hc : (c.feed om).AlwaysUnder (fun t x => B (x.2, t) x.1)
      fun t x => A x.2 (x.1, oc t x.1 (om x.2))) :
    (m.compose c om oc).AlwaysUnder B fun p i => G p.1 (i, oc p.2 i (om p.1)) :=
  fun _ _ run n hB => hm _ _ (run_left run) n fun k hk =>
    hc _ _ (run_right run) k fun j hj => hB j (Nat.le_trans hj hk)

/-- A guarantee of `m` that holds whatever its input holds on the composition. -/
theorem alwaysUnder_compose_of_always {G : σ → ι × β → Prop} {B : σ × τ → ι → Prop}
    (hm : m.Always G) :
    (m.compose c om oc).AlwaysUnder B fun p i => G p.1 (i, oc p.2 i (om p.1)) :=
  fun _ _ run n _ => hm _ _ (run_left run) n

/-- `φ` read through `f` and `g`: its atoms on the state `f s i` and the input `g s i`. -/
def Ltl.comap {σ' ι' : Type} (f : σ' → ι' → σ) (g : σ' → ι' → ι) : Ltl σ ι → Ltl σ' ι'
  | .atom p => .atom fun s i => p (f s i) (g s i)
  | .not φ => .not (φ.comap f g)
  | .and φ ψ => .and (φ.comap f g) (ψ.comap f g)
  | .or φ ψ => .or (φ.comap f g) (ψ.comap f g)
  | .implies φ ψ => .implies (φ.comap f g) (ψ.comap f g)
  | .iff φ ψ => .iff (φ.comap f g) (ψ.comap f g)
  | .next φ => .next (φ.comap f g)
  | .eventually φ => .eventually (φ.comap f g)
  | .always φ => .always (φ.comap f g)
  | .until φ ψ => .until (φ.comap f g) (ψ.comap f g)
  | .release φ ψ => .release (φ.comap f g) (ψ.comap f g)

theorem Ltl.holds_comap {σ' ι' : Type} (f : σ' → ι' → σ) (g : σ' → ι' → ι) (φ : Ltl σ ι)
    (s : Nat → σ') (i : Nat → ι') (k : Nat) :
    (φ.comap f g).Holds s i k ↔ φ.Holds (fun k => f (s k) (i k)) (fun k => g (s k) (i k)) k := by
  induction φ generalizing k <;> simp only [comap, Holds, *]

/-- An LTL property of `m`, read on the composition. -/
abbrev Ltl.onLeft (φ : Ltl σ (ι × β)) (om : σ → α) (oc : τ → ι → α → β) : Ltl (σ × τ) ι :=
  φ.comap (fun p _ => p.1) fun p i => (i, oc p.2 i (om p.1))

/-- `m`'s `φ` holds on the composition when `m` satisfies it under the assumption `α` about its
input, and `c` meets `α` with `m`'s state free. -/
theorem satisfies_compose {α' φ : Ltl σ (ι × β)} (hm : m.Satisfies (.implies α' φ))
    (hc : (c.feed om).Satisfies (α'.comap (fun _ x => x.2) fun t x => (x.1, oc t x.1 (om x.2)))) :
    (m.compose c om oc).Satisfies (φ.onLeft om oc) := fun _ _ run =>
  (Ltl.holds_comap _ _ φ _ _ 0).mpr <| hm _ _ (run_left run) <|
    (Ltl.holds_comap _ _ α' _ _ 0).mp (hc _ _ (run_right run))

/-- A property `m` satisfies on every input holds on the composition. -/
theorem satisfies_compose_of {φ : Ltl σ (ι × β)} (hm : m.Satisfies φ) :
    (m.compose c om oc).Satisfies (φ.onLeft om oc) := fun _ _ run =>
  (Ltl.holds_comap _ _ φ _ _ 0).mpr (hm _ _ (run_left run))

end MCHammer.Machine
