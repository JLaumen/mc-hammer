module

public import MCHammer.TransitionSystem

@[expose] public section

/-!
# Simulation

Simulation of a model by a witness, independent of AIGER and SAT. A `Simulation` by a witness
whose safety is inductive makes the model safe (`Simulation.isSafe`); a `LiveSimulation` by a
ranked witness also makes it live (`LiveSimulation.isLive`).
-/

namespace MCHammer

/-- `witness` simulates `model`: related states start and step together, and a safe witness state
makes the related model state safe. -/
structure Simulation (model : TransitionSystem μ) (witness : TransitionSystem ω) where
  relates : μ → ω → Prop
  initial : ∀ m,
    model.initial m → model.constraint m →
    ∃ w, witness.initial w ∧ witness.constraint w ∧ relates m w
  transition : ∀ m₀ m₁ w₀,
    relates m₀ w₀ → model.step m₀ m₁ →
    model.constraint m₀ → model.constraint m₁ → witness.constraint w₀ →
    ∃ w₁, witness.step w₀ w₁ ∧ witness.constraint w₁ ∧ relates m₁ w₁
  property : ∀ m w,
    relates m w → model.constraint m → witness.constraint w →
    witness.safe w → model.safe m

/-- A simulation in which every liveness group of the model has a witness group each of whose
signals, on a witness step between constrained safe states, implies a signal of the model group on
the related model states. -/
structure LiveSimulation (model : TransitionSystem μ) (witness : TransitionSystem ω)
    extends Simulation model witness where
  liveness : ∀ signals ∈ model.live, ∃ witnessSignals ∈ witness.live,
    ∀ signal ∈ witnessSignals, ∃ modelSignal ∈ signals, ∀ m₀ m₁ w₀ w₁,
      relates m₀ w₀ → relates m₁ w₁ → model.constraint m₀ → model.constraint m₁ →
      witness.constraint w₀ → witness.safe w₀ → witness.constraint w₁ → witness.safe w₁ →
      witness.step w₀ w₁ → signal w₀ w₁ → modelSignal m₀ m₁

variable {μ : Type u} {ω : Type v}
variable {model : TransitionSystem μ} {witness : TransitionSystem ω}

namespace Simulation

/-- Every finite model trace ends in a state related to a constrained, safe witness state. -/
private theorem related_safe (sim : Simulation model witness) (inv : witness.Inductive)
    {trace : Nat → μ} {n : Nat} (htrace : model.FiniteTrace trace n) :
    ∃ w, witness.constraint w ∧ witness.safe w ∧ sim.relates (trace n) w := by
  induction n with
  | zero =>
      obtain ⟨w, init, hc, hr⟩ := sim.initial (trace 0) htrace.1 htrace.2.1
      exact ⟨w, hc, inv.base w init hc, hr⟩
  | succ n ih =>
      obtain ⟨w₀, hc₀, hs₀, hr₀⟩ := ih htrace.prefix
      obtain ⟨w₁, step, hc₁, hr₁⟩ := sim.transition _ _ w₀ hr₀ (htrace.step (by omega))
        (htrace.constraint (by omega)) (htrace.constraint (Nat.le_refl _)) hc₀
      exact ⟨w₁, hc₁, inv.step w₀ w₁ hs₀ step hc₀ hc₁, hr₁⟩

/-- A simulation by a witness whose safety is inductive makes the model safe. -/
theorem isSafe (sim : Simulation model witness) (inv : witness.Inductive) : model.IsSafe := by
  intro trace n htrace
  obtain ⟨w, hc, hs, hr⟩ := sim.related_safe inv htrace
  exact sim.property _ w hr (htrace.constraint (Nat.le_refl n)) hc hs

/-- Every infinite model trace has a related infinite witness trace, by dependent choice. -/
private theorem exists_infiniteTrace (sim : Simulation model witness) {trace : Nat → μ}
    (htrace : model.InfiniteTrace trace) :
    ∃ wtrace, witness.InfiniteTrace wtrace ∧ ∀ n, sim.relates (trace n) (wtrace n) := by
  let State (n : Nat) := { w // witness.constraint w ∧ sim.relates (trace n) w }
  obtain ⟨w₀, init, hc₀, hr₀⟩ := sim.initial (trace 0) htrace.1 htrace.2.1
  obtain ⟨next, step⟩ := Classical.axiomOfChoice
    (β := fun p : (n : Nat) × State n => State (p.1 + 1)) (r := fun p w => witness.step p.2.1 w.1)
    fun ⟨n, w, hc, hr⟩ => by
      obtain ⟨w', step, hc', hr'⟩ := sim.transition _ _ w hr (htrace.step n)
        (htrace.constraint n) (htrace.constraint (n + 1)) hc
      exact ⟨⟨w', hc', hr'⟩, step⟩
  let states (n : Nat) : State n := Nat.rec ⟨w₀, hc₀, hr₀⟩ (fun n w => next ⟨n, w⟩) n
  exact ⟨fun n => (states n).1, ⟨init, hc₀, fun n => ⟨step ⟨n, states n⟩, (states (n + 1)).2.1⟩⟩,
    fun n => (states n).2.2⟩

end Simulation

/-- A live simulation by a ranked witness whose traces recur makes the model live. -/
theorem LiveSimulation.isLive (sim : LiveSimulation model witness) (ranked : witness.RankedWitness)
    (recurs : ∀ trace, witness.InfiniteTrace trace → EventuallyRecurrent trace) :
    model.IsLive := by
  intro trace htrace signals member
  obtain ⟨wtrace, hw, related⟩ := sim.exists_infiniteTrace htrace
  obtain ⟨witnessSignals, wmember, transfer⟩ := sim.liveness signals member
  obtain ⟨k, signal, smember, holds⟩ :=
    ranked.isLive_of_eventuallyRecurrent recurs wtrace hw witnessSignals wmember
  obtain ⟨modelSignal, mmember, implies⟩ := transfer signal smember
  have safe : ∀ n, witness.safe (wtrace n) := fun _ => ranked.safe hw.finiteTrace
  exact ⟨k, modelSignal, mmember, fun i hi => implies _ _ _ _ (related i) (related (i + 1))
    (htrace.constraint i) (htrace.constraint (i + 1)) (hw.constraint i) (safe i)
    (hw.constraint (i + 1)) (safe (i + 1)) (hw.step i) (holds i hi)⟩

end MCHammer
