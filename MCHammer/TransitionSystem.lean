module

import Init.Omega

@[expose] public section

/-!
# Transition systems

Constrained transition systems with safety and edge-liveness properties (`TransitionSystem`,
`IsSafe`, `IsLive`): the specification that circuits denote. Inputs are part of a state, so a
trace is a sequence of states. Proved here: inductive safety makes a system safe
(`Inductive.safe`), and a ranked witness whose traces recur makes it live
(`RankedWitness.isLive_of_eventuallyRecurrent`); a trace over finitely many states recurs
(`eventuallyRecurrent_of_finite`). The positions of a lasso's infinite trace (`lassoIndex`) serve
the counterexamples to liveness of circuits, programs, and machines.
-/

namespace MCHammer

/-- A signal: a predicate on the edges `(s, t)` of a system. -/
abbrev EdgePred (σ : Type u) := σ → σ → Prop

/-- Some signal of `signals` holds on the edge `(s, t)`. -/
def SomeSignal (signals : List (EdgePred σ)) (s t : σ) : Prop :=
  ∃ signal ∈ signals, signal s t

/-- Every group of `live` has a signal that holds on the edge `(s, t)`. -/
def LivesHold (live : List (List (EdgePred σ))) (s t : σ) : Prop :=
  ∀ signals ∈ live, SomeSignal signals s t

/-- Every signal of `live` that holds on `(s, t)` holds on `(u, v)`. -/
def SignalsImply (live : List (List (EdgePred σ))) (s t u v : σ) : Prop :=
  ∀ signals ∈ live, ∀ signal ∈ signals, signal s t → signal u v

/-! ## Finite-range recurrence -/

/-- After some time, `f` takes each value of `values` again later or never. -/
private theorem finite_values_cutoff (f : Nat → α) (values : List α) :
    ∃ k, ∀ value ∈ values, (∀ i, ∃ j, i < j ∧ f j = value) ∨ ∀ i, k ≤ i → f i ≠ value := by
  induction values with
  | nil => exact ⟨0, by simp⟩
  | cons value values ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hinf : ∀ i, ∃ j, i < j ∧ f j = value
      · exact ⟨k, by simpa [hinf] using hk⟩
      · simp only [Classical.not_forall, not_exists, not_and] at hinf
        obtain ⟨cutoff, hcutoff⟩ := hinf
        refine ⟨max k (cutoff + 1), ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨.inr fun i hi => hcutoff i (by omega), fun x hx => ?_⟩
        exact (hk x hx).imp_right fun h i hi => h i (by omega)

/-- A trace whose edges eventually all recur. -/
def EventuallyRecurrent (trace : Nat → σ) : Prop :=
  ∃ k, ∀ i, k ≤ i → ∃ j, i < j ∧ trace j = trace i ∧ trace (j + 1) = trace (i + 1)

/-- A trace over the finitely many states of `states` eventually recurs. -/
theorem eventuallyRecurrent_of_finite (trace : Nat → σ) (states : List σ)
    (cover : ∀ n, trace n ∈ states) : EventuallyRecurrent trace := by
  let edge (n : Nat) := (trace n, trace (n + 1))
  obtain ⟨k, hk⟩ := finite_values_cutoff edge (states.flatMap fun s => states.map (s, ·))
  refine ⟨k, fun i hi => ?_⟩
  rcases hk (edge i) (by simp [edge, cover]) with hinf | habsent
  · obtain ⟨j, hij, hj⟩ := hinf i
    exact ⟨j, hij, Prod.mk.inj hj⟩
  · exact absurd rfl (habsent i hi)

/-! ## Systems and traces -/

/-- A constrained transition system with safety and edge-liveness properties. -/
structure TransitionSystem (σ : Type u) where
  initial : σ → Prop
  step : σ → σ → Prop
  constraint : σ → Prop
  safe : σ → Prop
  live : List (List (EdgePred σ))

namespace TransitionSystem

/-- `trace` starts in an initial state and takes `n` steps, all its states constrained. -/
def FiniteTrace (sys : TransitionSystem σ) (trace : Nat → σ) (n : Nat) : Prop :=
  sys.initial (trace 0) ∧ sys.constraint (trace 0) ∧
  ∀ i, i < n → sys.step (trace i) (trace (i + 1)) ∧ sys.constraint (trace (i + 1))

/-- `trace` starts in an initial state and steps forever, all its states constrained. -/
def InfiniteTrace (sys : TransitionSystem σ) (trace : Nat → σ) : Prop :=
  sys.initial (trace 0) ∧ sys.constraint (trace 0) ∧
  ∀ i, sys.step (trace i) (trace (i + 1)) ∧ sys.constraint (trace (i + 1))

/-- Every state that a finite trace reaches is safe. -/
def IsSafe (sys : TransitionSystem σ) : Prop :=
  ∀ trace n, sys.FiniteTrace trace n → sys.safe (trace n)

/-- On every infinite trace, each group of `live` has a signal that eventually always holds. -/
def IsLive (sys : TransitionSystem σ) : Prop :=
  ∀ trace, sys.InfiniteTrace trace →
    ∀ signals ∈ sys.live, ∃ k signal, signal ∈ signals ∧
      ∀ i, k ≤ i → signal (trace i) (trace (i + 1))

variable {σ : Type u} {sys : TransitionSystem σ} {trace : Nat → σ} {n i : Nat}

namespace FiniteTrace

theorem constraint (h : sys.FiniteTrace trace n) (hi : i ≤ n) : sys.constraint (trace i) := by
  cases i with
  | zero => exact h.2.1
  | succ i => exact (h.2.2 i (by omega)).2

theorem step (h : sys.FiniteTrace trace n) (hi : i < n) : sys.step (trace i) (trace (i + 1)) :=
  (h.2.2 i hi).1

theorem «prefix» (h : sys.FiniteTrace trace (n + 1)) : sys.FiniteTrace trace n :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (by omega)⟩

/-- A finite trace ending in an unsafe state refutes safety. -/
theorem not_isSafe (h : sys.FiniteTrace trace n) (bad : ¬ sys.safe (trace n)) : ¬ sys.IsSafe :=
  fun safe => bad (safe trace n h)

end FiniteTrace

namespace InfiniteTrace

theorem finiteTrace (h : sys.InfiniteTrace trace) : sys.FiniteTrace trace n :=
  ⟨h.1, h.2.1, fun i _ => h.2.2 i⟩

theorem constraint (h : sys.InfiniteTrace trace) (n : Nat) : sys.constraint (trace n) :=
  h.finiteTrace.constraint (Nat.le_refl n)

theorem step (h : sys.InfiniteTrace trace) (n : Nat) : sys.step (trace n) (trace (n + 1)) :=
  (h.2.2 n).1

end InfiniteTrace

/-! ## Inductive safety -/

/-- Safety is inductive: initial states are safe, and steps between states that satisfy the
constraints keep it. -/
structure Inductive (sys : TransitionSystem σ) : Prop where
  base : ∀ s, sys.initial s → sys.constraint s → sys.safe s
  step : ∀ s t, sys.safe s → sys.step s t → sys.constraint s → sys.constraint t → sys.safe t

theorem Inductive.safe (inv : sys.Inductive) (htrace : sys.FiniteTrace trace n) :
    sys.safe (trace n) := by
  induction n with
  | zero => exact inv.base _ htrace.1 htrace.2.1
  | succ n ih =>
      exact inv.step _ _ (ih htrace.prefix) (htrace.step (by omega)) (htrace.constraint (by omega))
        (htrace.constraint (Nat.le_refl _))

/-! ## Ranked witnesses -/

/-- Inductive safety with a rank: every edge between safe states decreases it, and its signals
stay consistent along paths. -/
structure RankedWitness (sys : TransitionSystem σ) : Prop extends sys.Inductive where
  decrease : ∀ s t,
    sys.constraint s → sys.safe s →
    sys.constraint t → sys.safe t → sys.step s t →
    LivesHold sys.live t s
  closure : ∀ s t u,
    sys.constraint s → sys.safe s →
    sys.constraint t → sys.safe t →
    sys.constraint u → sys.safe u →
    sys.step s t → LivesHold sys.live s u →
    LivesHold sys.live t u
  consistent : ∀ s t u,
    sys.constraint s → sys.safe s →
    sys.constraint t → sys.safe t →
    sys.constraint u → sys.safe u →
    sys.step s t → sys.step t u →
    LivesHold sys.live s t → LivesHold sys.live t u →
    SignalsImply sys.live s t t u

namespace RankedWitness

private theorem closure_iterate (ranked : sys.RankedWitness) (htrace : sys.InfiniteTrace trace)
    (hsafe : ∀ n, sys.safe (trace n)) (hstart : LivesHold sys.live (trace start) (trace fixed)) :
    ∀ d, LivesHold sys.live (trace (start + d)) (trace fixed)
  | 0 => hstart
  | d + 1 => ranked.closure _ _ _ (htrace.constraint _) (hsafe _) (htrace.constraint _) (hsafe _)
      (htrace.constraint fixed) (hsafe fixed) (htrace.step _) (closure_iterate ranked htrace hsafe
        hstart d)

private theorem livesHold_of_matching_edge (ranked : sys.RankedWitness)
    (htrace : sys.InfiniteTrace trace) (hsafe : ∀ n, sys.safe (trace n)) (hij : i < j)
    (hmatch0 : trace j = trace i) (hmatch1 : trace (j + 1) = trace (i + 1)) :
    LivesHold sys.live (trace i) (trace (i + 1)) := by
  by_cases hnext : j = i + 1
  · subst j
    have hdec := ranked.decrease _ _ (htrace.constraint i) (hsafe i)
      (htrace.constraint (i + 1)) (hsafe (i + 1)) (htrace.step i)
    simpa [hmatch0] using hdec
  · have hdec := ranked.decrease _ _ (htrace.constraint (i + 1)) (hsafe (i + 1))
      (htrace.constraint (i + 2)) (hsafe (i + 2)) (htrace.step (i + 1))
    have hclosed := ranked.closure_iterate htrace hsafe hdec (j - (i + 2))
    rwa [show i + 2 + (j - (i + 2)) = j by omega, hmatch0] at hclosed

private theorem signal_persists (ranked : sys.RankedWitness)
    (htrace : sys.InfiniteTrace trace) (hsafe : ∀ n, sys.safe (trace n))
    (hlive : ∀ n, k ≤ n → LivesHold sys.live (trace n) (trace (n + 1)))
    (hgroup : signals ∈ sys.live) (hsignal : signal ∈ signals)
    (hbase : signal (trace k) (trace (k + 1))) :
    ∀ i, k ≤ i → signal (trace i) (trace (i + 1)) := by
  intro i hki
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
  induction d with
  | zero => exact hbase
  | succ d ih =>
      exact ranked.consistent _ _ _ (htrace.constraint _) (hsafe _) (htrace.constraint _)
        (hsafe _) (htrace.constraint (k + d + 2)) (hsafe _) (htrace.step _) (htrace.step _)
        (hlive (k + d) (by omega)) (hlive (k + d + 1) (by omega)) signals hgroup signal hsignal
        (ih (by omega))

/-- A ranked witness whose traces recur is live. Circuit traces recur because circuit states
are finitely many (`Aiger.Circuit.eventuallyRecurrent`). -/
theorem isLive_of_eventuallyRecurrent (ranked : sys.RankedWitness)
    (recurs : ∀ trace, sys.InfiniteTrace trace → EventuallyRecurrent trace) : sys.IsLive := by
  intro trace htrace signals hsignals
  have hsafe : ∀ n, sys.safe (trace n) := fun _ => ranked.safe htrace.finiteTrace
  obtain ⟨k, hk⟩ := recurs trace htrace
  have hlive : ∀ i, k ≤ i → LivesHold sys.live (trace i) (trace (i + 1)) := by
    intro i hki
    obtain ⟨j, hij, hm0, hm1⟩ := hk i hki
    exact ranked.livesHold_of_matching_edge htrace hsafe hij hm0 hm1
  obtain ⟨signal, hmem, hholds⟩ := hlive k (by omega) signals hsignals
  exact ⟨k, signal, hmem, ranked.signal_persists htrace hsafe hlive hsignals hmem hholds⟩

end RankedWitness

end TransitionSystem

/-! ## Lassos -/

/-- The position after `k` in a lasso of `len` states that returns to `loop`. -/
def lassoNext (len loop k : Nat) : Nat := if k + 1 < len then k + 1 else loop

/-- Position in the states of the infinite trace that follows `len` states and then returns to
`loop`, over and over. -/
def lassoIndex (len loop : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => lassoNext len loop (lassoIndex len loop i)

theorem lassoIndex_lt {len loop : Nat} (nonempty : 0 < len) (inRange : loop < len) :
    ∀ i, lassoIndex len loop i < len
  | 0 => by simp [lassoIndex, nonempty]
  | i + 1 => by
      have := lassoIndex_lt nonempty inRange i
      grind [lassoIndex, lassoNext]

private theorem lassoIndex_advance {len loop : Nat} (i : Nat) :
    ∀ d, lassoIndex len loop i + d < len →
      lassoIndex len loop (i + d) = lassoIndex len loop i + d
  | 0, _ => rfl
  | d + 1, bound => by
      have := lassoIndex_advance (len := len) (loop := loop) i d (by omega)
      grind [lassoIndex, lassoNext]

/-- Every state of the loop is visited again after any step. -/
theorem lassoIndex_hits {len loop : Nat} (nonempty : 0 < len) (inRange : loop < len)
    (k p : Nat) (above : loop ≤ p) (below : p < len) :
    ∃ i, k ≤ i ∧ lassoIndex len loop i = p := by
  have bound := lassoIndex_lt nonempty inRange k
  have toLast := lassoIndex_advance (len := len) (loop := loop) k
    (len - 1 - lassoIndex len loop k) (by omega)
  have atLast : lassoIndex len loop (k + (len - 1 - lassoIndex len loop k)) = len - 1 := by
    rw [toLast]; omega
  have wrapped : lassoIndex len loop (k + (len - 1 - lassoIndex len loop k) + 1) = loop := by
    grind [lassoIndex, lassoNext]
  have toTarget := lassoIndex_advance (len := len) (loop := loop)
    (k + (len - 1 - lassoIndex len loop k) + 1) (p - loop) (by rw [wrapped]; omega)
  refine ⟨k + (len - 1 - lassoIndex len loop k) + 1 + (p - loop), by omega, ?_⟩
  rw [toTarget, wrapped]; omega

end MCHammer
