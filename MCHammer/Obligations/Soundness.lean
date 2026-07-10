module

public import MCHammer.Obligations.Build
public import MCHammer.Simulation

@[expose] public section

/-!
# Soundness of the obligations

`isSafe_and_isLive`: valid obligations of an eligible input make the model safe and live. `base` and
`step` make the witness's safety inductive (`witness_inductive`); with `decrease`, `closure`, and
`consistent` the witness is a ranked witness for the liveness signals it reads in its edge states
(`witness_ranked`). `reset`, `transition`, and `property` make the witness simulate the model under
`Related`, which equates the shared literals (`simulation`), and `liveness` transfers its liveness
signals to the model's (`liveSimulation`).

The proofs reason on circuit states. `holds_of_valid` evaluates a valid obligation over witness
and model states: their bits are the atoms, `Aig.extend` computes the gates, and `copy_means` gives
each copy the literal values of its state (`Copies.Of`). The edge state from `s` to `t`
(`edgeState`) has the inputs and latches of `s` and the intervention targets read in `t`. The
witness states of the simulation (`witnessState`) take their shared variables from the model state
and their other latches from their resets or next-state literals.
-/

namespace MCHammer.Obligations

open Aiger Aig

/-! ## Obligations over states -/

/-- The atom values of the witness states `s`, `t`, `u` and the model states `ms`, `mt`. -/
private def atoms (input : Input) (s t u : input.witness.Assignment)
    (ms mt : input.model.Assignment) (v : Nat) : Bool :=
  let n := input.witness.maxVar + 1
  if v < n then s.getLsbD v
  else if v < 2 * n then t.getLsbD (v - n)
  else if v < 3 * n then u.getLsbD (v - 2 * n)
  else if v < 3 * n + (input.model.maxVar + 1) then ms.getLsbD (v - 3 * n)
  else mt.getLsbD (v - 3 * n - (input.model.maxVar + 1))

/-- Model state `m` and witness state `w` agree on every shared literal. -/
def Related (input : Input) (m : input.model.Assignment) (w : input.witness.Assignment) : Prop :=
  ∀ mp ∈ input.selectedShared, Lit.evalAt m mp.model = Lit.evalAt w mp.witness

/-- The value of witness variable `v` on an edge into `t` if it is an intervention target. -/
def intervened (input : Input) (t : input.witness.Assignment) (v : Nat) : Option Bool :=
  ((interventionsByTarget input)[v]?.getD none).map fun iv =>
    Lit.evalAt t iv.source ^^ (iv.target % 2 == 1)

/-- The witness state on the edge from `s` to `t`: the inputs and latches of `s`, the intervention
targets read in `t`, and the other gates completed. -/
def edgeState (input : Input) (s t : input.witness.Assignment) : input.witness.Assignment :=
  input.witness.complete (intervened input t) s.getLsbD

/-- `f` has the literal values of the witness states `s`, `t`, `u`, of the model states `ms` and
`mt`, and of the edge states between the witness states, where these satisfy their gates and the
model states are related to `s` and `t`. -/
structure Copies.Of (input : Input) (s t u : input.witness.Assignment)
    (ms mt : input.model.Assignment) (f : Copies (Lit → Bool)) : Prop where
  ws : input.witness.CombinationalAt s → f.ws = Lit.evalAt s
  wt : input.witness.CombinationalAt t → f.wt = Lit.evalAt t
  wu : input.witness.CombinationalAt u → f.wu = Lit.evalAt u
  ms : input.witness.CombinationalAt s → input.model.CombinationalAt ms → Related input ms s →
    f.ms = Lit.evalAt ms
  mt : input.witness.CombinationalAt t → input.model.CombinationalAt mt → Related input mt t →
    f.mt = Lit.evalAt mt
  st : input.witness.CombinationalAt t → f.st = Lit.evalAt (edgeState input s t)
  tu : input.witness.CombinationalAt u → f.tu = Lit.evalAt (edgeState input t u)
  su : input.witness.CombinationalAt u → f.su = Lit.evalAt (edgeState input s u)
  ts : input.witness.CombinationalAt s → f.ts = Lit.evalAt (edgeState input t s)

/-- An entry of a table that maps keys to the last of `xs` with that key. -/
private theorem mem_of_table {xs : Array α} {key : α → Nat} {n v : Nat} {x : α}
    (h : (xs.foldl (fun t y => t.set! (key y) (some y)) (Array.replicate n none))[v]?.getD none =
      some x) : x ∈ xs ∧ key x = v := by
  let motive (_ : Nat) (t : Array (Option α)) :=
    ∀ x, t[v]?.getD none = some x → x ∈ xs ∧ key x = v
  refine Array.foldl_induction motive (fun x hx => ?_) (fun i t ih x hx => ?_) x h
  · simp [Array.getElem?_replicate] at hx
    split at hx <;> cases hx
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hx
    split at hx
    · split at hx
      · cases hx; exact ⟨Array.getElem_mem _, by assumption⟩
      · cases hx
    · exact ih x hx

/-- Over circuit states: a valid obligation holds in a frame of the witness states `s`, `t`, `u`
and the model states `ms`, `mt`. -/
theorem holds_of_valid {input : Input} {prepared : Prepared} {o : Obligation}
    (h : prepare input = .ok prepared) (valid : prepared.Valid o)
    (s t u : input.witness.Assignment) (ms mt : input.model.Assignment) :
    ∃ f, holds input f o = true ∧ f.Of input s t u ms mt := by
  obtain ⟨hv, cp, hc⟩ := prepare_spec h
  obtain ⟨mb, wb, -⟩ := Input.validate_spec hv
  let σ := prepared.aig.extend (atoms input s t u ms mt)
  have sound : prepared.aig.Sound σ := extend_sound prepared.ordered _
  obtain ⟨base, means⟩ := construct_means (σ := σ) wb mb (start input)
  rw [hc] at base means
  obtain ⟨-, describe, roots⟩ := means sound
  have W := wb.maxVar
  have M := mb.maxVar
  have atom : ∀ x, 0 < x → x < 3 * (input.witness.maxVar + 1) + 2 * (input.model.maxVar + 1) →
      Lit.eval σ (2 * x) = atoms input s t u ms mt x := fun x h0 hx => by
    have : prepared.aig.base = 3 * (input.witness.maxVar + 1) + 2 * (input.model.maxVar + 1) :=
      base
    rw [Lit.eval_two_mul h0]; exact extend_atom _ _ (by omega)
  have plain : ∀ {a : Nat → Nat} {st : input.witness.Assignment},
      input.witness.CombinationalAt st →
      (∀ v, 0 < v → v ≤ input.witness.maxVar → Lit.eval σ (a v) = st.getLsbD v) →
      Copied input.witness (fun _ => none) a σ st :=
    fun g ha => ⟨fun v h0 hv _ => (ha v h0 (by omega)).symm, by simp, fun gate hg _ => g gate hg⟩
  have model : ∀ {a : Nat → Nat} {lits : Array Nat} {st : input.model.Assignment}
      {w : input.witness.Assignment}, value σ lits = Lit.evalAt w →
      input.model.CombinationalAt st → Related input st w →
      (∀ v, 0 < v → v ≤ input.model.maxVar → Lit.eval σ (a v) = st.getLsbD v) →
      Copied input.model (sharedOverride (sharedByModel input) lits) a σ st := by
    intro a lits st w hw g rel ha
    refine ⟨fun v h0 hv _ => (ha v h0 (by omega)).symm, fun v x h0 hv ho => ?_,
      fun gate hg _ => g gate hg⟩
    simp only [sharedOverride, Option.map_eq_some_iff] at ho
    obtain ⟨mp, hmp, rfl⟩ := ho
    obtain ⟨mem, rfl⟩ := mem_of_table hmp
    have := rel mp mem
    rw [Lit.evalAt_of_pos h0] at this
    rw [eval_relate, ← value, hw, ← this]
    cases st.getLsbD (mp.model / 2) <;> simp
  have edge : ∀ {a : Nat → Nat} {lits : Array Nat} {x y : input.witness.Assignment},
      value σ lits = Lit.evalAt y →
      (∀ v, 0 < v → v ≤ input.witness.maxVar → Lit.eval σ (a v) = x.getLsbD v) →
      Copied input.witness (interventionOverride (interventionsByTarget input) lits) a σ
        (edgeState input x y) := by
    intro a lits x y hy ha
    have none : ∀ {v}, interventionOverride (interventionsByTarget input) lits v = none →
        intervened input y v = none := fun ho => by
      simp only [interventionOverride, Option.map_eq_none_iff] at ho
      simp [intervened, ho]
    refine ⟨fun v h0 hv ho => ?_, fun v z h0 hv ho => ?_,
      fun g hg ho => Circuit.complete_gate wb hg (none ho)⟩
    · rw [edgeState, Circuit.complete_base wb hv (none ho)]
      exact (ha v h0 (by omega)).symm
    · simp only [interventionOverride, Option.map_eq_some_iff] at ho
      obtain ⟨iv, hiv, rfl⟩ := ho
      rw [edgeState, Circuit.complete_fix wb hv
        (b := Lit.evalAt y iv.source ^^ (iv.target % 2 == 1)) (by simp [intervened, hiv]),
        eval_relate, ← value, hy]
  have ws := describe.ws s
  have wt := describe.wt t
  have wu := describe.wu u
  refine ⟨_, (roots o).symm.trans (valid σ sound),
    { ws := fun g => ws (plain g fun v h0 hv => ?_)
      wt := fun g => wt (plain g fun v h0 hv => ?_)
      wu := fun g => wu (plain g fun v h0 hv => ?_)
      ms := fun gs g rel => describe.ms ms (model (ws (plain gs fun v h0 hv => ?_)) g rel
        fun v h0 hv => ?_)
      mt := fun gt g rel => describe.mt mt (model (wt (plain gt fun v h0 hv => ?_)) g rel
        fun v h0 hv => ?_)
      st := fun g => describe.st _ (edge (wt (plain g fun v h0 hv => ?_)) fun v h0 hv => ?_)
      tu := fun g => describe.tu _ (edge (wu (plain g fun v h0 hv => ?_)) fun v h0 hv => ?_)
      su := fun g => describe.su _ (edge (wu (plain g fun v h0 hv => ?_)) fun v h0 hv => ?_)
      ts := fun g => describe.ts _ (edge (ws (plain g fun v h0 hv => ?_)) fun v h0 hv => ?_) }⟩ <;>
  · refine (atom _ (by omega) (by omega)).trans ?_
    simp only [atoms]
    repeat' split
    all_goals first | omega | exact congrArg _ (by omega)

/-! ## Witness states related to model states -/

/-- The value that model state `m` gives the shared witness variable `v`. -/
private def sharedValue (input : Input) (m : input.model.Assignment) (v : Nat) : Option Bool :=
  (input.selectedShared.find? (·.witness / 2 == v)).map fun mp =>
    Lit.evalAt m mp.model ^^ (mp.witness % 2 == 1)

/-- The witness state related to `m` whose other latches have the values that `latch` gives them
and whose other inputs are false. -/
private def witnessState (input : Input) (m : input.model.Assignment) (latch : Latch → Bool) :
    input.witness.Assignment :=
  input.witness.complete (sharedValue input m) fun v =>
    match input.witness.latchAt v with
    | some l => latch l
    | none => false

private theorem eq_of_nodup_map {xs : List α} {f : α → Nat} (h : (xs.map f).Nodup) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (e : f a = f b) : a = b :=
  have p := List.pairwise_map.mp h
  List.Pairwise.forall_of_forall_of_flip (R := fun a b => f a = f b → a = b) (fun _ _ _ => rfl)
    (p.imp fun ne e => absurd e ne) (p.imp fun ne e => absurd e.symm ne) ha hb e

private theorem witnessState_spec {input : Input} (wb : input.witness.Binary)
    (eligible : input.eligible = true) (m : input.model.Assignment) (latch : Latch → Bool) :
    input.witness.CombinationalAt (witnessState input m latch) ∧
      Related input m (witnessState input m latch) ∧
      ∀ l ∈ input.witness.latches, l ∈ input.witnessShared ∨
        (witnessState input m latch).getLsbD (l.current / 2) = latch l := by
  obtain ⟨sources, nodup, -⟩ := Input.eligible_spec eligible
  have W := wb.maxVar
  have found : ∀ {v mp}, input.selectedShared.find? (·.witness / 2 == v) = some mp →
      mp ∈ input.selectedShared ∧ mp.witness / 2 = v :=
    fun h => ⟨Array.mem_of_find?_eq_some h, by simpa using Array.find?_some h⟩
  have unique : ∀ mp ∈ input.selectedShared,
      input.selectedShared.find? (·.witness / 2 == mp.witness / 2) = some mp := by
    intro mp hmp
    have : (input.selectedShared.find? (·.witness / 2 == mp.witness / 2)).isSome :=
      Array.find?_isSome.mpr ⟨mp, hmp, by simp⟩
    obtain ⟨mp', h⟩ := Option.isSome_iff_exists.mp this
    obtain ⟨hmem, heq⟩ := found h
    rw [h, eq_of_nodup_map nodup (Array.mem_toList_iff.mpr hmem) (Array.mem_toList_iff.mpr hmp)
      heq]
  refine ⟨fun g hg => Circuit.complete_gate wb hg ?_, fun mp hmp => ?_, fun l hl => ?_⟩
  · cases hf : input.selectedShared.find? (·.witness / 2 == g.lhs / 2) with
    | none => simp [sharedValue, hf]
    | some mp =>
        obtain ⟨hmem, heq⟩ := found hf
        obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hg
        have := (wb.gate k hk).1
        have := (sources mp hmem).2
        unfold Lit at *
        omega
  · have := sources mp hmp
    rw [Lit.evalAt_of_pos this.1, witnessState,
      Circuit.complete_fix wb (by unfold Lit at *; omega)
        (b := Lit.evalAt m mp.model ^^ (mp.witness % 2 == 1))
        (by simp [sharedValue, unique mp hmp])]
    cases Lit.evalAt m mp.model <;> simp
  · obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hl
    have := wb.latch k hk
    unfold Lit at this
    cases hf : input.selectedShared.find? (·.witness / 2 == input.witness.latches[k].current / 2)
      with
    | none =>
        refine .inr ?_
        rw [witnessState, Circuit.complete_base wb (by omega) (by simp [sharedValue, hf]),
          Circuit.latchAt_current wb (Array.getElem_mem hk)]
    | some mp =>
        obtain ⟨hmem, heq⟩ := found hf
        refine .inl (List.mem_filterMap.mpr ⟨mp, Array.mem_toList_iff.mpr hmem, ?_⟩)
        rw [heq, Circuit.latchAt_current wb (Array.getElem_mem hk)]

/-! ## Circuit predicates -/

private theorem constraintsHold_iff {c : Circuit} {x : c.Assignment} :
    constraintsHold c (Lit.evalAt x) = true ↔ c.ConstraintsHoldAt x := by
  simp only [constraintsHold, Circuit.ConstraintsHoldAt, List.all_eq_true, Array.mem_toList_iff]

private theorem safe_iff {c : Circuit} {x : c.Assignment} :
    safe c (Lit.evalAt x) = true ↔ c.SafeAtAssignment x := by
  simp only [safe, Circuit.SafeAtAssignment, List.all_eq_true, Array.mem_toList_iff,
    Bool.not_eq_true']

private theorem resetsHold_of_isResetAt {c : Circuit} (bin : c.Binary) {x : c.Assignment}
    (h : c.IsResetAt x) {latches : List Latch} (sub : ∀ l ∈ latches, l ∈ c.latches) :
    resetsHold latches (Lit.evalAt x) = true := by
  simp only [resetsHold, List.all_eq_true, beq_iff_eq]
  intro l hl
  rw [Circuit.evalAt_current bin (sub l hl)]
  exact h l (sub l hl)

private theorem stepsHold_of_isTransitionAt {c : Circuit} (bin : c.Binary) {x y : c.Assignment}
    (h : c.IsTransitionAt x y) {latches : List Latch} (sub : ∀ l ∈ latches, l ∈ c.latches) :
    stepsHold latches (Lit.evalAt x) (Lit.evalAt y) = true := by
  simp only [stepsHold, List.all_eq_true, beq_iff_eq]
  intro l hl
  rw [Circuit.evalAt_current bin (sub l hl)]
  exact (h l (sub l hl)).symm

private theorem mem_of_modelShared {input : Input} {l : Latch} (h : l ∈ input.modelShared) :
    l ∈ input.model.latches := by
  obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
  exact Circuit.mem_of_latchAt h

/-! ## Inductive safety and simulation -/

variable {input : Input} {prepared : Prepared}

/-- `base` and `step` make the witness's safety inductive. -/
private theorem witness_inductive (h : prepare input = .ok prepared) (base : prepared.Valid .base)
    (step : prepared.Valid .step) (live : List (List (EdgePred input.witness.Assignment))) :
    (input.witness.toTransitionSystem live).Inductive := by
  obtain ⟨-, wb, -⟩ := Input.validate_spec (prepare_spec h).1
  constructor
  · rintro s ⟨gs, rs⟩ ⟨-, cs⟩
    obtain ⟨f, hf, of⟩ := holds_of_valid h base s s s 0 0
    simp only [holds, of.ws gs, constraintsHold_iff.mpr cs,
      resetsHold_of_isResetAt wb rs fun _ => Array.mem_toList_iff.mp] at hf
    exact safe_iff.mp (by simpa using hf)
  · rintro s t ss st ⟨gs, cs⟩ ⟨gt, ct⟩
    obtain ⟨f, hf, of⟩ := holds_of_valid h step s t t 0 0
    simp only [holds, of.ws gs, of.wt gt, constraintsHold_iff.mpr cs, constraintsHold_iff.mpr ct,
      safe_iff.mpr ss, stepsHold_of_isTransitionAt wb st fun _ => Array.mem_toList_iff.mp] at hf
    exact safe_iff.mp (by simpa using hf)

private theorem exists_initial (h : prepare input = .ok prepared) (eligible : input.eligible = true)
    (reset : prepared.Valid .reset) {m : input.model.Assignment}
    (gm : input.model.CombinationalAt m) (rm : input.model.IsResetAt m)
    (cm : input.model.ConstraintsHoldAt m) :
    ∃ w, (input.witness.CombinationalAt w ∧ input.witness.IsResetAt w) ∧
      (input.witness.CombinationalAt w ∧ input.witness.ConstraintsHoldAt w) ∧
      Related input m w := by
  obtain ⟨mb, wb, -⟩ := Input.validate_spec (prepare_spec h).1
  obtain ⟨-, -, resets⟩ := Input.eligible_spec eligible
  obtain ⟨gw, rel, latches⟩ := witnessState_spec wb eligible m (·.reset == 1)
  obtain ⟨f, hf, of⟩ := holds_of_valid h reset (witnessState input m (·.reset == 1))
    (witnessState input m (·.reset == 1)) (witnessState input m (·.reset == 1)) m m
  simp only [holds, of.ws gw, of.ms gw gm rel, constraintsHold_iff.mpr cm,
    resetsHold_of_isResetAt mb rm fun _ => mem_of_modelShared, Bool.and_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, constraintsHold_iff] at hf
  refine ⟨_, ⟨gw, fun l hl => ?_⟩, ⟨gw, hf.2⟩, rel⟩
  unfold Lit.var
  rcases latches l hl with shared | own
  · have := List.all_eq_true.mp hf.1 l shared
    rw [beq_iff_eq, Circuit.evalAt_current wb hl] at this
    exact this
  · rcases resets l hl with r | r | r
    · rw [own, r]; rfl
    · rw [own, r]; rfl
    · rw [r]; exact (Circuit.evalAt_current wb hl _).symm

private theorem exists_transition (h : prepare input = .ok prepared)
    (eligible : input.eligible = true) (transition : prepared.Valid .transition)
    {m₀ m₁ : input.model.Assignment} {w₀ : input.witness.Assignment} (rel₀ : Related input m₀ w₀)
    (step : input.model.IsTransitionAt m₀ m₁) (gm₀ : input.model.CombinationalAt m₀)
    (cm₀ : input.model.ConstraintsHoldAt m₀) (gm₁ : input.model.CombinationalAt m₁)
    (cm₁ : input.model.ConstraintsHoldAt m₁) (gw₀ : input.witness.CombinationalAt w₀)
    (cw₀ : input.witness.ConstraintsHoldAt w₀) :
    ∃ w₁, input.witness.IsTransitionAt w₀ w₁ ∧
      (input.witness.CombinationalAt w₁ ∧ input.witness.ConstraintsHoldAt w₁) ∧
      Related input m₁ w₁ := by
  obtain ⟨mb, wb, -⟩ := Input.validate_spec (prepare_spec h).1
  let latch (l : Latch) := Lit.evalAt w₀ l.next
  obtain ⟨gw, rel, latches⟩ := witnessState_spec wb eligible m₁ latch
  obtain ⟨f, hf, of⟩ := holds_of_valid h transition w₀ (witnessState input m₁ latch) w₀ m₀ m₁
  simp only [holds, of.ws gw₀, of.wt gw, of.ms gw₀ gm₀ rel₀, of.mt gw gm₁ rel,
    constraintsHold_iff.mpr cm₀, constraintsHold_iff.mpr cm₁, constraintsHold_iff.mpr cw₀,
    stepsHold_of_isTransitionAt mb step fun _ => mem_of_modelShared, Bool.and_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, constraintsHold_iff] at hf
  refine ⟨_, fun l hl => ?_, ⟨gw, hf.2⟩, rel⟩
  unfold Lit.var
  rcases latches l hl with shared | own
  · have := List.all_eq_true.mp hf.1 l shared
    rw [beq_iff_eq, Circuit.evalAt_current wb hl] at this
    exact this.symm
  · exact own

private theorem property_of_valid (h : prepare input = .ok prepared)
    (property : prepared.Valid .property) {m : input.model.Assignment}
    {w : input.witness.Assignment} (rel : Related input m w)
    (gm : input.model.CombinationalAt m) (cm : input.model.ConstraintsHoldAt m)
    (gw : input.witness.CombinationalAt w) (cw : input.witness.ConstraintsHoldAt w)
    (sw : input.witness.SafeAtAssignment w) : input.model.SafeAtAssignment m := by
  obtain ⟨f, hf, of⟩ := holds_of_valid h property w w w m m
  simp only [holds, of.ws gw, of.ms gw gm rel, constraintsHold_iff.mpr cm,
    constraintsHold_iff.mpr cw, safe_iff.mpr sw] at hf
  exact safe_iff.mp (by simpa using hf)

/-- `reset`, `transition`, and `property` make the witness simulate the model under `Related`. -/
private def simulation (h : prepare input = .ok prepared) (eligible : input.eligible = true)
    (reset : prepared.Valid .reset) (transition : prepared.Valid .transition)
    (property : prepared.Valid .property) (live : List (List (EdgePred input.witness.Assignment))) :
    Simulation input.model.system (input.witness.toTransitionSystem live) where
  relates := Related input
  initial _ init constraint :=
    exists_initial h eligible reset init.1 init.2 constraint.2
  transition _ _ _ rel step constraint₀ constraint₁ witness₀ :=
    exists_transition h eligible transition rel step constraint₀.1 constraint₀.2 constraint₁.1
      constraint₁.2 witness₀.1 witness₀.2
  property _ _ rel model witness safe :=
    property_of_valid h property rel model.1 model.2 witness.1 witness.2 safe

/-! ## Liveness -/

/-- The witness reads its fairness and justice literals in its edge states. -/
private def witnessLive (input : Input) : List (List (EdgePred input.witness.Assignment)) :=
  input.witness.liveGroupsBy fun s t => Lit.evalAt (edgeState input s t)

private theorem rankHolds_iff {s t : input.witness.Assignment} :
    rankHolds input.witness (Lit.evalAt (edgeState input s t)) = true ↔
      LivesHold (witnessLive input) s t := by
  simp only [rankHolds, LivesHold, SomeSignal, witnessLive, Circuit.liveGroupsBy, List.all_eq_true,
    List.any_eq_true, ← List.map_append, List.mem_map, Bool.not_eq_true']
  constructor
  · rintro h _ ⟨row, hrow, rfl⟩
    obtain ⟨l, hl, hv⟩ := h row hrow
    exact ⟨_, List.mem_map_of_mem hl, hv⟩
  · rintro h row hrow
    obtain ⟨_, hm, hv⟩ := h _ ⟨row, hrow, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    exact ⟨l, hl, hv⟩

/-- If `x` makes the first literal of a pair false, `y` makes the second false. -/
private theorem eq_false_of_signalsImply {pairs : List (Lit × Lit)} {x y : Lit → Bool}
    (h : signalsImply pairs x y = true) {a b : Lit} (hp : (a, b) ∈ pairs) (ha : x a = false) :
    y b = false := by
  have := List.all_eq_true.mp h _ hp
  simp_all

/-- `base`, `step`, `decrease`, `closure`, and `consistent` make the witness a ranked witness. -/
private theorem witness_ranked (h : prepare input = .ok prepared) (valid : ∀ o, prepared.Valid o) :
    (input.witness.toTransitionSystem (witnessLive input)).RankedWitness := by
  obtain ⟨-, wb, -⟩ := Input.validate_spec (prepare_spec h).1
  refine ⟨witness_inductive h (valid .base) (valid .step) _, fun s t => ?_, fun s t u => ?_,
    fun s t u => ?_⟩
  · rintro ⟨gs, cs⟩ ss ⟨gt, ct⟩ st step
    obtain ⟨f, hf, of⟩ := holds_of_valid h (valid .decrease) s t t 0 0
    simp only [holds, of.ws gs, of.wt gt, of.ts gs, constraintsHold_iff.mpr cs,
      constraintsHold_iff.mpr ct, safe_iff.mpr ss, safe_iff.mpr st,
      stepsHold_of_isTransitionAt wb step fun _ => Array.mem_toList_iff.mp] at hf
    exact rankHolds_iff.mp (by simpa using hf)
  · rintro ⟨gs, cs⟩ ss ⟨gt, ct⟩ st ⟨gu, cu⟩ su step live
    obtain ⟨f, hf, of⟩ := holds_of_valid h (valid .closure) s t u 0 0
    simp only [holds, of.ws gs, of.wt gt, of.wu gu, of.su gu, of.tu gu, constraintsHold_iff.mpr cs,
      constraintsHold_iff.mpr ct, constraintsHold_iff.mpr cu, safe_iff.mpr ss, safe_iff.mpr st,
      safe_iff.mpr su, stepsHold_of_isTransitionAt wb step fun _ => Array.mem_toList_iff.mp,
      rankHolds_iff.mpr live] at hf
    exact rankHolds_iff.mp (by simpa using hf)
  · rintro ⟨gs, cs⟩ ss ⟨gt, ct⟩ st ⟨gu, cu⟩ su step₁ step₂ live₁ live₂
    obtain ⟨f, hf, of⟩ := holds_of_valid h (valid .consistent) s t u 0 0
    simp only [holds, of.ws gs, of.wt gt, of.wu gu, of.st gt, of.tu gu, constraintsHold_iff.mpr cs,
      constraintsHold_iff.mpr ct, constraintsHold_iff.mpr cu, safe_iff.mpr ss, safe_iff.mpr st,
      safe_iff.mpr su, stepsHold_of_isTransitionAt wb step₁ fun _ => Array.mem_toList_iff.mp,
      stepsHold_of_isTransitionAt wb step₂ fun _ => Array.mem_toList_iff.mp,
      rankHolds_iff.mpr live₁, rankHolds_iff.mpr live₂, Bool.and_self, Bool.not_true,
      Bool.false_or] at hf
    intro signals member signal mem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp member
    simp only [List.mem_append, List.mem_map] at mem
    rcases mem with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;>
    · refine eq_false_of_signalsImply hf (List.mem_map_of_mem (f := fun l => (l, l)) ?_)
      simp only [liveLits, List.mem_append, List.mem_flatMap]
      first | exact .inl hl | exact .inr ⟨row, hrow, hl⟩

/-- Some `y ∈ ys` sits at the position of `x ∈ xs`. -/
private theorem exists_zip {xs : List α} {ys : List β} (h : xs.length = ys.length) {x : α}
    (hx : x ∈ xs) : ∃ y ∈ ys, (x, y) ∈ xs.zip ys ∧ (y, x) ∈ ys.zip xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨ys[i], List.getElem_mem _, List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩,
    List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩

/-- `liveness` transfers a witness signal on a step between constrained safe states to the paired
model signal. -/
private theorem liveness_of_valid (h : prepare input = .ok prepared)
    (liveness : prepared.Valid .liveness) {a b : Lit} (hp : (a, b) ∈ input.livePairs)
    (m₀ m₁ : input.model.Assignment) (w₀ w₁ : input.witness.Assignment)
    (rel₀ : Related input m₀ w₀) (rel₁ : Related input m₁ w₁)
    (model₀ : input.model.system.constraint m₀) (model₁ : input.model.system.constraint m₁)
    (witness₀ : input.witness.CombinationalAt w₀ ∧ input.witness.ConstraintsHoldAt w₀)
    (safe₀ : input.witness.SafeAtAssignment w₀)
    (witness₁ : input.witness.CombinationalAt w₁ ∧ input.witness.ConstraintsHoldAt w₁)
    (safe₁ : input.witness.SafeAtAssignment w₁) (step : input.witness.IsTransitionAt w₀ w₁)
    (ha : Lit.evalAt (edgeState input w₀ w₁) a = false) :
    Lit.evalAt m₀ b = false := by
  obtain ⟨-, wb, -⟩ := Input.validate_spec (prepare_spec h).1
  obtain ⟨f, hf, of⟩ := holds_of_valid h liveness w₀ w₁ w₁ m₀ m₁
  simp only [holds, of.ws witness₀.1, of.wt witness₁.1, of.ms witness₀.1 model₀.1 rel₀,
    of.mt witness₁.1 model₁.1 rel₁, of.st witness₁.1, constraintsHold_iff.mpr witness₀.2,
    constraintsHold_iff.mpr witness₁.2, constraintsHold_iff.mpr model₀.2,
    constraintsHold_iff.mpr model₁.2, safe_iff.mpr safe₀, safe_iff.mpr safe₁,
    stepsHold_of_isTransitionAt wb step fun _ => Array.mem_toList_iff.mp, Bool.and_self,
    Bool.not_true, Bool.false_or] at hf
  exact eq_false_of_signalsImply hf hp ha

/-- `liveness` pairs every model justice property with the witness's at its position, and each
of its witness signals with the model signal at the same position. -/
private def liveSimulation (h : prepare input = .ok prepared) (eligible : input.eligible = true)
    (valid : ∀ o, prepared.Valid o) :
    LiveSimulation input.model.system (input.witness.toTransitionSystem (witnessLive input)) where
  toSimulation := simulation h eligible (valid .reset) (valid .transition) (valid .property) _
  liveness signals member := by
    obtain ⟨-, -, same⟩ := Input.validate_spec (prepare_spec h).1
    obtain ⟨fair, justice, rows⟩ := Input.sameLiveness_spec same
    obtain ⟨mrow, hm, rfl⟩ := List.mem_map.mp member
    obtain ⟨wrow, hw, hz, hz'⟩ :=
      exists_zip (ys := input.witness.justice.toList) (by simpa using justice) hm
    refine ⟨_, List.mem_map_of_mem hw, fun signal mem => ?_⟩
    simp only [List.mem_append, List.mem_map] at mem
    rcases mem with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨b, hb, hab, -⟩ :=
        exists_zip (ys := input.model.fairness.toList) (by simpa using fair) ha
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hb),
        liveness_of_valid h (valid .liveness) (List.mem_append_left _ hab)⟩
    · obtain ⟨b, hb, hab, -⟩ := exists_zip (ys := mrow.toList) (by simpa using rows _ hz) ha
      exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hb),
        liveness_of_valid h (valid .liveness) (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨_, hz', hab⟩))⟩

/-- Valid obligations of an eligible input make the model safe and live. -/
theorem isSafe_and_isLive (h : prepare input = .ok prepared) (eligible : input.eligible = true)
    (valid : ∀ o, prepared.Valid o) : input.model.IsSafe ∧ input.model.IsLive :=
  have sim := liveSimulation h eligible valid
  have ranked := witness_ranked h valid
  ⟨sim.isSafe ranked.toInductive,
    sim.isLive ranked fun trace _ => input.witness.eventuallyRecurrent trace⟩

end MCHammer.Obligations
