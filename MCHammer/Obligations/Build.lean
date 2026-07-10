module

public import MCHammer.Aiger.Semantics
public import MCHammer.Cnf
public import MCHammer.Obligations.Input

@[expose] public section

/-!
# The obligations as an `Aig`

`construct` builds Certifaiger's nine obligations for a checker input as roots of one `Aig`. Its
atoms are the inputs and latches of the witness in three states `s`, `t`, `u` and of the model in
two, `s` and `t`. `copy` gives every variable of a circuit a literal from atoms, overrides, and
`mkAnd`: the model's shared variables are overridden by the witness literals they map to, and the
witness on an edge reads intervention targets in the next state. Four edge copies serve the rank,
`st`, `tu`, `su`, and `ts`, each with the atoms of its first state.

`copy_means` gives every literal of a copy its value in each circuit state that agrees with the
atoms and overrides and satisfies the other gates. `roots_means` gives each root its value as a
`Bool` function of the copies' literal values, `holds`, which states the obligation:
the antecedents imply the conclusion; `construct_means` combines the two. `prepare` validates the
input, constructs the obligations, and encodes the negation of each root as a CNF on demand; a
refuted CNF makes its obligation `Prepared.Valid`.
-/

namespace MCHammer

open Aiger Aig Std.Sat

/-- The nine certificate obligations. Each is a formula that must be valid. -/
inductive Obligation where
  | reset
  | transition
  | property
  | base
  | step
  | liveness
  | decrease
  | closure
  | consistent
  deriving DecidableEq

namespace Obligation

/-- Every obligation, in the order they are checked and reported. -/
def all : List Obligation :=
  [.reset, .transition, .property, .base, .step,
   .liveness, .decrease, .closure, .consistent]

/-- The obligation's name in messages and `--dump` files. -/
def name : Obligation → String
  | .reset => "reset"
  | .transition => "transition"
  | .property => "property"
  | .base => "base"
  | .step => "step"
  | .liveness => "liveness"
  | .decrease => "decrease"
  | .closure => "closure"
  | .consistent => "consistent"

theorem mem_all (obligation : Obligation) : obligation ∈ all := by
  cases obligation <;> simp [all]

/-- A value for each obligation. -/
structure Table (α : Type) where
  reset : α
  transition : α
  property : α
  base : α
  step : α
  liveness : α
  decrease : α
  closure : α
  consistent : α

namespace Table

/-- The value for `o`. -/
def get (t : Table α) : Obligation → α
  | .reset => t.reset
  | .transition => t.transition
  | .property => t.property
  | .base => t.base
  | .step => t.step
  | .liveness => t.liveness
  | .decrease => t.decrease
  | .closure => t.closure
  | .consistent => t.consistent

/-- The table of `f`'s values. -/
def ofFn (f : Obligation → α) : Table α :=
  ⟨f .reset, f .transition, f .property, f .base, f .step, f .liveness, f .decrease, f .closure,
    f .consistent⟩

@[simp] theorem get_ofFn (f : Obligation → α) (o : Obligation) : (ofFn f).get o = f o := by
  cases o <;> rfl

end Table

end Obligation

namespace Obligations

/-! ## Copies of a circuit -/

/-- `x` for a positive literal `l`, its negation for a negated one. -/
@[inline] def relate (x : Nat) (l : Lit) : Nat := if l % 2 = 1 then neg x else x

/-- The literal of `l` in a copy whose variable `v` has the literal `lits[v]`. -/
@[inline] def litOf (lits : Array Nat) (l : Lit) : Nat := relate (lits[l / 2]?.getD 0) l

/-- The literals of `c`'s variables in one copy: variable `v` has the literal `override v` if
that is set, and otherwise the atom `atom v` for an input or latch, and for a gate the `mkAnd`
of its operands. -/
def copy (c : Circuit) (override : Nat → Option Nat) (atom : Nat → Nat) :
    StateM Aig (Array Nat) := fun aig =>
  let base := (Array.range (c.inputs.size + c.latches.size + 1)).map fun v =>
    if v = 0 then 0 else (override v).getD (atom v)
  c.ands.foldl (init := (base, aig)) fun (lits, aig) g =>
    match override lits.size with
    | some x => (lits.push x, aig)
    | none =>
        let r := mkAnd (litOf lits g.rhs0) (litOf lits g.rhs1) aig
        (lits.push r.1, r.2)

/-- A state of `c` that agrees with a copy's atoms and overrides under `σ` and satisfies the
gates that are not overridden. -/
structure Copied (c : Circuit) (override : Nat → Option Nat) (atom : Nat → Nat)
    (σ : Nat → Bool) (st : c.Assignment) : Prop where
  atoms : ∀ v, 0 < v → v ≤ c.inputs.size + c.latches.size → override v = none →
    st.getLsbD v = Lit.eval σ (atom v)
  overrides : ∀ v x, 0 < v → v ≤ c.maxVar → override v = some x → st.getLsbD v = Lit.eval σ x
  gates : ∀ g ∈ c.ands, override (g.lhs / 2) = none →
    Lit.evalAt st g.lhs = (Lit.evalAt st g.rhs0 && Lit.evalAt st g.rhs1)

theorem eval_relate (σ : Nat → Bool) (x : Nat) (l : Lit) :
    Lit.eval σ (relate x l) = (Lit.eval σ x ^^ (l % 2 == 1)) := by
  unfold relate
  split <;> simp_all [eval_neg]

private theorem eval_litOf {σ : Nat → Bool} {lits : Array Nat} {st : BitVec w}
    (zero : lits[0]? = some 0)
    (h : ∀ v (hv : v < lits.size), 0 < v → Lit.eval σ lits[v] = st.getLsbD v) {l : Nat}
    (hl : w ≤ lits.size ∨ l / 2 < lits.size) : Lit.eval σ (litOf lits l) = Lit.evalAt st l := by
  rw [litOf, eval_relate, Lit.evalAt, Lit.eval.eq_1 st.getLsbD, Lit.var, Lit.inverted]
  congr 1
  split
  next h0 => rw [h0, zero]; rfl
  next h0 =>
    by_cases hs : l / 2 < lits.size
    · rw [Array.getElem?_eq_getElem hs, Option.getD_some, h _ hs (Nat.pos_of_ne_zero h0)]
    · rw [Array.getElem?_eq_none (by omega), Option.getD_none, Lit.eval_zero,
        BitVec.getLsbD_of_ge _ _ (by omega)]

/-- The value of literal `l` in the copy `lits`. -/
def value (σ : Nat → Bool) (lits : Array Nat) (l : Lit) : Bool := Lit.eval σ (litOf lits l)

/-- The copy `lits` has the literal values of every state that agrees with its atoms and overrides
and satisfies its other gates. -/
def Describes (σ : Nat → Bool) (c : Circuit) (override : Nat → Option Nat) (atom : Nat → Nat)
    (lits : Array Nat) : Prop :=
  ∀ st, Copied c override atom σ st → value σ lits = Lit.evalAt st

/-- Every copy describes the states that agree with its atoms and overrides. -/
theorem copy_means {σ : Nat → Bool} {c : Circuit} {override : Nat → Option Nat}
    {atom : Nat → Nat} (bin : c.Binary) :
    Means σ (copy c override atom) (Describes σ c override atom) := by
  intro aig
  have bmax := bin.maxVar
  let motive (k : Nat) (acc : Array Nat × Aig) : Prop :=
    acc.2.base = aig.base ∧ acc.1.size = c.inputs.size + c.latches.size + 1 + k ∧
      acc.1[0]? = some 0 ∧ (acc.2.Sound σ → aig.Sound σ ∧ ∀ st, Copied c override atom σ st →
        ∀ v (hv : v < acc.1.size), 0 < v → Lit.eval σ acc.1[v] = st.getLsbD v)
  obtain ⟨hb, hs, h0, hsound⟩ : motive c.ands.size (copy c override atom aig) := by
    unfold copy
    dsimp only
    refine Array.foldl_induction motive ?_ ?_
    · refine ⟨rfl, by simp, by simp, fun s => ⟨s, fun st cs v hv hv0 => ?_⟩⟩
      simp only [Array.size_map, Array.size_range] at hv
      simp only [Array.getElem_map, Array.getElem_range, ite_eq_right (show v ≠ 0 by omega)]
      cases ho : override v with
      | none => exact (cs.atoms v hv0 (by omega) ho).symm
      | some x => exact (cs.overrides v x hv0 (by omega) ho).symm
    · intro ⟨i, hi⟩ ⟨lits, a⟩ ⟨hb, hs, h0, hsound⟩
      dsimp only at hb hs h0 hsound ⊢
      simp only [Fin.getElem_fin]
      obtain ⟨hlhs, hr0, hr1⟩ := bin.gate i hi
      unfold Lit at hlhs hr0 hr1
      have hvar : c.ands[i].lhs / 2 = lits.size := by
        rw [hlhs, hs]; exact Nat.mul_div_cancel_left _ (by decide)
      have hr0 : c.ands[i].rhs0 / 2 < lits.size := by
        rw [← hvar]; exact Nat.div_lt_div_of_lt_of_dvd ⟨_, hlhs⟩ hr0
      have hr1 : c.ands[i].rhs1 / 2 < lits.size := by
        rw [← hvar]; exact Nat.div_lt_div_of_lt_of_dvd ⟨_, hlhs⟩ hr1
      have push : ∀ {x : Nat} {a' : Aig}, a'.base = aig.base → (a'.Sound σ → a.Sound σ ∧
          ∀ st, Copied c override atom σ st → Lit.eval σ x = st.getLsbD lits.size) →
          motive (i + 1) (lits.push x, a') := by
        intro x a' hb' hx
        refine ⟨hb', by simp only [Array.size_push, hs]; omega,
          by rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h0, fun s => ?_⟩
        obtain ⟨s, hx⟩ := hx s
        refine ⟨(hsound s).1, fun st cs v hv hv0 => ?_⟩
        rw [Array.getElem_push]
        split
        · exact (hsound s).2 st cs v _ hv0
        · obtain rfl : v = lits.size := by simp only [Array.size_push] at hv; omega
          exact hx st cs
      split
      next x ho =>
        exact push hb fun s => ⟨s, fun st cs => (cs.overrides _ x (by omega) (by omega) ho).symm⟩
      next ho =>
        refine push ((mkAnd_means (σ := σ) _).1.trans hb) fun s => ?_
        obtain ⟨s, hr⟩ := (mkAnd_means _).2 s
        refine ⟨s, fun st cs => ?_⟩
        have entries := (hsound s).2 st cs
        rw [hr, eval_litOf h0 entries (.inr hr0), eval_litOf h0 entries (.inr hr1),
          ← cs.gates _ (Array.getElem_mem _) (by rw [hvar]; exact ho)]
        rw [Lit.evalAt_of_pos (Nat.lt_of_lt_of_eq (by omega) hvar.symm), hvar]
        simp [hlhs]
  exact ⟨hb, fun s => ⟨(hsound s).1, fun st cs => funext fun l =>
    eval_litOf h0 ((hsound s).2 st cs) (.inl (by rw [hs]; omega))⟩⟩

/-! ## The copies of the obligations -/

/-- The atom of witness variable `v` in state `i` (`s`, `t`, `u` are `0`, `1`, `2`). -/
def witnessAtom (input : Input) (i v : Nat) : Nat := 2 * (i * (input.witness.maxVar + 1) + v)

/-- The atom of model variable `v` in state `i` (`s`, `t` are `0`, `1`). -/
def modelAtom (input : Input) (i v : Nat) : Nat :=
  2 * (3 * (input.witness.maxVar + 1) + i * (input.model.maxVar + 1) + v)

/-- The `Aig` of the atoms. -/
def start (input : Input) : Aig :=
  { base := 3 * (input.witness.maxVar + 1) + 2 * (input.model.maxVar + 1) }

/-- The shared mapping of each model variable; `Input.validate` rejects a second one. -/
def sharedByModel (input : Input) : Array (Option SharedMapping) :=
  input.selectedShared.foldl (fun t mp => t.set! (mp.model / 2) (some mp))
    (Array.replicate (input.model.maxVar + 1) none)

/-- The intervention of each witness variable, the last one listed. -/
def interventionsByTarget (input : Input) : Array (Option Intervention) :=
  input.selectedInterventions.foldl (fun t iv => t.set! (iv.target / 2) (some iv))
    (Array.replicate (input.witness.maxVar + 1) none)

/-- The model's shared variables in a state whose witness copy is `w`. -/
def sharedOverride (table : Array (Option SharedMapping)) (w : Array Nat) (v : Nat) : Option Nat :=
  (table[v]?.getD none).map fun mp => relate (litOf w mp.witness) mp.model

/-- The witness's intervention targets on an edge whose next state has the copy `next`. -/
def interventionOverride (table : Array (Option Intervention)) (next : Array Nat) (v : Nat) :
    Option Nat :=
  (table[v]?.getD none).map fun iv => relate (litOf next iv.source) iv.target

/-- The nine copies: the witness in `s`, `t`, `u`, the model in `s`, `t`, and the witness on the
edges `st`, `tu`, `su`, `ts`; as literal arrays (`copies`) or literal values (`Copies.frame`). -/
structure Copies (α : Type) where
  ws : α
  wt : α
  wu : α
  ms : α
  mt : α
  st : α
  tu : α
  su : α
  ts : α

/-- The literals of the copies. -/
def copies (input : Input) : StateM Aig (Copies (Array Nat)) := do
  let shared := sharedOverride (sharedByModel input)
  let edge := interventionOverride (interventionsByTarget input)
  let ws ← copy input.witness (fun _ => none) (witnessAtom input 0)
  let wt ← copy input.witness (fun _ => none) (witnessAtom input 1)
  let wu ← copy input.witness (fun _ => none) (witnessAtom input 2)
  let ms ← copy input.model (shared ws) (modelAtom input 0)
  let mt ← copy input.model (shared wt) (modelAtom input 1)
  let st ← copy input.witness (edge wt) (witnessAtom input 0)
  let tu ← copy input.witness (edge wu) (witnessAtom input 1)
  let su ← copy input.witness (edge wu) (witnessAtom input 0)
  let ts ← copy input.witness (edge ws) (witnessAtom input 1)
  return { ws, wt, wu, ms, mt, st, tu, su, ts }

/-- Each copy describes the states that agree with its atoms and overrides. -/
structure Copies.Describe (input : Input) (σ : Nat → Bool) (cp : Copies (Array Nat)) : Prop where
  ws : Describes σ input.witness (fun _ => none) (witnessAtom input 0) cp.ws
  wt : Describes σ input.witness (fun _ => none) (witnessAtom input 1) cp.wt
  wu : Describes σ input.witness (fun _ => none) (witnessAtom input 2) cp.wu
  ms : Describes σ input.model (sharedOverride (sharedByModel input) cp.ws) (modelAtom input 0)
    cp.ms
  mt : Describes σ input.model (sharedOverride (sharedByModel input) cp.wt) (modelAtom input 1)
    cp.mt
  st : Describes σ input.witness (interventionOverride (interventionsByTarget input) cp.wt)
    (witnessAtom input 0) cp.st
  tu : Describes σ input.witness (interventionOverride (interventionsByTarget input) cp.wu)
    (witnessAtom input 1) cp.tu
  su : Describes σ input.witness (interventionOverride (interventionsByTarget input) cp.wu)
    (witnessAtom input 0) cp.su
  ts : Describes σ input.witness (interventionOverride (interventionsByTarget input) cp.ws)
    (witnessAtom input 1) cp.ts

private theorem copies_means {σ : Nat → Bool} {input : Input} (wb : input.witness.Binary)
    (mb : input.model.Binary) : Means σ (copies input) (Copies.Describe input σ) := by
  unfold copies
  exact .bind (copy_means wb) fun _ => .bind (copy_means wb) fun _ => .bind (copy_means wb) fun _ =>
    .bind (copy_means mb) fun _ => .bind (copy_means mb) fun _ => .bind (copy_means wb) fun _ =>
    .bind (copy_means wb) fun _ => .bind (copy_means wb) fun _ => .bind (copy_means wb) fun _ =>
    .pure fun h9 h8 h7 h6 h5 h4 h3 h2 h1 => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## Predicates -/

/-- The fairness literals, then those of every justice property. -/
def liveLits (c : Circuit) : List Lit := c.fairness.toList ++ c.justice.toList.flatMap Array.toList

namespace Input

/-- The latches among the shared witness variables. -/
def witnessShared (input : Input) : List Latch :=
  input.selectedShared.toList.filterMap fun mp => input.witness.latchAt (mp.witness / 2)

/-- The latches among the shared model variables. -/
def modelShared (input : Input) : List Latch :=
  input.selectedShared.toList.filterMap fun mp => input.model.latchAt (mp.model / 2)

/-- The fairness literals of witness and model paired by position, then the literals of their
justice properties. -/
def livePairs (input : Input) : List (Lit × Lit) :=
  input.witness.fairness.toList.zip input.model.fairness.toList ++
    (input.witness.justice.toList.zip input.model.justice.toList).flatMap fun (w, m) =>
      w.toList.zip m.toList

end Input

/-- Every constraint holds. -/
def constraintsHold (c : Circuit) (x : Lit → Bool) : Bool := c.constraints.toList.all x

/-- Every safety property is false. -/
def safe (c : Circuit) (x : Lit → Bool) : Bool := c.safetyProperties.toList.all fun l => !x l

/-- Every latch equals its reset. -/
def resetsHold (latches : List Latch) (x : Lit → Bool) : Bool :=
  latches.all fun l => x l.current == x l.reset

/-- Every latch in `y` equals its next-state literal in `x`. -/
def stepsHold (latches : List Latch) (x y : Lit → Bool) : Bool :=
  latches.all fun l => x l.next == y l.current

/-- Every justice property has a fairness or justice literal that is false. -/
def rankHolds (c : Circuit) (x : Lit → Bool) : Bool :=
  c.justice.toList.all fun row => (c.fairness.toList ++ row.toList).any fun l => !x l

/-- For every pair, if the first literal is false in `x`, the second is false in `y`. -/
def signalsImply (pairs : List (Lit × Lit)) (x y : Lit → Bool) : Bool :=
  pairs.all fun (a, b) => x a || !y b

/-! ## Gates of the predicates

Each `mk…` builds, on copies, the gate of the predicate of the same name (`roots_means`). -/

def mkConstraintsHold (c : Circuit) (x : Array Nat) : StateM Aig Nat :=
  allOf c.constraints.toList fun l => pure (litOf x l)

def mkSafe (c : Circuit) (x : Array Nat) : StateM Aig Nat :=
  allOf c.safetyProperties.toList fun l => pure (neg (litOf x l))

def mkResetsHold (latches : List Latch) (x : Array Nat) : StateM Aig Nat :=
  allOf latches fun l => do return neg (← mkXor (litOf x l.current) (litOf x l.reset))

def mkStepsHold (latches : List Latch) (x y : Array Nat) : StateM Aig Nat :=
  allOf latches fun l => do return neg (← mkXor (litOf x l.next) (litOf y l.current))

def mkRankHolds (c : Circuit) (x : Array Nat) : StateM Aig Nat :=
  allOf c.justice.toList fun row =>
    anyOf (c.fairness.toList ++ row.toList) fun l => pure (neg (litOf x l))

def mkSignalsImply (pairs : List (Lit × Lit)) (x y : Array Nat) : StateM Aig Nat :=
  allOf pairs fun (a, b) => mkOr (litOf x a) (neg (litOf y b))

/-- The antecedents `hyps` imply `concl`. -/
def mkImplies (hyps : List Nat) (concl : Nat) : StateM Aig Nat := do
  mkOr (neg (← all hyps)) concl

section
variable {σ : Nat → Bool}

private theorem not_xor (a b : Bool) : (!(a ^^ b)) = (a == b) := by cases a <;> cases b <;> rfl

private theorem mkConstraintsHold_means {c : Circuit} {x : Array Nat} :
    Means σ (mkConstraintsHold c x) fun r => Lit.eval σ r = constraintsHold c (value σ x) :=
  allOf_means fun _ _ => .pure rfl

private theorem mkSafe_means {c : Circuit} {x : Array Nat} :
    Means σ (mkSafe c x) fun r => Lit.eval σ r = safe c (value σ x) :=
  allOf_means fun _ _ => .pure (eval_neg _ _)

private theorem mkResetsHold_means {latches : List Latch} {x : Array Nat} :
    Means σ (mkResetsHold latches x) fun r => Lit.eval σ r = resetsHold latches (value σ x) :=
  allOf_means fun _ _ => .bind mkXor_means fun _ => .pure fun h => by
    rw [eval_neg, h, not_xor]; rfl

private theorem mkStepsHold_means {latches : List Latch} {x y : Array Nat} :
    Means σ (mkStepsHold latches x y) fun r =>
      Lit.eval σ r = stepsHold latches (value σ x) (value σ y) :=
  allOf_means fun _ _ => .bind mkXor_means fun _ => .pure fun h => by
    rw [eval_neg, h, not_xor]; rfl

private theorem mkRankHolds_means {c : Circuit} {x : Array Nat} :
    Means σ (mkRankHolds c x) fun r => Lit.eval σ r = rankHolds c (value σ x) :=
  allOf_means fun _ _ => anyOf_means fun _ _ => .pure (eval_neg _ _)

private theorem mkSignalsImply_means {pairs : List (Lit × Lit)} {x y : Array Nat} :
    Means σ (mkSignalsImply pairs x y) fun r =>
      Lit.eval σ r = signalsImply pairs (value σ x) (value σ y) :=
  allOf_means fun _ _ => mkOr_means.imp fun _ h => by rw [h, eval_neg]; rfl

private theorem mkImplies_means {hyps : List Nat} {concl : Nat} :
    Means σ (mkImplies hyps concl) fun r =>
      Lit.eval σ r = (!hyps.all (Lit.eval σ) || Lit.eval σ concl) :=
  .bind all_means fun _ => mkOr_means.imp fun _ h hh => by rw [h, eval_neg, hh]

end

/-! ## The nine roots -/

/-- Certifaiger's obligations as roots over the copies `cp`; witness hypotheses come first, so
that the obligations share them. -/
def roots (input : Input) (cp : Copies (Array Nat)) : StateM Aig (Obligation.Table Nat) := do
  let cws ← mkConstraintsHold input.witness cp.ws
  let pws ← mkSafe input.witness cp.ws
  let cwt ← mkConstraintsHold input.witness cp.wt
  let pwt ← mkSafe input.witness cp.wt
  let cwu ← mkConstraintsHold input.witness cp.wu
  let pwu ← mkSafe input.witness cp.wu
  let cms ← mkConstraintsHold input.model cp.ms
  let cmt ← mkConstraintsHold input.model cp.mt
  let pms ← mkSafe input.model cp.ms
  let rws ← mkResetsHold input.witness.latches.toList cp.ws
  let tst ← mkStepsHold input.witness.latches.toList cp.ws cp.wt
  let ttu ← mkStepsHold input.witness.latches.toList cp.wt cp.wu
  let srw ← mkResetsHold input.witnessShared cp.ws
  let srm ← mkResetsHold input.modelShared cp.ms
  let stw ← mkStepsHold input.witnessShared cp.ws cp.wt
  let stm ← mkStepsHold input.modelShared cp.ms cp.mt
  let kst ← mkRankHolds input.witness cp.st
  let ktu ← mkRankHolds input.witness cp.tu
  let ksu ← mkRankHolds input.witness cp.su
  let kts ← mkRankHolds input.witness cp.ts
  let live ← mkSignalsImply input.livePairs cp.st cp.ms
  let same ← mkSignalsImply ((liveLits input.witness).map fun l => (l, l)) cp.st cp.tu
  let resetW ← all [srw, cws]
  let stepW ← all [stw, cwt]
  let reset ← mkImplies [srm, cms] resetW
  let transition ← mkImplies [stm, cms, cmt, cws] stepW
  let property ← mkImplies [cws, pws, cms] pms
  let base ← mkImplies [cws, rws] pws
  let step ← mkImplies [cws, pws, cwt, tst] pwt
  let liveness ← mkImplies [cws, pws, cwt, pwt, tst, cms, cmt] live
  let decrease ← mkImplies [cws, pws, cwt, pwt, tst] kts
  let closure ← mkImplies [cws, pws, cwt, pwt, tst, cwu, pwu, ksu] ktu
  let consistent ← mkImplies [cws, pws, cwt, pwt, tst, cwu, pwu, ttu, kst, ktu] same
  return { reset, transition, property, base, step, liveness, decrease, closure, consistent }

/-- The literal values of the copies. -/
def Copies.frame (σ : Nat → Bool) (cp : Copies (Array Nat)) : Copies (Lit → Bool) :=
  ⟨value σ cp.ws, value σ cp.wt, value σ cp.wu, value σ cp.ms, value σ cp.mt, value σ cp.st,
    value σ cp.tu, value σ cp.su, value σ cp.ts⟩

/-- The obligations over literal values, named as in `roots`: the antecedents imply the
conclusion. -/
def holds (input : Input) (f : Copies (Lit → Bool)) (o : Obligation) : Bool :=
  let w := input.witness
  let cws := constraintsHold w f.ws
  let pws := safe w f.ws
  let cwt := constraintsHold w f.wt
  let pwt := safe w f.wt
  let cwu := constraintsHold w f.wu
  let pwu := safe w f.wu
  let cms := constraintsHold input.model f.ms
  let cmt := constraintsHold input.model f.mt
  let tst := stepsHold w.latches.toList f.ws f.wt
  match o with
  | .reset =>
      !(resetsHold input.modelShared f.ms && cms) || (resetsHold input.witnessShared f.ws && cws)
  | .transition =>
      !(stepsHold input.modelShared f.ms f.mt && cms && cmt && cws) ||
        (stepsHold input.witnessShared f.ws f.wt && cwt)
  | .property => !(cws && pws && cms) || safe input.model f.ms
  | .base => !(cws && resetsHold w.latches.toList f.ws) || pws
  | .step => !(cws && pws && cwt && tst) || pwt
  | .liveness =>
      !(cws && pws && cwt && pwt && tst && cms && cmt) || signalsImply input.livePairs f.st f.ms
  | .decrease => !(cws && pws && cwt && pwt && tst) || rankHolds w f.ts
  | .closure =>
      !(cws && pws && cwt && pwt && tst && cwu && pwu && rankHolds w f.su) || rankHolds w f.tu
  | .consistent =>
      !(cws && pws && cwt && pwt && tst && cwu && pwu && stepsHold w.latches.toList f.wt f.wu &&
          rankHolds w f.st && rankHolds w f.tu) ||
        signalsImply ((liveLits w).map fun l => (l, l)) f.st f.tu

/-- Each root has the value of its obligation over the copies. -/
theorem roots_means {σ : Nat → Bool} {input : Input} {cp : Copies (Array Nat)} :
    Means σ (roots input cp) fun r => ∀ o, Lit.eval σ (r.get o) = holds input (cp.frame σ) o := by
  unfold roots
  refine .bind mkConstraintsHold_means fun _ => .bind mkSafe_means fun _ =>
    .bind mkConstraintsHold_means fun _ => .bind mkSafe_means fun _ =>
    .bind mkConstraintsHold_means fun _ => .bind mkSafe_means fun _ =>
    .bind mkConstraintsHold_means fun _ => .bind mkConstraintsHold_means fun _ =>
    .bind mkSafe_means fun _ => .bind mkResetsHold_means fun _ =>
    .bind mkStepsHold_means fun _ => .bind mkStepsHold_means fun _ =>
    .bind mkResetsHold_means fun _ => .bind mkResetsHold_means fun _ =>
    .bind mkStepsHold_means fun _ => .bind mkStepsHold_means fun _ =>
    .bind mkRankHolds_means fun _ => .bind mkRankHolds_means fun _ =>
    .bind mkRankHolds_means fun _ => .bind mkRankHolds_means fun _ =>
    .bind mkSignalsImply_means fun _ => .bind mkSignalsImply_means fun _ =>
    .bind all_means fun _ => .bind all_means fun _ =>
    .bind mkImplies_means fun _ => .bind mkImplies_means fun _ =>
    .bind mkImplies_means fun _ => .bind mkImplies_means fun _ =>
    .bind mkImplies_means fun _ => .bind mkImplies_means fun _ =>
    .bind mkImplies_means fun _ => .bind mkImplies_means fun _ =>
    .bind mkImplies_means fun _ => .pure ?_
  intros
  cases ‹Obligation› <;> simp_all [Obligation.Table.get, holds, Copies.frame, Bool.and_assoc]

/-! ## Encoding -/

/-- All copies and the nine roots. -/
def construct (input : Input) : StateM Aig (Copies (Array Nat) × Obligation.Table Nat) := do
  let cp ← copies input
  return (cp, ← roots input cp)

theorem construct_means {σ : Nat → Bool} {input : Input} (wb : input.witness.Binary)
    (mb : input.model.Binary) : Means σ (construct input) fun (cp, r) =>
      cp.Describe input σ ∧ ∀ o, Lit.eval σ (r.get o) = holds input (cp.frame σ) o :=
  .bind (copies_means wb mb) fun _ => .bind roots_means fun _ => .pure fun hr hc => ⟨hc, hr⟩

/-- The constructed obligations and their CNFs, each encoded when first needed. -/
structure Prepared where
  roots : Obligation.Table Nat
  aig : Aig
  ordered : aig.ordered = true
  cnfs : Obligation.Table (Thunk (CNF Nat))
  /-- A refuted CNF makes its root true under every valuation sound for `aig`, to which every
  valuation of the atoms extends (`Aig.extend_sound`). -/
  valid : ∀ o, (cnfs.get o).get.Unsat → ∀ σ, aig.Sound σ → Lit.eval σ (roots.get o) = true

/-- The CNF of obligation `o`, encoded on first use. -/
def Prepared.cnf (prepared : Prepared) (o : Obligation) : CNF Nat := (prepared.cnfs.get o).get

/-- Obligation `o` is valid: its root is true under every valuation sound for the `Aig`. -/
def Prepared.Valid (prepared : Prepared) (o : Obligation) : Prop :=
  ∀ σ, prepared.aig.Sound σ → Lit.eval σ (prepared.roots.get o) = true

/-- Validate the input and construct its obligations. -/
def prepare (input : Input) : Except String Prepared := do
  input.validate
  let ((_, roots), aig) := construct input (start input)
  if ordered : aig.ordered then
    let view := Cnf.view aig (Obligation.all.toArray.map roots.get)
    let cnf o := Cnf.compact (Cnf.encode view (roots.get o)) (aig.base + 1 + aig.gates.size)
    return { roots, aig, ordered
             cnfs := .ofFn fun o => .mk fun _ => (cnf o).1
             valid o unsat _ :=
               Cnf.eval_of_encode_unsat ((cnf o).2 (by simpa [Thunk.get] using unsat)) }
  else throw "internal error: the obligations are not ordered"

theorem prepare_spec {input : Input} {prepared : Prepared} (h : prepare input = .ok prepared) :
    input.validate = .ok () ∧
      ∃ cp, construct input (start input) = ((cp, prepared.roots), prepared.aig) := by
  unfold prepare at h
  cases hv : input.validate with
  | error => simp [hv] at h; cases h
  | ok =>
    simp only [hv] at h
    split at h
    next cp _ _ hc => split at h <;> cases h; exact ⟨rfl, cp, hc⟩

end Obligations
end MCHammer
