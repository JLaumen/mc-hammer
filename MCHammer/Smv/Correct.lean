module

public import MCHammer.Smv.Means

@[expose] public section

/-!
# Correctness of the translation to AIGER

`correct_of_isSafe_and_isLive` reduces `P.Correct` to the safety and the liveness of `toAiger P`.
By `correct_of_reduced` (`Smv/Reduce`) it suffices that the reduced program is correct, and a path
of it that violates a specification extends to a trace of the circuit of its constraints,
`translate`, that violates a property (`trace_spec`). Only this direction is proved, so the circuit
needs only the constraints that every such trace satisfies; one it leaves out only makes it admit
more traces.

The trace gives every variable the value of its `Atom` (`atomValue`): the bits of the codes of the
path's values, of the next state's values in the next inputs, the faithful tableau run of every
negated LTL specification in the guesses (`Nnf.canonical`), `stop` in the last step of a finite
path, and the gates are computed from these (`Aig.extend`). The proofs read the layout and the
built literals only through `Layout.Valid` and `Layout.Good` (`Smv/Means`). The last section tells
which properties the circuit has (`keeps_of`, …), for the goals on its parts.
-/

namespace MCHammer
namespace Smv

open Aiger Aig

/-! ## Initial values -/

/-- Every value that `a` knows is the value in `s`. -/
def InitValid (s : State) (a : Array (Option Int)) : Prop := ∀ x c, known a x = some c → s x = c

private theorem initPass_valid {s : State} {pins : List (Name × Expr)}
    (hp : ∀ p ∈ pins, s p.1 = p.2.evalAt s) :
    ∀ {a}, InitValid s a → InitValid s (initPass pins a) := by
  unfold initPass
  induction pins with
  | nil => exact id
  | cons p ps ih =>
      intro a ha
      simp only [List.foldl_cons]
      refine ih (fun q m => hp q (List.mem_cons_of_mem _ m)) ?_
      split
      · exact ha
      split
      next c hc =>
        intro x c' hx
        have := hp p List.mem_cons_self
        have := Expr.eval_of_constUnder ha hc
        simp only [known, Array.getElem?_setIfInBounds] at hx
        grind [InitValid, known]
      · exact ha

/-- The initial values hold in every initial state. -/
private theorem initValues_valid {P : Program} {s : State} (h : P.InitialAt s) :
    InitValid s P.initValues := by
  refine initPass_valid (fun p m => ?_) fun x c hx => ?_
  · obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp m
    exact Expr.eval_of_pins (h.1 e he) p hp
  · simp only [known, Array.getElem?_replicate] at hx
    split at hx <;> cases hx

private theorem Layout.resetValue_spec {lay : Layout} {P : Program} {init : Array (Option Int)}
    {s : State} (hi : InitValid s init) {x : Name} {c : Int}
    (h : lay.resetValue P init x = some c) :
    s x = c ∧ lay.hasNext x = true := by
  unfold resetValue Enc.fitting at h
  grind [InitValid]

/-! ## From paths to traces -/

/-- Bit `j` of the code of value `v` of name `x`. -/
def Program.codeBit (P : Program) (x : Name) (v : Int) (j : Nat) : Bool :=
  (v - (P.enc x).lo).toNat.testBit j

/-- `f` one step earlier, false initially. -/
def prevAt (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => f k

/-- The states of `π` with the names without storage set to `0`. -/
def Layout.restrict (lay : Layout) (π : Nat → State) (k : Nat) : State :=
  fun x => if (lay.store x).isSome then π k x else 0

section Values

variable (P : Program) (ρ : Nat → State) (stopAt : Nat → Bool)

open Classical in
/-- Guess `i` of LTL specification `s` at time `k`: the faithful run on `ρ`. -/
noncomputable def guessOf (s i k : Nat) : Bool :=
  match P.negSpecs[s]? with
  | some φ => decide (i < φ.count) && Nnf.canonical (atomsOf ρ) 0 φ i k
  | none => false

open Classical in
/-- The negation of LTL specification `s` holds on `ρ`. -/
noncomputable def holdOf (s : Nat) : Bool :=
  match P.negSpecs[s]? with
  | some φ => decide (φ.Holds (atomsOf ρ) 0)
  | none => false

/-- The value of an atom at time `k` of the trace of `ρ` that stops at the first `k` with
`stopAt k`. -/
noncomputable def atomValue (k : Nat) : Atom → Bool
  | .none => false
  | .cur x j => P.codeBit x (ρ k x) j
  | .next x j => P.codeBit x (ρ (k + 1) x) j
  | .guess s i => guessOf P ρ s i k
  | .stop => stopAt k
  | .first => k == 0
  | .stopped => prevAt stopAt k
  | .prev s i => prevAt (guessOf P ρ s i) k
  | .hold s => prevAt (fun _ => holdOf P ρ s) k

/-- The valuation of the variables at time `k`: the atoms' values, and the gates of `aig`
computed from them. -/
noncomputable def traceVal (lay : Layout) (aig : Aig) (k : Nat) : Nat → Bool :=
  aig.extend fun v => atomValue P ρ stopAt k (lay.atomAt v)

end Values

private theorem Enc.code_spec {enc : Enc} {v : Int} (h : enc.Fits v) :
    (v - enc.lo).toNat < 2 ^ enc.width ∧ enc.lo + ((v - enc.lo).toNat : Int) = v := by
  unfold Enc.Fits at h
  have h0 := Int.toNat_of_nonneg (show 0 ≤ v - enc.lo by omega)
  have hcast : ((2 ^ enc.width : Nat) : Int) = (2 : Int) ^ enc.width := by push_cast; rfl
  omega

namespace Layout

open SVal (stateOf)

variable {P : Program} {lay : Layout} {aig : Aig} {π : Nat → State} {stopAt : Nat → Bool}

/-- The valuation of the trace of `π`. -/
local notation "σ" => traceVal P (lay.restrict π) stopAt lay aig

private theorem restrict_eq (hv : lay.Valid P) {x : Name} (hx : x ∈ P.names) (k : Nat) :
    lay.restrict π k x = π k x := by
  simp [restrict, hv.stored x hx]

private theorem restrict_of_store {x : Name} {st : Store} (hs : lay.store x = some st) (k : Nat) :
    lay.restrict π k x = π k x := by
  simp [restrict, hs]

private theorem holds_restrict (hv : lay.Valid P) {e : Expr} (he : ∀ n ∈ e.names, n ∈ P.names)
    (k j : Nat) :
    e.holds (lay.restrict π k) (lay.restrict π j) = e.holds (π k) (π j) :=
  Expr.holds_congr fun n m => ⟨restrict_eq hv (he n m) k, restrict_eq hv (he n m) j⟩

private theorem eval_isAt (hbase : aig.base = lay.base) {l : Lit} {a : Atom}
    (h : lay.isAt l a = true) (k : Nat) :
    Lit.eval (σ k) l = atomValue P (lay.restrict π) stopAt k a := by
  obtain ⟨h1, h2, h3, h4⟩ := isAt_spec h
  have hb : l / 2 ≤ aig.base := by rw [hbase]; exact h3
  simp only [Lit.eval, Lit.var, Lit.inverted, traceVal, extend_atom _ _ hb, h4, h1, h2, ite_false]
  simp

private theorem cur_state (hv : lay.Valid P) (hbase : aig.base = lay.base) {k : Nat}
    (ht : P.Typed (π k)) :
    stateOf (σ k) lay.cur = lay.restrict π k := by
  funext x
  cases hs : lay.store x with
  | none => simp [stateOf, SVal.eval, cur, restrict, hs]
  | some st =>
      obtain ⟨he, hl, hb, hi⟩ := store_spec hv hs
      have hf := Enc.code_spec (Ty.fits_of_mem hi (ht x))
      simp only [stateOf, SVal.eval, cur, hs, restrict, Option.isSome_some, ite_true]
      rw [bitsVal_eq_of_testBit (n := (π k x - (P.enc x).lo).toNat) (hl ▸ hf.1) fun j hj => by
        rw [eval_isAt hbase (hb j hj)]; simp [atomValue, Program.codeBit, restrict, hs], he]
      exact hf.2

private theorem nxtIn_state (hv : lay.Valid P) (hbase : aig.base = lay.base) {k : Nat}
    (ht : P.Typed (π (k + 1))) {x : Name} {enc : Enc} {c bits : List Lit}
    (hs : lay.store x = some ⟨enc, c, .input bits⟩) :
    stateOf (σ k) lay.nxtIn x = lay.restrict π (k + 1) x := by
  obtain ⟨he, -, -, hi⟩ := store_spec hv hs
  obtain ⟨hl, hb⟩ := store_input hv hs
  have hf := Enc.code_spec (Ty.fits_of_mem hi (ht x))
  simp only [stateOf, SVal.eval, nxtIn, hs, restrict, Option.isSome_some, ite_true]
  rw [bitsVal_eq_of_testBit (n := (π (k + 1) x - (P.enc x).lo).toNat) (hl ▸ hf.1) fun j hj => by
    rw [eval_isAt hbase (hb j hj)]; simp [atomValue, Program.codeBit, restrict, hs]]
  simp only at he
  rw [he]
  exact hf.2

private theorem guess_eval (hv : lay.Valid P) (hbase : aig.base = lay.base) {s : Nat} {φ : Nnf}
    (hs : P.negSpecs[s]? = some φ) (i k : Nat) :
    Lit.eval (σ k) (lay.guess s i) = guessOf P (lay.restrict π) s i k := by
  obtain ⟨g1, g0, -, -, -⟩ := guess_spec hv hs i
  by_cases hi : i < φ.count
  · rw [eval_isAt hbase (g1 hi)]; rfl
  · rw [g0 (by omega), Lit.eval_zero]; simp [guessOf, hs, hi]

private theorem prev_eval (hv : lay.Valid P) (hbase : aig.base = lay.base) {s : Nat} {φ : Nnf}
    (hs : P.negSpecs[s]? = some φ) (i k : Nat) :
    Lit.eval (σ k) (lay.prev s i) = prevAt (guessOf P (lay.restrict π) s i) k := by
  obtain ⟨-, -, p1, p0, -⟩ := guess_spec hv hs i
  by_cases hi : i < φ.count
  · rw [eval_isAt hbase (p1 hi)]; rfl
  · rw [p0 (by omega), Lit.eval_zero]
    cases k
    · rfl
    · simp [prevAt, guessOf, hs, hi]

private theorem faithful {s : Nat} {φ : Nnf} (hs : P.negSpecs[s]? = some φ) (ρ : Nat → State) :
    Nnf.Faithful (atomsOf ρ) (guessOf P ρ s) 0 φ :=
  (Nnf.faithful_canonical φ 0).congr fun i _ hi => by
    funext k; simp [guessOf, hs, show i < φ.count by omega]

private theorem atoms_eq (hv : lay.Valid P) (hbase : aig.base = lay.base) {k : Nat}
    (ht : P.Typed (π k)) :
    (fun e : Expr => e.holdsAt (stateOf (σ k) lay.cur)) = (atomsOf (lay.restrict π) · k) := by
  rw [cur_state hv hbase ht]; rfl

/-- The first justice literal of LTL specification `s` holds throughout when the negation of the
specification holds. -/
private theorem spec_value (hv : lay.Valid P) (hbase : aig.base = lay.base) {s : Nat} {φ : Nnf}
    (hs : P.negSpecs[s]? = some φ) {k : Nat} (ht : P.Typed (π k)) :
    ((Lit.eval (σ k) lay.first && φ.eval (fun e => e.holdsAt (stateOf (σ k) lay.cur))
      (fun i => Lit.eval (σ k) (lay.guess s i)) 0) || Lit.eval (σ k) (lay.hold s)) =
        holdOf P (lay.restrict π) s := by
  have hg : (fun i => Lit.eval (σ k) (lay.guess s i)) = (guessOf P (lay.restrict π) s · k) :=
    funext fun i => guess_eval hv hbase hs i k
  have he := (faithful hs (lay.restrict π)).evalAt_iff k
  simp only [Nnf.evalAt] at he
  rw [atoms_eq hv hbase ht, hg, eval_isAt hbase hv.first,
    eval_isAt hbase (guess_spec hv hs 0).2.2.2.2]
  cases k with
  | zero =>
      simp only [atomValue, prevAt, Bool.or_false, BEq.rfl, Bool.true_and, holdOf, hs]
      exact Bool.eq_iff_iff.mpr (by simp [he])
  | succ k => simp [atomValue, prevAt]

/-! ## The trace of a path -/

variable {b : Built}

/-- The circuit. -/
local notation "C" => lay.circuit P P.initValues b aig

private theorem evalAt_trace (k : Nat) (l : Lit) :
    Lit.evalAt ((C).pack (σ k)) l = Lit.eval (σ k) l :=
  Circuit.evalAt_pack_extend rfl _ l

private theorem mem_latches {latch : Latch} (h : latch ∈ (C).latches) :
    ∃ v, lay.inputs < v ∧ v ≤ lay.base ∧ latch = lay.latchAt P P.initValues b v := by
  simp only [circuit, List.mem_toArray, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨lay.inputs + 1 + i, by omega, by omega, rfl⟩

private theorem latch_value (hbase : aig.base = lay.base) {v : Nat} (hv : v ≤ lay.base) (k : Nat) :
    ((C).pack (σ k)).getLsbD v = atomValue P (lay.restrict π) stopAt k (lay.atomAt v) := by
  rw [Circuit.getLsbD_pack (show v ≤ aig.base + aig.gates.size by omega)]
  exact extend_atom _ _ (by omega)

private theorem trace_comb (hord : aig.ordered = true) (k : Nat) :
    (C).CombinationalAt ((C).pack (σ k)) :=
  Circuit.combinationalAt_pack_extend rfl rfl hord _

private theorem trace_reset (hv : lay.Valid P) (hbase : aig.base = lay.base)
    (hi : InitValid (π 0) P.initValues) :
    (C).IsResetAt ((C).pack (σ 0)) := by
  intro latch hl
  obtain ⟨v, h1, h2, rfl⟩ := mem_latches hl
  simp only [latchAt, Lit.var, show 2 * v / 2 = v by omega]
  rw [latch_value hbase h2, evalAt_trace]
  have hok := hv.latch v h1 h2
  rcases ha : lay.atomAt v with _ | ⟨x, j⟩ | _ | _ | _ | _ | _ | _ | _ <;> rw [ha] at hok <;>
    simp only [latchOk, Bool.false_eq_true] at hok <;>
    simp only [latchReset, atomValue, prevAt, Lit.eval_zero, Lit.eval_one] <;> try rfl
  split
  next c hc =>
    obtain ⟨hx, hn⟩ := resetValue_spec hi hc
    obtain ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ := hasNext_spec hn <;>
      simp [Program.codeBit, restrict_of_store hs, hx]
  · rw [Lit.eval_two_mul (by omega)]
    show _ = aig.extend _ v
    rw [extend_atom _ _ (by omega), ha]
    rfl

section Step

variable (hv : lay.Valid P) (hbase : aig.base = lay.base) {k : Nat}
  (hgood : lay.Good P (traceVal P (lay.restrict π) stopAt lay aig k) b)
  (ht : P.Typed (π k)) (ht' : P.Typed (π (k + 1))) (htr : P.TransAt (π k) (π (k + 1)))
include hv hbase hgood ht ht' htr

/-- A definition built into latches computes the value in the next state. -/
private theorem defn_value {x : Name} {enc : Enc} {c : List Lit} {i : Nat}
    (hs : lay.store x = some ⟨enc, c, .defn i⟩) :
    ∃ r, b.nexts[x]? = some r ∧ Lit.eval (σ k) r.2 = true ∧
      enc.lo + (bitsVal (σ k) r.1 : Int) = π (k + 1) x := by
  obtain ⟨he, -, -, hi⟩ := store_spec hv hs
  obtain ⟨d, hd, hdef, hreads⟩ := store_defn hv hs
  have hx : x < b.nexts.size := hgood.size ▸ lt_of_store hs
  have hok := hgood.nexts x hx
  simp only [NextOk, hs, hd] at hok
  have hdm : d ∈ P.trans := List.mem_of_getElem? hd
  have hval :
      d.defValue (stateOf (σ k) lay.cur) (stateOf (σ k) lay.nxtIn) = some (π (k + 1) x) := by
    rw [cur_state hv hbase ht,
      Expr.defValue_congr_next (t' := lay.restrict π (k + 1)) fun n m => ?_]
    · have hh : d.holds (lay.restrict π k) (lay.restrict π (k + 1)) = true := by
        rw [holds_restrict hv (Program.names_of_expr (by simp [hdm]))]; exact htr.1 d hdm
      rw [(Expr.holds_iff_defValue hdef).mp hh, restrict_of_store hs]
    · obtain ⟨_, _, _, hn⟩ := isInput_spec (hreads n m)
      exact nxtIn_state hv hbase ht' hn
  rw [hval] at hok
  have h2 : Lit.eval (σ k) b.nexts[x].2 = true :=
    hok.1.mpr ⟨_, rfl, by simp only at he; rw [he]; exact Ty.fits_of_mem hi (ht' x)⟩
  have h3 := hok.2.1 h2
  simp only [Option.some.injEq] at h3
  exact ⟨_, Array.getElem?_eq_getElem hx, h2, h3.symm⟩

private theorem nxt_state {x : Name} (hx : lay.hasNext x = true) :
    stateOf (σ k) (lay.nxt b.nexts) x = π (k + 1) x ∧
      (lay.nxt b.nexts x).offset = (P.enc x).lo := by
  rcases hasNext_spec hx with ⟨enc, c, bits, hs⟩ | ⟨enc, c, i, hs⟩
  · have := nxtIn_state (stopAt := stopAt) hv hbase ht' hs
    have he := congrArg Enc.lo (store_spec hv hs).1
    simp only [stateOf, nxt, nxtIn, hs] at this ⊢
    exact ⟨by rw [this, restrict_of_store hs], he⟩
  · obtain ⟨r, hr, -, hval⟩ := defn_value hv hbase hgood ht ht' htr hs
    have he := congrArg Enc.lo (store_spec hv hs).1
    simp only [stateOf, SVal.eval, nxt, hs, Array.getD_eq_getD_getElem?, hr, Option.getD_some]
    exact ⟨hval, he⟩

private theorem trace_step : (C).IsTransitionAt ((C).pack (σ k)) ((C).pack (σ (k + 1))) := by
  intro latch hl
  obtain ⟨v, h1, h2, rfl⟩ := mem_latches hl
  simp only [latchAt, Lit.var, show 2 * v / 2 = v by omega]
  rw [latch_value hbase h2, evalAt_trace]
  have hok := hv.latch v h1 h2
  rcases ha : lay.atomAt v with _ | ⟨x, j⟩ | _ | _ | _ | _ | _ | ⟨s, i⟩ | s <;> rw [ha] at hok <;>
    simp only [latchOk, Bool.false_eq_true] at hok <;>
    simp only [latchNext, atomValue, prevAt, Lit.eval_zero]
  case cur =>
    obtain ⟨hst, hoff⟩ := nxt_state hv hbase hgood ht ht' htr hok
    simp only [stateOf, SVal.eval, hoff] at hst
    rw [eval_getD,
      show bitsVal (σ k) (lay.nxt b.nexts x).bits = (π (k + 1) x - (P.enc x).lo).toNat by omega]
    obtain ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ := hasNext_spec hok <;>
      simp [Program.codeBit, restrict_of_store hs]
  case stopped => rw [eval_isAt hbase hv.stop]; rfl
  case prev =>
    obtain ⟨φ, hs⟩ : ∃ φ, P.negSpecs[s]? = some φ :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Program.negSpecs] using hok)⟩
    rw [guess_eval hv hbase hs]
  case hold =>
    obtain ⟨φ, hs⟩ : ∃ φ, P.negSpecs[s]? = some φ :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Program.negSpecs] using hok)⟩
    obtain ⟨sp, hsp, hval, -⟩ := hgood.spec s φ hs
    rw [List.getD_eq_getElem?_getD, hsp, Option.getD_some, hval, spec_value hv hbase hs ht]
  all_goals rfl

end Step

/-- The constraints hold in the state at time `k` of a path. -/
private theorem hyp_at (hv : lay.Valid P) (hbase : aig.base = lay.base) {k : Nat}
    (hgood : lay.Good P (σ k) b) (ht : P.Typed (π k)) (hinv : ∀ e ∈ P.invar, e.holdsAt (π k) = true)
    (hinit : k = 0 → P.InitialAt (π 0))
    (hnext : stopAt k = false → P.Typed (π (k + 1)) ∧ P.TransAt (π k) (π (k + 1)))
    (hstop : prevAt stopAt k = false) : lay.Hyp P (σ k) b where
  typed x hx := by rw [cur_state hv hbase ht, restrict_eq hv hx]; exact ht x
  invar e he := by
    rw [cur_state hv hbase ht]
    exact (holds_restrict hv (Program.names_of_expr (by simp [he])) k k).trans (hinv e he)
  init hf e he := by
    rw [eval_isAt hbase hv.first] at hf
    have hk : k = 0 := by simpa [atomValue] using hf
    subst hk
    rw [cur_state hv hbase ht]
    exact (holds_restrict hv (Program.names_of_expr (by simp [he])) 0 0).trans ((hinit rfl).1 e he)
  trans hs e he := by
    rw [eval_isAt hbase hv.stop] at hs
    obtain ⟨ht', htr⟩ := hnext hs
    rw [cur_state hv hbase ht]
    unfold Expr.holds
    rw [Expr.eval_congr_next (t' := lay.restrict π (k + 1)) e fun n m => ?_]
    · exact (holds_restrict hv (Program.names_of_expr (by simp [he])) k (k + 1)).trans (htr.1 e he)
    · have hn := hv.next n (by simpa [Program.nextNames] using ⟨e, he, m⟩)
      rw [(nxt_state hv hbase hgood ht ht' htr hn).1]
      obtain ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ := hasNext_spec hn <;> rw [restrict_of_store hs]
  oks hs r hr := by
    rw [eval_isAt hbase hv.stop] at hs
    obtain ⟨ht', htr⟩ := hnext hs
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hr
    simp only [Array.length_toList] at hx
    have hok := hgood.nexts x hx
    simp only [Array.getElem_toList]
    rcases hst : lay.store x with _ | ⟨enc, c, _ | bits | i⟩
    all_goals try (simp only [NextOk, hst] at hok; rw [hok]; rfl)
    obtain ⟨r, hr, h2, -⟩ := defn_value hv hbase hgood ht ht' htr hst
    rw [Array.getElem?_eq_getElem hx, Option.some.injEq] at hr
    rw [hr]; exact h2
  stopped := by rw [eval_isAt hbase hv.stopped]; exact hstop
  step s φ hs := by
    simp only [prev_eval hv hbase hs, guess_eval hv hbase hs]
    rw [cur_state hv hbase ht]
    cases k with
    | zero => exact Nnf.step_false _ _ 0 φ
    | succ k => exact (faithful hs _).step k

/-- A path, which ends at the first `k` with `stopAt k`, extends to a trace of the circuit. -/
private theorem trace_spec (hv : lay.Valid P) (hbase : aig.base = lay.base)
    (hord : aig.ordered = true) (hgood : ∀ σ', aig.Sound σ' → lay.Good P σ' b)
    (hinit : P.InitialAt (π 0))
    (hinv : ∀ k, (∀ j < k, stopAt j = false) → P.InvarAt (π k))
    (htr : ∀ k, (∀ j < k + 1, stopAt j = false) → P.TransAt (π k) (π (k + 1))) :
    (C).system.initial ((C).pack (σ 0)) ∧
      (∀ k, (∀ j < k, stopAt j = false) → (C).system.constraint ((C).pack (σ k))) ∧
      ∀ k, (∀ j < k + 1, stopAt j = false) →
        (C).system.step ((C).pack (σ k)) ((C).pack (σ (k + 1))) := by
  have good := fun k =>
    hgood _ (extend_sound hord (atomValue P (lay.restrict π) stopAt k ∘ lay.atomAt))
  refine ⟨⟨trace_comb hord 0, trace_reset hv hbase (initValues_valid hinit)⟩, fun k hk => ?_,
    fun k hk => ?_⟩
  · refine ⟨trace_comb hord k, fun lit hl => ?_⟩
    rw [evalAt_trace]
    have hyp := hyp_at hv hbase (good k) (hinv k hk).1 (hinv k hk).2.1 (fun h => h ▸ hinit)
      (fun hs => have hk' : ∀ j < k + 1, stopAt j = false := fun j hj =>
          (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hk j) fun e => e ▸ hs
        ⟨(hinv (k + 1) hk').1, htr k hk'⟩)
      (match k, hk with
        | 0, _ => rfl
        | k + 1, hk => hk k (by omega))
    exact (good k).constraints hyp lit (by simpa [circuit] using hl)
  · have hk0 : ∀ j < k, stopAt j = false := fun j hj => hk j (by omega)
    exact trace_step hv hbase (good k) (hinv k hk0).1 (hinv (k + 1) hk).1 (htr k hk)

end Layout

/-! ## The main theorems -/

private theorem map_getElem? {α β γ : Type} {f : α → γ} {g : β → γ} {as : List α} {bs : List β}
    (h : as.map f = bs.map g) {i : Nat} {b : β} (hb : bs[i]? = some b) :
    ∃ a, as[i]? = some a ∧ f a = g b := by
  simpa only [List.getElem?_map, hb, Option.map_some, Option.map_eq_some_iff] using
    congrArg (·[i]?) h

namespace Program

variable (P : Program)

/-- The circuit is that of the layout, gates, and literals built, or the failed one. -/
private theorem translate_cases :
    (∃ (aig : Aig) (b : Built), P.layout.Valid P ∧ aig.base = P.layout.base ∧
      aig.ordered = true ∧ (∀ σ, aig.Sound σ → P.layout.Good P σ b) ∧
      P.translate = P.layout.circuit P P.initValues b aig) ∨ P.translate = failed P := by
  unfold translate
  dsimp only
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    have hv := Layout.valid_spec h.1
    have hb := fun σ => Layout.build_means (σ := σ) hv P.initValues { base := P.layout.base }
    exact .inl ⟨_, _, hv, (hb fun _ => false).1, h.2, fun σ hs => ((hb σ).2 hs).2, rfl⟩
  · exact .inr rfl

/-- The trace of `failed P` that stays in its only state. -/
private theorem failed_trace : (failed P).system.InfiniteTrace fun _ => 0 :=
  ⟨⟨fun _ m => by simp [failed] at m, fun _ m => by simp [failed] at m⟩,
    ⟨fun _ m => by simp [failed] at m, fun _ m => by simp [failed] at m⟩,
    fun _ => ⟨fun _ m => by simp [failed] at m, fun _ m => by simp [failed] at m,
      fun _ m => by simp [failed] at m⟩⟩

/-- The constraints of a program hold on its paths, so its invariant
specifications hold when the circuit of its constraints is safe. -/
private theorem invariantsHold_of_isSafe (h : P.translate.IsSafe) : P.InvariantsHold := by
  intro p mp π n path
  rcases P.translate_cases with ⟨aig, b, hv, hbase, hord, hgood, he⟩ | he
  · rw [he] at h
    have reach : ∀ k, (∀ j < k, decide (n ≤ j) = false) → k ≤ n := fun k hk =>
      Classical.byContradiction fun hn => by simpa using hk n (by omega)
    obtain ⟨h0, hc, hs⟩ :=
      Layout.trace_spec (π := π) (stopAt := fun k => decide (n ≤ k)) hv hbase hord hgood path.1
        (fun k hk => path.2.1 k (reach k hk)) (fun k hk => path.2.2 k (reach (k + 1) hk))
    have safe := h _ n ⟨h0, hc 0 (by simp), fun i hi =>
      ⟨hs i fun j hj => by simp; omega, hc (i + 1) fun j hj => by simp; omega⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mp
    have good := hgood (traceVal P (P.layout.restrict π) (fun k => decide (n ≤ k)) P.layout aig n)
      (extend_sound hord _)
    obtain ⟨l, hl, hlv⟩ := map_getElem? good.bad hi
    have hmem : l ∈ (P.layout.circuit P P.initValues b aig).safetyProperties := by
      have hb : l ∈ b.bad := List.mem_of_getElem? hl
      have : (P.layout.circuit P P.initValues b aig).bad.isEmpty = false := by
        simp only [Layout.circuit, List.isEmpty_toArray, List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem hb
      rw [Circuit.safetyProperties, this, Bool.false_and]
      simpa [Layout.circuit] using hb
    have := safe l hmem
    rw [Layout.evalAt_trace] at this
    rw [this, Layout.cur_state hv hbase (path.2.1 n (Nat.le_refl n)).1] at hlv
    have hr := Layout.holds_restrict (π := π) hv (Program.names_of_expr (e := p) (by simp [mp])) n n
    simp only [Expr.holdsAt] at hlv ⊢
    rw [← hr]
    simpa using hlv.symm
  · rw [he] at h
    have hmem : 1 ∈ (failed P).safetyProperties := by
      have : (failed P).bad.isEmpty = false := by simpa [failed] using List.ne_nil_of_mem mp
      rw [Circuit.safetyProperties, this, Bool.false_and]
      simpa [failed] using ⟨p, mp⟩
    have := h _ 0 ⟨P.failed_trace.1, P.failed_trace.2.1, nofun⟩ 1 hmem
    simp [Lit.evalAt] at this

private theorem ltlHolds_of_isLive (h : P.translate.IsLive) : P.LtlHolds := by
  intro φ mφ π path fair
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp mφ
  have hns : P.negSpecs[s]? = some (φ.toNnf true) := by simp [negSpecs, hs]
  rcases P.translate_cases with ⟨aig, b, hv, hbase, hord, hgood, he⟩ | he
  · rw [he] at h
    obtain ⟨h0, hc, hst⟩ :=
      Layout.trace_spec (π := π) (stopAt := fun _ => false) hv hbase hord hgood path.1
        (fun k _ => path.2.1 k) (fun k _ => path.2.2 k)
    let ρ := P.layout.restrict π
    let C := P.layout.circuit P P.initValues b aig
    have tr :
        C.system.InfiniteTrace fun k => C.pack (traceVal P ρ (fun _ => false) P.layout aig k) :=
      ⟨h0, hc 0 (by simp), fun i => ⟨hst i (by simp), hc (i + 1) (by simp)⟩⟩
    have good := fun k => hgood (traceVal P ρ (fun _ => false) P.layout aig k) (extend_sound hord _)
    have ht := fun k => (path.2.1 k).1
    obtain ⟨sp, hsp, -, hacc0⟩ := (good 0).spec s _ hns
    refine h.not_infOften tr (row := (sp.1 :: sp.2).toArray) (by
        simp only [Layout.circuit, List.toList_toArray]
        exact List.mem_map.mpr ⟨sp, List.mem_of_getElem? hsp, rfl⟩)
      fun lit hlit k => ?_
    simp only [Layout.circuit, List.mem_append, List.mem_cons] at hlit
    rcases hlit with hf | rfl | ha
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (by simpa using hf)
      obtain ⟨e, he, -⟩ := map_getElem? (good 0).fairness.symm hi
      obtain ⟨j, hkj, hj⟩ := fair e (List.mem_of_getElem? he) k
      refine ⟨j, hkj, ?_⟩
      obtain ⟨e', he', hlv⟩ := map_getElem? (good j).fairness.symm hi
      cases he.symm.trans he'
      rw [Layout.evalAt_trace, ← hlv, Layout.cur_state hv hbase (ht j)]
      exact (Layout.holds_restrict hv
        (Program.names_of_expr (by simp [List.mem_of_getElem? he])) j j).trans hj
    · refine ⟨k, Nat.le_refl k, ?_⟩
      rw [Layout.evalAt_trace]
      obtain ⟨sp', hsp', hval, -⟩ := (good k).spec s _ hns
      rw [hsp, Option.some.injEq] at hsp'
      subst hsp'
      rw [hval, Layout.spec_value hv hbase hns (ht k)]
      simp only [holdOf, hns, decide_eq_true_eq]
      rw [Ltl.holds_toNnf_true]
      exact fun h' => hn ((Ltl.holds_congr φ
        (fun k n m => Layout.restrict_eq hv (Program.names_of_ltl mφ n m) k) 0).mp h')
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
      have hacc := ((Nnf.accepting_iff 0 _).mp (Layout.faithful hns ρ).accepting)
      obtain ⟨f, hf, -⟩ := map_getElem? hacc0.symm hi
      obtain ⟨j, hkj, hj⟩ := hacc f (List.mem_of_getElem? hf) k
      refine ⟨j, hkj, ?_⟩
      rw [Layout.evalAt_trace]
      obtain ⟨sp', hsp', -, hacc'⟩ := (good j).spec s _ hns
      rw [hsp, Option.some.injEq] at hsp'
      subst hsp'
      obtain ⟨f', hf', hlv⟩ := map_getElem? hacc'.symm hi
      cases hf.symm.trans hf'
      rw [← hlv]
      have hg : (fun i => Lit.eval (traceVal P ρ (fun _ => false) P.layout aig j)
          (P.layout.guess s i)) = (guessOf P ρ s · j) :=
        funext fun i => Layout.guess_eval hv hbase hns i j
      rw [hg, Layout.atoms_eq hv hbase (ht j)]
      exact hj
  · rw [he] at h
    refine h.not_infOften P.failed_trace (row := #[1]) (by simp [failed]; exact ⟨φ, mφ⟩)
      fun lit hlit k => ⟨k, Nat.le_refl k, ?_⟩
    simp [failed] at hlit
    subst hlit
    simp [Lit.evalAt]

/-- A program is correct when its circuit is safe and live. -/
theorem correct_of_isSafe_and_isLive (h : (toAiger P).IsSafe ∧ (toAiger P).IsLive) : P.Correct :=
  correct_of_reduced ⟨P.reduced.invariantsHold_of_isSafe h.1, P.reduced.ltlHolds_of_isLive h.2⟩

/-! ## The properties of the circuit -/

private theorem isEmpty_eq_of_length {α β : Type} {a : Array α} {l : List β}
    (h : a.toList.length = l.length) :
    a.isEmpty = l.isEmpty := by
  grind [Array.isEmpty_toList, List.isEmpty_iff_length_eq_zero]

/-- The circuit has one bad literal per invariant specification and one justice property per LTL
specification. -/
private theorem length_bad_justice :
    P.translate.bad.toList.length = P.invarSpecs.length ∧
      P.translate.justice.toList.length = P.ltlSpecs.length := by
  rcases P.translate_cases with ⟨aig, b, -, -, hord, hgood, he⟩ | he
  · have good := hgood _ (extend_sound hord fun _ => false)
    have hb := congrArg List.length good.bad
    simp only [List.length_map] at hb
    rw [he]
    simp [Layout.circuit, hb, good.specs, negSpecs]
  · rw [he]; simp [failed]

/-- The circuit has a bad literal exactly when the program has an invariant specification. -/
private theorem bad_isEmpty : (toAiger P).bad.isEmpty = P.invarSpecs.isEmpty := by
  have h := P.reduced.length_bad_justice.1
  rw [specs_reduced.1] at h
  rw [toAiger]
  exact isEmpty_eq_of_length h

/-- The circuit has a justice property exactly when the program has an LTL specification. -/
theorem justice_isEmpty : (toAiger P).justice.isEmpty = P.ltlSpecs.isEmpty := by
  have h := P.reduced.length_bad_justice.2
  rw [specs_reduced.2] at h
  rw [toAiger]
  exact isEmpty_eq_of_length h

/-- The circuit has a safety property exactly when the program has an invariant specification. -/
theorem safetyProperties_isEmpty :
    (toAiger P).safetyProperties.isEmpty = P.invarSpecs.isEmpty := by
  unfold Circuit.safetyProperties
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    have : (toAiger P).outputs = #[] := by
      rcases P.reduced.translate_cases with ⟨_, _, -, -, -, -, he⟩ | he <;> rw [toAiger, he] <;> rfl
    rw [← bad_isEmpty, h.1, this]; rfl
  next => exact bad_isEmpty P

/-- The circuit keeps its safety properties in its safety part (`Circuit.isSafe_of_safetyPart`)
when the program does. -/
theorem keeps_of (h : P.invarSpecs.isEmpty = false ∨ P.ltlSpecs.isEmpty = true) :
    (toAiger P).bad.isEmpty = false ∨ (toAiger P).justice.isEmpty = true := by
  rw [bad_isEmpty, justice_isEmpty]; exact h

end Program

end Smv
end MCHammer