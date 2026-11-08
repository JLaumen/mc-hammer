module

public import MCHammer.Smv.Translate

@[expose] public section

/-!
# The meaning of the circuit's literals

`Layout.valid_spec` turns the check of the layout into what it says (`Layout.Valid`): every
literal of the layout is the variable of its `Atom`. `Layout.build_means` gives the meaning of the
literals that `Layout.build` returns (`Layout.Good`) in every valuation sound for the gates, from
the meaning lemmas of their builders: `domLit_means` for the domains of types, `Nnf.tableau_means`
(`Smv/Tableau`) for the tableaux of LTL specifications, and those of `Smv/Bits` for expressions.
-/

namespace MCHammer
namespace Smv

open Aiger Aig

/-! ## Storage of types -/

private theorem natWidth_spec (n : Nat) : n < 2 ^ natWidth n := by
  have := bitsVal_lt (fun _ => false) (natBits n)
  rwa [bitsVal_natBits] at this

/-- Every value of a type other than `integer` has a code in its storage. -/
theorem Ty.fits_of_mem {t : Ty} {v : Int} (hi : t ≠ .integer) (h : t.mem v = true) :
    t.enc.Fits v := by
  have hb := Ty.bounds_of_mem hi h
  have hw := natWidth_spec (t.bounds.2 - t.bounds.1).toNat
  have hcast : ((2 ^ natWidth (t.bounds.2 - t.bounds.1).toNat : Nat) : Int) =
      (2 : Int) ^ natWidth (t.bounds.2 - t.bounds.1).toNat := by push_cast; rfl
  simp only [Enc.Fits, Ty.enc]
  omega

/-! ## Domains -/

section Domains

variable {σ : Nat → Bool}

private theorem rangeLit_means (lo hi : Int) (code : List Lit) :
    Means σ (rangeLit lo hi code) fun r =>
      Lit.eval σ r = decide (lo + (bitsVal σ code : Int) ≤ hi) := by
  have hlt := bitsVal_lt σ code
  have hcast : ((2 ^ code.length : Nat) : Int) = (2 : Int) ^ code.length := by push_cast; rfl
  unfold rangeLit
  split
  · exact .pure (by rw [Lit.eval_zero, eq_comm, decide_eq_false_iff_not]; omega)
  split
  · exact .pure (by rw [Lit.eval_one, eq_comm, decide_eq_true_eq]; omega)
  · exact (ltBits_means _ _).imp fun _ h => by rw [h, bitsVal_natBits, decide_eq_decide]; omega

private theorem memLit_means (lo : Int) (code : List Lit) : ∀ values : List Int,
    Means σ (memLit lo code values) fun r => Lit.eval σ r = values.contains (lo + bitsVal σ code)
  | [] => .pure (by simp)
  | v :: values => by
      unfold memLit
      refine .bind (memLit_means lo code values) fun _ => ?_
      dsimp only
      split
      next hv =>
        have := Int.toNat_of_nonneg (show 0 ≤ v - lo by omega)
        refine .bind (eqBits_means _ _) fun _ => mkOr_means.imp fun _ h he hr => ?_
        rw [h, he, hr, bitsVal_natBits, List.contains_cons]
        congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
        omega
      · refine .bind (.pure rfl) fun _ => mkOr_means.imp fun _ h he hr => ?_
        rw [h, ← he, hr, List.contains_cons, Lit.eval_zero]
        congr 1
        rw [eq_comm, beq_eq_false_iff_ne]
        omega

/-- The domain literal of a type says that the code is the code of a value. -/
private theorem domLit_means (t : Ty) (code : List Lit) : Means σ (domLit t code) fun r =>
    Lit.eval σ r = t.mem (t.enc.lo + bitsVal σ code) := by
  unfold domLit
  split
  next values =>
    split
    next hc =>
      refine (rangeLit_means _ _ code).imp fun _ h => ?_
      rw [h, Bool.eq_iff_iff]
      simp only [Ty.mem, Ty.enc, Ty.bounds, hc, ite_true, decide_eq_true_iff,
        List.contains_iff_mem, mem_of_contiguous hc]
      omega
    next hc =>
      refine (memLit_means _ code values).imp fun _ h => ?_
      simp only [h, Ty.mem, Ty.enc, Ty.bounds, hc, ite_false, Bool.false_eq_true]
  next => exact .pure (by simp [Ty.mem])
  next hne hni =>
    refine (rangeLit_means _ _ code).imp fun _ h => ?_
    rw [h, Bool.eq_iff_iff, decide_eq_true_eq]
    cases t with
    | enum => exact absurd rfl (hne _)
    | integer => exact absurd rfl hni
    | bool => simp only [Ty.mem, Ty.enc, Ty.bounds]; simp; omega
    | range lo hi =>
        simp only [Ty.mem, Bool.and_eq_true, decide_eq_true_eq]
        simp only [Ty.enc, Ty.bounds]; omega

end Domains

/-! ## The check of the layout -/

namespace Layout

variable {lay : Layout} {P : Program}

/-- What `Layout.valid` checks. -/
structure Valid (lay : Layout) (P : Program) : Prop where
  inputs : lay.inputs < lay.atoms.size
  stored : ∀ x ∈ P.names, (lay.store x).isSome = true
  next : ∀ x ∈ P.nextNames, lay.hasNext x = true
  store : ∀ x st, lay.store x = some st → lay.storeOk P x st = true
  spec : ∀ s φ, P.negSpecs[s]? = some φ → lay.specOk s φ.count = true
  first : lay.isAt lay.first .first = true
  stop : lay.isAt lay.stop .stop = true
  stopped : lay.isAt lay.stopped .stopped = true
  latch : ∀ v, lay.inputs < v → v ≤ lay.base → lay.latchOk P (lay.atomAt v) = true

theorem lt_of_store {x : Name} {st : Store} (h : lay.store x = some st) : x < lay.stores.size :=
  (Array.getElem?_eq_some_iff.mp (Option.join_eq_some_iff.mp h)).1

theorem valid_spec (h : lay.valid P = true) : lay.Valid P := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hs⟩, hn⟩, hst⟩, hsp⟩, hf⟩, hstop⟩, hstopped⟩, hl⟩ := h
  refine ⟨hi, hs, hn, fun x st h => ?_, fun s φ h => ?_, hf, hstop, hstopped, fun v h1 h2 => ?_⟩
  · simpa [h] using hst x (lt_of_store h)
  · exact hsp (φ, s) (List.mem_zipIdx_iff_getElem?.mpr h)
  · have := hl (v - lay.inputs - 1) (by unfold base at h2 ⊢; omega)
    rwa [show lay.inputs + 1 + (v - lay.inputs - 1) = v by omega] at this

theorem isAt_spec {l : Lit} {a : Atom} (h : lay.isAt l a = true) :
    l % 2 = 0 ∧ l / 2 ≠ 0 ∧ l / 2 ≤ lay.base ∧ lay.atomAt (l / 2) = a := by
  simp only [isAt, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, Nat.le_sub_one_of_lt (Array.getElem?_eq_some_iff.mp h3).1, by simp [atomAt, h3]⟩

private theorem bitsAt_spec {bits : List Lit} {atom : Nat → Atom}
    (h : lay.bitsAt bits atom = true) :
    ∀ j (hj : j < bits.length), lay.isAt bits[j] (atom j) = true := fun j hj =>
  List.all_eq_true.mp h (bits[j], j)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))

theorem store_spec (hv : lay.Valid P) {x : Name} {st : Store} (h : lay.store x = some st) :
    st.enc = P.enc x ∧ st.cur.length = (P.enc x).width ∧
      (∀ j (hj : j < st.cur.length), lay.isAt st.cur[j] (.cur x j) = true) ∧
        P.typeOf x ≠ .integer := by
  have := hv.store x st h
  simp only [storeOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
  obtain ⟨⟨⟨⟨he, hl⟩, hb⟩, hi⟩, -⟩ := this
  exact ⟨he, by rw [hl, he]; rfl, bitsAt_spec hb, hi⟩

theorem store_input (hv : lay.Valid P) {x : Name} {enc : Enc} {cur bits : List Lit}
    (h : lay.store x = some ⟨enc, cur, .input bits⟩) :
    bits.length = (P.enc x).width ∧
      ∀ j (hj : j < bits.length), lay.isAt bits[j] (.next x j) = true := by
  have := hv.store x _ h
  simp only [storeOk, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨he, -⟩, -⟩, -⟩, hl, hb⟩ := this
  exact ⟨by rw [hl, he]; rfl, bitsAt_spec hb⟩

theorem store_defn (hv : lay.Valid P) {x : Name} {enc : Enc} {cur : List Lit} {i : Nat}
    (h : lay.store x = some ⟨enc, cur, .defn i⟩) :
    ∃ d, P.trans[i]? = some d ∧ d.defines x = true ∧
      ∀ y ∈ d.defReads, lay.isInput y = true := by
  have := hv.store x _ h
  simp only [storeOk, Bool.and_eq_true] at this
  obtain ⟨-, hn⟩ := this
  cases hd : P.trans[i]? with
  | none => simp [hd] at hn
  | some d =>
      simp only [hd, Bool.and_eq_true] at hn
      rw [(Agrees.reads (and_absorbs lay.isInput) d (Agrees.start true)).1, foldl_and_all,
        Bool.true_and, List.all_eq_true] at hn
      exact ⟨d, rfl, hn⟩

theorem isInput_spec {y : Name} (h : lay.isInput y = true) :
    ∃ enc cur bits, lay.store y = some ⟨enc, cur, .input bits⟩ := by
  unfold isInput at h
  split at h <;> simp_all

theorem hasNext_spec {x : Name} (h : lay.hasNext x = true) :
    (∃ enc cur bits, lay.store x = some ⟨enc, cur, .input bits⟩) ∨
      ∃ enc cur i, lay.store x = some ⟨enc, cur, .defn i⟩ := by
  unfold hasNext at h
  rcases e : lay.store x with _ | ⟨enc, cur, _ | bits | i⟩ <;> simp_all

theorem guess_spec (hv : lay.Valid P) {s : Nat} {φ : Nnf} (hs : P.negSpecs[s]? = some φ)
    (i : Nat) :
    (i < φ.count → lay.isAt (lay.guess s i) (.guess s i) = true) ∧
      (φ.count ≤ i → lay.guess s i = 0) ∧
      (i < φ.count → lay.isAt (lay.prev s i) (.prev s i) = true) ∧
      (φ.count ≤ i → lay.prev s i = 0) ∧ lay.isAt (lay.hold s) (.hold s) = true := by
  have := hv.spec s φ hs
  simp only [specOk, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨hg, hgb⟩, hp⟩, hpb⟩, hh⟩ := this
  have key : ∀ (a : Array (Array Lit)) (atom : Nat → Atom), (a.getD s #[]).size = φ.count →
      lay.bitsAt (a.getD s #[]).toList atom = true →
      (i < φ.count → lay.isAt (((a[s]?).bind (·[i]?)).getD 0) (atom i) = true) ∧
        (φ.count ≤ i → ((a[s]?).bind (·[i]?)).getD 0 = 0) := by
    intro a atom
    have e : (a[s]?).bind (·[i]?) = (a.getD s #[])[i]? := by
      cases h : a[s]? <;> simp [Array.getD_eq_getD_getElem?, h]
    rw [e]
    generalize a.getD s #[] = arr
    intro hsz hb
    refine ⟨fun hi => ?_, fun hi => by
      rw [Array.getElem?_eq_none (show arr.size ≤ i by omega)]; rfl⟩
    rw [Array.getElem?_eq_getElem (show i < arr.size by omega), Option.getD_some]
    have := bitsAt_spec hb i (by simp; omega)
    simp only [Array.getElem_toList] at this
    exact this
  exact ⟨(key _ _ hg hgb).1, (key _ _ hg hgb).2, (key _ _ hp hpb).1, (key _ _ hp hpb).2, hh⟩

end Layout

/-! ## The meaning of the circuit's literals -/

namespace Layout

variable (lay : Layout) (P : Program)

open SVal (stateOf)

/-- The meaning of the code of the next value of `x` (`Layout.nextCode`). -/
def NextOk (σ : Nat → Bool) (x : Name) (r : List Lit × Lit) : Prop :=
  match lay.store x with
  | some ⟨enc, _, .defn i⟩ => match P.trans[i]? with
    | some d => enc.Encodes σ (d.defValue (stateOf σ lay.cur) (stateOf σ lay.nxtIn)) r
    | none => r = ([], 1)
  | _ => r = ([], 1)

/-- What the constraints of the circuit with literals `b` say about valuation `σ`. -/
structure Hyp (σ : Nat → Bool) (b : Built) : Prop where
  typed : ∀ x ∈ P.names, (P.typeOf x).mem (stateOf σ lay.cur x) = true
  invar : ∀ e ∈ P.invar, e.holdsAt (stateOf σ lay.cur) = true
  init : Lit.eval σ lay.first = true → ∀ e ∈ P.init, e.holdsAt (stateOf σ lay.cur) = true
  trans : Lit.eval σ lay.stop = false →
    ∀ e ∈ P.trans, e.holds (stateOf σ lay.cur) (stateOf σ (lay.nxt b.nexts)) = true
  oks : Lit.eval σ lay.stop = false → ∀ r ∈ b.nexts.toList, Lit.eval σ r.2 = true
  stopped : Lit.eval σ lay.stopped = false
  step : ∀ s φ, P.negSpecs[s]? = some φ → Nnf.Step (fun i => Lit.eval σ (lay.prev s i))
    (fun e => e.holdsAt (stateOf σ lay.cur)) (fun i => Lit.eval σ (lay.guess s i)) 0 φ

/-- The meaning of the literals `b` of the circuit in a valuation `σ` sound for its gates. -/
structure Good (σ : Nat → Bool) (b : Built) : Prop where
  size : b.nexts.size = lay.stores.size
  nexts : ∀ x (h : x < b.nexts.size), lay.NextOk P σ x b.nexts[x]
  constraints : lay.Hyp P σ b → ∀ c ∈ b.constraints, Lit.eval σ c = true
  bad : b.bad.map (Lit.eval σ) = P.invarSpecs.map fun p => !p.holdsAt (stateOf σ lay.cur)
  fairness : b.fairness.map (Lit.eval σ) = P.fairness.map (·.holdsAt (stateOf σ lay.cur))
  specs : b.specs.length = P.negSpecs.length
  spec : ∀ s φ, P.negSpecs[s]? = some φ → ∃ sp, b.specs[s]? = some sp ∧
    Lit.eval σ sp.1 = ((Lit.eval σ lay.first &&
      φ.eval (fun e => e.holdsAt (stateOf σ lay.cur)) (fun i => Lit.eval σ (lay.guess s i)) 0) ||
        Lit.eval σ (lay.hold s)) ∧
    sp.2.map (Lit.eval σ) = (Nnf.acceptFns 0 φ).map
      fun f => f (fun e => e.holdsAt (stateOf σ lay.cur)) (fun i => Lit.eval σ (lay.guess s i))

variable {lay P} {σ : Nat → Bool}

private theorem nextCode_means (hv : lay.Valid P) (x : Name) :
    Means σ (lay.nextCode P x) (lay.NextOk P σ x) := by
  unfold nextCode NextOk
  rcases hs : lay.store x with _ | ⟨enc, c, _ | bits | i⟩ <;> try exact .pure rfl
  obtain ⟨d, hd, hdef, -⟩ := store_defn hv hs
  simp only [hd]
  exact Expr.mkSplitCode_means enc lay.cur lay.nxtIn _ d hdef

private theorem cur_offset (hv : lay.Valid P) {x : Name} (hx : x ∈ P.names) :
    (lay.cur x).offset = (P.enc x).lo := by
  obtain ⟨st, hs⟩ := Option.isSome_iff_exists.mp (hv.stored x hx)
  simp only [cur, hs, (store_spec hv hs).1]

private theorem mem_transRest {e : Expr} (h : e ∈ lay.transRest P) : e ∈ P.trans := by
  simp only [transRest, List.mem_map, List.mem_filter] at h
  obtain ⟨p, ⟨m, -⟩, rfl⟩ := h
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m)

theorem build_means (hv : lay.Valid P) (init : Array (Option Int)) :
    Means σ (lay.build P init) (lay.Good P σ) := by
  unfold build
  dsimp only
  refine .bind (mapM_means (fun x => nextCode_means hv x) _) fun rs => ?_
  refine .bind (mapM_means (P := fun x r => Lit.eval σ r =
    (P.typeOf x).mem ((P.typeOf x).enc.lo + bitsVal σ (lay.cur x).bits))
    (fun x => domLit_means _ _) _) fun domain => ?_
  refine .bind (mapM_means (P := fun e r => Lit.eval σ r = e.holdsAt (stateOf σ lay.cur))
    (fun e => Expr.mkLit_means _ _ e) _) fun invar => ?_
  refine .bind (mapM_means
    (P := fun e r => Lit.eval σ r = (!Lit.eval σ lay.first || e.holdsAt (stateOf σ lay.cur)))
    (fun e => .bind (Expr.mkLit_means _ _ e) fun _ =>
      mkOr_means.imp fun _ h he => by rw [h, eval_neg, he]) _) fun inits => ?_
  refine .bind (mapM_means (P := fun e r => Lit.eval σ r =
    (Lit.eval σ lay.stop || e.holds (stateOf σ lay.cur) (stateOf σ (lay.nxt rs.toArray))))
    (fun e => .bind (Expr.mkLit_means _ _ e) fun _ => mkOr_means.imp fun _ h he => by rw [h, he]) _)
    fun trans => ?_
  refine .bind (mapM_means (P := fun r o => Lit.eval σ o = (Lit.eval σ lay.stop || Lit.eval σ r.2))
    (fun _ => mkOr_means) _) fun oks => ?_
  refine .bind (mapM_means (P := fun p r => Lit.eval σ r = !p.holdsAt (stateOf σ lay.cur))
    (fun p => .bind (Expr.mkLit_means _ _ p) fun _ => .pure fun h => by rw [eval_neg, h]) _)
    fun bad => ?_
  refine .bind (mapM_means (P := fun e r => Lit.eval σ r = e.holdsAt (stateOf σ lay.cur))
    (fun e => Expr.mkLit_means _ _ e) _) fun fairness => ?_
  refine .bind (mapM_means (P := fun (p : Nnf × Nat) (sp : Lit × List Lit × List Lit) =>
    Lit.eval σ sp.1 = ((Lit.eval σ lay.first &&
      p.1.eval (fun e => e.holdsAt (stateOf σ lay.cur)) (fun i => Lit.eval σ (lay.guess p.2 i))
        0) ||
        Lit.eval σ (lay.hold p.2)) ∧
    (Nnf.Step (fun i => Lit.eval σ (lay.prev p.2 i)) (fun e => e.holdsAt (stateOf σ lay.cur))
      (fun i => Lit.eval σ (lay.guess p.2 i)) 0 p.1 → ∀ c ∈ sp.2.1, Lit.eval σ c = true) ∧
    sp.2.2.map (Lit.eval σ) = (Nnf.acceptFns 0 p.1).map
      fun f => f (fun e => e.holdsAt (stateOf σ lay.cur)) (fun i => Lit.eval σ (lay.guess p.2 i)))
    (fun p => .bind (Nnf.tableau_means (Expr.mkLit_means lay.cur lay.cur) _ _ 0 p.1)
      fun ⟨v, cs, as⟩ => .bind mkAnd_means fun _ => .bind mkOr_means fun _ =>
        .pure fun hg ha ht => ⟨by rw [hg, ha, ht.1], ht.2.1, ht.2.2⟩) _)
    fun specs => .pure fun hspecs hfair hbad hoks htrans hinits hinvar hdomain hrs => ?_
  have hlen := hrs.length
  simp only [List.length_range] at hlen
  refine ⟨by simp [hlen], fun x hx => ?_, fun hyp c hc => ?_, hbad.map_eq fun _ _ h => h,
    hfair.map_eq fun _ _ h => h, by simp [hspecs.length], fun s φ hs => ?_⟩
  · obtain ⟨r, hr, h⟩ := hrs.getElem? (i := x) (a := x)
      (List.getElem?_range (by simp only [List.size_toArray] at hx; omega))
    simp only [List.getElem_toArray]
    rw [List.getElem?_eq_getElem (by simpa using hx), Option.some.injEq] at hr
    rw [hr]; exact h
  · obtain ⟨hc, -⟩ := List.mem_filter.mp hc
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, or_assoc] at hc
    rcases hc with hc | hc | hc | hc | hc | rfl | ⟨sp, msp, hc⟩
    · obtain ⟨x, hx, h⟩ := hdomain.exists_of_mem hc
      have := hyp.typed x hx
      rw [show stateOf σ lay.cur x = (lay.cur x).offset + bitsVal σ (lay.cur x).bits from rfl,
        cur_offset hv hx] at this
      rw [h]; exact this
    · obtain ⟨e, he, h⟩ := hinvar.exists_of_mem hc
      rw [h]; exact hyp.invar e he
    · obtain ⟨e, he, h⟩ := hinits.exists_of_mem hc
      rw [h]
      cases hf : Lit.eval σ lay.first
      · rfl
      · rw [hyp.init hf e (List.mem_filter.mp he).1]; rfl
    · obtain ⟨e, he, h⟩ := htrans.exists_of_mem hc
      rw [h]
      cases hs : Lit.eval σ lay.stop
      · rw [hyp.trans hs e (mem_transRest he)]; rfl
      · rfl
    · obtain ⟨r, hr, h⟩ := hoks.exists_of_mem hc
      rw [h]
      cases hs : Lit.eval σ lay.stop
      · rw [hyp.oks hs r hr]; rfl
      · rfl
    · rw [eval_neg, hyp.stopped]; rfl
    · obtain ⟨p, hp, h⟩ := hspecs.exists_of_mem msp
      exact h.2.1 (hyp.step p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp)) c hc
  · obtain ⟨sp, hsp, h⟩ :=
      hspecs.getElem? (i := s) (a := (φ, s)) (by simp [List.getElem?_zipIdx, hs])
    exact ⟨(sp.1, sp.2.2), by simp [hsp], h.1, h.2.2⟩

end Layout

end Smv
end MCHammer
