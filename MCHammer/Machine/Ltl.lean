module

public import MCHammer.Machine.Circuit
public import MCHammer.Machine.Transfer
public import MCHammer.Smv.Bits
public import MCHammer.Smv.Tableau

@[expose] public section

/-!
# LTL properties of Lean machines

`Machine.satisfies_of_isLive` proves `(Machine.mk init next).Satisfies φ` from the liveness of a
circuit. The atoms of `φ`, numbered left to right (`Ltl.toSmv`), are bits of the reflected netlist
`N` (`Netlist.atoms`), so that `φ` becomes an SMV formula over variables, one per atom
(`Ltl.holds_toSmv`). `Netlist.toLiveCircuit N ψ` adds to the netlist's circuit the tableau of
`ψ = (¬ φ)` in negation normal form, as `Smv/Translate` does for a program: a guess input and a
latch of its previous value per temporal node, a latch `first` of the first cycle, the constraints
that the previous guesses come true and that `ψ` holds in the first cycle, and one justice group of
the until nodes' acceptance literals and `¬ first`. `Netlist.not_holds_of_isLive`: on a run of
the netlist with the canonical guesses (`Nnf.faithful_canonical`), a run on which `ψ` holds would be
a trace of the circuit meeting the justice group infinitely often.
-/

namespace MCHammer.Machine

open Aiger Aig Smv

variable {σ ι : Type}

namespace Ltl

/-- The number of atoms. -/
def size : Ltl σ ι → Nat
  | atom _ => 1
  | not a | next a | eventually a | always a => a.size
  | and l r | or l r | implies l r | iff l r | «until» l r | release l r => l.size + r.size

/-- The SMV formula whose atom `j`, counting from `n` left to right, is variable `n + j`. -/
def toSmv : Nat → Ltl σ ι → Smv.Ltl
  | n, atom _ => .atom (.var n)
  | n, not a => .not (a.toSmv n)
  | n, and l r => .and (l.toSmv n) (r.toSmv (n + l.size))
  | n, or l r => .or (l.toSmv n) (r.toSmv (n + l.size))
  | n, implies l r => .implies (l.toSmv n) (r.toSmv (n + l.size))
  | n, iff l r => .iff (l.toSmv n) (r.toSmv (n + l.size))
  | n, next a => .next (a.toSmv n)
  | n, eventually a => .eventually (a.toSmv n)
  | n, always a => .always (a.toSmv n)
  | n, «until» l r => .until (l.toSmv n) (r.toSmv (n + l.size))
  | n, release l r => .release (l.toSmv n) (r.toSmv (n + l.size))

/-- Atom `j`, counting from `n` left to right, is decided by `b (n + j)` where `V` holds. -/
def Reflects (V : σ → ι → Prop) (b : Nat → σ → ι → Bool) : Nat → Ltl σ ι → Prop
  | n, atom p => ∀ s i, V s i → (b n s i = true ↔ p s i)
  | n, not a | n, next a | n, eventually a | n, always a => a.Reflects V b n
  | n, and l r | n, or l r | n, implies l r | n, iff l r | n, «until» l r | n, release l r =>
      l.Reflects V b n ∧ r.Reflects V b (n + l.size)

/-- On the states whose variable `j` is the value of `b j`, `toSmv` holds when the formula does,
on a run where `V` holds. -/
theorem holds_toSmv {V : σ → ι → Prop} {b : Nat → σ → ι → Bool} {s : Nat → σ} {i : Nat → ι}
    (hV : ∀ k, V (s k) (i k)) :
    ∀ {φ : Ltl σ ι} {n : Nat}, φ.Reflects V b n →
      ∀ k, ((φ.toSmv n).Holds (fun k j => ofBool (b j (s k) (i k))) k ↔ φ.Holds s i k)
  | atom _, n, h, k => by
      refine Iff.trans ?_ (h _ _ (hV k))
      simp only [toSmv, Smv.Ltl.Holds, Expr.holdsAt, Expr.holds, Expr.eval]
      cases b n (s k) (i k) <;> decide
  | not a, _, h, k => not_congr (holds_toSmv hV (φ := a) h k)
  | and _ _, _, h, k => and_congr (holds_toSmv hV h.1 k) (holds_toSmv hV h.2 k)
  | or _ _, _, h, k => or_congr (holds_toSmv hV h.1 k) (holds_toSmv hV h.2 k)
  | implies _ _, _, h, k => imp_congr (holds_toSmv hV h.1 k) (holds_toSmv hV h.2 k)
  | iff _ _, _, h, k => iff_congr (holds_toSmv hV h.1 k) (holds_toSmv hV h.2 k)
  | next a, _, h, k => holds_toSmv hV (φ := a) h (k + 1)
  | eventually a, _, h, _ => exists_congr fun j => and_congr_right fun _ =>
      holds_toSmv hV (φ := a) h j
  | always a, _, h, _ => forall_congr' fun j => imp_congr_right fun _ =>
      holds_toSmv hV (φ := a) h j
  | «until» _ _, _, h, _ => exists_congr fun j => and_congr_right fun _ =>
      and_congr (holds_toSmv hV h.2 j) (forall_congr' fun m => imp_congr_right fun _ =>
        imp_congr_right fun _ => holds_toSmv hV h.1 m)
  | release _ _, _, h, _ => forall_congr' fun j => imp_congr_right fun _ =>
      or_congr (holds_toSmv hV h.2 j) (exists_congr fun m => and_congr_right fun _ =>
        and_congr_right fun _ => holds_toSmv hV h.1 m)

end Ltl

namespace Netlist

variable {nS nI : Nat}

/-- The value of atom `j` in state `s` with input `i`. -/
noncomputable def atomAt (N : Netlist nS nI) (s : BitVec nS) (i : BitVec nI) (j : Nat) : Bool :=
  (N.atoms.getD j (.bconst false)).eval s i

/-- The SMV state of the atoms: variable `j` is `1` when atom `j` holds. -/
noncomputable def atomState (N : Netlist nS nI) (s : BitVec nS) (i : BitVec nI) : State :=
  fun j => ofBool (N.atomAt s i j)

/-- The SMV variables of the atoms' literals `as`. -/
def atomVals (as : List Nat) (j : Name) : SVal := ⟨0, [as.getD j 0]⟩

/-- The literal of guess `g` of a formula with `c` temporal nodes. -/
def guessLit (nI c g : Nat) : Nat := if g < c then 2 * (nI + 1 + g) else 0

/-- The literal of the previous value of guess `g`. -/
def prevLit (nS nI c g : Nat) : Nat := if g < c then 2 * (nI + c + nS + 1 + g) else 0

/-- The literal of the latch that holds in the first cycle only. -/
def firstLit (nS nI c : Nat) : Nat := 2 * (nI + 2 * c + nS + 1)

/-- The next-state literals, the constraints, and the acceptance literals of the tableau of `ψ`,
built on an `Aig` whose atoms are the inputs (`1 … nI`), the guesses (`nI + 1 … nI + c`), the
latches of the state (`nI + c + 1 … nI + c + nS`) and of the previous guesses, and `first`. -/
def buildLive (N : Netlist nS nI) (ψ : Nnf) : StateM Aig (List Nat × List Nat × List Nat) := do
  let c := ψ.count
  let sl := varLits (nI + c + 1) nS
  let il := varLits 1 nI
  let (nxt, as) ← (do return (← N.next.blast sl il, ← N.atoms.mapM (·.blast sl il)) :
    BlastM nS nI _).run' {}
  let (v, cs, acc) ← Nnf.tableau (·.mkLit (atomVals as) (atomVals as)) (guessLit nI c)
    (prevLit nS nI c) 0 ψ
  return (nxt, (← mkOr (neg (firstLit nS nI c)) v) :: cs, acc)

/-- The circuit of the literals `r` that `buildLive` returns and the gates `aig` it built. -/
def liveCircuitOf (N : Netlist nS nI) (ψ : Nnf) (r : List Nat × List Nat × List Nat) (aig : Aig) :
    Circuit where
  maxVar := aig.base + aig.gates.size
  inputs := (varLits 1 (nI + ψ.count)).toArray
  latches := (List.range nS).toArray.map (fun j =>
      { current := 2 * (nI + ψ.count + 1 + j), next := r.1.getD j 0,
        reset := constLit (N.init.getLsbD j) }) ++
    (List.range ψ.count).toArray.map (fun g =>
      { current := prevLit nS nI ψ.count g, next := guessLit nI ψ.count g, reset := 0 }) ++
    #[{ current := firstLit nS nI ψ.count, next := 0, reset := 1 }]
  ands := aig.andGates
  constraints := r.2.1.toArray
  justice := #[(neg (firstLit nS nI ψ.count) :: r.2.2).toArray]

/-- The circuit whose liveness shows that no run of the netlist satisfies `ψ`. -/
def toLiveCircuit (N : Netlist nS nI) (ψ : Nnf) : Circuit :=
  let built := N.buildLive ψ { base := nI + 2 * ψ.count + nS + 1 }
  if built.2.ordered then N.liveCircuitOf ψ built.1 built.2 else failed

/-- In a valuation sound for the gates that `buildLive` adds, its literals mean the next state,
the tableau's constraints and its acceptance conditions, over the atoms of state `s` and input
`i`, when the state and input variables hold their bits. -/
theorem buildLive_means (N : Netlist nS nI) (ψ : Nnf) {σ : Nat → Bool} {s : BitVec nS}
    {i : BitVec nI} (hs : ∀ j, j < nS → σ (nI + ψ.count + 1 + j) = s.getLsbD j)
    (hi : ∀ k, k < nI → σ (1 + k) = i.getLsbD k) :
    Means σ (N.buildLive ψ) fun r =>
      Kind.Denotes σ (.bv nS) r.1 (N.next.eval s i) ∧
      ((Lit.eval σ (firstLit nS nI ψ.count) = true →
          ψ.eval (·.holdsAt (N.atomState s i)) (fun g => Lit.eval σ (guessLit nI ψ.count g)) 0) →
        Nnf.Step (fun g => Lit.eval σ (prevLit nS nI ψ.count g)) (·.holdsAt (N.atomState s i))
          (fun g => Lit.eval σ (guessLit nI ψ.count g)) 0 ψ →
        ∀ c ∈ r.2.1, Lit.eval σ c = true) ∧
      r.2.2.map (Lit.eval σ) = (Nnf.acceptFns 0 ψ).map
        fun f => f (·.holdsAt (N.atomState s i)) (fun g => Lit.eval σ (guessLit nI ψ.count g)) := by
  have hs' := varLits_denotes (by omega) hs
  have hi' := varLits_denotes (by omega) hi
  simp only [buildLive]
  refine .bind (P := fun r : List Nat × List Nat =>
      Kind.Denotes σ (.bv nS) r.1 (N.next.eval s i) ∧
        Pairs (fun t l => Kind.Denotes σ .bool l (t.eval s i)) N.atoms r.2)
    (.bind ((MeansC.bind (Term.blast_means hs' hi' N.next) fun nxt =>
      .bind (MeansC.mapM (fun t => Term.blast_means hs' hi' t) N.atoms) fun as =>
      MeansC.pure (a := (nxt, as)) fun ha hn => ⟨hn, ha⟩) {}) fun _ =>
      .pure fun h => (h fun _ _ he => by simp at he).1) fun ⟨nxt, as⟩ => ?_
  refine .bind (Nnf.tableau_means (fun e => Expr.mkLit_means _ _ e) _ _ 0 ψ) fun ⟨v, cs, acc⟩ =>
    .bind mkOr_means fun _ => .pure fun hc ht hb => ?_
  have hlit (j : Nat) : Lit.eval σ (as.getD j 0) = N.atomAt s i j := by
    rw [atomAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    cases hj : N.atoms[j]? with
    | none =>
      rw [List.getElem?_eq_none (by have := hb.2.length; simp only at this; simp at hj; omega)]; rfl
    | some t =>
      obtain ⟨l, hl, hp⟩ := hb.2.getElem? hj
      rw [hl]; exact hp
  have hstate : SVal.stateOf σ (atomVals as) = N.atomState s i := by
    funext j
    simp only [SVal.stateOf, SVal.eval, atomVals, bitsVal_cons, bitsVal_nil, hlit, atomState]
    cases N.atomAt s i j <;> rfl
  rw [hstate] at ht
  refine ⟨hb.1, fun hfirst hstep c m => ?_, ht.2.2⟩
  rcases List.mem_cons.mp m with rfl | m
  · rw [hc, eval_neg]
    cases hf : Lit.eval σ (firstLit nS nI ψ.count)
    · rfl
    · rw [Bool.not_true, Bool.false_or, ht.1]; exact hfirst hf
  · exact ht.2.1 hstep c m

/-- On a run of a netlist whose live circuit for `ψ` is live, `ψ` does not hold over the atoms. -/
theorem not_holds_of_isLive (N : Netlist nS nI) (ψ : Nnf) (h : (N.toLiveCircuit ψ).IsLive)
    {s : Nat → BitVec nS} {i : Nat → BitVec nI} (run : N.toMachine.Run s i) :
    ¬ ψ.Holds (atomsOf fun k => N.atomState (s k) (i k)) 0 := by
  intro hψ
  have hord : (N.buildLive ψ { base := nI + 2 * ψ.count + nS + 1 }).2.ordered = true :=
    Bool.of_not_eq_false fun hb =>
      not_isLive_failed (by simp only [toLiveCircuit, hb] at h; exact h)
  simp only [toLiveCircuit, hord, ite_true] at h
  generalize hbuilt : N.buildLive ψ { base := nI + 2 * ψ.count + nS + 1 } = built at h hord
  obtain ⟨r, aig⟩ := built
  simp only at h hord
  have hbase : aig.base = nI + 2 * ψ.count + nS + 1 := by
    have := (N.buildLive_means ψ (σ := fun _ => false) (s := 0) (i := 0) (by simp) (by simp)
      { base := nI + 2 * ψ.count + nS + 1 }).1
    rwa [hbuilt] at this
  -- The atoms, the canonical guesses, and the circuit's state in cycle `k` of the run.
  let a := atomsOf fun k => N.atomState (s k) (i k)
  let G (g k : Nat) : Bool := g < ψ.count && Nnf.canonical a 0 ψ g k
  have faithful : Nnf.Faithful a G 0 ψ :=
    (Nnf.faithful_canonical ψ 0).congr fun g _ hg => by simp [G, show g < ψ.count by omega]
  let atoms (k v : Nat) : Bool :=
    if v ≤ nI then (i k).getLsbD (v - 1)
    else if v ≤ nI + ψ.count then G (v - (nI + 1)) k
    else if v ≤ nI + ψ.count + nS then (s k).getLsbD (v - (nI + ψ.count + 1))
    else if v ≤ nI + 2 * ψ.count + nS then k != 0 && G (v - (nI + ψ.count + nS + 1)) (k - 1)
    else k == 0
  let σ (k : Nat) := aig.extend (atoms k)
  let c := N.liveCircuitOf ψ r aig
  have hmax : c.maxVar = aig.base + aig.gates.size := rfl
  let trace (k : Nat) : c.Assignment := c.pack (σ k)
  have evalAt (k : Nat) (l : Lit) : Lit.evalAt (trace k) l = Lit.eval (σ k) l :=
    Circuit.evalAt_pack_extend hmax _ l
  have var (k v : Nat) (h0 : 0 < v) (hv : v ≤ aig.base) : Lit.eval (σ k) (2 * v) = atoms k v := by
    rw [Lit.eval_two_mul h0]; exact extend_atom _ _ hv
  have current (k v : Nat) (h0 : 0 < v) (hv : v ≤ aig.base) :
      (trace k).getLsbD (Lit.var (2 * v)) = atoms k v := by
    rw [Lit.var, Nat.mul_div_cancel_left _ (by omega),
      Circuit.getLsbD_pack (show v ≤ c.maxVar by omega), ← var k v h0 hv, Lit.eval_two_mul h0]
  have stateBit (k j : Nat) (hj : j < nS) :
      atoms k (nI + ψ.count + 1 + j) = (s k).getLsbD j := by
    simp (disch := omega) only [atoms, ite_eq_left, ite_eq_right]; congr 1; omega
  have guess (k g : Nat) : Lit.eval (σ k) (guessLit nI ψ.count g) = G g k := by
    unfold guessLit
    split
    · rw [var k _ (by omega) (by omega)]
      simp (disch := omega) only [atoms, ite_eq_left, ite_eq_right]; congr 1; omega
    · simp [G, *]
  have prevAt (k g : Nat) (hg : g < ψ.count) :
      atoms k (nI + ψ.count + nS + 1 + g) = (k != 0 && G g (k - 1)) := by
    simp (disch := omega) only [atoms, ite_eq_left, ite_eq_right]; congr 2; omega
  have prev (k g : Nat) : Lit.eval (σ k) (prevLit nS nI ψ.count g) = (k != 0 && G g (k - 1)) := by
    unfold prevLit
    split
    · rw [var k _ (by omega) (by omega), prevAt k g (by omega)]
    · simp [G, *]
  have firstAt (k : Nat) : atoms k (nI + 2 * ψ.count + nS + 1) = (k == 0) := by
    simp (disch := omega) only [atoms, ite_eq_right]
  have first (k : Nat) : Lit.eval (σ k) (firstLit nS nI ψ.count) = (k == 0) := by
    rw [firstLit, var k _ (by omega) (by omega), firstAt]
  have values (k : Nat) :
      Kind.Denotes (σ k) (.bv nS) r.1 (N.next.eval (s k) (i k)) ∧
      ((k = 0 → ψ.eval (a · k) (G · k) 0 = true) →
        Nnf.Step (fun g => k != 0 && G g (k - 1)) (a · k) (G · k) 0 ψ →
          ∀ l ∈ r.2.1, Lit.eval (σ k) l = true) ∧
      r.2.2.map (Lit.eval (σ k)) = (Nnf.acceptFns 0 ψ).map fun f => f (a · k) (G · k) := by
    have := (N.buildLive_means ψ (σ := σ k) (s := s k) (i := i k)
      (fun j hj => by
        simp only [σ, extend_atom _ _ (show nI + ψ.count + 1 + j ≤ aig.base by omega)]
        exact stateBit k j hj)
      (fun m hm => by
        simp (disch := omega) only [σ, extend_atom, atoms, ite_eq_left]; congr 1; omega)
      { base := nI + 2 * ψ.count + nS + 1 }).2
    rw [hbuilt] at this
    have := (this (extend_sound hord _)).2
    simp only [guess, prev, first, beq_iff_eq] at this
    exact this
  have comb (k : Nat) : c.CombinationalAt (trace k) :=
    Circuit.combinationalAt_pack_extend hmax rfl hord _
  have constraint (k : Nat) : c.system.constraint (trace k) := by
    refine ⟨comb k, fun l mem => ?_⟩
    rw [evalAt]
    refine (values k).2.1 (fun hk => ?_) ?_ l (by simpa [c, liveCircuitOf] using mem)
    · subst hk; exact (faithful.evalAt_iff 0).mpr hψ
    · cases k with
      | zero => exact Nnf.step_false _ _ 0 ψ
      | succ k => exact faithful.step k
  have latchMem {latch : Latch} (mem : latch ∈ c.latches) :
      (∃ j, j < nS ∧ latch = ⟨2 * (nI + ψ.count + 1 + j), r.1.getD j 0,
        constLit (N.init.getLsbD j)⟩) ∨
      (∃ g, g < ψ.count ∧ latch = ⟨2 * (nI + ψ.count + nS + 1 + g), guessLit nI ψ.count g, 0⟩) ∨
      latch = ⟨firstLit nS nI ψ.count, 0, 1⟩ := by
    simp only [c, liveCircuitOf, Array.mem_append, List.mem_toArray, Array.mem_map,
      List.mem_range, List.mem_singleton] at mem
    rcases mem with (⟨j, hj, rfl⟩ | ⟨g, hg, rfl⟩) | rfl
    · exact .inl ⟨j, hj, rfl⟩
    · exact .inr (.inl ⟨g, hg, by simp [prevLit, hg]⟩)
    · exact .inr (.inr rfl)
  have inf : c.system.InfiniteTrace trace := by
    refine ⟨⟨comb 0, fun latch mem => ?_⟩, constraint 0, fun k => ⟨fun latch mem => ?_,
      constraint (k + 1)⟩⟩
    · rcases latchMem mem with ⟨j, hj, rfl⟩ | ⟨g, hg, rfl⟩ | rfl
      · rw [current 0 _ (by omega) (by omega), stateBit 0 j hj, evalAt, eval_constLit, run.1]; rfl
      · rw [current 0 _ (by omega) (by omega), prevAt 0 g hg, evalAt]; simp
      · rw [firstLit, current 0 _ (by omega) (by omega), firstAt, evalAt]; simp
    · rcases latchMem mem with ⟨j, hj, rfl⟩ | ⟨g, hg, rfl⟩ | rfl
      · rw [current (k + 1) _ (by omega) (by omega), stateBit (k + 1) j hj, evalAt, eval_getD,
          (values k).1.2, BitVec.testBit_toNat, run.2 k]; rfl
      · rw [current (k + 1) _ (by omega) (by omega), prevAt (k + 1) g hg, evalAt, guess]; simp
      · rw [firstLit, current (k + 1) _ (by omega) (by omega), firstAt, evalAt]; simp
  refine h.not_infOften inf (row := (neg (firstLit nS nI ψ.count) :: r.2.2).toArray)
    (by simp [liveCircuitOf]) fun l mem k => ?_
  simp only [liveCircuitOf, List.mem_append, List.mem_cons] at mem
  rcases mem with mem | rfl | mem
  · simp at mem
  · exact ⟨k + 1, by omega, by rw [evalAt, eval_neg, first]; rfl⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
    have hm' : m < (Nnf.acceptFns 0 ψ).length := by
      have := congrArg List.length (values 0).2.2
      simp only [List.length_map] at this; omega
    obtain ⟨j, hj, hf⟩ := (Nnf.accepting_iff 0 ψ).mp faithful.accepting _
      (List.getElem_mem hm') k
    refine ⟨j, hj, ?_⟩
    have := List.getElem_of_eq (values j).2.2 (by simpa using hm)
    simp only [List.getElem_map] at this
    rw [evalAt, this]; exact hf

end Netlist

/-- An atom's reflection lemma, on packed valid values. -/
theorem atomAt_iff (S : Packable σ) (I : Packable ι) (N : Netlist S.width I.width) (j : Nat)
    {p : σ → ι → Prop} (h : ∀ s' i', N.atomAt s' i' j = true ↔ p (S.unpack s') (I.unpack i'))
    (s : σ) (i : ι) (hv : S.valid s = true ∧ I.valid i = true) :
    N.atomAt (S.pack s) (I.pack i) j = true ↔ p s i := by
  rw [h, S.unpack_pack _ hv.1, I.unpack_pack _ hv.2]

/-- A machine satisfies `φ` when its reflection `N`, whose atoms reflect those of `φ`, has a live
circuit for `¬ φ`, its states are valid in `S`, and every input is in `I`. -/
theorem satisfies_of_isLive (S : Packable σ) (I : Packable ι) (init : σ) (next : σ → ι → σ)
    (φ : Ltl σ ι) (N : Netlist S.width I.width) (hinit : S.pack init = N.init)
    (hnext : ∀ s' i', N.next.eval s' i' = S.pack (next (S.unpack s') (I.unpack i')))
    (hatoms : φ.Reflects (fun s i => S.valid s = true ∧ I.valid i = true)
      (fun j s i => N.atomAt (S.pack s) (I.pack i) j) 0)
    (hS : (Machine.mk init next).Always fun s _ => S.valid s = true)
    (hI : ∀ a, I.valid a = true) (h : (N.toLiveCircuit ((φ.toSmv 0).toNnf true)).IsLive) :
    (Machine.mk init next).Satisfies φ := by
  intro s i run
  have := N.not_holds_of_isLive _ h (run_pack S I hinit hnext hI (hS s i run) run)
  rw [Smv.Ltl.holds_toNnf_true, Classical.not_not] at this
  exact (Ltl.holds_toSmv (fun k => ⟨hS s i run k, hI (i k)⟩) hatoms 0).mp this

end MCHammer.Machine
