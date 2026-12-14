module

public import MCHammer.Machine.Packable
public import MCHammer.Machine.Term

@[expose] public section

/-!
# From a reflected machine back to the Lean machine

`Machine.alwaysUnder_of_obeys` carries `Netlist.Obeys` of the reflection `N` of a machine
`Machine.mk init next` over the packings `S` and `I` to `(Machine.mk init next).AlwaysUnder A G`,
once and for all. The per-design facts are the reflection lemmas that `mc_hammer` proves by
`Eq.refl` and the simp proofs of normalization: the reset of `N` is the packed `init`, its
next-state word is the packed `next` of the unpacked state and input, its bad bit reads `¬ G` (or
a next state that is not valid, or outside the box `W` of `mc_hammer bounds … within`) and its
constraint bit `A`. A run of the Lean machine packs to a run of `N`, because `unpack` undoes
`pack` on valid values: the assumption keeps the inputs valid in valid states in `W`, and the bad
bit checks that each step keeps the state valid and in `W`, so the circuit's safety proves the
bounds of numbers too. A goal without an assumption has the assumption `fun _ _ => True`
(`Machine.always_of_alwaysUnder`).
-/

namespace MCHammer.Machine

variable {σ ι : Type}

/-- Every state of a total packing is valid. -/
theorem always_valid {S : Packable σ} {m : Machine σ ι} (h : ∀ a, S.valid a = true) :
    m.Always fun s _ => S.valid s = true :=
  fun s _ _ n => h (s n)

/-- The packed run of a run of a machine whose reflection is `N` is a run of `N`, when the states
are valid in `S` and every input is in `I`. -/
theorem run_pack (S : Packable σ) (I : Packable ι) {init : σ} {next : σ → ι → σ}
    {N : Netlist S.width I.width} (hinit : S.pack init = N.init)
    (hnext : ∀ s' i', N.next.eval s' i' = S.pack (next (S.unpack s') (I.unpack i')))
    (hI : ∀ a, I.valid a = true) {s : Nat → σ} {i : Nat → ι} (hS : ∀ n, S.valid (s n) = true)
    (run : (Machine.mk init next).Run s i) :
    N.toMachine.Run (fun n => S.pack (s n)) (fun n => I.pack (i n)) := by
  refine ⟨?_, fun n => ?_⟩
  · change S.pack (s 0) = N.init
    rw [run.1]
    exact hinit
  · change S.pack (s (n + 1)) = N.next.eval (S.pack (s n)) (I.pack (i n))
    rw [hnext, S.unpack_pack _ (hS n), I.unpack_pack _ (hI _), run.2 n]

/-- A machine obeys `A ▷ G`, its states valid in `S` and in `W`, when its reflection `N` obeys its
bad bit, which also guards the next state's validity and `W`, and its constraint bit, its reset is
valid and in `W`, and `A` keeps the inputs valid in `I` in such states. -/
theorem alwaysUnder_of_obeys (S : Packable σ) (I : Packable ι) (init : σ) (next : σ → ι → σ)
    (A G : σ → ι → Prop) (W : σ → Prop) (N : Netlist S.width I.width)
    (hinit : S.pack init = N.init)
    (hnext : ∀ s' i', N.next.eval s' i' = S.pack (next (S.unpack s') (I.unpack i')))
    (hbad : ∀ s' i', N.bad.eval s' i' = true ↔
      ¬ (G (S.unpack s') (I.unpack i') ∧ S.valid (next (S.unpack s') (I.unpack i')) = true ∧
        W (next (S.unpack s') (I.unpack i'))))
    (hcon : ∀ s' i', N.constr.eval s' i' = true ↔ A (S.unpack s') (I.unpack i'))
    (hS : S.valid init = true) (hW : W init)
    (hI : ∀ s a, S.valid s = true → W s → A s a → I.valid a = true) (hN : N.Obeys) :
    (Machine.mk init next).AlwaysUnder A fun s i => G s i ∧ S.valid s = true ∧ W s := by
  intro s i run n hA
  -- The run of `N` on the packed inputs.
  let u (k : Nat) : BitVec S.width :=
    Nat.rec N.init (fun k x => N.next.eval x (I.pack (i k))) k
  have urun : N.toMachine.Run u fun k => I.pack (i k) := ⟨rfl, fun _ => rfl⟩
  -- The packed run up to `k`: it packs valid states in `W`.
  let Packed (k : Nat) := ∀ j ≤ k, u j = S.pack (s j) ∧ S.valid (s j) = true ∧ W (s j)
  have hi (k : Nat) (hk : k ≤ n) (h : Packed k) :=
    I.unpack_pack _ (hI _ _ (h k (Nat.le_refl _)).2.1 (h k (Nat.le_refl _)).2.2 (hA k hk))
  -- The guarantee in cycle `k`, from the packed run up to `k`.
  have step (k : Nat) (hk : k ≤ n) (h : Packed k) :
      G (s k) (i k) ∧ S.valid (next (s k) (i k)) = true ∧ W (next (s k) (i k)) := by
    have obeys := hN _ _ urun k fun j hj => by
      change N.constr.eval _ _ = true
      rw [hcon, (h j hj).1, S.unpack_pack _ (h j hj).2.1,
        hi j (by omega) fun l hl => h l (by omega)]
      exact hA j (by omega)
    have bad := hbad (u k) (I.pack (i k))
    rw [(h k (Nat.le_refl _)).1] at obeys bad
    rw [S.unpack_pack _ (h k (Nat.le_refl _)).2.1, hi k hk h] at bad
    exact Classical.byContradiction fun hG => by simp [bad.mpr hG] at obeys
  have packed : ∀ k ≤ n, Packed k := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      obtain rfl : j = 0 := by omega
      rw [run.1]
      exact ⟨hinit.symm, hS, hW⟩
    | succ k ih =>
      intro hk j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact ih (by omega) j (by omega)
      obtain rfl : j = k + 1 := by omega
      have h := ih (by omega)
      have hrun : s (k + 1) = next (s k) (i k) := run.2 k
      have hv := (step k (by omega) h).2
      rw [← hrun] at hv
      refine ⟨?_, hv⟩
      change N.next.eval (u k) (I.pack (i k)) = _
      rw [hnext, (h k (Nat.le_refl _)).1, S.unpack_pack _ (h k (Nat.le_refl _)).2.1,
        hi k (by omega) h, hrun]
  exact ⟨(step n (Nat.le_refl _) (packed n (Nat.le_refl _))).1,
    (packed n (Nat.le_refl _) n (Nat.le_refl _)).2⟩

end MCHammer.Machine
