module

public import MCHammer.Machine.Ltl

@[expose] public section

/-!
# Counterexamples of Lean machines

`Machine.violatesB next A G s i is` checks a finite run of the transition function `next` from the
state `s` on the inputs `i :: is`: `A` holds in every cycle and `G` fails in the last. It is
*a check the kernel evaluates*: `Machine.not_alwaysUnder_of_violatesB` makes its acceptance
`¬ (Machine.mk s next).AlwaysUnder A G`, the run extended past the trace by the last input, and
`Machine.not_always_of_violatesB` makes it `¬ (Machine.mk s next).Always G` under the trivial
assumption.

`Machine.lassoB S next bs s i is loop gs ψ` checks a lasso: the run from `s` on the inputs `i :: is`
returns after the last input to its state in cycle `loop`, compared packed (`S`, both valid), and
with the guesses `gs` it is an accepting lasso of the tableau of `ψ` (`Nnf.lassoB`) over the atoms
decided by `bs`. It is also evaluated by the kernel: `Machine.not_satisfies_of_lassoB` makes its
acceptance for `ψ = (¬ φ)` in negation normal form `¬ (Machine.mk s next).Satisfies φ`, on the run
that repeats the loop forever.
-/

namespace MCHammer.Machine

variable {σ ι : Type}

/-- Whether the run of `next` from `s` on the inputs `i :: is` meets `A` in every cycle and fails
`G` in the last (`not_alwaysUnder_of_violatesB`). -/
def violatesB (next : σ → ι → σ) (A G : σ → ι → Prop) [∀ s i, Decidable (A s i)]
    [∀ s i, Decidable (G s i)] (s : σ) (i : ι) : List ι → Bool
  | [] => decide (A s i) && !decide (G s i)
  | j :: is => decide (A s i) && violatesB next A G (next s i) j is

/-- A run that `violatesB` accepts refutes `A ▷ G`. -/
theorem not_alwaysUnder_of_violatesB {next : σ → ι → σ} {A G : σ → ι → Prop}
    [∀ s i, Decidable (A s i)] [∀ s i, Decidable (G s i)] {s : σ} {i : ι} {is : List ι}
    (h : violatesB next A G s i is = true) : ¬ (Machine.mk s next).AlwaysUnder A G := by
  induction is generalizing s i with
  | nil =>
    simp only [violatesB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    intro hall
    exact h.2 (hall (fun n => Nat.rec s (fun _ t => next t i) n) (fun _ => i) ⟨rfl, fun _ => rfl⟩
      0 fun k hk => by cases Nat.le_zero.mp hk; exact h.1)
  | cons j is ih =>
    simp only [violatesB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine fun hall => ih h.2 fun t f run n hA => ?_
    exact hall (fun k => k.casesOn s t) (fun k => k.casesOn i f)
      ⟨rfl, fun k => by cases k with | zero => exact run.1 | succ k => exact run.2 k⟩ (n + 1)
      fun k hk => by cases k with | zero => exact h.1 | succ k => exact hA k (by omega)

/-- A run that `violatesB` accepts under the trivial assumption refutes `G`. -/
theorem not_always_of_violatesB {next : σ → ι → σ} {G : σ → ι → Prop} [∀ s i, Decidable (G s i)]
    {s : σ} {i : ι} {is : List ι} (h : violatesB next (fun _ _ => True) G s i is = true) :
    ¬ (Machine.mk s next).Always G :=
  fun hall => not_alwaysUnder_of_violatesB h fun t f run n _ => hall t f run n

/-! ## Lassos -/

/-- The states of the run of `next` from `s` on the inputs `is`, one more than the inputs. -/
def states (next : σ → ι → σ) (s : σ) : List ι → List σ
  | [] => [s]
  | i :: is => s :: states next (next s i) is

theorem states_getD_zero (next : σ → ι → σ) (s d : σ) (is : List ι) :
    (states next s is).getD 0 d = s := by
  cases is <;> rfl

theorem states_getD_succ (next : σ → ι → σ) (d : σ) (e : ι) :
    ∀ (s : σ) (is : List ι) (j : Nat), j < is.length →
      (states next s is).getD (j + 1) d = next ((states next s is).getD j d) (is.getD j e)
  | s, i :: is, 0, _ => states_getD_zero next (next s i) d is
  | s, i :: is, j + 1, h => states_getD_succ next d e (next s i) is j (by simp at h; omega)

/-- Whether the run of `next` from `s` on the inputs `i :: is` returns after the last input to its
state in cycle `loop`, compared packed in `S` (both valid there), and the guesses `gs` (guess `j`
in cycle `k` is bit `j` of `gs[k]`) make it an accepting lasso of `ψ`, whose atom `j` is decided by
`bs[j]` (`not_satisfies_of_lassoB`). -/
def lassoB (S : Packable σ) (next : σ → ι → σ) (bs : List (σ → ι → Bool)) (s : σ) (i : ι)
    (is : List ι) (loop : Nat) (gs : List Nat) (ψ : Smv.Nnf) : Bool :=
  let ss := states next s (i :: is)
  decide (loop < is.length + 1) && S.valid (ss.getD (is.length + 1) s) &&
    S.valid (ss.getD loop s) && S.pack (ss.getD (is.length + 1) s) == S.pack (ss.getD loop s) &&
    Smv.Nnf.lassoB (is.length + 1) loop
      (fun k e => e.holdsAt fun j =>
        Smv.ofBool ((bs.getD j fun _ _ => false) (ss.getD k s) ((i :: is).getD k i)))
      (fun k j => (gs.getD k 0).testBit j) ψ

/-- A lasso that `lassoB` accepts for the negation normal form of `¬ φ`, whose atoms `bs`
decide, refutes `φ`. -/
theorem not_satisfies_of_lassoB {S : Packable σ} {next : σ → ι → σ} {bs : List (σ → ι → Bool)}
    {s : σ} {i : ι} {is : List ι} {loop : Nat} {gs : List Nat} {φ : Ltl σ ι}
    (hatoms : φ.Reflects (fun _ _ => True) (fun j => bs.getD j fun _ _ => false) 0)
    (h : lassoB S next bs s i is loop gs ((φ.toSmv 0).toNnf true) = true) :
    ¬ (Machine.mk s next).Satisfies φ := by
  simp only [lassoB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨inRange, hv⟩, hv'⟩, hloop⟩, hl⟩ := h
  have hidx := lassoIndex_lt (Nat.succ_pos _) inRange
  let ss := states next s (i :: is)
  let idx := lassoIndex (is.length + 1) loop
  let st (k : Nat) := ss.getD (idx k) s
  let it (k : Nat) := (i :: is).getD (idx k) i
  have run : (Machine.mk s next).Run st it := by
    refine ⟨states_getD_zero next s s _, fun k => ?_⟩
    change ss.getD (lassoNext _ loop (idx k)) s = next (st k) (it k)
    have hk : idx k < is.length + 1 := hidx k
    unfold lassoNext
    split
    · exact states_getD_succ next s i s (i :: is) (idx k) hk
    next last =>
      have hsame := congrArg S.unpack hloop
      rw [S.unpack_pack _ hv, S.unpack_pack _ hv'] at hsame
      have hlast : idx k = is.length := by omega
      rw [← hsame, states_getD_succ next s i s (i :: is) _ (by simp)]
      simp only [st, it, hlast]; rfl
  exact fun hsat => (Smv.Ltl.holds_toNnf_true _ _ 0).mp (Smv.Nnf.holds_of_lassoB inRange hl)
    ((Ltl.holds_toSmv (fun _ => trivial) hatoms 0).mpr (hsat st it run))

end MCHammer.Machine
