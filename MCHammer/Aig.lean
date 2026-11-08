module

public import MCHammer.Aiger.Semantics
public import Std.Data.HashMap

@[expose] public section

/-!
# And-inverter graphs

`Aig` holds AND gates over AIGER literals: variables `1 … base` are atoms and gate `k` defines
variable `base + 1 + k`, as in a binary AIGER file. `mkAnd` is the only gate constructor. It
folds constants, `x ∧ x`, and `x ∧ ¬x`, orders its operands, and returns the gate already built
for the same operands: `table` names it, and `mkAnd` checks the gate it names before sharing it.
`mkOr`, `mkXor`, `mkIte`, `allOf`, `anyOf`, `all`, and `any` derive from it.

A valuation is `Sound` for an `Aig` when it satisfies every gate. Builders are `StateM Aig`
functions with one lemma each, a `Means`: they keep `base`, and a valuation sound for the result
is sound for the start and gives the result its meaning. `Means.bind` chains these lemmas through
a whole construction, `mapM_means` through `List.mapM` (`Pairs`). `extend` gives every valuation
of the atoms a sound extension when the gates are `ordered` (`extend_sound`), which `mkAnd`
maintains for operands already defined.

A circuit in binary AIGER order (`Circuit.Binary`) is an `Aig` over its inputs and latches
(`Circuit.toAig`), and `Circuit.complete` extends values of these to a state that satisfies its
AND gates (`complete_gate`).
-/

namespace MCHammer

open Aiger

/-- AND gates over AIGER literals: gate `k` defines variable `base + 1 + k`; `table` finds a gate
by its operands. -/
structure Aig where
  base : Nat
  gates : Array (Nat × Nat) := #[]
  table : Std.HashMap (Nat × Nat) Nat := {}

namespace Aig

/-- The negation of a literal. -/
@[inline] def neg (l : Nat) : Nat := l + 1 - 2 * (l % 2)

theorem eval_neg (σ : Nat → Bool) (l : Nat) : Lit.eval σ (neg l) = !Lit.eval σ l := by
  unfold Lit.eval Lit.var Lit.inverted neg
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> grind

/-- `σ` satisfies every gate. -/
def Sound (aig : Aig) (σ : Nat → Bool) : Prop :=
  ∀ k (h : k < aig.gates.size),
    σ (aig.base + 1 + k) = (Lit.eval σ aig.gates[k].1 && Lit.eval σ aig.gates[k].2)

/-- The gate `a ∧ b`: the one that `table` names if it is that gate, or a new one. -/
def gate (a b : Nat) (aig : Aig) : Nat × Aig :=
  match aig.table[(a, b)]? with
  | some k => if aig.gates[k]? = some (a, b) then (2 * (aig.base + 1 + k), aig) else add
  | none => add
where
  add := (2 * (aig.base + 1 + aig.gates.size),
    { aig with gates := aig.gates.push (a, b), table := aig.table.insert (a, b) aig.gates.size })

/-- `a ∧ b`, with the larger operand first. -/
def mkAnd (a b : Nat) : StateM Aig Nat := fun aig =>
  if a = 0 ∨ b = 0 ∨ a = neg b then (0, aig)
  else if a = 1 then (b, aig)
  else if b = 1 ∨ a = b then (a, aig)
  else if b < a then gate a b aig else gate b a aig

/-! ## Meanings of builders -/

/-- `x` keeps `base`, and a valuation sound for its result is sound for the start and gives the
result the meaning `P`. Every builder has one such lemma; `Means.bind` chains them. -/
def Means (σ : Nat → Bool) (x : StateM Aig α) (P : α → Prop) : Prop :=
  ∀ aig, (x aig).2.base = aig.base ∧ ((x aig).2.Sound σ → aig.Sound σ ∧ P (x aig).1)

theorem Means.pure {σ : Nat → Bool} {P : α → Prop} {a : α} (h : P a) :
    Means σ (pure a : StateM Aig α) P :=
  fun _ => ⟨rfl, fun s => ⟨s, h⟩⟩

theorem Means.imp {σ : Nat → Bool} {x : StateM Aig α} {P Q : α → Prop} (hx : Means σ x P)
    (h : ∀ a, P a → Q a) : Means σ x Q :=
  fun aig => ⟨(hx aig).1, fun s => ⟨((hx aig).2 s).1, h _ ((hx aig).2 s).2⟩⟩

/-- The meaning of `f a` may assume that of `a`. -/
theorem Means.bind {σ : Nat → Bool} {x : StateM Aig α} {f : α → StateM Aig β} {P : α → Prop}
    {Q : β → Prop} (hx : Means σ x P) (hf : ∀ a, Means σ (f a) fun b => P a → Q b) :
    Means σ (x >>= f) Q := fun aig =>
  have ⟨bx, sx⟩ := hx aig
  have ⟨bf, sf⟩ := hf (x aig).1 (x aig).2
  ⟨bf.trans bx, fun h => have ⟨h, q⟩ := sf h; have ⟨h, p⟩ := sx h; ⟨h, q p⟩⟩

private theorem gate_means {σ : Nat → Bool} {a b : Nat} :
    Means σ (gate a b) fun r => Lit.eval σ r = (Lit.eval σ a && Lit.eval σ b) := fun aig => by
  have var k : Lit.eval σ (2 * (aig.base + 1 + k)) = σ (aig.base + 1 + k) :=
    Lit.eval_two_mul (by omega)
  have added (h : (gate.add a b aig).2.Sound σ) :
      aig.Sound σ ∧ Lit.eval σ (gate.add a b aig).1 = (Lit.eval σ a && Lit.eval σ b) :=
    ⟨fun k hk => by simpa [gate.add, Array.getElem_push, hk] using h k (by simp [gate.add]; omega),
      by simpa [gate.add, var] using h aig.gates.size (by simp [gate.add])⟩
  unfold gate
  split
  · split
    · next k _ hk =>
      obtain ⟨hk, he⟩ := Array.getElem?_eq_some_iff.mp hk
      exact ⟨rfl, fun h => ⟨h, by simp only [var, h k hk, he]⟩⟩
    · exact ⟨rfl, added⟩
  · exact ⟨rfl, added⟩

theorem mkAnd_means {σ : Nat → Bool} {a b : Nat} :
    Means σ (mkAnd a b) fun r => Lit.eval σ r = (Lit.eval σ a && Lit.eval σ b) := fun aig => by
  unfold mkAnd
  split
  · next h => exact ⟨rfl, fun s => ⟨s, by rcases h with rfl | rfl | rfl <;> simp [eval_neg]⟩⟩
  split
  · subst_vars; exact ⟨rfl, fun s => ⟨s, by simp⟩⟩
  split
  · next h => exact ⟨rfl, fun s => ⟨s, by rcases h with rfl | rfl <;> simp⟩⟩
  split
  · exact gate_means aig
  · exact (gate_means.imp fun _ h => h.trans (Bool.and_comm _ _)) aig

/-- `a ∨ b`. -/
def mkOr (a b : Nat) : StateM Aig Nat := do return neg (← mkAnd (neg a) (neg b))

theorem mkOr_means {σ : Nat → Bool} {a b : Nat} :
    Means σ (mkOr a b) fun r => Lit.eval σ r = (Lit.eval σ a || Lit.eval σ b) :=
  .bind mkAnd_means fun _ => .pure fun h => by simp [eval_neg, h]

/-- `a ≠ b`. -/
def mkXor (a b : Nat) : StateM Aig Nat := do
  let p ← mkAnd a (neg b)
  let q ← mkAnd (neg a) b
  mkOr p q

theorem mkXor_means {σ : Nat → Bool} {a b : Nat} :
    Means σ (mkXor a b) fun r => Lit.eval σ r = (Lit.eval σ a ^^ Lit.eval σ b) :=
  .bind mkAnd_means fun _ => .bind mkAnd_means fun _ => mkOr_means.imp fun _ hr hq hp => by
    rw [hr, hq, hp, eval_neg, eval_neg]
    cases Lit.eval σ a <;> cases Lit.eval σ b <;> rfl

/-- `c ? t : e`, with one gate when a branch is constant or equal to the condition. -/
def mkIte (c t e : Nat) : StateM Aig Nat :=
  if t = e then pure t
  else if t = 1 ∨ c = t then mkOr c e
  else if e = 0 ∨ c = e then mkAnd c t
  else if t = 0 then mkAnd (neg c) e
  else if e = 1 then mkOr (neg c) t
  else do mkOr (← mkAnd c t) (← mkAnd (neg c) e)

theorem mkIte_means {σ : Nat → Bool} {c t e : Nat} :
    Means σ (mkIte c t e) fun r =>
      Lit.eval σ r = (if Lit.eval σ c then Lit.eval σ t else Lit.eval σ e) := by
  unfold mkIte
  split
  · subst_vars; exact .pure (by split <;> rfl)
  split
  · next hc =>
    exact mkOr_means.imp fun _ h => by
      rw [h]; rcases hc with rfl | rfl <;> cases Lit.eval σ c <;> simp
  split
  · next hc =>
    exact mkAnd_means.imp fun _ h => by
      rw [h]; rcases hc with rfl | rfl <;> cases Lit.eval σ c <;> simp
  split
  · subst_vars
    exact mkAnd_means.imp fun _ h => by rw [h, eval_neg]; cases Lit.eval σ c <;> simp
  split
  · subst_vars
    exact mkOr_means.imp fun _ h => by rw [h, eval_neg]; cases Lit.eval σ c <;> simp
  · exact .bind mkAnd_means fun _ => .bind mkAnd_means fun _ => mkOr_means.imp fun _ hr hq hp => by
      rw [hr, hq, hp, eval_neg]; cases Lit.eval σ c <;> simp

/-- The conjunction of the results of `f` over `xs`. -/
def allOf (xs : List α) (f : α → StateM Aig Nat) : StateM Aig Nat :=
  xs.foldlM (fun acc a => do mkAnd acc (← f a)) 1

theorem allOf_means {σ : Nat → Bool} {xs : List α} {f : α → StateM Aig Nat} {p : α → Bool}
    (hf : ∀ a ∈ xs, Means σ (f a) fun r => Lit.eval σ r = p a) :
    Means σ (allOf xs f) fun r => Lit.eval σ r = xs.all p := by
  suffices ∀ acc, Means σ (xs.foldlM (fun acc a => do mkAnd acc (← f a)) acc) fun r =>
      Lit.eval σ r = (Lit.eval σ acc && xs.all p) from (this 1).imp fun _ h => by simpa using h
  induction xs with
  | nil => exact fun _ => .pure (by simp)
  | cons x xs ih =>
      intro acc
      simp only [List.foldlM_cons]
      refine .bind (P := fun r => Lit.eval σ r = (Lit.eval σ acc && p x))
        (.bind (hf x (by simp)) fun _ => mkAnd_means.imp fun _ h hr => by rw [h, hr]) fun _ =>
        (ih (fun a h => hf a (by simp [h])) _).imp fun _ h hr => by
          rw [h, hr]; simp [Bool.and_assoc]

/-- The disjunction of the results of `f` over `xs`. -/
def anyOf (xs : List α) (f : α → StateM Aig Nat) : StateM Aig Nat := do
  return neg (← allOf xs fun a => do return neg (← f a))

theorem anyOf_means {σ : Nat → Bool} {xs : List α} {f : α → StateM Aig Nat} {p : α → Bool}
    (hf : ∀ a ∈ xs, Means σ (f a) fun r => Lit.eval σ r = p a) :
    Means σ (anyOf xs f) fun r => Lit.eval σ r = xs.any p :=
  .bind (allOf_means (p := fun a => !p a) fun a h =>
      .bind (hf a h) fun _ => .pure fun h => by rw [eval_neg, h]) fun _ =>
    .pure fun h => by simp [eval_neg, h, List.not_all_eq_any_not]

/-- The conjunction of `xs`. -/
def all (xs : List Nat) : StateM Aig Nat := allOf xs pure

theorem all_means {σ : Nat → Bool} {xs : List Nat} :
    Means σ (all xs) fun r => Lit.eval σ r = xs.all (Lit.eval σ) :=
  allOf_means fun _ _ => .pure rfl

/-- The disjunction of `xs`, from the last literal (the most significant bit of a number), as
`eqBits` (`Aig/Arith`) compares them. -/
def any (xs : List Nat) : StateM Aig Nat := anyOf xs.reverse pure

theorem any_means {σ : Nat → Bool} {xs : List Nat} :
    Means σ (any xs) fun r => Lit.eval σ r = xs.any (Lit.eval σ) :=
  (anyOf_means fun _ _ => .pure rfl).imp fun _ h => by rw [h, List.any_reverse]

/-! ## Lists of results -/

/-- `P` relates the elements of two lists in order. -/
inductive Pairs {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : Pairs P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      P a b → Pairs P as bs → Pairs P (a :: as) (b :: bs)

namespace Pairs

variable {α β γ : Type} {P : α → β → Prop}

theorem length : ∀ {as : List α} {bs : List β}, Pairs P as bs → bs.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem getElem? : ∀ {as : List α} {bs : List β}, Pairs P as bs →
    ∀ {i : Nat} {a : α}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ P a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab _, 0, _, h => by cases h; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ hs, i + 1, _, h => hs.getElem? (by simpa using h)

theorem exists_of_mem : ∀ {as : List α} {bs : List β}, Pairs P as bs →
    ∀ {b : β}, b ∈ bs → ∃ a ∈ as, P a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hs, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, m, p⟩ := hs.exists_of_mem h
        exact ⟨a, List.mem_cons_of_mem _ m, p⟩

theorem map_eq {f : α → γ} {g : β → γ} (h : ∀ a b, P a b → g b = f a) :
    ∀ {as : List α} {bs : List β}, Pairs P as bs → bs.map g = as.map f
  | _, _, .nil => rfl
  | _, _, .cons hab hs => by simp [h _ _ hab, hs.map_eq h]

end Pairs

/-- `f` on each element, with `Pairs` of their meanings. -/
theorem mapM_means {α β : Type} {σ : Nat → Bool} {f : α → StateM Aig β} {P : α → β → Prop}
    (hf : ∀ a, Means σ (f a) (P a)) : ∀ xs : List α, Means σ (xs.mapM f) (Pairs P xs)
  | [] => .pure .nil
  | a :: as => by
      rw [List.mapM_cons]
      exact .bind (hf a) fun _ => .bind (mapM_means hf as) fun _ => .pure fun hs ha => .cons ha hs

/-! ## Extending atom valuations -/

/-- Every gate reads atoms and earlier gates only. -/
def ordered (aig : Aig) : Bool :=
  (List.range aig.gates.size).all fun k =>
    match aig.gates[k]? with
    | some g => g.1 / 2 < aig.base + 1 + k && g.2 / 2 < aig.base + 1 + k
    | none => true

/-- The valuation that gives atoms their values in `atoms` and computes the gates in order. -/
def extend (aig : Aig) (atoms : Nat → Bool) (v : Nat) : Bool :=
  if v ≤ aig.base then atoms v
  else match aig.gates[v - (aig.base + 1)]? with
    | some g =>
        let below w := if w < v then extend aig atoms w else false
        Lit.eval below g.1 && Lit.eval below g.2
    | none => false
termination_by v

private theorem eval_congr {σ τ : Nat → Bool} {l : Nat} (h : σ (l / 2) = τ (l / 2)) :
    Lit.eval σ l = Lit.eval τ l := by
  simp only [Lit.eval, Lit.var, h]; rfl

theorem extend_atom (aig : Aig) (atoms : Nat → Bool) {v : Nat} (h : v ≤ aig.base) :
    aig.extend atoms v = atoms v := by
  rw [extend, ite_eq_left h]

private theorem extend_beyond (aig : Aig) (atoms : Nat → Bool) {v : Nat}
    (h : aig.base + aig.gates.size < v) : aig.extend atoms v = false := by
  rw [extend, ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

theorem extend_sound {aig : Aig} (h : aig.ordered = true) (atoms : Nat → Bool) :
    aig.Sound (aig.extend atoms) := by
  intro k hk
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Array.getElem?_eq_getElem hk, Bool.and_eq_true, decide_eq_true_eq] at hk'
  rw [extend, ite_eq_right (by omega)]
  simp only [show aig.base + 1 + k - (aig.base + 1) = k by omega, Array.getElem?_eq_getElem hk]
  congr 1 <;> apply eval_congr <;> rw [ite_eq_left (by omega)]

/-- The gates as the AND gates of a circuit: gate `k` defines variable `aig.base + 1 + k`. -/
def andGates (aig : Aig) : Array AndGate :=
  aig.gates.mapIdx fun k g => ⟨2 * (aig.base + 1 + k), g.1, g.2⟩

end Aig

/-! ## Circuits in binary order -/

namespace Aiger.Circuit

open Aig

/-- The facts of `binary` that the proofs use. -/
structure Binary (c : Circuit) : Prop where
  maxVar : c.maxVar = c.inputs.size + c.latches.size + c.ands.size
  latch : ∀ k (h : k < c.latches.size), c.latches[k].current = 2 * (c.inputs.size + 1 + k)
  gate : ∀ k (h : k < c.ands.size),
    c.ands[k].lhs = 2 * (c.inputs.size + c.latches.size + 1 + k) ∧
      c.ands[k].rhs0 < c.ands[k].lhs ∧ c.ands[k].rhs1 < c.ands[k].lhs

private theorem zipIdx_all {xs : Array α} {f : α × Nat → Bool} (h : xs.zipIdx.all f = true)
    (i : Nat) (hi : i < xs.size) : f (xs[i], i) = true := by
  rw [Array.all_eq_true] at h
  have := h i (by simpa using hi)
  rwa [Array.getElem_zipIdx, Nat.zero_add] at this

theorem binary_spec {c : Circuit} (h : c.binary = true) : c.Binary := by
  simp only [binary, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨maxVar, -⟩, latch⟩, gate⟩ := h
  exact ⟨maxVar, fun k hk => by simpa using zipIdx_all latch k hk,
    fun k hk => by simpa [and_assoc] using zipIdx_all gate k hk⟩

/-- The latch whose current-state variable is `v`, in binary order. -/
def latchAt (c : Circuit) (v : Nat) : Option Latch :=
  if c.inputs.size < v then c.latches[v - c.inputs.size - 1]? else none

theorem latchAt_current {c : Circuit} (bin : c.Binary) {l : Latch} (hl : l ∈ c.latches) :
    c.latchAt (l.current / 2) = some l := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hl
  have := bin.latch k hk
  have hv : c.latches[k].current / 2 = c.inputs.size + 1 + k := by unfold Lit at *; omega
  rw [Circuit.latchAt, hv, ite_eq_left (by omega),
    show c.inputs.size + 1 + k - c.inputs.size - 1 = k by omega]
  exact Array.getElem?_eq_getElem hk

theorem mem_of_latchAt {c : Circuit} {v : Nat} {l : Latch} (h : c.latchAt v = some l) :
    l ∈ c.latches := by
  unfold Circuit.latchAt at h
  split at h
  · exact Array.mem_of_getElem? h
  · cases h

theorem evalAt_current {c : Circuit} (bin : c.Binary) {l : Latch} (hl : l ∈ c.latches)
    (x : c.Assignment) : Lit.evalAt x l.current = x.getLsbD (l.current / 2) := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hl
  have := bin.latch k hk
  rw [Lit.evalAt_of_pos (lit := c.latches[k].current) (by unfold Lit at *; omega), this]
  simp

/-- The state of `c` whose variable `v ≤ c.maxVar` is `f v`. -/
def pack (c : Circuit) (f : Nat → Bool) : c.Assignment :=
  (BitVec.iunfoldr (fun i (_ : Unit) => ((), f i.val)) ()).2

theorem getLsbD_pack {c : Circuit} {f : Nat → Bool} {v : Nat} (h : v ≤ c.maxVar) :
    (c.pack f).getLsbD v = f v := by
  simpa [pack] using BitVec.iunfoldr_getLsbD (f := fun i (_ : Unit) => ((), f i.val))
    (fun _ => ()) ⟨v, by omega⟩ (by simp)

private theorem evalAt_pack {c : Circuit} {f : Nat → Bool} {l : Lit} (h : l / 2 ≤ c.maxVar) :
    Lit.evalAt (c.pack f) l = Lit.eval f l := by
  simp only [Lit.evalAt, Lit.eval, Lit.var, getLsbD_pack h]; rfl

/-- In the state of the values of `aig.extend atoms`, of a circuit whose variables end with the
gates of `aig`, a literal has its value in the extension, beyond the variables as well. -/
theorem evalAt_pack_extend {c : Circuit} {aig : Aig} (hmax : c.maxVar = aig.base + aig.gates.size)
    (atoms : Nat → Bool) (l : Lit) :
    Lit.evalAt (c.pack (aig.extend atoms)) l = Lit.eval (aig.extend atoms) l := by
  by_cases hl : l / 2 ≤ c.maxVar
  · exact evalAt_pack hl
  · unfold Lit at *
    simp only [Lit.evalAt, Lit.eval, Lit.var]
    rw [BitVec.getLsbD_of_ge _ _ (by omega), Aig.extend_beyond _ _ (by omega)]

/-- That state is combinational when the AND gates of the circuit are those of an ordered `aig`. -/
theorem combinationalAt_pack_extend {c : Circuit} {aig : Aig}
    (hmax : c.maxVar = aig.base + aig.gates.size) (hands : c.ands = aig.andGates)
    (hord : aig.ordered = true) (atoms : Nat → Bool) :
    c.CombinationalAt (c.pack (aig.extend atoms)) := by
  intro gate hg
  simp only [hands, Aig.andGates, Array.mem_mapIdx] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  simp only [evalAt_pack_extend hmax]
  rw [Lit.eval_two_mul (by omega)]
  exact Aig.extend_sound hord _ i hi

/-- `c` as an `Aig` whose atoms are its inputs and latches, in binary order; the gate of a
variable `v` with `fix v = some b` is the constant `b`. -/
def toAig (c : Circuit) (fix : Nat → Option Bool) : Aig where
  base := c.inputs.size + c.latches.size
  gates := c.ands.map fun g => match fix (g.lhs / 2) with
    | some b => (b.toNat, 1)
    | none => (g.rhs0, g.rhs1)

/-- The state of `c`, in binary order, whose variable `v` is `fix v` where that is set, `base v`
for the other inputs and latches, and the AND of its operands for the other gates. -/
def complete (c : Circuit) (fix : Nat → Option Bool) (base : Nat → Bool) : c.Assignment :=
  c.pack ((c.toAig fix).extend fun v => (fix v).getD (base v))

section
variable {c : Circuit} {fix : Nat → Option Bool} {base : Nat → Bool}

private theorem toAig_sound (bin : c.Binary) :
    (c.toAig fix).Sound ((c.toAig fix).extend fun v => (fix v).getD (base v)) := by
  apply extend_sound
  simp only [ordered, List.all_eq_true, List.mem_range]
  intro k hk
  simp only [toAig, Array.size_map] at hk
  obtain ⟨hl, h0, h1⟩ := bin.gate k hk
  simp only [toAig, Array.getElem?_map, Array.getElem?_eq_getElem hk, Option.map_some]
  split <;> refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, decide_eq_true ?_⟩ <;>
    unfold Lit at hl h0 h1 <;> simp [Nat.div_eq_of_lt (Bool.toNat_lt _)] <;> omega

theorem complete_fix (bin : c.Binary) {v : Nat} {b : Bool} (hv : v ≤ c.maxVar)
    (h : fix v = some b) : (c.complete fix base).getLsbD v = b := by
  rw [complete, getLsbD_pack hv]
  by_cases hb : v ≤ c.inputs.size + c.latches.size
  · rw [extend_atom _ _ hb, h]; rfl
  obtain ⟨k, rfl⟩ : ∃ k, v = c.inputs.size + c.latches.size + 1 + k :=
    ⟨v - (c.inputs.size + c.latches.size + 1), by omega⟩
  have hk : k < c.ands.size := by have := bin.maxVar; omega
  rw [show c.inputs.size + c.latches.size + 1 + k = (c.toAig fix).base + 1 + k from rfl,
    toAig_sound bin k (by simpa [toAig] using hk)]
  simp only [toAig, Array.getElem_map, (bin.gate k hk).1,
    Nat.mul_div_cancel_left _ (show 0 < 2 by decide), h]
  cases b <;> simp

theorem complete_base (bin : c.Binary) {v : Nat} (hv : v ≤ c.inputs.size + c.latches.size)
    (h : fix v = none) : (c.complete fix base).getLsbD v = base v := by
  rw [complete, getLsbD_pack (by have := bin.maxVar; omega), extend_atom _ _ hv, h]; rfl

theorem complete_gate (bin : c.Binary) {g : AndGate} (hg : g ∈ c.ands)
    (h : fix (g.lhs / 2) = none) :
    Lit.evalAt (c.complete fix base) g.lhs =
      (Lit.evalAt (c.complete fix base) g.rhs0 && Lit.evalAt (c.complete fix base) g.rhs1) := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hg
  obtain ⟨hl, h0, h1⟩ := bin.gate k hk
  have hm := bin.maxVar
  unfold Lit at hl h0 h1
  rw [complete, evalAt_pack (by unfold Lit; omega), evalAt_pack (by unfold Lit; omega),
    evalAt_pack (by unfold Lit; omega)]
  have sound := toAig_sound (fix := fix) (base := base) bin k (by simpa [toAig] using hk)
  have gate : (c.toAig fix).gates[k]'(by simpa [toAig] using hk) =
      (c.ands[k].rhs0, c.ands[k].rhs1) := by simp [toAig, h]
  rw [gate] at sound
  rw [← sound, hl]
  simp [Lit.eval, Lit.var, Lit.inverted, toAig]

end

end Aiger.Circuit

end MCHammer
