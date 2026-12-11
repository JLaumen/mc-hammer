module

public import MCHammer.Machine.Term
public import MCHammer.Smv.Bits
public import Std.Data.HashMap

@[expose] public section

/-!
# Bit-blasting reflected terms

`Term.blast sl il t` builds the gates of a reflected term `t` on an `Aig`, given the literals `sl`
of the packed state and `il` of the packed input, least significant bit first. A word is a list of
literals (`Kind.Lits`), least significant bit first, a Bool one literal. A node `Term.share id x`
is built once: its literals are kept under `id` (`Cache`), and a later occurrence that is the same
node, compared pointer first, reuses them. `Term.blast_means` is its one lemma, `Means` with such a
cache (`MeansC`): in a valuation sound for the result, the literals denote `t.eval s i`
(`Kind.Denotes`) whenever `sl` and `il` denote `s` and `i`.

The circuits are those of `Aig/Arith` (`addBits`, `mulBits`, `udivmod`, `ltBits`, `eqBits`,
`muxBits`), cut to the word's width by `fitBits`; bitwise operations, extracts, concatenations,
replications and rotations rearrange literals; a shift by a word is a barrel shifter, one stage per
bit of the amount, and an arithmetic shift right is a logical one of the word or of its complement,
by its most significant bit.
-/

namespace MCHammer.Machine

open Aiger Aig Std.Tactic.BVDecide

/-- The literals of a value: a word's bits, least significant first, one literal for a Bool, or a
symbolic integer (`Smv.SVal`). -/
abbrev Kind.Lits : Kind → Type
  | .bv _ => List Nat
  | .bool => Nat
  | .num _ => Smv.SVal

/-- The literals `r` denote the value `v` in the valuation `σ`. -/
def Kind.Denotes (σ : Nat → Bool) : (k : Kind) → k.Lits → k.denote → Prop
  | .bv w, r, v => r.length = w ∧ bitsVal σ r = v.toNat
  | .bool, r, b => Lit.eval σ r = b
  | .num nat, r, v => r.eval σ = Num.toInt nat v

namespace Blast

/-- `f` on the literals of two words, bit by bit. -/
def zipBits (f : Nat → Nat → StateM Aig Nat) : List Nat → List Nat → StateM Aig (List Nat)
  | a :: as, b :: bs => do return (← f a b) :: (← zipBits f as bs)
  | _, _ => pure []

/-- Bits `start, …, start + len - 1` of a word, zero beyond its end. -/
def extract (start len : Nat) (xs : List Nat) : List Nat := fitBits len (xs.drop start)

/-- A word shifted left by `k`, at its width. -/
def shlConst (k : Nat) (xs : List Nat) : List Nat :=
  (List.replicate (min k xs.length) 0 ++ xs).take xs.length

/-- A word shifted right by `k`, at its width. -/
def shrConst (k : Nat) (xs : List Nat) : List Nat :=
  xs.drop k ++ List.replicate (min k xs.length) 0

/-- A barrel shifter: `xs` shifted by `shift` of each bit of the amount `ys` that holds, the bit at
position `j` of the amount shifting by `2 ^ j`. -/
def barrel (shift : Nat → List Nat → List Nat) (xs : List Nat) :
    List Nat → Nat → StateM Aig (List Nat)
  | [], _ => pure xs
  | y :: ys, j => do barrel shift (← muxBits y (shift (2 ^ j) xs) xs) ys (j + 1)

/-- A word rotated right by `r`, at most its width. -/
def rotate (r : Nat) (xs : List Nat) : List Nat := xs.drop r ++ xs.take r

/-- A binary operator on words of `w` bits. -/
def bin (w : Nat) : BVBinOp → List Nat → List Nat → StateM Aig (List Nat)
  | .and, a, b => zipBits mkAnd a b
  | .or, a, b => zipBits mkOr a b
  | .xor, a, b => zipBits mkXor a b
  | .add, a, b => do return fitBits w (← addBits a b 0)
  | .mul, a, b => do return fitBits w (← mulBits a b)
  | .udiv, a, b => do return fitBits w (← udivmod a b).1
  | .umod, a, b => do return fitBits w (← udivmod a b).2

/-- A unary operator on words. -/
def un : UnOp → List Nat → List Nat
  | .not, xs => notBits xs
  | .rotateLeft n, xs => rotate (xs.length - n % xs.length) xs
  | .rotateRight n, xs => rotate (n % xs.length) xs

/-- An arithmetic shift right of `xs` by `ys`: a logical one of `xs`, or the complement of one of
the complement of `xs` when its most significant bit holds. -/
def sshr (xs ys : List Nat) : StateM Aig (List Nat) := do
  let pos ← barrel shrConst xs ys 0
  let neg ← barrel shrConst (notBits xs) ys 0
  muxBits (xs.getD (xs.length - 1) 0) (notBits neg) pos

/-- A Boolean connective. -/
def gate : Gate → Nat → Nat → StateM Aig Nat
  | .and, a, b => mkAnd a b
  | .or, a, b => mkOr a b
  | .xor, a, b => mkXor a b
  | .beq, a, b => do return Aig.neg (← mkXor a b)

/-- `bif c then t else e` at any kind. -/
def mux : (k : Kind) → Nat → k.Lits → k.Lits → StateM Aig k.Lits
  | .bv _, c, t, e => muxBits c t e
  | .bool, c, t, e => mkIte c t e
  | .num _, c, t, e => Smv.SVal.mkIte c t e

/-- A word read as a signed integer: its most significant bit, complemented, weighs `2 ^ (w - 1)`,
and the offset takes that weight off. -/
def toIntVal (xs : List Nat) : Smv.SVal :=
  if xs.isEmpty then ⟨0, []⟩
  else ⟨-2 ^ (xs.length - 1), xs.take (xs.length - 1) ++ [Aig.neg (xs.getD (xs.length - 1) 0)]⟩

/-- An integer operator. -/
def intBin : IntOp → Smv.SVal → Smv.SVal → StateM Aig Smv.SVal
  | .add, a, b => a.mkAdd b
  | .sub, a, b => a.mkSub b
  | .mul, a, b => a.mkMul b
  -- Euclidean from truncating division: they differ by `sign b` and `|b|` where `tmod` is negative.
  | .div, a, b => do
    let q ← a.mkDiv b
    let neg ← (← a.mkMod b).mkLt ⟨0, []⟩
    let sgn ← Smv.SVal.mkIte (← b.mkLt ⟨0, []⟩) ⟨-1, []⟩
      (← Smv.SVal.mkIte (← b.mkEq ⟨0, []⟩) ⟨0, []⟩ ⟨1, []⟩)
    Smv.SVal.mkIte neg (← q.mkSub sgn) q
  | .mod, a, b => do
    let m ← a.mkMod b
    let neg ← m.mkLt ⟨0, []⟩
    Smv.SVal.mkIte neg (← m.mkAdd ⟨0, (← b.mkAbs).2⟩) m
  | .min, a, b => do Smv.SVal.mkIte (← a.mkLe b) a b
  | .max, a, b => do Smv.SVal.mkIte (← a.mkLe b) b a

/-- A numeric operator: on `Nat` (`nat`), the integer one but for `-`, which stops at `0`. -/
def ibin : Bool → IntOp → Smv.SVal → Smv.SVal → StateM Aig Smv.SVal
  | true, .sub, a, b => do Smv.SVal.mkIte (← a.mkLt b) ⟨0, []⟩ (← a.mkSub b)
  | _, op, a, b => intBin op a b

/-- An integer comparison. -/
def icmp : CmpOp → Smv.SVal → Smv.SVal → StateM Aig Nat
  | .lt, a, b => a.mkLt b
  | .le, a, b => a.mkLe b
  | .eq, a, b => a.mkEq b

/-- The `w` low bits of an integer in two's complement. -/
def ofInt (w : Nat) (v : Smv.SVal) : StateM Aig (List Nat) := do
  return fitBits w (← addConst (fitBits w v.bits) (v.offset % 2 ^ w).toNat)

/-! ## Meanings of the builders -/

variable {σ : Nat → Bool}

/-! ### Words as literal lists -/

/-- Bit `j` of a word's literals, zero beyond its end, is bit `j` of its value. -/
theorem denotes_getD {r : List Nat} {v : BitVec w} (h : Kind.Denotes σ (.bv w) r v) (j : Nat) :
    Lit.eval σ (r.getD j 0) = v.getLsbD j := by
  rw [eval_getD, h.2, BitVec.testBit_toNat]

/-- Literals of the word's width whose bits are those of `v` denote `v`. -/
theorem denotes_of_getD {r : List Nat} {v : BitVec w} (hl : r.length = w)
    (h : ∀ j, j < w → Lit.eval σ (r.getD j 0) = v.getLsbD j) : Kind.Denotes σ (.bv w) r v :=
  ⟨hl, bitsVal_eq_of_testBit (hl ▸ v.isLt) fun j hj => by
    rw [BitVec.testBit_toNat, ← h j (hl ▸ hj), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]⟩

/-! ### Rearranging literals -/

theorem extract_denotes {xs : List Nat} {v : BitVec w} (start len : Nat)
    (hx : Kind.Denotes σ (.bv w) xs v) :
    Kind.Denotes σ (.bv len) (extract start len xs) (BitVec.extractLsb' start len v) :=
  ⟨length_fitBits _ _, by
    rw [extract, bitsVal_fitBits, bitsVal_drop, hx.2, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]⟩

theorem not_denotes {xs : List Nat} {v : BitVec w} (hx : Kind.Denotes σ (.bv w) xs v) :
    Kind.Denotes σ (.bv w) (notBits xs) (~~~v) :=
  ⟨by rw [notBits, List.length_map, hx.1], by rw [bitsVal_notBits, hx.1, hx.2, BitVec.toNat_not]⟩

/-- A rotation by `r` denotes the word whose bits below `w - r` are those of `v` from `r` on, and
whose other bits are those of `v` below `r`. -/
private theorem rotate_denotes {xs : List Nat} {v u : BitVec w} {r : Nat}
    (hx : Kind.Denotes σ (.bv w) xs v)
    (hu : ∀ j, j < w → u.getLsbD j =
      if j < w - r then v.getLsbD (r + j) else v.getLsbD (j - (w - r))) :
    Kind.Denotes σ (.bv w) (rotate r xs) u := by
  have hl := hx.1
  refine denotes_of_getD (by simp [rotate]; omega) fun j hj => ?_
  rw [hu j hj, ← denotes_getD hx, ← denotes_getD hx]
  simp only [rotate, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop, hl,
    List.getElem?_drop, List.getElem?_take]
  split <;> (try split) <;> first | rfl | omega

theorem un_denotes {xs : List Nat} {v : BitVec w} (op : UnOp) (hx : Kind.Denotes σ (.bv w) xs v) :
    Kind.Denotes σ (.bv w) (un op xs) (op.eval v) := by
  have hl := hx.1
  cases op with
  | not => exact not_denotes hx
  | rotateLeft n =>
      refine rotate_denotes hx fun j hj => ?_
      have := Nat.mod_lt n (show 0 < w by omega)
      rw [UnOp.eval, BitVec.getLsbD_rotateLeft, hl, show w - (w - n % w) = n % w by omega]
      split <;> simp [hj]
  | rotateRight n =>
      refine rotate_denotes hx fun j hj => ?_
      rw [UnOp.eval, BitVec.getLsbD_rotateRight, hl]
      split <;> simp [hj]

theorem append_denotes {xs ys : List Nat} {v : BitVec l} {u : BitVec r}
    (hx : Kind.Denotes σ (.bv l) xs v) (hy : Kind.Denotes σ (.bv r) ys u) :
    Kind.Denotes σ (.bv (l + r)) (ys ++ xs) (v ++ u) :=
  ⟨by rw [List.length_append, hx.1, hy.1, Nat.add_comm], by
    rw [bitsVal_append, hx.2, hy.2, hy.1, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt u.isLt, Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]⟩

theorem replicate_denotes {xs : List Nat} {v : BitVec w} (hx : Kind.Denotes σ (.bv w) xs v) :
    ∀ n, Kind.Denotes σ (.bv (w * n)) (List.replicate n xs).flatten (BitVec.replicate n v)
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => by
      have h := append_denotes (replicate_denotes hx n) hx
      refine ⟨by rw [Nat.mul_succ]; exact h.1, ?_⟩
      rw [List.replicate_succ, List.flatten_cons, BitVec.replicate_succ', BitVec.toNat_cast]
      exact h.2

/-! ### Bitwise and arithmetic operators -/

theorem zipBits_means {f : Nat → Nat → StateM Aig Nat} {op : Bool → Bool → Bool}
    (hf : ∀ a b, Means σ (f a b) fun r => Lit.eval σ r = op (Lit.eval σ a) (Lit.eval σ b)) :
    ∀ as bs : List Nat, Means σ (zipBits f as bs) fun r => r.length = min as.length bs.length ∧
      ∀ j, j < r.length →
        Lit.eval σ (r.getD j 0) = op (Lit.eval σ (as.getD j 0)) (Lit.eval σ (bs.getD j 0))
  | a :: as, b :: bs => .bind (hf a b) fun _ => .bind (zipBits_means hf as bs) fun _ =>
      .pure fun hr hh => ⟨by simp [hr.1, Nat.succ_min_succ], fun j hj => by
        cases j with
        | zero => simpa using hh
        | succ j => simpa using hr.2 j (by simpa using hj)⟩
  | [], _ => .pure (by simp)
  | _ :: _, [] => .pure (by simp)

/-- A bitwise operator of the gate `f`, on two words of the same width. -/
private theorem bitwise_means {f : Nat → Nat → StateM Aig Nat} {op : Bool → Bool → Bool}
    {g : BitVec w → BitVec w → BitVec w}
    (hf : ∀ a b, Means σ (f a b) fun r => Lit.eval σ r = op (Lit.eval σ a) (Lit.eval σ b))
    (hg : ∀ v u j, (g v u).getLsbD j = op (v.getLsbD j) (u.getLsbD j))
    (a b : List Nat) (v u : BitVec w) :
    Means σ (zipBits f a b) fun r => Kind.Denotes σ (.bv w) a v → Kind.Denotes σ (.bv w) b u →
      Kind.Denotes σ (.bv w) r (g v u) :=
  (zipBits_means hf a b).imp fun r h ha hb =>
    denotes_of_getD (by rw [h.1, ha.1, hb.1, Nat.min_self]) fun j hj => by
      rw [h.2 j (by rw [h.1, ha.1, hb.1, Nat.min_self]; exact hj), denotes_getD ha,
        denotes_getD hb, hg]

theorem bin_means (w : Nat) (op : BVBinOp) (a b : List Nat) (v u : BitVec w) :
    Means σ (bin w op a b) fun r => Kind.Denotes σ (.bv w) a v → Kind.Denotes σ (.bv w) b u →
      Kind.Denotes σ (.bv w) r (op.eval v u) := by
  cases op
  · exact bitwise_means (fun _ _ => mkAnd_means) (fun _ _ _ => BitVec.getLsbD_and) a b v u
  · exact bitwise_means (fun _ _ => mkOr_means) (fun _ _ _ => BitVec.getLsbD_or) a b v u
  · exact bitwise_means (fun _ _ => mkXor_means) (fun _ _ _ => BitVec.getLsbD_xor) a b v u
  · exact .bind (addBits_means a b 0) fun _ => .pure fun hs ha hb => ⟨length_fitBits _ _, by
      rw [bitsVal_fitBits, hs, ha.2, hb.2, Lit.eval_zero, Bool.toNat_false, Nat.add_zero]; rfl⟩
  · exact .bind (mulBits_means a b) fun _ => .pure fun hs ha hb => ⟨length_fitBits _ _, by
      rw [bitsVal_fitBits, hs, ha.2, hb.2]; rfl⟩
  · exact .bind (udivmod_means a b) fun _ => .pure fun hs ha hb => ⟨length_fitBits _ _, by
      rw [bitsVal_fitBits, hs.1, ha.2, hb.2, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]; rfl⟩
  · exact .bind (udivmod_means a b) fun _ => .pure fun hs ha hb => ⟨length_fitBits _ _, by
      rw [bitsVal_fitBits, hs.2, ha.2, hb.2, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.mod_le _ _) v.isLt)]; rfl⟩

/-! ### Shifts -/

theorem length_shlConst (k : Nat) (xs : List Nat) : (shlConst k xs).length = xs.length := by
  simp [shlConst]

theorem bitsVal_shlConst (k : Nat) (xs : List Nat) :
    bitsVal σ (shlConst k xs) = bitsVal σ xs * 2 ^ k % 2 ^ xs.length := by
  rw [shlConst, bitsVal_take, bitsVal_append, bitsVal_replicate_zero, Nat.zero_add,
    List.length_replicate]
  by_cases hk : k ≤ xs.length
  · rw [Nat.min_eq_left hk, Nat.mul_comm]
  · rw [Nat.min_eq_right (by omega), Nat.mul_mod_right,
      show k = xs.length + (k - xs.length) by omega, Nat.pow_add, Nat.mul_left_comm,
      Nat.mul_mod_right]

theorem length_shrConst (k : Nat) (xs : List Nat) : (shrConst k xs).length = xs.length := by
  simp [shrConst]; omega

theorem bitsVal_shrConst (k : Nat) (xs : List Nat) :
    bitsVal σ (shrConst k xs) = bitsVal σ xs / 2 ^ k := by
  rw [shrConst, bitsVal_append, bitsVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bitsVal_drop]

/-- A barrel shifter whose stage shifts by `k` act on the values of words of width `w` as `g`,
which composes additively, shifts by the amount's value. -/
theorem barrel_means {shift : Nat → List Nat → List Nat} {w : Nat} {g : Nat → Nat → Nat}
    (hlen : ∀ k xs, xs.length = w → (shift k xs).length = w)
    (hval : ∀ k xs, xs.length = w → bitsVal σ (shift k xs) = g (bitsVal σ xs) k)
    (hadd : ∀ v a b, g (g v a) b = g v (a + b)) (hzero : ∀ v, v < 2 ^ w → g v 0 = v) :
    ∀ (ys : List Nat) (j : Nat) (xs : List Nat), Means σ (barrel shift xs ys j) fun r =>
      xs.length = w → r.length = w ∧ bitsVal σ r = g (bitsVal σ xs) (2 ^ j * bitsVal σ ys)
  | [], j, xs => .pure fun hxs =>
      ⟨hxs, by rw [bitsVal_nil, Nat.mul_zero, hzero _ (hxs ▸ bitsVal_lt σ xs)]⟩
  | y :: ys, j, xs => .bind (muxBits_means y (shift (2 ^ j) xs) xs) fun m =>
      (barrel_means hlen hval hadd hzero ys (j + 1) m).imp fun r hr hm hxs => by
        have hml : m.length = w := by rw [hm.2, hlen _ _ hxs, hxs, Nat.max_self]
        obtain ⟨hrl, hrv⟩ := hr hml
        refine ⟨hrl, ?_⟩
        have hmv : bitsVal σ m = g (bitsVal σ xs) (2 ^ j * (Lit.eval σ y).toNat) := by
          rw [hm.1, hval _ _ hxs]
          cases Lit.eval σ y
          · rw [Bool.toNat_false, Nat.mul_zero, hzero _ (hxs ▸ bitsVal_lt σ xs)]; rfl
          · rw [Bool.toNat_true, Nat.mul_one]; rfl
        rw [hrv, hmv, hadd, bitsVal_cons, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]

theorem shl_means (xs ys : List Nat) (v : BitVec w) (u : BitVec n) :
    Means σ (barrel shlConst xs ys 0) fun r => Kind.Denotes σ (.bv w) xs v →
      Kind.Denotes σ (.bv n) ys u → Kind.Denotes σ (.bv w) r (v <<< u) :=
  (barrel_means (w := w) (g := fun v k => v * 2 ^ k % 2 ^ w)
    (fun k xs h => by rw [length_shlConst, h]) (fun k xs h => by rw [bitsVal_shlConst, h])
    (fun v a b => by simp only [Nat.mod_mul_mod, Nat.mul_assoc, Nat.pow_add])
    (fun v h => by simp [Nat.mod_eq_of_lt h]) ys 0 xs).imp fun r h hx hy => by
    obtain ⟨hl, hv⟩ := h hx.1
    refine ⟨hl, ?_⟩
    rw [hv, hx.2, hy.2, Nat.pow_zero, Nat.one_mul, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]

theorem shr_means (xs ys : List Nat) (v : BitVec w) (u : BitVec n) :
    Means σ (barrel shrConst xs ys 0) fun r => Kind.Denotes σ (.bv w) xs v →
      Kind.Denotes σ (.bv n) ys u → Kind.Denotes σ (.bv w) r (v >>> u) :=
  (barrel_means (w := w) (g := fun v k => v / 2 ^ k)
    (fun k xs h => by rw [length_shrConst, h]) (fun k xs _ => bitsVal_shrConst k xs)
    (fun v a b => by simp only [Nat.div_div_eq_div_mul, Nat.pow_add])
    (fun v _ => by simp) ys 0 xs).imp fun r h hx hy => by
    obtain ⟨hl, hv⟩ := h hx.1
    refine ⟨hl, ?_⟩
    rw [hv, hx.2, hy.2, Nat.pow_zero, Nat.one_mul, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem sshr_means (xs ys : List Nat) (v : BitVec w) (u : BitVec n) :
    Means σ (sshr xs ys) fun r => Kind.Denotes σ (.bv w) xs v → Kind.Denotes σ (.bv n) ys u →
      Kind.Denotes σ (.bv w) r (BitVec.sshiftRight' v u) :=
  .bind (shr_means xs ys v u) fun _ => .bind (shr_means (notBits xs) ys (~~~v) u) fun _ =>
    (muxBits_means _ _ _).imp fun r hr hng hpos hx hy => by
      have hp := hpos hx hy
      have hn := not_denotes (hng (not_denotes hx) hy)
      rw [denotes_getD hx, hx.1, ← BitVec.msb_eq_getLsbD_last] at hr
      refine ⟨by rw [hr.2, hn.1, hp.1, Nat.max_self], ?_⟩
      rw [hr.1, BitVec.sshiftRight']
      cases h : v.msb
      · rw [BitVec.sshiftRight_eq_of_msb_false h, ite_eq_right Bool.false_ne_true, hp.2]; rfl
      · rw [BitVec.sshiftRight_eq_of_msb_true h, ite_eq_left rfl, hn.2]; rfl

/-! ### Booleans and conditionals -/

theorem gate_means (g : Gate) (a b : Nat) :
    Means σ (gate g a b) fun r => Lit.eval σ r = g.eval (Lit.eval σ a) (Lit.eval σ b) := by
  cases g
  · exact mkAnd_means
  · exact mkXor_means
  · exact .bind mkXor_means fun _ => .pure fun h => by
      rw [eval_neg, h]; cases Lit.eval σ a <;> cases Lit.eval σ b <;> rfl
  · exact mkOr_means

theorem mux_means (k : Kind) (c : Nat) (t e : k.Lits) (b : Bool) (vt ve : k.denote) :
    Means σ (mux k c t e) fun r => Lit.eval σ c = b → k.Denotes σ t vt → k.Denotes σ e ve →
      k.Denotes σ r (bif b then vt else ve) := by
  cases k
  · exact (muxBits_means c t e).imp fun r h hc ht he => by
      refine ⟨by rw [h.2, ht.1, he.1, Nat.max_self], ?_⟩
      rw [h.1, hc]; cases b
      · exact he.2
      · exact ht.2
  · exact mkIte_means.imp fun r h hc ht he => by
      show Lit.eval σ r = _
      rw [h, hc]; cases b
      · exact he
      · exact ht
  · exact (Smv.SVal.mkIte_means c t e).imp fun r h hc ht he => by
      show r.eval σ = _
      rw [h, hc]; cases b
      · exact he
      · exact ht

/-! ### Integers -/

/-- A word of `n + 1` bits is its `n` low bits, less `2 ^ n` unless its top bit holds. -/
private theorem toInt_eq_low {t : Nat} {v : BitVec (n + 1)} (ht : v.toNat = t) :
    v.toInt =
      -2 ^ n + ((t % 2 ^ n : Nat) : Int) + ((2 ^ n * (!t.testBit n).toNat : Nat) : Int) := by
  have hmsb : v.msb = t.testBit n := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD, ht]; rfl
  have hlt := ht ▸ v.isLt
  rw [BitVec.toInt_eq_msb_cond, hmsb, ht]
  have hsplit := Nat.mod_add_div t (2 ^ n)
  have hq : t / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_succ]; exact hlt
  have hb : t / 2 ^ n = (t.testBit n).toNat := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : t / 2 ^ n = 0 ∨ t / 2 ^ n = 1 := by generalize t / 2 ^ n = q at hq; omega
    rcases this with h | h <;> simp [h]
  generalize t.testBit n = m at hb ⊢
  rw [hb] at hsplit
  have hr := Nat.mod_lt t (Nat.two_pow_pos n)
  generalize t % 2 ^ n = r at hsplit hr ⊢
  subst hsplit
  cases m <;> simp [Nat.pow_succ] <;> omega

theorem toIntVal_denotes {xs : List Nat} {v : BitVec w} (h : Kind.Denotes σ (.bv w) xs v) :
    Kind.Denotes σ (.num false) (toIntVal xs) v.toInt := by
  obtain ⟨hl, hv⟩ := h
  subst hl
  cases xs with
  | nil => exact (BitVec.toInt_zero_length v).symm ▸ rfl
  | cons x xs =>
    show Smv.SVal.eval σ (toIntVal (x :: xs)) = v.toInt
    rw [toInt_eq_low (n := xs.length) hv.symm]
    simp only [toIntVal, List.isEmpty_cons, Bool.false_eq_true, ite_false, Smv.SVal.eval,
      bitsVal_append, bitsVal_take, List.length_take, bitsVal_cons, bitsVal_nil, eval_neg,
      eval_getD, hv, List.length_cons, Nat.add_sub_cancel, Nat.min_eq_left (Nat.le_succ _),
      Nat.mul_zero, Nat.add_zero]
    push_cast
    omega

/-- `tmod` is negative exactly where `ediv` and `emod` correct `tdiv` and `tmod`. -/
private theorem tmod_neg_iff (a b : Int) : a.tmod b < 0 ↔ ¬ (0 ≤ a ∨ b ∣ a) := by
  have := @Int.tmod_nonneg a b
  have := Int.neg_tmod a b ▸ @Int.tmod_nonneg (-a) b
  rw [Int.dvd_iff_tmod_eq_zero]
  omega

theorem intBin_means (op : IntOp) (a b : Smv.SVal) (x y : Int) :
    Means σ (intBin op a b) fun r => Kind.Denotes σ (.num false) a x →
      Kind.Denotes σ (.num false) b y → Kind.Denotes σ (.num false) r (op.eval false x y) := by
  cases op
  · exact (Smv.SVal.mkAdd_means a b).imp fun r h ha hb => by
      show _ = _; rw [h, ha, hb]; rfl
  · exact (Smv.SVal.mkSub_means a b).imp fun r h ha hb => by
      show _ = _; rw [h, ha, hb]; rfl
  · exact (Smv.SVal.mkMul_means a b).imp fun r h ha hb => by
      show _ = _; rw [h, ha, hb]; rfl
  · refine .bind (Smv.SVal.mkDiv_means a b) fun q => .bind (Smv.SVal.mkMod_means a b) fun m =>
      .bind (Smv.SVal.mkLt_means _ _) fun _ => .bind (Smv.SVal.mkLt_means _ _) fun _ =>
      .bind (Smv.SVal.mkEq_means _ _) fun _ => .bind (Smv.SVal.mkIte_means _ _ _) fun _ =>
      .bind (Smv.SVal.mkIte_means _ _ _) fun _ => .bind (Smv.SVal.mkSub_means _ _) fun _ =>
      (Smv.SVal.mkIte_means _ _ _).imp fun r h hs hsg hz hbz hbn hneg hm hq ha hb => ?_
    change Smv.SVal.eval σ a = x at ha
    change Smv.SVal.eval σ b = y at hb
    show r.eval σ = x / y
    simp only [Smv.SVal.eval, bitsVal_nil, Int.natCast_zero, Int.add_zero] at *
    rw [h, hs, hsg, hz, hbz, hbn, hneg, hm, hq, ha, hb, Int.ediv_eq_tdiv]
    by_cases hc : x.tmod y < 0
    · rw [ite_eq_right ((tmod_neg_iff x y).mp hc)]
      simp only [hc, decide_true, ite_true]
      rcases Int.lt_trichotomy y 0 with hy | hy | hy
      · simp [hy, Int.sign_eq_neg_one_of_neg hy]
      · subst hy; simp
      · simp [show ¬ y < 0 by omega, show y ≠ 0 by omega, Int.sign_eq_one_of_pos hy]
    · rw [ite_eq_left (Classical.not_not.mp (mt (tmod_neg_iff x y).mpr hc))]
      simp [hc]
  · refine .bind (Smv.SVal.mkMod_means a b) fun m => .bind (Smv.SVal.mkLt_means _ _) fun _ =>
      .bind (Smv.SVal.mkAbs_means b) fun _ => .bind (Smv.SVal.mkAdd_means _ _) fun _ =>
      (Smv.SVal.mkIte_means _ _ _).imp fun r h hs habs hneg hm ha hb => ?_
    change Smv.SVal.eval σ a = x at ha
    change Smv.SVal.eval σ b = y at hb
    show r.eval σ = x % y
    simp only [Smv.SVal.eval, bitsVal_nil, Int.natCast_zero, Int.add_zero, Int.zero_add] at *
    rw [h, hs, habs.2, hneg, hm, ha, hb, Int.emod_eq_tmod]
    by_cases hc : x.tmod y < 0
    · rw [ite_eq_right ((tmod_neg_iff x y).mp hc)]
      simp [hc]
    · rw [ite_eq_left (Classical.not_not.mp (mt (tmod_neg_iff x y).mpr hc))]
      simp [hc]
  · exact .bind (Smv.SVal.mkLe_means a b) fun _ => (Smv.SVal.mkIte_means _ _ _).imp
      fun r h hc ha hb => by
        change r.eval σ = min x y
        rw [h, hc, ha, hb, Int.min_def]; by_cases x ≤ y <;> simp [Num.toInt, *]
  · exact .bind (Smv.SVal.mkLe_means a b) fun _ => (Smv.SVal.mkIte_means _ _ _).imp
      fun r h hc ha hb => by
        change r.eval σ = max x y
        rw [h, hc, ha, hb, Int.max_def]; by_cases x ≤ y <;> simp [Num.toInt, *]

/-- On `Nat`, the integer operators on the casts, but for `-`, which stops at `0`. -/
theorem ibin_means (nat : Bool) (op : IntOp) (a b : Smv.SVal) (x y : Num nat) :
    Means σ (ibin nat op a b) fun r => Kind.Denotes σ (.num nat) a x →
      Kind.Denotes σ (.num nat) b y → Kind.Denotes σ (.num nat) r (op.eval nat x y) := by
  cases nat
  · cases op <;> exact intBin_means _ a b x y
  · cases op
    case sub =>
      exact .bind (Smv.SVal.mkLt_means a b) fun _ => .bind (Smv.SVal.mkSub_means a b) fun _ =>
        (Smv.SVal.mkIte_means _ _ _).imp fun r h hs hc ha hb => by
          change Smv.SVal.eval σ a = (x : Int) at ha
          change Smv.SVal.eval σ b = (y : Int) at hb
          change r.eval σ = ((x - y : Nat) : Int)
          rw [h, hc, hs, ha, hb]
          simp only [Smv.SVal.eval, bitsVal_nil, Int.natCast_zero, Int.add_zero, decide_eq_true_eq]
          split <;> omega
    all_goals
      unfold ibin
      apply Means.imp (intBin_means _ a b x y)
      intro r h ha hb
      have : r.eval σ = _ := h ha hb
      show r.eval σ = _
      rw [this]; simp [IntOp.eval, Num.toInt] <;> omega

theorem icmp_means (nat : Bool) (op : CmpOp) (a b : Smv.SVal) (x y : Num nat) :
    Means σ (icmp op a b) fun r => Kind.Denotes σ (.num nat) a x →
      Kind.Denotes σ (.num nat) b y → Kind.Denotes σ .bool r (op.eval nat x y) := by
  cases op
  · exact (Smv.SVal.mkLt_means a b).imp fun r h ha hb => by
      show Lit.eval σ r = _; rw [h, ha, hb]; cases nat <;> simp [CmpOp.eval, Num.toInt] <;> rfl
  · exact (Smv.SVal.mkLe_means a b).imp fun r h ha hb => by
      show Lit.eval σ r = _; rw [h, ha, hb]; cases nat <;> simp [CmpOp.eval, Num.toInt] <;> rfl
  · exact (Smv.SVal.mkEq_means a b).imp fun r h ha hb => by
      show Lit.eval σ r = _; rw [h, ha, hb]
      cases nat <;> simp [CmpOp.eval, Num.toInt, Int.natCast_inj] <;> rfl

theorem ofInt_means (w : Nat) (a : Smv.SVal) (x : Int) :
    Means σ (ofInt w a) fun r => Kind.Denotes σ (.num false) a x →
      Kind.Denotes σ (.bv w) r (BitVec.ofInt w x) :=
  .bind (addConst_means _ _) fun _ => .pure fun h ha => by
    refine ⟨length_fitBits _ _, ?_⟩
    change a.offset + (bitsVal σ a.bits : Int) = x at ha
    rw [bitsVal_fitBits, h, bitsVal_fitBits, BitVec.toNat_ofInt, ← ha]
    have hp : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
    rw [Int.natCast_pow] at hp ⊢
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_emod, Int.natCast_add,
      Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_pow]
    push_cast
    rw [Int.add_emod a.offset, Int.add_comm (a.offset % _)]

end Blast

/-! ## Terms -/

/-- The shared nodes built so far, by id, with their literals. -/
abbrev Cache (nS nI : Nat) := Std.HashMap Nat ((k : Kind) × Term nS nI k × k.Lits)

/-- Every node of the cache has literals that denote its value. -/
def Cache.Ok (σ : Nat → Bool) (s : BitVec nS) (i : BitVec nI) (c : Cache nS nI) : Prop :=
  ∀ (id : Nat) (e : (k : Kind) × Term nS nI k × k.Lits), c[id]? = some e →
    e.1.Denotes σ e.2.2 (e.2.1.eval s i)

/-- The literals the cache holds for the node `x` with id `id`: a node is compared by pointer
first, so that a shared node compares in constant time. -/
def Cache.find? (c : Cache nS nI) (id : Nat) (x : Term nS nI k) : Option k.Lits :=
  match c[id]? with
  | some ⟨k', y, r⟩ =>
    if h : k' = k then
      match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) (h ▸ y) x fun _ => inferInstance with
      | isTrue _ => some (h ▸ r)
      | isFalse _ => none
    else none
  | none => none

theorem Cache.find?_spec {σ : Nat → Bool} {s : BitVec nS} {i : BitVec nI} {c : Cache nS nI}
    {id : Nat} {x : Term nS nI k} {r : k.Lits} (ok : c.Ok σ s i) (h : c.find? id x = some r) :
    k.Denotes σ r (x.eval s i) := by
  unfold find? at h
  split at h <;> (try split at h) <;> (try split at h) <;> cases h
  next he hk _ hy _ => subst hk; cases hy; exact ok _ _ he

/-- Gates built with a cache of shared nodes. -/
abbrev BlastM (nS nI : Nat) := StateT (Cache nS nI) (StateM Aig)

/-- `Means` with a cache: from a cache whose nodes denote their values, `x` builds a result with
`P` and such a cache. -/
def MeansC (σ : Nat → Bool) (s : BitVec nS) (i : BitVec nI) (x : BlastM nS nI α)
    (P : α → Prop) : Prop :=
  ∀ c, Means σ (x c) fun r => c.Ok σ s i → P r.1 ∧ r.2.Ok σ s i

namespace MeansC

variable {σ : Nat → Bool} {s : BitVec nS} {i : BitVec nI}

theorem pure {P : α → Prop} {a : α} (h : P a) : MeansC σ s i (pure a) P :=
  fun _ => .pure fun ok => ⟨h, ok⟩

theorem lift {x : StateM Aig α} {P : α → Prop} (hx : Means σ x P) :
    MeansC σ s i (StateT.lift x) P :=
  fun _ => .bind hx fun _ => .pure fun h ok => ⟨h, ok⟩

theorem bind {x : BlastM nS nI α} {f : α → BlastM nS nI β} {P : α → Prop} {Q : β → Prop}
    (hx : MeansC σ s i x P) (hf : ∀ a, MeansC σ s i (f a) fun b => P a → Q b) :
    MeansC σ s i (x >>= f) Q :=
  fun c => .bind (hx c) fun r => (hf r.1 r.2).imp fun _ h hx ok =>
    have ⟨hp, ok⟩ := hx ok
    have ⟨hq, ok⟩ := h ok
    ⟨hq hp, ok⟩

/-- `f` on each element, with `Pairs` of their meanings. -/
theorem mapM {f : α → BlastM nS nI β} {P : α → β → Prop} (hf : ∀ a, MeansC σ s i (f a) (P a)) :
    ∀ as : List α, MeansC σ s i (as.mapM f) (Pairs P as)
  | [] => .pure .nil
  | a :: as => by
      rw [List.mapM_cons]
      exact .bind (hf a) fun _ => .bind (mapM hf as) fun _ => .pure fun hs ha => .cons ha hs

end MeansC

/-- The literals of `t`, built on the `Aig`, for the state literals `sl` and the input literals
`il`. -/
def Term.blast (sl il : List Nat) : {k : Kind} → Term nS nI k → BlastM nS nI k.Lits
  | _, .state => pure sl
  | _, .input => pure il
  | _, .const (w := w) v => pure (fixedBits w v.toNat)
  | _, .extract start len x => do return Blast.extract start len (← x.blast sl il)
  | _, .bin (w := w) x op y => do Blast.bin w op (← x.blast sl il) (← y.blast sl il)
  | _, .un op x => do return Blast.un op (← x.blast sl il)
  | _, .append x y _ => do
      let xs ← x.blast sl il
      return (← y.blast sl il) ++ xs
  | _, .replicate n x _ => do return (List.replicate n (← x.blast sl il)).flatten
  | _, .shiftLeft x y => do Blast.barrel Blast.shlConst (← x.blast sl il) (← y.blast sl il) 0
  | _, .shiftRight x y => do Blast.barrel Blast.shrConst (← x.blast sl il) (← y.blast sl il) 0
  | _, .arithShiftRight x y => do Blast.sshr (← x.blast sl il) (← y.blast sl il)
  | _, .ite (ty := k) c t e => do Blast.mux k (← c.blast sl il) (← t.blast sl il) (← e.blast sl il)
  | _, .bconst b => pure (constLit b)
  | _, .not x => do return Aig.neg (← x.blast sl il)
  | _, .gate g x y => do Blast.gate g (← x.blast sl il) (← y.blast sl il)
  | _, .eq x y => do eqBits (← x.blast sl il) (← y.blast sl il)
  | _, .ult x y => do ltBits (← x.blast sl il) (← y.blast sl il) 0
  | _, .getLsbD x k => do return (← x.blast sl il).getD k 0
  | _, .toInt x => do return Blast.toIntVal (← x.blast sl il)
  | _, .toNat x => do return ⟨0, ← x.blast sl il⟩
  | _, .cast x => x.blast sl il
  | _, .nconst v => pure ⟨v, []⟩
  | _, .iconst v => pure ⟨v, []⟩
  | _, .ibin (nat := nat) x op y => do Blast.ibin nat op (← x.blast sl il) (← y.blast sl il)
  | _, .ineg x => do return (← x.blast sl il).negate
  | _, .ofInt w x => do Blast.ofInt w (← x.blast sl il)
  | _, .ofNat w x => do Blast.ofInt w (← x.blast sl il)
  | _, .icmp op x y => do Blast.icmp op (← x.blast sl il) (← y.blast sl il)
  | k, .share id x => fun c =>
      match c.find? id x with
      | some r => pure (r, c)
      | none => do
        let (r, c) ← x.blast sl il c
        return (r, c.insert id ⟨k, x, r⟩)

/-- In a valuation sound for the result, the literals of `t` denote its value, when the state and
input literals denote the state and the input. -/
theorem Term.blast_means {σ : Nat → Bool} {sl il : List Nat} {s : BitVec nS} {i : BitVec nI}
    (hs : Kind.Denotes σ (.bv nS) sl s) (hi : Kind.Denotes σ (.bv nI) il i) {k : Kind}
    (t : Term nS nI k) : MeansC σ s i (t.blast sl il) fun r => k.Denotes σ r (t.eval s i) := by
  induction t with
  | state => exact .pure hs
  | input => exact .pure hi
  | const v =>
      exact .pure ⟨length_fixedBits _ _, by rw [bitsVal_fixedBits, Nat.mod_eq_of_lt v.isLt]; rfl⟩
  | extract start len x ihx => exact .bind ihx fun _ => .pure fun hx => Blast.extract_denotes _ _ hx
  | bin x op y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.bin_means _ op _ _ _ _).imp fun _ h hy hx => h hx hy
  | un op x ihx => exact .bind ihx fun _ => .pure fun hx => Blast.un_denotes op hx
  | append x y h ihx ihy =>
      subst h
      exact .bind ihx fun _ => .bind ihy fun _ => .pure fun hy hx => Blast.append_denotes hx hy
  | replicate n x h ihx =>
      subst h
      exact .bind ihx fun _ => .pure fun hx => Blast.replicate_denotes hx n
  | shiftLeft x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.shl_means _ _ _ _).imp fun _ h hy hx => h hx hy
  | shiftRight x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.shr_means _ _ _ _).imp fun _ h hy hx => h hx hy
  | arithShiftRight x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.sshr_means _ _ _ _).imp fun _ h hy hx => h hx hy
  | ite c t e ihc iht ihe =>
      exact .bind ihc fun _ => .bind iht fun _ => .bind ihe fun _ =>
        .lift <| (Blast.mux_means _ _ _ _ _ _ _).imp fun _ h he ht hc => h hc ht he
  | bconst b => exact .pure (eval_constLit σ b)
  | not x ihx =>
      exact .bind ihx fun _ => .pure fun hx => by
        show Lit.eval σ _ = _
        rw [eval_neg, hx]; rfl
  | gate g x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.gate_means g _ _).imp fun _ h hy hx => by
          show Lit.eval σ _ = _
          rw [h, hx, hy]; rfl
  | eq x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (eqBits_means _ _).imp fun _ h hy hx => by
          show Lit.eval σ _ = (x.eval s i == y.eval s i)
          rw [h, hx.2, hy.2]
          exact Bool.eq_iff_iff.mpr (by simp [BitVec.toNat_eq])
  | ult x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (ltBits_means _ _).imp fun _ h hy hx => by
          show Lit.eval σ _ = _
          rw [h, hx.2, hy.2]; rfl
  | getLsbD x k ihx => exact .bind ihx fun _ => .pure fun hx => Blast.denotes_getD hx k
  | toInt x ihx => exact .bind ihx fun _ => .pure fun hx => Blast.toIntVal_denotes hx
  | toNat x ihx =>
    exact .bind ihx fun _ => .pure fun hx => (Int.zero_add _).trans (congrArg _ hx.2)
  | cast x ihx => exact ihx
  | nconst v | iconst v => exact .pure (by simp [Kind.Denotes, Smv.SVal.eval]; rfl)
  | ibin x op y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.ibin_means _ op _ _ _ _).imp fun _ h hy hx => h hx hy
  | ineg x ihx =>
      exact .bind ihx fun _ => .pure fun hx => by
        show Smv.SVal.eval _ _ = _
        rw [Smv.SVal.eval_negate, hx]; rfl
  | ofInt w x ihx =>
      exact .bind ihx fun _ => .lift <| (Blast.ofInt_means w _ _).imp fun _ h hx => h hx
  | ofNat w x ihx =>
      exact .bind ihx fun _ => .lift <| (Blast.ofInt_means w _ _).imp fun _ h hx => by
        have := h hx
        rwa [BitVec.ofInt_natCast] at this
  | icmp op x y ihx ihy =>
      exact .bind ihx fun _ => .bind ihy fun _ =>
        .lift <| (Blast.icmp_means _ op _ _ _ _).imp fun _ h hy hx => h hx hy
  | share id x ihx =>
      intro c
      simp only [Term.blast]
      split
      · next r hr => exact .pure fun ok => ⟨Cache.find?_spec (x := x) ok hr, ok⟩
      · exact .bind (ihx c) fun _ => .pure fun h ok =>
          have ⟨hx, ok⟩ := h ok
          ⟨hx, fun id' e he => by
            rw [Std.HashMap.getElem?_insert] at he
            split at he
            · cases he; exact hx
            · exact ok id' e he⟩

end MCHammer.Machine
