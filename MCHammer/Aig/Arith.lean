module

public import MCHammer.Aig

@[expose] public section

/-!
# Unsigned arithmetic on an `Aig`

Numbers are lists of literals, least significant bit first: `bitsVal σ ls` is the number that `ls`
denotes in `σ`, and lists of different lengths are zero-extended. The circuits follow
`bv_decide`'s bit-blaster: ripple-carry adders whose full adders share `a ⊕ b` between sum and
carry (`addBits`), comparison by a carry chain of majority gates (`ltBits`: four gates a bit, where
`bv_decide`'s carry chain takes six), multiplication by shifting and adding over the operand with
more constant bits (`mulBest`, as `blastMul` orders its operands), and restoring division
(`udivmod`). Constant inputs are literals `0` and `1`, which `mkAnd` folds away, so adding or
comparing with a constant costs about one gate per bit (`addConst`, `subConst`), and dividing by a
constant power of two folds to a shift. Every builder has one `Means` lemma.
-/

namespace MCHammer

open Aiger

namespace Aig

variable {σ : Nat → Bool}

/-! ## Values of literal lists -/

/-- Appending a low bit `b` to `v`, then reducing modulo `2 * 2 ^ n`. -/
private theorem mod_two_mul {b : Nat} (hb : b ≤ 1) (v n : Nat) :
    (b + 2 * v) % (2 ^ n * 2) = b + 2 * (v % 2 ^ n) := by
  have hr := Nat.mod_lt v (Nat.two_pow_pos n)
  have hd := Nat.mod_add_div v (2 ^ n)
  rw [show b + 2 * v = (b + 2 * (v % 2 ^ n)) + (2 ^ n * 2) * (v / 2 ^ n) by
    rw [Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The literal of a truth value. -/
def constLit (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem eval_constLit (σ : Nat → Bool) (b : Bool) : Lit.eval σ (constLit b) = b := by
  cases b <;> simp [constLit]

/-- The unsigned number that `ls` denotes, least significant bit first. -/
def bitsVal (σ : Nat → Bool) : List Nat → Nat
  | [] => 0
  | l :: ls => (Lit.eval σ l).toNat + 2 * bitsVal σ ls

@[simp] theorem bitsVal_nil (σ : Nat → Bool) : bitsVal σ [] = 0 := rfl

@[simp] theorem bitsVal_cons (σ : Nat → Bool) (l : Nat) (ls : List Nat) :
    bitsVal σ (l :: ls) = (Lit.eval σ l).toNat + 2 * bitsVal σ ls := rfl

theorem bitsVal_lt (σ : Nat → Bool) : ∀ ls : List Nat, bitsVal σ ls < 2 ^ ls.length
  | [] => by simp
  | l :: ls => by
      have := bitsVal_lt σ ls
      have := Bool.toNat_le (Lit.eval σ l)
      simp only [bitsVal_cons, List.length_cons, Nat.pow_succ]; omega

theorem bitsVal_append (σ : Nat → Bool) : ∀ a b : List Nat,
    bitsVal σ (a ++ b) = bitsVal σ a + 2 ^ a.length * bitsVal σ b
  | [], b => by simp
  | l :: a, b => by
      simp only [List.cons_append, bitsVal_cons, bitsVal_append σ a b, List.length_cons,
        Nat.pow_succ]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ a.length)]; omega

theorem bitsVal_replicate_zero (σ : Nat → Bool) :
    ∀ n, bitsVal σ (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, bitsVal_replicate_zero σ n]

theorem bitsVal_take (σ : Nat → Bool) : ∀ (ls : List Nat) (n : Nat),
    bitsVal σ (ls.take n) = bitsVal σ ls % 2 ^ n
  | [], n => by simp
  | l :: ls, 0 => by simp [Nat.mod_one]
  | l :: ls, n + 1 => by
      simp only [List.take_succ_cons, bitsVal_cons, bitsVal_take σ ls n, Nat.pow_succ]
      exact (mod_two_mul (Bool.toNat_le _) _ _).symm

theorem bitsVal_drop (σ : Nat → Bool) : ∀ (ls : List Nat) (n : Nat),
    bitsVal σ (ls.drop n) = bitsVal σ ls / 2 ^ n
  | [], n => by simp
  | l :: ls, 0 => by simp
  | l :: ls, n + 1 => by
      simp only [List.drop_succ_cons, bitsVal_drop σ ls n, bitsVal_cons, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ n) 2, ← Nat.div_div_eq_div_mul]
      have := Bool.toNat_le (Lit.eval σ l)
      congr 1; omega

/-- Bit `i` of a list, zero beyond its end, has the value of bit `i` of its number. -/
theorem eval_getD (σ : Nat → Bool) : ∀ (ls : List Nat) (i : Nat),
    Lit.eval σ (ls.getD i 0) = (bitsVal σ ls).testBit i
  | [], i => by simp
  | l :: ls, 0 => by
      simp only [List.getD_cons_zero, bitsVal_cons, Nat.testBit_zero]
      cases Lit.eval σ l <;> simp [Nat.add_mul_mod_self_left]
  | l :: ls, i + 1 => by
      simp only [List.getD_cons_succ, bitsVal_cons, Nat.testBit_succ, eval_getD σ ls i]
      have := Bool.toNat_le (Lit.eval σ l)
      congr 1; omega

/-- Literals whose values are the bits of `n` denote `n`. -/
theorem bitsVal_eq_of_testBit {ls : List Nat} {n : Nat} (hn : n < 2 ^ ls.length)
    (h : ∀ j (hj : j < ls.length), Lit.eval σ ls[j] = n.testBit j) : bitsVal σ ls = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < ls.length
  · rw [← eval_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      h j hj]
  · have hp : 2 ^ ls.length ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitsVal_lt σ ls) hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn hp)]

/-- Some literal of a list is true exactly when its number is nonzero. -/
theorem any_eq_bitsVal_ne (σ : Nat → Bool) : ∀ ls : List Nat,
    ls.any (Lit.eval σ) = (bitsVal σ ls != 0)
  | [] => rfl
  | l :: ls => by
      simp only [List.any_cons, any_eq_bitsVal_ne σ ls, bitsVal_cons]
      cases Lit.eval σ l <;> grind

/-- The value of a list as the sum of its bits' contributions, its first bit at position `n`. -/
theorem bitsVal_eq_sum (σ : Nat → Bool) : ∀ (ls : List Nat) (n : Nat),
    ((ls.zipIdx n).map fun p => (Lit.eval σ p.1).toNat * 2 ^ p.2).sum = 2 ^ n * bitsVal σ ls
  | [], _ => by simp
  | l :: ls, n => by
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, bitsVal_eq_sum σ ls (n + 1),
        bitsVal_cons, Nat.pow_succ]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (Lit.eval σ l).toNat]

/-- Exactly `n` binary digits of `k`. -/
def fixedBits : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => constLit (k % 2 == 1) :: fixedBits n (k / 2)

@[simp] theorem length_fixedBits : ∀ n k, (fixedBits n k).length = n
  | 0, _ => rfl
  | n + 1, k => by simp [fixedBits, length_fixedBits n (k / 2)]

theorem bitsVal_fixedBits (σ : Nat → Bool) :
    ∀ n k, bitsVal σ (fixedBits n k) = k % 2 ^ n
  | 0, k => by simp [fixedBits, Nat.mod_one]
  | n + 1, k => by
      rw [fixedBits, bitsVal_cons, eval_constLit, bitsVal_fixedBits σ n (k / 2), Nat.pow_succ]
      have hk := Nat.mod_add_div k 2
      have h := mod_two_mul (b := k % 2) (by omega) (k / 2) n
      rw [show k % 2 + 2 * (k / 2) = k by omega] at h
      rw [h]
      cases hk2 : k % 2 == 1 <;> simp at hk2 <;> simp <;> omega

/-- The binary digits of `k`, without leading zeros. -/
def natBits (k : Nat) : List Nat := if k = 0 then [] else fixedBits (k.log2 + 1) k

@[simp] theorem bitsVal_natBits (σ : Nat → Bool) (k : Nat) : bitsVal σ (natBits k) = k := by
  unfold natBits
  split
  · simp_all
  · rw [bitsVal_fixedBits, Nat.mod_eq_of_lt Nat.lt_log2_self]

/-- `ls` cut or zero-extended to exactly `n` bits. -/
def fitBits (n : Nat) (ls : List Nat) : List Nat :=
  (ls ++ List.replicate (n - ls.length) 0).take n

@[simp] theorem length_fitBits (n : Nat) (ls : List Nat) : (fitBits n ls).length = n := by
  simp [fitBits]; omega

theorem bitsVal_fitBits (σ : Nat → Bool) (n : Nat) (ls : List Nat) :
    bitsVal σ (fitBits n ls) = bitsVal σ ls % 2 ^ n := by
  rw [fitBits, bitsVal_take, bitsVal_append, bitsVal_replicate_zero, Nat.mul_zero, Nat.add_zero]

/-- The complement of every bit. -/
def notBits (ls : List Nat) : List Nat := ls.map neg

theorem bitsVal_notBits (σ : Nat → Bool) : ∀ ls : List Nat,
    bitsVal σ (notBits ls) = 2 ^ ls.length - 1 - bitsVal σ ls
  | [] => rfl
  | l :: ls => by
      have h := bitsVal_notBits σ ls
      simp only [notBits, List.map_cons] at h ⊢
      have := bitsVal_lt σ ls
      simp only [bitsVal_cons, eval_neg, h, List.length_cons, Nat.pow_succ]
      have : 1 ≤ 2 ^ ls.length := Nat.one_le_two_pow
      cases Lit.eval σ l <;> simp <;> omega

/-- `ls` without its leading zero literals. -/
def trim : List Nat → List Nat
  | [] => []
  | l :: ls =>
      match trim ls with
      | [] => if l = 0 then [] else [l]
      | r => l :: r

@[simp] theorem bitsVal_trim (σ : Nat → Bool) :
    ∀ ls : List Nat, bitsVal σ (trim ls) = bitsVal σ ls
  | [] => rfl
  | l :: ls => by
      have ih := bitsVal_trim σ ls
      simp only [trim]
      split
      next h =>
        rw [h] at ih
        split
        · subst_vars; simp [← ih]
        · simp [← ih]
      · simp [ih]

/-! ## Arithmetic -/

/-- `l ∧ b` for every literal `l`. -/
def andEach (b : Nat) : List Nat → StateM Aig (List Nat)
  | [] => pure []
  | l :: ls => do
      let h ← mkAnd l b
      return h :: (← andEach b ls)

private theorem andEach_means (b : Nat) : ∀ ls : List Nat, Means σ (andEach b ls) fun r =>
    bitsVal σ r = if Lit.eval σ b then bitsVal σ ls else 0
  | [] => .pure (by simp)
  | l :: ls => .bind mkAnd_means fun _ => .bind (andEach_means b ls) fun _ => .pure fun hr hh => by
      rw [bitsVal_cons, hr, hh]; cases Lit.eval σ b <;> simp

/-- `a = b` as numbers. -/
def eqBits : List Nat → List Nat → StateM Aig Nat
  | [], bs | bs, [] => do return neg (← any bs)
  | a :: as, b :: bs => do
      let r ← eqBits as bs
      let e ← mkXor a b
      mkAnd (neg e) r

theorem eqBits_means : ∀ a b : List Nat, Means σ (eqBits a b) fun r =>
    Lit.eval σ r = decide (bitsVal σ a = bitsVal σ b)
  | [], b => .bind any_means fun _ => .pure fun h => by
      rw [eval_neg, h, any_eq_bitsVal_ne, Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq, bitsVal_nil]
      omega
  | a :: as, [] => .bind any_means fun _ => .pure fun h => by
      rw [eval_neg, h, any_eq_bitsVal_ne, Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq, bitsVal_nil]
  | a :: as, b :: bs => .bind (eqBits_means as bs) fun _ => .bind mkXor_means fun _ =>
      mkAnd_means.imp fun _ h he hr => by
        rw [h, eval_neg, he, hr, Bool.eq_iff_iff, decide_eq_true_eq]
        simp only [bitsVal_cons, Bool.and_eq_true, decide_eq_true_eq]
        cases Lit.eval σ a <;> cases Lit.eval σ b <;> simp <;> omega

/-- `a + c` for a carry literal `c`. -/
def incBits : List Nat → Nat → StateM Aig (List Nat)
  | [], c => pure [c]
  | a :: as, c => do
      let s ← mkXor a c
      let c ← mkAnd a c
      return s :: (← incBits as c)

private theorem incBits_means : ∀ (a : List Nat) (c : Nat), Means σ (incBits a c) fun r =>
    bitsVal σ r = bitsVal σ a + (Lit.eval σ c).toNat
  | [], c => .pure (by simp)
  | a :: as, c => .bind mkXor_means fun _ => .bind mkAnd_means fun _ =>
      .bind (incBits_means as _) fun _ => .pure fun hr hc hs => by
        rw [bitsVal_cons, hr, hc, hs, bitsVal_cons]
        cases Lit.eval σ a <;> cases Lit.eval σ c <;> simp <;> omega

/-- `a + b + c` with a ripple-carry adder. -/
def addBits : List Nat → List Nat → Nat → StateM Aig (List Nat)
  | [], b, c | b, [], c => incBits b c
  | a :: as, b :: bs, c => do
      let t ← mkXor a b
      let s ← mkXor t c
      let g ← mkAnd a b
      let p ← mkAnd t c
      let c ← mkOr g p
      return s :: (← addBits as bs c)

theorem addBits_means : ∀ (a b : List Nat) (c : Nat), Means σ (addBits a b c) fun r =>
    bitsVal σ r = bitsVal σ a + bitsVal σ b + (Lit.eval σ c).toNat
  | [], b, c => (incBits_means b c).imp fun _ h => by simp [h]
  | a :: as, [], c => (incBits_means _ c).imp fun _ h => by simp [h]
  | a :: as, b :: bs, c => .bind mkXor_means fun _ => .bind mkXor_means fun _ =>
      .bind mkAnd_means fun _ => .bind mkAnd_means fun _ => .bind mkOr_means fun _ =>
      .bind (addBits_means as bs _) fun _ => .pure fun hr hc hp hg hs ht => by
        rw [bitsVal_cons, hr, hc, hp, hg, hs, ht, bitsVal_cons, bitsVal_cons]
        cases Lit.eval σ a <;> cases Lit.eval σ b <;> cases Lit.eval σ c <;> simp <;> omega

/-- The majority of three literals. -/
def mkMaj (a b c : Nat) : StateM Aig Nat := do
  let p ← mkAnd a b
  let q ← mkOr a b
  let r ← mkAnd c q
  mkOr p r

private theorem mkMaj_means {a b c : Nat} : Means σ (mkMaj a b c) fun r => Lit.eval σ r =
    ((Lit.eval σ a && Lit.eval σ b) || (Lit.eval σ c && (Lit.eval σ a || Lit.eval σ b))) :=
  .bind mkAnd_means fun _ => .bind mkOr_means fun _ => .bind mkAnd_means fun _ =>
    mkOr_means.imp fun _ h hr hq hp => by rw [h, hr, hq, hp]

/-- `0 < b`, or `0 ≤ b` when `acc` holds. -/
def ltZero : List Nat → Nat → StateM Aig Nat
  | [], acc => pure acc
  | b :: bs, acc => do ltZero bs (← mkOr b acc)

private theorem ltZero_means : ∀ (b : List Nat) (acc : Nat), Means σ (ltZero b acc) fun r =>
    Lit.eval σ r = decide (1 ≤ 2 * bitsVal σ b + (Lit.eval σ acc).toNat)
  | [], acc => .pure (by simp only [bitsVal_nil]; cases Lit.eval σ acc <;> simp)
  | b :: bs, acc => .bind mkOr_means fun _ => (ltZero_means bs _).imp fun _ h ha => by
      rw [h, ha, decide_eq_decide]
      simp only [bitsVal_cons]
      cases Lit.eval σ b <;> cases Lit.eval σ acc <;> simp <;> omega

/-- `a < b`, or `a ≤ b` when `acc` holds: the carry chain of `a - b`. -/
def ltBits : List Nat → List Nat → Nat → StateM Aig Nat
  | [], bs, acc => ltZero bs acc
  | a :: as, [], acc => do ltBits as [] (← mkAnd (neg a) acc)
  | a :: as, b :: bs, acc => do ltBits as bs (← mkMaj (neg a) b acc)

private theorem ltBits_means_acc : ∀ (a b : List Nat) (acc : Nat), Means σ (ltBits a b acc)
    fun r => Lit.eval σ r = decide (2 * bitsVal σ a + 1 ≤ 2 * bitsVal σ b + (Lit.eval σ acc).toNat)
  | [], b, acc => (ltZero_means b acc).imp fun _ h => by simp [h]
  | a :: as, [], acc => .bind mkAnd_means fun _ => (ltBits_means_acc as [] _).imp fun _ h ha => by
      rw [h, ha, eval_neg, decide_eq_decide]
      simp only [bitsVal_nil, bitsVal_cons]
      cases Lit.eval σ a <;> cases Lit.eval σ acc <;> simp <;> omega
  | a :: as, b :: bs, acc =>
      .bind mkMaj_means fun _ => (ltBits_means_acc as bs _).imp fun _ h ha => by
        rw [h, ha, eval_neg, decide_eq_decide]
        simp only [bitsVal_cons]
        cases Lit.eval σ a <;> cases Lit.eval σ b <;> cases Lit.eval σ acc <;> simp <;> omega

theorem ltBits_means (a b : List Nat) : Means σ (ltBits a b 0) fun r =>
    Lit.eval σ r = decide (bitsVal σ a < bitsVal σ b) :=
  (ltBits_means_acc a b 0).imp fun _ h => by
    rw [h, Lit.eval_zero]; simp only [Bool.toNat_false, Nat.add_zero, decide_eq_decide]; omega

/-- `c ? a : b` bit by bit. -/
def muxBits (c : Nat) : List Nat → List Nat → StateM Aig (List Nat)
  | [], [] => pure []
  | [], b :: bs => do return (← mkIte c 0 b) :: (← muxBits c [] bs)
  | a :: as, [] => do return (← mkIte c a 0) :: (← muxBits c as [])
  | a :: as, b :: bs => do return (← mkIte c a b) :: (← muxBits c as bs)

theorem muxBits_means (c : Nat) (a b : List Nat) : Means σ (muxBits c a b) fun r =>
    bitsVal σ r = (if Lit.eval σ c then bitsVal σ a else bitsVal σ b) ∧
      r.length = max a.length b.length := by
  fun_induction muxBits c a b with
  | case1 => exact .pure (by simp)
  | case2 | case3 | case4 =>
      exact .bind mkIte_means fun _ => .bind ‹_› fun _ => .pure fun hr hh => by
        rw [bitsVal_cons, hr.1, hh, List.length_cons, hr.2]
        cases Lit.eval σ c <;> simp [Nat.succ_max_succ]

/-- `a * b` by shifting and adding. -/
def mulBits (a : List Nat) : List Nat → StateM Aig (List Nat)
  | [] => pure []
  | b :: bs => do
      let p ← andEach b a
      let r ← mulBits a bs
      return trim (← addBits p (0 :: r) 0)

theorem mulBits_means (a : List Nat) : ∀ b : List Nat, Means σ (mulBits a b) fun r =>
    bitsVal σ r = bitsVal σ a * bitsVal σ b
  | [] => .pure (by simp)
  | b :: bs => .bind (andEach_means b a) fun _ => .bind (mulBits_means a bs) fun _ =>
      .bind (addBits_means _ _ _) fun _ => .pure fun hs hr hp => by
        rw [bitsVal_trim, hs, hp, bitsVal_cons, hr, Lit.eval_zero, bitsVal_cons]
        cases Lit.eval σ b <;> simp [Nat.mul_add, Nat.mul_left_comm]

/-- One step of restoring division by `d` for each bit of the dividend, most significant first:
the quotient and the remainder of the bits seen so far. The remainder has `d.length` bits; when
`d` is zero the results are meaningless. -/
def udivLoop (d : List Nat) : List Nat → StateM Aig (List Nat × List Nat)
  | [] => pure ([], List.replicate d.length 0)
  | a :: as => do
      let (q, r) ← udivLoop d as
      let s ← addBits (a :: r) (notBits (d ++ [0])) 1
      let ge := s.getD (d.length + 1) 0
      let r ← muxBits ge (s.take (d.length + 1)) (a :: r)
      return (ge :: q, r.take d.length)

private theorem udivLoop_means (d : List Nat) : ∀ a : List Nat, Means σ (udivLoop d a) fun r =>
    (bitsVal σ d ≠ 0 → bitsVal σ r.1 = bitsVal σ a / bitsVal σ d ∧
      bitsVal σ r.2 = bitsVal σ a % bitsVal σ d) ∧ r.2.length = d.length
  | [] => .pure ⟨fun _ => by simp [bitsVal_replicate_zero], by simp⟩
  | a :: as => .bind (udivLoop_means d as) fun _ => .bind (addBits_means _ _ _) fun s =>
      .bind (muxBits_means _ _ _) fun _ => .pure fun hm hs ⟨hqr, hlen⟩ => by
        refine ⟨fun hd => ?_, by simp only [List.length_take, hm.2, List.length_cons, hlen]; omega⟩
        obtain ⟨hq, hr⟩ := hqr hd
        have hlt := bitsVal_lt σ d
        have hA := Bool.toNat_le (Lit.eval σ a)
        have hpos := Nat.pos_of_ne_zero hd
        have hmod := Nat.mod_lt (bitsVal σ as) hpos
        have hdiv := Nat.mod_add_div (bitsVal σ as) (bitsVal σ d)
        have hpow := Nat.pow_succ 2 d.length
        simp only [bitsVal_notBits, bitsVal_append, bitsVal_cons, bitsVal_nil, hr, Lit.eval_zero,
          Lit.eval_one, List.length_append, List.length_singleton, Bool.toNat_true,
          Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs
        simp only [bitsVal_take, hm.1, eval_getD, bitsVal_cons, hq, hr]
        generalize bitsVal σ d = D at *
        generalize bitsVal σ as = H at *
        generalize (Lit.eval σ a).toNat = A at *
        generalize bitsVal σ s = S at *
        rw [show A + 2 * H = A + 2 * (H % D) + D * (2 * (H / D)) by rw [Nat.mul_left_comm]; omega,
          Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
        -- the remainder so far with bit `a` appended, `R < 2 D`; `s = R + 2 ^ (n + 1) - D`
        have hR : A + 2 * (H % D) < 2 * D := by omega
        generalize A + 2 * (H % D) = R at *
        by_cases h : D ≤ R
        · rw [show S = 2 ^ (d.length + 1) + (R - D) by omega, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow (show R - D < _ by omega), Nat.mod_eq_sub_mod h,
            show R / D = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
          simp [Nat.mod_eq_of_lt (show R - D < 2 ^ (d.length + 1) by omega),
            Nat.mod_eq_of_lt (show R - D < 2 ^ d.length by omega),
            Nat.mod_eq_of_lt (show R - D < D by omega), Nat.add_comm]
        · rw [Nat.testBit_lt_two_pow (show S < 2 ^ (d.length + 1) by omega),
            Nat.div_eq_of_lt (show R < D by omega)]
          simp [Nat.mod_eq_of_lt (show R < 2 ^ d.length by omega),
            Nat.mod_eq_of_lt (show R < D by omega)]

/-- The quotient and remainder of `a` by `d` by restoring division, with `a / 0 = 0` and
`a % 0 = a` as for `Nat`. -/
def udivmod (a d : List Nat) : StateM Aig (List Nat × List Nat) := do
  let nz ← any d
  let (q, r) ← udivLoop d a
  let q ← andEach nz q
  let r ← muxBits nz r a
  return (q, r)

theorem udivmod_means (a d : List Nat) : Means σ (udivmod a d) fun r =>
    bitsVal σ r.1 = bitsVal σ a / bitsVal σ d ∧ bitsVal σ r.2 = bitsVal σ a % bitsVal σ d := by
  refine .bind any_means fun nz => .bind (udivLoop_means d a) fun ⟨q, r⟩ =>
    .bind (andEach_means _ _) fun _ => .bind (muxBits_means _ _ _) fun _ =>
    .pure fun hr hq hl hnz => ?_
  rw [any_eq_bitsVal_ne] at hnz
  simp only [hq, hr.1, hnz]
  by_cases hd : bitsVal σ d = 0
  · simp [hd]
  · have := hl.1 hd; simp [hd, this.1, this.2]

/-- `a * b`, shifting and adding over the bits of the operand with more constant bits, as
`bv_decide`'s `blastMul` does, or over the shorter operand when they have equally many, which
needs the narrower carry chains. -/
def mulBest (a b : List Nat) : StateM Aig (List Nat) :=
  let ka := a.countP (· < 2)
  let kb := b.countP (· < 2)
  if kb < ka ∨ (kb = ka ∧ a.length < b.length) then mulBits b a else mulBits a b

theorem mulBest_means (a b : List Nat) : Means σ (mulBest a b) fun r =>
    bitsVal σ r = bitsVal σ a * bitsVal σ b := by
  dsimp only [mulBest]
  split
  · exact (mulBits_means b a).imp fun _ h => by rw [h, Nat.mul_comm]
  · exact mulBits_means a b

/-- `bits + k` for a constant `k`. -/
def addConst (bits : List Nat) (k : Nat) : StateM Aig (List Nat) :=
  if k = 0 then pure bits
  else if bits.isEmpty then pure (natBits k)
  else do return trim (← addBits bits (natBits k) 0)

theorem addConst_means (bits : List Nat) (k : Nat) : Means σ (addConst bits k) fun r =>
    bitsVal σ r = bitsVal σ bits + k := by
  unfold addConst
  split
  · subst_vars; exact .pure (by simp)
  split
  next h => exact .pure (by rw [List.isEmpty_iff.mp h]; simp)
  · exact .bind (addBits_means _ _ _) fun _ => .pure fun h => by simp [h]

/-- `bits - k`, for `k ≤ bits`. -/
def subConst (bits : List Nat) (k : Nat) : StateM Aig (List Nat) := do
  return (← addBits bits (fixedBits bits.length (2 ^ bits.length - k)) 0).take bits.length

theorem subConst_means (bits : List Nat) (k : Nat) : Means σ (subConst bits k) fun r =>
    k ≤ bitsVal σ bits → bitsVal σ r = bitsVal σ bits - k :=
  .bind (addBits_means _ _ _) fun _ => .pure fun h hk => by
    rw [bitsVal_take, h, bitsVal_fixedBits, Lit.eval_zero, Bool.toNat_false, Nat.add_zero]
    have hlt := bitsVal_lt σ bits
    have hpos := Nat.two_pow_pos bits.length
    by_cases h0 : k = 0
    · subst h0; simp [Nat.mod_self, Nat.mod_eq_of_lt hlt]
    · rw [Nat.mod_eq_of_lt (show 2 ^ bits.length - k < 2 ^ bits.length by omega)]
      rw [show bitsVal σ bits + (2 ^ bits.length - k) = (bitsVal σ bits - k) + 2 ^ bits.length * 1
        by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end Aig

end MCHammer
