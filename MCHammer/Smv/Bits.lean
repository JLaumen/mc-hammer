module

public import MCHammer.Aig.Arith
public import MCHammer.Smv.Simplify

@[expose] public section

/-!
# Expressions on an `Aig`

An expression translates to a symbolic integer `SVal`: an offset and a list of literals, denoting
`offset + bitsVal bits` (`Aig/Arith`). Constants have no bits, a name of type `lo..hi` is `lo` plus
its code, and a Boolean is `0` plus one bit, so reading a name and comparing it with a constant
cost no gates beyond the comparison. Operators combine offsets statically and bits with the
circuits of `Aig/Arith`: `a - b` adds the complement of `b`'s bits and adjusts the offset,
comparisons first move both sides to a common offset, and `ite` moves both branches to the smaller
offset before multiplexing. Division and `mod` round toward zero, through the unsigned division of
absolute values.

`Expr.mkVal` translates an expression, every subexpression that it shares once (`Expr.mkValC`,
with an `ExprMap`), as `smvtoaig` caches the AIG of every expression and `bv_decide` every
bit-blasted term. `Expr.mkLit` gives its truth, `SVal.mkCode` the bits of a value in the storage of
a typed name together with a literal that says whether the value fits, and `Expr.mkDefCode` does so
for the value of a definition (`Expr.defines`). `Expr.mkSplitCode` pushes the `case` splits of a
definition down to the storage bits of the names it tests, reading each name as its value once its
bits are known. Every builder has one `Means` lemma.
-/

namespace MCHammer

open Aiger

namespace Smv

open Aig

/-- A symbolic integer `offset + bitsVal bits`. -/
structure SVal where
  offset : Int
  bits : List Lit

/-- The storage of a typed name: its value is `lo` plus a code of `width` bits. -/
structure Enc where
  lo : Int
  width : Nat
  deriving DecidableEq

/-- `v` has a code in `enc`. -/
def Enc.Fits (enc : Enc) (v : Int) : Prop := enc.lo ≤ v ∧ v < enc.lo + 2 ^ enc.width

/-- `r` encodes the optional value `o` in `enc`: its literal says whether `o` is a value with a
code, its bits are that code, and it has `enc.width` bits. -/
def Enc.Encodes (enc : Enc) (σ : Nat → Bool) (o : Option Int) (r : List Nat × Nat) : Prop :=
  (Lit.eval σ r.2 = true ↔ ∃ v, o = some v ∧ enc.Fits v) ∧
    (Lit.eval σ r.2 = true → o = some (enc.lo + bitsVal σ r.1)) ∧ r.1.length = enc.width

namespace SVal

variable {σ : Nat → Bool}

/-- The value of a symbolic integer in a valuation. -/
def eval (σ : Nat → Bool) (v : SVal) : Int := v.offset + (bitsVal σ v.bits : Int)

/-- The state that reads every name through `env`. -/
def stateOf (σ : Nat → Bool) (env : Name → SVal) : State := fun y => (env y).eval σ

/-- A truth value as a symbolic integer. -/
def ofLit (z : Nat) : SVal := ⟨0, [z]⟩

private theorem eval_mk (σ : Nat → Bool) (o : Int) (bits : List Nat) :
    eval σ ⟨o, bits⟩ = o + bitsVal σ bits := rfl

@[simp] private theorem eval_ofLit (σ : Nat → Bool) (z : Nat) :
    (ofLit z).eval σ = ofBool (Lit.eval σ z) := by
  cases h : Lit.eval σ z <;> simp [ofLit, eval, h, ofBool]

/-- Whether a value is nonzero. -/
def mkTruth (v : SVal) : StateM Aig Nat :=
  if v.offset = 0 then any v.bits
  else if 0 < v.offset then pure 1
  else do return Aig.neg (← eqBits v.bits (natBits v.offset.natAbs))

private theorem mkTruth_means (v : SVal) :
    Means σ v.mkTruth fun r => Lit.eval σ r = truth (v.eval σ) := by
  unfold mkTruth
  split
  next h1 =>
    exact any_means.imp fun _ h => by
      rw [h, any_eq_bitsVal_ne]; simp only [truth, eval, h1, Int.zero_add]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  split
  · exact .pure (by simp only [truth, eval, Lit.eval_one]; rw [eq_comm, bne_iff_ne]; omega)
  · exact .bind (eqBits_means _ _) fun _ => .pure fun h => by
      rw [eval_neg, h, bitsVal_natBits]
      simp only [truth, eval]; rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq]; omega

/-- `a = b`, at the smaller offset. -/
def mkEq (a b : SVal) : StateM Aig Nat :=
  if a.offset ≤ b.offset then do eqBits a.bits (← addConst b.bits (b.offset - a.offset).toNat)
  else do eqBits (← addConst a.bits (a.offset - b.offset).toNat) b.bits

theorem mkEq_means (a b : SVal) : Means σ (a.mkEq b) fun r =>
    Lit.eval σ r = decide (a.eval σ = b.eval σ) := by
  unfold mkEq
  split <;> exact .bind (addConst_means _ _) fun _ => (eqBits_means _ _).imp fun _ h hc => by
    rw [h, hc, decide_eq_decide]; simp only [eval]; omega

/-- `a < b`, at the smaller offset. -/
def mkLt (a b : SVal) : StateM Aig Nat :=
  if a.offset ≤ b.offset then do ltBits a.bits (← addConst b.bits (b.offset - a.offset).toNat) 0
  else do ltBits (← addConst a.bits (a.offset - b.offset).toNat) b.bits 0

theorem mkLt_means (a b : SVal) : Means σ (a.mkLt b) fun r =>
    Lit.eval σ r = decide (a.eval σ < b.eval σ) := by
  unfold mkLt
  split <;> exact .bind (addConst_means _ _) fun _ => (ltBits_means _ _).imp fun _ h hc => by
    rw [h, hc, decide_eq_decide]; simp only [eval]; omega

/-- `a ≤ b`. -/
def mkLe (a b : SVal) : StateM Aig Nat := do return Aig.neg (← b.mkLt a)

theorem mkLe_means (a b : SVal) : Means σ (a.mkLe b) fun r =>
    Lit.eval σ r = decide (a.eval σ ≤ b.eval σ) :=
  .bind (mkLt_means b a) fun _ => .pure fun h => by
    rw [eval_neg, h, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega

/-- `a + b`. -/
def mkAdd (a b : SVal) : StateM Aig SVal := do
  return ⟨a.offset + b.offset, trim (← addBits a.bits b.bits 0)⟩

theorem mkAdd_means (a b : SVal) :
    Means σ (a.mkAdd b) fun r => r.eval σ = a.eval σ + b.eval σ :=
  .bind (addBits_means _ _ _) fun _ => .pure fun h => by
    simp only [eval, bitsVal_trim, h, Lit.eval_zero]; simp; omega

/-- `-a`, from the complement of `a`'s bits. -/
def negate (a : SVal) : SVal :=
  ⟨-a.offset - ((2 ^ a.bits.length - 1 : Nat) : Int), notBits a.bits⟩

@[simp] theorem eval_negate (σ : Nat → Bool) (a : SVal) : a.negate.eval σ = -a.eval σ := by
  simp only [negate, eval, bitsVal_notBits]
  have := bitsVal_lt σ a.bits
  have := Nat.one_le_two_pow (n := a.bits.length)
  omega

/-- `a - b`. -/
def mkSub (a b : SVal) : StateM Aig SVal := a.mkAdd b.negate

theorem mkSub_means (a b : SVal) :
    Means σ (a.mkSub b) fun r => r.eval σ = a.eval σ - b.eval σ :=
  (mkAdd_means a b.negate).imp fun _ h => by rw [h, eval_negate]; omega

/-- `k * bits` for a constant `k`. -/
def mkScale (k : Int) (bits : List Nat) : StateM Aig SVal := do
  let p ← mulBits bits (natBits k.natAbs)
  return if 0 ≤ k then ⟨0, p⟩ else negate ⟨0, p⟩

private theorem mkScale_means (k : Int) (bits : List Nat) : Means σ (mkScale k bits) fun r =>
    r.eval σ = k * bitsVal σ bits :=
  .bind (mulBits_means _ _) fun _ => .pure fun h => by
    rw [bitsVal_natBits] at h
    split <;> simp only [eval_negate, eval_mk, h, Int.natCast_mul] <;>
      rw [show (k.natAbs : Int) = if 0 ≤ k then k else -k by split <;> omega] <;> grind

/-- `(a₀ + A) (b₀ + B) = a₀ b₀ + a₀ B + b₀ A + A B`. -/
def mkMul (a b : SVal) : StateM Aig SVal := do
  let t1 ← mkScale a.offset b.bits
  let t2 ← mkScale b.offset a.bits
  let p ← mulBest a.bits b.bits
  let s ← t1.mkAdd t2
  s.mkAdd ⟨a.offset * b.offset, p⟩

theorem mkMul_means (a b : SVal) :
    Means σ (a.mkMul b) fun r => r.eval σ = a.eval σ * b.eval σ :=
  .bind (mkScale_means _ _) fun _ => .bind (mkScale_means _ _) fun _ =>
    .bind (mulBest_means _ _) fun _ => .bind (mkAdd_means _ _) fun _ =>
    (mkAdd_means _ _).imp fun _ h hs hp h2 h1 => by
      rw [h, hs, h1, h2, eval_mk, hp]; simp only [eval]; push_cast; grind

/-- `c ? a : b`, at the smaller offset. -/
def mkIte (c : Nat) (a b : SVal) : StateM Aig SVal :=
  if c = 1 then pure a
  else if c = 0 then pure b
  else do
    let o := min a.offset b.offset
    let x ← addConst a.bits (a.offset - o).toNat
    let y ← addConst b.bits (b.offset - o).toNat
    return ⟨o, trim (← muxBits c x y)⟩

theorem mkIte_means (c : Nat) (a b : SVal) : Means σ (mkIte c a b) fun r =>
    r.eval σ = if Lit.eval σ c then a.eval σ else b.eval σ := by
  unfold mkIte
  split
  · subst_vars; exact .pure (by simp)
  split
  · subst_vars; exact .pure (by simp)
  · exact .bind (addConst_means _ _) fun _ => .bind (addConst_means _ _) fun _ =>
      .bind (muxBits_means _ _ _) fun _ => .pure fun h hy hx => by
        rw [eval_mk, bitsVal_trim, h.1, hx, hy]
        split <;> simp only [eval] <;> omega

/-- The bits of a nonnegative value. -/
def mkNat (v : SVal) : StateM Aig (List Nat) :=
  if 0 ≤ v.offset then addConst v.bits v.offset.toNat
  else subConst v.bits v.offset.natAbs

private theorem mkNat_means (v : SVal) : Means σ v.mkNat fun r =>
    0 ≤ v.eval σ → (bitsVal σ r : Int) = v.eval σ := by
  unfold mkNat
  split
  · exact (addConst_means _ _).imp fun _ h _ => by rw [h]; simp only [eval]; omega
  · exact (subConst_means _ _).imp fun _ h hv => by
      simp only [eval] at hv; rw [h (by omega)]; simp only [eval]; omega

/-- Whether a value is negative, and the bits of its absolute value. -/
def mkAbs (v : SVal) : StateM Aig (Nat × List Nat) :=
  if 0 ≤ v.offset then do return (0, ← addConst v.bits v.offset.toNat)
  else do
    let n ← v.mkLt ⟨0, []⟩
    let m ← mkIte n v.negate v
    return (n, ← m.mkNat)

theorem mkAbs_means (v : SVal) : Means σ v.mkAbs fun r =>
    Lit.eval σ r.1 = decide (v.eval σ < 0) ∧ bitsVal σ r.2 = (v.eval σ).natAbs := by
  unfold mkAbs
  split
  · exact .bind (addConst_means _ _) fun _ => .pure fun h => by
      simp only [Lit.eval_zero, h, Bool.false_eq, decide_eq_false_iff_not]
      simp only [eval]
      constructor <;> omega
  · exact .bind (mkLt_means _ _) fun _ => .bind (mkIte_means _ _ _) fun _ =>
      .bind (mkNat_means _) fun _ => .pure fun hnat hm hn => by
        dsimp only
        rw [show eval σ ⟨0, []⟩ = 0 from rfl] at hn
        rw [hn, eval_negate] at hm
        refine ⟨hn, ?_⟩
        by_cases hv : v.eval σ < 0 <;> simp only [hv, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] at hm <;> have := hnat (by omega) <;> omega

private theorem tdiv_eq (a b : Int) : a.tdiv b =
    if (decide (a < 0) ^^ decide (b < 0)) then -((a.natAbs / b.natAbs : Nat) : Int)
    else ((a.natAbs / b.natAbs : Nat) : Int) := by
  cases a <;> cases b <;> simp [Int.tdiv, Int.natAbs] <;> omega

private theorem tmod_eq (a b : Int) : a.tmod b =
    if a < 0 then -((a.natAbs % b.natAbs : Nat) : Int)
    else ((a.natAbs % b.natAbs : Nat) : Int) := by
  cases a <;> cases b <;> simp [Int.tmod, Int.natAbs] <;> omega

/-- Division rounding toward zero. -/
def mkDiv (a b : SVal) : StateM Aig SVal := do
  let (na, ma) ← a.mkAbs
  let (nb, mb) ← b.mkAbs
  let (q, _) ← udivmod ma mb
  let s ← mkXor na nb
  mkIte s (negate ⟨0, q⟩) ⟨0, q⟩

theorem mkDiv_means (a b : SVal) : Means σ (a.mkDiv b) fun r =>
    r.eval σ = (a.eval σ).tdiv (b.eval σ) :=
  .bind (mkAbs_means a) fun ⟨_, _⟩ => .bind (mkAbs_means b) fun ⟨_, _⟩ =>
    .bind (udivmod_means _ _) fun ⟨_, _⟩ => .bind mkXor_means fun _ =>
    (mkIte_means _ _ _).imp fun _ h hs hq hb ha => by
      rw [h, hs, ha.1, hb.1, eval_negate, tdiv_eq]
      simp only [eval, hq.1, ha.2, hb.2, Int.zero_add]

/-- The remainder of division rounding toward zero. -/
def mkMod (a b : SVal) : StateM Aig SVal := do
  let (na, ma) ← a.mkAbs
  let (_, mb) ← b.mkAbs
  let (_, r) ← udivmod ma mb
  mkIte na (negate ⟨0, r⟩) ⟨0, r⟩

theorem mkMod_means (a b : SVal) : Means σ (a.mkMod b) fun r =>
    r.eval σ = (a.eval σ).tmod (b.eval σ) :=
  .bind (mkAbs_means a) fun ⟨_, _⟩ => .bind (mkAbs_means b) fun ⟨_, _⟩ =>
    .bind (udivmod_means _ _) fun ⟨_, _⟩ =>
    (mkIte_means _ _ _).imp fun _ h hr hb ha => by
      rw [h, ha.1, eval_negate, tmod_eq]
      by_cases hv : a.eval σ < 0 <;>
        simp only [hv, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
        simp only [eval, hr.2, ha.2, hb.2, Int.zero_add]

/-- The code of `v` in the storage `enc`, and whether `v` has one:
`enc.lo ≤ v < enc.lo + 2 ^ enc.width`. -/
def mkCode (enc : Enc) (v : SVal) : StateM Aig (List Nat × Nat) :=
  if enc.lo ≤ v.offset then do
    let c ← addConst v.bits (v.offset - enc.lo).toNat
    let hi ← any (c.drop enc.width)
    return (fitBits enc.width c, Aig.neg hi)
  else do
    let k := (enc.lo - v.offset).toNat
    let below ← ltBits v.bits (natBits k) 0
    let fits ← ltBits v.bits (natBits (k + 2 ^ enc.width)) 0
    let ok ← mkAnd (Aig.neg below) fits
    let c ← subConst v.bits k
    return (fitBits enc.width c, ok)

private theorem mkCode_means (enc : Enc) (v : SVal) :
    Means σ (v.mkCode enc) (enc.Encodes σ (some (v.eval σ))) := by
  have hpos := Nat.two_pow_pos enc.width
  have hcast : ((2 ^ enc.width : Nat) : Int) = (2 : Int) ^ enc.width := by push_cast; rfl
  suffices Means σ (v.mkCode enc) fun r => (Lit.eval σ r.2 = true ↔ enc.Fits (v.eval σ)) ∧
      (Lit.eval σ r.2 = true → enc.lo + bitsVal σ r.1 = v.eval σ) ∧ r.1.length = enc.width from
    this.imp fun _ h => ⟨by simp [h.1], fun ok => by rw [h.2.1 ok], h.2.2⟩
  unfold mkCode
  split
  · exact .bind (addConst_means _ _) fun _ => .bind any_means fun _ => .pure fun hhi hc => by
      rw [any_eq_bitsVal_ne, bitsVal_drop, hc] at hhi
      simp only [eval_neg, hhi, bitsVal_fitBits, hc, length_fitBits, Enc.Fits, eval]
      refine ⟨?_, fun h => ?_, trivial⟩
      · simp only [Bool.not_eq_true', bne_eq_false_iff_eq, Nat.div_eq_zero_iff_lt hpos]; omega
      · simp only [Bool.not_eq_true', bne_eq_false_iff_eq, Nat.div_eq_zero_iff_lt hpos] at h
        rw [Nat.mod_eq_of_lt h]; omega
  · exact .bind (ltBits_means _ _) fun _ => .bind (ltBits_means _ _) fun _ =>
      .bind mkAnd_means fun _ => .bind (subConst_means _ _) fun _ => .pure fun hc hok hf hb => by
        rw [eval_neg, hf, hb, bitsVal_natBits, bitsVal_natBits] at hok
        simp only [hok, Enc.Fits, eval, bitsVal_fitBits, length_fitBits, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        refine ⟨by omega, fun h => ?_, trivial⟩
        rw [hc (by omega), Nat.mod_eq_of_lt (by omega)]; omega

end SVal

/-! ## Expressions -/

variable {σ : Nat → Bool}

open SVal (stateOf)

/-- A unary operator on a value. -/
def UnOp.mkVal : UnOp → SVal → StateM Aig SVal
  | .not, a => do return .ofLit (Aig.neg (← a.mkTruth))
  | .neg, a => pure a.negate

private theorem UnOp.mkVal_means (op : UnOp) (a : SVal) : Means σ (op.mkVal a) fun r =>
    r.eval σ = op.eval (a.eval σ) := by
  cases op
  · exact .bind (SVal.mkTruth_means a) fun _ => .pure fun h => by
      simp [UnOp.eval, eval_neg, h]
  · exact .pure (by simp [UnOp.eval])

/-- The truths of two values combined by `gate`, as a value. -/
def SVal.mkConnective (gate : Nat → Nat → StateM Aig Nat) (a b : SVal) : StateM Aig SVal := do
  let l ← a.mkTruth
  let r ← b.mkTruth
  return .ofLit (← gate l r)

private theorem SVal.mkConnective_means {gate : Nat → Nat → StateM Aig Nat} {g : Bool → Bool → Bool}
    (hg : ∀ a b, Means σ (gate a b) fun r => Lit.eval σ r = g (Lit.eval σ a) (Lit.eval σ b))
    (a b : SVal) : Means σ (mkConnective gate a b) fun r =>
      r.eval σ = ofBool (g (truth (a.eval σ)) (truth (b.eval σ))) :=
  .bind (mkTruth_means a) fun _ => .bind (mkTruth_means b) fun _ => .bind (hg _ _) fun _ =>
    .pure fun h hr hl => by rw [eval_ofLit, h, hr, hl]

/-- A binary operator on values. -/
def BinOp.mkVal : BinOp → SVal → SVal → StateM Aig SVal
  | .and => SVal.mkConnective mkAnd
  | .or => SVal.mkConnective mkOr
  | .xor => SVal.mkConnective mkXor
  | .implies => SVal.mkConnective fun a b => mkOr (Aig.neg a) b
  | .iff => SVal.mkConnective fun a b => do return Aig.neg (← mkXor a b)
  | .eq => fun a b => do return .ofLit (← a.mkEq b)
  | .lt => fun a b => do return .ofLit (← a.mkLt b)
  | .le => fun a b => do return .ofLit (← a.mkLe b)
  | .add => SVal.mkAdd
  | .sub => SVal.mkSub
  | .mul => SVal.mkMul
  | .div => SVal.mkDiv
  | .mod => SVal.mkMod

private theorem BinOp.mkVal_means (op : BinOp) (a b : SVal) : Means σ (op.mkVal a b) fun r =>
    r.eval σ = op.eval (a.eval σ) (b.eval σ) := by
  cases op
  · exact SVal.mkConnective_means (fun _ _ => mkAnd_means) a b
  · exact SVal.mkConnective_means (fun _ _ => mkOr_means) a b
  · exact SVal.mkConnective_means (fun _ _ => mkXor_means) a b
  · exact SVal.mkConnective_means (g := fun a b => !a || b)
      (fun _ _ => mkOr_means.imp fun _ h => by rw [h, eval_neg]) a b
  · exact SVal.mkConnective_means (g := fun a b => a == b)
      (fun _ _ => .bind mkXor_means fun _ => .pure fun h => by
        rw [eval_neg, h]; cases Lit.eval σ _ <;> cases Lit.eval σ _ <;> rfl) a b
  · exact .bind (SVal.mkEq_means a b) fun _ => .pure fun h => by simp [BinOp.eval, h]
  · exact .bind (SVal.mkLt_means a b) fun _ => .pure fun h => by simp [BinOp.eval, h]
  · exact .bind (SVal.mkLe_means a b) fun _ => .pure fun h => by simp [BinOp.eval, h]
  · exact SVal.mkAdd_means a b
  · exact SVal.mkSub_means a b
  · exact SVal.mkMul_means a b
  · exact SVal.mkDiv_means a b
  · exact SVal.mkMod_means a b

/-- The values of the expressions translated so far. -/
abbrev ValCache := ExprMap SVal

/-- Every cached value is the value of its expression in `σ`, reading the names through `cur` and
`nxt`. -/
private def ValCache.Holds (σ : Nat → Bool) (cur nxt : Name → SVal) : ValCache → Prop :=
  CacheOk fun e v => v.eval σ = e.eval (stateOf σ cur) (stateOf σ nxt)

/-- The value of `e` from `cache`, or the value that `k` computes, then cached. -/
@[inline] def ValCache.cached (e : Expr) (k : ValCache → StateM Aig (SVal × ValCache))
    (cache : ValCache) : StateM Aig (SVal × ValCache) :=
  match cache[(⟨e⟩ : ExprKey)]? with
  | some v => pure (v, cache)
  | none => do
      let (v, cache) ← k cache
      return (v, cache.insert ⟨e⟩ v)

namespace Expr

/-- A translation of `e` from `cache` gives its value and a cache that holds, when `cache`
holds. -/
private def Translates (σ : Nat → Bool) (cur nxt : Name → SVal) (e : Expr) (cache : ValCache)
    (r : SVal × ValCache) : Prop :=
  cache.Holds σ cur nxt →
    r.1.eval σ = e.eval (stateOf σ cur) (stateOf σ nxt) ∧ r.2.Holds σ cur nxt

private theorem cached_means {cur nxt : Name → SVal} {e : Expr}
    {k : ValCache → StateM Aig (SVal × ValCache)} {cache : ValCache}
    (hk : Means σ (k cache) (e.Translates σ cur nxt cache)) :
    Means σ (ValCache.cached e k cache) (e.Translates σ cur nxt cache) := by
  unfold ValCache.cached
  split
  · next v hv => exact .pure fun hc => ⟨hc _ v hv, hc⟩
  · exact .bind hk fun _ => .pure fun h hc => ⟨(h hc).1, CacheOk.insert (h hc).2 (h hc).1⟩

/-- Translate an expression, reading and extending a cache of the values of its
subexpressions; `cur` and `nxt` give the symbolic values of the current and next values of each
name. -/
def mkValC (cur nxt : Name → SVal) : Expr → ValCache → StateM Aig (SVal × ValCache)
  | const value, cache => pure (⟨value, []⟩, cache)
  | var y, cache => pure (cur y, cache)
  | next y, cache => pure (nxt y, cache)
  | e@(un op a), cache => ValCache.cached e (fun cache => do
      let (v, cache) ← a.mkValC cur nxt cache
      return (← op.mkVal v, cache)) cache
  | e@(bin op l r), cache => ValCache.cached e (fun cache => do
      let (a, cache) ← l.mkValC cur nxt cache
      let (b, cache) ← r.mkValC cur nxt cache
      return (← op.mkVal a b, cache)) cache
  | e@(ite c t f), cache => ValCache.cached e (fun cache => do
      let (vc, cache) ← c.mkValC cur nxt cache
      let (vt, cache) ← t.mkValC cur nxt cache
      let (vf, cache) ← f.mkValC cur nxt cache
      let l ← vc.mkTruth
      return (← SVal.mkIte l vt vf, cache)) cache

private theorem mkValC_means (cur nxt : Name → SVal) : ∀ (e : Expr) (cache : ValCache),
    Means σ (e.mkValC cur nxt cache) (e.Translates σ cur nxt cache)
  | const _, _ => .pure fun hc => ⟨by simp [SVal.eval, eval], hc⟩
  | var _, _ | next _, _ => .pure fun hc => ⟨rfl, hc⟩
  | un op a, cache => cached_means <| .bind (mkValC_means cur nxt a cache) fun ⟨_, _⟩ =>
      .bind (op.mkVal_means _) fun _ => .pure fun h ha hc => by
        obtain ⟨hv, hc⟩ := ha hc
        exact ⟨by rw [h, hv]; rfl, hc⟩
  | bin op l r, cache => cached_means <| .bind (mkValC_means cur nxt l cache) fun ⟨_, _⟩ =>
      .bind (mkValC_means cur nxt r _) fun ⟨_, _⟩ => .bind (op.mkVal_means _ _) fun _ =>
      .pure fun h hr hl hc => by
        obtain ⟨hvl, hc⟩ := hl hc
        obtain ⟨hvr, hc⟩ := hr hc
        exact ⟨by rw [h, hvl, hvr]; rfl, hc⟩
  | ite c t f, cache => cached_means <| .bind (mkValC_means cur nxt c cache) fun ⟨_, _⟩ =>
      .bind (mkValC_means cur nxt t _) fun ⟨_, _⟩ => .bind (mkValC_means cur nxt f _) fun ⟨_, _⟩ =>
      .bind (SVal.mkTruth_means _) fun _ => .bind (SVal.mkIte_means _ _ _) fun _ =>
      .pure fun h hl hf ht hc' hc => by
        obtain ⟨hvc, hc⟩ := hc' hc
        obtain ⟨hvt, hc⟩ := ht hc
        obtain ⟨hvf, hc⟩ := hf hc
        exact ⟨by rw [h, hl, hvc, hvt, hvf]; rfl, hc⟩

/-- Translate an expression; `cur` and `nxt` give the symbolic values of the current and next
values of each name. Every subexpression is translated once however often the expression shares
it: the expansion of `DEFINE`s that use each other repeatedly shares subexpressions exponentially
often. -/
def mkVal (cur nxt : Name → SVal) (e : Expr) : StateM Aig SVal := do
  return (← e.mkValC cur nxt ∅).1

private theorem mkVal_means (cur nxt : Name → SVal) (e : Expr) : Means σ (e.mkVal cur nxt) fun r =>
    r.eval σ = e.eval (stateOf σ cur) (stateOf σ nxt) :=
  .bind (mkValC_means cur nxt e ∅) fun _ => .pure fun h => (h fun _ _ h => by simp at h).1

/-- The truth of an expression. -/
def mkLit (cur nxt : Name → SVal) (e : Expr) : StateM Aig Nat := do (← e.mkVal cur nxt).mkTruth

theorem mkLit_means (cur nxt : Name → SVal) (e : Expr) : Means σ (e.mkLit cur nxt) fun r =>
    Lit.eval σ r = e.holds (stateOf σ cur) (stateOf σ nxt) :=
  .bind (mkVal_means cur nxt e) fun _ => (SVal.mkTruth_means _).imp fun _ h hv => by
    rw [h, hv]; rfl

/-- `SVal.mkCode` for the value of an expression. -/
def mkCode (enc : Enc) (cur nxt : Name → SVal) (e : Expr) : StateM Aig (List Nat × Nat) := do
  (← e.mkVal cur nxt).mkCode enc

private theorem mkCode_means (enc : Enc) (cur nxt : Name → SVal) (e : Expr) :
    Means σ (e.mkCode enc cur nxt)
      (enc.Encodes σ (some (e.eval (stateOf σ cur) (stateOf σ nxt)))) :=
  .bind (mkVal_means cur nxt e) fun _ => (SVal.mkCode_means enc _).imp fun _ h hv => by rwa [← hv]

end Expr

/-- The codes `t` and `e` under the condition `c`. The code of a side without a value is free
(`Enc.Encodes`), so a side whose literal is false takes the bits of the other. -/
def mkIteCode (c : Nat) (t e : List Nat × Nat) : StateM Aig (List Nat × Nat) :=
  if e.2 = 0 then do return (t.1, ← mkAnd c t.2)
  else if t.2 = 0 then do return (e.1, ← mkAnd (neg c) e.2)
  else do
    let bits ← muxBits c t.1 e.1
    let ok ← mkIte c t.2 e.2
    return (bits, ok)

/-- An encoding carries over to a pair whose literal agrees and whose bits agree where the
literal is true. -/
private theorem Enc.Encodes.congr {enc : Enc} {o : Option Int} {r r' : List Nat × Nat}
    (h : enc.Encodes σ o r) (hl : Lit.eval σ r'.2 = Lit.eval σ r.2)
    (hb : Lit.eval σ r.2 = true → bitsVal σ r'.1 = bitsVal σ r.1) (hw : r'.1.length = enc.width) :
    enc.Encodes σ o r' :=
  ⟨hl ▸ h.1, fun hr => by rw [hb (hl ▸ hr)]; exact h.2.1 (hl ▸ hr), hw⟩

private theorem mkIteCode_means {enc : Enc} {o : Option Int} (c : Nat) (t e : List Nat × Nat) :
    Means σ (mkIteCode c t e) fun r => t.1.length = enc.width → e.1.length = enc.width →
      r.1.length = enc.width ∧
        (enc.Encodes σ o (if Lit.eval σ c then t else e) → enc.Encodes σ o r) := by
  unfold mkIteCode
  split
  · refine .bind mkAnd_means fun _ => .pure fun hok ht _ => ⟨ht, fun h => ?_⟩
    cases hc : Lit.eval σ c <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.false_and] at h hok <;> refine h.congr ?_ ?_ ht <;> simp_all [Lit.eval_zero]
  split
  · refine .bind mkAnd_means fun _ => .pure fun hok _ he => ⟨he, fun h => ?_⟩
    cases hc : Lit.eval σ c <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, eval_neg,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and] at h hok <;>
      refine h.congr ?_ ?_ he <;> simp_all [Lit.eval_zero]
  · exact .bind (muxBits_means _ _ _) fun _ => .bind mkIte_means fun _ => .pure fun hok hb ht he =>
      have hw : _ = enc.width := by rw [hb.2, ht, he, Nat.max_self]
      ⟨hw, fun h => by
        cases hc : Lit.eval σ c <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h hok hb <;>
          exact h.congr hok (fun _ => hb.1) hw⟩

namespace Expr

/-- `mkCode` for the value of a definition (`Expr.defValue`); a leaf `next x < next x` has no
value. -/
def mkDefCode (enc : Enc) (cur nxt : Name → SVal) : Expr → StateM Aig (List Nat × Nat)
  | ite c t e => do
      let l ← c.mkLit cur nxt
      let ct ← t.mkDefCode enc cur nxt
      let ce ← e.mkDefCode enc cur nxt
      mkIteCode l ct ce
  | e => match e.leaf? with
    | some (_, some v) => v.mkCode enc cur nxt
    | _ => pure (List.replicate enc.width 0, 0)

private theorem mkDefCode_means (enc : Enc) (cur nxt : Name → SVal) : ∀ d : Expr, Means σ
    (d.mkDefCode enc cur nxt) (enc.Encodes σ (d.defValue (stateOf σ cur) (stateOf σ nxt)))
  | ite c t e => .bind (mkLit_means cur nxt c) fun l =>
      .bind (mkDefCode_means enc cur nxt t) fun _ => .bind (mkDefCode_means enc cur nxt e) fun _ =>
      (mkIteCode_means _ _ _).imp fun _ h he ht hc =>
        (h ht.2.2 he.2.2).2 (by
          have hc' : truth (c.eval (stateOf σ cur) (stateOf σ nxt)) = Lit.eval σ l := hc.symm
          simp only [defValue, hc']
          by_cases hl : Lit.eval σ l = true <;> simp only [hl, ↓reduceIte] <;> assumption)
  | const _ | var _ | next _ | un _ _ | bin _ _ _ => by
      simp only [mkDefCode, defValue]
      split
      next heq => simp only [heq]; exact mkCode_means enc cur nxt _
      · refine .pure ⟨?_, ?_, by simp⟩ <;> split <;> simp_all

end Expr

/-! ## Splitting tables -/

/-- For a code in `enc`, the side of bit `j` that a value `k` is on, `none` when `k` has no
code. -/
def Enc.bitSide (enc : Enc) (j : Nat) (k : Int) : Option Bool :=
  if enc.lo ≤ k then
    let n := (k - enc.lo).toNat
    if n >>> enc.width == 0 then some (n.testBit j) else none
  else none

private theorem Enc.bitSide_eval {lo : Int} {bits : List Nat} {j b : Nat} (hb : bits[j]? = some b) :
    Enc.bitSide ⟨lo, bits.length⟩ j (lo + (bitsVal σ bits : Int)) = some (Lit.eval σ b) := by
  have hlt := bitsVal_lt σ bits
  have hn : (lo + (bitsVal σ bits : Int) - lo).toNat = bitsVal σ bits := by omega
  unfold bitSide
  simp only [hn]
  rw [ite_eq_left (by omega),
    ite_eq_left (by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl), ← eval_getD,
    List.getD_eq_getElem?_getD, hb]
  rfl

/-- `cur` with name `x` read as the constant `v`. -/
def pin (cur : Name → SVal) (x : Name) (v : Int) : Name → SVal :=
  fun z => if z = x then ⟨v, []⟩ else cur z

private theorem stateOf_pin {cur : Name → SVal} {x : Name} {v : Int} (h : stateOf σ cur x = v) :
    stateOf σ (pin cur x v) = stateOf σ cur := by
  funext z
  simp only [stateOf, pin]
  split
  · subst z; simp [SVal.eval, ← h, stateOf]
  · rfl

namespace Expr

/-- `k cur d`, split over the code bits `bits` of name `x`, stored in `xe`, each a literal with
its position, where `code` holds the bits split over before: every branch drops the `ite`
branches whose conditions need a value of `x` that disagrees with its bit (`Expr.splitKeyed`),
and once every bit is known, `k` encodes the group of `x`'s value (`Expr.selectKey`) with `x`
read as that value. A branch none of whose conditions needs a value of `x` stops splitting. -/
def mkSplitBits (enc : Enc) (cur nxt : Name → SVal) (x : Name) (xe : Enc)
    (k : (Name → SVal) → Expr → StateM Aig (List Nat × Nat)) :
    List (Nat × Nat) → Nat → Expr → StateM Aig (List Nat × Nat)
  | [], code, d => k (pin cur x (xe.lo + code)) (d.selectKey x (xe.lo + code))
  | (b, j) :: bs, code, d =>
      if !d.isIte then d.mkDefCode enc cur nxt
      else if !d.keyed x then k cur d
      else do
        let halves := d.splitKeyed x (xe.bitSide j)
        let hi ← mkSplitBits enc cur nxt x xe k bs (code + 2 ^ j) halves.1
        let lw ← mkSplitBits enc cur nxt x xe k bs code halves.2
        mkIteCode b hi lw

/-- `mkDefCode` of `d`, split over the code bits of the names `xs` in turn, the most significant
bit first: on the transition tables measured, the multiplexer trees are a tenth smaller than with
the least significant bit first. -/
def mkSplitCode (enc : Enc) (cur nxt : Name → SVal) : List Name → Expr → StateM Aig (List Nat × Nat)
  | [], d => d.mkDefCode enc cur nxt
  | x :: xs, d => mkSplitBits enc cur nxt x ⟨(cur x).offset, (cur x).bits.length⟩
      (fun cur => mkSplitCode enc cur nxt xs) (cur x).bits.zipIdx.reverse 0 d

/-- `mkSplitBits` over bits of `x` that `bits` lists with their positions, the others known:
`code` and the bits still to split over make up the code of `x`. -/
private theorem mkSplitBits_means {enc : Enc} {cur nxt : Name → SVal} {x y : Name}
    {k : (Name → SVal) → Expr → StateM Aig (List Nat × Nat)}
    (hk : ∀ cur d, d.defines y = true →
      Means σ (k cur d) (enc.Encodes σ (d.defValue (stateOf σ cur) (stateOf σ nxt)))) :
    ∀ (bits : List (Nat × Nat)) (code : Nat) (d : Expr),
      (∀ p ∈ bits, (cur x).bits[p.2]? = some p.1) → d.defines y = true →
      Means σ (mkSplitBits enc cur nxt x ⟨(cur x).offset, (cur x).bits.length⟩ k bits code d)
        fun r => r.1.length = enc.width ∧
          (bitsVal σ (cur x).bits =
              code + (bits.map fun p => (Lit.eval σ p.1).toNat * 2 ^ p.2).sum →
            enc.Encodes σ (d.defValue (stateOf σ cur) (stateOf σ nxt)) r)
  | [], code, d, _, hdef => (hk _ _ (defines_selectKey hdef)).imp fun _ h => ⟨h.2.2, fun hcode => by
      have hx : stateOf σ cur x = (cur x).offset + code := by
        simp only [stateOf, SVal.eval, hcode, List.map_nil, List.sum_nil, Nat.add_zero]
      rwa [stateOf_pin hx, defValue_selectKey hx] at h⟩
  | (b, j) :: bs, code, d, hbits, hdef => by
      simp only [mkSplitBits]
      split
      · exact (mkDefCode_means enc cur nxt d).imp fun _ h => ⟨h.2.2, fun _ => h⟩
      split
      · exact (hk cur d hdef).imp fun _ h => ⟨h.2.2, fun _ => h⟩
      simp only [splitKeyed_eq]
      have hrest : ∀ p ∈ bs, (cur x).bits[p.2]? = some p.1 :=
        fun p m => hbits p (List.mem_cons_of_mem _ m)
      refine .bind (mkSplitBits_means hk bs (code + 2 ^ j) _ hrest (defines_dropKeyed hdef))
        fun _ => .bind (mkSplitBits_means hk bs code _ hrest (defines_dropKeyed hdef)) fun _ =>
        (mkIteCode_means _ _ _).imp fun _ h hlw hhi =>
          ⟨(h hhi.1 hlw.1).1, fun hcode => (h hhi.1 hlw.1).2 ?_⟩
      have hside := Enc.bitSide_eval (σ := σ) (lo := (cur x).offset) (j := j) (b := b)
        (hbits (b, j) List.mem_cons_self)
      have hval : stateOf σ cur x = (cur x).offset + (bitsVal σ (cur x).bits : Int) := rfl
      rw [← hval] at hside
      simp only [List.map_cons, List.sum_cons] at hcode
      cases hb : Lit.eval σ b
      · have := hlw.2 (by rw [hcode, hb]; simp)
        rw [defValue_dropKeyed (by simp [hside, hb]) d] at this
        simpa using this
      · have := hhi.2 (by rw [hcode, hb]; simp; omega)
        rw [defValue_dropKeyed (by simp [hside, hb]) d] at this
        simpa using this

theorem mkSplitCode_means (enc : Enc) (cur nxt : Name → SVal) {y : Name} :
    ∀ (xs : List Name) (d : Expr), d.defines y = true →
      Means σ (mkSplitCode enc cur nxt xs d)
        (enc.Encodes σ (d.defValue (stateOf σ cur) (stateOf σ nxt)))
  | [], d, _ => mkDefCode_means enc cur nxt d
  | _ :: xs, d, hdef => by
      refine (mkSplitBits_means (fun cur d hd => mkSplitCode_means enc cur nxt xs d hd) _ 0 d
        (fun p m => List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp m)) hdef).imp
        fun _ h => h.2 ?_
      rw [List.map_reverse, List.sum_reverse, bitsVal_eq_sum, Nat.pow_zero, Nat.one_mul,
        Nat.zero_add]

end Expr

end Smv

end MCHammer
