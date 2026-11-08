module

public import MCHammer.Smv.Shared

@[expose] public section

/-!
# Simplifying expressions under known values

Rewrites of expressions that preserve their values in the states they are
meant for. `Expr.simplify` replaces names read in the current and in the next
state by given expressions and evaluates the operators whose arguments are
constants, deciding the `ite`s, `&`, and `|` that constants decide; it runs as
`simplifyC`, which visits each shared subexpression once and keeps unchanged
ones shared. `Expr.constUnder` is the constant an expression folds to after
substitution, and `Expr.pins` lists the conjuncts `x = e`, `c = x`, and `!x`
of a condition; the translation finds the initial values of names from them
(`Program.initValues`).

A transition constraint *defines* a name `x` (`Expr.defines`) when it is a
tree of `ite`s whose leaves are `next x = v`, giving `x` the value `v`, or
`next x < next x`, giving it none: the form of an assignment
`next(x) := case … esac` without choice sets. The translation builds a
definition into the latches of `x`, the value of the definition
(`Expr.defValue`) being the next value of `x`, and splits large definitions
over the bits of the names their conditions test: under a known bit of a
name, `Expr.dropKeyed` drops the branches whose conditions compare the name
with a constant that disagrees with the bit (`Expr.key`), and once every bit
is known, `Expr.selectKey` selects the name's group.
-/

namespace MCHammer
namespace Smv

namespace Expr

/-- `op a`, evaluated when `a` is a constant. -/
def fold1 (op : UnOp) : Expr → Expr
  | const k => const (op.eval k)
  | a => un op a

/-- `op l r`, evaluated when `l` and `r` are constants. -/
def fold2 (op : BinOp) : Expr → Expr → Expr
  | const a, const b => const (op.eval a b)
  | l, r => bin op l r

/-- `l & r`, `FALSE` when either side is a false constant. -/
def foldAnd (l r : Expr) : Expr :=
  match l, r with
  | const a, _ => if truth a then fold2 .and l r else const 0
  | _, const b => if truth b then bin .and l r else const 0
  | _, _ => bin .and l r

/-- `l | r`, `TRUE` when either side is a true constant. -/
def foldOr (l r : Expr) : Expr :=
  match l, r with
  | const a, _ => if truth a then const 1 else fold2 .or l r
  | _, const b => if truth b then const 1 else bin .or l r
  | _, _ => bin .or l r

/-- `c ? t : e`, decided when `c` is a constant. -/
def foldIte (c t e : Expr) : Expr :=
  match c with
  | const k => if truth k then t else e
  | _ => ite c t e

/-- `op l r` with constants evaluated. -/
def foldBin : BinOp → Expr → Expr → Expr
  | .and => foldAnd
  | .or => foldOr
  | op => fold2 op

private theorem eval_fold1 (op : UnOp) (a : Expr) (s t : State) :
    (fold1 op a).eval s t = (un op a).eval s t := by
  unfold fold1; split <;> rfl

private theorem eval_fold2 (op : BinOp) (l r : Expr) (s t : State) :
    (fold2 op l r).eval s t = (bin op l r).eval s t := by
  unfold fold2; split <;> rfl

private theorem eval_foldIte (c a b : Expr) (s t : State) :
    (foldIte c a b).eval s t = (ite c a b).eval s t := by
  unfold foldIte; split
  · split <;> simp_all [eval]
  · rfl

private theorem eval_foldBin (op : BinOp) (l r : Expr) (s t : State) :
    (foldBin op l r).eval s t = (bin op l r).eval s t := by
  cases op <;> simp only [foldBin, foldAnd, foldOr] <;> repeat' split
  all_goals first | exact eval_fold2 .. | rfl | simp_all [eval, BinOp.eval, ofBool]

/-! ## Substitution and folding -/

/-- Replace every name `y` read in the current state by `cur y` and every name read in the
next state by `nxt y` where these are given, and fold the operators over constants (`fold1`,
`foldBin`, `foldIte`). -/
def simplify (cur nxt : Name → Option Expr) : Expr → Expr
  | var y => (cur y).getD (var y)
  | next y => (nxt y).getD (next y)
  | un op a => fold1 op (a.simplify cur nxt)
  | bin op l r => foldBin op (l.simplify cur nxt) (r.simplify cur nxt)
  | ite c t e => foldIte (c.simplify cur nxt) (t.simplify cur nxt) (e.simplify cur nxt)
  | e => e

/-- The state `u` in which the names that `sub` maps to an expression have its value in `s`
and `t`. -/
private def withSubst (sub : Name → Option Expr) (s t u : State) : State := fun y =>
  match sub y with
  | some e => e.eval s t
  | none => u y

private theorem eval_simplify (cur nxt : Name → Option Expr) (s t : State) : ∀ e : Expr,
    (e.simplify cur nxt).eval s t = e.eval (withSubst cur s t s) (withSubst nxt s t t)
  | var y | next y => by
      cases h : cur y <;> cases h' : nxt y <;> simp [simplify, withSubst, eval, h, h']
  | const _ => rfl
  | un op a => by
      rw [simplify, eval_fold1]
      simp only [eval, eval_simplify cur nxt s t a]
  | bin op l r => by
      rw [simplify, eval_foldBin]
      simp only [eval, eval_simplify cur nxt s t l, eval_simplify cur nxt s t r]
  | ite c a b => by
      rw [simplify, eval_foldIte]
      simp only [eval, eval_simplify cur nxt s t c, eval_simplify cur nxt s t a,
        eval_simplify cur nxt s t b]

/-- The expression is a constant. -/
def isConst : Expr → Bool
  | const _ => true
  | _ => false

/-- `foldBin op l r` can differ from `bin op l r`: `&` and `|` with a constant operand, the
other operators with two. -/
def folds : BinOp → Expr → Expr → Bool
  | .and, l, r | .or, l, r => l.isConst || r.isConst
  | _, l, r => l.isConst && r.isConst

private theorem foldBin_self {op : BinOp} {l r : Expr} (h : folds op l r = false) :
    foldBin op l r = bin op l r := by
  cases op <;> cases l <;> cases r <;> first | rfl | simp [folds, isConst] at h

private theorem fold1_self {op : UnOp} {a : Expr} (h : a.isConst = false) :
    fold1 op a = un op a := by
  cases a <;> first | rfl | simp [isConst] at h

private theorem foldIte_self {c t e : Expr} (h : ∀ k, c ≠ const k) : foldIte c t e = ite c t e := by
  cases c <;> first | rfl | exact absurd rfl (h _)

/-- `e.simplify cur nxt`, or `none` when that is `e`, so that unchanged subexpressions stay
shared, reading and extending a cache of the results for shared subexpressions (`none` for the
expression itself). An `ite` whose condition becomes a constant gives the branch it selects
without visiting the other. -/
def simplifyC (cur nxt : Name → Option Expr) :
    Expr → ExprMap (Option Expr) → Option Expr × ExprMap (Option Expr)
  | const _, cache => (none, cache)
  | var y, cache => (cur y, cache)
  | next y, cache => (nxt y, cache)
  | e@(un op a), cache => e.cached (fun cache =>
      let p := a.simplifyC cur nxt cache
      (if p.1.isNone && !a.isConst then none else some (fold1 op (p.1.getD a)), p.2)) cache
  | e@(bin op l r), cache => e.cached (fun cache =>
      let p := l.simplifyC cur nxt cache
      let q := r.simplifyC cur nxt p.2
      (if p.1.isNone && q.1.isNone && !folds op l r then none
        else some (foldBin op (p.1.getD l) (q.1.getD r)), q.2)) cache
  | e@(ite c t f), cache => e.cached (fun cache =>
      let p := c.simplifyC cur nxt cache
      let c' := p.1.getD c
      match c' with
      | const k =>
          if truth k then let q := t.simplifyC cur nxt p.2; (some (q.1.getD t), q.2)
          else let q := f.simplifyC cur nxt p.2; (some (q.1.getD f), q.2)
      | _ =>
          let q := t.simplifyC cur nxt p.2
          let r := f.simplifyC cur nxt q.2
          (if p.1.isNone && q.1.isNone && r.1.isNone then none
            else some (ite c' (q.1.getD t) (r.1.getD f)), r.2)) cache

private theorem simplifyC_spec (cur nxt : Name → Option Expr) :
    ∀ (e : Expr) (cache : ExprMap (Option Expr)),
      CacheOk (fun e r => r.getD e = e.simplify cur nxt) cache →
        (e.simplifyC cur nxt cache).1.getD e = e.simplify cur nxt ∧
          CacheOk (fun e r => r.getD e = e.simplify cur nxt) (e.simplifyC cur nxt cache).2 := by
  intro e
  induction e with
  | const _ => intro cache ok; exact ⟨rfl, ok⟩
  | var y => intro cache ok; exact ⟨by cases h : cur y <;> simp [simplifyC, simplify, h], ok⟩
  | next y => intro cache ok; exact ⟨by cases h : nxt y <;> simp [simplifyC, simplify, h], ok⟩
  | un op a ih =>
      intro cache ok
      refine cached_spec ok fun cache ok => ?_
      obtain ⟨h1, h2⟩ := ih cache ok
      refine ⟨?_, h2⟩
      dsimp only
      rw [simplify, ← h1]
      split
      next h =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
        rw [h.1, Option.getD_none, Option.getD_none, fold1_self h.2]
      · rfl
  | bin op l r ihl ihr =>
      intro cache ok
      refine cached_spec ok fun cache ok => ?_
      obtain ⟨l1, l2⟩ := ihl cache ok
      obtain ⟨r1, r2⟩ := ihr _ l2
      refine ⟨?_, r2⟩
      dsimp only
      rw [simplify, ← l1, ← r1]
      split
      next h =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
        rw [h.1.1, h.1.2, Option.getD_none, Option.getD_none, Option.getD_none, foldBin_self h.2]
      · rfl
  | ite c a b ihc iha ihb =>
      intro cache ok
      refine cached_spec ok fun cache ok => ?_
      obtain ⟨c1, c2⟩ := ihc cache ok
      dsimp only
      rw [simplify, ← c1]
      split
      next k hk =>
        rw [hk, foldIte]
        split
        · exact iha _ c2
        · exact ihb _ c2
      next hc =>
        obtain ⟨a1, a2⟩ := iha _ c2
        obtain ⟨b1, b2⟩ := ihb _ a2
        refine ⟨?_, b2⟩
        rw [← a1, ← b1, foldIte_self fun k h => hc k h]
        split
        next h =>
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          rw [h.1.1, h.1.2, h.2]; rfl
        · rfl

/-- `e.simplify cur nxt`, which the compiler runs instead (`simplify_eq_simplifyFast`), visiting
every shared subexpression once and keeping unchanged subexpressions. A comparison `x = k` of a
row of a `case` table is folded directly. -/
def simplifyFast (cur nxt : Name → Option Expr) : Expr → Expr
  | bin op (var y) (const k) => foldBin op ((cur y).getD (var y)) (const k)
  | e => ((e.simplifyC cur nxt ∅).1).getD e

@[csimp] theorem simplify_eq_simplifyFast : @simplify = @simplifyFast := by
  funext cur nxt e
  unfold simplifyFast
  split
  · rfl
  · exact (simplifyC_spec cur nxt e ∅ fun _ _ h => by simp at h).1.symm

/-- The constant that an expression folds to once the names with values
`known y` are replaced by them. -/
def constUnder (known : Name → Option Int) (e : Expr) : Option Int :=
  let sub := fun y => (known y).map const
  match e.simplify sub sub with
  | const c => some c
  | _ => none

theorem eval_of_constUnder {known : Name → Option Int} {s : State}
    (h : ∀ y v, known y = some v → s y = v) {e : Expr} {c : Int}
    (hc : e.constUnder known = some c) : e.evalAt s = c := by
  unfold constUnder at hc
  dsimp only at hc
  split at hc
  next c' he =>
    cases hc
    have hs : withSubst (fun y => (known y).map const) s s s = s := by
      funext y; unfold withSubst
      cases hk : known y with
      | none => simp only [hk, Option.map_none]
      | some v => simp only [hk, Option.map_some, eval, h y v hk]
    rw [evalAt, ← hs, ← eval_simplify, he]; rfl
  · cases hc

/-- The values `y = e` that the conjuncts of an expression pin: `y = e`,
`c = y` for a constant `c`, and `!y` (`y = 0`). -/
def pins : Expr → List (Name × Expr)
  | bin .and l r => l.pins ++ r.pins
  | bin .eq (var y) e => [(y, e)]
  | bin .eq (const c) (var y) => [(y, const c)]
  | un .not (var y) => [(y, const 0)]
  | _ => []

theorem eval_of_pins {s : State} {e : Expr} (h : e.holdsAt s = true) :
    ∀ p ∈ e.pins, s p.1 = p.2.evalAt s := by
  fun_induction pins e <;>
    simp_all [holdsAt, holds, eval, BinOp.eval, UnOp.eval, truth, ofBool] <;> grind

/-- A constant `k` such that the expression is false unless name `x` is `k`:
a conjunct compares `x` with `k`. -/
def key (x : Name) : Expr → Option Int
  | bin .eq (var y) (const k) | bin .eq (const k) (var y) => if y = x then some k else none
  | bin .and l r =>
      match l.key x with
      | some k => some k
      | none => r.key x
  | _ => none

private theorem eq_of_key {x : Name} {k : Int} {s t : State} {e : Expr} (h : e.key x = some k)
    (ht : truth (e.eval s t) = true) : s x = k := by
  fun_induction key x e <;> simp_all [eval, BinOp.eval] <;> grind

/-! ## Definitions -/

/-- A leaf of a definition of `y`: `next y = v`, giving `y` the value `v`, or
`next y < next y`, giving it none. Inlined, so that its result is not
allocated. -/
@[inline] def leaf? : Expr → Option (Name × Option Expr)
  | bin .eq (next y) v => some (y, some v)
  | bin .lt (next y) (next z) => if y = z then some (y, none) else none
  | _ => none

theorem leaf?_eq_some {e : Expr} {y : Name} {val : Option Expr} (h : e.leaf? = some (y, val)) :
    (∃ v, e = bin .eq (next y) v ∧ val = some v) ∨
      (e = bin .lt (next y) (next y) ∧ val = none) := by
  unfold leaf? at h
  split at h <;> grind

/-- The name of which the constraint is a definition: a tree of `ite`s
whose leaves are leaves of definitions of that name. -/
def defTarget? : Expr → Option Name
  | ite _ t e => match t.defTarget?, e.defTarget? with
    | some x, some y => if x = y then some x else none
    | _, _ => none
  | e => e.leaf?.map Prod.fst

/-- The constraint is a definition of `x`. -/
def defines (x : Name) (d : Expr) : Bool := d.defTarget? == some x

private theorem defines_ite {x : Name} {c a b : Expr} :
    (ite c a b).defines x = (a.defines x && b.defines x) := by
  simp only [defines, defTarget?]
  cases a.defTarget? <;> cases b.defTarget? <;> grind

/-- The value that a definition gives its name, if any. -/
def defValue (s t : State) : Expr → Option Int
  | ite c a b => if truth (c.eval s t) then a.defValue s t else b.defValue s t
  | e => match e.leaf? with
    | some (_, some v) => some (v.eval s t)
    | _ => none

/-- A leaf of a definition without a value. -/
def noValue (e : Expr) : Bool :=
  match e.leaf? with
  | some (_, none) => true
  | _ => false

private theorem defValue_of_noValue {s t : State} :
    ∀ {d : Expr}, d.noValue = true → d.defValue s t = none
  | ite _ _ _, h => by simp [noValue, leaf?] at h
  | const _, h | var _, h | next _, h | un _ _, h | bin _ _ _, h => by
      simp only [noValue] at h
      simp only [defValue]
      split <;> simp_all

/-- The names that the conditions and values of a definition read in the
next state. -/
def defReads : Expr → List Name
  | ite c a b => c.nextNames ++ a.defReads ++ b.defReads
  | e => match e.leaf? with
    | some (_, some v) => v.nextNames
    | _ => []

/-- A leaf that is not an `ite`, read through `leaf?`. -/
private theorem defines_leaf {x : Name} {e : Expr} (he : ∀ c a b, e ≠ ite c a b)
    (h : e.defines x = true) :
    ∃ val, e.leaf? = some (x, val) := by
  cases e with
  | ite c a b => exact absurd rfl (he c a b)
  | _ =>
      simp only [defines, defTarget?, beq_iff_eq, Option.map_eq_some_iff] at h
      obtain ⟨⟨y, val⟩, hl, rfl⟩ := h
      exact ⟨val, hl⟩

theorem holds_iff_defValue {x : Name} {s t : State} {d : Expr} (h : d.defines x = true) :
    d.holds s t = true ↔ d.defValue s t = some (t x) := by
  induction d with
  | ite c a b _ iha ihb =>
      simp only [defines_ite, Bool.and_eq_true] at h
      simp only [holds, eval, defValue] at *
      split
      · exact iha h.1
      · exact ihb h.2
  | _ =>
      obtain ⟨val, hl⟩ := defines_leaf (by simp) h
      rcases leaf?_eq_some hl with ⟨v, he, rfl⟩ | ⟨he, rfl⟩ <;> cases he <;>
        simp [holds, eval, BinOp.eval, defValue, leaf?] <;> exact decide_eq_true_iff.trans eq_comm

/-- Of the next state, only the names a definition reads there (`defReads`) matter. -/
theorem defValue_congr_next {s t t' : State} {d : Expr} (h : ∀ n ∈ d.defReads, t n = t' n) :
    d.defValue s t = d.defValue s t' := by
  induction d with
  | ite c a b _ iha ihb =>
      simp only [defReads, List.mem_append, or_imp, forall_and] at h
      simp only [defValue, c.eval_congr_next h.1.1, iha h.1.2, ihb h.2]
  | _ =>
      simp only [defValue, defReads] at h ⊢
      split <;> simp_all
      exact eval_congr_next _ h

/-- The number of `ite` branches of a definition. -/
def branches : Expr → Nat
  | ite _ t e => t.branches + e.branches + 1
  | _ => 0

/-- The expression is an `ite`. -/
def isIte : Expr → Bool
  | ite _ _ _ => true
  | _ => false

/-- `ite c t e`, or `t` when neither side is a leaf with a value: splitting a table drops its
rows a bit at a time, and on RERS tables nearly all leaves have none. -/
def iteValue (c t e : Expr) : Expr := if t.noValue && e.noValue then t else ite c t e

private theorem defValue_iteValue {s t : State} (c a b : Expr) :
    (iteValue c a b).defValue s t = (ite c a b).defValue s t := by
  unfold iteValue
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    simp only [defValue, defValue_of_noValue h.1, defValue_of_noValue h.2, ite_self]
  · rfl

private theorem defines_iteValue {y : Name} {c a b : Expr}
    (h : a.defines y = true ∧ b.defines y = true) :
    (iteValue c a b).defines y = true := by
  unfold iteValue; split
  · exact h.1
  · simp [defines_ite, h.1, h.2]

/-- Drop the `ite` branches, at every level, whose conditions are false unless
name `x` is a constant (`Expr.key`) that `keep` rejects: in a table grouped by
another name, the rows of each group compare `x`. -/
def dropKeyed (x : Name) (keep : Int → Bool) : Expr → Expr
  | ite c t e =>
      match c.key x with
      | some k =>
          if keep k then iteValue c (t.dropKeyed x keep) (e.dropKeyed x keep)
          else e.dropKeyed x keep
      | none => iteValue c (t.dropKeyed x keep) (e.dropKeyed x keep)
  | e => e

/-- The branches that `side` sends to `true` and to `false`: in one pass,
`dropKeyed x` of the constants `k` with `side k = some true` and of those
with `side k = some false`. -/
def splitKeyed (x : Name) (side : Int → Option Bool) : Expr → Expr × Expr
  | ite c t e =>
      let (t1, t0) := t.splitKeyed x side
      let (e1, e0) := e.splitKeyed x side
      match c.key x with
      | some k =>
          match side k with
          | some true => (iteValue c t1 e1, e0)
          | some false => (e1, iteValue c t0 e0)
          | none => (e1, e0)
      | none => (iteValue c t1 e1, iteValue c t0 e0)
  | e => (e, e)

theorem splitKeyed_eq (x : Name) (side : Int → Option Bool) (d : Expr) : d.splitKeyed x side =
    (d.dropKeyed x fun k => side k == some true, d.dropKeyed x fun k => side k == some false) := by
  induction d with
  | ite c a b _ iha ih =>
      simp only [splitKeyed, dropKeyed, iha, ih]
      split
      · split <;> simp_all
      · rfl
  | _ => rfl

/-- Some condition of the table is false unless name `x` is a constant. -/
def keyed (x : Name) : Expr → Bool
  | ite c t e => (c.key x).isSome || t.keyed x || e.keyed x
  | _ => false

theorem defValue_dropKeyed {x : Name} {keep : Int → Bool} {s t : State} (hk : keep (s x) = true)
    (d : Expr) : (d.dropKeyed x keep).defValue s t = d.defValue s t := by
  induction d with
  | ite c a b _ iha ih =>
      simp only [dropKeyed]
      split
      next k hkey =>
        split
        · simp only [defValue_iteValue, defValue, iha, ih]
        · have hf : truth (c.eval s t) = false := by
            cases ht : truth (c.eval s t)
            · rfl
            · rw [eq_of_key hkey ht] at hk; simp_all
          simp only [defValue, hf, ih]; rfl
      · simp only [defValue_iteValue, defValue, iha, ih]
  | _ => rfl

theorem defines_dropKeyed {x y : Name} {keep : Int → Bool} {d : Expr} (h : d.defines y = true) :
    (d.dropKeyed x keep).defines y = true := by
  induction d with
  | ite c a b _ iha ih =>
      simp only [defines_ite, Bool.and_eq_true] at h
      simp only [dropKeyed]
      split
      · split
        · exact defines_iteValue ⟨iha h.1, ih h.2⟩
        · exact ih h.2
      · exact defines_iteValue ⟨iha h.1, ih h.2⟩
  | _ => exact h

/-- The `then` branch of the first `ite` along the `else` chain whose condition is `x = v`: under
`x = v`, the branch of the group of `v` in a table that `groupTable` grouped by `x`. -/
def selectKey (x : Name) (v : Int) : Expr → Expr
  | ite c t e => if c = bin .eq (var x) (const v) then t else ite c t (e.selectKey x v)
  | d => d

theorem defValue_selectKey {x : Name} {v : Int} {s t : State} (hx : s x = v) (d : Expr) :
    (d.selectKey x v).defValue s t = d.defValue s t := by
  induction d with
  | ite c a b _ _ ih =>
      simp only [selectKey]
      split
      · subst c; simp [defValue, eval, BinOp.eval, hx, truth, ofBool]
      · simp only [defValue, ih]
  | _ => rfl

theorem defines_selectKey {x y : Name} {v : Int} {d : Expr} (h : d.defines y = true) :
    (d.selectKey x v).defines y = true := by
  induction d with
  | ite c a b _ _ ih =>
      simp only [defines_ite, Bool.and_eq_true] at h
      simp only [selectKey]
      split
      · exact h.1
      · simp [defines_ite, h.1, ih h.2]
  | _ => exact h

end Expr

/-- `d.defReads.foldl f`, visiting shared subexpressions once. -/
@[specialize] def Expr.foldReadsSeen {β : Type} (f : β → Name → β) :
    β × ExprSet → Expr → β × ExprSet
  | s, .ite c a b => b.foldReadsSeen f (a.foldReadsSeen f (c.foldSeen nextLeaf f s))
  | s, d => match d.leaf? with
    | some (_, some v) => v.foldSeen nextLeaf f s
    | _ => s

theorem Agrees.reads {β : Type} {f : β → Name → β} {C : β → Name → Prop} (h : Absorbs f C)
    (d : Expr) : ∀ {s : β × ExprSet} {b : β}, Agrees nextLeaf C s b →
      Agrees nextLeaf C (d.foldReadsSeen f s) (d.defReads.foldl f b) := by
  induction d with
  | ite c a b _ iha ihb =>
      intro s b' ag
      simp only [Expr.foldReadsSeen, Expr.defReads, List.foldl_append]
      refine ihb (iha ?_)
      simp only [← Expr.leafNames_nextNames]
      exact ag.expr h c
  | _ =>
      intro s b' ag
      rw [Expr.foldReadsSeen, Expr.defReads]
      · split
        · next v _ => simp only [← Expr.leafNames_nextNames]; exact ag.expr h v
        · exact ag
      all_goals nofun

end Smv
end MCHammer
