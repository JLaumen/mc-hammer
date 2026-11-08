module

public import MCHammer.Smv.Semantics
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# Expressions with shared subexpressions

Programs share subexpressions: the SMV reader elaborates every `DEFINE` once and shares the result
among its uses, and `DEFINE`s that use each other repeatedly share subexpressions exponentially
often, so an expression whose tree is exponentially large is a small graph in memory. The functions
that run on programs therefore visit every shared subexpression once, keeping what they computed
for it in a table keyed by `ExprKey` (`ExprMap`, `ExprSet`): keys compare pointer first
(`Expr.fastDecEq`), so that a shared subexpression compares in constant time, and hash only the top
levels of their expressions (`Expr.topHash`), so that hashing takes constant time. Both are lawful,
so tables keyed by them have the usual lemmas.

`Expr.evalFast` is the evaluation that the compiler runs instead of `Expr.eval`
(`Expr.eval_eq_evalFast`), and `Expr.holdsFast`, `Choice.hasFast`, and `Assign.holdsFast` those of
`Expr.holds`, `Choice.has`, and `Assign.holds`: they evaluate every shared subexpression of an
expression once, which the checks of counterexamples (`Smv.Witness`) rely on. `Expr.foldSeen` folds
the names of an expression, visiting every shared subexpression once (`Agrees`); with it the
compiler collects the names of a program (`Program.namesFast`, `Program.nextNamesFast`).
-/

namespace MCHammer
namespace Smv

/-- Decide the equality of expressions comparing pointers first at every node
(`withPtrEqDecEq`, as `bv_decide` compares its terms), so that shared
subterms compare in constant time. Every pair of constructors has its own
alternative: a catch-all alternative computing `decEq a b` would be hoisted
by the compiler and compare every pair node by node. -/
def Expr.fastDecEq (a b : Expr) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a with
    | .const p =>
        match b with
        | .const q => if h : p = q then isTrue (by rw [h]) else isFalse (by simp [h])
        | .var .. | .next .. | .un .. | .bin .. | .ite .. => isFalse (by simp)
    | .var p =>
        match b with
        | .var q => if h : p = q then isTrue (by rw [h]) else isFalse (by simp [h])
        | .const .. | .next .. | .un .. | .bin .. | .ite .. => isFalse (by simp)
    | .next p =>
        match b with
        | .next q => if h : p = q then isTrue (by rw [h]) else isFalse (by simp [h])
        | .const .. | .var .. | .un .. | .bin .. | .ite .. => isFalse (by simp)
    | .un o p =>
        match b with
        | .un o' q =>
            if ho : o = o' then
              match p.fastDecEq q with
              | isTrue h => isTrue (by rw [ho, h])
              | isFalse h => isFalse (by simp [h])
            else isFalse (by simp [ho])
        | .const .. | .var .. | .next .. | .bin .. | .ite .. => isFalse (by simp)
    | .bin o l r =>
        match b with
        | .bin o' l' r' =>
            if ho : o = o' then
              match l.fastDecEq l' with
              | isFalse h => isFalse (by simp [h])
              | isTrue h1 =>
                  match r.fastDecEq r' with
                  | isTrue h2 => isTrue (by rw [ho, h1, h2])
                  | isFalse h => isFalse (by simp [h])
            else isFalse (by simp [ho])
        | .const .. | .var .. | .next .. | .un .. | .ite .. => isFalse (by simp)
    | .ite c t e =>
        match b with
        | .ite c' t' e' =>
            match c.fastDecEq c' with
            | isFalse h => isFalse (by simp [h])
            | isTrue h1 =>
                match t.fastDecEq t' with
                | isFalse h => isFalse (by simp [h])
                | isTrue h2 =>
                    match e.fastDecEq e' with
                    | isTrue h3 => isTrue (by rw [h1, h2, h3])
                    | isFalse h => isFalse (by simp [h])
        | .const .. | .var .. | .next .. | .un .. | .bin .. => isFalse (by simp)

/-- A hash of the top `depth` levels of an expression. -/
def Expr.topHash : Nat → Expr → UInt64
  | 0, _ => 11
  | _ + 1, .const v => mixHash 3 (hash v)
  | _ + 1, .var y => mixHash 5 (hash y)
  | _ + 1, .next y => mixHash 7 (hash y)
  | d + 1, .un op a => mixHash (mixHash 13 (hash op)) (a.topHash d)
  | d + 1, .bin op l r => mixHash (mixHash 19 (hash op)) (mixHash (l.topHash d) (r.topHash d))
  | d + 1, .ite c t e => mixHash 73 (mixHash (c.topHash d) (mixHash (t.topHash d) (e.topHash d)))

/-- A constant or a name. -/
def Expr.isLeaf : Expr → Bool
  | .const _ | .var _ | .next _ => true
  | _ => false

/-- An expression with at most one operator, over leaves. -/
def Expr.tiny : Expr → Bool
  | .un _ a => a.isLeaf
  | .bin _ l r => l.isLeaf && r.isLeaf
  | .ite c t e => c.isLeaf && t.isLeaf && e.isLeaf
  | _ => true

/-- An expression of at most two levels of operators, such as the condition
`x = 1 & y = 2` of a row of a `case` table: visiting it again costs about as
much as looking it up, so the tables of visited subexpressions leave it out. -/
def Expr.small : Expr → Bool
  | .un _ a => a.tiny
  | .bin _ l r => l.tiny && r.tiny
  | .ite c t e => c.tiny && t.tiny && e.tiny
  | _ => true

/-- An expression as the key of a table: keys compare by `Expr.fastDecEq` and hash by the top
three levels of their expressions, so that both take constant time on the shared subterms that
the expansion of `DEFINE`s produces. -/
structure ExprKey where
  expr : Expr

instance : BEq ExprKey := ⟨fun a b => @decide _ (a.expr.fastDecEq b.expr)⟩

instance : Hashable ExprKey := ⟨fun k => k.expr.topHash 3⟩

theorem ExprKey.beq_iff {a b : ExprKey} : (a == b) = true ↔ a = b := by
  show @decide _ (a.expr.fastDecEq b.expr) = true ↔ a = b
  rw [@decide_eq_true_iff _ (a.expr.fastDecEq b.expr)]
  cases a; cases b; simp

instance : LawfulBEq ExprKey where
  eq_of_beq h := ExprKey.beq_iff.mp h
  rfl := ExprKey.beq_iff.mpr rfl

instance : LawfulHashable ExprKey := ⟨fun _ _ h => by rw [eq_of_beq h]⟩

/-! ## Memo tables -/

/-- Tables by expression. -/
abbrev ExprMap (α : Type) := Std.HashMap ExprKey α

/-- Sets of expressions. -/
abbrev ExprSet := Std.HashSet ExprKey

/-- Every result `v` that `cache` holds for an expression `e` has `R e v`. -/
def CacheOk {α : Type} (R : Expr → α → Prop) (cache : ExprMap α) : Prop :=
  ∀ (k : ExprKey) v, cache[k]? = some v → R k.expr v

theorem CacheOk.insert {α : Type} {R : Expr → α → Prop} {cache : ExprMap α} (ok : CacheOk R cache)
    {e : Expr} {v : α} (h : R e v) : CacheOk R (cache.insert ⟨e⟩ v) := by
  intro k w hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · next heq => cases ExprKey.beq_iff.mp heq; cases hk; exact h
  · exact ok k w hk

/-- The result for `e` from `cache`, or the result that `k` computes, then cached, unless `e` is
small (`Expr.small`): for small expressions a table costs more than it saves. -/
@[inline] def Expr.cached {α : Type} (e : Expr) (k : ExprMap α → α × ExprMap α)
    (cache : ExprMap α) : α × ExprMap α :=
  if e.small then k cache else
  match cache[(⟨e⟩ : ExprKey)]? with
  | some v => (v, cache)
  | none => let r := k cache; (r.1, r.2.insert ⟨e⟩ r.1)

theorem Expr.cached_spec {α : Type} {R : Expr → α → Prop} {e : Expr} {k : ExprMap α → α × ExprMap α}
    {cache : ExprMap α} (ok : CacheOk R cache)
    (hk : ∀ cache, CacheOk R cache → R e (k cache).1 ∧ CacheOk R (k cache).2) :
    R e (e.cached k cache).1 ∧ CacheOk R (e.cached k cache).2 := by
  unfold cached
  split
  · exact hk cache ok
  split
  · next v hv => exact ⟨ok _ v hv, ok⟩
  · obtain ⟨h1, h2⟩ := hk cache ok
    exact ⟨h1, h2.insert h1⟩

/-! ## Evaluation -/

/-- The value of `op l r` when the value `a` of `l` decides it: `&` with a
false left side, and `|` and `->` with a true and a false one. -/
def BinOp.decided : BinOp → Int → Option Int
  | .and, a => if truth a then none else some 0
  | .or, a => if truth a then some 1 else none
  | .implies, a => if truth a then none else some 1
  | _, _ => none

private theorem BinOp.eval_of_decided {op : BinOp} {a v : Int} (h : op.decided a = some v)
    (b : Int) : op.eval a b = v := by
  cases op <;> simp only [decided, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
    Option.some.injEq, reduceCtorEq] at h <;> simp_all [eval, ofBool]

/-- `e.eval s t`, reading and extending a cache of the values of subexpressions. `&`, `|`, `->`,
and `ite` evaluate only the operands that decide their values. -/
def Expr.evalC (s t : State) : Expr → ExprMap Int → Int × ExprMap Int
  | .const v, cache => (v, cache)
  | .var x, cache => (s x, cache)
  | .next x, cache => (t x, cache)
  | e@(.un op a), cache => e.cached (fun cache =>
      let p := a.evalC s t cache
      (op.eval p.1, p.2)) cache
  | e@(.bin op l r), cache => e.cached (fun cache =>
      let p := l.evalC s t cache
      match op.decided p.1 with
      | some v => (v, p.2)
      | none => let q := r.evalC s t p.2; (op.eval p.1 q.1, q.2)) cache
  | e@(.ite c a b), cache => e.cached (fun cache =>
      let p := c.evalC s t cache
      if truth p.1 then a.evalC s t p.2 else b.evalC s t p.2) cache

private theorem Expr.evalC_spec (s t : State) : ∀ (e : Expr) (cache : ExprMap Int),
    CacheOk (fun e v => v = e.eval s t) cache →
      (e.evalC s t cache).1 = e.eval s t ∧
        CacheOk (fun e v => v = e.eval s t) (e.evalC s t cache).2 := by
  intro e
  induction e with
  | const _ | var _ | next _ => intro cache ok; exact ⟨rfl, ok⟩
  | un op a ih =>
      intro cache ok
      refine cached_spec ok fun cache ok => ?_
      obtain ⟨h1, h2⟩ := ih cache ok
      exact ⟨by simp only [h1, Expr.eval], h2⟩
  | bin op l r ihl ihr =>
      intro cache ok
      refine cached_spec ok fun cache ok => ?_
      obtain ⟨l1, l2⟩ := ihl cache ok
      dsimp only
      split
      · next v hv =>
        rw [l1] at hv
        exact ⟨by rw [Expr.eval, BinOp.eval_of_decided hv], l2⟩
      · obtain ⟨r1, r2⟩ := ihr _ l2
        exact ⟨by rw [Expr.eval, l1, r1], r2⟩
  | ite c a b ihc iha ihb =>
      intro cache ok
      refine cached_spec ok fun cache ok => ?_
      obtain ⟨c1, c2⟩ := ihc cache ok
      obtain ⟨a1, a2⟩ := iha _ c2
      obtain ⟨b1, b2⟩ := ihb _ c2
      dsimp only
      split <;> next hc => rw [c1] at hc; simp [Expr.eval, hc, a1, a2, b1, b2]

/-- `e.eval s t`, which the compiler runs instead (`Expr.eval_eq_evalFast`), evaluating every
shared subexpression once. An operator over constants, which folding constants evaluates, is
evaluated directly. -/
def Expr.evalFast (s t : State) : Expr → Int
  | .bin op (.const a) (.const b) => op.eval a b
  | e => (e.evalC s t ∅).1

@[csimp] theorem Expr.eval_eq_evalFast : @Expr.eval = @Expr.evalFast := by
  funext s t e
  unfold Expr.evalFast
  split
  · rfl
  · exact (evalC_spec s t e ∅ fun _ _ h => by simp at h).1.symm

/-- `e.holds s t`, which the compiler runs instead (`Expr.holds_eq_holdsFast`): `Expr.holds` is
compiled before `Expr.eval_eq_evalFast`. -/
def Expr.holdsFast (s t : State) (e : Expr) : Bool := truth (e.evalFast s t)

@[csimp] theorem Expr.holds_eq_holdsFast : @Expr.holds = @Expr.holdsFast := by
  funext s t e; simp only [Expr.holds, Expr.holdsFast, eval_eq_evalFast]

/-- `e.evalAt s`, which the compiler runs instead (`Expr.evalAt_eq_evalAtFast`): `Expr.evalAt` and
`Expr.holdsAt` are inlined into their callers after the lemmas above have been applied, so their
bodies would evaluate as trees. -/
def Expr.evalAtFast (s : State) (e : Expr) : Int := e.evalFast s s

@[csimp] theorem Expr.evalAt_eq_evalAtFast : @Expr.evalAt = @Expr.evalAtFast := by
  funext s e; simp only [Expr.evalAt, Expr.evalAtFast, eval_eq_evalFast]

/-- `e.holdsAt s`, which the compiler runs instead (`Expr.holdsAt_eq_holdsAtFast`). -/
def Expr.holdsAtFast (s : State) (e : Expr) : Bool := e.holdsFast s s

@[csimp] theorem Expr.holdsAt_eq_holdsAtFast : @Expr.holdsAt = @Expr.holdsAtFast := by
  funext s e; simp only [Expr.holdsAt, Expr.holdsAtFast, holds_eq_holdsFast]

/-- `c.has s t v`, which the compiler runs instead (`Choice.has_eq_hasFast`), evaluating with
`Expr.evalFast`. -/
def Choice.hasFast (s t : State) (v : Int) : Choice → Bool
  | .expr e => decide (v = e.evalFast s t)
  | .set choices => choices.any fun e => decide (v = e.evalFast s t)
  | .ite cond a b => if truth (cond.evalFast s t) then a.hasFast s t v else b.hasFast s t v

@[csimp] theorem Choice.has_eq_hasFast : @Choice.has = @Choice.hasFast := by
  funext s t v c
  induction c <;> simp only [Choice.has, Choice.hasFast, Expr.eval_eq_evalFast, *]

/-- `a.holds s t`, which the compiler runs instead (`Assign.holds_eq_holdsFast`). -/
def Assign.holdsFast (s t : State) (a : Assign) : Bool :=
  a.rhs.hasFast s t (match a.kind with
    | .next => t a.var
    | _ => s a.var)

@[csimp] theorem Assign.holds_eq_holdsFast : @Assign.holds = @Assign.holdsFast := by
  funext s t a
  unfold Assign.holds Assign.holdsFast; rw [Choice.has_eq_hasFast]; cases a.kind <;> rfl

/-! ## Names, visiting shared subexpressions once

A fold that absorbs names (`Absorbs`), such as adding them to a set, is unchanged by folding a
subexpression again, so `Expr.foldSeen` skips the subexpressions in a set `seen` of those already
folded (`Agrees`). Small subexpressions (`Expr.small`) and the rows `c ? t : e` of tables, whose
`c` and `t` are small, are not put in `seen`: rows look alike in the top levels that `ExprKey`
hashes, and the rows of a table are not shared. A row has one large child, so leaving rows out
keeps the folds polynomial. -/

/-- The names an expression mentions. -/
def Expr.names : Expr → List Name
  | .const _ => []
  | .var name | .next name => [name]
  | .un _ a => a.names
  | .bin _ l r => l.names ++ r.names
  | .ite c t e => c.names ++ t.names ++ e.names

/-- The names an expression reads in the next state. -/
def Expr.nextNames : Expr → List Name
  | .const _ | .var _ => []
  | .next name => [name]
  | .un _ a => a.nextNames
  | .bin _ l r => l.nextNames ++ r.nextNames
  | .ite c t e => c.nextNames ++ t.nextNames ++ e.nextNames

/-- The names an LTL formula mentions. -/
def Ltl.names : Ltl → List Name
  | atom e => e.names
  | not arg | next arg | eventually arg | always arg => arg.names
  | and l r | or l r | implies l r | iff l r | «until» l r | release l r => l.names ++ r.names

/-- An expression's value depends only on the names it mentions. -/
theorem Expr.eval_congr {s s' t t' : State} (e : Expr)
    (h : ∀ n ∈ e.names, s n = s' n ∧ t n = t' n) : e.eval s t = e.eval s' t' := by
  induction e <;> simp_all [eval, names, or_imp, forall_and]

theorem Expr.holds_congr {s s' t t' : State} {e : Expr}
    (h : ∀ n ∈ e.names, s n = s' n ∧ t n = t' n) : e.holds s t = e.holds s' t' := by
  simp only [holds, e.eval_congr h]

/-- Of the next state, only the names an expression reads there matter. -/
theorem Expr.eval_congr_next {s t t' : State} (e : Expr) (h : ∀ n ∈ e.nextNames, t n = t' n) :
    e.eval s t = e.eval s t' := by
  induction e <;> simp_all [eval, nextNames, or_imp, forall_and]

theorem Ltl.holds_congr {π π' : Nat → State} (φ : Ltl)
    (h : ∀ k, ∀ n ∈ φ.names, π k n = π' k n) (k : Nat) : φ.Holds π k ↔ φ.Holds π' k := by
  induction φ generalizing k with
  | atom e =>
      simp only [Holds, Expr.holdsAt, Expr.holds, e.eval_congr fun n m => ⟨h k n m, h k n m⟩]
  | _ => simp_all [Holds, names, or_imp, forall_and]

/-- The name that a leaf contributes to `Expr.names`. -/
@[inline] def namesLeaf : Expr → Option Name
  | .var x | .next x => some x
  | _ => none

/-- The name that a leaf contributes to `Expr.nextNames`. -/
@[inline] def nextLeaf : Expr → Option Name
  | .next x => some x
  | _ => none

/-- The names that `leaf` gives for the leaves of an expression, in order. -/
def Expr.leafNames (leaf : Expr → Option Name) : Expr → List Name
  | e@(.const _) | e@(.var _) | e@(.next _) => (leaf e).toList
  | .un _ a => a.leafNames leaf
  | .bin _ l r => l.leafNames leaf ++ r.leafNames leaf
  | .ite c t e => c.leafNames leaf ++ t.leafNames leaf ++ e.leafNames leaf

theorem Expr.leafNames_names (e : Expr) : e.leafNames namesLeaf = e.names := by
  induction e <;> simp_all [leafNames, names, namesLeaf]

theorem Expr.leafNames_nextNames (e : Expr) : e.leafNames nextLeaf = e.nextNames := by
  induction e <;> simp_all [leafNames, nextNames, nextLeaf]

/-- `F s`, the fold of the subexpressions of `e`, done once: unless `small`, skipped when `e` is in
the set of folded subexpressions and otherwise added to it. -/
@[inline] def Expr.visit {β : Type} (e : Expr) (small : Bool) (F : β × ExprSet → β × ExprSet)
    (s : β × ExprSet) : β × ExprSet :=
  if small then F s
  else if s.2.contains ⟨e⟩ then s
  else let p := F s; (p.1, p.2.insert ⟨e⟩)

/-- `((e.leafNames leaf).foldl f b, seen)`, folding every subexpression that is not a leaf and not
in `seen` once and adding it to `seen`. -/
@[specialize] def Expr.foldSeen {β : Type} (leaf : Expr → Option Name) (f : β → Name → β) :
    β × ExprSet → Expr → β × ExprSet
  | s, e@(.const _) | s, e@(.var _) | s, e@(.next _) =>
      match leaf e with
      | some x => (f s.1 x, s.2)
      | none => s
  | s, e@(.un _ a) => e.visit e.small (fun s => a.foldSeen leaf f s) s
  | s, e@(.bin _ l r) => e.visit e.small (fun s => r.foldSeen leaf f (l.foldSeen leaf f s)) s
  | s, e@(.ite c t f') => e.visit (c.small && t.small)
      (fun s => f'.foldSeen leaf f (t.foldSeen leaf f (c.foldSeen leaf f s))) s

/-- `f` absorbs name `n` in state `b` when `C b n`: folding `n` again changes
nothing, now and after further steps, and folding `n` makes `f` absorb it. -/
structure Absorbs {β : Type} (f : β → Name → β) (C : β → Name → Prop) : Prop where
  idem : ∀ b n, C b n → f b n = b
  mono : ∀ b n m, C b n → C (f b m) n
  cover : ∀ b n, C (f b n) n

namespace Absorbs

variable {β : Type} {f : β → Name → β} {C : β → Name → Prop}

private theorem foldl_absorbed (h : Absorbs f C) :
    ∀ (l : List Name) (b : β), (∀ n ∈ l, C b n) → l.foldl f b = b
  | [], _, _ => rfl
  | n :: l, b, hc => by
      simp only [List.foldl_cons, h.idem b n (hc n (List.mem_cons_self ..))]
      exact foldl_absorbed h l b fun m mm => hc m (List.mem_cons_of_mem _ mm)

private theorem foldl_mono (h : Absorbs f C) :
    ∀ (l : List Name) (b : β) (n : Name), C b n → C (l.foldl f b) n
  | [], _, _, hc => hc
  | m :: l, b, n, hc => foldl_mono h l _ n (h.mono b n m hc)

private theorem foldl_covers (h : Absorbs f C) :
    ∀ (l : List Name) (b : β), ∀ n ∈ l, C (l.foldl f b) n
  | [], _, _, m => by simp at m
  | m :: l, b, n, mn => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp mn with rfl | mn
      · exact foldl_mono h l _ _ (h.cover b n)
      · exact foldl_covers h l _ n mn

end Absorbs

/-- Every subexpression in `seen` is absorbed in `b`. -/
def SeenOk {β : Type} (leaf : Expr → Option Name) (C : β → Name → Prop) (b : β) (seen : ExprSet) :
    Prop :=
  ∀ k : ExprKey, seen.contains k = true → ∀ n ∈ k.expr.leafNames leaf, C b n

section
variable {β : Type} {leaf : Expr → Option Name} {f : β → Name → β} {C : β → Name → Prop}

/-- `F` folds the names `l` and keeps every subexpression in `seen` absorbed. -/
private def Folds (leaf : Expr → Option Name) (f : β → Name → β) (C : β → Name → Prop)
    (l : List Name) (F : β × ExprSet → β × ExprSet) : Prop :=
  ∀ b seen, SeenOk leaf C b seen → (F (b, seen)).1 = l.foldl f b ∧
    SeenOk leaf C (F (b, seen)).1 (F (b, seen)).2

private theorem Folds.comp {l m : List Name} {F G : β × ExprSet → β × ExprSet}
    (hF : Folds leaf f C l F) (hG : Folds leaf f C m G) :
    Folds leaf f C (l ++ m) (fun s => G (F s)) := fun b seen ok =>
  let ⟨e1, ok1⟩ := hF b seen ok
  let ⟨e2, ok2⟩ := hG _ _ ok1
  ⟨by rw [List.foldl_append, ← e1, ← e2], ok2⟩

private theorem Folds.visit (h : Absorbs f C) {e : Expr} {small : Bool}
    {F : β × ExprSet → β × ExprSet} (hF : Folds leaf f C (e.leafNames leaf) F) :
    Folds leaf f C (e.leafNames leaf) (fun s => e.visit small F s) := fun b seen ok => by
  dsimp only [Expr.visit]
  split
  · exact hF b seen ok
  split
  · next hs => exact ⟨(h.foldl_absorbed _ b (ok _ hs)).symm, ok⟩
  · obtain ⟨e1, ok1⟩ := hF b seen ok
    refine ⟨e1, fun k hk n mn => ?_⟩
    rw [Std.HashSet.contains_insert] at hk
    rcases Bool.or_eq_true_iff.mp hk with hk | hk
    · cases ExprKey.beq_iff.mp hk; rw [e1]; exact h.foldl_covers _ b n mn
    · exact ok1 k hk n mn

private theorem foldSeen_spec (h : Absorbs f C) :
    ∀ e : Expr, Folds leaf f C (e.leafNames leaf) (fun s => e.foldSeen leaf f s)
  | .const _ | .var _ | .next _ => fun b seen ok => by
      simp only [Expr.foldSeen, Expr.leafNames]
      split
      · next hx =>
        simp only [hx, Option.toList, List.foldl_cons, List.foldl_nil, true_and]
        exact fun k hk n mn => h.mono _ _ _ (ok k hk n mn)
      · next hx => simp only [hx, Option.toList, List.foldl_nil, true_and]; exact ok
  | .un _ a => .visit h (foldSeen_spec h a)
  | .bin _ l r => .visit h ((foldSeen_spec h l).comp (foldSeen_spec h r))
  | .ite c t e => .visit h (((foldSeen_spec h c).comp (foldSeen_spec h t)).comp (foldSeen_spec h e))

end

theorem foldl_and_all {α : Type} (p : α → Bool) : ∀ (l : List α) (b : Bool),
    l.foldl (fun ok y => ok && p y) b = (b && l.all p)
  | [], b => by simp
  | a :: l, b => by simp [foldl_and_all p l, Bool.and_assoc]

theorem and_absorbs (p : Name → Bool) :
    Absorbs (fun ok y => ok && p y) fun ok n => ok = false ∨ p n = true where
  idem ok n h := by rcases h with rfl | h <;> simp [*]
  mono ok n m h := by rcases h with rfl | h <;> simp [*]
  cover ok n := by cases h : p n <;> simp

/-- The state of a fold that has absorbed every subexpression in `seen`. -/
def Agrees {β : Type} (leaf : Expr → Option Name) (C : β → Name → Prop) (s : β × ExprSet) (b : β) :
    Prop :=
  s.1 = b ∧ SeenOk leaf C s.1 s.2

namespace Agrees

variable {β : Type} {leaf : Expr → Option Name} {f : β → Name → β} {C : β → Name → Prop}

theorem start (b : β) : Agrees leaf C (b, ∅) b :=
  ⟨rfl, fun _ h => by simp at h⟩

theorem expr (h : Absorbs f C) {s : β × ExprSet} {b : β} (a : Agrees leaf C s b) (e : Expr) :
    Agrees leaf C (e.foldSeen leaf f s) ((e.leafNames leaf).foldl f b) := by
  obtain ⟨b', seen⟩ := s
  obtain ⟨rfl, ok⟩ := a
  exact foldSeen_spec h e b' seen ok

/-- A fold of folds that keep the state agreeing. -/
private theorem foldl {γ : Type} {F : β × ExprSet → γ → β × ExprSet} {names : γ → List Name}
    (hF : ∀ x {s b}, Agrees leaf C s b → Agrees leaf C (F s x) ((names x).foldl f b)) :
    ∀ (l : List γ) {s : β × ExprSet} {b : β}, Agrees leaf C s b →
      Agrees leaf C (l.foldl F s) (l.foldl (fun b x => (names x).foldl f b) b)
  | [], _, _, a => a
  | x :: l, _, _, a => foldl hF l (hF x a)

end Agrees

/-- `φ.names.foldl f`, visiting shared subexpressions once. -/
@[specialize] def Ltl.foldSeen {β : Type} (f : β → Name → β) : β × ExprSet → Ltl → β × ExprSet
  | s, .atom e => e.foldSeen namesLeaf f s
  | s, .not a | s, .next a | s, .eventually a | s, .always a => a.foldSeen f s
  | s, .and l r | s, .or l r | s, .implies l r | s, .iff l r | s, .until l r | s, .release l r =>
      r.foldSeen f (l.foldSeen f s)

theorem Agrees.ltl {β : Type} {f : β → Name → β} {C : β → Name → Prop} (h : Absorbs f C) :
    ∀ (φ : Ltl) {s : β × ExprSet} {b : β}, Agrees namesLeaf C s b →
      Agrees namesLeaf C (φ.foldSeen f s) (φ.names.foldl f b)
  | .atom e, _, _, a => by
      simp only [Ltl.foldSeen, Ltl.names, ← Expr.leafNames_names]; exact a.expr h e
  | .not φ, _, _, a | .next φ, _, _, a | .eventually φ, _, _, a | .always φ, _, _, a => by
      simp only [Ltl.foldSeen, Ltl.names]; exact Agrees.ltl h φ a
  | .and l r, _, _, a | .or l r, _, _, a | .implies l r, _, _, a | .iff l r, _, _, a
  | .until l r, _, _, a | .release l r, _, _, a => by
      simp only [Ltl.foldSeen, Ltl.names, List.foldl_append]
      exact Agrees.ltl h r (Agrees.ltl h l a)

/-! ## The names of a program -/

/-- One step of `List.eraseDups`, with the names met so far in a set: `a` joins the reversed
result unless it is in it. -/
def dedupStepSet (s : Std.HashSet Name × List Name) (a : Name) : Std.HashSet Name × List Name :=
  if s.1.contains a then s else (s.1.insert a, a :: s.2)

private theorem eraseDups_eq_foldl : ∀ (l : List Name) (s : Std.HashSet Name × List Name),
    (∀ x, s.1.contains x = s.2.any (x == ·)) →
      List.eraseDupsBy.loop (· == ·) l s.2 = (l.foldl dedupStepSet s).2.reverse
  | [], _, _ => rfl
  | a :: l, s, inv => by
      simp only [List.eraseDupsBy.loop, List.foldl_cons, dedupStepSet, ← inv a]
      by_cases h : s.1.contains a <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
      · exact eraseDups_eq_foldl l s inv
      · refine eraseDups_eq_foldl l (s.1.insert a, a :: s.2) fun x => ?_
        rw [Std.HashSet.contains_insert, inv x, List.any_cons, BEq.comm]

private theorem dedupStepSet_absorbs : Absorbs dedupStepSet fun b n => b.1.contains n = true where
  idem b n h := by simp [dedupStepSet, h]
  mono b n m h := by
    simp only [dedupStepSet]
    split
    · exact h
    · simp [Std.HashSet.contains_insert, h]
  cover b n := by
    simp only [dedupStepSet]
    split
    · assumption
    · simp [Std.HashSet.contains_insert]

namespace Program

variable (P : Program)

/-- The declared names, inputs last. -/
def declared : List Name := (P.vars ++ P.ivars).map Prod.fst

/-- Every name the program declares or mentions in constraints and specifications. -/
def names : List Name :=
  List.eraseDups (P.declared ++
    (P.init ++ P.invar ++ P.trans ++ P.fairness ++ P.invarSpecs).flatMap Expr.names ++
    P.ltlSpecs.flatMap Ltl.names)

/-- The names that some transition constraint reads in the next state. -/
def nextNames : List Name := List.eraseDups (P.trans.flatMap Expr.nextNames)

/-- `P.names`, which the compiler runs instead (`names_eq_namesFast`): the names are collected in
one pass, with the names met so far in a set, visiting every subexpression that the program
shares once. -/
def namesFast : List Name :=
  let s := (P.declared.foldl dedupStepSet (∅, []), (∅ : ExprSet))
  let s := (P.init ++ P.invar ++ P.trans ++ P.fairness ++ P.invarSpecs).foldl
    (fun s e => e.foldSeen namesLeaf dedupStepSet s) s
  (P.ltlSpecs.foldl (fun s φ => φ.foldSeen dedupStepSet s) s).1.2.reverse

@[csimp] theorem names_eq_namesFast : @names = @namesFast := by
  funext P
  have h := dedupStepSet_absorbs
  have a := Agrees.foldl (fun φ _ _ a => a.ltl h φ) P.ltlSpecs <|
    Agrees.foldl (names := Expr.names) (fun e _ _ a => Expr.leafNames_names e ▸ a.expr h e)
      (P.init ++ P.invar ++ P.trans ++ P.fairness ++ P.invarSpecs)
      (Agrees.start (P.declared.foldl dedupStepSet (∅, [])))
  simp only [names, namesFast, List.eraseDups, List.eraseDupsBy]
  rw [eraseDups_eq_foldl _ (∅, []) (by simp), a.1]
  simp only [List.foldl_append, List.foldl_flatMap]

/-- `P.nextNames`, which the compiler runs instead (`nextNames_eq_nextNamesFast`), collected in
one pass like `namesFast`. -/
def nextNamesFast : List Name :=
  (P.trans.foldl (fun s e => e.foldSeen nextLeaf dedupStepSet s) ((∅, []), ∅)).1.2.reverse

@[csimp] theorem nextNames_eq_nextNamesFast : @nextNames = @nextNamesFast := by
  funext P
  have a := Agrees.foldl (names := Expr.nextNames)
    (fun e _ _ a => Expr.leafNames_nextNames e ▸ a.expr dedupStepSet_absorbs e) P.trans
    (Agrees.start ((∅, []) : Std.HashSet Name × List Name))
  simp only [nextNames, nextNamesFast, List.eraseDups, List.eraseDupsBy]
  rw [eraseDups_eq_foldl _ (∅, []) (by simp), a.1, List.foldl_flatMap]

variable {P}

theorem names_of_expr {e : Expr}
    (m : e ∈ P.init ++ P.invar ++ P.trans ++ P.fairness ++ P.invarSpecs) :
    ∀ n ∈ e.names, n ∈ P.names :=
  fun _ hn => List.mem_eraseDups.mpr
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, m, hn⟩)))

theorem names_of_ltl {φ : Ltl} (m : φ ∈ P.ltlSpecs) : ∀ n ∈ φ.names, n ∈ P.names :=
  fun _ hn => List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨φ, m, hn⟩))

end Program

end Smv
end MCHammer
