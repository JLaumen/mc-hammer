module

public import MCHammer.Smv.Print

@[expose] public section

/-!
# Inferred bounds of `integer` names

`Program.inferBounds` guesses intervals for the `integer` names of a program, for
`mc_hammer bounds` without intervals, which proves what it uses: untrusted. An interval analysis
runs the steps from the initial values to a fixpoint. The constraints of a branch narrow the
intervals of the expressions they compare (`refine`), and so do `ite` conditions. A name that
still grows after a few rounds widens to the next constant of the program. With `assume`, the
invariant specifications hold in every state. A name that grows past every constant gets a
guessed cap, moved out further at each `level`. The result is the bounds `b` of the state names (the
intervals and one step from them), those of the inputs, and the region: the intervals where they
are narrower than `b`.
-/

namespace MCHammer
namespace Smv

/-- An interval of integers, unbounded on a side that is `none`; empty when `hi < lo`. -/
structure Itv where
  lo : Option Int
  hi : Option Int
  deriving BEq, Inhabited

namespace Itv

def top : Itv := ⟨none, none⟩
def empty : Itv := ⟨some 1, some 0⟩
def point (v : Int) : Itv := ⟨v, v⟩
def bool : Itv := ⟨some 0, some 1⟩

/-- `f` on two bounds, `none` when either is. -/
def both (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some a, some b => some (f a b)
  | _, _ => none

/-- `f` on two bounds, the other one when either is `none`. -/
def either (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some a, some b => some (f a b)
  | a, none => a
  | none, b => b

def isEmpty (a : Itv) : Bool := match a.lo, a.hi with
  | some l, some h => h < l
  | _, _ => false

/-- An interval with both ends. -/
def finite? (i : Itv) : Option (Int × Int) := match i.lo, i.hi with
  | some l, some h => some (l, h)
  | _, _ => none

def join (a b : Itv) : Itv :=
  if a.isEmpty then b else if b.isEmpty then a else ⟨both min a.lo b.lo, both max a.hi b.hi⟩

def meet (a b : Itv) : Itv := ⟨either max a.lo b.lo, either min a.hi b.hi⟩

def ofTy : Ty → Itv
  | .bool => bool
  | .range lo hi => ⟨lo, hi⟩
  | .enum vs => ⟨vs.min?, vs.max?⟩
  | .integer => top

/-- Always nonzero, always zero. -/
def isTrue (a : Itv) : Bool := (a.lo.any (0 < ·)) || a.hi.any (· < 0)
def isFalse (a : Itv) : Bool := a == point 0

def neg (a : Itv) : Itv := ⟨a.hi.map (- ·), a.lo.map (- ·)⟩

/-- The largest absolute value. -/
def mag (a : Itv) : Option Int :=
  both max (a.lo.map fun v => (v.natAbs : Int)) (a.hi.map fun v => (v.natAbs : Int))

def mul (a b : Itv) : Itv :=
  match a.lo, a.hi, b.lo, b.hi with
  | some w, some x, some y, some z =>
    let ps := [w * y, w * z, x * y, x * z]
    ⟨ps.min?, ps.max?⟩
  | _, _, _, _ => if a == point 0 || b == point 0 then point 0 else top

/-- `Int.tdiv` and `Int.tmod` have at most the dividend's magnitude, and `tmod` its sign. -/
def div (a : Itv) : Itv := match a.mag with
  | some m => if a.lo.any (0 ≤ ·) then ⟨some 0, m⟩ else ⟨some (-m), m⟩
  | none => if a.lo.any (0 ≤ ·) then ⟨some 0, none⟩ else top

def mod (a b : Itv) : Itv :=
  let m := (b.mag.map (· - 1)).getD 0
  let m := match a.mag, b.mag with
    | some x, some _ => some (min x m)
    | none, some _ => some m
    | x, none => x
  if a.lo.any (0 ≤ ·) then ⟨some 0, m⟩ else if a.hi.any (· ≤ 0) then ⟨m.map (- ·), some 0⟩
  else ⟨m.map (- ·), m⟩

/-- `f` of two bounds, `false` when either is unbounded. -/
def holds (f : Int → Int → Bool) : Option Int → Option Int → Bool
  | some a, some b => f a b
  | _, _ => false

/-- `1` when `yes`, `0` when `no`, else either. -/
def decided (yes no : Bool) : Itv := if yes then point 1 else if no then point 0 else bool

def binOp : BinOp → Itv → Itv → Itv
  | .and, a, b => decided (a.isTrue && b.isTrue) (a.isFalse || b.isFalse)
  | .or, a, b => decided (a.isTrue || b.isTrue) (a.isFalse && b.isFalse)
  | .implies, a, b => decided (a.isFalse || b.isTrue) (a.isTrue && b.isFalse)
  | .xor, _, _ | .iff, _, _ => bool
  | .eq, a, b => decided (a.lo.isSome && a.lo == a.hi && a == b) (a.meet b).isEmpty
  | .lt, a, b => decided (holds (· < ·) a.hi b.lo) (holds (· ≥ ·) a.lo b.hi)
  | .le, a, b => decided (holds (· ≤ ·) a.hi b.lo) (holds (· > ·) a.lo b.hi)
  | .add, a, b => ⟨both (· + ·) a.lo b.lo, both (· + ·) a.hi b.hi⟩
  | .sub, a, b => ⟨both (· - ·) a.lo b.hi, both (· - ·) a.hi b.lo⟩
  | .mul, a, b => mul a b
  | .div, a, _ => div a
  | .mod, a, b => mod a b

end Itv

/-- The address of an expression. -/
unsafe def Expr.addrImpl (e : Expr) : USize := ptrAddrUnsafe e

/-- The identity of an expression, which compares in constant time where `Expr.fastDecEq` may
walk long chains that are not shared. -/
@[implemented_by Expr.addrImpl] opaque Expr.addr (e : Expr) : USize

/-- The reference of an expression in tables: a small expression itself (`Expr.small`), else its
identity. -/
inductive Ref where
  | small (e : ExprKey)
  | addr (a : USize)
  deriving BEq, Hashable

def Expr.ref (e : Expr) : Ref := if e.small then .small ⟨e⟩ else .addr e.addr

/-- What a branch knows: intervals of expressions, the first entry of a reference applying, and
lower bounds `d` of differences `r - l` as `((r, l), d)`. -/
structure Facts where
  vals : List (Ref × Itv) := []
  gaps : List ((Ref × Ref) × Int) := []

def Facts.isEmpty (fs : Facts) : Bool := fs.vals.isEmpty && fs.gaps.isEmpty

def Facts.find? (fs : Facts) (e : Expr) : Option Itv := fs.vals.lookup e.ref

/-- `fs` with `e` in `i`. -/
def Facts.add (fs : Facts) (e : Expr) (i : Itv) : Facts := match e with
  | .const _ => fs
  | _ => { fs with vals := (e.ref, (fs.find? e).elim i i.meet) :: fs.vals }

/-- What both branches know. -/
def Facts.join (a b : Facts) : Facts :=
  { vals := a.vals.filterMap fun (k, i) => (b.vals.lookup k).map fun j => (k, i.join j)
    gaps := a.gaps.filterMap fun (k, d) => (b.gaps.lookup k).map fun d' => (k, min d d') }

/-- The most branches that `refine` keeps apart for a constraint; more are joined. -/
def maxBranches : Nat := 8

/-- At most `n` branches, neighbours joined. -/
partial def Facts.cap (n : Nat) (fss : List Facts) : List Facts :=
  if fss.length ≤ max n 1 then fss else Facts.cap n (pairs fss)
where pairs : List Facts → List Facts
  | a :: b :: r => a.join b :: pairs r
  | l => l

/-- The intervals of the names in the current and the next state. -/
structure Ctx where
  now : Name → Itv
  next : Name → Itv
  /-- The subexpressions that mention an `integer` name, whose structure `refine` follows. -/
  deep : Std.HashMap Ref Bool

/-- The most disjunctions of a constraint that `refine` splits on. -/
def maxSplits : Nat := 4

/-- The intervals of expressions without facts, those with the facts of the current evaluation,
and the fuel left for walks with facts. -/
structure InferState where
  shared : Std.HashMap Ref Itv := {}
  current : Std.HashMap Ref Itv := {}
  fuel : Nat
  /-- The disjunctions left that `refine` may split on. -/
  splits : Nat := maxSplits

abbrev InferM := StateM InferState

/-- Take one split: `false` when there is none left. -/
def split : InferM Bool := modifyGet fun s => (s.splits != 0, { s with splits := s.splits - 1 })

/-- Spend one unit of fuel: `false` when there is none left. -/
def spend : InferM Bool := modifyGet fun s => (s.fuel != 0, { s with fuel := s.fuel - 1 })

mutual

/-- An interval of the values of `e` where the facts `fs` hold. Without facts the result is
shared; with them it is kept for this evaluation, and walks spend fuel, without which the facts
are dropped. -/
partial def Ctx.eval (c : Ctx) (fs : Facts) (e : Expr) : InferM Itv := do
  if fs.isEmpty then return ← c.shared e
  let saved := (← get).current
  modify fun s => { s with current := {} }
  let i ← c.evalIn fs e
  modify fun s => { s with current := saved }
  return i

partial def Ctx.shared (c : Ctx) (e : Expr) : InferM Itv := do
  if let some i := (← get).shared[e.ref]? then return i
  let i ← c.evalNode {} e
  modify fun s => { s with shared := s.shared.insert e.ref i }
  return i

/-- `eval` with the facts of the current evaluation. -/
partial def Ctx.evalIn (c : Ctx) (fs : Facts) (e : Expr) : InferM Itv := do
  if let some i := (← get).current[e.ref]? then return i
  -- Facts on `integer` names matter only below the nodes that mention them, or small ones.
  let i ← if (c.deep.getD e.ref false || e.small) && (← spend) then c.evalNode fs e
    else c.shared e
  let i := i.meet ((fs.find? e).getD .top)
  let i := match e with
    | .bin .sub r l => i.meet ⟨fs.gaps.lookup (r.ref, l.ref), none⟩
    | _ => i
  modify fun s => { s with current := s.current.insert e.ref i }
  return i

partial def Ctx.evalNode (c : Ctx) (fs : Facts) : Expr → InferM Itv
  | .const v => pure (.point v)
  | .var n => pure (c.now n)
  | .next n => pure (c.next n)
  | .un .not a => return .binOp .eq (← c.evalIn fs a) (.point 0)
  | .un .neg a => return (← c.evalIn fs a).neg
  | .bin op l r => return .binOp op (← c.evalIn fs l) (← c.evalIn fs r)
  | .ite cond t e => do
    let mut i := Itv.empty
    for fs' in ← c.refine fs cond true do i := i.join (← c.eval fs' t)
    for fs' in ← c.refine fs cond false do i := i.join (← c.eval fs' e)
    return i

/-- The facts of the branches where `e` holds (`pos`) or does not, extending `fs`
(`Facts.cap`); without fuel, or past `maxSplits` disjunctions, only `e`'s own value. -/
partial def Ctx.refine (c : Ctx) (fs : Facts) (e : Expr) (pos : Bool) : InferM (List Facts) := do
  let both (l : Expr) (pl : Bool) (r : Expr) (pr : Bool) : InferM (Option (List Facts)) := do
    let mut out := []
    for fs' in ← c.refine fs l pl do out := out ++ (← c.refine fs' r pr)
    return some out
  let either (l : Expr) (pl : Bool) (r : Expr) (pr : Bool) : InferM (Option (List Facts)) := do
    if !(← split) then return none
    -- Each side its share, so that branches of different sides are not joined.
    return some (Facts.cap (maxBranches / 2) (← c.refine fs l pl) ++
      Facts.cap (maxBranches / 2) (← c.refine fs r pr))
  -- The structure of a condition on `integer` names, while there is fuel.
  if c.deep.getD e.ref false && (← spend) then
    let out? ← match e, pos with
      | .un .not a, _ => some <$> c.refine fs a !pos
      | .bin .and l r, true | .bin .or l r, false => both l pos r pos
      | .bin .and l r, false | .bin .or l r, true => either l pos r pos
      | .bin .implies l r, true => either l false r true
      | .bin .implies l r, false => both l true r false
      | .ite cond t f, _ => do
        if !(← split) then pure none else
        let mut out := []
        for fs' in ← c.refine fs cond true do out := out ++ (← c.refine fs' t pos)
        for fs' in ← c.refine fs cond false do out := out ++ (← c.refine fs' f pos)
        pure (some out)
      | _, _ => pure none
    if let some out := out? then return Facts.cap maxBranches out
  -- An atom, or a comparison, which narrows its sides.
  let i ← c.eval fs e
  if (if pos then i.isFalse else i.isTrue) then return []
  let fact := if !pos then .point 0 else if i.lo.any (0 ≤ ·) then i.meet ⟨some 1, none⟩ else i
  let out ← match e, pos with
    | .bin .lt l r, true | .bin .le r l, false => c.compare fs l r 1
    | .bin .le l r, true | .bin .lt r l, false => c.compare fs l r 0
    | .bin .eq l r, true => do
      let i := (← c.eval fs l).meet (← c.eval fs r)
      pure [(fs.add l i).add r i]
    | .bin .eq l r, false => do
      let (il, ir) := (← c.eval fs l, ← c.eval fs r)
      -- A side that differs from a single value leaves out the value at its ends.
      let shave (a b : Itv) : Itv := match b.lo, b.hi with
        | some v, some w => if v != w then a else
          ⟨a.lo.map fun x => if x == v then x + 1 else x,
            a.hi.map fun x => if x == v then x - 1 else x⟩
        | _, _ => a
      pure [(fs.add l (shave il ir)).add r (shave ir il)]
    | _, _ => pure [fs]
  return out.filterMap fun fs' =>
    let fs' := fs'.add e fact
    if fs'.vals.any (·.2.isEmpty) then none else some fs'

/-- The facts of `l + d ≤ r`: `l` below `r`'s top, `r` above `l`'s bottom, and `r - l ≥ d`. -/
partial def Ctx.compare (c : Ctx) (fs : Facts) (l r : Expr) (d : Int) : InferM (List Facts) := do
  let (il, ir) := (← c.eval fs l, ← c.eval fs r)
  let fs := (fs.add l ⟨none, ir.hi.map (· - d)⟩).add r ⟨il.lo.map (· + d), none⟩
  return [{ fs with gaps := ((r.ref, l.ref), d) :: fs.gaps }]

end

/-- An interval of the values of a right side where the facts `fs` hold. -/
partial def Ctx.choice (c : Ctx) (fs : Facts) : Choice → InferM Itv
  | .expr e => c.eval fs e
  | .set es => es.foldlM (fun i e => return i.join (← c.eval fs e)) .empty
  | .ite cond t e => do
    let mut i := Itv.empty
    for fs' in ← c.refine fs cond true do i := i.join (← c.choice fs' t)
    for fs' in ← c.refine fs cond false do i := i.join (← c.choice fs' e)
    return i

/-- The fuel of each walk with facts: a constraint's refinement, a name's evaluation. -/
def inferFuel : Nat := 2000

/-- The intervals of the names `xs`, of `next x` with `next`, in the branches where the
constraints `cs` hold, met with the right side of each `kind` assignment of `x`. -/
def Ctx.names (c : Ctx) (P : Program) (cs : List Expr) (xs : List Name) (kind : AssignKind)
    (next : Bool) : List Itv := Id.run do
  let mut memo : Std.HashMap Ref Itv := {}
  let mut fss : List Facts := [{}]
  for e in cs do
    let mut out := []
    for fs in fss do
      let (more, st) := (c.refine fs e true).run { shared := memo, fuel := inferFuel }
      memo := st.shared
      out := out ++ more
    fss := Facts.cap (4 * maxBranches) out
  let mut is := []
  for x in xs do
    let rhs := P.assigns.find? fun a => a.var == x && a.kind == kind
    let mut i := Itv.empty
    for fs in fss do
      let (j, st) := (do
        let j ← c.eval fs (if next then .next x else .var x)
        match rhs with
        | some a => return j.meet (← c.choice fs a.rhs)
        | none => return j).run { shared := memo, fuel := inferFuel }
      memo := st.shared
      i := i.join j
    is := is ++ [i]
  return is

/-- The expressions of a right side. -/
def Choice.exprs : Choice → List Expr
  | .expr e => [e]
  | .set es => es
  | .ite c t f => c :: t.exprs ++ f.exprs

/-- The expressions of a program but its LTL specifications and fairness conditions. -/
def Program.exprs (P : Program) : List Expr :=
  P.init ++ P.invar ++ P.trans ++ P.invarSpecs ++ P.assigns.flatMap (·.rhs.exprs)

/-- The expressions of an LTL formula. -/
def Ltl.exprs : Ltl → List Expr
  | .atom e => [e]
  | .not a | .next a | .eventually a | .always a => a.exprs
  | .and a b | .or a b | .implies a b | .iff a b | .until a b | .release a b => a.exprs ++ b.exprs

/-- The constants that expressions compare by `<` and `≤`, in order, each shared subexpression
visited once. -/
def thresholds (es : List Expr) : List Int :=
  let rec go : List Int × ExprSet → Expr → List Int × ExprSet
    | s, .const _ | s, .var _ | s, .next _ => s
    | s, e@(.un _ a) => e.visit false (go · a) s
    | s, e@(.bin op l r) => e.visit false (fun s =>
      let (vs, seen) := go (go s l) r
      let const : Expr → List Int
        | .const v => [v]
        | _ => []
      (if op == .lt || op == .le then const l ++ const r ++ vs else vs, seen)) s
    | s, e@(.ite c t f) => e.visit false (fun s => go (go (go s c) t) f) s
  (es.foldl go ([], {})).1.eraseDups.mergeSort

/-- Whether each subexpression of `es` that is not a leaf mentions one of the names `xs`. -/
partial def mentioning (xs : List Name) (es : List Expr) : Std.HashMap Ref Bool :=
  let rec go (m : Std.HashMap Ref Bool) (e : Expr) : Bool × Std.HashMap Ref Bool := match e with
    | .const _ => (false, m)
    | .var n | .next n => (xs.contains n, m)
    | _ => match m[e.ref]? with
      | some b => (b, m)
      | none =>
        let (b, m) := match e with
          | .un _ a => go m a
          | .bin _ l r => let (a, m) := go m l; let (b, m) := go m r; (a || b, m)
          | .ite c t f =>
            let (a, m) := go m c; let (b, m) := go m t; let (d, m) := go m f; (a || b || d, m)
          | _ => (false, m)
        (b, m.insert e.ref b)
  es.foldl (fun m e => (go m e).2) {}

/-- The bounds of the state names and of the inputs, the region, and whether a cap was guessed
(`Smv.Infer`); or the name without a bound. -/
def Program.inferBounds (P : Program) (assume : Bool) (level : Nat) :
    Except String (List (Name × Int × Int) × List (Name × Int × Int) ×
      List (Name × Int × Int) × Bool) := do
  let ints := P.vars.filterMap fun (x, t) => if t == .integer then some x else none
  let inputs := P.ivars.filterMap fun (x, t) => if t == .integer then some x else none
  let ty (x : Name) := Itv.ofTy (P.typeOf x)
  let deep := mentioning (ints ++ inputs) P.exprs
  -- The comparisons of `integer` names among the conjuncts of the invariant specifications.
  let rec conjuncts : Expr → List Expr
    | .bin .and l r => conjuncts l ++ conjuncts r
    | e@(.bin .lt ..) | e@(.bin .le ..) | e@(.bin .eq ..) =>
      if deep.getD (Expr.ref e) false then [e] else []
    | _ => []
  let specs := if assume then P.invarSpecs.flatMap conjuncts else []
  -- The names of `ints` in `R` now, the others in their types.
  let within (R : List Itv) : Ctx := ⟨fun x => ((ints.zip R).lookup x).getD (ty x), ty, deep⟩
  let types := within []
  -- What the invariants allow, in every state.
  let J := types.names P (P.invar ++ specs) ints .invar false
  let Jinvar := if assume then types.names P P.invar ints .invar false else J
  let R0 := (types.names P (P.init ++ P.invar ++ specs) ints .init false).zipWith Itv.meet J
  let image (R : List Itv) (cs : List Expr) :=
    (within R).names P (P.invar ++ P.trans ++ cs) ints .next true
  let T := (thresholds P.exprs ++ R0.flatMap fun r => r.lo.toList ++ r.hi.toList).mergeSort
  -- A side that grew to `v` from `old`: after two rounds the next constant; past every constant
  -- a guessed cap, where it was or at the last constant, moved out by `1 + 2 + … + level` steps
  -- of a quarter of the width.
  let widen (round : Nat) (old v : Option Int) (next : Int → Option Int) (last : Option Int)
      (sign width : Int) : Option Int × Bool := match old, v with
    | some o, some v =>
      if o == v then (some v, false)
      else if last.all (sign * v > sign * ·) then
        let c := (last.map fun t => if sign * o > sign * t then o else t).getD o
        (some (c + sign * max 1 (width / 4) * (level * (level + 1) / 2)), true)
      else if round < 2 then (some v, false) else (next v, false)
    | _, v => (v, false)
  let mut R := R0
  let mut capped := ints.map fun _ => false
  for round in [0:4 * (T.length + 4)] do
    let I := image R specs
    let N := ((R.zip I).zip J).map fun ((r, i), j) => (r.join i).meet j
    let step := (((R.zip N).zip capped).zip J).map fun (((r, n), cap), j) =>
      if cap then (r, cap) else
        let width := match r.finite? with
          | some (l, h) => h - l + 1
          | none => 1
        let (hi, ch) := widen round r.hi n.hi (fun v => T.find? (v ≤ ·)) T.getLast? 1 width
        let (lo, cl) := widen round r.lo n.lo (fun v => T.reverse.find? (· ≤ v)) T.head? (-1) width
        ((⟨lo, hi⟩ : Itv).meet j, ch || cl)
    capped := step.map (·.2)
    if step.map (·.1) == R then break
    R := step.map (·.1)
  let finite : Name × Itv → Except String (Name × Int × Int) := fun (x, i) => match i.finite? with
    | some (l, h) => pure (x, l, h)
    | none => throw s!"`{P.ident x}` has no inferred bound"
  let Rb ← (ints.zip R).mapM finite
  let B ← (((ints.zip R).zip (image R [])).zip Jinvar).mapM fun (((x, r), i), j) =>
    finite (x, r.join (i.meet j))
  let I ← (inputs.zip ((within R).names P (P.invar ++ P.trans) inputs .next false)).mapM finite
  return (B, I, (Rb.zip B).filterMap fun (r, b) => if r == b then none else some r,
    capped.any id)

end Smv
end MCHammer
