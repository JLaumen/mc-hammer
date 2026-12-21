module

public import MCHammer.Smv.Flatten
public import MCHammer.Smv.Simplify

@[expose] public section

/-!
# Elaborating SMV modules

The untrusted elaboration of a parsed module (`Smv/Parser`) into an `Smv.Program` (`toProgram`),
and the reader of SMV files, `parseProgramBytes` and `parseProgramFile`. Theorems are about the
`Program`, so elaboration only needs to fail rather than guess: it rejects every construct outside
the fragment of `Smv/Syntax`, and every program that NuSMV 2.7 rejects for its syntax, its types,
or the rules of its assignments and input variables (`docs/reference.md` lists the runtime
errors, which it does not check).

An enumeration of integers becomes the range of its smallest to its largest value, with an `INVAR`
that keeps it among its values when they leave gaps. Symbolic constants get integer codes, those of
each enumeration consecutive where possible, so that the translation stores them as a range.
Temporal operators may not occur under `?:`, `case`, comparisons, or arithmetic. `next` may only
appear in `TRANS`, in the right side of `next(x) := …`, and in an `LTLSPEC` (`toLtl`). A `case`
whose last condition is not `TRUE` is accepted only as the right side of an assignment, where no
matching condition means no value. Assignments follow NuSMV's rules (`checkAssigns`), and an
`IVAR` labels transitions: it is never assigned, and may not occur where a state alone is described.

`case` tables are walked without recursion along their branches, and names and constants whose
elaboration cannot fail are elaborated without allocating (`Context.isLeaf`). The assignments are
elaborated concurrently. Every `DEFINE` is elaborated once and every use shares the result
(`memoizeDefines`): `DEFINE`s that use each other repeatedly would otherwise expand to
exponentially large expressions.
-/

namespace MCHammer
namespace Smv
namespace Parser

/-! ## Symbolic constants -/

/-- Codes for the symbolic constants of the enumerations `types`, given by
their words below `count`, in order: the new constants of an enumeration get
the next free codes, so an enumeration whose known constants have the last
codes given out, such as one that shares its last constant with the previous
enumeration, stays consecutive. The result gives the code of every word and
the coded words in order. -/
def assignCodes (count : Nat) (types : List (List Nat)) : Array (Option Int) × Array Nat :=
    Id.run do
  let mut codes : Array (Option Int) := Array.replicate count none
  let mut order : Array Nat := #[]
  for words in types do
    for w in words do
      if (codes.getD w none).isNone then
        codes := codes.set! w (some order.size)
        order := order.push w
  return (codes, order)

/-! ## Expanding `DEFINE`s and checking types -/

/-- The type of an expression: a truth value, an integer, or a symbolic
constant. As in NuSMV since version 2.5.1, integers are not truth values:
`0` and `1` are integers. -/
inductive PType where
  | bool
  | int
  | sym
  deriving BEq, Inhabited

def PType.describe : PType → String
  | .bool => "a boolean"
  | .int => "an integer"
  | .sym => "a symbolic"

/-- The Boolean connectives, whose operands are truth values; the other
operators but `=` take integers. -/
def connective : BinOp → Bool
  | .and | .or | .xor | .implies | .iff => true
  | _ => false

/-- The elaborations of the body of a `DEFINE`, each computed on its first
use and shared by every later one: read in the current state (`cur`) and, for
`next(d)`, in the next state (`next`), where `next(…)` is not or is
(`…Next`) allowed; an elaboration where `next(…)` is allowed is the one where
it is not whenever that succeeds. Without them, every use would elaborate the
body again, and `DEFINE`s that use each other repeatedly would expand to
exponentially large expressions. -/
structure DefineMemo where
  cur : Thunk (Except String (Expr × PType))
  curNext : Thunk (Except String (Expr × PType))
  next : Thunk (Except String (Expr × PType))
  nextNext : Thunk (Except String (Expr × PType))
  deriving Inhabited

/-- What a word means in a program. A name and a symbolic constant carry the
expressions and right sides that read them, which every use shares. -/
inductive Meaning where
  | none
  /-- A name (`next` is `none` for an input), with its comparisons `x = k` with the constants `k`
  from `eqLo` on, for a small type. -/
  | var (name : Name) (type : PType) (cur : Expr) (next : Option Expr) (choice : Choice)
      (eqLo : Int) (eqs : Array Expr)
  /-- A `DEFINE`, with the shared elaborations of its body unless it reaches
  a cycle of `DEFINE`s. -/
  | define (body : Raw) (memo : Option DefineMemo)
  | symbol (code : Int) (expr : Expr) (choice : Choice)
  deriving Inhabited

/-- What the words of a program mean, their text for messages, and shared constants. -/
structure Context where
  meanings : Array Meaning
  words : Array String
  /-- `Expr.const k` and `Choice.expr (.const k)` for the small `k`, shared. -/
  consts : Array (Expr × Choice)

/-- `Expr.const k` and its right side, from `consts` when `k` is small. -/
def constOf (consts : Array (Expr × Choice)) (k : Int) : Expr × Choice :=
  if 0 ≤ k ∧ k.toNat < consts.size then consts[k.toNat]! else (.const k, .expr (.const k))

def Context.const (ctx : Context) (k : Int) : Expr × Choice := constOf ctx.consts k

@[inline] def Context.meaning (ctx : Context) (w : Nat) : Meaning := ctx.meanings.getD w .none

def Context.undeclared (ctx : Context) (w : Nat) : String :=
  s!"undeclared name '{ctx.words.getD w ""}'"

def circular : String := "DEFINEs are nested too deeply or circular"

/-- The expression is a leaf: a word that names a variable (that may be read here) or a
symbolic constant, a number, or a truth value. Its expression has no errors, so it is read off
the context without allocating. -/
def Context.isLeaf (ctx : Context) (allowNext : Bool) : Raw → Bool
  | .bool _ | .num _ => true
  | .word w => match ctx.meaning w with
    | .var .. | .symbol .. => true
    | _ => false
  | .nextWord w => match ctx.meaning w with
    | .var _ _ _ next .. => allowNext && next.isSome
    | .symbol .. => true
    | _ => false
  | _ => false

/-- The expression of a leaf. -/
def Context.leafExpr (ctx : Context) : Raw → Expr
  | .bool value => (ctx.const (if value then 1 else 0)).1
  | .num value => (ctx.const value).1
  | .word w => match ctx.meaning w with
    | .var _ _ e _ _ _ _ | .symbol _ e _ => e
    | _ => default
  | .nextWord w => match ctx.meaning w with
    | .var _ _ _ (some e) _ _ _ | .symbol _ e _ => e
    | _ => default
  | _ => default

/-- The value of a leaf that is a constant, or `none`. -/
def Context.leafConst? (ctx : Context) : Raw → Option Int
  | .bool value => some (if value then 1 else 0)
  | .num value => some value
  | .word w => match ctx.meaning w with
    | .symbol code _ _ => some code
    | _ => none
  | _ => none

/-- `Expr.eq` of two leaves, shared for a name and a constant. -/
def Context.leafEq (ctx : Context) (l r : Raw) : Expr :=
  let shared? := do
    let .word w := l | none
    let .var _ _ _ _ _ lo eqs := ctx.meaning w | none
    let k ← ctx.leafConst? r
    if lo ≤ k then eqs[(k - lo).toNat]? else none
  shared?.getD (.bin .eq (ctx.leafExpr l) (ctx.leafExpr r))

/-- The right side `Choice.expr` of a leaf read in the current state. -/
def Context.leafChoice (ctx : Context) : Raw → Choice
  | .bool value => (ctx.const (if value then 1 else 0)).2
  | .num value => (ctx.const value).2
  | .word w => match ctx.meaning w with
    | .var _ _ _ _ c _ _ | .symbol _ _ c => c
    | _ => default
  | raw => .expr (ctx.leafExpr raw)

def Context.leafType (ctx : Context) : Raw → PType
  | .bool _ => .bool
  | .num _ => .int
  | .word w | .nextWord w => match ctx.meaning w with
    | .var _ t .. => t
    | _ => .sym
  | _ => .bool

/-- Fail unless values of types `l` and `r` can be compared. -/
@[inline] def checkCompare (l r : PType) : Except String Unit :=
  if l != r then .error s!"cannot compare {l.describe} value with {r.describe} value"
  else .ok ()

/-- Fail unless a value of type `t` can be assigned to a name of type `target`. -/
@[inline] def checkAssign (target t : PType) : Except String Unit :=
  if target != t then .error s!"cannot assign {t.describe} value to {target.describe} variable"
  else .ok ()

/-- The right side of a leaf that is not read in the next state, for a name
of type `target`, or `none` for another expression. -/
@[inline] def Context.leafRhs? (ctx : Context) (allowNext : Bool) (target : PType) (raw : Raw) :
    Option (Except String Choice) :=
  if ctx.isLeaf allowNext raw && !(raw matches .nextWord _) then
    some do checkAssign target (ctx.leafType raw); return ctx.leafChoice raw
  else none

/-- `raw` with the `DEFINE`s at its head replaced by their bodies, with the
fuel left; `fuel` bounds the nesting of `DEFINE`s, which rules out cycles. -/
partial def resolve (ctx : Context) (fuel : Nat) (raw : Raw) : Except String (Raw × Nat) :=
  match raw with
  | .word w | .nextWord w =>
      match ctx.meaning w with
      | .define body _ =>
          if fuel = 0 then .error circular
          else if raw matches .word _ then resolve ctx (fuel - 1) body
          else do resolve ctx (fuel - 1) (← body.shift)
      | _ => .ok (raw, fuel)
  | _ => .ok (raw, fuel)

/-- The branches `c₁ ? t₁ : c₂ ? t₂ : … : e` of a chain of `ite`s, and `e`, found without
recursion. -/
def chain (raw : Raw) : Array (Raw × Raw) × Raw := Id.run do
  let mut branches := #[]
  let mut r := raw
  repeat
    let .ite c t e := r | break
    branches := branches.push (c, t)
    r := e
  return (branches, r)

/-- The elements of a set, followed through `DEFINE`s, each with the fuel
left for it: its members, with `union`s flattened. -/
partial def elements (ctx : Context) (fuel : Nat) (raw : Raw) :
    Except String (List (Raw × Nat)) := do
  let (r, f) ← resolve ctx fuel raw
  match r with
  | .set elems => return (← elems.mapM (elements ctx f)).flatten
  | r => return [(r, f)]

mutual

/-- An expression with its type; `allowNext` permits `next(…)`. -/
partial def toExpr (ctx : Context) (allowNext : Bool) (fuel : Nat) :
    Raw → Except String (Expr × PType)
  | raw@(.bool _) | raw@(.num _) => .ok (ctx.leafExpr raw, ctx.leafType raw)
  | .word w =>
      match ctx.meaning w with
      | .var _ t e _ _ _ _ => .ok (e, t)
      | .symbol _ e _ => .ok (e, .sym)
      | .define _ (some memo) => (if allowNext then memo.curNext else memo.cur).get
      | .define body none =>
          if fuel = 0 then .error circular else toExpr ctx allowNext (fuel - 1) body
      | .none => .error (ctx.undeclared w)
  | .nextWord w =>
      match ctx.meaning w with
      | .var _ t _ next _ _ _ =>
          if !allowNext then .error "next(…) is only allowed in TRANS and next(x) := …"
          else match next with
            | some e => .ok (e, t)
            | none =>
                .error s!"next cannot apply to the input variable '{ctx.words.getD w ""}'"
      | .symbol _ e _ => .ok (e, .sym)
      | .define _ (some memo) => (if allowNext then memo.nextNext else memo.next).get
      | .define body none =>
          if fuel = 0 then .error circular else do toExpr ctx allowNext (fuel - 1) (← body.shift)
      | .none => .error (ctx.undeclared w)
  | .not arg => do return (.un .not (← boolArg ctx allowNext fuel arg), .bool)
  | .neg arg => do return (.un .neg (← intArg ctx allowNext fuel arg), .int)
  | .bin .eq l r => do
      let (l, lt) ← toExpr ctx allowNext fuel l
      let (r, rt) ← toExpr ctx allowNext fuel r
      checkCompare lt rt
      return (.bin .eq l r, .bool)
  | .bin op l r => do
      let arg := if connective op then boolArg ctx allowNext fuel else intArg ctx allowNext fuel
      let e : Expr := .bin op (← arg l) (← arg r)
      return (e, match op with | .add | .sub | .mul | .div | .mod => .int | _ => .bool)
  | .mem l r => do
      let (x, xt) ← toExpr ctx allowNext fuel l
      let mut result : Expr := .const 0
      for (elem, f) in (← elements ctx fuel r).reverse do
        match elem with
        | .range lo hi =>
            if xt != .int then throw "a range of integers contains only integers"
            let inRange := Expr.bin .and (.bin .le (ctx.const lo).1 x) (.bin .le x (ctx.const hi).1)
            result := .bin .or inRange result
        | elem =>
            let (e, et) ← toExpr ctx allowNext f elem
            checkCompare xt et
            result := .bin .or (.bin .eq x e) result
      return (result, .bool)
  | raw@(.ite ..) => do
      let (branches, last) := chain raw
      let (last, ty) ← toExpr ctx allowNext fuel last
      let done ← branches.mapM fun (c, t) => do
        let c ← boolArg ctx allowNext fuel c
        let (t, tt) ← toExpr ctx allowNext fuel t
        if tt != ty then throw s!"the branches have {tt.describe} and {ty.describe} value"
        return (c, t)
      return (done.foldr (fun (c, t) e => .ite c t e) last, ty)
  | .toint arg => do
      match ← toExpr ctx allowNext fuel arg with
      | (e, .bool) => return (.ite e (ctx.const 1).1 (ctx.const 0).1, .int)
      | (e, .int) => return (e, .int)
      | (_, .sym) => throw "toint takes a boolean or an integer value, found a symbolic value"
  | .set [] =>
      .error "a case without a final TRUE condition is only allowed as the right side of an \
        assignment"
  | .set _ => .error "a set is only allowed after `in` and as the right side of an assignment"
  | .range _ _ =>
      .error "a range is only allowed in a set, after `in`, and as the right side of an assignment"
  | .temporal _ _ | .temporal2 _ _ _ =>
      .error "temporal operators are only allowed in specifications, and not under ?:, case, \
        comparisons, or arithmetic"

/-- A truth value. Connectives and comparisons of leaves, the bulk of `case`
conditions, are checked here directly; they give what `toExpr` gives. -/
partial def boolArg (ctx : Context) (allowNext : Bool) (fuel : Nat) (raw : Raw) :
    Except String Expr :=
  match raw with
  | .bin .eq l r =>
      if ctx.isLeaf allowNext l && ctx.isLeaf allowNext r then do
        checkCompare (ctx.leafType l) (ctx.leafType r)
        return ctx.leafEq l r
      else general
  | .bin op l r =>
      if connective op then
        return .bin op (← boolArg ctx allowNext fuel l) (← boolArg ctx allowNext fuel r)
      else general
  | .not arg => return .un .not (← boolArg ctx allowNext fuel arg)
  | _ => general
where
  general : Except String Expr := do
    let (e, t) ← toExpr ctx allowNext fuel raw
    if t != .bool then throw s!"expected a boolean value, found {t.describe} value"
    return e

partial def intArg (ctx : Context) (allowNext : Bool) (fuel : Nat) (raw : Raw) :
    Except String Expr := do
  let (e, t) ← toExpr ctx allowNext fuel raw
  if t != .int then throw s!"expected an integer value, found {t.describe} value"
  return e

end

/-- The table of the rows `rows` that ends in `last`. -/
def chainRows (rows : Array (Expr × Choice)) (last : Choice) : Choice :=
  rows.foldr (fun (cond, t) e => .ite cond t e) last

/-- The largest set that a right side lists as a range of integers. -/
def maxRangeChoices : Nat := 4096

mutual

/-- `rows` followed by the rows of the `case` table `raw`, of right sides for
a name of type `target`, and the right side that ends it. The table is
walked along its branches, through `DEFINE`s, without recursion. -/
partial def rowsOf (ctx : Context) (allowNext : Bool) (target : PType) (fuel : Nat) (raw : Raw)
    (rows : Array (Expr × Choice) := #[]) : Except String (Array (Expr × Choice) × Choice) :=
  match raw with
  | .ite c t e => do
      let c ← boolArg ctx allowNext fuel c
      let t ← toChoice ctx allowNext target fuel t
      let rows := rows.push (c, t)
      if e matches .ite .. then rowsOf ctx allowNext target fuel e rows
      else
        let (e, f) ← resolve ctx fuel e
        rowsOf ctx allowNext target f e rows
  | last => do return (rows, ← toChoice ctx allowNext target fuel last)

/-- The right side of an assignment to a name of type `target`. -/
partial def toChoice (ctx : Context) (allowNext : Bool) (target : PType) (fuel : Nat) (raw : Raw) :
    Except String Choice :=
  if let some r := ctx.leafRhs? allowNext target raw then r else do
  let (raw, fuel) ← resolve ctx fuel raw
  match raw with
  | .ite .. =>
      let (rows, last) ← rowsOf ctx allowNext target fuel raw
      return chainRows rows last
  | .set _ | .range _ _ =>
      let mut choices : Array Expr := #[]
      for (elem, f) in ← elements ctx fuel raw do
        match elem with
        | .range lo hi =>
            checkAssign target .int
            if hi - lo ≥ maxRangeChoices then throw "the range is too large for a set of choices"
            for i in List.range (hi - lo + 1).toNat do
              choices := choices.push (ctx.const (lo + i)).1
        | elem => choices := choices.push (← choiceValue ctx allowNext target f elem)
      return .set choices.toList
  | raw =>
      match ctx.leafRhs? allowNext target raw with
      | some r => r
      | none => return .expr (← choiceValue ctx allowNext target fuel raw)

/-- A value of a right side for a name of type `target`. -/
partial def choiceValue (ctx : Context) (allowNext : Bool) (target : PType) (fuel : Nat)
    (raw : Raw) : Except String Expr := do
  let (e, t) ← if ctx.isLeaf allowNext raw then pure (ctx.leafExpr raw, ctx.leafType raw)
    else toExpr ctx allowNext fuel raw
  checkAssign target t
  return e

end

/-- The type of a declaration, given the codes of the words, and an `INVAR`
for the gaps of an enumeration of integers. -/
def declType (codes : Array (Option Int)) (n : Name) : RawTy → Ty × Option Expr
  | .bool => (.bool, none)
  | .integer => (.integer, none)
  | .range lo hi => (.range lo hi, none)
  | .ints values =>
      let sorted := (values.mergeSort (· ≤ ·)).eraseReps
      let lo := sorted.headD 0
      let hi := sorted.getLastD 0
      if sorted.length == (hi - lo + 1).toNat then (.range lo hi, none)
      else
        let member (v : Int) (rest : Expr) : Expr := .bin .or (.bin .eq (.var n) (.const v)) rest
        (.range lo hi, some (sorted.foldr member (.const 0)))
  | .symbols words =>
      (.enum ((words.filterMap fun w => codes.getD w none).mergeSort (· ≤ ·)).eraseReps, none)

def RawTy.ptype : RawTy → PType
  | .bool => .bool
  | .integer | .range _ _ | .ints _ => .int
  | .symbols _ => .sym

/-- An elaboration whose errors are prefixed by `place`, where they occur. -/
def within {α : Type} (place : String) : Except String α → Except String α :=
  Except.mapError (s!"{place}: {·}")

/-- How an error message refers to a specification: by its `NAME`, or by its
kind and position. -/
def specPlace (words : Array String) (name : Option Nat) (s : Spec) : String :=
  match name, s with
  | some n, _ => s!"specification {words.getD n ""}"
  | none, .invar i => s!"INVARSPEC {i} (counting from 0)"
  | none, .ltl i => s!"LTLSPEC {i} (counting from 0)"

/-! ## Grouping `case` tables

A table whose every condition compares one name `x` with a constant
(`Expr.key`), such as a transition table of rows `state = 3 & input = a : …`,
is regrouped as a table over the constants of `x` (`groupTable`): one branch
`x = k` per constant `k`, in order of first occurrence, holding the rows for
`k` in their order. Conditions that compare `x` with different constants
exclude each other, so rows for different constants may change places, and
the table keeps its meaning (unproved: the reader is untrusted). The kernel,
which checks a counterexample by walking the tables, and the translation,
which splits them over the bits of `x`, then visit one branch per constant and
the rows of one constant, rather than every row before the one that matches. -/

/-- The name that a condition first compares with a constant. -/
def leadName : Expr → Option Name
  | .bin .eq (.var y) (.const _) | .bin .eq (.const _) (.var y) => some y
  | .bin .and l _ => leadName l
  | _ => none

/-- A condition `c` with its comparison of `x` with a constant (`Expr.key`)
replaced by `TRUE` and dropped from a conjunction, for the rows of a group
`x = k`: in that group, `c` has the truth of the result. -/
def stripKey (x : Name) : Expr → Expr
  | .bin .eq (.var y) (.const k) | .bin .eq (.const k) (.var y) =>
      if y = x then .const 1 else .bin .eq (.var y) (.const k)
  | .bin .and l r =>
      match l.key x with
      | some _ => match stripKey x l with
        | .const 1 => r
        | l => .bin .and l r
      | none => match stripKey x r with
        | .const 1 => l
        | r => .bin .and l r
  | c => c

/-- The table of the rows `rows` that ends in `last`, grouped if it has at least 16 rows by the
constants of the name that its first condition compares, if at most 4 of its conditions do not
compare that name with a constant and it ends in a right side that can be repeated cheaply. The
rows whose conditions do not compare the name belong to every group, and end the table; the rows
that do lose that comparison (`stripKey`). -/
def groupTable (rows : Array (Expr × Choice)) (last : Choice) : Choice := Id.run do
  let c := chainRows rows last
  let small := match last with
    | .set [] | .expr (.const _) | .expr (.var _) => true
    | _ => false
  if rows.size < 16 || !small then return c
  let some x := leadName rows[0]!.1 | return c
  let mut index : Std.HashMap Int Nat := {}
  let mut groups : Array (Int × Array (Expr × Choice)) := #[]
  let mut unkeyed : Array (Expr × Choice) := #[]
  for row in rows do
    match row.1.key x with
    | none =>
        if unkeyed.size = 4 then return c
        unkeyed := unkeyed.push row
        groups := groups.map fun (k, g) => (k, g.push row)
    | some k =>
        match index[k]? with
        | some i => groups := groups.modify i fun (k, g) => (k, g.push (stripKey x row.1, row.2))
        | none =>
            index := index.insert k groups.size
            groups := groups.push (k, unkeyed.push (stripKey x row.1, row.2))
  if groups.size < 2 then return c
  return groups.foldr (fun (k, g) e => .ite (.bin .eq (.var x) (.const k)) (chainRows g last) e)
    (chainRows unkeyed last)

/-- The right side of an assignment to a name of type `target`, with its
`case` table grouped (`groupTable`). -/
def toRhs (ctx : Context) (allowNext : Bool) (target : PType) (fuel : Nat) (raw : Raw) :
    Except String Choice := do
  let (r, f) ← resolve ctx fuel raw
  match r with
  | .ite .. =>
      let (rows, last) ← rowsOf ctx allowNext target f r
      return groupTable rows last
  | _ => toChoice ctx allowNext target fuel raw

/-- The nodes that `roots` reach along `deps` and that reach no cycle, each after the nodes it
reaches, and the first node found to close a cycle: an iterative depth-first search. -/
def acyclicOrder (deps : Nat → Array Nat) (roots : Array Nat) : Array Nat × Option Nat := Id.run do
  -- 1: on the stack, 2: reaches no cycle, 3: reaches a cycle.
  let mut state : Std.HashMap Nat UInt8 := {}
  let mut order := #[]
  let mut closing := none
  for root in roots do
    if state.contains root then continue
    -- Each frame is a node, the nodes it reaches in one step, and the next of them to visit.
    let mut stack := #[(root, deps root, 0)]
    state := state.insert root 1
    while h : 0 < stack.size do
      let (v, ds, i) := stack[stack.size - 1]
      if h : i < ds.size then
        stack := stack.set! (stack.size - 1) (v, ds, i + 1)
        let d := ds[i]
        match state[d]? with
        | none => state := state.insert d 1; stack := stack.push (d, deps d, 0)
        | some 1 => closing := closing <|> some d; state := state.insert v 3
        | some 3 => state := state.insert v 3
        | _ => pure ()
      else
        stack := stack.pop
        if state[v]? == some 1 then
          state := state.insert v 2
          order := order.push v
        else if h : 0 < stack.size then
          -- `v` reaches a cycle, and so does the node that reaches `v`.
          state := state.insert stack[stack.size - 1].1 3
  return (order, closing)

/-- `ctx` with the elaborations of the bodies of the `DEFINE`s that reach no
cycle of `DEFINE`s shared (`DefineMemo`). The `DEFINE`s get their memos in an
order where every `DEFINE` comes after those it uses, so that elaborating a
body reads the memos of the `DEFINE`s in it; one that reaches a cycle keeps
expanding its body at every use, which reports the cycle when the fuel runs
out. -/
def memoizeDefines (ctx : Context) (defines : Array (Nat × Raw)) (fuel : Nat) : Context := Id.run do
  let deps (w : Nat) : Array Nat := match ctx.meaning w with
    | .define body _ => (body.words #[]).filter fun d => (ctx.meaning d matches .define ..)
    | _ => #[]
  let mut ctx := ctx
  for w in (acyclicOrder deps (defines.map (·.1))).1 do
    if let .define body _ := ctx.meaning w then
      let c := ctx
      -- Where `next(…)` is allowed, a body that elaborates without it shares
      -- that elaboration: structurally equal expressions that are different
      -- objects would make the translation compare them node by node.
      let elaborate (allowNext shifted : Bool) := Thunk.mk fun _ =>
        if shifted then do toExpr c allowNext fuel (← body.shift) else toExpr c allowNext fuel body
      let cur := elaborate false false
      let next := elaborate false true
      let again (plain : Thunk (Except String (Expr × PType))) (shifted : Bool) := Thunk.mk fun _ =>
        match plain.get with
        | .ok r => .ok r
        | .error _ => (elaborate true shifted).get
      ctx := { ctx with meanings := ctx.meanings.set! w (.define body (some
        { cur, next, curNext := again cur false, nextNext := again next true })) }
  return ctx

/-! ## The rules of assignments and inputs

NuSMV rejects programs that break the rules of its assignments or use an
`IVAR` where it does not label a transition. The checks look at the names
that the elaborated expressions read, which `DEFINE`s no longer hide, coded
as `2 * x` for `x` and `2 * x + 1` for `next(x)` (`readLeaf`), and visit
every shared subexpression once (`Expr.foldSeen`). -/

/-- The code of the name that a leaf reads. -/
@[inline] def readLeaf : Expr → Option Name
  | .var x => some (2 * x)
  | .next x => some (2 * x + 1)
  | _ => none

/-- The codes of the names read so far, with the subexpressions visited. -/
abbrev Reads := Std.HashSet Name × Smv.ExprSet

/-- Add the names that `e` reads. -/
@[inline] def addReads (r : Reads) (e : Expr) : Reads :=
  e.foldSeen readLeaf (fun s n => s.insert n) r

/-- Add the names that a right side reads, walking a table along its rows. -/
def choiceReads : Reads → Choice → Reads
  | r, .expr e => addReads r e
  | r, .set es => es.foldl addReads r
  | r, .ite c t e => choiceReads (choiceReads (addReads r c) t) e

/-- How a message shows the left side of an assignment to `x`. -/
def assignPlace (x : String) : AssignKind → String
  | .init => s!"init({x})"
  | .next => s!"next({x})"
  | .invar => s!"{x} := …"

/-- NuSMV's rules for assignments, given the names that each right side
reads (`readLeaf`). A variable is assigned once: by `x := …`, or by
`init(x) := …` and `next(x) := …`. And no assignment depends on itself
without a `next` in between: `x := e` and `init(x) := e` depend on the
assignments `y := …` and `init(y) := …` of the names `y` of `e`, and
`next(x) := e` also on the assignments `next(y) := …` of the names `next(y)`
of `e`. As in NuSMV, a name read in the next state does not lead to `y := …`. -/
def checkAssigns (ident : Name → String) (assigns : List (Assign × Std.HashSet Name)) :
    Except String Unit := do
  -- The node of an assignment: `2 * x` for `x` and `init(x)`, `2 * x + 1`
  -- for `next(x)`, with the nodes it depends on.
  let node (a : Assign) : Name := if a.kind == .next then 2 * a.var + 1 else 2 * a.var
  let mut kinds : Std.HashMap Name (List AssignKind) := {}
  let mut edges : Std.HashMap Name (Array Name) := {}
  for (a, reads) in assigns do
    let known := kinds.getD a.var []
    if known.contains a.kind then throw s!"multiple assignment: {assignPlace (ident a.var) a.kind}"
    if (a.kind == .invar && !known.isEmpty) || known.contains .invar then
      throw s!"'{ident a.var}' is assigned both by {ident a.var} := … and by init({ident a.var}) \
        or next({ident a.var})"
    kinds := kinds.insert a.var (a.kind :: known)
    edges := edges.insert (node a) reads.toArray
  if let some d := (acyclicOrder (edges.getD · #[]) (assigns.toArray.map (node ·.1))).2 then
    let shown := if d % 2 == 0 then ident (d / 2) else s!"next({ident (d / 2)})"
    throw s!"recursively defined: {shown} depends on itself through assignments without next"

/-- An LTL formula; temporal-free subformulas become atoms. As in NuSMV,
temporal operators may only be under the Boolean connectives and other
temporal operators, not under `?:`, `case`, comparisons, or arithmetic. An
atom that reads names only in the next state, `next(x) = k`, is `X` of the
atom read in the current state; one that reads both is split along its
connectives. -/
partial def toLtl (ctx : Context) (fuel : Nat) (raw : Raw) : Except String Ltl :=
  if raw.isTemporal then connectives else
  match boolArg ctx false fuel raw with
  | .ok e => return .atom e
  | .error _ => do
    let e ← boolArg ctx true fuel raw
    if (addReads ({}, {}) e).1.all (· % 2 == 1) then
      return .next (.atom (e.simplify (fun _ => none) fun y => some (.var y)))
    else match raw with
      | .not _ | .bin .and .. | .bin .or .. | .bin .xor .. | .bin .implies .. | .bin .iff .. =>
        connectives
      | _ => .error "an atom of an LTLSPEC reads names in both the current and the next state"
where
  connectives : Except String Ltl :=
    match raw with
    | .not arg => return .not (← toLtl ctx fuel arg)
    | .bin op l r => do
        let l ← toLtl ctx fuel l
        let r ← toLtl ctx fuel r
        match op with
        | .and => return .and l r
        | .or => return .or l r
        | .xor => return .not (.iff l r)
        | .implies => return .implies l r
        | .iff => return .iff l r
        | _ => .error "comparisons and arithmetic cannot take temporal arguments"
    | .temporal .next arg => return .next (← toLtl ctx fuel arg)
    | .temporal .eventually arg => return .eventually (← toLtl ctx fuel arg)
    | .temporal .always arg => return .always (← toLtl ctx fuel arg)
    | .temporal2 .until l r => return .until (← toLtl ctx fuel l) (← toLtl ctx fuel r)
    | .temporal2 .release l r => return .release (← toLtl ctx fuel l) (← toLtl ctx fuel r)
    | _ =>
      .error "temporal operators can only be arguments of Boolean connectives and temporal \
        operators"

/-- The constants below this share their expressions. -/
def smallConsts : Nat := 65536

/-- A name of a type with fewer values than this shares its comparisons with
constants. -/
def sharedComparisons : Int := 4096

/-- The context of the module `m` whose words are `words`, before its `DEFINE`s are memoized,
given the codes of its symbolic constants (`assignCodes`), with the expressions that elaborated
expressions share. -/
def Context.ofModule (words : Array String) (m : RawModule) (codes : Array (Option Int))
    (symbols : Array Nat) : Context := Id.run do
  let declared := m.vars.toList ++ m.ivars.toList
  let constCount := min smallConsts (symbols.size + 2 + declared.foldl (fun k (_, t) =>
    match t with
    | .range _ hi => max k hi.toNat
    | .ints values => values.foldl (fun k v => max k v.toNat) k
    | _ => k) 0)
  let consts := (List.range constCount).toArray.map fun (k : Nat) =>
    ((.const k : Expr), Choice.expr (.const k))
  let const := constOf consts
  let mut meanings : Array Meaning := Array.replicate words.size .none
  for ((w, t), n) in declared.zipIdx do
    let (lo, hi) := match declType codes n t with
      | (.bool, _) => (0, 1)
      | (.range lo hi, _) => (lo, hi)
      | (.enum values, _) => (values.foldl min (values.headD 0), values.foldl max (values.headD 0))
      | (.integer, _) => (0, -1)
    let cur := Expr.var n
    let eqs := if hi - lo < sharedComparisons then
        (List.range (hi - lo + 1).toNat).toArray.map fun (i : Nat) =>
          Expr.bin .eq cur (const (lo + i)).1
      else #[]
    let next := if n < m.vars.size then some (.next n) else none
    meanings := meanings.set! w (.var n t.ptype cur next (.expr cur) lo eqs)
  for (w, body) in m.defines do
    meanings := meanings.set! w (.define body none)
  for w in symbols do
    let code := (codes.getD w none).getD 0
    let (e, c) := const code
    meanings := meanings.set! w (.symbol code e c)
  return { meanings, words, consts }

/-- The program of a parsed module whose words are `words`, or why NuSMV rejects it. -/
def toProgram (words : Array String) (m : RawModule) : Except String Program := do
  let declaredTypes := m.vars.toList ++ m.ivars.toList
  let mut taken : Array Bool := Array.replicate words.size false
  for w in declaredTypes.map (·.1) ++ m.defines.toList.map (·.1) do
    if taken.getD w false then throw "a name is declared twice"
    taken := taken.set! w true
  let mut named : Array Bool := Array.replicate words.size false
  for s in m.specs do
    if let some w := s.name then
      if named.getD w false then throw "two specifications have the same NAME"
      named := named.set! w true
  let enums := declaredTypes.filterMap fun (_, t) => match t with
    | .symbols ws => some ws
    | _ => none
  let (codes, symbols) := assignCodes words.size (enums ++ [m.constants.toList])
  for w in symbols do
    if taken.getD w false then
      throw s!"'{words.getD w ""}' is both a name and a symbolic constant"
  let fuel := m.defines.size + 1
  let ctx := memoizeDefines (Context.ofModule words m codes symbols) m.defines fuel
  let types := declaredTypes.zipIdx.map fun ((_, t), n) => (n, declType codes n t)
  -- The names from `m.vars.size` on are the `IVAR`s.
  let isInput (n : Name) : Bool := m.vars.size ≤ n
  let ident (n : Name) : String := words.getD (declaredTypes.getD n default).1 ""
  let readsOf (rhs : Choice) : Std.HashSet Name := (choiceReads ({}, {}) rhs).1
  -- Fail if `reads` has an input, as NuSMV does where inputs do not label transitions.
  let noInputs (where_ : String) (reads : Std.HashSet Name) : Except String Unit :=
    match (reads.toList.filter fun c => isInput (c / 2)).min? with
    | some c => throw s!"the input variable '{ident (c / 2)}' cannot occur in {where_}"
    | none => pure ()
  -- A constraint of a section, where `next` is allowed when `allowNext` and inputs when `inputs`.
  let constraint (section_ : String) (allowNext inputs : Bool) (raw : Raw) :
      Except String Expr := do
    let e ← boolArg ctx allowNext fuel raw
    unless inputs do noInputs section_ (readsOf (.expr e))
    return e
  let exprs (section_ : String) (allowNext inputs : Bool) (raws : Array Raw) :=
    raws.toList.zipIdx.mapM fun (raw, i) =>
      within s!"{section_} {i} (counting from 0)" (constraint section_ allowNext inputs raw)
  -- Every `DEFINE` is an expression or a right side, also one that nothing reads.
  for (w, _) in m.defines do
    if let .error message := toExpr ctx true fuel (.word w) then
      unless [PType.bool, .int, .sym].any fun t => (toChoice ctx true t fuel (.word w)).isOk do
        throw s!"DEFINE {words.getD w ""}: {message}"
  let assign (a : RawAssign) : Except String (Assign × Std.HashSet Name) := do
    let var := words.getD a.var ""
    let (n, t) ← match ctx.meaning a.var with
      | .var n t .. => pure (n, t)
      | .define .. => throw s!"'{var}' is a DEFINE and cannot be assigned"
      | _ => throw s!"assignment to undeclared variable '{var}'"
    let place := assignPlace var a.kind
    if isInput n then throw s!"{place}: the input variable '{var}' cannot be assigned"
    let rhs ← within place do toRhs ctx (a.kind == .next) t fuel a.rhs
    let reads := readsOf rhs
    unless a.kind == .next do within place (noInputs "the right side" reads)
    return ({ kind := a.kind, var := n, rhs }, reads)
  -- The assignments are elaborated concurrently: a transition table can have
  -- hundreds of thousands of rows.
  let assigns ← (m.assigns.map fun a => Task.spawn fun _ => assign a).toList.mapM (·.get)
  checkAssigns ident assigns
  -- The specifications, each with its `Spec`: the logics are counted from 0.
  let mut counts : Array Nat := #[0, 0]
  let mut specs : Array (Spec × RawSpec) := #[]
  for s in m.specs do
    let i := match s.logic with | .none => 0 | .ltl => 1
    let n := counts[i]!
    counts := counts.set! i (n + 1)
    specs := specs.push ((match s.logic with | .none => .invar n | .ltl => .ltl n), s)
  let specsOf (logic : Logic) := specs.toList.filter (·.2.logic == logic)
  let decls := types.map fun (n, (ty, _)) => (n, ty)
  return {
    vars := decls.take m.vars.size
    ivars := decls.drop m.vars.size
    assigns := assigns.map (·.1)
    init := ← exprs "INIT" false false m.init
    invar := types.filterMap (·.2.2) ++ (← exprs "INVAR" false false m.invar)
    trans := ← exprs "TRANS" true true m.trans
    fairness := ← exprs "FAIRNESS" false true m.fairness
    invarSpecs := ← (specsOf .none).mapM fun (s, spec) =>
      within (specPlace words spec.name s) (constraint "INVARSPEC" false false spec.raw)
    ltlSpecs := ← (specsOf .ltl).mapM fun (s, spec) => within (specPlace words spec.name s) do
      toLtl ctx fuel spec.raw
    specNames := specs.toList.filterMap fun (s, spec) => spec.name.map fun w => (words.getD w "", s)
    symbols := symbols.toList.map fun w => (words.getD w "", (codes.getD w none).getD 0)
    idents := declaredTypes.map fun (w, _) => words.getD w "" }

end Parser

/-- Parse an SMV program from its bytes. -/
def parseProgramBytes (input : ByteArray) : Except String Program := do
  let lexed ← Parser.lex input
  match (Parser.modules.run lexed).run 0 with
  | .ok ms pos =>
      unless pos = lexed.kinds.size do throw "unexpected input after the modules"
      let (words, m) ← Parser.flatten lexed.words ms
      Parser.toProgram words m
  | .error message _ => throw message

/-- The program of an SMV file; an error names the file. -/
def parseProgramFile (path : System.FilePath) : IO Program := do
  match parseProgramBytes (← IO.FS.readBinFile path) with
  | .ok program => return program
  | .error message => throw <| IO.userError s!"{path}: {message}"

/-- Whether `path` names an SMV program rather than an AIGER circuit. -/
def isProgramPath (path : String) : Bool := path.endsWith ".smv" || path.endsWith ".nusmv"

end Smv
end MCHammer
