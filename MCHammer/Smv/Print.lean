module

public import MCHammer.Smv.Translate
public import MCHammer.Counterexample.Replay

@[expose] public section

/-!
# Printing programs for messages

Messages show the expressions, specifications, and counterexamples of SMV
programs in NuSMV's syntax, with the identifiers and symbolic constants that
the reader recorded (`Program.idents`, `Program.symbols`).
Expressions print at most `printBudget` operators: once
the budget is spent, the rest prints as `…`, so that expressions that share
subexpressions exponentially often print in bounded time.

A replayed counterexample for `toAiger P` is shown as a trace of `P` in the
format of NuSMV's trace explainer: state `t` of the circuit trace is state
`1.(t+1)` of the program, and a name takes the value that the bits
`P.reduced.layout.cur name` (its inputs or latches) encode, before the
renumbering of `Program.reduction`. The inputs of the program
(`Program.ivars`) that the step from state `t` reads are shown as
`-> Input: 1.(t+2) <-` before the state they lead to, as NuSMV shows the
inputs that label a transition; the other names are shown in the states. The
first state and the first inputs list every name, later ones only the names
that change. A lasso ends with a copy of the state that its last state steps
back to, and, as in NuSMV, `-- Loop starts here` precedes every earlier state
equal to that copy.
As with NuSMV's `show_defines_in_traces` unset, `DEFINE`s are not shown: the
reader has expanded them.

Untrusted: messages only, which no theorem depends on.
-/

namespace MCHammer
namespace Smv

/-- `s`, in parentheses unless `top`. -/
def wrap (top : Bool) (s : String) : String := if top then s else s!"({s})"

/-- The SMV symbol of a binary operator. -/
def BinOp.symbol : BinOp → String
  | .and => "&" | .or => "|" | .xor => "xor" | .implies => "->" | .iff => "<->" | .eq => "="
  | .lt => "<" | .le => "<=" | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "mod"

namespace Program

variable (P : Program)

/-- A value of type `t` in SMV syntax. -/
def showValue (t : Ty) (v : Int) : String :=
  match t with
  | .bool => if v == 0 then "FALSE" else if v == 1 then "TRUE" else toString v
  | .range _ _ | .integer => toString v
  | .enum _ => match P.symbols.find? (·.2 == v) with
    | some (n, _) => n
    | none => toString v

/-- The identifier of a name. -/
def ident (n : Name) : String := P.idents.getD n s!"#{n}"

/-- Why the circuit of `P` cannot be model checked: a name of type `integer`, which no circuit
stores. -/
def unboundedError? : Option String :=
  ((P.vars ++ P.ivars).find? (·.2 == .integer)).map fun (x, _) =>
    s!"'{P.ident x}' has the unbounded type integer, which mc-hammer model checks only \
      within bounds (`mc_hammer bounds`)"

/-- The type of the name an expression reads, if it reads one directly. -/
def nameType? : Expr → Option Ty
  | .var n | .next n => some (P.typeOf n)
  | _ => none

/-- SMV syntax for an expression, printing at most `budget` more operators;
`top` omits the outer parentheses and `ty` is the type of its value. -/
partial def exprSmvB (top : Bool) (ty : Ty) (e : Expr) : StateM Nat String := do
  let budget ← get
  if budget = 0 then return "…"
  set (budget - 1)
  let sub (top : Bool) (ty : Ty) (e : Expr) := exprSmvB top ty e
  let bin (op : String) (t : Ty) (l r : Expr) : StateM Nat String := do
    let l ← sub false t l
    let r ← sub false t r
    return wrap top s!"{l} {op} {r}"
  let cmpType (l r : Expr) := (P.nameType? l).getD ((P.nameType? r).getD (.range 0 0))
  match e with
  | .const c => return P.showValue ty c
  | .var n => return P.ident n
  | .next n => return s!"next({P.ident n})"
  | .un .not (.bin .eq l r) => bin "!=" (cmpType l r) l r
  | .un .not a => return "!" ++ (← sub false .bool a)
  | .un .neg a => return "-" ++ (← sub false (.range 0 0) a)
  | .bin .eq l r => bin "=" (cmpType l r) l r
  | .bin op l r => match op with
    | .and | .or | .xor | .implies | .iff => bin op.symbol .bool l r
    | _ => bin op.symbol (.range 0 0) l r
  | .ite c t e =>
      let c ← sub false .bool c
      let t ← sub false ty t
      let e ← sub false ty e
      return wrap top s!"{c} ? {t} : {e}"

/-- The number of operators a printed expression shows before `…`. -/
def printBudget : Nat := 2000

/-- SMV syntax for an expression (`exprSmvB`); `top` omits the outer
parentheses. -/
def exprSmv (top : Bool) (ty : Ty) (e : Expr) : String :=
  (P.exprSmvB top ty e).run' printBudget

/-- SMV syntax for an LTL formula; `top` omits the outer parentheses. -/
def ltlSmv (top : Bool) : Ltl → String
  | .atom e => P.exprSmv top .bool e
  | .not a => "!" ++ ltlSmv false a
  | .and l r => wrap top s!"{ltlSmv false l} & {ltlSmv false r}"
  | .or l r => wrap top s!"{ltlSmv false l} | {ltlSmv false r}"
  | .implies l r => wrap top s!"{ltlSmv false l} -> {ltlSmv false r}"
  | .iff l r => wrap top s!"{ltlSmv false l} <-> {ltlSmv false r}"
  | .next a => s!"X {ltlSmv false a}"
  | .eventually a => s!"F {ltlSmv false a}"
  | .always a => s!"G {ltlSmv false a}"
  | .until l r => wrap top s!"{ltlSmv false l} U {ltlSmv false r}"
  | .release l r => wrap top s!"{ltlSmv false l} V {ltlSmv false r}"

/-- A description of specification `s` of `P`, such as
`LTLSPEC 0 (no_starvation): G (req -> F grant)`, or `none` if `s` refers to
no specification. -/
def describe? (s : Spec) : Option String :=
  let name := match P.specNames.find? (·.2 == s) with
    | some (n, _) => s!" ({n})"
    | none => ""
  match s with
  | .invar i => P.invarSpecs[i]?.map fun p => s!"INVARSPEC {i}{name}: {P.exprSmv true .bool p}"
  | .ltl i => P.ltlSpecs[i]?.map fun φ => s!"LTLSPEC {i}{name}: {P.ltlSmv true φ}"

end Program

/-- The Lean term that refers to specification `s`. -/
def Spec.toLean : Spec → String
  | .invar i => s!".invar {i}"
  | .ltl i => s!".ltl {i}"

/-- The value that the literals `v` of a name encode in a row of a replayed
counterexample. -/
def SVal.rowValue (v : SVal) (row : ByteArray) : Int :=
  v.offset + ((v.bits.zipIdx.map fun (lit, j) =>
    if Aiger.Counterexample.rowValue row lit then 2 ^ j else 0).sum : Nat)

/-- The path whose states give the names `names` the values `values` as an SMV trace, line by
line as NuSMV prints one, with the titles NuSMV gives the counterexamples of `INVARSPEC`s and
`LTLSPEC`s. `loop` is the state that the last state steps back to, for a lasso. -/
def Program.showTrace (P : Program) (names : List Name) (values : List (List Int))
    (loop : Option Nat) : String := Id.run do
  let index : Std.HashMap Name Nat := names.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  let value (row : List Int) (name : Name) : String :=
    P.showValue (P.typeOf name) (((index.get? name).bind (row[·]?)).getD 0)
  -- The declared names, then any other name the program mentions.
  let declared := P.declared
  let shown := declared ++ P.names.filter fun name => !declared.contains name
  let ivars := P.ivars.map Prod.fst
  let inputs := shown.filter ivars.contains
  let others := shown.filter fun name => !ivars.contains name
  let stateOf (row : List Int) : List String := others.map (value row)
  let rows := values.toArray
  let states := values ++ (loop.bind (values[·]?)).toList
  let final := (states.getLast?.map stateOf).getD []
  let description := if loop.isSome then "LTL Counterexample" else "AG alpha Counterexample"
  let mut lines := #[s!"Trace Description: {description} ", "Trace Type: Counterexample "]
  -- The value of every name as last shown.
  let mut shown : Std.HashMap Name String := {}
  for (row, t) in states.zipIdx do
    -- The inputs that the step from the previous state reads.
    if 0 < t && !inputs.isEmpty then
      lines := lines.push s!"  -> Input: 1.{t + 1} <-"
      for name in inputs do
        let v := value rows[t - 1]! name
        if shown[name]? != some v then
          lines := lines.push s!"    {P.ident name} = {v}"
          shown := shown.insert name v
    let state := stateOf row
    -- NuSMV marks every state of a lasso before the last that equals it.
    if loop.isSome && t + 1 < states.length && state == final then
      lines := lines.push "  -- Loop starts here"
    lines := lines.push s!"  -> State: 1.{t + 1} <-"
    for (name, v) in others.zip state do
      if shown[name]? != some v then
        lines := lines.push s!"    {P.ident name} = {v}"
        shown := shown.insert name v
  return "\n".intercalate lines.toList

end Smv
end MCHammer
