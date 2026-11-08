import MCHammer.ModelCheck.Circuit
import MCHammer.Smv.Quote

/-!
# Goals about programs

For a concrete SMV program `P`, `mc_hammer` proves `P.Correct`, `P.Incorrect` (or `¬ P.Correct`),
and for one specification `s`, `P.Satisfies s` and `P.Violates s` (or `¬ P.Satisfies s`), through
one target, the program `q` that rIC3 checks in one run: `P` itself, or `P.only s` for a goal
about `s`. It proves `q.Correct` from `(Smv.toAiger q).IsSafe ∧ (Smv.toAiger q).IsLive`, using the
verified translation (`Smv.Program.correct_of_isSafe_and_isLive`), and refutes a specification
from a counterexample that rIC3 finds for `Smv.toAiger q` and that a compiled check checks against
`P` itself (`Smv.Program.refutesInvar`, `Smv.Program.refutesLtl`). Messages name the specification
that a counterexample violates, and show it as an SMV trace (`Smv.Program.showTrace`). Safety
property `i` and justice property `j` of the circuit are the program's invariant specification `i`
and LTL specification `j`.

Loading the program and the translation run in tasks, as `inTask` explains, so that they do not
count against `maxHeartbeats`; the translation starts its rIC3 run as soon as it finishes.
-/

open Lean
open Lean.Meta

namespace MCHammer

/-- A goal about a program: the program, the specification `s` of a goal `P.Satisfies s` or
`P.Violates s` (`none` for `P.Correct` and `P.Incorrect`), and whether the goal claims that the
specifications hold. -/
structure ProgramGoal where
  program : Expr
  spec : Option Expr
  correct : Bool

/-- Recognize `P.Correct`, `P.Incorrect`, `¬ P.Correct`, `P.Satisfies s`, `P.Violates s`, and
`¬ P.Satisfies s` for a program `P`. -/
def programGoal? (target : Expr) : Option ProgramGoal :=
  let negated := target.isAppOfArity ``Not 1
  let inner := if negated then target.appArg! else target
  if inner.isAppOfArity ``Smv.Program.Correct 1 then
    some ⟨inner.appArg!, none, !negated⟩
  else if !negated && inner.isAppOfArity ``Smv.Program.Incorrect 1 then
    some ⟨inner.appArg!, none, false⟩
  else if inner.isAppOfArity ``Smv.Program.Satisfies 2 then
    some ⟨inner.appFn!.appArg!, some inner.appArg!, !negated⟩
  else if !negated && inner.isAppOfArity ``Smv.Program.Violates 2 then
    some ⟨inner.appFn!.appArg!, some inner.appArg!, false⟩
  else none

/-- The value of the program term `e` (`loadedValue`). -/
def programValue : Expr → MetaM Smv.Program :=
  loadedValue ``Smv.Program ``Smv.PackedProgram.decode
    (Smv.unquotePackedProgram? · |>.map (·.decode))

/-- The value of the specification term `e` of the program `programExpr` with value `program`: a
`Spec` term of constructors and numerals, or `programExpr.spec name` for a string literal `name`,
is read directly (a wrong reading fails the kernel's check); any other term is evaluated with
`evalExpr`. -/
private def specValue (programExpr : Expr) (program : Smv.Program) (e : Expr) :
    MetaM Smv.Spec := do
  if let some spec := Smv.Unquote.spec? e then return spec
  if e.isAppOfArity ``Smv.Program.spec 2 && e.appFn!.appArg! == programExpr then
    if let .lit (.strVal name) := e.appArg! then return program.spec name
  unsafe evalExpr Smv.Spec (mkConst ``Smv.Spec) e

/-! ## Counterexamples -/

/-- The values of `names` in the states of a trace of the circuit whose layout is `lay`. -/
def traceValues (recoding : Option Smv.Recoding) (lay : Smv.Layout) (names : List Nat)
    (rows : Array ByteArray) : List (List Int) :=
  let curs := names.map fun n => (n, lay.cur n)
  rows.toList.map fun row => curs.map fun (n, v) => Smv.Recoding.before recoding n (v.rowValue row)

/-- The value in each of the `m` states of a lasso whose last state steps back to `loop` of `ψ`,
whose atoms have the values `atoms`, and the guesses of its temporal nodes in preorder, those of
the canonical run of the tableau (`Smv.Nnf.canonical`, `Smv.Nnf.faithful_canonical`): whether the
argument of a next node, or an until or release node itself, holds in the next state. An until
node is the least and a release node the greatest solution of its step equation. -/
def lassoValues (atoms : Nat → Smv.Expr → Bool) (m loop : Nat) :
    Smv.Nnf → Array Bool × Array (Array Bool)
  | .atom e => ((Array.range m).map (atoms · e), #[])
  | .and l r => both (· && ·) (lassoValues atoms m loop l) (lassoValues atoms m loop r)
  | .or l r => both (· || ·) (lassoValues atoms m loop l) (lassoValues atoms m loop r)
  | .next arg =>
      let (u, g) := lassoValues atoms m loop arg
      (shift u, #[shift u] ++ g)
  | .until l r => fixed false (lassoValues atoms m loop l) (lassoValues atoms m loop r)
      fun u v w k => v[k]! || (u[k]! && w[next k]!)
  | .release l r => fixed true (lassoValues atoms m loop l) (lassoValues atoms m loop r)
      fun u v w k => v[k]! && (u[k]! || w[next k]!)
where
  next (k : Nat) : Nat := lassoNext m loop k
  shift (u : Array Bool) : Array Bool := (Array.range m).map fun k => u[next k]!
  both (op : Bool → Bool → Bool) : Array Bool × Array (Array Bool) →
      Array Bool × Array (Array Bool) → Array Bool × Array (Array Bool)
    | (u, g), (v, h) => ((Array.range m).map fun k => op u[k]! v[k]!, g ++ h)
  fixed (start : Bool) : Array Bool × Array (Array Bool) → Array Bool × Array (Array Bool) →
      (Array Bool → Array Bool → Array Bool → Nat → Bool) → Array Bool × Array (Array Bool)
    | (u, g), (v, h), step => Id.run do
      let mut w := Array.replicate m start
      -- Each round changes a value or reaches the solution.
      for _ in [0:m + 1] do
        let mut changed := false
        for i in [0:m] do
          let b := step u v w (m - 1 - i)
          if b != w[m - 1 - i]! then
            w := w.set! (m - 1 - i) b
            changed := true
        if !changed then break
      return (w, #[shift w] ++ g ++ h)

/-- A path of a program that violates its specification `spec`: the values of `names` in its
states, and for a lasso the state that the last steps back to and the guesses of the tableau of
the negation of `spec` (`lassoValues`), state by state. -/
structure Refutation where
  spec : Smv.Spec
  names : List Nat
  values : List (List Int)
  lasso : Option (Nat × List (List Bool))

/-- The lasso refutation of LTL specification `j` of `q`. -/
def Refutation.ofLasso (q : Smv.Program) (j : Nat) (names : List Nat) (values : List (List Int))
    (loop : Nat) : Refutation :=
  let m := values.length
  let atoms (k : Nat) (e : Smv.Expr) := e.holdsAt (Smv.rowState names (values.getD k []))
  let g := (lassoValues atoms m loop ((q.ltlSpecs.getD j default).toNnf true)).2
  ⟨.ltl j, names, values, some (loop, (List.range m).map fun k => g.toList.map (·[k]!))⟩

/-- The recoding of a reduced program, its names, and their layout. -/
abbrev Reading := Option Smv.Recoding × List Nat × Smv.Layout

/-- The recoding, names, and layout of the reduction of `p`, which read a trace of `toAiger p`. -/
def reading (p : Smv.Program) : Reading :=
  let (q, recoding) := p.reduction
  let names := q.names
  (recoding, names, q.layout names)

/-- The refutation of a specification of `q` from a violation `v` of the circuit of `q`, read with
`r`. Untrusted: the refutation is checked against the program. -/
def refutation (q : Smv.Program) (r : Reading) (v : Violation) : Option Refutation :=
  let (recoding, names, lay) := r
  let values := traceValues recoding lay names v.rows
  match v.loop with
  | some loop => Refutation.ofLasso q v.index names values loop
  | none => some ⟨.invar v.index, names, values, none⟩

/-- A proof of `programExpr.Violates s` from a refutation `r` of the specification `s`, checked
against the program that `programExpr` denotes (`Smv.Program.refutesInvar`,
`Smv.Program.refutesLtl`), not against a circuit, by `nativeCheck`. -/
private def violationProof (programExpr : Expr) (s : Smv.Spec) (r : Refutation) : MetaM Expr := do
  let args := #[programExpr, toExpr (match s with | .invar i | .ltl i => i), toExpr r.names,
    toExpr r.values]
  let (check, lemma, args) := match r.lasso with
    | none => (``Smv.Program.refutesInvar, ``Smv.Program.violates_of_refutesInvar, args)
    | some (loop, guesses) => (``Smv.Program.refutesLtl, ``Smv.Program.violates_of_refutesLtl,
        args ++ #[toExpr loop, toExpr guesses])
  return mkApp (mkAppN (mkConst lemma) args)
    (← nativeCheck "counterexample as a path of the program" (mkAppN (mkConst check) args))

/-! ## Translating the targets -/

/-- A program `q` that rIC3 checks, its term, and its circuit `Smv.toAiger q`. -/
structure Translated where
  q : Smv.Program
  qExpr : Expr
  circuit : Target
  /-- The time that the translation took, in nanoseconds. -/
  nanos : Nat

/-- The program that rIC3 checks for a goal about specification `spec?` of `program`:
`program.only s` for `some s`, `program` for `none`. -/
private def checked (program : Smv.Program) : Option Smv.Spec → Smv.Program
  | none => program
  | some s => program.only s

/-- The program that rIC3 checks for a goal about specification `spec?` of `program`, whose term
is `programExpr`, translated. -/
private def translate (program : Smv.Program) (programExpr : Expr) (spec? : Option Smv.Spec) :
    IO Translated := do
  if let some e := program.unboundedError? then throw (IO.userError e)
  let started ← IO.monoNanosNow
  let q := checked program spec?
  let qExpr := match spec? with
    | none => programExpr
    | some s => mkApp2 (mkConst ``Smv.Program.only) programExpr (toExpr s)
  let circuit := Smv.toAiger q
  let _ ← IO.lazyPure fun _ => circuit.ands.size
  return { q, qExpr, circuit := ⟨mkApp (mkConst ``Smv.toAiger) qExpr, circuit⟩
           nanos := ← elapsedSince started }

/-! ## The goals -/

/-- What `mc_hammer` knows of a program goal before it decides it. -/
private structure Context where
  goal : ProgramGoal
  program : Smv.Program
  shown : String
  /-- The specification of the goal, `none` for `P.Correct` and `P.Incorrect`. -/
  spec? : Option Smv.Spec
  /-- The timings of loading the program. -/
  loading : Timings

namespace Context

/-- The goal is about every specification. -/
def generic (c : Context) : Bool := c.spec?.isNone

/-- A specification as messages name it. -/
def describe (c : Context) (s : Smv.Spec) : String := (c.program.describe? s).getD "a specification"

/-- How a goal refers to a specification: by its name if it has one. -/
def ref (c : Context) (s : Smv.Spec) : String :=
  match c.program.specNames.find? (·.2 == s) with
  | some (n, _) => s!"({c.shown}.spec \"{n}\")"
  | none => s!"({s.toLean})"

/-- The explanation of a counterexample for the circuit of `t`, which refutes the goal `claim`,
read back as a refutation of the checked program `t.q` (`refutation`) and shown as a trace. -/
def refutedBy (c : Context) (t : Translated) (claim : String)
    (counterexample : Aiger.Counterexample) : IO (Option String) := do
  let .ok v := violation t.circuit.circuit counterexample | return none
  let some r := refutation t.q (reading t.q) v | return none
  let s := c.spec?.getD r.spec
  return s!"{c.describe s} is violated, so {claim} cannot be proved; use \
    `{c.shown}.Violates {c.ref s}` to verify the counterexample:\n\
    {t.q.showTrace r.names r.values (r.lasso.map (·.1))}"

end Context

/-- A proof of `P.Correct` or `P.Satisfies s` from the correctness of the checked program. -/
private def proveCorrect (c : Context) : MetaM (Expr × Timings) := do
  let {goal, program, shown, spec?, loading} := c
  if c.generic && program.specs.isEmpty then
    logInfo m!"mc_hammer: `{shown}` has no specifications, so `{shown}.Correct` holds vacuously"
  let claim := match spec? with
    | none => s!"`{shown}.Correct`"
    | some s => s!"`{shown}.Satisfies {c.ref s}`"
  -- The target is translated in a task, and its rIC3 run starts as soon as its circuit is ready.
  let solver ← solverConfig
  let (t, pending) ← inIOTask do
    let t ← translate program goal.program spec?
    return (t, ← startBoth solver t.circuit)
  let (proof, more) ← finishBoth t.circuit pending (c.refutedBy t claim)
  let hc := mkApp2 (mkConst ``Smv.Program.correct_of_isSafe_and_isLive) t.qExpr proof
  let timings := loading.push ("translate program", t.nanos) ++ more
  match spec? with
  | none => return (hc, timings)
  | some s => return (mkApp3 (mkConst ``Smv.Program.satisfies_of_correct_only) goal.program
      (toExpr s) hc, timings)

/-- A proof of `P.Incorrect` or `P.Violates s` from a counterexample of the checked program. -/
private def proveIncorrect (c : Context) : MetaM (Expr × Timings) := do
  let {goal, program, shown, spec?, loading} := c
  if c.generic && program.specs.isEmpty then
    throwError "`{shown}` has no specifications, so it is vacuously correct and \
      `{shown}.Incorrect` cannot be proved"
  -- The names and the layout that read a trace back are computed while rIC3 runs.
  let t ← inIOTask (translate program goal.program spec?)
  let r ← ioTask (pure (reading t.q))
  let (violation, more) ← findViolation t.circuit.circuit (bothTarget t.circuit)
  let timings := #[("translate program", t.nanos)] ++ more
  let refuted ← violation.mapM fun (v, _) => do
    return refutation t.q (← ofExcept (← IO.wait r)) v
  let timings := loading ++ timings
  let some (some r) := refuted
    | let (holds, goalName, use) := match spec? with
        | none => (s!"`{shown}` satisfies its specifications", s!"`{shown}.Incorrect`",
            s!"use `{shown}.Correct` to verify the certificates")
        | some s => (s!"{c.describe s} holds", s!"`{shown}.Violates {c.ref s}`",
            s!"use `{shown}.Satisfies {c.ref s}` to verify the certificate")
      throwError "rIC3 reports that {holds}, so {goalName} cannot be proved; {use}"
  let checking ← IO.monoNanosNow
  let violated := spec?.getD r.spec
  let proof ← violationProof goal.program violated r
  let timings := timings.push ("counterexample check + proof", ← elapsedSince checking)
  -- Only a goal about every specification leaves open which one fails.
  if c.generic && program.specs.length > 1 then
    logInfo m!"mc_hammer: the counterexample violates {c.describe violated}"
  let proof := match spec? with
    | none =>
        mkApp3 (mkConst ``Smv.Program.incorrect_of_violates) goal.program (toExpr violated) proof
    | some _ => proof
  return (proof, timings)

/-- A proof of a program goal through the target of the specifications it is about: the goal
`P.Correct` or `P.Satisfies s` from the correctness of the target, and `P.Incorrect` or
`P.Violates s` from a counterexample. -/
def proveProgramGoal (goal : ProgramGoal) : MetaM (Expr × Timings) := do
  let started ← IO.monoNanosNow
  let program ← programValue goal.program
  let loaded ← IO.monoNanosNow
  let shown ← shortName goal.program "P"
  let spec? ← goal.spec.mapM fun specExpr => do
    let spec ← specValue goal.program program specExpr
    if !program.specs.contains spec then
      let known := program.specs.filterMap program.describe?
      throwError "`{specExpr}` is not a specification of `{shown}`; {if known.isEmpty
        then "it has none" else "its specifications are:\n" ++ "\n".intercalate known}"
    pure spec
  let context : Context := ⟨goal, program, shown, spec?, #[("load program", loaded - started)]⟩
  if goal.correct then proveCorrect context else proveIncorrect context

end MCHammer
