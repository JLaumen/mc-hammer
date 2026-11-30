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
and LTL specification `j`. With LTL specifications `G a → G b`, or one with fairness premises, the
circuit is that of `q.safety` (`Smv.Program.correct_of_safety`), and a trace to such an invariant
is continued by a second rIC3 run to a fair lasso of `q` (`completion`); a trace that does not
continue leaves the goal to the circuit of `q` itself.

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
  /-- For a refutation, a program whose paths are paths of `program` (`P.bound b`), which rIC3
  checks in its place; the counterexample is checked against `program`. -/
  bounded : Option Expr

/-- Recognize `P.Correct`, `P.Incorrect`, `¬ P.Correct`, `P.Satisfies s`, `P.Violates s`, and
`¬ P.Satisfies s` for a program `P`. -/
def programGoal? (target : Expr) : Option ProgramGoal :=
  let negated := target.isAppOfArity ``Not 1
  let inner := if negated then target.appArg! else target
  if inner.isAppOfArity ``Smv.Program.Correct 1 then
    some ⟨inner.appArg!, none, !negated, none⟩
  else if !negated && inner.isAppOfArity ``Smv.Program.Incorrect 1 then
    some ⟨inner.appArg!, none, false, none⟩
  else if inner.isAppOfArity ``Smv.Program.Satisfies 2 then
    some ⟨inner.appFn!.appArg!, some inner.appArg!, !negated, none⟩
  else if !negated && inner.isAppOfArity ``Smv.Program.Violates 2 then
    some ⟨inner.appFn!.appArg!, some inner.appArg!, false, none⟩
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

open Smv.Program in
/-- Each kind of fact proved apart (`P.Initially c`, …), with the constraint that it adds to a
program that covers `P` and the lemma that this one covers `P` too. -/
private def facts : List (Name × Name × Name) :=
  [(``Initially, ``constrainInit, ``Covers.constrainInit),
    (``Invariant, ``constrainInvar, ``Covers.constrainInvar),
    (``StepInvariant, ``constrainTrans, ``Covers.constrainTrans),
    (``InfinitelyOften, ``constrainFairness, ``Covers.constrainFairness)]

/-- A goal `P.Correct` with hypotheses `P.Satisfies s` and facts `P.Initially c`, `P.Invariant c`,
`P.StepInvariant c`, `P.InfinitelyOften c` (`c` closed) as the goal `(Q.without S).Correct`, for
`S` the satisfied specifications and `Q` the program `P` with each fact's `c` as a constraint, and
the proof of the original goal from a proof of it (`Smv.Program.correct_of_covers`). A satisfied
invariant `p` is also the fact `P.Invariant p`, and a satisfied `G F c` the fact
`P.InfinitelyOften c`. -/
def assumedGoal (goal : ProgramGoal) : MetaM (ProgramGoal × (Expr → Expr)) := do
  unless goal.correct && goal.spec.isNone do return (goal, id)
  let P := goal.program
  let mut hyps := #[]
  let mut satisfied := #[]
  for d in ← getLCtx do
    let type ← instantiateMVars d.type
    match_expr type with
    | Smv.Program.Satisfies P' s => if P' == P then satisfied := satisfied.push (s, d.toExpr)
    | _ => hyps := hyps.push (d.toExpr, type)
  unless satisfied.isEmpty do
    let program ← programValue P
    for (s, h) in satisfied do
      let fact? := match ← specValue P program s with
        | .invar i => some (``Smv.Program.invariant_of_satisfies, i)
        | .ltl j => if let some (.always (.eventually (.atom _))) := program.ltlSpecs[j]? then
            some (``Smv.Program.infinitelyOften_of_satisfies, j) else none
      if let some (lemma, i) := fact? then
        let h := mkAppN (mkConst lemma) #[P, toExpr i, h]
        hyps := hyps.push (h, ← inferType h)
  let mut program := P
  let mut covers := mkApp (mkConst ``Smv.Program.covers_refl) P
  for (h, type) in hyps do
    let some (_, constrain, lemma) := facts.find? (type.isAppOfArity ·.1 2) | continue
    let c := type.appArg!
    unless type.appFn!.appArg! == P && !c.hasFVar && !c.hasLooseBVars do continue
    covers := mkAppN (mkConst lemma) #[P, program, c, covers, h]
    program := mkApp2 (mkConst constrain) program c
  if satisfied.isEmpty && program == P then return (goal, id)
  -- `S` and a proof of `∀ s ∈ S, P.Satisfies s`.
  let (spec, sat) := (mkConst ``Smv.Spec, mkApp (mkConst ``Smv.Program.Satisfies) P)
  let nil := (← mkListLit spec [], mkApp2 (mkConst ``List.forall_mem_nil [.zero]) spec sat)
  let (S, hs) ← satisfied.foldrM (init := nil) fun (s, h) (S, hs) =>
    return (← mkAppM ``List.cons #[s, S], ← mkAppM ``Iff.mpr
      #[← mkAppOptM ``List.forall_mem_cons #[spec, sat, s, S], ← mkAppM ``And.intro #[h, hs]])
  return ({ goal with program := mkApp2 (mkConst ``Smv.Program.without) program S }, fun proof =>
    mkAppN (mkConst ``Smv.Program.correct_of_covers) #[P, program, S, covers, hs, proof])

/-- `smv_valid`: the goal `P.Satisfies s`, for an invariant specification `s` of `P` with
expression `p`, from the new goal `∀ s, P.Typed s → p.holdsAt s = true`
(`Smv.Program.satisfies_of_valid`). The kernel checks that `p` is the specification. -/
def validGoal (goal : MVarId) : MetaM MVarId := do
  let some ⟨P, some specExpr, true, _⟩ :=
      programGoal? (← instantiateMVars (← goal.getType)).consumeMData
    | throwError "smv_valid: the goal is not `P.Satisfies s` for a program `P`"
  let program ← programValue P
  let .invar i ← specValue P program specExpr
    | throwError "smv_valid: `{specExpr}` is not an invariant specification"
  let some p := program.invarSpecs[i]?
    | throwError "smv_valid: `{specExpr}` is not a specification of `{P}`"
  let p := toExpr p
  let hp ← mkEqRefl (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Smv.Expr) p)
  let lemma := mkAppN (mkConst ``Smv.Program.satisfies_of_valid) #[P, toExpr i, p, hp]
  let valid ← mkFreshExprSyntheticOpaqueMVar (← inferType lemma).bindingDomain!
  goal.assign (mkApp lemma valid)
  return valid.mvarId!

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

/-- `q` started where its state variables have the values `row` (of `names`), under `INVAR a`,
with the one specification `FALSE`: its lassos continue a path of `q` that ends there and on
which `a` holds from there on. -/
def completion (q : Smv.Program) (a : Option Smv.Expr) (names : List Nat) (row : List Int) :
    Smv.Program :=
  let vars := q.vars.map Prod.fst
  { q with
    assigns := q.assigns.filter (·.kind != .init)
    init := (names.zip row).filterMap fun (x, v) =>
      if vars.contains x then some (.bin .eq (.var x) (.const v)) else none
    invar := q.invar ++ a.toList
    invarSpecs := [], ltlSpecs := [.atom (.const 0)], specNames := [] }

/-- The refutation of a specification of `q` from a violation `v` of the circuit of `q.safety`
(`safe`) or `q`, read with `r`. A trace to the invariant of `G a → G b` is not a refutation: it is
completed to a lasso by a second rIC3 run on its `completion`, and is `none` when there is none.
Untrusted: the refutation is checked against the program. -/
def refutation (q : Smv.Program) (safe : Bool) (r : Reading) (v : Violation) :
    IO (Option Refutation × Timings) := do
  let (recoding, names, lay) := r
  let values := traceValues recoding lay names v.rows
  if let some loop := v.loop then
    let kept := (List.range q.ltlSpecs.length).filter fun j =>
      !safe || (q.ltlSpecs.getD j default).guarded?.isNone
    return (Refutation.ofLasso q (kept.getD v.index 0) names values loop, #[])
  let n := q.invarSpecs.length
  if !safe || v.index < n then return (some ⟨.invar v.index, names, values, none⟩, #[])
  let some (j, a, _) := q.guarded[v.index - n]? | return (none, #[])
  let started ← IO.monoNanosNow
  let C := completion q a names (values.getLastD [])
  let circuit := Smv.toAiger C
  let (result, _) ← runRIC3 circuit
  let timings := #[("complete trace", ← elapsedSince started)]
  let .counterexample counterexample _ := result | return (none, timings)
  let .ok w := replay circuit counterexample | return (none, timings)
  let some loop := w.loop | return (none, timings)
  let (recodingC, namesC, layC) := reading C
  let path := (traceValues recoding lay namesC v.rows).dropLast
  let lasso := traceValues recodingC layC namesC w.rows
  return (Refutation.ofLasso q j namesC (path ++ lasso) (path.length + loop), timings)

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

/-- A program `q` that rIC3 checks, its term, and the circuit `Smv.toAiger p` of `p`, which is
`q.safety` when `safe` and `q` otherwise. -/
structure Translated where
  q : Smv.Program
  qExpr : Expr
  safe : Bool
  p : Smv.Program
  pExpr : Expr
  circuit : Target
  /-- The time that the translation took, in nanoseconds. -/
  nanos : Nat

/-- The program that rIC3 checks for a goal about specification `spec?` of `program`:
`program.only s` for `some s`, `program` for `none`. -/
private def checked (program : Smv.Program) : Option Smv.Spec → Smv.Program
  | none => program
  | some s => program.only s

/-- `safety` changes `q`: it has a specification `G a → G b`, or one LTL specification with
fairness premises (`Smv.Ltl.premised?`). -/
def converts (q : Smv.Program) : Bool :=
  !q.guarded.isEmpty || match q.ltlSpecs with
    | [φ] => φ.premised?.isSome
    | _ => false

/-- The name of the phase that translates `q`, through `safety` when `safe`; `without safety`
marks the second translation of a program with `G a → G b`, after a trace that does not continue
to a fair path. -/
def translatePhase (q : Smv.Program) (safe : Bool) : String :=
  if !safe && converts q then "translate program without safety" else "translate program"

/-- The program that rIC3 checks for a goal about specification `spec?` of `program`, whose term
is `programExpr`, translated, through `safety` when `safe`. -/
private def translate (program : Smv.Program) (programExpr : Expr) (spec? : Option Smv.Spec)
    (safe : Bool) : IO Translated := do
  if let some e := program.unboundedError? then throw (IO.userError e)
  let started ← IO.monoNanosNow
  let q := checked program spec?
  let qExpr := match spec? with
    | none => programExpr
    | some s => mkApp2 (mkConst ``Smv.Program.only) programExpr (toExpr s)
  let (p, pExpr) := if safe then (q.safety, mkApp (mkConst ``Smv.Program.safety) qExpr)
    else (q, qExpr)
  let circuit := Smv.toAiger p
  let _ ← IO.lazyPure fun _ => circuit.ands.size
  return { q, qExpr, safe, p, pExpr, circuit := ⟨mkApp (mkConst ``Smv.toAiger) pExpr, circuit⟩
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
read back as a refutation of the checked program `t.q` (`refutation`) and shown as a trace.
`incomplete` is set when the trace does not continue to a fair path. -/
def refutedBy (c : Context) (t : Translated) (claim : String) (incomplete : IO.Ref Bool)
    (counterexample : Aiger.Counterexample) : IO (Option String) := do
  let .ok v := violation t.circuit.circuit counterexample | return none
  let some r := (← refutation t.q t.safe (reading t.p) v).1
    | incomplete.set true; return some "the trace does not continue to a fair path"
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
  -- Every specification is proved apart, so `TRUE`: no rIC3 run.
  if c.generic && !program.specs.isEmpty && program.allTrue then
    let check ← nativeCheck "specifications" (mkApp (mkConst ``Smv.Program.allTrue) goal.program)
    return (mkApp2 (mkConst ``Smv.Program.correct_of_allTrue) goal.program check, loading)
  let claim := match spec? with
    | none => s!"`{shown}.Correct`"
    | some s => s!"`{shown}.Satisfies {c.ref s}`"
  -- The target is translated in a task, and its rIC3 run starts as soon as its circuit is ready.
  let solver ← solverConfig
  let incomplete ← IO.mkRef false
  let attempt (safe : Bool) : MetaM (Expr × Timings) := do
    let (t, pending) ← inIOTask do
      let t ← translate program goal.program spec? safe
      return (t, ← startBoth solver t.circuit)
    let (proof, more) ← finishBoth t.circuit pending (c.refutedBy t claim incomplete)
    let hc := mkApp2 (mkConst ``Smv.Program.correct_of_isSafe_and_isLive) t.pExpr proof
    return (if t.safe then mkApp2 (mkConst ``Smv.Program.correct_of_safety) t.qExpr hc else hc,
      loading.push (translatePhase t.q t.safe, t.nanos) ++ more)
  -- A trace to the invariant of `G a → G b` need not continue to a fair path: then the circuit
  -- without `safety` decides.
  let (hc, timings) ← if converts (checked program spec?) then
      try attempt true catch e => if ← incomplete.get then attempt false else throw e
    else attempt false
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
  -- The names and the layout that read a trace back are computed while rIC3 runs. `none` when
  -- the circuit is safe and live, `some none` for a trace that does not continue to a fair path.
  let decide (safe : Bool) : MetaM (Option (Option Refutation) × Timings) := do
    let t ← inIOTask (translate program (goal.bounded.getD goal.program) spec? safe)
    let r ← ioTask (pure (reading t.p))
    let (violation, more) ← findViolation t.circuit.circuit (bothTarget t.circuit)
    let timings := #[(translatePhase t.q t.safe, t.nanos)] ++ more
    let some (v, _) := violation | return (none, timings)
    let (refuted, more) ← inIOTask (refutation t.q t.safe (← ofExcept (← IO.wait r)) v)
    return (some refuted, timings ++ more)
  let (refuted, timings) ← decide (converts (checked program spec?))
  -- A trace to the invariant of `G a → G b` that does not continue to a fair path: the circuit
  -- without `safety` decides.
  let (refuted, timings) ← match refuted with
    | some none => do
        let (refuted, more) ← decide false
        pure (refuted, timings ++ more)
    | _ => pure (refuted, timings)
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
  let program ← programValue (goal.bounded.getD goal.program)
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

/-- The constraints of a program with their sections. -/
private def constraints (P : Smv.Program) : List (String × Smv.Expr) :=
  P.init.map ("INIT", ·) ++ P.invar.map ("INVAR", ·) ++ P.trans.map ("TRANS", ·) ++
    P.fairness.map ("FAIRNESS", ·)

/-- The names that `e` reads, visiting shared subexpressions once. -/
private def readNames (e : Smv.Expr) : Array Nat :=
  (e.foldSeen Smv.namesLeaf (fun (s : Std.HashSet Nat) x => s.insert x) ({}, {})).1.toArray

/-- Check that `A` and the component `B`, with names `a` and `b`, compose as they are meant to:
a shared name has one type, and the two drive their shared names apart: none is assigned by both,
`B` constrains none that `A` assigns, and `A` constrains those that `B` assigns only in `INVAR`
assumptions, which `B` guarantees (`A.guarantee B`). Warn of the constraints on names that
neither assigns, which the composition assumes of its environment. None of this is needed for
soundness: it rules out compositions that lose runs. -/
private def checkComposition (A B : Smv.Program) (a b : String) : MetaM Unit := do
  let link := A.link B
  if let some y := (List.range B.idents.length).find? fun y =>
      B.typeOf y != (A.context B).typeOf (link y) then
    throwError "`{a}` and `{b}` cannot be composed: `{B.ident y}` has another type in `{b}` than \
      in `{a}`"
  let outA : Std.HashSet Nat := .ofList (A.assigns.map (·.var))
  let outB := A.outputs B
  if let some x := A.assigns.find? (outB.contains ·.var) then
    throwError "`{A.ident x.var}` is assigned by both `{a}` and `{b}`"
  let mut kept : Array String := #[]
  for (kind, c) in constraints B do
    let names := (readNames c).map link
    if let some x := names.find? outA.contains then
      throwError "`{b}` constrains `{A.ident x}`, which `{a}` assigns \
        ({kind} {B.exprSmv true .bool c}): a component cannot assume anything of its context"
    if names.any fun x => !outB.contains x then
      kept := kept.push s!"{kind} {B.exprSmv true .bool c} ({b})"
  for (kind, c) in constraints A do
    let names := readNames c
    if let some x := names.find? outB.contains then
      if kind != "INVAR" then
        throwError "`{a}` constrains `{A.ident x}`, which `{b}` assigns, in {kind} \
          ({A.exprSmv true .bool c}): only INVAR assumptions about a component are supported"
    else if names.any fun x => !outA.contains x then
      kept := kept.push s!"{kind} {A.exprSmv true .bool c} ({a})"
  unless kept.isEmpty do
    logWarning m!"mc_hammer: `{a}.compose {b}` keeps constraints on names that neither program \
      assigns, which it assumes of its environment:\n{"\n".intercalate kept.toList}"

/-- A proof of `(A.compose B).Correct` from `(A.guarantee B).Correct` and `(A.context B).Correct`,
one rIC3 run each, after `checkComposition`; `none` for any other goal. -/
def proveComposeGoal? (target : Expr) : MetaM (Option (Expr × Timings)) := do
  let_expr Smv.Program.Correct P := target | return none
  let_expr Smv.Program.compose A B := P | return none
  checkComposition (← programValue A) (← programValue B) (← shortName A "A") (← shortName B "B")
  let prove (part : Name) := proveProgramGoal ⟨mkApp2 (mkConst part) A B, none, true, none⟩
  let (guarantee, timings) ← prove ``Smv.Program.guarantee
  let (context, more) ← prove ``Smv.Program.context
  return some (mkAppN (mkConst ``Smv.Program.correct_compose) #[A, B, guarantee, context],
    timings ++ more)

end MCHammer
