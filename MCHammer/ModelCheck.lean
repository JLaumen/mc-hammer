import MCHammer.ModelCheck.System
import MCHammer.ModelCheck.Machine

import Lean.Elab.Tactic.Basic
import Lean.Meta.Reduce

/-!
# `load_aiger`, `load_smv`, `smv { … }`, `mc_hammer`, `smv_valid`, `smv_unfold`, `smv_bounded`

`load_aiger "file"` elaborates an `Aiger.Circuit` from an ASCII or binary AIGER file,
`load_smv "file"` an `Smv.Program` from an SMV file, and `smv { … }` one from SMV text written in
place. `mc_hammer` proves a goal about a concrete circuit (`ModelCheck/Circuit`), SMV program
(`ModelCheck/System`), or Lean machine (`ModelCheck/Machine`) from an answer of rIC3 that
mc-hammer checks: a certificate, or a counterexample. rIC3's verdict only selects which proof to
attempt. The kernel checks the resulting proof term against the goal before the theorem is
accepted. An error for a goal that a counterexample refutes shows the counterexample: for a
circuit as an AIGER witness, for a program as an SMV trace (`Smv.Program.showTrace`).

`mc_hammer bounds b` model checks a program with unbounded `integer` names through
`Smv.Program.bound`, after proving the bounds `b` cover its paths (`smv_bounded`, or a
hypothesis proved after `smv_unfold`); `mc_hammer bounds` infers `b`. For a Lean machine,
`mc_hammer bounds [("path", lo, hi), …]` gives the integers of its state their intervals.
-/

open Lean
open Lean.Meta
open Lean.Elab
open Lean.Elab.Tactic

namespace MCHammer

/-- Elaborate a term that reduces to a string literal. -/
private def elabStringLiteral (term : Syntax) : TacticM String := do
  let value ← reduce (← Term.elabTermEnsuringType term (mkConst ``String))
  let .lit (.strVal string) := value
    | throwError "expected a reducible String path"
  return string

/-- Nanoseconds as milliseconds with one decimal. -/
private def formatMs (nanos : Nat) : String :=
  let tenths := (nanos + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10} ms"

/-- `decode p` for the packed value that `read` returns, quoted as `p`, a compiled auxiliary
definition (`withCompileDepth`); `mc_hammer` reads `p` back from its term
(`Aiger.unquotePackedCircuit?`, `Smv.unquotePackedProgram?`). Parsing and quoting run in a task:
for a large input they allocate more than the heartbeat limit of a declaration allows. -/
private def packed {β : Type} [ToExpr β] (decode : Name) (read : IO β) : MetaM Expr := do
  let value ← inIOTask do return toExpr (← read)
  let name ← mkAuxDeclName `packed
  withCompileDepth <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := toTypeExpr β, value, hints := .abbrev, safety := .safe }
  return mkApp (mkConst decode) (mkConst name)

/--
Load an AIGER file, ASCII or binary, as an `Aiger.Circuit`. The path is relative to the working
directory.

    def arbiter : Aiger.Circuit := by
      load_aiger "examples/aiger/arbiter.aag"
-/
syntax "load_aiger " term:max : tactic

elab_rules : tactic
  | `(tactic| load_aiger $path:term) => do
      let path ← elabStringLiteral path
      let started ← IO.monoNanosNow
      (← getMainGoal).assign <| ← packed ``Aiger.PackedCircuit.decode do
        return Aiger.PackedCircuit.ofCircuit (← Aiger.parseFile path).circuit
      replaceMainGoal []
      IO.println s!"load_aiger: {formatMs (← elapsedSince started)}"

/-- `Smv.PackedProgram.decode p` for the program that `read` returns, packed as `p` (`packed`). -/
private def packedProgram (read : IO Smv.Program) : MetaM Expr :=
  packed ``Smv.PackedProgram.decode (Smv.PackedProgram.encode <$> read)

/--
Load an SMV file as an `Smv.Program`. The path is relative to the working directory. Theorems are
about the resulting program, not the file: the parser is not trusted.

    def handshake : Smv.Program := by
      load_smv "examples/smv/handshake.smv"
-/
syntax "load_smv " term:max : tactic

elab_rules : tactic
  | `(tactic| load_smv $path:term) => do
      let path ← elabStringLiteral path
      let started ← IO.monoNanosNow
      (← getMainGoal).assign (← packedProgram (Smv.parseProgramFile path))
      replaceMainGoal []
      IO.println s!"load_smv: {formatMs (← elapsedSince started)}"

/-- The position of the `}` that closes an `smv { … }` block, from `i` at brace depth `depth`:
braces nest, and SMV comments (`--` to the end of the line, `/-- … --/`) are skipped. -/
private partial def smvBodyEnd (c : Parser.InputContext) (i : String.Pos.Raw) (depth := 0) :
    Option String.Pos.Raw :=
  let has (t : String) (j := i) := String.Pos.Raw.substrEq c.inputString j t 0 t.utf8ByteSize
  -- The position after the next `t` from `j`.
  let rec past (t : String) (j : String.Pos.Raw) :=
    if c.atEnd j || has t j then j + t else past t (c.next j)
  if c.atEnd i then none
  else if has "/--" then smvBodyEnd c (past "--/" (i + "/--")) depth
  else if has "--" then smvBodyEnd c (past "\n" i) depth
  else match c.get i with
    | '{' => smvBodyEnd c (c.next i) (depth + 1)
    | '}' => if depth = 0 then some i else smvBodyEnd c (c.next i) (depth - 1)
    | _ => smvBodyEnd c (c.next i) depth

/-- The text of an `smv { … }` block, as one atom. -/
def smvBody : Parser.Parser where
  fn := Parser.rawFn fun c s => match smvBodyEnd c.toInputContext s.pos with
    | some i => s.setPos i
    | none => s.mkUnexpectedError "unterminated smv block"

@[combinator_parenthesizer smvBody]
def smvBody.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter smvBody]
def smvBody.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

/--
Write an `Smv.Program` in place, in the same language that `load_smv` reads.

    def toggle : Smv.Program := smv {
      MODULE main
      VAR x : boolean;
      ASSIGN init(x) := FALSE; next(x) := !x;
      LTLSPEC G F x
    }
-/
elab "smv " "{" body:smvBody "}" : term =>
  packedProgram (IO.ofExcept (Smv.parseProgramBytes body.raw.getAtomVal.toUTF8))

/-- `smv_unfold P` replaces the program `P` in the goal by its full definition, for example before
`smv_bounded`. The kernel checks that the two are the same. -/
syntax "smv_unfold " term:max : tactic

elab_rules : tactic
  | `(tactic| smv_unfold $P:term) => withMainContext do
      let P ← Term.elabTermEnsuringType P (mkConst ``Smv.Program)
      let literal := toExpr (← programValue P)
      let goal ← getMainGoal
      let target := (← instantiateMVars (← goal.getType)).replace (if · == P then literal else none)
      replaceMainGoal [← goal.replaceTargetDefEq target]

/-- Prove that the bounds of `mc_hammer bounds` cover a program: a goal `P.Bounded b ib` or
`P.Envelope b ib r`, after `smv_unfold P`. It uses `simp` and `grind`. The optional argument
`xs : List Nat` lists the variables whose types they may use in the state a step starts from. -/
macro "smv_bounded" xs:(ppSpace term:max)? : tactic => do
  let xs ← xs.getDM `(([] : List Nat))
  `(tactic| (refine ⟨fun s init invar => ?_, fun s t invar bounds region invar' trans => ?_⟩ <;>
    have typed := fun x (_ : x ∈ ($xs : List Nat)) => invar.1 x <;> replace invar := invar.2 <;>
    (try replace invar' := invar'.2) <;>
    simp [Smv.InBounds, Smv.Program.InitialAt, Smv.Program.TransAt, Smv.Program.typeOf,
      List.lookup, Smv.Ty.mem, Smv.Assign.holds, Smv.Choice.has, Smv.Expr.holds, Smv.Expr.eval,
      Smv.BinOp.eval, Smv.UnOp.eval, Smv.truth, Smv.ofBool] at * <;>
    first
    | grind (splits := 40)
    | (simp only [Decidable.imp_iff_not_or] at *; grind (splits := 40))))

/-- The value of the intervals `t`, a term of type `List (String × Int × Int)`. -/
private def intervals (t : Term) : TermElabM (List (String × Int × Int)) := do
  let type := toTypeExpr (List (String × Int × Int))
  let e ← Term.elabTermEnsuringType t type
  Term.synthesizeSyntheticMVarsNoPostponing
  unsafe evalExpr (List (String × Int × Int)) type (← instantiateMVars e)

/-- The intervals `t` as bounds of names of `P`: each must be an `integer` name with a nonempty
interval, and with `all` every `integer` name needs one. -/
private def boundsOf (P : Smv.Program) (all : Bool) (t : Term) :
    TacticM (List (Nat × Int × Int)) := do
  let decls := P.vars ++ P.ivars
  let bounds ← (← intervals t).mapM fun (x, lo, hi) => do
    let n := P.idents.idxOf x
    unless decls.lookup n == some .integer do throwError "`{x}` is not an `integer` variable"
    if hi < lo then throwError "the interval of `{x}` is empty"
    pure (n, lo, hi)
  if all then
    if let some (n, _) := decls.find? fun (n, t) => t == .integer && !bounds.any (·.1 == n) then
      throwError "the `integer` variable `{P.ident n}` has no bound"
  return bounds

/-- Add the declarations that `e` uses and the environment lacks from `env`, the environment of a
task that made them (`simp` and `grind` abstract proofs into auxiliary theorems). -/
private partial def addAux (env : Environment) (e : Expr) : CoreM Unit := do
  for n in e.getUsedConstants do
    unless (← getEnv).contains n do
      let some c := env.find? n | throwError "unknown constant `{n}`"
      addAux env c.type
      match c with
      | .thmInfo v => addAux env v.value; addDecl (.thmDecl v)
      | .defnInfo v => addAux env v.value; addDecl (.defnDecl v)
      | _ => throwError "unexpected auxiliary declaration `{n}`"

/-- A proof of `P.Bounded b ib`, or with a region `P.Envelope b ib r`, and of `P.unread b ib r`:
a hypothesis, or else one envelope per bound with the bounds of `b` as a region
(`Smv.Program.envelope_of_and_bounds`), and those of `ib` too for the bounds of `b`
(`Smv.Program.envelope_of_inputs`), each by `smv_bounded` on a literal program, the program
`program` that `P` denotes restricted to the `INIT` and `INVAR` constraints that mention the bound's
name and to the assignments of that name, with the types of the `range` names they read; a
compiled check proves the literals to be the restrictions of `P`
(`Smv.Program.envelope_of_restrict`)
and the inputs of `ib` unread. Bounds that need an action's guard need a region. -/
private def coverage (P : Expr) (program : Smv.Program) (bs ibs : List (Nat × Int × Int))
    (r : Option Smv.Expr) : TacticM (Expr × Expr) := do
  let b := toExpr bs
  let ib := toExpr ibs
  let r0 := r.getD (.const 1)
  let type := match r with
    | none => mkApp3 (mkConst ``Smv.Program.Bounded) P b ib
    | some r => mkApp4 (mkConst ``Smv.Program.Envelope) P b ib (toExpr r)
  let unread ← mkEq (mkApp4 (mkConst ``Smv.Program.unread) P b ib (toExpr r0)) (toExpr true)
  -- Without inputs, the kernel decides `unread` without evaluating `P`.
  let unreadProof (check : Expr → MetaM Expr) : MetaM Expr :=
    if ibs.isEmpty then mkEqRefl (toExpr true) else check unread
  let native (prop : Expr) : MetaM Expr := do
    mkAppM ``of_decide_eq_true #[← nativeCheck "bounds' restricted programs" (← mkDecide prop)]
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.getAppFn == type.getAppFn && t.getAppArgs[0]? == some P then
      if ← withNewMCtxDepth (isDefEq t type) then return (d.toExpr, ← unreadProof native)
  -- The region of the inputs' bounds, and that of the state names' bounds.
  let ri := Smv.Expr.bin .and r0 (Smv.boundsExpr bs)
  let rs := Smv.Expr.bin .and ri (Smv.boundsExpr ibs)
  -- Per bound, the restriction without `TRANS` constraints, then, if some mention the name, with
  -- those, then with each of them alone: guards prove some bounds and slow the proofs of others
  -- down, or defeat them.
  let all : List ((Nat × Int × Int) × Bool) := bs.map (·, false) ++ ibs.map (·, true)
  let parts ← inTask fun _ => all.map fun (e, input) =>
    let mention (c : Smv.Expr) := ({ trans := [c] } : Smv.Program).names.contains e.1
    let candidate (mt : List Bool) :=
      let masks := [program.init.map mention, program.invar.map mention, mt,
        program.assigns.map fun (a : Smv.Assign) => a.var == e.1]
      let Q := program.restrict masks[0]! masks[1]! masks[2]! masks[3]!
      let L := Q.lower
      let read := ({ init := L.init, invar := L.invar, trans := L.trans } : Smv.Program).names
      (masks, Q, read.filter fun x => match program.typeOf x with
        | .range .. => true
        | _ => false)
    let trans := program.trans.map mention
    let alone := (List.range trans.length).filterMap fun i =>
      if trans.getD i false then some ((List.range trans.length).map (· == i)) else none
    -- An input's bound needs the guards.
    ((e, input), ((if input then [] else [[]]) ++ if trans.any id then [trans] else []) ++
      (if alone.length > 1 then alone else []) |>.map candidate)
  -- Each bound is proved in a task of its own, with its own names for auxiliary declarations.
  let prove := fun (((e, input), candidates) : ((Nat × Int × Int) × Bool) × List _) =>
    (Term.TermElabM.run' (do
      for (masks, Q, ranged) in candidates do
        let (eb, eib, r') := if input then ([], [e], ri) else ([e], [], rs)
        let m ← mkFreshExprSyntheticOpaqueMVar <|
          mkApp4 (mkConst ``Smv.Program.Envelope) (toExpr Q) (toExpr eb) (toExpr eib) (toExpr r')
        -- `simp` recurses through the declarations, which the restriction keeps.
        let depth := 8 * (program.vars.length + program.ivars.length)
        let deeper (c : Core.Context) := { c with maxRecDepth := max c.maxRecDepth depth }
        let proved ← tryCatchRuntimeEx (do
          let goals ← withCurrHeartbeats <| Term.withoutErrToSorry <| Tactic.run m.mvarId! <|
            withTheReader Core.Context deeper <|
            withoutRecover <| evalTactic (← `(tactic| smv_bounded $(quote ranged)))
          return goals.isEmpty) fun _ => return false
        if proved then return some (masks, Q, ← instantiateMVars m, ← getEnv)
      return none) : MetaM _).run'
  let tasks ← parts.mapM fun p => do EIO.asTask ((← Core.wrapAsync prove none) p)
  let parts ← (parts.zip tasks).mapM fun (((e, input), _), t) => do
    let some (masks, Q, h, env) ← ofExcept (← IO.wait t)
      | throwError "mc_hammer bounds: `smv_bounded` does not prove that the bounds cover every \
          reachable state:{indentExpr type}\nfailing for `{program.ident e.1}`; prove it in a \
          `have` before `mc_hammer bounds` (`smv_unfold` replaces the program by its literal)"
    addAux env h
    pure ((e, input), masks, Q, h)
  -- The rest gets heartbeats of its own.
  withCurrHeartbeats do
  let restrict (masks : List (List Bool)) :=
    mkAppN (mkConst ``Smv.Program.restrict) (#[P] ++ masks.toArray.map toExpr)
  let eqs ← parts.mapM fun (_, masks, Q, _) => mkEq (restrict masks) (toExpr Q)
  let checked := if ibs.isEmpty then eqs else eqs ++ [unread]
  let mut eq ← native (checked.foldr mkAnd (mkConst ``True))
  let nil := toExpr ([] : List (Nat × Int × Int))
  let mut each := mkApp2 (mkConst ``Smv.Program.envelope_nil) P (toExpr rs)
  let mut inputs := mkApp2 (mkConst ``Smv.Program.envelope_nil) P (toExpr ri)
  let mut tail := []
  let mut itail := []
  let mut steps := []
  for ((e, masks, Q, h), a) in parts.zip eqs do
    let rest := checked.drop (steps.length + 1) |>.foldr mkAnd (mkConst ``True)
    steps := (e, masks, Q, h, mkApp3 (mkConst ``And.left) a rest eq) :: steps
    eq := mkApp3 (mkConst ``And.right) a rest eq
  for ((e, input), masks, Q, h, hQ) in steps do
    let (eb, eib, r') := if input then ([], [e], ri) else ([e], [], rs)
    let h := mkAppN (mkConst ``Smv.Program.envelope_of_restrict)
      (#[P, toExpr eb, toExpr eib, toExpr r'] ++ masks.toArray.map toExpr ++ #[toExpr Q, hQ, h])
    if input then
      inputs := mkAppN (mkConst ``Smv.Program.envelope_cons_input)
        #[P, nil, toExpr itail, toExpr ri, toExpr e, h, inputs]
      itail := e :: itail
    else
      each := mkAppN (mkConst ``Smv.Program.envelope_cons)
        #[P, toExpr tail, nil, toExpr rs, toExpr e, h, each]
      tail := e :: tail
  let hu ← unreadProof fun _ => pure (mkApp3 (mkConst ``And.left) unread (mkConst ``True) eq)
  let h := mkAppN (mkConst ``Smv.Program.envelope_of_inputs) #[P, b, ib, toExpr ri, inputs, each]
  return (mkAppN (mkConst ``Smv.Program.envelope_of_and_bounds) #[P, b, ib, toExpr r0, h], hu)

/-- `mc_hammer bounds b within r` on a program goal `target` about `P`: `P.Correct` from the
correctness of `P.bound b` (`Smv.Program.correct_of_bound`), or with a region of
`P.envelope b ib r` (`Smv.Program.correct_of_envelope`), and the coverage (`coverage`), the bounds
of inputs `ib` apart from those of state names `b`; a refutation through the circuit of
`P.bound b`, checked against `P`. Without `b`, the bounds and the region are inferred
(`Smv.Program.inferBounds`), and widened while a guessed bound fails. -/
private def proveBoundedGoal (target : Expr) (b r : Option Term) : TacticM (Expr × Timings) := do
  let some goal := programGoal? target
    | throwError "mc_hammer bounds: the goal is not about an SMV program"
  if goal.correct && goal.spec.isSome then
    throwError "mc_hammer bounds: prove `P.Correct` instead"
  let P := goal.program
  let program ← programValue P
  let given ← b.mapM fun b => return (← boundsOf program true b, ← r.mapM (boundsOf program false))
  let mut level := 0
  let mut widened := 0
  repeat
    let started ← IO.monoNanosNow
    let (all, r, guessed) ← match given with
      | some (all, r) => pure (all, r, false)
      | none => do
        let (bs, ibs, r, guessed) ← match ← inTask fun _ =>
            program.inferBounds goal.correct level with
          | .ok v => pure v
          | .error x => throwError "mc_hammer bounds: {x}; give the bounds"
        let list (l : List (Nat × Int × Int)) :=
          ", ".intercalate (l.map fun (n, lo, hi) => s!"(\"{program.ident n}\", {lo}, {hi})")
        logInfo m!"mc_hammer bounds [{list (bs ++ ibs)}]\
          {if r.isEmpty then "" else s!" within [{list r}]"}"
        pure (bs ++ ibs, if r.isEmpty then none else some r, guessed)
    let inferred := ("infer bounds", ← elapsedSince started)
    let attempt : TacticM (Expr × Timings) := do
      unless goal.correct do
        return ← proveProgramGoal
          { goal with bounded := mkApp2 (mkConst ``Smv.Program.bound) P (toExpr all) }
      let (bs, ibs) := all.partition fun (n, _) => (program.vars.lookup n).isSome
      let r := r.map Smv.boundsExpr
      let (b, ib) := (toExpr bs, toExpr ibs)
      let Q := match r with
        | none => mkApp2 (mkConst ``Smv.Program.bound) P (toExpr (bs ++ ibs))
        | some r => mkApp4 (mkConst ``Smv.Program.envelope) P b ib (toExpr r)
      -- rIC3 first: a guessed bound that fails is widened before its coverage is proved.
      let (proof, timings) ← withCurrHeartbeats <| proveProgramGoal { goal with program := Q }
      let started ← IO.monoNanosNow
      let (h, hu) ← coverage P program bs ibs r
      let lemma := match r with
        | none => mkAppN (mkConst ``Smv.Program.correct_of_bound) #[P, b, ib, h, hu]
        | some r => mkAppN (mkConst ``Smv.Program.correct_of_envelope) #[P, b, ib, toExpr r, h, hu]
      return (mkApp lemma proof, timings.push ("cover bounds", ← elapsedSince started))
    try
      let (proof, timings) ← attempt
      let retries := if widened == 0 then #[] else #[("widen bounds", widened)]
      return (proof, (if given.isSome then #[] else #[inferred] ++ retries) ++ timings)
    catch e =>
      -- Widen when rIC3 refutes the region (`within`) or finds no counterexample within bounds.
      let m ← e.toMessageData.toString
      unless guessed && level < 5 && (m.contains "(within)" || m.startsWith "rIC3 reports") do
        throw e
      widened := widened + (← elapsedSince started)
      level := level + 1
  unreachable!

/--
Prove or refute a property with the model checker rIC3, and check its answer in Lean.

    theorem arbiter_ok : arbiter.IsSafe ∧ arbiter.IsLive := by
      mc_hammer

It proves these goals:

* for a circuit `c : Aiger.Circuit`: `c.IsSafe`, `c.IsLive`, `c.IsSafe ∧ c.IsLive`,
  `c.IsUnsafe` (`¬ c.IsSafe`), and `c.IsNotLive` (`¬ c.IsLive`);
* for a program `P : Smv.Program`: `P.Correct`, `P.Incorrect` (`¬ P.Correct`), `P.Satisfies s`,
  `P.Violates s` (`¬ P.Satisfies s`), and `(P.compose Q).Correct`;
* for a machine `m : Machine σ ι`: `m.Always G`, `m.AlwaysUnder A G`, `m.Satisfies φ`, the
  negations of these three (`m.Violates φ` is `¬ m.Satisfies φ`), and `m.Reaches P`.

Facts about `P` or `m` in the local context, such as `P.Invariant c`, `P.Satisfies s`, or
`m.Always H`, are used as assumptions.

Variants:

* `mc_hammer bounds [("x", lo, hi), …]` gives an interval for each unbounded integer: an `integer`
  variable of a program, or an `Int` or `Nat` field of a machine.
* `mc_hammer bounds […] within [("x", lo, hi), …]` also gives a smaller box that the reachable
  states stay in, when the intervals cannot be proved without it.
* `mc_hammer bounds` finds the intervals by itself (programs only).
* `mc_hammer [f, g]` unfolds the definitions `f` and `g` in a machine and its property.
-/
syntax (name := mcHammerTactic) "mc_hammer"
  (&" bounds" (ppSpace colGt term:max (&" within " term:max)?)?)? (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| mc_hammer $[bounds%$kw $[$b $[within $r]?]?]? $[[$defs?,*]]?) => withMainContext do
      let started ← IO.monoNanosNow
      let goal ← reachesGoal (← getMainGoal)
      let goalType := (← instantiateMVars (← goal.getType)).consumeMData
      let machine? ← machineGoal? goalType
      if defs?.isSome && machine?.isNone then
        throwError "mc_hammer [defs] proves `m.Always G`, `m.AlwaysUnder A G`, `m.Satisfies φ`, \
          their negations, `m.Reaches P`, and `m.Violates φ` for a Lean machine `m`"
      -- The kernel checks the proof when the theorem is added.
      let (proof, timings) ← if let some (negated, σ, ι, m, claim) := machine? then
          let defs ← ((defs?.map (·.getElems)).getD #[]).mapM fun d =>
            realizeGlobalConstNoOverloadWithInfo d
          let intervalsOf (b? : Option Term) := (·.getD []) <$> b?.mapM intervals
          proveMachineGoal defs (← intervalsOf b.join) (← intervalsOf r.join.join) negated σ ι m
            claim else
        if kw.isSome then proveBoundedGoal goalType b.join r.join.join else
        if let some proved ← proveComposeGoal? goalType then pure proved else
        match programGoal? goalType with
        | some programGoal => do
            let (programGoal, back) ← assumedGoal programGoal
            let (proof, timings) ← proveProgramGoal programGoal
            pure (back proof, timings)
        | none => proveCircuitGoal goalType
      goal.assign proof
      replaceMainGoal []
      for (name, elapsed) in timings do
        IO.println s!"mc_hammer {name}: {formatMs elapsed}"
      IO.println s!"mc_hammer total: {formatMs (← elapsedSince started)}"
      IO.println s!"mc_hammer proof term: {← proof.numObjs} objects"

/-- Reduce the goal `P.Satisfies s`, where `s` is an invariant specification with expression `p`, to
`∀ t, P.Typed t → p.holdsAt t = true`: `p` holds in every state that respects the variable types.
Use it to prove an invariant in Lean instead of with `mc_hammer`. -/
syntax "smv_valid" : tactic

elab_rules : tactic
  | `(tactic| smv_valid) => withMainContext do replaceMainGoal [← validGoal (← getMainGoal)]

end MCHammer
