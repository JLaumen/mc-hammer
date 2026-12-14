import MCHammer.ModelCheck.RIC3
import MCHammer.Aiger.Quote
import MCHammer.Obligations.Quote
import MCHammer.Counterexample.Quote

/-!
# Goals about circuits

`c.IsSafe`, `c.IsLive`, or `c.IsSafe ∧ c.IsLive` from an rIC3 certificate that mc-hammer checks
(`solveCertificate`, `buildSafeProof`); `c.IsUnsafe` or `¬ c.IsSafe`, and `c.IsNotLive` or
`¬ c.IsLive`, from an rIC3 counterexample, for liveness a lasso, that mc-hammer replays and checks
(`Violation`). `IsSafe` for a circuit without safety properties and `IsLive` for one without
justice properties hold vacuously, without rIC3. The circuits of programs and machines are decided
the same way (`ModelCheck/System`, `ModelCheck/Machine`), so the functions here take a `Target`:
the circuit's term and its value, built together.

`solveCertificate` runs `Checker.prepare` on `PackedInput.decode model packed` to give CaDiCaL its
CNFs, and `buildSafeProof` proves `Checker.checkProofs` of the same input and CaDiCaL's proofs by
`nativeCheck`, which compiles and runs that term itself: preparation and the nine LRAT checks run
on what the term denotes. The step from there to `IsSafe ∧ IsLive` is checked by the kernel. A
counterexample's trace check, `Counterexample.checkUnsafe` or `checkLasso`, is proved the same
way. rIC3, CaDiCaL, the parsers, and the readers of terms are untrusted.
-/

open Lean
open Lean.Meta

namespace MCHammer

/-- A circuit as a term and its value. -/
structure Target where
  expr : Expr
  circuit : Aiger.Circuit

/-- A certificate for a target that passed preparation, with CaDiCaL's proofs of the nine
obligations, not yet checked. It is computed in `IO` (`solveCertificate`), so that it can run in a
task, and checked in `MetaM` (`buildSafeProof`). -/
structure SolvedCertificate where
  target : Target
  /-- The certificate in packed form, without the model. -/
  packed : Obligations.PackedInput
  prepared : Obligations.Prepared
  proofs : Checker.Proofs
  timings : Timings

/-- Validate an rIC3 certificate for `target`, build the obligations, decide eligibility, and solve
the nine obligations with CaDiCaL. -/
private def solveCertificate (solver : SolverConfig) (target : Target)
    (witness : Aiger.Parsed) : IO (Except String SolvedCertificate) := do
  let started ← IO.monoNanosNow
  let packed := Obligations.PackedInput.ofInput
    (Obligations.Input.ofParsed { circuit := target.circuit } witness)
  let packTime ← elapsedSince started

  let started ← IO.monoNanosNow
  let prepared ← match Checker.prepare (packed.decode target.circuit) with
    | .ok preparation => pure preparation.prepared
    | .error error => return .error s!"mc-hammer rejected the certificate: {error}"
  let prepareTime ← elapsedSince started

  let started ← IO.monoNanosNow
  let proofs ← match ← Checker.solveAll solver prepared with
    | .ok proofs => pure proofs
    | .error error => return .error s!"mc-hammer certificate checker failed: {error}"
  return .ok { target, packed, prepared, proofs
               timings := #[("pack certificate", packTime), ("prepare", prepareTime),
                 ("solve certificates", ← elapsedSince started)] }

/-- A proof of `t.expr.IsSafe ∧ t.expr.IsLive` for the target `t` of a certificate:
`Checker.checkProofs` of its quoted input and proofs, by `nativeCheck`. The proof mentions `t.expr`
itself, so its type needs no unfolding to match the goal. -/
private def buildSafeProof (solved : SolvedCertificate) : MetaM (Expr × Timings) := do
  let started ← IO.monoNanosNow
  -- `Obligation.Table.mk` takes the proofs in the order of `Obligation.all`.
  let proofs := Obligation.all.toArray.map (toExpr <| solved.proofs.get ·)
  let check := mkApp2 (mkConst ``Checker.checkProofs) (quoteInput solved.target.expr solved.packed)
    (mkAppN (mkApp (mkConst ``Obligation.Table.mk) (mkConst ``LRAT.Certificate)) proofs)
  let proof ←
    mkAppM ``Checker.isSafe_and_isLive_of_checkProofs #[← nativeCheck "certificate" check]
  pure (proof, #[("proof assembly + check", ← elapsedSince started)])

/-! ## Counterexamples -/

/-- A replayed counterexample, and for a liveness counterexample the state that the last state
steps back to. -/
structure Violation extends Aiger.Counterexample.Replay where
  loop : Option Nat

/-- Replay a counterexample for `circuit` of a bad property or a justice property. -/
def replay (circuit : Aiger.Circuit) (counterexample : Aiger.Counterexample) :
    Except String Violation :=
  .mapError (s!"counterexample replay error: {·}") <|
    if counterexample.properties.all (· matches .bad _) then
      return { ← Aiger.Counterexample.replay circuit counterexample with loop := none }
    else do
      let (r, loop) ← Aiger.Counterexample.replayLasso circuit counterexample
      return { r with loop := some loop }

/-- The violation of the property that a counterexample for `circuit` names, if mc-hammer's replay
and check accept it. -/
def violation (circuit : Aiger.Circuit) (counterexample : Aiger.Counterexample) :
    Except String Violation := do
  let v ← replay circuit counterexample
  let accepted := match v.loop with
    | none => Aiger.Counterexample.checkUnsafe circuit v.len v.columns v.index
    | some loop => Aiger.Counterexample.checkLasso circuit v.len v.columns v.index loop
  unless accepted do throw "mc-hammer rejected the replayed counterexample"
  return v

/-- A proof of `t.expr.IsUnsafe`, or of `t.expr.IsNotLive` for a lasso, from the trace check of a
replayed counterexample, by `nativeCheck`. -/
def Violation.proof (t : Target) (v : Violation) : MetaM Expr := do
  let args := #[t.expr, toExpr v.len, toExpr v.columns, toExpr v.index]
  let (check, lemma, args) := match v.loop with
    | none => (``Aiger.Counterexample.checkUnsafe, ``Aiger.Counterexample.checkUnsafe_spec, args)
    | some loop => (``Aiger.Counterexample.checkLasso, ``Aiger.Counterexample.checkLasso_spec,
        args.push (toExpr loop))
  return mkApp (mkAppN (mkConst lemma) args)
    (← nativeCheck "replayed counterexample" (mkAppN (mkConst check) args))

/-- Explain a counterexample of `circuit`, which messages call `name`, that refutes the goal
`claim`, and show it as an AIGER witness. -/
private def circuitRefuted (circuit : Aiger.Circuit) (name claim : String)
    (counterexample : Aiger.Counterexample) : IO (Option String) := pure <|
  (violation circuit counterexample).toOption.map fun v =>
    let (kind, refutation, property) :=
      if v.loop.isNone then ("safety", "IsUnsafe", Aiger.CounterexampleProperty.bad v.index)
      else ("justice", "IsNotLive", .justice v.index)
    let loop := match v.loop with
      | some loop => s!"; its last state steps back to state {loop}, counting from 0"
      | none => ""
    s!"rIC3 found a counterexample to {kind} property {v.index}, so {claim} cannot be proved; \
      use `{name}.{refutation}` to verify the counterexample. As an AIGER witness, with \
      unknown values as 0{loop}:\n{Aiger.Counterexample.concreteWitness counterexample property}"

/-! ## Vacuous goals -/

/-- The program `P` of a circuit term `Smv.toAiger P`, if it is one. Facts about such a circuit
that the proofs need are derived from facts about `P`, so that the kernel never evaluates the
translation. -/
private def programOf? (circuitExpr : Expr) : Option Expr :=
  if circuitExpr.isAppOfArity ``Smv.toAiger 1 then some circuitExpr.appArg! else none

/-- The proposition `isEmpty (field e) = value`, for `isEmpty` that of `List` or `Array`. -/
private def isEmptyEq (isEmpty field : Name) (e : Expr) (value : Bool) : MetaM Expr := do
  mkEq (← mkAppM isEmpty #[← mkAppM field #[e]]) (toExpr value)

/-- A proof of `circuitExpr.IsSafe` (`safety = true`) for a circuit without safety properties,
or of `circuitExpr.IsLive` for one without justice properties. -/
private def vacuousProof (safety : Bool) (circuitExpr : Expr) : MetaM Expr := do
  let (lemma, field, ofProgram, specs) := if safety then
      (``Aiger.Circuit.isSafe_of_safetyProperties_isEmpty, ``Aiger.Circuit.safetyProperties,
        ``Smv.Program.safetyProperties_isEmpty, ``Smv.Program.invarSpecs)
    else (``Aiger.Circuit.isLive_of_justice_isEmpty, ``Aiger.Circuit.justice,
        ``Smv.Program.justice_isEmpty, ``Smv.Program.ltlSpecs)
  let empty ← match programOf? circuitExpr with
    | some P => do
        let empty ← mkDecideProof (← isEmptyEq ``List.isEmpty specs P true)
        mkEqTrans (mkApp (mkConst ofProgram) P) empty
    | none => mkDecideProof (← isEmptyEq ``Array.isEmpty field circuitExpr true)
  mkAppM lemma #[empty]

/-- A proof that the circuit keeps its safety properties in its safety part: it has bad literals,
or no justice properties. -/
private def keepsProof (circuitExpr : Expr) : MetaM Expr := do
  match programOf? circuitExpr with
  | some P =>
      let prop ← mkAppM ``Or #[← isEmptyEq ``List.isEmpty ``Smv.Program.invarSpecs P false,
        ← isEmptyEq ``List.isEmpty ``Smv.Program.ltlSpecs P true]
      return mkApp2 (mkConst ``Smv.Program.keeps_of) P (← mkDecideProof prop)
  | none =>
      mkDecideProof (← mkAppM ``Or #[
        ← isEmptyEq ``Array.isEmpty ``Aiger.Circuit.bad circuitExpr false,
        ← isEmptyEq ``Array.isEmpty ``Aiger.Circuit.justice circuitExpr true])

/-!
## Runs

Each goal runs rIC3 once. rIC3 decides the bad and justice properties of a circuit together
(`runRIC3`), and reports a violation of any of them, so a goal about one kind of property of a
circuit that has both kinds is decided on `Circuit.safetyPart` or `Circuit.livenessPart`, and
`Circuit.isSafe_of_safetyPart` and `Circuit.isLive_of_livenessPart` carry the result back to the
circuit. A goal `IsSafe ∧ IsLive` is decided on the whole circuit, or as the goal about the one
kind of property it has. A counterexample for a part is replayed against the circuit itself: the
part and the circuit have the same transition system and the same property indices, so the replay
check proves the goal for the circuit directly.
-/

/-- Whether rIC3 checks a proper part of `circuit` for safety (`safety = true`) or liveness alone:
for safety without the liveness properties, if any, and for liveness without the bad ones. -/
def splits (safety : Bool) (circuit : Aiger.Circuit) : Bool :=
  if safety then !(circuit.justice.isEmpty && circuit.fairness.isEmpty) else !circuit.bad.isEmpty

/-- The target that rIC3 checks for safety (`safety = true`) or liveness of `t` alone. -/
private def partTarget (safety : Bool) (t : Target) : Target :=
  if !splits safety t.circuit then t
  else if safety then ⟨mkApp (mkConst ``Aiger.Circuit.safetyPart) t.expr, t.circuit.safetyPart⟩
  else ⟨mkApp (mkConst ``Aiger.Circuit.livenessPart) t.expr, t.circuit.livenessPart⟩

/-- The target that rIC3 checks for `IsSafe ∧ IsLive` of `t`: `t`, or the safety part of a circuit
without justice properties, which drops fairness constraints that rIC3 would ignore. -/
def bothTarget (t : Target) : Target :=
  if t.circuit.justice.isEmpty then partTarget true t else t

/-- `circuit` has no safety properties (`safety = true`) or no justice properties. -/
def noProperties (safety : Bool) (circuit : Aiger.Circuit) : Bool :=
  if safety then circuit.safetyProperties.isEmpty else circuit.justice.isEmpty

/-- rIC3's answer for a circuit, with a SAFE certificate prepared and solved. -/
inductive Answer where
  | safe (solved : SolvedCertificate)
  | counterexample (counterexample : Aiger.Counterexample) (message : String)
  | failed (message : String)

/-- Variables (the numbering is dense), clauses, and literals of the nine CNFs together. -/
def cnfSizes (prepared : Obligations.Prepared) : List Nat :=
  let cnfs := Obligation.all.map prepared.cnf
  let vars (cnf : Std.Sat.CNF Nat) :=
    cnf.clauses.foldl (fun n c => c.atoms.foldl (fun n v => max n (v + 1)) n) 0
  [cnfs.foldl (· + vars ·) 0, cnfs.foldl (· + ·.clauses.size) 0,
    cnfs.foldl (fun n cnf => cnf.clauses.foldl (· + ·.size) n) 0]

/-- The sizes of a goal's target and of rIC3's answer: for a SAFE certificate its obligations (CNFs
summed over the nine), for a counterexample its steps. `test.py profile` reads the `key=value`
pairs. -/
private def printSizes (target : Aiger.Circuit) (answer : Answer) : IO Unit := do
  let more := match answer with
    | .safe c =>
      let sizes := cnfSizes c.prepared
      let lrat := Obligation.all.foldl (fun n o => n + (c.proofs.get o).utf8ByteSize) 0
      s!"; obligations: gates={c.prepared.aig.gates.size} vars={sizes[0]!} \
        clauses={sizes[1]!} lrat={lrat} bytes"
    | .counterexample counterexample _ => s!"; counterexample: steps={counterexample.inputs.size}"
    | .failed _ => ""
  IO.println s!"mc_hammer sizes: target: inputs={target.inputs.size} \
    latches={target.latches.size} ands={target.ands.size}{more}"

/-- Run rIC3 on `target` and check a SAFE certificate. This is plain `IO`, so that it can run in a
task. -/
def answer (solver : SolverConfig) (target : Target) : IO (Answer × Timings) := do
  let (result, timings) ← runRIC3 target.circuit
  let (answer, timings) ← match result with
    | .safe witness =>
        match ← solveCertificate solver target witness with
        | .ok solved => pure (.safe solved, timings ++ solved.timings)
        | .error message => pure (.failed message, timings)
    | .counterexample counterexample message =>
        pure (.counterexample counterexample message, timings)
    | .unknown message => pure (.failed message, timings)
  printSizes target.circuit answer
  return (answer, timings)

/-- A started rIC3 run and certificate check, or `none` for a vacuous goal. -/
abbrev Pending := Option (Task (Except IO.Error (Answer × Timings)))

/-- The SAT solver configuration of the current options. -/
def solverConfig : MetaM SolverConfig := do
  let solverOption := (← getOptions).get `sat.solver ""
  SolverConfig.resolveExecutable {} solverOption

/-- rIC3's answer for `t`, with its counterexample replayed against `circuit` in a task: the
violation and rIC3's message, or `none` when rIC3 reports `t` safe. -/
def findViolation (circuit : Aiger.Circuit) (t : Target) :
    MetaM (Option (Violation × String) × Timings) := do
  let (result, timings) ← answer (← solverConfig) t
  match result with
  | .counterexample counterexample message =>
      let started ← IO.monoNanosNow
      match ← inTask fun _ => replay circuit counterexample with
      | .ok v =>
          return (some (v, message), timings.push ("counterexample replay", ← elapsedSince started))
      | .error error => throwError "{message}\n{error}"
  | .safe _ => return (none, timings)
  | .failed message => throwError message

/-- Start the rIC3 run on `target`. -/
private def start (solver : SolverConfig) (target : Target) : IO Pending :=
  some <$> ioTask (answer solver target)

/-- Start deciding the safety (`safety = true`) or the liveness of `t` alone; `none` for a vacuous
goal. -/
def startRun (safety : Bool) (solver : SolverConfig) (t : Target) : IO Pending :=
  if noProperties safety t.circuit then pure none else start solver (partTarget safety t)

/-- Start deciding `IsSafe ∧ IsLive` of `t`; `none` for a vacuous goal. -/
def startBoth (solver : SolverConfig) (t : Target) : IO Pending :=
  if noProperties true t.circuit && noProperties false t.circuit then pure none
  else start solver (bothTarget t)

/-- A proof of `IsSafe ∧ IsLive` of the target of a started run. `refuted` explains a
counterexample (in a task: it replays the trace), or is `none` when it does not replay. -/
private def await (pending : Pending) (refuted : Aiger.Counterexample → IO (Option String)) :
    MetaM (Expr × Timings) := do
  let some task := pending | throwError "mc-hammer: no rIC3 run was started"
  let (result, timings) ← ofExcept (← IO.wait task)
  match result with
  | .safe solved =>
      let (proof, more) ← buildSafeProof solved
      return (proof, timings ++ more)
  | .counterexample counterexample message =>
      match ← inIOTask (refuted counterexample) with
      | some explanation => throwError explanation
      | none => throwError "{message}\nmc-hammer could not replay the counterexample"
  | .failed message => throwError message

/-- A proof of `t.expr.IsSafe` (`safety = true`) or `t.expr.IsLive` from a run that `startRun`
started, which for a part is carried back to the circuit. -/
def finish (safety : Bool) (t : Target) (pending : Pending)
    (refuted : Aiger.Counterexample → IO (Option String)) : MetaM (Expr × Timings) := do
  if noProperties safety t.circuit then return (← vacuousProof safety t.expr, #[])
  let (proof, timings) ← await pending refuted
  let proof ← mkAppM (if safety then ``And.left else ``And.right) #[proof]
  if !splits safety t.circuit then return (proof, timings)
  if safety then
    return (← mkAppM ``Aiger.Circuit.isSafe_of_safetyPart #[← keepsProof t.expr, proof], timings)
  else
    return (← mkAppOptM ``Aiger.Circuit.isLive_of_livenessPart #[t.expr, proof], timings)

/-- A proof of `t.expr.IsSafe ∧ t.expr.IsLive` from a run that `startBoth` started. -/
def finishBoth (t : Target) (pending : Pending)
    (refuted : Aiger.Counterexample → IO (Option String)) : MetaM (Expr × Timings) := do
  if noProperties false t.circuit then do
    let (safe, timings) ← finish true t pending refuted
    return (← mkAppM ``And.intro #[safe, ← vacuousProof false t.expr], timings)
  else if noProperties true t.circuit then do
    let (live, timings) ← finish false t pending refuted
    return (← mkAppM ``And.intro #[← vacuousProof true t.expr, live], timings)
  else await pending refuted

/-- A proof of `c.IsUnsafe` (`safety = true`, or `¬ c.IsSafe`) or `c.IsNotLive` (or `¬ c.IsLive`)
from a counterexample, for the target `t` that messages call `name`. -/
private def proveRefuted (safety : Bool) (t : Target) (name : String) :
    MetaM (Expr × Timings) := do
  let (properties, adjective, refutation, property) := if safety
    then ("safety", "safe", "IsUnsafe", "IsSafe") else ("justice", "live", "IsNotLive", "IsLive")
  if noProperties safety t.circuit then
    throwError "`{name}` has no {properties} properties, so it is vacuously {adjective} and \
      `{name}.{refutation}` cannot be proved"
  let (some (v, _), timings) ← findViolation t.circuit (partTarget safety t)
    | throwError "rIC3 reports that `{name}` is {adjective}, so `{name}.{refutation}` cannot be \
        proved; use `{name}.{property}` to verify its certificate"
  let started ← IO.monoNanosNow
  if (if safety then t.circuit.safetyProperties.size else t.circuit.justice.size) > 1 then
    logInfo m!"mc_hammer: the counterexample violates {properties} property {v.index}"
  return (← v.proof t, timings.push ("counterexample proof", ← elapsedSince started))

/-! ## The goals -/

/-- The first subterm of type `Aiger.Circuit` in `expr`, if any. -/
private partial def findCircuit? (expr : Expr) : MetaM (Option Expr) := do
  let expr ← instantiateMVars expr
  if ← isDefEq (← inferType expr) (mkConst ``Aiger.Circuit) then
    return some expr
  let children := match expr with
    | .app fn arg => [fn, arg]
    | .lam _ type body _ | .forallE _ type body _ => [type, body]
    | .letE _ type value body _ => [type, value, body]
    | .mdata _ body | .proj _ _ body => [body]
    | _ => []
  children.findSomeM? findCircuit?

/-- A proof of a goal about a circuit found in `target`: `c.IsSafe`, `c.IsLive`,
`c.IsSafe ∧ c.IsLive`, `c.IsUnsafe`, `¬ c.IsSafe`, `c.IsNotLive`, or `¬ c.IsLive`. Goals that a
circuit satisfies vacuously are proved without rIC3. -/
def proveCircuitGoal (target : Expr) : MetaM (Expr × Timings) := do
  let started ← IO.monoNanosNow
  let some circuitExpr ← findCircuit? target
    | throwError "mc_hammer could not find an Aiger.Circuit or a program in the theorem target"
  let circuit ← loadedValue ``Aiger.Circuit ``Aiger.PackedCircuit.decode
    (Aiger.unquotePackedCircuit? · |>.map (·.decode)) circuitExpr
  let t : Target := ⟨circuitExpr, circuit⟩
  let timings := #[("load circuit", ← elapsedSince started)]
  let name ← shortName circuitExpr "c"
  let vacuous (safety : Bool) : MetaM Unit := do
    if noProperties safety circuit then
      let (kind, goal) := if safety then ("safety", "IsSafe") else ("justice", "IsLive")
      logInfo m!"mc_hammer: `{name}` has no {kind} properties, so `{name}.{goal}` holds vacuously"
  let refuted := circuitRefuted circuit name
  let solver ← solverConfig
  let prove (safety : Bool) (goal : String) := do
    vacuous safety
    finish safety t (← startRun safety solver t) (refuted s!"`{name}.{goal}`")
  let refutes (claim property : Name) :=
    target.isAppOf claim || (target.isAppOf ``Not && target.appArg!.isAppOf property)
  let (proof, more) ← if target.isAppOf ``Aiger.Circuit.IsSafe then prove true "IsSafe"
    else if target.isAppOf ``Aiger.Circuit.IsLive then prove false "IsLive"
    else if target.isAppOf ``And then do
      vacuous true
      vacuous false
      finishBoth t (← startBoth solver t) (refuted s!"`{name}.IsSafe ∧ {name}.IsLive`")
    else if refutes ``Aiger.Circuit.IsNotLive ``Aiger.Circuit.IsLive then proveRefuted false t name
    else if refutes ``Aiger.Circuit.IsUnsafe ``Aiger.Circuit.IsSafe then proveRefuted true t name
    else throwError "mc_hammer supports the goals `c.IsSafe`, `c.IsLive`, \
      `c.IsSafe ∧ c.IsLive`, `c.IsUnsafe`, `¬ c.IsSafe`, `c.IsNotLive`, and `¬ c.IsLive` \
      for a circuit `c`; `P.Correct`, `P.Incorrect`, `¬ P.Correct`, `P.Satisfies s`, \
      `P.Violates s`, and `¬ P.Satisfies s` for a program `P`; and `m.Always G`, \
      `m.AlwaysUnder A G`, `m.Satisfies φ`, their negations, `m.Reaches P`, and `m.Violates φ` \
      for a Lean machine `m`"
  return (proof, timings ++ more)

end MCHammer
