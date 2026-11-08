import MCHammer.ModelCheck

/-!
# Measurements

Generated sizes and checker timings (commands in `MCHammer/Tests.lean`). For a program, its lowered form and its `Smv.toAiger` circuit; for a
circuit (and, with `--dump`, a program's), the obligation `Aig` (`Obligations.prepare`) and the
nine CNFs of rIC3's certificate for the circuit that `mc_hammer` checks (`bothTarget`).
-/

namespace MCHammer.Tests.Metrics

/-- The distinct subexpressions of `es`, each visited once. -/
private partial def exprNodes (es : List Smv.Expr) : Nat :=
  let rec go (seen : Std.HashSet Smv.ExprKey) (e : Smv.Expr) : Std.HashSet Smv.ExprKey :=
    if seen.contains ⟨e⟩ then seen else
    let seen := seen.insert ⟨e⟩
    match e with
    | .un _ a => go seen a
    | .bin _ l r => go (go seen l) r
    | .ite c t f => go (go (go seen c) t) f
    | _ => seen
  (es.foldl go {}).size

private def ltlAtoms : Smv.Ltl → List Smv.Expr
  | .atom e => [e]
  | .not a | .next a | .eventually a | .always a => ltlAtoms a
  | .and a b | .or a b | .implies a b | .iff a b | .until a b | .release a b =>
    ltlAtoms a ++ ltlAtoms b

/-- The sizes of `P`, lowered. -/
private def programRow (P : Smv.Program) : String :=
  let S := P.lower
  let bits := S.vars.foldl (fun n (_, t) => n + t.enc.width) 0
  let exprs := S.init ++ S.invar ++ S.trans ++ S.fairness ++ S.invarSpecs ++
    S.ltlSpecs.flatMap ltlAtoms
  s!"{S.vars.length} variables, {bits} bits, {exprNodes exprs} expression nodes"

private def circuitRow (c : Aiger.Circuit) : String :=
  s!"{c.inputs.size} inputs, {c.latches.size} latches, {c.ands.size} AND gates"

/-- Obligation sizes of rIC3's certificate for `bothTarget circuit`, written to `dump` if given. -/
private def certificateSizes (dump : Option String) (name : String) (circuit : Aiger.Circuit) :
    IO Unit := do
  let circuit := (bothTarget ⟨default, circuit⟩).circuit
  match (← runRIC3 circuit).1 with
  | .safe witness =>
      let model : Aiger.Parsed := { circuit }
      if let some dir := dump then
        IO.FS.writeFile s!"{dir}/{name}.model.aag" (Aiger.Printer.parsedToAag model)
        IO.FS.writeFile s!"{dir}/{name}.witness.aag" (Aiger.Printer.parsedToAag witness)
      let input := Obligations.Input.ofParsed model witness
      match Obligations.prepare input with
      | .error e => IO.println s!"  {e}"
      | .ok prepared =>
          let eligible := if input.eligible then "" else "; ineligible"
          IO.println s!"  certificate {circuitRow witness.circuit}; \
            AIG {prepared.aig.gates.size} gates{eligible}"
          for o in Obligation.all do
            let cnf := prepared.cnf o
            let vars := cnf.clauses.foldl (fun s c => c.atoms.foldl (·.insert ·) s)
              (({} : Std.HashSet Nat))
            IO.println s!"    {o.name}: {vars.size} variables, {cnf.clauses.size} clauses"
  | .counterexample .. => IO.println "  unsafe, no certificate"
  | .unknown m => IO.println s!"  {m}"

/-- The file name up to its first dot. -/
private def stem (path : String) : String :=
  ((path.splitOn "/").getLast!.splitOn ".").head!

private def aigerSizes (dump : Option String) (path : String) : IO Unit := do
  let circuit := (← Aiger.parseFile path).circuit
  IO.println s!"{path}: {circuitRow circuit}"
  certificateSizes dump (stem path) circuit

private def smvSizes (dump : Option String) (path : String) : IO Unit := do
  let program ← Smv.parseProgramFile path
  IO.println s!"{path}: {programRow program}"
  let target := Smv.toAiger program
  IO.println s!"  target: {circuitRow target}"
  if dump.isSome then certificateSizes dump s!"{stem path}.target" target

/-- Kept out of line so that every repetition prepares afresh. -/
@[noinline] private def prepareIO (input : Obligations.Input) :
    IO (Except CheckError Obligations.Prepared) :=
  pure ((Checker.prepare input).map (·.prepared))

private def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

private def millis (ns : Nat) : String :=
  let x := ns / 10000
  s!"{x / 100}.{if x % 100 < 10 then "0" else ""}{x % 100}"

/-- Check each pair `REPS` times; print the medians in milliseconds as CSV: preparation, solving
(with CNF encoding), LRAT checking, and their total; then the sizes of the nine CNFs. -/
def time (reps : Nat) (models : List String) : IO Unit := do
  let config ← SolverConfig.resolveExecutable {} ""
  IO.println "pair,prepare_ms,solve_ms,verify_ms,total_ms,vars,clauses,literals"
  for path in models do
    unless path.endsWith ".model.aag" do throw (IO.userError s!"{path}: expected a .model.aag file")
    let pair := (path.splitOn ".model.aag").head!
    let input := Obligations.Input.ofParsed (← Aiger.parseFile path)
      (← Aiger.parseFile s!"{pair}.witness.aag")
    let mut times : Array (Array Nat) := #[#[], #[], #[], #[]]
    let mut sizes := []
    for _ in [0:reps] do
      let started ← IO.monoNanosNow
      let .ok prepared ← prepareIO input
        | throw (IO.userError s!"{pair}: certificate rejected")
      let preparedAt ← IO.monoNanosNow
      let .ok (_, timings) ← Checker.certifyTimed config prepared
        | throw (IO.userError s!"{pair}: certificate rejected")
      let finished ← IO.monoNanosNow
      times := #[times[0]!.push (preparedAt - started), times[1]!.push timings.solve,
        times[2]!.push timings.verify, times[3]!.push (finished - started)]
      sizes := cnfSizes prepared
    IO.println (",".intercalate ((pair.splitOn "/").getLast! ::
      times.toList.map (millis ∘ median) ++ sizes.map toString))
    (← IO.getStdout).flush

/-- Sizes of each program (`.smv`, `.nusmv`) or circuit, dumping SAFE pairs to `dump` if given. -/
def sizes (dump : Option String) (paths : List String) : IO Unit :=
  for path in paths do
    if Smv.isProgramPath path then smvSizes dump path
    else aigerSizes dump path

end MCHammer.Tests.Metrics
