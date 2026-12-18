import MCHammer.ModelCheck.Proof

/-!
# rIC3 integration

Untrusted: serializes a circuit for rIC3 (`circuitToAAG`), runs it, and reads its answer
(`runRIC3`); no answer establishes a theorem by itself. A SAFE certificate is checked by
`Checker`, and an UNSAFE trace is replayed and checked by `Counterexample.checkUnsafe` or
`Counterexample.checkLasso`.

rIC3 is invoked as `ric3 check <model> --cert <result> --ui false <engine>`. The engine is
`portfolio` for a safety problem or a single justice property (its liveness workers are `rlive`,
`l2s`, and `general`), and `general` (rIC3's multi-signal engine) for any other mix of bad and
justice properties, which it checks together, several acceptance budgets at once and, without
fairness, each justice group alone as well. It exits with 0 whenever it finishes, and its verdict
is the last line of stdout: `UNSAT` means SAFE and `<result>` holds an AIGER certificate, `SAT`
means UNSAFE and `<result>` holds a witness trace, and anything else (`UNKNOWN`, a nonzero exit
code, a missing line) is inconclusive. The executable is the one `MC_HAMMER_RIC3` names, else
`ric3` beside the running executable (as in a release archive), else `rIC3/target/release/ric3`
relative to the working directory (the submodule `rIC3`, rIC3-mc-hammer, which `lake build`
builds), else `ric3` on the search path.
-/

namespace MCHammer

/-- A circuit as ASCII AIGER for rIC3, with its constraints, and the engine that solves it. A
circuit without justice properties is a safety problem: bad properties are written as outputs,
which is how rIC3 reads safety properties, and it goes to `portfolio`. A circuit with justice
properties is written unchanged, with its bad properties and fairness constraints; one justice
property alone goes to `portfolio` and any other mix to `general`. rIC3 ignores fairness
constraints that have no justice property, so such a circuit is rejected rather than weakened. -/
def circuitToAAG (circuit : Aiger.Circuit) : Except String (String × String) := do
  if circuit.justice.isEmpty then
    unless circuit.fairness.isEmpty do
      throw "cannot serialize an Aiger.Circuit with fairness constraints but no justice \
        property for rIC3; it would ignore them"
    let properties := if circuit.bad.isEmpty then circuit.outputs else circuit.bad
    return ("portfolio",
      Aiger.Printer.circuitToAag { circuit with outputs := properties, bad := #[] })
  let engine := if circuit.justice.size == 1 && circuit.bad.isEmpty then "portfolio" else "general"
  return (engine, Aiger.Printer.circuitToAag circuit)

/-- rIC3 in the submodule `rIC3`, relative to the working directory. -/
def ric3Executable : System.FilePath := "rIC3/target/release/ric3"

/-- The rIC3 executable to run: `MC_HAMMER_RIC3` if set, then `ric3` beside the running executable,
then `ric3Executable`, then `ric3` on the search path. -/
def resolveRIC3 : IO String := do
  if let some configured ← IO.getEnv "MC_HAMMER_RIC3" then
    return configured
  let adjacent := ((← IO.appPath).parent.get! / "ric3").withExtension System.FilePath.exeExtension
  if ← adjacent.pathExists then
    return adjacent.toString
  if ← ric3Executable.pathExists then
    return ric3Executable.toString
  return "ric3"

/-- rIC3's answer: a certificate, a counterexample, or a message why there is neither. -/
inductive RIC3Result where
  | safe (certificate : Aiger.Parsed)
  | counterexample (counterexample : Aiger.Counterexample) (message : String)
  | unknown (message : String)

/-- Run rIC3 on a circuit. Also returns the elapsed time of each phase in nanoseconds. -/
def runRIC3 (circuit : Aiger.Circuit) : IO (RIC3Result × Timings) :=
  IO.FS.withTempDir fun tempDir => do
    let modelPath := tempDir / "model.aag"
    let resultPath := tempDir / "ric3_result.aag"

    let started ← IO.monoNanosNow
    let engine ← match circuitToAAG circuit with
      | .error message => throw (IO.userError message)
      | .ok (engine, source) => IO.FS.writeFile modelPath source *> pure engine
    let serialized ← IO.monoNanosNow

    let output ← IO.Process.output {
      cmd := ← resolveRIC3
      args := #["check", modelPath.toString, "--cert", resultPath.toString,
        "--ui", "false", engine] }
    let finished ← IO.monoNanosNow
    let timings := #[("serialize AIGER", serialized - started), ("rIC3", finished - serialized)]
    let report :=
      s!"exit code: {output.exitCode}\nstdout:\n{output.stdout}\nstderr:\n{output.stderr}"

    let verdict :=
      if output.exitCode == 0 then
        ((output.stdout.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ "")).getLast?
      else none
    match verdict with
    | some "UNSAT" =>
        let certificate ← Aiger.parseFile resultPath
        return (.safe certificate, timings.push ("load witness", ← elapsedSince finished))
    | some "SAT" =>
        let parsed := Aiger.parseCounterexample (← IO.FS.readBinFile resultPath)
        let timings := timings.push ("load witness", ← elapsedSince finished)
        match parsed with
        | .ok counterexample =>
            return (.counterexample counterexample s!"rIC3 reports a counterexample.\n{report}",
              timings)
        | .error error =>
            return (.unknown s!"rIC3 reported UNSAFE, but its counterexample could not \
              be parsed: {error}\n{report}", timings)
    | _ =>
        return (.unknown s!"rIC3 did not establish that the model is SAFE.\n{report}", timings)

end MCHammer
