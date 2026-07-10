module

public import MCHammer.LRAT
public import Std.Sat.CNF.Dimacs
public import Lean.Meta.Tactic.BVDecide.LRAT.Trim

@[expose] public section

/-!
# SAT solving

`solve` runs CaDiCaL on a CNF and returns its LRAT proof as a certificate. Untrusted: a proof
counts only once `LRAT.verifyCert` accepts it, and every other answer of the solver is an error.
-/

namespace MCHammer

open Std

/-- Why solving failed. -/
inductive SolverError where
  | execution (message : String)
  | satisfiable (output : String)
  | unknown (exitCode : UInt32) (stdout stderr : String)
  | malformedProof (message : String)
  | rejectedProof

instance : ToString SolverError where
  toString
    | .execution msg => s!"could not execute SAT solver: {msg}"
    | .satisfiable output => s!"SAT counterexample found:\n{output}"
    | .unknown code stdout stderr =>
        s!"SAT solver returned {code}\nstdout:\n{stdout}\nstderr:\n{stderr}"
    | .malformedProof msg => s!"could not parse LRAT proof: {msg}"
    | .rejectedProof => "the verified LRAT checker rejected the solver proof"

/-- The solver to run, the options for its version (`resolveProofOptions`), and whether to report
progress. -/
structure SolverConfig where
  executable : System.FilePath := "cadical"
  proofOptions : Array String := #[]
  verbose : Bool := false

/-- `config` with the solver that `bv_decide` would choose: `configured` if it is set, then
`cadical` beside the running executable or in the Lean toolchain's `bin` (for compiled
executables, which are not in that directory), then `cadical` on the search path. -/
def SolverConfig.resolveExecutable (config : SolverConfig) (configured : String) :
    IO SolverConfig := do
  if configured != "" then
    return { config with executable := configured }
  let cadical (dir : System.FilePath) :=
    (dir / "cadical").withExtension System.FilePath.exeExtension
  let adjacent := cadical (← IO.appPath).parent.get!
  if ← adjacent.pathExists then
    return { config with executable := adjacent }
  try
    let lean ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
    let bundled := cadical (System.FilePath.mk lean.stdout.trimAscii.toString / "bin")
    if lean.exitCode == 0 && (← bundled.pathExists) then
      return { config with executable := bundled }
  catch _ => pure ()
  return config

/-- The options that keep the proofs of newer CaDiCaL versions acceptable and small, each with what
`--help` shows if the solver has it. CaDiCaL 3 can add fresh variables to LRAT proofs (`factor`),
which Lean's checker rejects. Since 2.2, CaDiCaL often skips bumping the literals in the reasons of
a learned clause; on hard obligations it then learns longer clauses, and its proofs are several
times as large, so both limits are lifted. -/
def versionOptions : List (String × String) := [
  ("--factor=bool", "--no-factor"),
  ("--bumpreasonlimit=", "--bumpreasonlimit=1000000000"),
  ("--bumpreasonrate=", "--bumpreasonrate=1000000000")]

/-- `config` with those of `versionOptions` that the solver has. `solve` needs a config resolved
this way. -/
def SolverConfig.resolveProofOptions (config : SolverConfig) : IO SolverConfig := do
  let help ← try
    let output ← IO.Process.output { cmd := config.executable.toString, args := #["--help"] }
    pure (output.stdout ++ output.stderr)
  catch _ =>
    pure ""
  let supported := versionOptions.filter fun (shown, _) => help.contains shown
  return { config with proofOptions := (supported.map (·.2)).toArray }

/-- Run the solver and serialize its LRAT proof, trimmed when Lean's `LRAT.trim` succeeds, so that
only one form of it stays in memory. -/
def solve (config : SolverConfig) (cnf : Sat.CNF Nat) :
    IO (Except SolverError LRAT.Certificate) := do
  try
    IO.FS.withTempDir fun tempDir => do
      let cnfPath := tempDir / "obligation.cnf"
      let proofPath := tempDir / "obligation.lrat"
      IO.FS.writeFile cnfPath cnf.dimacs
      let args := #[
        cnfPath.toString, proofPath.toString, "--lrat", "--binary=true",
        "--quiet", "--unsat"
      ] ++ config.proofOptions
      let output ← IO.Process.output { cmd := config.executable.toString, args }
      if output.exitCode == 255 then
        return .error (.execution output.stderr)
      else if output.stdout.startsWith "s SATISFIABLE" then
        return .error (.satisfiable output.stdout)
      else if output.stdout.startsWith "s UNSATISFIABLE" then
        let proof ← try
          LRAT.loadProof proofPath
        catch err =>
          return .error (.malformedProof err.toString)
        return .ok <| LRAT.encode <| match Lean.Meta.Tactic.BVDecide.LRAT.trim proof with
          | .ok trimmed => trimmed
          | .error _ => proof
      else
        return .error (.unknown output.exitCode output.stdout output.stderr)
  catch err =>
    return .error (.execution err.toString)

end MCHammer
