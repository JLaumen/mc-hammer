import MCHammer.ModelCheck

/-!
# The `mc-hammer` command

Model checks an AIGER model or an SMV program outside Lean, with one rIC3 run (up to three for a
program with `G a → G b`: `checkProgram`): a certificate is checked by `Checker.check`, which makes
the circuit safe and live (`Checker.Verified.isSafe_and_isLive`, and for a program
`Smv.Program.correct_of_isSafe_and_isLive`); a counterexample is checked against the model
(`Counterexample.checkUnsafe_spec`, `checkLasso_spec`) or the program
(`Smv.Program.violates_of_refutesInvar`, `violates_of_refutesLtl`). `--each` checks each
specification of a program on its own (`checkEach`). Given a Certifaiger witness as well, it checks
that witness instead; `--unsafe` checks only the nine obligations, and `--dump`
writes their CNFs.
-/

open MCHammer

private def usage : String :=
  "mc-hammer: verified model checker and certificate checker\n\n" ++
  "Usage:\n" ++
  "  mc-hammer [options] <model.aag|model.aig|program.smv>\n" ++
  "  mc-hammer [options] <model.aag|model.aig> <witness.aag|witness.aig>\n\n" ++
  "Options:\n" ++
  "  --solver <cadical>       use this CaDiCaL-compatible solver\n" ++
  "  --each                   check each specification of a program on its own\n" ++
  "  --unsafe                 check only the nine Boolean obligations (with a witness)\n" ++
  "  --dump [path-prefix]     write the nine counterexample CNFs and stop (with a witness)\n" ++
  "  --print-model <path>     additionally write the parsed model as AAG\n" ++
  "  --print-witness <path>   additionally write the parsed witness as AAG\n" ++
  "  --version                print the version and exit\n" ++
  "  --help                   print this help and exit\n\n" ++
  "Options must precede the paths. The dump prefix is used literally: '--dump run-'\n" ++
  "writes run-reset.cnf through run-consistent.cnf.\n\n" ++
  "Given only a model (a file ending in .smv or .nusmv is read as an SMV program),\n" ++
  "rIC3 runs once, up to three times for an SMV program\n" ++
  "with G a -> G b specifications. Exit code 0 proves the model safe and live (the program\n" ++
  "correct) from its checked certificate; 10 proves it unsafe or not live (a specification\n" ++
  "violated) from a counterexample checked against the model (the program itself); 1 means\n" ++
  "no answer was established. With --each, every specification is checked alone and\n" ++
  "reported; exit 10 when one is violated, 1 when one is undecided.\n\n" ++
  "Given a witness, success proves the parsed model safe and live; with --unsafe, it\n" ++
  "establishes only the nine certificate obligations.\n" ++
  "The default solver is searched beside this executable and the Lean toolchain.\n" ++
  "Use --solver to select another CaDiCaL-compatible executable.\n" ++
  "rIC3 is MC_HAMMER_RIC3 if set, else ric3 beside this executable, else\n" ++
  "rIC3/target/release/ric3 in the working directory, else ric3 on the search path.\n" ++
  "The SAT solver is untrusted: every accepted UNSAT answer carries an LRAT\n" ++
  "proof checked by Lean's verified bv_decide checker."

private structure Options where
  solver : String := ""
  unsafeMode : Bool := false
  each : Bool := false
  dump : Option String := none
  printModel : Option String := none
  printWitness : Option String := none
  paths : Array String := #[]

/-- A failure with the exit code to report. -/
private def fail {α : Type} (code : UInt8) (message : String) : ExceptT UInt8 IO α := do
  IO.eprintln message
  throw code

/-- An error when the option `name` is given again. -/
private def once (name : String) (seen : Bool) : Except String Unit :=
  if seen then .error s!"{name} was specified more than once" else .ok ()

private partial def parseOptions (args : List String) (o : Options := {}) :
    Except String Options :=
  match args with
  | [] =>
      if o.paths.size = 2 then
        if o.each then .error "--each needs a program and no witness" else .ok o
      else if o.paths.size = 1 then
        if o.unsafeMode || o.dump.isSome || o.printWitness.isSome then
          .error "--unsafe, --dump, and --print-witness need a witness path"
        else .ok o
      else .error "expected a model path, optionally followed by a witness path"
  | ["--solver"] => .error "--solver requires an executable path"
  | ["--print-model"] => .error "--print-model requires an output path"
  | ["--print-witness"] => .error "--print-witness requires an output path"
  | "--solver" :: solver :: rest => parseOptions rest { o with solver }
  | "--print-model" :: path :: rest => do
      once "--print-model" o.printModel.isSome
      parseOptions rest { o with printModel := some path }
  | "--print-witness" :: path :: rest => do
      once "--print-witness" o.printWitness.isSome
      parseOptions rest { o with printWitness := some path }
  | "--each" :: rest => do
      once "--each" o.each
      parseOptions rest { o with each := true }
  | "--unsafe" :: rest => do
      once "--unsafe" o.unsafeMode
      parseOptions rest { o with unsafeMode := true }
  | "--dump" :: rest => do
      once "--dump" o.dump.isSome
      match rest with
      | prefix_ :: tail =>
          if !prefix_.startsWith "--" && tail.length ≥ 2 then
            parseOptions tail { o with dump := some prefix_ }
          else parseOptions rest { o with dump := some "" }
      | [] => parseOptions rest { o with dump := some "" }
  | arg :: rest => do
      if arg.startsWith "--dump=" then
        once "--dump" o.dump.isSome
        parseOptions rest { o with dump := some (arg.drop 7).toString }
      else if arg.startsWith "-" then .error s!"unknown option: {arg}"
      else if o.paths.size = 2 then .error s!"unexpected positional argument: {arg}"
      else parseOptions rest { o with paths := o.paths.push arg }

private def parseFile (path : String) : ExceptT UInt8 IO Aiger.Parsed := do
  match ← (Aiger.parseFile path).toBaseIO with
  | .ok parsed => return parsed
  | .error error => fail 2 (toString error)

private def writeText (code : UInt8) (description path contents : String) :
    ExceptT UInt8 IO Unit := do
  let write : IO Unit := do
    if let some parent := (path : System.FilePath).parent then IO.FS.createDirAll parent
    IO.FS.writeFile path contents
  if let .error error ← write.toBaseIO then
    fail code s!"could not write {description} to {path}: {error}"

private def dumpCNFs (pathPrefix : String) (model witness : Aiger.Parsed) :
    ExceptT UInt8 IO Unit := do
  match Obligations.prepare (Obligations.Input.ofParsed model witness) with
  | .error error => fail 1 s!"certificate rejected: {error}"
  | .ok prepared =>
      for obligation in Obligation.all do
        let path := s!"{pathPrefix}{obligation.name}.cnf"
        writeText 1 s!"{obligation.name} CNF" path (prepared.cnf obligation).dimacs
        IO.println s!"wrote {path}"

private def check (o : Options) (model witness : Aiger.Parsed) : ExceptT UInt8 IO Unit := do
  IO.println "checking certificate..."
  (← IO.getStdout).flush
  let config ← SolverConfig.resolveExecutable { verbose := true } o.solver
  if o.unsafeMode then
    match ← Checker.checkObligations config model witness with
    | .error error => fail 1 s!"certificate obligations rejected: {error}"
    | .ok _ => IO.println "verified all nine certificate obligations"
  else
    match ← Checker.check config model witness with
    | .error error => fail 1 s!"certificate rejected: {error}"
    | .ok verified =>
        -- The evidence in `verified` proves this claim; see the theorem.
        let _ := verified.isSafe_and_isLive
        IO.println "verified certificate: the model is safe and live"

/-- Print the phases' timings. -/
private def printTimings (timings : Timings) : IO Unit := do
  for (phase, nanos) in timings do IO.println s!"mc-hammer {phase}: {nanos / 1000000} ms"
  -- A run stopped at its time limit keeps what it printed so far (piped, stdout is buffered).
  (← IO.getStdout).flush

/-- Run rIC3 once on `c`'s target (`bothTarget`), and check a certificate: `none` when `c` is safe
and live (for a circuit without justice properties, its safety part is safe:
`isSafe_of_safetyPart`, `isLive_of_justice_isEmpty`), or rIC3's counterexample, still unchecked. -/
private def decide (o : Options) (c : Aiger.Circuit) :
    ExceptT UInt8 IO (Option Aiger.Counterexample) := do
  if noProperties true c && noProperties false c then return none
  let target := (bothTarget ⟨default, c⟩).circuit
  let (result, timings) ← runRIC3 target
  printTimings timings
  match result with
  | .unknown message => fail 1 message
  | .counterexample counterexample _ => return some counterexample
  | .safe witness =>
      let started ← IO.monoNanosNow
      let config ← SolverConfig.resolveExecutable {} o.solver
      let checked ← Checker.check config { circuit := target } witness
      printTimings #[("certificate check", ← elapsedSince started)]
      match checked with
      | .error error => fail 1 s!"certificate rejected: {error}"
      | .ok verified =>
          -- The evidence in `verified` proves this claim; see the theorem.
          let _ := verified.isSafe_and_isLive
          return none

/-- Model check an AIGER model. -/
private def checkCircuit (o : Options) (c : Aiger.Circuit) : ExceptT UInt8 IO Unit := do
  let some counterexample ← decide o c
    | IO.println "verified: the model is safe and live"
  match violation c counterexample with
  | .error error => fail 1 error
  | .ok v =>
      IO.println s!"verified counterexample: the model violates \
        {if v.loop.isNone then "safety" else "justice"} property {v.index}"
      throw 10

/-- Model check an SMV program: through `safety` first, whose correctness proves the program's
(`Smv.Program.correct_of_safety`); a counterexample for its circuit is read back as a path of the
program (`refutation`) and checked against the program. A trace to the invariant of `G a → G b`
that does not continue to a fair path leaves the decision to the circuit without `safety`.
`claim` is what success proves, `describe` names a violated specification. -/
private def checkProgram (o : Options) (P : Smv.Program) (claim := "the program is correct")
    (describe : Smv.Spec → Option String := P.describe?) : ExceptT UInt8 IO Unit := do
  for safe in if converts P then [true, false] else [false] do
    let started ← IO.monoNanosNow
    let p := if safe then P.safety else P
    let c := Smv.toAiger p
    let _ ← (IO.lazyPure fun _ => c.ands.size : IO Nat)
    printTimings #[(translatePhase P safe, ← elapsedSince started)]
    let some counterexample ← decide o c
      | IO.println s!"verified: {claim}"; return
    let v ← match replay c counterexample with
      | .ok v => pure v
      | .error error => fail 1 error
    let (refuted, timings) ← refutation P safe (reading p) v
    printTimings timings
    let some r := refuted | continue
    let i := match r.spec with | .invar i | .ltl i => i
    let accepted := match r.lasso with
      | none => P.refutesInvar i r.names r.values
      | some (loop, guesses) => P.refutesLtl i r.names r.values loop guesses
    unless accepted do fail 1 "mc-hammer rejected the counterexample as a path of the program"
    IO.println s!"verified counterexample: {(describe r.spec).getD "a specification"} is \
      violated\n{P.showTrace r.names r.values (r.lasso.map (·.1))}"
    throw 10
  fail 1 "the counterexample does not continue to a fair path"

/-- Model check each specification `s` of `P` as `P.only s`, whose correctness is `s`'s
(`Smv.Program.satisfies_iff_only`): fails with 10 when one is violated and the others decided, 1
when one is undecided. -/
private def checkEach (o : Options) (P : Smv.Program) : ExceptT UInt8 IO Unit := do
  let mut code : UInt8 := 0
  for s in P.specs do
    let what := (P.describe? s).getD "a specification"
    IO.println s!"checking {what}"
    let started ← IO.monoNanosNow
    let result : UInt8 ← try
        checkProgram o (P.only s) s!"{what} holds" fun _ => some what
        pure 0
      catch failed => pure failed
    printTimings #[("specification", ← elapsedSince started)]
    if result != 0 && code != 1 then code := if result == 10 then 10 else 1
  if code != 0 then throw code

private def run (o : Options) : ExceptT UInt8 IO Unit := do
  let path := o.paths[0]!
  if o.paths.size = 1 then
    if Smv.isProgramPath path then
      let started ← IO.monoNanosNow
      match ← (Smv.parseProgramFile path).toBaseIO with
      | .ok program =>
          printTimings #[("load program", ← elapsedSince started)]
          if let some e := program.unboundedError? then fail 2 e
          if o.each then checkEach o program else checkProgram o program
      | .error error => fail 2 (toString error)
    else
      if o.each then fail 2 "--each needs an SMV program"
      let model ← parseFile path
      if let some out := o.printModel then
        writeText 2 "parsed model" out (Aiger.Printer.parsedToAag model)
      checkCircuit o model.circuit
    return
  let model ← parseFile path
  let witness ← parseFile o.paths[1]!
  for (description, path, parsed) in
      [("parsed model", o.printModel, model), ("parsed witness", o.printWitness, witness)] do
    if let some path := path then
      writeText 2 description path (Aiger.Printer.parsedToAag parsed)
      IO.println s!"wrote {description} to {path}"
  match o.dump with
  | some pathPrefix => dumpCNFs pathPrefix model witness
  | none => check o model witness

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] => IO.println "mc-hammer 1.0.0"; return 0
  | ["--help"] | ["-h"] => IO.println usage; return 0
  | _ =>
      match parseOptions args with
      | .error error =>
          IO.eprintln s!"error: {error}\n\n{usage}"
          return 2
      | .ok options =>
          match ← (run options).run with
          | .ok () => return 0
          | .error code => return code.toUInt32
