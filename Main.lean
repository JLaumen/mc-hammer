import MCHammer

/-!
# The `mc-hammer` command

Checks a Certifaiger witness for an AIGER model: `Checker.check` makes the model safe and live
(`Checker.Verified.isSafe_and_isLive`); `--unsafe` checks only the nine obligations, and `--dump`
writes their CNFs.
-/

open MCHammer

private def usage : String :=
  "mc-hammer: verified certificate checker\n\n" ++
  "Usage:\n" ++
  "  mc-hammer [options] <model.aag|model.aig> <witness.aag|witness.aig>\n\n" ++
  "Options:\n" ++
  "  --solver <cadical>       use this CaDiCaL-compatible solver\n" ++
  "  --unsafe                 check only the nine Boolean obligations\n" ++
  "  --dump [path-prefix]     write the nine counterexample CNFs and stop\n" ++
  "  --print-model <path>     additionally write the parsed model as AAG\n" ++
  "  --print-witness <path>   additionally write the parsed witness as AAG\n" ++
  "  --version                print the version and exit\n" ++
  "  --help                   print this help and exit\n\n" ++
  "Options must precede the paths. The dump prefix is used literally: '--dump run-'\n" ++
  "writes run-reset.cnf through run-consistent.cnf.\n\n" ++
  "Success proves the parsed model safe and live; with --unsafe, it\n" ++
  "establishes only the nine certificate obligations.\n" ++
  "The default solver is searched beside this executable and the Lean toolchain.\n" ++
  "Use --solver to select another CaDiCaL-compatible executable.\n" ++
  "The SAT solver is untrusted: every accepted UNSAT answer carries an LRAT\n" ++
  "proof checked by Lean's verified bv_decide checker."

private structure Options where
  solver : String := ""
  unsafeMode : Bool := false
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
      if o.paths.size = 2 then .ok o else .error "expected a model path and a witness path"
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

private def run (o : Options) : ExceptT UInt8 IO Unit := do
  let model ← parseFile o.paths[0]!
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
  | ["--version"] => IO.println "mc-hammer 0.1.0"; return 0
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
