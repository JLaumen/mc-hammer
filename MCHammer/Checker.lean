module

public import MCHammer.Solver
public import MCHammer.Obligations.Soundness

@[expose] public section

/-!
# The certificate checker

`Checker.check` turns a model and a witness circuit into evidence that the model is safe and live,
or fails closed:

1. `prepare` validates both circuits, builds the nine obligations as roots of one `Aig`
   (`Obligations.prepare`), and decides the extra hypotheses of the soundness proof
   (`Input.eligible`).
2. `certify` asks CaDiCaL to refute the CNF of each obligation's negation and accepts a refutation
   only after Lean's verified LRAT checker does.
3. `Verified.isSafe_and_isLive` turns the resulting evidence into `Circuit.IsSafe ∧ Circuit.IsLive`
   for the model.

`checkObligations` (the CLI's `--unsafe` mode) establishes the nine obligations without the
semantic claim. `checkProofs`, preparation and `verifyAll` together, is the compiled check that
`mc_hammer` runs by `nativeEqTrue` on CaDiCaL's proofs (`solveAll`);
`isSafe_and_isLive_of_checkProofs` makes its acceptance a proof.
-/

namespace MCHammer

open Obligations

/-- Why a check failed. -/
inductive CheckError where
  | validation (message : String)
  | ineligible
  | solver (obligation : Obligation) (error : SolverError)

instance : ToString CheckError where
  toString
    | .validation message => message
    | .ineligible =>
        "certificate input is outside the verified fragment: shared witness \
         literals must be of distinct inputs or latches, and witness resets must \
         be 0, 1, or the latch itself"
    | .solver obligation error => s!"{obligation.name} obligation failed: {error}"

namespace Checker

/-- An LRAT proof for each obligation. -/
abbrev Proofs := Obligation.Table LRAT.Certificate

/-- Lean's verified LRAT checker accepts every proof for its obligation's CNF; the nine checks run
in parallel tasks. -/
def verifyAll (prepared : Prepared) (proofs : Proofs) : Bool :=
  (Obligation.all.map fun obligation => Task.spawn (prio := .dedicated) fun _ =>
    LRAT.verifyCert (prepared.cnf obligation) (proofs.get obligation)).all Task.get

private theorem verifyAll_iff {prepared : Prepared} {proofs : Proofs} :
    verifyAll prepared proofs = true ↔
      ∀ obligation, LRAT.verifyCert (prepared.cnf obligation)
        (proofs.get obligation) = true := by
  simp [verifyAll, Task.spawn, Obligation.mem_all]

/-- Checked LRAT refutations of all nine counterexample CNFs. -/
structure Certificate (prepared : Prepared) where
  proofs : Proofs
  verified : verifyAll prepared proofs = true

private theorem Certificate.valid (certificate : Certificate prepared) (obligation : Obligation) :
    prepared.Valid obligation :=
  prepared.valid obligation
    (LRAT.verifyCert_spec (verifyAll_iff.mp certificate.verified obligation))

/-- Encode the nine CNFs one after another and solve them with CaDiCaL concurrently, without
checking the proofs. The first failure in `Obligation.all` order is reported. -/
def solveAll (config : SolverConfig) (prepared : Prepared) : IO (Except CheckError Proofs) := do
  let config ← config.resolveProofOptions
  let solved ← Obligation.all.mapM fun o => do
    if config.verbose then
      IO.println s!"checking {o.name}..."
    IO.asTask (prio := .dedicated) (solve config (prepared.cnf o))
  ExceptT.run do
    let proofs ← (Obligation.all.zip solved).mapM fun (o, task) => do
      match ← IO.wait task with
      | .error error => throw (.solver o (.execution error.toString))
      | .ok (.error error) => throw (.solver o error)
      | .ok (.ok proof) => pure (o, proof)
    return .ofFn fun o => (proofs.lookup o).getD ""

/-- Wall-clock nanoseconds of the two phases of `certifyTimed`. -/
structure CertifyTimings where
  /-- Running CaDiCaL on all nine obligations concurrently. -/
  solve : Nat
  /-- Lean's LRAT checker on all nine proofs concurrently. -/
  verify : Nat

/-- Solve the nine obligations (`solveAll`), then check the nine proofs with Lean's LRAT checker
concurrently. -/
def certifyTimed (config : SolverConfig) (prepared : Prepared) :
    IO (Except CheckError (Certificate prepared × CertifyTimings)) := do
  let solveStarted ← IO.monoNanosNow
  match ← solveAll config prepared with
  | .error error => return .error error
  | .ok proofs =>
    let verifyStarted ← IO.monoNanosNow
    if verified : verifyAll prepared proofs then
      return .ok (⟨proofs, verified⟩,
        { solve := verifyStarted - solveStarted, verify := (← IO.monoNanosNow) - verifyStarted })
    let rejected := Obligation.all.find? fun o => !LRAT.verifyCert (prepared.cnf o) (proofs.get o)
    return .error (.solver (rejected.getD .reset) .rejectedProof)

/-- Solve and check the nine obligations; see `certifyTimed`. -/
def certify (config : SolverConfig) (prepared : Prepared) :
    IO (Except CheckError (Certificate prepared)) :=
  return (← certifyTimed config prepared).map (·.1)

/-- Solver-independent evidence for semantic checking of `input`. -/
structure Preparation (input : Input) where
  prepared : Prepared
  preparedOk : Obligations.prepare input = .ok prepared
  eligible : input.eligible = true

/-- Validate, build, and decide eligibility. -/
def prepare (input : Input) : Except CheckError (Preparation input) :=
  match preparedOk : Obligations.prepare input with
  | .error error => .error (.validation error)
  | .ok prepared =>
      if eligible : input.eligible then
        .ok { prepared, preparedOk, eligible }
      else
        .error .ineligible

/-- A successful semantic check. Its proof fields are erased at run time. -/
structure Verified (input : Input) extends Preparation input where
  certificate : Certificate prepared

/-- A successful check proves the model safe and live. -/
theorem Verified.isSafe_and_isLive (verified : Verified input) :
    input.model.IsSafe ∧ input.model.IsLive :=
  Obligations.isSafe_and_isLive verified.preparedOk verified.eligible verified.certificate.valid

/-- `prepare input` succeeds and its proofs pass `verifyAll`: what `mc_hammer` checks by
`nativeEqTrue` for a certificate. -/
def checkProofs (input : Input) (proofs : Proofs) : Bool :=
  match prepare input with
  | .ok preparation => verifyAll preparation.prepared proofs
  | .error _ => false

theorem isSafe_and_isLive_of_checkProofs (checked : checkProofs input proofs = true) :
    input.model.IsSafe ∧ input.model.IsLive := by
  unfold checkProofs at checked
  split at checked
  next preparation _ =>
    exact Verified.isSafe_and_isLive { preparation with certificate := ⟨proofs, checked⟩ }
  next => cases checked

/-- Check a parsed model against a parsed witness. -/
def check (config : SolverConfig) (model witness : Aiger.Parsed) :
    IO (Except CheckError (Verified (Input.ofParsed model witness))) := do
  match prepare (Input.ofParsed model witness) with
  | .error error => return .error error
  | .ok preparation =>
      return (← certify config preparation.prepared).map fun certificate =>
        { preparation with certificate }

/-- Establish the nine obligations only; no eligibility check and no semantic claim. -/
def checkObligations (config : SolverConfig) (model witness : Aiger.Parsed) :
    IO (Except CheckError ((prepared : Prepared) × Certificate prepared)) := do
  match Obligations.prepare (Input.ofParsed model witness) with
  | .error error => return .error (.validation error)
  | .ok prepared => return (← certify config prepared).map (⟨prepared, ·⟩)

end Checker
end MCHammer
