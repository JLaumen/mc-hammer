import MCHammer.ModelCheck.System

import Lean.Elab.Tactic.Basic
import Lean.Meta.Reduce

/-!
# `load_aiger`, `load_smv`, `smv { … }`, `mc_hammer`, `smv_valid`

`load_aiger "file"` elaborates an `Aiger.Circuit` from an ASCII or binary AIGER file,
`load_smv "file"` an `Smv.Program` from an SMV file, and `smv { … }` one from SMV text written in
place. `mc_hammer` proves a goal about a concrete circuit (`ModelCheck/Circuit`) or SMV program
(`ModelCheck/System`) from an answer of rIC3 that mc-hammer checks: a certificate, or a
counterexample. rIC3's verdict only selects which proof to attempt. The kernel checks the resulting
proof term against the goal before the theorem is accepted. An error for a goal that a
counterexample refutes shows the counterexample: for a circuit as an AIGER witness, for a program
as an SMV trace (`Smv.Program.showTrace`).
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
Load an ASCII or binary AIGER file as an `Aiger.Circuit`. The path is
resolved against the working directory.

    def demoModel : Aiger.Circuit := by
      load_aiger "circuit.aag"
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
Load an SMV file as an `Smv.Program`. The path is resolved against the
working directory; the parser is untrusted, and theorems are about the
program it produces.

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
An `Smv.Program` written in SMV, read by the parser of `load_smv`.

    def demoProgram : Smv.Program := smv {
      MODULE main
      VAR x : boolean;
      ASSIGN init(x) := FALSE; next(x) := !x;
    }
-/
elab "smv " "{" body:smvBody "}" : term =>
  packedProgram (IO.ofExcept (Smv.parseProgramBytes body.raw.getAtomVal.toUTF8))

/--
Prove `c.IsSafe`, `c.IsLive`, their conjunction, `c.IsUnsafe`, `¬ c.IsSafe`,
`c.IsNotLive`, or `¬ c.IsLive` for a concrete `Aiger.Circuit` `c`, or
`P.Correct`, `P.Incorrect`, `¬ P.Correct`, `P.Satisfies s`, `P.Violates s`, or
`¬ P.Satisfies s` for a concrete `Smv.Program` `P` and specification `s` (`P.Correct` under
the hypotheses `P.Initially c`, `P.Invariant c`, `P.StepInvariant c`, `P.InfinitelyOften c`,
and `P.Satisfies s`, `assumedGoal`), or `(P.compose Q).Correct` from `(P.guarantee Q).Correct`
and `(P.context Q).Correct` (`proveComposeGoal?`), by running rIC3 and checking its answer.

    theorem demoModelSafeAndLive : demoModel.IsSafe ∧ demoModel.IsLive := by
      mc_hammer
-/
syntax (name := mcHammerTactic) "mc_hammer" : tactic

elab_rules : tactic
  | `(tactic| mc_hammer) => withMainContext do
      let started ← IO.monoNanosNow
      let goal ← getMainGoal
      let goalType := (← instantiateMVars (← goal.getType)).consumeMData
      -- The kernel checks the proof when the theorem is added.
      let (proof, timings) ← if let some proved ← proveComposeGoal? goalType then pure proved else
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

/-- Reduce `P.Satisfies s`, for an invariant specification `s` of a concrete `Smv.Program` `P`
with expression `p`, to `∀ s, P.Typed s → p.holdsAt s = true` (`validGoal`). -/
syntax "smv_valid" : tactic

elab_rules : tactic
  | `(tactic| smv_valid) => withMainContext do replaceMainGoal [← validGoal (← getMainGoal)]

end MCHammer
