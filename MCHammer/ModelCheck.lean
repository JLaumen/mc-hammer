import MCHammer.ModelCheck.Circuit

import Lean.Elab.Tactic.Basic
import Lean.Meta.Reduce

/-!
# `load_aiger`, `mc_hammer`

`load_aiger "file"` elaborates an `Aiger.Circuit` from an ASCII or binary AIGER file.
`mc_hammer` proves a goal about a concrete circuit (`ModelCheck/Circuit`) from an answer of rIC3
that mc-hammer checks: a certificate, or a counterexample. rIC3's verdict only selects which proof
to attempt. The kernel checks the resulting proof term against the goal before the theorem is
accepted. An error for a goal that a counterexample refutes shows the counterexample as an AIGER
witness.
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
(`Aiger.unquotePackedCircuit?`). Parsing and quoting run in a task:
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

/--
Prove `c.IsSafe`, `c.IsLive`, their conjunction, `c.IsUnsafe`, `¬ c.IsSafe`,
`c.IsNotLive`, or `¬ c.IsLive` for a concrete `Aiger.Circuit` `c`, by running rIC3 and checking
its answer.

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
      let (proof, timings) ← proveCircuitGoal goalType
      goal.assign proof
      replaceMainGoal []
      for (name, elapsed) in timings do
        IO.println s!"mc_hammer {name}: {formatMs elapsed}"
      IO.println s!"mc_hammer total: {formatMs (← elapsedSince started)}"
      IO.println s!"mc_hammer proof term: {← proof.numObjs} objects"

end MCHammer
