import MCHammer

import Lean.Meta.Native
import Lean.Meta.Eval
import Lean.PrettyPrinter

/-!
# Terms for `mc_hammer`

What the proofs of goals (`ModelCheck/Circuit`, `System`, `Machine`) share: timings, tasks, the
values of terms, and the compiled checks, which enter the proof term as axioms `check = true` of
`Lean.Meta.nativeEqTrue` (`nativeCheck`), the machinery of `native_decide`, which compiles and runs
the term `check` itself; they rely on Lean's compiler and runtime. Everything else is checked by
Lean's kernel.
-/

open Lean
open Lean.Meta

namespace MCHammer

/-- The elapsed time of each phase of a proof, in nanoseconds. -/
abbrev Timings := Array (String × Nat)

/-- The nanoseconds since `started`, a reading of `IO.monoNanosNow`. -/
def elapsedSince (started : Nat) : BaseIO Nat :=
  return (← IO.monoNanosNow) - started

/-- Run a pure computation in a task of its own. The elaborating thread counts the allocations of
its native code against `maxHeartbeats`, and a task's allocations are not counted, so the native
phases of `mc_hammer` that are large for large programs run through this. -/
def inTask {α : Type} (compute : Unit → α) : BaseIO α :=
  IO.wait (Task.spawn compute)

/-- Start an `IO` action in a dedicated thread that prints to the caller's stdout: streams are per
thread, and the language server reads command output from the elaborating thread's stream, while
the process's stdout is its protocol channel. -/
def ioTask {α : Type} (act : IO α) : BaseIO (Task (Except IO.Error α)) := do
  let out ← IO.getStdout
  IO.asTask (prio := .dedicated) (IO.withStdout out act)

/-- Run an `IO` action in a dedicated thread, as `inTask` does a computation. -/
def inIOTask {α : Type} (act : IO α) : IO α := do
  ofExcept (← IO.wait (← ioTask act))

/-- Run `x` with the option `maxRecDepth` at 100 000, which the native stack holds. Lean's compiler
recurses once per `let` of a definition's code, about five per chunk of a packed term, and reads
the limit from the options (at least 8 192), so large circuits need this to compile. -/
def withCompileDepth {α : Type} (x : CoreM α) : CoreM α :=
  withOptions (maxRecDepth.set · 100000) x

/-- A proof of `check = true` for a closed Boolean term `check`, by `Lean.Meta.nativeEqTrue`: it
compiles and runs `check` and records the result as an axiom. It runs in a thread of its own, as
`inTask` explains, and without a heartbeat limit, `withCompileDepth`; the environment that it
extends is taken back. -/
def nativeCheck (phase : String) (check : Expr) : MetaM Expr := do
  let act ← Core.wrapAsync (cancelTk? := none) fun _ =>
    withCompileDepth <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
      return (← (nativeEqTrue `mc_hammer check).run', ← getEnv)
  let (result, env) ← ofExcept (← IO.wait (← EIO.asTask (prio := .dedicated) (act ())))
  setEnv env
  match result with
  | .success proof => return proof
  | .notTrue => throwError "mc-hammer rejected the {phase}"

/-- The definition of the constant `e`, if it is one, through constants that are defined as other
constants. -/
private partial def definitionValue? (e : Expr) : MetaM (Option Expr) := do
  let .const name [] := e | return none
  let some (.defnInfo info) := (← getEnv).find? name | return none
  return some ((← definitionValue? info.value).getD info.value)

/-- The value of type `type` of the term `e`. A constant that `load_aiger` or `load_smv` defined,
`decode p` for a quoted packed value `p`, is decoded natively from `p` by `read` (a wrong reading
fails the compiled checks). Any other term is evaluated with `evalExpr`, which waits until the
theorems before it in the file are checked. -/
def loadedValue {α : Type} (type decode : Name) (read : Expr → Option α) (e : Expr) : MetaM α := do
  if let some value ← definitionValue? e then
    if value.isAppOfArity decode 1 then
      if let some quoted ← definitionValue? value.appArg! then
        if let some a ← inTask fun _ => read quoted then
          return a
  unsafe evalExpr α (mkConst type) e

/-- `e` as messages show it: pretty-printed, in parentheses if it is an application, or
`fallback` when that is long. -/
def shortName (e : Expr) (fallback : String) : MetaM String := do
  let shown := toString (← ppExpr e)
  return if shown.length > 40 || shown.contains '\n' then fallback
    else if shown.contains ' ' then s!"({shown})" else shown

end MCHammer
