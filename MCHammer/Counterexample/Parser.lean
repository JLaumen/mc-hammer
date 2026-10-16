module

public import MCHammer.Aiger.Parser

@[expose] public section

/-!
# Reading counterexample traces

Untrusted. `parseCounterexample` reads traces in the witness format of the AIGER 1.9 report
(FMV-TR-11-2, Section 6) with the byte reader of the models. A file holds any number of
witnesses:

    1                  status: 0, 1, or 2
    b0j1               properties
    <initial state>    status 1 only: 0, 1, x per latch
    <input vector>     status 1 only: 0, 1, x per input, one or more
    ...
    .

A comment runs from `c` to the end of its line; a line that holds only a comment is dropped, as
`aigsim` does. The report's grammar writes the property kinds as `b | c`, but its text names them
`b` and `j`. Nothing but witnesses follows the last `.`, and the last line may lack its newline.
The parser returns the first witness of status `1`; it does not know the model: `Replay` checks
the vector lengths against it and simulates the trace, and `Check` validates the result.
-/

namespace MCHammer
namespace Aiger

/-- A value in a witness vector. -/
inductive TraceValue where
  | zero
  | one
  | unknown
  deriving DecidableEq

/-- A property of a witness: `bN` for a bad-state property, `jN` for a justice property. -/
inductive CounterexampleProperty where
  | bad (index : Nat)
  | justice (index : Nat)
  deriving DecidableEq

/-- A parsed witness: one initial value per latch and one vector per step of input values. -/
structure Counterexample where
  properties : Array CounterexampleProperty
  initialState : Array TraceValue
  inputs : Array (Array TraceValue)
  deriving DecidableEq, Inhabited

namespace Counterexample

open Reader

/-- The rest of the line and its newline, if any. -/
partial def restOfLine : Reader Unit := do
  match ← peek with
  | none => pure ()
  | some 10 => skip
  | _ => skip; restOfLine

/-- The end of a line: a comment, a newline, or the end of the file. -/
def lineEnd : Reader Unit := do
  match ← peek with
  | none | some 10 | some 99 => restOfLine
  | _ => fail "expected end of line"

/-- The lines that hold only a comment. -/
partial def comments : Reader Unit := do
  if (← peek) == some 99 then
    restOfLine
    comments

/-- The `0`, `1`, `x` characters of the rest of the line. -/
partial def vector : Reader (Array TraceValue) :=
  go #[]
where
  go (found : Array TraceValue) : Reader (Array TraceValue) := do
    match ← peek with
    | some 48 => skip; go (found.push .zero)
    | some 49 => skip; go (found.push .one)
    | some 120 => skip; go (found.push .unknown)
    | _ => lineEnd; pure found

/-- One or more `bN` and `jN`. -/
partial def propertyList : Reader (Array CounterexampleProperty) :=
  go #[]
where
  go (found : Array CounterexampleProperty) : Reader (Array CounterexampleProperty) := do
    match ← peek with
    | some 98 => skip; go (found.push (.bad (← nat 4294967296 "property index")))
    | some 106 => skip; go (found.push (.justice (← nat 4294967296 "property index")))
    | _ =>
        if found.isEmpty then fail "expected b or j"
        lineEnd
        pure found

/-- The terminator line `.`. -/
def terminator : Reader Unit := do comments; expect 46 "'.'"; lineEnd

/-- The input vectors up to and including the terminator. -/
partial def steps (found : Array (Array TraceValue)) : Reader (Array (Array TraceValue)) := do
  comments
  match ← peek with
  | some 46 =>
      terminator
      if found.isEmpty then fail "no input vector before '.'"
      pure found
  | none => fail "expected '.'"
  | _ => steps (found.push (← vector))

/-- A witness, which has a trace if its status is `1`. -/
def witness : Reader (Option Counterexample) := do
  let status ← peek
  unless status == some 48 || status == some 49 || status == some 50 do
    fail "expected the status 0, 1, or 2"
  skip
  lineEnd
  comments
  let properties ← propertyList
  if status != some 49 then
    terminator
    return none
  comments
  let initialState ← vector
  return some { properties, initialState, inputs := ← steps #[] }

/-- The first witness of status `1` in a file of witnesses. -/
partial def file : Reader Counterexample :=
  go none
where
  go (first : Option Counterexample) : Reader Counterexample := do
    comments
    if (← peek).isSome then go (first <|> (← witness))
    else match first with
      | some counterexample => pure counterexample
      | none => fail "no witness of status 1"

end Counterexample

/-- Parse the first counterexample of a witness file. -/
def parseCounterexample (bytes : ByteArray) : Except String Counterexample :=
  Counterexample.file.run bytes |>.run' 0

end Aiger
end MCHammer
