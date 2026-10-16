module

public import MCHammer.Counterexample.Parser
public import MCHammer.Counterexample.Check

@[expose] public section

/-!
# Replaying counterexample traces

`replay` and `replayLasso` simulate the circuit on a parsed witness, one state at a time, and
keep the states and the trace as columns (`Columns`): bit `t` of the column of a variable is its
value in state `t`. Untrusted: `checkUnsafe` and `checkLasso` validate the columns, and only
their acceptance establishes a theorem.
-/

namespace MCHammer
namespace Aiger
namespace Counterexample

/-- The index of the property that every property of the witness names: a justice property for a
lasso, a bad-state property otherwise. -/
def selectProperty (c : Circuit) (cex : Aiger.Counterexample) (lasso : Bool) :
    Except String Nat := do
  let (kind, count) :=
    if lasso then ("justice", c.justice.size) else ("safety", c.safetyProperties.size)
  let mut selected : Option Nat := none
  for property in cex.properties do
    let (isJustice, index) := match property with
      | .bad index => (false, index)
      | .justice index => (true, index)
    if isJustice != lasso then
      let other := if lasso then "a safety" else "a justice"
      throw s!"the witness names {other} property, not a {kind} one"
    if selected.any (· != index) then
      throw s!"the witness names more than one {kind} property"
    selected := some index
  let some index := selected
    | throw s!"the witness contains no {kind} property"
  if index ≥ count then
    throw s!"{kind} property {index} is out of range (there are {count})"
  pure index

/-- The vectors of the witness have the lengths that the circuit asks for. -/
def validateDimensions (c : Circuit) (cex : Aiger.Counterexample) : Except String Unit := do
  if cex.inputs.isEmpty then
    throw "the witness contains no input vectors"
  if cex.initialState.size != c.latches.size then
    throw s!"the initial-state vector has length {cex.initialState.size}, \
      expected {c.latches.size}"
  for h : step in [0:cex.inputs.size] do
    if cex.inputs[step].size != c.inputs.size then
      throw s!"the input vector at step {step} has length {cex.inputs[step].size}, \
        expected {c.inputs.size}"

/-- Convert a witness value to a concrete Boolean. An unknown (`x`) value is a don't-care: replay
picks `false`, and the checks that follow the replay accept the trace only if it works with that
choice. -/
def concreteValue : TraceValue → Bool
  | .one => true
  | .zero | .unknown => false

/-- The value of a literal in a state, given as one byte per variable. -/
@[inline] def rowValue (row : ByteArray) (lit : Lit) : Bool :=
  let value := if h : lit.var < row.size then lit.var != 0 && row[lit.var] != 0 else false
  value ^^ lit.inverted

/-- Complete a state from its latch and input values by evaluating the AND gates in order. -/
def completeRow (c : Circuit) (row : ByteArray) : ByteArray :=
  c.ands.foldl (init := row) fun row gate =>
    row.set! gate.lhs.var (if rowValue row gate.rhs0 && rowValue row gate.rhs1 then 1 else 0)

/-- Set the variables of `lits` to `values`, in order. -/
def setRow (row : ByteArray) (lits : Array Lit) (values : Array TraceValue) : ByteArray :=
  (lits.zip values).foldl (init := row) fun row (lit, value) =>
    row.set! lit.var (if concreteValue value then 1 else 0)

/-- The states of the trace, one byte per variable. The first state takes its latches from the
witness initial state; every later state takes them from the next-state literals of its predecessor.
Inputs come from the witness. -/
def simulate (c : Circuit) (cex : Aiger.Counterexample) : Array ByteArray := Id.run do
  let blank := ByteArray.mk (Array.replicate (c.maxVar + 1) 0)
  let mut rows : Array ByteArray := Array.mkEmpty cex.inputs.size
  for inputs in cex.inputs do
    let latched := match rows.back? with
      | none => setRow blank (c.latches.map (·.current)) cex.initialState
      | some previous => c.latches.foldl (init := blank) fun row latch =>
          row.set! latch.current.var (if rowValue previous latch.next then 1 else 0)
    rows := rows.push (completeRow c (setRow latched c.inputs inputs))
  return rows

/-- The column of variable `v`: bit `t` is its value in `rows[t]`. -/
def column (rows : Array ByteArray) (v : Nat) : Nat := Id.run do
  let mut words : Array Nat := #[]
  let mut word : UInt64 := 0
  for h : t in [0:rows.size] do
    let row := rows[t]
    if v < row.size && row.get! v != 0 then
      word := word ||| ((1 : UInt64) <<< (t % 64).toUInt64)
    if t % 64 == 63 then
      words := words.push word.toNat
      word := 0
  words := words.push word.toNat
  return words.foldr (fun word column => (column <<< 64) ||| word) 0

/-- Bits per trie leaf. Larger leaves make the quoted trie smaller, smaller ones the lookups cheaper
(each shifts its leaf). -/
def leafBits : Nat := 4096

/-- Most leaves of a trie: compiling and checking a quoted trie takes longer the more leaves it has.
Long traces of large circuits get larger leaves instead. -/
def maxLeaves : Nat := 512

/-- A trie whose entry `i` is `values[i]`, a column of `width` bits. -/
def Columns.ofArray (width : Nat) (values : Array Nat) : Columns :=
  let perLeaf := max (2 ^ Nat.log2 (max 1 (leafBits / max 1 width))) (values.size / maxLeaves + 1)
  -- Indices that agree modulo `leafStride` share a leaf.
  let leafStride := 2 ^ Nat.log2 (2 * ((values.size + perLeaf - 1) / perLeaf) - 1)
  let leaf (offset : Nat) : Columns :=
    let entries := ((List.range perLeaf).map fun r => values.getD (offset + r * leafStride) 0)
    .leaf (entries.foldr (fun column block => (block <<< width) ||| column) 0) width
  let rec go : Nat → Nat → Nat → Columns
    | 0, offset, _ => leaf offset
    | fuel + 1, offset, stride =>
        if leafStride ≤ stride then leaf offset
        else .node (go fuel offset (2 * stride)) (go fuel (offset + stride) (2 * stride))
  go (Nat.log2 leafStride + 1) 0 1

/-- A replayed counterexample: the violated safety or justice property, the states of the trace (one
byte per variable), and their columns. -/
structure Replay where
  index : Nat
  rows : Array ByteArray
  columns : Columns

/-- The number of states. -/
abbrev Replay.len (r : Replay) : Nat := r.rows.size

/-- The replay of the states `rows` that violate property `index`. -/
def Replay.ofRows (c : Circuit) (index : Nat) (rows : Array ByteArray) : Replay :=
  { index, rows
    columns := .ofArray rows.size ((Array.range (c.maxVar + 1)).map (column rows)) }

/-- Replay a safety counterexample. -/
def replay (c : Circuit) (cex : Aiger.Counterexample) : Except String Replay := do
  let index ← selectProperty c cex false
  validateDimensions c cex
  return .ofRows c index (simulate c cex)

/-- Replay a liveness counterexample. The second component of the result is the first state that the
last state steps back to. -/
def replayLasso (c : Circuit) (cex : Aiger.Counterexample) : Except String (Replay × Nat) := do
  let index ← selectProperty c cex true
  validateDimensions c cex
  let rows := simulate c cex
  let last := rows.back!
  let some loop := (List.range rows.size).find? fun t =>
    c.latches.all fun latch =>
      rowValue rows[t]! latch.current == rowValue last latch.next
    | throw "the last state does not step back to any state of the trace"
  return (.ofRows c index rows, loop)

/-- The witness in the AIGER witness format for `property` alone, with unknown values written as the
`0` that replay reads. -/
def concreteWitness (cex : Aiger.Counterexample) (property : CounterexampleProperty) : String :=
  let vector (values : Array TraceValue) : String :=
    String.ofList (values.toList.map fun value => if concreteValue value then '1' else '0')
  let name := match property with
    | .bad index => s!"b{index}"
    | .justice index => s!"j{index}"
  "\n".intercalate (["1", name, vector cex.initialState] ++ cex.inputs.toList.map vector ++ ["."])

end Counterexample
end Aiger
end MCHammer
