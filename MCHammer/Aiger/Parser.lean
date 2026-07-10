module

public import MCHammer.Aiger

@[expose] public section

/-!
# Reading AIGER files

The byte reader for AIGER 1.9 models and certificates, ASCII (`aag`) and binary (`aig`):
`parseBytes`, and of files, `parseFile`. Untrusted: the checker re-validates everything it uses.
A file is read in one pass over its bytes: header, inputs, latches, outputs, bad, constraints,
justice, fairness, gates, then the symbol table and the comment section. Certifaiger's witness
metadata is taken from both: a `MAPPING` or `INTERVENTION` block in the comments replaces the
entries that `=` and `<` in input and latch symbol names give, as in Certifaiger, which reads
numbers like `from_chars`.

The binary order (`Circuit.binary`) is what the checker requires. Binary files have it; an ASCII
file in another order is renumbered into it (`reencode`), and `Parsed.canon` maps literals of the
other file's numbering accordingly.
-/

namespace MCHammer
namespace Aiger

/-- A file read. `shared` (witness literal, model literal) and `interventions` (source, target)
are `none` if the file selects the default, and otherwise as Certifaiger selects them; the
first literals are in `circuit`'s numbering, the model literals in the model file's. -/
structure Parsed where
  circuit : Circuit
  shared : Option (Array (Lit × Lit)) := none
  interventions : Option (Array (Lit × Lit)) := none
  /-- The new variable of each variable of the file; empty if none was renumbered. -/
  rename : Array Nat := #[]
  deriving Repr, Inhabited

/-- The literal of the file as `circuit` numbers it; one past the maximum if it is undefined. -/
def Parsed.canon (parsed : Parsed) (lit : Lit) : Lit :=
  if parsed.rename.isEmpty then lit
  else 2 * parsed.rename.getD lit.var (parsed.circuit.maxVar + 1) + lit % 2

/-- The counts of an AIGER header. -/
structure Header where
  maxVar : Nat
  inputs : Nat
  latches : Nat
  outputs : Nat
  ands : Nat
  bad : Nat
  constraints : Nat
  justice : Nat
  fairness : Nat

/-! ## Reading bytes -/

/-- A reader over a file: the offset of the next byte is the state. -/
abbrev Reader := ReaderT ByteArray (StateT Nat (Except String))

namespace Reader

/-- Fail with `message` at the current offset. -/
def fail (message : String) : Reader α := do
  throw s!"byte {← get}: {message}"

/-- The next byte, if any. -/
@[inline] def peek : Reader (Option UInt8) := do
  return (← read)[← get]?

/-- Skip the next byte. -/
@[inline] def skip : Reader Unit := modify (· + 1)

/-- Skip `byte`, or fail expecting `what`. -/
def expect (byte : UInt8) (what : String) : Reader Unit := do
  if (← peek) == some byte then skip else fail s!"expected {what}"

/-- Spaces, tabs, and carriage returns. -/
partial def blanks : Reader Unit := do
  match ← peek with
  | some 32 | some 9 | some 13 => skip; blanks
  | _ => pure ()

/-- Blanks, then the end of the line. -/
def endLine : Reader Unit := do blanks; expect 10 "end of line"

/-- The decimal number at `start`: its value (saturating), the offset after it, its digit count. -/
def scanNat (bytes : ByteArray) (start : Nat) : Nat × Nat × Nat := Id.run do
  let mut i := start
  let mut value := 0
  while i < bytes.size && 48 ≤ bytes[i]! && bytes[i]! ≤ 57 do
    if value < 0x4000000000000000 then value := value * 10 + (bytes[i]!.toNat - 48)
    i := i + 1
  return (value, i, i - start)

/-- A number without leading zeros, at most `limit`. -/
def nat (limit : Nat) (what : String) : Reader Nat := do
  let bytes ← read
  let start ← get
  let (value, stop, digits) := scanNat bytes start
  if digits == 0 then fail s!"expected {what}"
  if digits > 1 && bytes[start]! == 48 then fail s!"{what} has a leading zero"
  if value > limit then fail s!"{what} {value} exceeds {limit}"
  set stop
  return value

/-- The numbers of the rest of the line. -/
partial def row (limit : Nat) (what : String) : Reader (Array Nat) :=
  go #[]
where
  go (found : Array Nat) : Reader (Array Nat) := do
    blanks
    match ← peek with
    | some 10 => skip; pure found
    | _ => go (found.push (← nat limit what))

/-- A line holding one number at most `limit`. -/
def lit (limit : Nat) (what : String) : Reader Nat := do
  blanks
  let value ← nat limit what
  endLine
  return value

/-- `one k` for each `k < count`. -/
def rows (count : Nat) (one : Nat → Reader α) : Reader (Array α) := do
  let mut found := #[]
  for k in [0:count] do found := found.push (← one k)
  return found

end Reader

open Reader

/-- The canonical ULEB128 number at most `bound` at `offset`, and the offset after it. -/
def delta (bytes : ByteArray) (offset bound : Nat) : Except String (Nat × Nat) := do
  let mut i := offset
  let mut value := 0
  let mut scale := 1
  for _ in [0:bound.log2 / 7 + 1] do
    let some byte := bytes[i]? | throw s!"byte {i}: end of file in an AND gate"
    i := i + 1
    let digit := (byte &&& 127).toNat
    if digit * scale > bound - value then break
    value := value + digit * scale
    if byte < 128 then
      if digit == 0 && scale > 1 then throw s!"byte {offset}: AND delta is not canonical"
      return (value, i)
    scale := scale * 128
  throw s!"byte {offset}: AND delta exceeds {bound}"

/-- The binary gates from `offset`, the first defining variable `first + 1`, and the offset
after. -/
def binaryGates (bytes : ByteArray) (offset first count : Nat) :
    Except String (Array AndGate × Nat) := do
  let mut i := offset
  let mut found := #[]
  for k in [0:count] do
    let lhs := 2 * (first + k + 1)
    let (d0, i0) ← delta bytes i lhs
    if d0 == 0 then throw s!"byte {i}: AND gate reads its own variable"
    let rhs0 := lhs - d0
    let (d1, i1) ← delta bytes i0 rhs0
    found := found.push { lhs, rhs0, rhs1 := rhs0 - d1 }
    i := i1
  return (found, i)

/-- The header line: whether the file is binary, and its counts. -/
def header : Reader (Bool × Header) := do
  let binary ← match (← read).extract 0 3 |>.toList with
    | [97, 97, 103] => pure false
    | [97, 105, 103] => pure true
    | _ => fail "expected 'aag' or 'aig'"
  set 3
  unless (← peek) matches some 32 | some 9 do fail "expected a space after the format"
  let f ← row 4294967296 "header field"
  if f.size < 5 || f.size > 9 then fail s!"header with {f.size} fields"
  let h : Header := {
    maxVar := f[0]!, inputs := f[1]!, latches := f[2]!, outputs := f[3]!, ands := f[4]!
    bad := f.getD 5 0, constraints := f.getD 6 0, justice := f.getD 7 0, fairness := f.getD 8 0 }
  let defined := h.inputs + h.latches + h.ands
  if binary && h.maxVar != defined || h.maxVar < defined then fail "maxVar below the definitions"
  return (binary, h)

/-- The sections up to the gates, literals in the numbering of the file. -/
def body (binary : Bool) (h : Header) : Reader Circuit := do
  let maxLit := 2 * h.maxVar + 1
  let lits (count : Nat) (what : String) := rows count fun _ => lit maxLit what
  let inputs ← if binary then pure ((Array.range h.inputs).map fun k => 2 * (k + 1))
    else lits h.inputs "input literal"
  let latches ← rows h.latches fun k => do
    let f ← row maxLit "latch field"
    match binary, f.size with
    | false, 2 | false, 3 => pure { current := f[0]!, next := f[1]!, reset := f.getD 2 0 : Latch }
    | true, 1 | true, 2 =>
        pure { current := 2 * (h.inputs + k + 1), next := f[0]!, reset := f.getD 1 0 }
    | _, count => fail s!"latch row with {count} fields"
  let outputs ← lits h.outputs "output literal"
  let bad ← lits h.bad "bad literal"
  let constraints ← lits h.constraints "constraint literal"
  let bytes ← read
  let sizes ← rows h.justice fun _ => lit bytes.size "justice size"
  let justice ← sizes.mapM fun size => lits size "justice literal"
  let fairness ← lits h.fairness "fairness literal"
  let ands ← if binary then do
      let (gates, offset) ← binaryGates bytes (← get) (h.inputs + h.latches) h.ands
      set offset; pure gates
    else rows h.ands fun _ => do
      let f ← row maxLit "AND field"
      if f.size != 3 then fail s!"AND row with {f.size} fields"
      return { lhs := f[0]!, rhs0 := f[1]!, rhs1 := f[2]! : AndGate }
  return { maxVar := h.maxVar, inputs, latches, outputs, ands, bad, constraints, justice, fairness }

/-! ## Metadata -/

/-- The number at `start` after whitespace, as Certifaiger reads it: a decimal prefix of at most
32 bits, and the offset after it. -/
def mappingNumber (bytes : ByteArray) (start stop : Nat) : Option (Nat × Nat) :=
  let first := Id.run do
    let mut i := start
    while i < stop && (bytes[i]! == 32 || (9 ≤ bytes[i]! && bytes[i]! ≤ 13)) do i := i + 1
    return i
  let (value, after, digits) := Reader.scanNat bytes first
  if digits == 0 || value > 4294967295 then none else some (value, after)

/-- The number after the first `operator` in `bytes[start:stop]`, if there is one. -/
def mappingTarget (bytes : ByteArray) (start stop : Nat) (operator : UInt8) : Option Nat := do
  let mut i := start
  while i < stop && bytes[i]! != operator do i := i + 1
  if i == stop then failure
  let (value, _) ← mappingNumber bytes (i + 1) stop
  pure value

/-- The rows of the first `keyword` block of the comment lines (byte ranges), if it is complete:
`keyword COUNT`, then `COUNT` rows of two numbers; anything after a number is ignored. -/
def commentBlock (bytes : ByteArray) (lines : Array (Nat × Nat)) (keyword : String) :
    Option (Array (Nat × Nat)) := do
  let word := (keyword ++ " ").toUTF8
  let first ← lines.findIdx? fun (start, stop) =>
    word.size ≤ stop - start && (List.range word.size).all fun k => bytes[start + k]! == word[k]!
  let (count, _) ← mappingNumber bytes (lines[first]!.1 + word.size) lines[first]!.2
  if first + count ≥ lines.size then failure
  (Array.range count).mapM fun k => do
    let (start, stop) := lines[first + 1 + k]!
    let (left, after) ← mappingNumber bytes start stop
    let (right, _) ← mappingNumber bytes after stop
    pure (left, right)

/-- The byte ranges of the lines from `start` on, without their newlines. -/
def lineRanges (bytes : ByteArray) (start : Nat) : Array (Nat × Nat) := Id.run do
  let mut found := #[]
  let mut first := start
  for i in [start:bytes.size] do
    if bytes[i]! == 10 then
      found := found.push (first, i)
      first := i + 1
  if first < bytes.size then found := found.push (first, bytes.size)
  return found

/-- The symbol table and comments up to the end of the file: shared mappings and interventions,
the first literal of each that of the symbol's input or latch. -/
def suffix (h : Header) (c : Circuit) :
    Reader (Option (Array (Lit × Lit)) × Option (Array (Lit × Lit))) := do
  let bytes ← read
  let counts := #[h.inputs, h.latches, h.outputs, h.bad, h.constraints, h.justice, h.fairness]
  let starts := counts.foldl (fun (acc : Array Nat) n => acc.push (acc.back! + n)) #[0]
  let mut seen := Array.replicate starts.back! false
  let mut shared := #[]
  let mut interventions := #[]
  while (← get) < bytes.size do
    if bytes[← get]! == 99 && bytes[(← get) + 1]? == some 10 then
      let lines := lineRanges bytes ((← get) + 2)
      set bytes.size
      let block (keyword : String) (symbols : Array (Lit × Lit)) :=
        match commentBlock bytes lines keyword with
        | some rows => some rows
        | none => if symbols.isEmpty then none else some symbols
      return (block "MAPPING" shared, block "INTERVENTION" interventions)
    let letter := bytes[← get]!
    let some kind := #[105, 108, 111, 98, 99, 106, 102].findIdx? (· == letter)
      | fail "expected a symbol or 'c'"
    skip
    let index ← nat 4294967296 "symbol index"
    if index ≥ counts[kind]! then fail s!"symbol index {index} out of range"
    if seen[starts[kind]! + index]! then fail "duplicate symbol"
    seen := seen.set! (starts[kind]! + index) true
    expect 32 "a space and the symbol name"
    let start ← get
    let mut stop := start
    while stop < bytes.size && 32 ≤ bytes[stop]! && bytes[stop]! ≤ 126 do stop := stop + 1
    set stop
    expect 10 "a printable symbol name and end of line"
    let localLit? :=
      if kind == 0 then c.inputs[index]? else if kind == 1 then c.latches[index]?.map (·.current)
      else none
    if let some localLit := localLit? then
      if let some target := mappingTarget bytes start stop 61 then
        shared := shared.push (localLit, target)
      if let some target := mappingTarget bytes start stop 60 then
        interventions := interventions.push (localLit, target)
  return (if shared.isEmpty then none else some shared,
    if interventions.isEmpty then none else some interventions)

/-! ## Reencoding -/

/-- `c` with its variables renumbered into binary order, each gate after the gates it reads
(file order where that holds), and the new variable of each old one; a variable that is read
but not defined stays out of range. Literals of `c` are at most `2 * c.maxVar + 1`. -/
def reencode (c : Circuit) : Except String (Circuit × Array Nat) := do
  if c.binary then return (c, #[])
  let (i, l, a) := (c.inputs.size, c.latches.size, c.ands.size)
  let undefined := i + l + a + 1
  let mut map := (Array.replicate (c.maxVar + 1) undefined).set! 0 0
  let mut gateAt := Array.replicate (c.maxVar + 1) a
  let defining (lit : Lit) : Except String Nat := do
    if lit < 2 || lit % 2 != 0 then throw s!"{lit} defines no variable"
    pure (lit / 2)
  for (lit, k) in (c.inputs ++ c.latches.map (·.current)).zipIdx do
    let v ← defining lit
    if map[v]! != undefined then throw s!"variable {v} is defined twice"
    map := map.set! v (k + 1)
  for (gate, k) in c.ands.zipIdx do
    let v ← defining gate.lhs
    if map[v]! != undefined || gateAt[v]! != a then throw s!"variable {v} is defined twice"
    gateAt := gateAt.set! v k
  -- Depth-first: 0 unseen, 1 on the path, 2 placed.
  let mut state := Array.replicate a (0 : UInt8)
  let mut order := #[]
  for first in [0:a] do
    let mut stack := #[first]
    while !stack.isEmpty do
      let g := stack.back!
      if state[g]! == 0 then
        state := state.set! g 1
        for rhs in [c.ands[g]!.rhs0, c.ands[g]!.rhs1] do
          let k := gateAt[rhs / 2]!
          if k != a then
            if state[k]! == 1 then throw "the gates are cyclic"
            if state[k]! == 0 then stack := stack.push k
          else if map[rhs / 2]! == undefined then
            throw s!"variable {rhs / 2} is read but not defined"
      else
        stack := stack.pop
        if state[g]! == 1 then
          state := state.set! g 2
          map := map.set! (c.ands[g]!.lhs / 2) (i + l + order.size + 1)
          order := order.push g
  let ren (lit : Lit) : Except String Lit := do
    let v := map[lit / 2]!
    if v == undefined then throw s!"literal {lit} reads an undefined variable"
    pure (2 * v + lit % 2)
  let renAll (lits : Array Lit) := lits.mapM ren
  let latches ← c.latches.mapIdxM fun k latch => do
    return (⟨2 * (i + k + 1), ← ren latch.next, ← ren latch.reset⟩ : Latch)
  let ands ← order.mapIdxM fun k g => do
    let gate := c.ands[g]!
    return (⟨2 * (i + l + k + 1), ← ren gate.rhs0, ← ren gate.rhs1⟩ : AndGate)
  let inputs := (Array.range i).map fun k => 2 * (k + 1)
  let outputs ← renAll c.outputs
  let bad ← renAll c.bad
  let constraints ← renAll c.constraints
  let justice ← c.justice.mapM renAll
  let fairness ← renAll c.fairness
  let maxVar := i + l + a
  return ({ maxVar, inputs, latches, outputs, ands, bad, constraints, justice, fairness }, map)

/-- Read an ASCII or binary AIGER file. -/
def parseBytes (bytes : ByteArray) : Except String Parsed := do
  let go : Reader Parsed := do
    let (binary, h) ← header
    let c ← body binary h
    if !binary && h.maxVar > bytes.size then fail "maxVar exceeds the file size"
    let (shared, interventions) ← suffix h c
    let (circuit, rename) ← if binary then pure (c, #[]) else reencode c
    let parsed : Parsed := { circuit, rename }
    let own (lit : Lit) : Reader Lit := do
      let lit := parsed.canon lit
      if lit > 2 * circuit.maxVar + 1 then fail s!"metadata literal {lit} is not defined"
      pure lit
    return { parsed with
      shared := ← shared.mapM (·.mapM fun (w, m) => return (← own w, m))
      interventions := ← interventions.mapM (·.mapM fun (s, t) => return (← own s, ← own t)) }
  (go.run bytes |>.run' 0)

/-- The AIGER file at `path`; an error names the file. -/
def parseFile (path : System.FilePath) : IO Parsed := do
  match parseBytes (← IO.FS.readBinFile path) with
  | .ok parsed => return parsed
  | .error message => throw <| IO.userError s!"{path}: {message}"

end Aiger
end MCHammer
