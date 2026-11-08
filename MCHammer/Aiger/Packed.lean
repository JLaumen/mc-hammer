module

public import MCHammer.Aiger

@[expose] public section

/-!
# Packed circuits

`load_aiger` and `mc_hammer` write circuits into terms as
`PackedCircuit.decode p`, where `p` stores every section as a balanced tree
of chunks and each chunk holds up to `chunkSize` entries as fixed-width fields
of one `Nat` literal. Such a term is small and compiles quickly.

`decode` is the meaning of a packed value; the encoder `ofCircuit` is
untrusted, like the parser: a theorem is about the circuit that its term
decodes to. A unit test checks that it decodes back. `Smv/Packed` and the
certificate metadata (`Obligations/Input`) reuse `encode` and the field helpers.
-/

namespace MCHammer
namespace Aiger

/-- A list of entries of `stride` bits each, stored as a tree of chunks. -/
inductive Packed where
  | chunk (count bits : Nat)
  | append (left right : Packed)
  deriving Inhabited, BEq

namespace Packed

/-- Prepend the decodings of the first `count` fields of `bits`, `stride` bits
each and least significant first, to `tail`; `mask` is `2 ^ stride - 1`. -/
def fields (stride mask : Nat) (decode : Nat → α) : Nat → Nat → List α → List α
  | 0, _, tail => tail
  | count + 1, bits, tail =>
      decode (bits &&& mask) :: fields stride mask decode count (bits >>> stride) tail

/-- Prepend the decoded entries to `tail`. -/
def prepend (stride : Nat) (decode : Nat → α) : Packed → List α → List α
  | .chunk count bits, tail =>
      fields stride (2 ^ stride - 1) decode count bits tail
  | .append left right, tail => prepend stride decode left (prepend stride decode right tail)

/-- The decoded entries. -/
def toList (stride : Nat) (decode : Nat → α) (packed : Packed) : List α :=
  prepend stride decode packed []

/-- Entries per chunk. -/
def chunkSize : Nat := 256

/-- Pack entries below `2 ^ stride`. -/
def encode (stride : Nat) (entries : Array Nat) : Packed := Id.run do
  let mut level : Array Packed := #[]
  let mut start := 0
  while start < entries.size do
    let stop := min entries.size (start + chunkSize)
    let bits :=
      (entries.extract start stop).foldr (fun entry bits => (bits <<< stride) ||| entry) 0
    level := level.push (.chunk (stop - start) bits)
    start := stop
  if level.isEmpty then
    return .chunk 0 0
  while level.size > 1 do
    let mut next : Array Packed := #[]
    let mut index := 0
    while index + 1 < level.size do
      next := next.push (.append level[index]! level[index + 1]!)
      index := index + 2
    if index < level.size then
      next := next.push level[index]!
    level := next
  return level[0]!

end Packed

/-- The first of the `width`-bit fields of `entry`. -/
def field0 (width entry : Nat) : Nat :=
  entry &&& (2 ^ width - 1)

/-- The second of the `width`-bit fields of `entry`. -/
def field1 (width entry : Nat) : Nat :=
  entry >>> width &&& (2 ^ width - 1)

/-- The fields of `entry` from the third on. -/
def field2 (width entry : Nat) : Nat :=
  entry >>> (2 * width)

/-- The fields of `entry` from the second on. -/
def fieldsFrom1 (width entry : Nat) : Nat :=
  entry >>> width

/-- `first` and `second` as `width`-bit fields of one number. -/
def packPair (width : Nat) (first second : Nat) : Nat :=
  first ||| (second <<< width)

/-- `first`, `second`, and `third` as `width`-bit fields of one number. -/
def packTriple (width : Nat) (first second third : Nat) : Nat :=
  first ||| (second <<< width) ||| (third <<< (2 * width))

/-- The number of bits needed for every value in `values`. -/
def bitWidth (values : Array Nat) : Nat :=
  values.foldl (fun width value => max width (Nat.log2 value + 1)) 1

/-- A circuit whose literals are `width`-bit fields. -/
structure PackedCircuit where
  maxVar : Nat
  width : Nat
  inputs : Packed
  latches : Packed
  outputs : Packed
  ands : Packed
  bad : Packed
  constraints : Packed
  justice : List Packed
  fairness : Packed
  deriving Inhabited

namespace PackedCircuit

/-- The literals that `packed` holds, `width` bits each. -/
def lits (width : Nat) (packed : Packed) : Array Lit :=
  ⟨packed.toList width id⟩

/-- The circuit that `p` stands for. -/
def decode (p : PackedCircuit) : Circuit where
  maxVar := p.maxVar
  inputs := lits p.width p.inputs
  latches := ⟨p.latches.toList (3 * p.width) fun entry =>
    ⟨field0 p.width entry, field1 p.width entry, field2 p.width entry⟩⟩
  outputs := lits p.width p.outputs
  ands := ⟨p.ands.toList (3 * p.width) fun entry =>
    ⟨field0 p.width entry, field1 p.width entry, field2 p.width entry⟩⟩
  bad := lits p.width p.bad
  constraints := lits p.width p.constraints
  justice := ⟨p.justice.map (lits p.width)⟩
  fairness := lits p.width p.fairness

/-- Every literal of a circuit. -/
def literals (c : Circuit) : Array Lit :=
  c.inputs ++ c.latches.flatMap (fun latch => #[latch.current, latch.next, latch.reset]) ++
    c.outputs ++ c.ands.flatMap (fun gate => #[gate.lhs, gate.rhs0, gate.rhs1]) ++ c.bad ++
    c.constraints ++ c.justice.flatten ++ c.fairness

/-- A packed form of `c`. Untrusted: a term is about what it decodes to. -/
def ofCircuit (c : Circuit) : PackedCircuit :=
  let width := bitWidth (literals c)
  { maxVar := c.maxVar
    width
    inputs := .encode width c.inputs
    latches := .encode (3 * width) <| c.latches.map fun latch =>
      packTriple width latch.current latch.next latch.reset
    outputs := .encode width c.outputs
    ands := .encode (3 * width) <| c.ands.map fun gate =>
      packTriple width gate.lhs gate.rhs0 gate.rhs1
    bad := .encode width c.bad
    constraints := .encode width c.constraints
    justice := c.justice.toList.map (.encode width)
    fairness := .encode width c.fairness }

end PackedCircuit

end Aiger
end MCHammer
