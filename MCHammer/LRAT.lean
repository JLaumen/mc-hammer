module

public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section

/-!
# LRAT checking

`verifyCert` checks a certificate against a CNF with the verified LRAT checker of `bv_decide`
(`Std.Tactic.BVDecide.LRAT.check`), and `verifyCert_spec` makes its acceptance a proof that the
CNF is unsatisfiable. The certificate format (`encode`, `decode`) and the reader of CaDiCaL's
binary LRAT (`loadProof`) are untrusted: whatever they produce must pass the checker.
-/

namespace MCHammer
namespace LRAT

open Std
open Std.Tactic.BVDecide

abbrev Proof := Array LRAT.IntAction
abbrev Certificate := String
abbrev CNF := Sat.CNF Nat

/-!
## Certificates

A certificate is an LRAT proof serialized in a compact format of bytes below `0x80`, so that it
is valid UTF-8 and can be a `String` literal in a proof term; it replaces LRAT text because it is
several times faster to write and read. A number is written in groups of six bits, least
significant first, and bit `0x40` of a byte marks that another group follows; an integer is first
mapped to a natural number by zigzag encoding. Each action is a tag byte followed by its fields,
every array preceded by its length.
-/

namespace Codec

def pushNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 64 then out.push n.toUInt8
  else pushNat (out.push ((n % 64).toUInt8 ||| 0x40)) (n / 64)
termination_by n
decreasing_by omega

@[inline] def pushInt (out : ByteArray) (i : Int) : ByteArray :=
  pushNat out (if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1)

@[inline] def pushNats (out : ByteArray) (values : Array Nat) : ByteArray :=
  values.foldl pushNat (pushNat out values.size)

@[inline] def pushInts (out : ByteArray) (values : Array Int) : ByteArray :=
  values.foldl pushInt (pushNat out values.size)

def pushAction (out : ByteArray) : LRAT.IntAction → ByteArray
  | .addEmpty id hints => pushNats (pushNat (out.push 0) id) hints
  | .addRup id clause hints => pushNats (pushInts (pushNat (out.push 1) id) clause) hints
  | .addRat id clause (pivot, polarity) rupHints ratHints =>
      let out := pushNats (pushNat (pushNat (pushInts (pushNat (out.push 2) id) clause) pivot)
        (if polarity then 1 else 0)) rupHints
      ratHints.foldl (fun out (id, hints) => pushNats (pushNat out id) hints)
        (pushNat out ratHints.size)
  | .del ids => pushNats (out.push 3) ids

/-- Read numbers from position `i` on, appending them to `out`; `value` and `shift` hold a partially
read number. Numbers are accumulated in 64 bits; a longer one decodes to some other number, which
the checker treats like any other proof content. -/
def numbersFrom (bytes : ByteArray) (i : Nat) (value shift : UInt64) (out : Array Nat) :
    Option (Array Nat) :=
  if h : i < bytes.size then
    let byte := bytes[i]
    let value := value ||| ((byte &&& 0x3f).toUInt64 <<< shift)
    if byte &&& 0x40 == 0 then numbersFrom bytes (i + 1) 0 0 (out.push value.toNat)
    else numbersFrom bytes (i + 1) value (shift + 6) out
  else if shift == 0 then some out else none
termination_by bytes.size - i

/-- The numbers of a certificate, in order; `none` if the last one is cut off. -/
def numbers (bytes : ByteArray) : Option (Array Nat) :=
  numbersFrom bytes 0 0 0 (Array.mkEmpty (bytes.size / 2))

@[inline] def unzigzag (n : Nat) : Int :=
  if n % 2 == 0 then Int.ofNat (n / 2) else -Int.ofNat ((n + 1) / 2)

/-- The length-prefixed array at `i`, and the position after it. -/
@[inline] def slice (nums : Array Nat) (i : Nat) : Option (Array Nat × Nat) := do
  let size ← nums[i]?
  let stop := i + 1 + size
  if stop ≤ nums.size then some (nums.extract (i + 1) stop, stop) else none

/-- The action at `i`, and the position after it. -/
def action (nums : Array Nat) (i : Nat) : Option (LRAT.IntAction × Nat) := do
  match ← nums[i]? with
  | 0 =>
      let id ← nums[i + 1]?
      let (hints, i) ← slice nums (i + 2)
      some (.addEmpty id hints, i)
  | 1 =>
      let id ← nums[i + 1]?
      let (clause, i) ← slice nums (i + 2)
      let (hints, i) ← slice nums i
      some (.addRup id (clause.map unzigzag) hints, i)
  | 2 =>
      let id ← nums[i + 1]?
      let (clause, i) ← slice nums (i + 2)
      let pivot ← nums[i]?
      let polarity ← nums[i + 1]?
      let (rupHints, i) ← slice nums (i + 2)
      let count ← nums[i]?
      let mut i := i + 1
      let mut ratHints := Array.mkEmpty count
      for _ in [0:count] do
        let id ← nums[i]?
        let (hints, next) ← slice nums (i + 1)
        ratHints := ratHints.push (id, hints)
        i := next
      some (.addRat id (clause.map unzigzag) (pivot, polarity == 1) rupHints ratHints, i)
  | 3 =>
      let (ids, i) ← slice nums (i + 1)
      some (.del ids, i)
  | _ => none

end Codec

/-- Serialize a proof as a certificate. -/
def encode (proof : Proof) : Certificate :=
  let bytes := proof.foldl Codec.pushAction ByteArray.empty
  String.fromUTF8? bytes |>.getD ""

/-- Read a certificate back, if it is well formed. -/
def decode (cert : Certificate) : Option Proof := do
  let nums ← Codec.numbers cert.toUTF8
  let mut proof : Proof := #[]
  let mut i := 0
  -- Every action consumes at least one number.
  for _ in [0:nums.size] do
    if nums.size ≤ i then break
    let (action, next) ← Codec.action nums i
    proof := proof.push action
    i := next
  if i == nums.size then some proof else none

/-- `cnf` contains the empty clause (it needs no proof, and CaDiCaL writes none for it), or the
verified LRAT checker accepts the proof that `cert` encodes. A certificate is a string, so that a
large proof is not a deeply nested term. -/
def verifyCert (cnf : CNF) (cert : Certificate) : Bool :=
  cnf.clauses.contains .empty ||
    match decode cert with
    | some proof => LRAT.check proof cnf
    | none => false

theorem verifyCert_spec {cnf : CNF} {cert : Certificate} (h : verifyCert cnf cert = true) :
    cnf.Unsat := by
  unfold verifyCert at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Sat.CNF.unsat_of_mem_unsat (Sat.CNF.Internal.mem_iff.mpr (by simpa using h))
      Sat.CNF.Clause.unsat_empty
  · split at h
    · exact LRAT.check_sound _ _ h
    · contradiction

namespace Binary

/-!
## Reading CaDiCaL's binary LRAT

A faster reader for the binary LRAT format than the parser combinators of
`Std.Tactic.BVDecide.LRAT.loadLRATProof`, producing the same actions; `loadProof` falls back to that
loader if it fails. The first pass reads every number into one array, with `0` for each terminator;
the second pass groups the numbers into actions.
-/

/-- Scan from position `i`. `state` is `0` before an action, `1` in a clause, `2` in hints, and `3`
in a deletion; `value` and `shift` hold a partially read number. `adds` records, per action, whether
it is an addition. -/
def scan (bytes : ByteArray) (i : Nat) (state : UInt8) (value shift : UInt64)
    (nums : Array Int) (adds : Array Bool) : Option (Array Int × Array Bool) :=
  if h : i < bytes.size then
    let byte := bytes[i]
    if state == 0 then
      if byte == 0x61 then scan bytes (i + 1) 1 0 0 nums (adds.push true)
      else if byte == 0x64 then scan bytes (i + 1) 3 0 0 nums (adds.push false)
      else none
    else
      let value := value ||| ((byte &&& 0x7f).toUInt64 <<< shift)
      if byte &&& 0x80 != 0 then scan bytes (i + 1) state value (shift + 7) nums adds
      else if value == 0 then
        scan bytes (i + 1) (if state == 1 then 2 else 0) 0 0 (nums.push 0) adds
      else
        let magnitude := Int.ofNat (value >>> 1).toNat
        let number := if value &&& 1 == 0 then magnitude else -magnitude
        scan bytes (i + 1) state 0 0 (nums.push number) adds
  else if state == 0 then some (nums, adds) else none
termination_by bytes.size - i

/-- The position of the first number at or after `i` that is `0` or, if `stopAtNegative`,
negative. -/
def stop (nums : Array Int) (i : Nat) (stopAtNegative : Bool) : Nat :=
  if h : i < nums.size then
    let n := nums[i]
    if n == 0 || (stopAtNegative && n < 0) then i else stop nums (i + 1) stopAtNegative
  else i
termination_by nums.size - i

@[inline] def ids (nums : Array Int) (start stop : Nat) : Array Nat :=
  (nums.extract start stop).map Int.natAbs

/-- The action at `i` and the position after it. -/
def action (nums : Array Int) (add : Bool) (i : Nat) :
    Option (LRAT.IntAction × Nat) := do
  if add then
    let id := (← nums[i]?).natAbs
    let clauseEnd := stop nums (i + 1) false
    let clause : Array Int := nums.extract (i + 1) clauseEnd
    let rupEnd := stop nums (clauseEnd + 1) true
    let rupHints := ids nums (clauseEnd + 1) rupEnd
    let mut j := rupEnd
    let mut ratHints := #[]
    -- Each RAT hint group starts with a negative number.
    for _ in [rupEnd:nums.size] do
      let n ← nums[j]?
      if n == 0 then break
      let groupEnd := stop nums (j + 1) true
      ratHints := ratHints.push (n.natAbs, ids nums (j + 1) groupEnd)
      j := groupEnd
    if (← nums[j]?) != 0 then none
    let pivot : Nat × Bool := match (clause[0]? : Option Int) with
      | some lit => (lit.natAbs, 0 < lit)
      | none => (0, false)
    let action : LRAT.IntAction :=
      if clause.isEmpty then .addEmpty id rupHints
      else if ratHints.isEmpty then .addRup id clause rupHints
      else .addRat id clause pivot rupHints ratHints
    some (action, j + 1)
  else
    let deleted := stop nums i false
    if (← nums[deleted]?) != 0 then none
    some (.del (ids nums i deleted), deleted + 1)

/-- Read a binary LRAT proof. -/
def read (bytes : ByteArray) : Option Proof := do
  let (nums, adds) ← scan bytes 0 0 0 0 (Array.mkEmpty (bytes.size / 2)) #[]
  let mut proof : Proof := Array.mkEmpty adds.size
  let mut i := 0
  for add in adds do
    let (action, next) ← action nums add i
    proof := proof.push action
    i := next
  if i == nums.size then some proof else none

end Binary

/-- Load an LRAT proof written by the SAT solver. -/
def loadProof (path : System.FilePath) : IO Proof := do
  let bytes ← IO.FS.readBinFile path
  match Binary.read bytes with
  | some proof => return proof
  | none => LRAT.loadLRATProof path

end LRAT
end MCHammer
