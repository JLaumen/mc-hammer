import MCHammer.Aiger.Printer
import MCHammer.Counterexample.Replay
import MCHammer.Obligations.Input
import MCHammer.Aiger.Quote

/-! # AIGER reader tests

Certifaiger's witness metadata (`<`/`=` symbol annotations, `MAPPING`/`INTERVENTION` comment
blocks) read the same way from ASCII and binary files, the renumbering of ASCII gates into binary
order, rejected inputs, witness traces with their replay, and the packed form of the example
circuits, which decodes to the circuit and reads back from its quotation. -/

namespace MCHammer.Tests.AigerReader

open Aiger

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def fixture (binary : Bool) (symbols : String) (comments : String := "") : String :=
  (if binary then "aig 2 1 1 0 0\n2\n" else "aag 2 1 1 0 0\n2\n4 2\n") ++ symbols ++ comments

private def parse (source : String) : IO Parsed :=
  IO.ofExcept (parseBytes source.toUTF8)

private def parses (source : ByteArray) : Bool := (parseBytes source).isOk

private def metadata (binary : Bool) : IO Unit := do
  -- Certifaiger finds the first occurrence and uses from_chars<unsigned>.
  -- It accepts a decimal prefix, ignores a bad prefix, and does not rescan.
  let targets : List (String × Char × Option Nat) := [
    ("ordinary", '<', none), ("x < expression", '<', none),
    ("x = expression", '=', none), ("<", '<', none), ("=   ", '=', none),
    ("< -2", '<', none), ("= +2", '=', none), ("< 4294967296", '<', none),
    ("< 99999999999999999999999999999", '<', none),
    ("< 4294967295 trailing", '<', some 4294967295),
    ("< 0002", '<', some 2), ("< 0x10", '<', some 0),
    ("prefix = 4 < 2", '=', some 4), ("prefix = 4 < 2", '<', some 2),
    ("< 2 = 4", '<', some 2), ("< 2 = 4", '=', some 4),
    ("=4<2", '=', some 4), ("=4<2", '<', some 2),
    ("x<name<2", '<', none), ("x=name=4", '=', none),
    ("= 2 arbitrary suffix", '=', some 2)]
  for (name, operator, expected) in targets do
    let bytes := name.toUTF8
    let actual := mappingTarget bytes 0 bytes.size operator.toNat.toUInt8
    require (actual == expected) s!"symbol mapping {name}: got {actual}, expected {expected}"
  -- These names reproduce the shape of the three rejected HWMCC models.
  for name in ["!{$(in_main#0)<$(in___VERIFIER_nondet_uint#0)<h#<return>>>}[30]",
      "ordinary = text < more"] do
    let parsed ← parse (fixture binary s!"i0 {name}\nl0 {name}\n")
    require (parsed.shared.isNone && parsed.interventions.isNone)
      s!"ordinary symbol text became metadata: {name}"
  let combined ← parse (fixture binary "l0 prefix = 4 < 2 trailing text\n")
  require (combined.shared == some #[(4, 4)] && combined.interventions == some #[(4, 2)])
    "combined shared mapping and intervention lost"
  let mixed ← parse (fixture binary "i0 ordinary < expression\nl0 = 4 < 2\n")
  require (mixed.shared.map (·.size) == some 1 && mixed.interventions.map (·.size) == some 1)
    "an invalid annotation hid a valid mapping on another symbol"
  let comments ← parse (fixture binary "l0 = 4 < 2\n"
    "c\nMAPPING 1\n4 2\nINTERVENTION 1\n4 4\n")
  require (comments.shared == some #[(4, 2)] && comments.interventions == some #[(4, 4)])
    "comment precedence changed"
  let empty ← parse (fixture binary "l0 = 4 < 2\n" "c\nMAPPING 0\nINTERVENTION 0\n")
  require (empty.shared == some #[] && empty.interventions == some #[])
    "explicit empty mappings lost"
  let prefixed ← parse (fixture binary "l0 = 4 < 2\n"
    "c\nMAPPING 1 entries\n4 2 trailing text\nINTERVENTION 1x\n4 4 suffix\n")
  require (prefixed.shared == comments.shared && prefixed.interventions == comments.interventions)
    "numeric prefixes in comment mappings were rejected"
  let shadowed ← parse (fixture binary "l0 < 100\n" "c\nINTERVENTION 1\n4 2\n")
  require (shadowed.interventions == some #[(4, 2)]) "overridden symbol annotations were validated"
  for block in ["MAPPING 1\nnot-a-literal 2\n", "MAPPING 1\n", "MAPPING bogus\n",
      "MAPPING 4294967296\n", " MAPPING 0\n", "MAPPING\t0\n", "MAPPING bogus\nMAPPING 0\n"] do
    let fallback ← parse (fixture binary "l0 = 4 < 2\n" ("c\n" ++ block))
    require (fallback.shared == some #[(4, 4)])
      s!"malformed comment did not fall back atomically: {block}"
    let defaults ← parse (fixture binary "" ("c\n" ++ block))
    require defaults.shared.isNone "malformed comment suppressed default mappings"
  let first ← parse (fixture binary "" "c\nMAPPING 0\nMAPPING 1\n4 2\n")
  require (first.shared == some #[]) "a later comment replaced the first mapping"
  let independent ←
    parse (fixture binary "l0 = 4 < 2\n" "c\nMAPPING invalid\nINTERVENTION 1\n4 4\n")
  require (independent.shared == some #[(4, 4)] && independent.interventions == some #[(4, 4)])
    "an invalid comment hid the other metadata"
  for invalid in [fixture binary "l0 < 100\n", fixture binary "" "c\nMAPPING 1\n100 2\n",
      fixture binary "" "c\nINTERVENTION 1\n4 100\n"] do
    require (!parses invalid.toUTF8) "undefined mapping literals were accepted"

/-- Gates out of order and variables beyond the definitions: the circuit in binary order. -/
private def reencoding : IO Unit := do
  let shuffled ← parse "aag 5 2 0 1 3\n2\n4\n10\n10 6 8\n6 2 4\n8 3 5\nc\nMAPPING 1\n2 8\n"
  require (shuffled.circuit.ands == #[⟨6, 3, 5⟩, ⟨8, 2, 4⟩, ⟨10, 8, 6⟩] &&
      shuffled.circuit.outputs == #[10] && shuffled.circuit.maxVar == 5)
    s!"gates not reencoded: {repr shuffled.circuit.ands}"
  require (shuffled.canon 8 == 6 && shuffled.canon 7 == 9 && shuffled.canon 6 == 8 &&
      shuffled.shared == some #[(2, 8)]) "variables not renamed"
  let holes ← parse "aag 9 1 0 1 1\n2\n18\n18 2 3\n"
  require (holes.circuit.ands == #[⟨4, 2, 3⟩] && holes.circuit.outputs == #[4] &&
      holes.circuit.maxVar == 2 && holes.canon 3 == 3 && holes.canon 18 == 4 && holes.canon 5 > 5)
    "unused variables kept"
  let again ← parse (Printer.parsedToAag shuffled)
  require (again.circuit == shuffled.circuit && again.shared == shuffled.shared &&
      again.rename.isEmpty) "printed circuit is not canonical"

private def packing : IO Unit := do
  for name in ["arbiter", "arbiter_unsafe", "philosophers", "philosophers_naive"] do
    let c := (← parseFile s!"examples/aiger/{name}.aag").circuit
    let p := PackedCircuit.ofCircuit c
    require (p.decode == c) s!"{name}: the packed circuit decodes differently"
    require ((unquotePackedCircuit? (Lean.toExpr p)).map (·.decode) == some c)
      s!"{name}: no read-back"

private def rejections : IO Unit := do
  for source in ["xag 0 0 0 0 0\n", "aag 1 1 0 0\n", "aag 01 1 0 0 0\n2\n", "aag 1 1 0 0 0\n",
      "aag 1 1 0 1 0\n2\n9\n", "aag 1 2 0 0 0\n2\n", "aag 2 2 0 0 0\n2\n2\n", "aag 1 1 0 0 0\n3\n",
      "aag 3 1 0 1 2\n2\n6\n4 6 2\n6 4 2\n", "aag 3 1 0 1 1\n2\n4\n4 2 6\n",
      "aag 2 1 0 0 1\n2\n2 2 2\n", "aag 1 1 0 0 0\n2\ni1 x\n", "aag 1 1 0 0 0\n2\ni0 x\ni0 y\n",
      "aag 1 1 0 0 0\n2\ni0 x", "aag 1 1 0 0 0\n2\ni0 \x01\n", "aag 1 1 0 0 0\n2\nxyz\n",
      "aag 1 1 0 0 0\n2\ni0x\n", "aag 1 1 0 0 0 0 0 0 0 0\n2\n", "aig 2 1 0 0 0\n"] do
    require (!parses source.toUTF8) s!"accepted {repr source}"
  let gate (bytes : Array UInt8) := "aig 1 0 0 0 1\n".toUTF8 ++ ByteArray.mk bytes
  require (parses (gate #[2, 0])) "rejected a valid binary gate"
  for bytes in [#[0x81, 0, 0], #[0, 0], #[3, 0], #[2, 1], #[2], #[0x82, 0x80, 0], #[2, 0, 0]] do
    require (!parses (gate bytes)) s!"accepted binary gate {bytes}"

/-- The witness format of the AIGER 1.9 report (FMV-TR-11-2, Section 6). -/
private def traces : IO Unit := do
  let reads (source : String) (expected : Counterexample) : IO Unit :=
    match parseCounterexample source.toUTF8 with
    | .ok parsed => require (parsed == expected) s!"misread witness {repr source}"
    | .error error => throw (IO.userError s!"rejected witness {repr source}: {error}")
  reads "1\nb0j1\n0x\n10\n0x\n.\n" ⟨#[.bad 0, .justice 1], #[.zero, .unknown],
    #[#[.one, .zero], #[.zero, .unknown]]⟩
  -- No latches and no inputs; no final newline.
  reads "1\nb0\n\n\n\n.\n" ⟨#[.bad 0], #[], #[#[], #[]]⟩
  reads "1\nb0\n0\n1x\n." ⟨#[.bad 0], #[.zero], #[#[.one, .unknown]]⟩
  -- The first witness of status 1; status 0 and 2 witnesses have no trace.
  reads "0\nb1\n.\n2\nj0\n.\n1\nb0\n1\n0\n.\n1\nb1\n0\n1\n.\n" ⟨#[.bad 0], #[.one], #[#[.zero]]⟩
  -- Comments end their line; a line that holds only a comment is dropped.
  reads "c produced by a model checker\n1\nb0c bad 0\n01\nc step 0\n\n.\n"
    ⟨#[.bad 0], #[.zero, .one], #[#[]]⟩
  for source in ["", "0\nb0\n.\n", "0\nb0\n\n0\n.\n", "1\n\n\n0\n.\n", "1\nb0\n\n.\n",
      "1\nb0\n\n0\n", "1\nb0\n\n0\n.\n\n", "1\nb0\n\n0\n.\n0\n", "3\nb0\n.\n", "1\nb\n\n0\n.\n",
      "1\nf0\n\n0\n.\n", "1\nb0\n\n2\n.\n", "1\nb0\n\n1 0\n.\n"] do
    require (!(parseCounterexample source.toUTF8).isOk) s!"accepted witness {repr source}"

/-- Input `x` (variable 1) is copied into latch `l` (variable 2), reset to 0; `l` is the bad
literal and the only literal of a justice property. -/
private def copy : Circuit :=
  { maxVar := 2, inputs := #[2], latches := #[{ current := 4, next := 2, reset := 0 }],
    bad := #[4], justice := #[#[4]] }

private def witness (property : String) (vectors : List String) : IO Counterexample :=
  IO.ofExcept <| parseCounterexample <|
    ("\n".intercalate (["1", property, "0"] ++ vectors ++ [".", ""])).toUTF8

private def leaves : Counterexample.Columns → Nat
  | .leaf .. => 1
  | .node even odd => leaves even + leaves odd

private def replays : IO Unit := do
  -- Long traces of large circuits (`arbitrated_top_n3_w8_d128_e0`: 22 448 columns of 306 bits) get
  -- larger leaves, at most `maxLeaves`, so that their quoted checks compile quickly.
  let values := (Array.range 22448).map (· * 2654435761 % 2 ^ 306)
  let columns := Counterexample.Columns.ofArray 306 values
  require (leaves columns ≤ Counterexample.maxLeaves &&
      (List.range values.size).all fun i => columns.get i % 2 ^ 306 == values[i]!)
    "trie of a long trace"
  let safe (cex : Counterexample) : Bool := match Counterexample.replay copy cex with
    | .ok r => Counterexample.checkUnsafe copy r.len r.columns r.index
    | .error _ => false
  let lasso (cex : Counterexample) : Bool := match Counterexample.replayLasso copy cex with
    | .ok (r, loop) => Counterexample.checkLasso copy r.len r.columns r.index loop
    | .error _ => false
  require (safe (← witness "b0" ["1", "0"])) "rejected a counterexample to safety"
  require (!safe (← witness "b0" ["0", "0"])) "accepted a trace that stays safe"
  require (lasso (← witness "j0" ["1", "1"])) "rejected a lasso"
  -- Without a state to step back to, or with the loop outside the fairness, there is no lasso.
  require (!lasso (← witness "j0" ["0", "0"])) "accepted a trace without the justice literal"
  for (property, vectors) in [("b1", ["1"]), ("b0", ["11"]), ("j0", ["1"]), ("j1", ["1"])] do
    require (!safe (← witness property vectors) && !lasso (← witness property vectors))
      s!"replayed {property} {vectors}"
  -- The loop is the first state that the last one steps back to.
  match Counterexample.replayLasso copy (← witness "j0" ["1", "1", "1"]) with
  | .ok (_, loop) => require (loop == 1) s!"loop {loop}, expected 1"
  | .error error => throw (IO.userError error)

def run : IO Unit := do
  metadata false
  metadata true
  reencoding
  packing
  rejections
  traces
  replays
  IO.println "passed AIGER reader tests"

end MCHammer.Tests.AigerReader
