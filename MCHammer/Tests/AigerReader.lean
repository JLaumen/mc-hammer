import MCHammer.Aiger.Printer
import MCHammer.Obligations.Input

/-! # AIGER reader tests

Certifaiger's witness metadata (`<`/`=` symbol annotations, `MAPPING`/`INTERVENTION` comment
blocks) read the same way from ASCII and binary files, the renumbering of ASCII gates into binary
order, and rejected inputs. -/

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

def run : IO Unit := do
  metadata false
  metadata true
  reencoding
  rejections
  IO.println "passed AIGER reader tests"

end MCHammer.Tests.AigerReader
