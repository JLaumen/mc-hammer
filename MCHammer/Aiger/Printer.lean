module

public import MCHammer.Aiger.Parser

@[expose] public section

/-!
# Printing AIGER files

ASCII AIGER output, for rIC3 and for dumps: `circuitToAag`. Untrusted. Shared mappings and
interventions are written as `MAPPING` and `INTERVENTION` comment blocks, which the reader
selects over symbol annotations.
-/

namespace MCHammer
namespace Aiger
namespace Printer

/-- The lines of `c`'s sections, the header without trailing zero counts. -/
def semanticLines (c : Circuit) : List String :=
  let optional := [c.bad.size, c.constraints.size, c.justice.size, c.fairness.size]
  let counts := [c.maxVar, c.inputs.size, c.latches.size, c.outputs.size, c.ands.size] ++
    (optional.reverse.dropWhile (· == 0)).reverse
  let lits (lits : Array Lit) := lits.toList.map toString
  let latches := c.latches.toList.map fun latch =>
    let base := s!"{latch.current} {latch.next}"
    if latch.reset = 0 then base else base ++ s!" {latch.reset}"
  let ands := c.ands.toList.map fun gate => s!"{gate.lhs} {gate.rhs0} {gate.rhs1}"
  [" ".intercalate ("aag" :: counts.map toString)] ++ lits c.inputs ++ latches ++
    lits c.outputs ++ lits c.bad ++ lits c.constraints ++
    c.justice.toList.map (toString ·.size) ++ c.justice.toList.flatMap lits ++
    lits c.fairness ++ ands

/-- A comment block: `keyword`, the number of rows, and the rows. -/
def block (keyword : String) : Option (Array (Lit × Lit)) → List String
  | none => []
  | some pairs => s!"{keyword} {pairs.size}" :: pairs.toList.map fun (a, b) => s!"{a} {b}"

/-- `circuit` with the given mappings, as normalized ASCII AIGER. -/
def circuitToAag (circuit : Circuit) (shared interventions : Option (Array (Lit × Lit)) := none) :
    String :=
  let comments := block "MAPPING" shared ++ block "INTERVENTION" interventions
  "\n".intercalate (semanticLines circuit ++ if comments.isEmpty then [] else "c" :: comments) ++
    "\n"

/-- The file `parsed` read, as normalized ASCII AIGER. -/
def parsedToAag (parsed : Parsed) : String :=
  circuitToAag parsed.circuit parsed.shared parsed.interventions

end Printer
end Aiger
end MCHammer
