import MCHammer.Tests.AigerReader
import MCHammer.Tests.Encoding
import MCHammer.Tests.Certificates

/-!
# `lake exe tests`

`tests aiger`, the unit tests of `test.py --level correctness`: the AIGER reader, `Aig` builders,
the CNF encoding against CaDiCaL, and the checker input and the obligations of small certificates.
-/

open MCHammer.Tests

def main : List String → IO UInt32
  | ["aiger"] => do AigerReader.run; Encoding.run; Certificates.run; return 0
  | _ => do IO.eprintln "usage: tests aiger"; return 2
