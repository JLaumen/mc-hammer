import MCHammer.Tests.AigerReader
import MCHammer.Tests.Encoding
import MCHammer.Tests.Certificates
import MCHammer.Tests.Metrics

/-!
# `lake exe tests`

The Lean side of `test.py`. Run from the repository root, like `mc_hammer`.

- `tests aiger`: the unit tests of `test.py --level correctness`: the AIGER reader (with traces,
  their replay, and the packed form of circuits), `Aig` builders, the CNF encoding against
  CaDiCaL, and the checker input and the obligations of small certificates.
- `tests sizes [--dump DIR] FILE...`: generated sizes of circuits; `--dump` writes each
  SAFE part and its rIC3 witness as `DIR/name.part.model.aag` and `.witness.aag`.
- `tests time REPS PAIR.model.aag...`: median checker timings of model/witness pairs, as CSV.
-/

open MCHammer.Tests

def main : List String → IO UInt32
  | ["aiger"] => do AigerReader.run; Encoding.run; Certificates.run; return 0
  | "sizes" :: "--dump" :: dir :: paths => do Metrics.sizes (some dir) paths; return 0
  | "sizes" :: paths => do Metrics.sizes none paths; return 0
  | "time" :: reps :: pairs@(_ :: _) =>
      if let some reps := reps.toNat? then do Metrics.time reps pairs; return 0 else usage
  | _ => usage
where usage := do
  IO.eprintln "usage: tests aiger | tests sizes [--dump DIR] FILE... | \
    tests time REPS PAIR.model.aag..."
  return 2
