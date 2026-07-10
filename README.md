# mc-hammer

mc-hammer checks safety and liveness certificates of AIGER circuits in Lean 4. A Certifaiger witness becomes nine SAT obligations whose LRAT proofs Lean's LRAT checker verifies, and a proof in Lean makes their validity imply that the model is safe and live.

## Requirements

- Lean 4.37.1 (`lean-toolchain`) and Lake.
- CaDiCaL. mc-hammer looks for it in the `--solver` option, then beside the executable or in the Lean toolchain's `bin/`, then on `PATH`.
- Python 3 for `test.py`.

## Usage

```sh
lake build
lake exe mc-hammer model.aig witness.aig
```

`mc-hammer` checks the witness and proves the model safe and live (exit 0), or rejects it (exit 1). `--unsafe` checks only the nine obligations, and `--dump` writes their CNFs (`--help` lists all options). Models and witnesses are ASCII or binary AIGER; witness metadata (`<`/`=` symbol annotations, `MAPPING`/`INTERVENTION` comment blocks) is read the way Certifaiger reads it.

## Optimizations

- **Certificates**: the nine obligations share one hashed, constant-folding AND graph; the CNF encoding recognizes ITE and XOR gates and conjunction runs, keeps each root's cone of influence, uses Plaisted–Greenbaum polarity and dense numbering; the nine CNFs are solved and their proofs checked concurrently, each proof held only trimmed and serialized.

## Trust

CaDiCaL and the parsers are untrusted; acceptance rests on the specification (`MCHammer/Aiger/Semantics.lean`), the proofs of the checker, and Lean's compiler, which runs it. `ASSURANCE.md` gives the argument.

## Development

`python3 test.py` builds the library and runs the Lean unit tests (`lake exe tests aiger`: the reader and the inputs it rejects, `Aig` builders, the CNF encoding against CaDiCaL, checker input and small certificates); `--list` shows the checks.

The library is `MCHammer/`: `Aiger/` (circuits, reader, semantics), `Aig` and `Cnf` (AND graphs and their proved CNF encoding), `Obligations/` and `Checker` (the nine certificate obligations and their soundness), and `LRAT` and `Solver` (CaDiCaL and LRAT checking). `Main.lean` is the CLI, `MCHammer/Tests/` the Lean unit tests.

## License

Apache-2.0 (`LICENSE`).
