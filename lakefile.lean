import Lake
open Lake DSL

package «mc-hammer» where
  version := v!"1.1.0"

lean_lib MCHammer where
  -- `MCHammer.ModelCheck` holds the tactics; as a root it is compiled into the
  -- library's shared library, which `lake lean` and the language server load.
  roots := #[`MCHammer, `MCHammer.ModelCheck]
  precompileModules := true

@[default_target] lean_exe «mc-hammer» where
  root := `Main
  supportInterpreter := true

lean_exe tests where
  root := `MCHammer.Tests

/-- rIC3 (`rIC3/target/release/ric3`), built by Cargo from the submodule `rIC3`, which is fetched
first if missing. -/
@[default_target] target ric3 pkg : Unit := Job.async do
  let dir := pkg.dir / "rIC3"
  unless ← (dir / "Cargo.toml").pathExists do
    proc { cmd := "git", args := #["submodule", "update", "--init", "--recursive", "rIC3"]
           cwd := pkg.dir }
  proc { cmd := "cargo", args := #["build", "--release", "--locked", "--quiet"], cwd := dir }
