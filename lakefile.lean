import Lake
open Lake DSL

package «mc-hammer» where
  version := v!"0.1.0"

lean_lib MCHammer

@[default_target] lean_exe «mc-hammer» where
  root := `Main
  supportInterpreter := true

lean_exe tests where
  root := `MCHammer.Tests
