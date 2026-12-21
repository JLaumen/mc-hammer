import Lake
open Lake DSL

package «mc-hammer» where
  version := v!"4.37.1"
  extraDepTargets := #[`ric3]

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

private def ric3Version : String := "1.0.0"
/-- The commit tagged `v{ric3Version}`, which the source build fetches. -/
private def ric3Commit : String := "00de74d27920ad7a7d8c24efeb1736f7d574c41b"
private def ric3Repo : String := "https://github.com/JLaumen/rIC3-mc-hammer"

/-- The SHA256 of each prebuilt release archive, by platform. -/
private def ric3Sha256 : List (String × String) := [
  ("x86_64-linux", "05b9d0aeccca70b7d28420bb7cab4d978e6d92d2ae297418d08afe6830d4415e"),
  ("aarch64-linux", "75f8c5756ce956df8d27dde3c03c55d4c1724cbafa0784ac6f86f431efaf0808"),
  ("aarch64-macos", "5105bd5ed8ab1964b912cbded7267555082aa424d6dc587483a4a32c8e3eefd7"),
  ("x86_64-macos", "326c7b54aa9e132e53b1b5b1ab48d220bf21a69696ad4bb852c669fe5c41c395")]

/-- This host as the release archives name platforms; compilers on macOS call ARM `arm64`. -/
private def ric3Platform : String :=
  let arch := (System.Platform.target.splitOn "-").head!
  let os := if System.Platform.isOSX then "macos"
    else if System.Platform.isWindows then "windows" else "linux"
  s!"{if arch == "arm64" then "aarch64" else arch}-{os}"

/-- Run a command and return its standard output, or fail with its standard error. -/
private def exec (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed: {out.stderr.trimAscii}"
  return out.stdout

private def installBinary (src dest : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dest.parent.get!
  let tmp := dest.withExtension "tmp"
  IO.FS.writeBinFile tmp (← IO.FS.readBinFile src)
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", tmp.toString] }
  IO.FS.rename tmp dest

/-- Download the release archive for this platform, check its SHA256, and install its `ric3`. -/
private def downloadRic3 (dest : System.FilePath) (sha256 : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let stem := s!"ric3-mc-hammer-{ric3Version}-{ric3Platform}"
    let archive := (dir / s!"{stem}.tar.gz").toString
    discard <| exec "curl" #["-sSfL", "--retry", "3", "-o", archive,
      s!"{ric3Repo}/releases/download/v{ric3Version}/{stem}.tar.gz"]
    let sum ← if System.Platform.isOSX then exec "shasum" #["-a", "256", archive]
      else exec "sha256sum" #[archive]
    unless sum.startsWith sha256 do
      throw <| IO.userError s!"checksum mismatch: {sum.trimAscii}"
    discard <| exec "tar" #["-xzf", archive, "-C", dir.toString]
    -- A binary that cannot run here (such as on a glibc older than 2.34) is not installed.
    discard <| exec (dir / stem / "ric3").toString #["--version"]
    installBinary (dir / stem / "ric3") dest

/-- Fetch rIC3 at `ric3Commit` with its submodules and build it with Cargo. Every step can be
repeated, so a build after an interrupted one resumes it. Output goes to the verbose log unless a
command fails. -/
private def buildRic3FromSource (pkg : Package) (dest : System.FilePath) : LogIO Unit := do
  let srcDir := pkg.buildDir / "ric3-src"
  IO.FS.createDirAll srcDir
  for args in [#["init", "-q"], #["fetch", "-q", "--depth", "1", s!"{ric3Repo}.git", ric3Commit],
      #["checkout", "-q", "FETCH_HEAD"],
      #["submodule", "update", "-q", "--init", "--recursive", "--depth", "1"]] do
    proc (quiet := true) { cmd := "git", args, cwd := srcDir }
  proc (quiet := true)
    { cmd := "cargo", args := #["build", "--release", "--locked", "--quiet"], cwd := srcDir }
  installBinary (srcDir / "target" / "release" / "ric3") dest

/-- rIC3 (`rIC3-mc-hammer`) in `.lake/build/bin/ric3`: the pinned release's binary, or where it is
unavailable or does not run, `ric3Commit` built with Cargo. Nothing is installed when
`MC_HAMMER_RIC3` names an existing executable. -/
@[default_target] target ric3 pkg : Unit := Job.async do
  let dest := pkg.buildDir / "bin" / "ric3"
  let stamp := pkg.buildDir / "bin" / "ric3.version"
  if let some configured ← IO.getEnv "MC_HAMMER_RIC3" then
    if !configured.isEmpty && (← System.FilePath.pathExists configured) then
      return ()
  if (← dest.pathExists) && (← stamp.pathExists) then
    if (← IO.FS.readFile stamp).trimAscii.toString == ric3Version then
      return ()
  let downloaded ← (match ric3Sha256.lookup ric3Platform with
    | some sha256 => downloadRic3 dest sha256
    | none => throw <| IO.userError s!"no prebuilt binary for {System.Platform.target}").toBaseIO
  if let .error err := downloaded then
    logInfo s!"prebuilt rIC3-mc-hammer unavailable ({err}); building it from source with Cargo"
    buildRic3FromSource pkg dest
  IO.FS.writeFile stamp s!"{ric3Version}\n"
