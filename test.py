#!/usr/bin/env python3
"""All of mc-hammer's checks behind one entry point. Run from the repository root.

    python3 test.py                          easy: build and the demos and examples through `mc_hammer`
    python3 test.py --level correctness      build and the suites' correctness checks
    python3 test.py ltl                      only the named checks, here the LTL suite
    python3 test.py --list
    python3 test.py profile ltl --repeat 3 --csv p.csv   per file: time (rIC3's and mc-hammer's own), CPU, peak
                                       memory, phases, sizes, checker timings; the suites named beside it
    python3 test.py --compare base.csv variant.csv        the tables of two runs

Each suite, `aiger`, `ltl`, and `machine`, has two levels. Easy runs the suite's demo and examples through
`mc_hammer`. Correctness tests what they do not reach (the readers and rejected inputs, the encoding, the CLI, failing
closed, sharing). `profile` runs only when named.

Lean files run in an 8 GB, 900 s systemd scope, so a blow-up kills only that file.
"""

from __future__ import annotations

import argparse
import csv
import functools
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

# The suites: easy runs each suite's demo and examples.
DEMOS = {
    suite: [demo, *sorted(str(p) for p in Path("examples", examples).glob("*.lean"))]
    for suite, demo, examples in [
        ("aiger", "AigerDemo.lean", "aiger"),
        ("ltl", "SmvDemo.lean", "smv"),
        ("machine", "MachineDemo.lean", "machine"),
    ]
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# An 8 GB scope without swap; `run`'s capped commands and `scoped` run in one.
SCOPE_CMD = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]
TESTS = ".lake/build/bin/tests"


class Failed(Exception):
    pass


@functools.cache
def scopes() -> bool:
    """`systemd-run --user` starts scopes here (not where there is no user session, as on CI runners)."""
    return (
        bool(shutil.which("systemd-run"))
        and subprocess.run(SCOPE_CMD + ["true"], capture_output=True, check=False).returncode == 0
    )


def run(*cmd: str | Path, capped: bool = False, ok: tuple[int, ...] = (0,)) -> str:
    """Run a command and return its output; fail unless its exit status is in `ok`."""
    cmd = [str(c) for c in cmd]
    if capped and scopes():
        cmd = SCOPE_CMD + ["timeout", "900"] + cmd
    result = subprocess.run(cmd, capture_output=True, text=True, check=False)
    out = result.stdout + result.stderr
    if result.returncode not in ok:
        raise Failed(f"`{' '.join(cmd)}` exited with {result.returncode}:\n{out[-2000:]}")
    return out


def lean(path: Path, capped: bool = False) -> str:
    """Elaborate a Lean file; every theorem it prints axioms for must use only trusted ones, and every `mc_hammer`
    call runs rIC3 at most once per program it proves (a composition proves two), and once more for the circuit
    without `safety` when a trace does not continue to a fair path."""
    out = run("lake", "lean", path, capped=capped)
    if "sorry" in out:
        raise Failed(f"{path} uses sorry")
    for axioms in re.findall(r"depends on axioms: \[([^\]]*)\]", out):
        for axiom in re.split(r"[,\s]+", axioms.strip()):
            if axiom not in ALLOWED_AXIOMS and "._native.mc_hammer.ax" not in axiom:
                raise Failed(f"{path}: unexpected axiom {axiom}")
    # The `rIC3` timing lines of one call: one run per program, or per circuit goal.
    for call in out.split("mc_hammer total:")[:-1]:
        programs = len(re.findall(r"^mc_hammer load program: ", call, re.MULTILINE))
        again = len(re.findall(r"^mc_hammer translate program without safety: ", call, re.MULTILINE))
        if len(re.findall(r"^mc_hammer rIC3: ", call, re.MULTILINE)) > max(1, programs) + again:
            raise Failed(f"{path}: an mc_hammer call ran rIC3 more than once")
    return out


def lean_file(dir: Path, name: str, body: str) -> Path:
    path = dir / f"{name}.lean"
    axioms = "".join(f"#print axioms MCHammer.{t}\n" for t in re.findall(r"theorem (\w+)", body))
    path.write_text(f"import MCHammer.ModelCheck\nopen MCHammer\nnamespace MCHammer\n{body}\nend MCHammer\n" + axioms)
    return path


def run_suite(suite: str) -> None:
    for demo in DEMOS[suite]:
        started = time.monotonic()
        lean(Path(demo), capped=True)
        print(f"  {Path(demo).stem}: {time.monotonic() - started:.1f} s", flush=True)


def rejects(tmp: Path, name: str, body: str, *messages: str) -> None:
    """`mc_hammer` fails closed on the goals of `body`, with `messages`."""
    out = run("lake", "lean", lean_file(tmp, name, body), ok=(1,))
    for message in messages:
        if message not in out:
            raise Failed(f"{name}: expected `{message}` in\n{out[-2000:]}")


# Checks. Each takes (level, temporary directory, options).


def check_build(level, tmp, args):
    """Library, executables, and rIC3 build without warnings; `mc-hammer --version` prints lakefile.lean's version,
    and README.md names lean-toolchain's Lean."""
    out = run("lake", "build", "MCHammer", "MCHammer.ModelCheck", "mc-hammer", "tests", "ric3")
    if "warning:" in out:
        raise Failed("build warnings:\n" + out[-2000:])
    version = re.search(r'version := v!"([^"]+)"', Path("lakefile.lean").read_text())[1]
    printed = run("lake", "exe", "mc-hammer", "--version").strip().splitlines()[-1]
    if printed != f"mc-hammer {version}":
        raise Failed(f"`mc-hammer --version` prints `{printed}`, lakefile.lean has version {version}")
    lean_version = Path("lean-toolchain").read_text().strip().split(":v")[-1]
    if f"Lean {lean_version} (`lean-toolchain`)" not in Path("README.md").read_text():
        raise Failed(f"README.md does not name Lean {lean_version} of lean-toolchain")


def check_aiger(level, tmp, args):
    """AigerDemo.lean and examples/aiger/. Correctness: Lean unit tests (AIGER reader, `Aig` and CNF encoding, certificates), the `mc-hammer` CLI (accepts
    rIC3 certificates, rejects a mismatched witness, model checks a safe, an unsafe, and a not-live circuit), and no
    proof of `IsSafe` of an unsafe circuit."""
    if level != "correctness":
        return run_suite("aiger")
    run("lake", "exe", "tests", "aiger")
    run("lake", "exe", "tests", "sizes", "--dump", tmp, "examples/aiger/arbiter.aag", "examples/aiger/philosophers.aag")
    both, safety = tmp / "arbiter", tmp / "philosophers"  # `general`, `portfolio`
    for pair in [both, safety]:
        run("lake", "exe", "mc-hammer", f"{pair}.model.aag", f"{pair}.witness.aag")
    run("lake", "exe", "mc-hammer", "--unsafe", f"{safety}.model.aag", f"{safety}.witness.aag")
    run("lake", "exe", "mc-hammer", f"{safety}.model.aag", f"{both}.witness.aag", ok=(1,))
    for path, code in [("arbiter", 0), ("arbiter_unsafe", 10), ("philosophers_naive", 10)]:
        run("lake", "exe", "mc-hammer", f"examples/aiger/{path}.aag", ok=(code,))
    rejects(
        tmp,
        "unsafe",
        'def c : Aiger.Circuit := by load_aiger "examples/aiger/arbiter_unsafe.aag"\n'
        "theorem safe : c.IsSafe := by mc_hammer",
        "rIC3 found a counterexample to safety property",
    )


def check_machine(level, tmp, args):
    """MachineDemo.lean and examples/machine/. Correctness: no proof of a property that a run violates, whose error lists the run's cycles, nor of the negation
    of one that holds, nor of an LTL property that a lasso violates or that is not a formula, nor `Violates` of one
    that holds; reflection errors for a definition not unfolded and a type without bits; an integer without a
    bound, with a bound that a step leaves, in the input without an assumption or with one that does not bound it, a
    bound of a name that is not a number, a box `within` that a step leaves; `x % 0 = x`, as Lean has it. A proof
    over a structure of 128 `Nat` counters (appended `BitVec.ofNat`, instance search, the compiler's depth), and
    of a named step copying one `Nat` field to another (`valid` unfolded in its instances)."""
    if level != "correctness":
        return run_suite("machine")
    defs = (
        "def count : Machine (BitVec 3) Bool := ⟨0, fun s up => if up then s + 1 else s⟩\n"
        "structure Wide where\n  n : List Bool\n"
        "def wrap : Machine Int Bool := ⟨0, fun s up => if up then (if s < 5 then s + 1 else 0) else s⟩\n"
    )
    n = 128
    each = lambda form, sep=", ": sep.join(form.format(k=k) for k in range(n))
    lean(
        lean_file(
            tmp,
            "machine-counters",
            "structure Counters where\n"
            + each("  x{k} : Nat\n", "")
            + f"def counters : Machine Counters (BitVec {n}) :=\n"
            + "  ⟨{ "
            + each("x{k} := 0")
            + " }, fun s e => { "
            + each("x{k} := if e.getLsbD {k} then (if s.x{k} < 9 then s.x{k} + 1 else 0) else s.x{k}")
            + " }⟩\ntheorem counted : counters.Always fun s _ => "
            + each("s.x{k} ≤ 9", " ∧ ")
            + " := by\n  mc_hammer bounds ["
            + each('("x{k}", 0, 9)')
            + "]\n"
            "structure Pair where\n  x : Nat\n  y : Nat\n"
            "def step (s : Pair) (e : Bool) : Pair := { x := if e then 1 else 0, y := s.x }\n"
            "def shift : Machine Pair Bool := ⟨⟨0, 0⟩, step⟩\n"
            "theorem shifted : shift.Always fun s _ => s.y ≤ 1 := by\n"
            '  mc_hammer bounds [("x", 0, 1), ("y", 0, 1)]',
        )
    )
    rejects(
        tmp,
        "machine-violated",
        defs + "theorem small : count.Always fun s _ => s < 5 := by mc_hammer",
        "rIC3 found a run that violates the property",
        "cycle 5: state 0x5#3",
    )
    rejects(
        tmp,
        "machine-holds",
        defs + "theorem big : ¬ count.Always fun s _ => s ≤ 7 := by mc_hammer",
        "rIC3 reports that the property holds, so `¬ m.Always G` cannot be proved",
    )
    rejects(
        tmp,
        "machine-lasso",
        defs + "open Machine.Ltl in\n"
        "theorem back : count.Satisfies (always (eventually (atom fun s _ => s = 0))) := "
        "by mc_hammer",
        "The property fails on the run that, after the last cycle, repeats the cycles",
    )
    rejects(
        tmp,
        "machine-satisfied",
        defs + "open Machine.Ltl in\n"
        "theorem stays : count.Violates (always (eventually (atom fun s _ => s ≤ 7))) := by mc_hammer",
        "rIC3 reports that the property holds, so `¬ m.Satisfies φ` cannot be proved",
    )
    rejects(
        tmp,
        "machine-formula",
        defs + "theorem any (φ : Machine.Ltl (BitVec 3) Bool) : count.Satisfies φ := by mc_hammer",
        "does not unfold to a `Machine.Ltl` formula",
    )
    rejects(
        tmp,
        "machine-unfold",
        defs + "def limit : BitVec 3 := 7\ntheorem small : count.Always fun s _ => s ≤ limit := by mc_hammer",
        "it reads the definitions [MCHammer.limit]",
    )
    rejects(
        tmp,
        "machine-type",
        defs + "def wide : Machine Wide Unit := ⟨⟨[]⟩, fun s _ => s⟩\n"
        "theorem ok : wide.Always fun s _ => s.n = s.n := by mc_hammer",
        "is not bit-representable",
    )
    small = "theorem small : wrap.Always fun s _ => s ≤ 5 := by mc_hammer"
    rejects(tmp, "machine-unbounded", defs + small, "the `Int` state has no bound")
    rejects(
        tmp,
        "machine-bound",
        defs + small + ' bounds [("", 0, 4)]',
        "or the next state leaves the bounds of `mc_hammer bounds`",
        "cycle 4: state 4",
    )
    rejects(
        tmp,
        "machine-bound-name",
        defs + small + ' bounds [("", 0, 5), ("x", 0, 1)]',
        "`x` is not an `Int` or `Nat` of the state",
    )
    rejects(
        tmp,
        "machine-within",
        defs + small + ' bounds [("", 0, 8)] within [("", 0, 4)]',
        "or its box `within`",
        "cycle 4: state 4",
    )
    rejects(
        tmp,
        "machine-mod-zero",
        defs + "def rem : Machine Int (BitVec 3) := ⟨0, fun s x => x.toInt % s⟩\n"
        'theorem ok : rem.Always fun s _ => 0 ≤ s := by mc_hammer bounds [("", -4, 4)]',
        "state -4",
    )
    sum_def = "def sum : Machine Bool Int := ⟨false, fun _ n => n > 0⟩\n"
    rejects(
        tmp,
        "machine-int-input",
        defs + sum_def + 'theorem ok : sum.Always fun _ _ => True := by mc_hammer bounds [("input", 0, 3)]',
        "a number in the input needs an assumption",
    )
    rejects(
        tmp,
        "machine-input-bound",
        defs + sum_def + "theorem ok : sum.AlwaysUnder (fun _ n => n < 9) "
        'fun _ _ => True := by mc_hammer bounds [("input", 0, 3)]',
        "neither `omega` nor `grind` proves",
    )


def check_ltl(level, tmp, args):
    """SmvDemo.lean and examples/smv/. Correctness: Lean unit tests (the SMV reader, rejected inputs including CTL, the packed form), the `mc-hammer` CLI
    on an incorrect program (also each specification alone, `--each`) and on a lasso through `X`, `G a → G b` refuted
    by a trace continued to a lasso (CLI, no `Correct` but the lasso shown) and proved after a trace to a deadlock
    (CLI, `Correct`, no `Incorrect`), a violated invariant of a program written in place (`smv { … }`, braces in
    comments skipped) and a rejected block, no proof of `Correct` of a program that violates an LTL specification,
    `Correct` from every specification proved apart (without rIC3) and from a specification and a fact of each
    constraint section proved in Lean, `FAIRNESS` from a satisfied `G F c`, no `smv_valid` of an LTL specification,
    an unbounded `integer` rejected (CLI, `mc_hammer`) and its rejected bounds, a counterexample through inferred
    bounds, an `integer` input that its guards do not bound, compositions (a warning of an environment assumption,
    and none with an assumption that the component does not meet, an assumption in TRANS, a name assigned by both, a
    component assuming of its context, or a shared name of another type), and the depth-40 DEFINE chain, exponential
    without sharing."""
    if level != "correctness":
        return run_suite("ltl")
    run("lake", "exe", "tests", "ltl")
    run("lake", "exe", "mc-hammer", "examples/smv/mutex_starve.smv", ok=(10,))
    # `--each`: every specification checked alone and reported, past the violated ones.
    out = run("lake", "exe", "mc-hammer", "--each", "examples/smv/mutex_starve.smv", ok=(10,))
    if (out.count(" holds\n"), out.count(" is violated\n")) != (2, 2):
        raise Failed(f"`mc-hammer --each` did not report 2 holding and 2 violated specifications:\n{out[-2000:]}")
    # `G a → G b` as an invariant: a trace to `¬ b` continues to a lasso (`guard`); one that ends in a deadlock
    # (`stuck`) leaves the decision to the circuit without `safety`.
    guard = (
        "MODULE main\n  VAR x : 0..3; a : boolean;\n"
        "  ASSIGN init(x) := 0; next(x) := case x < 3 : x + 1; TRUE : x; esac;\n"
        "  LTLSPEC NAME bounded := G a -> G x < 2\n"
    )
    stuck = (
        "MODULE main\n  VAR x : 0..2;\n  INIT x = 0\n"
        "  TRANS x = 0 & next(x) in {0, 1} | x = 2 & next(x) = 2\n  LTLSPEC NAME never := G x != 1\n"
    )
    # A lasso of period 2 through `X`: the tableau's guesses read back for it are those of the canonical run.
    alternate = (
        "MODULE main\n  VAR b : boolean;\n  ASSIGN init(b) := FALSE; next(b) := !b;\n"
        "  LTLSPEC NAME steady := G (b -> X b)\n"
    )
    for name, text, code in (("guard", guard, 10), ("stuck", stuck, 0), ("alternate", alternate, 10)):
        (tmp / f"{name}.smv").write_text(text)
        run("lake", "exe", "mc-hammer", str(tmp / f"{name}.smv"), ok=(code,))
    lean(
        lean_file(
            tmp,
            "unstuck",
            f"def stuck : Smv.Program := smv {{\n{stuck}}}\ntheorem unstuck : stuck.Correct := by mc_hammer",
        )
    )
    rejects(
        tmp,
        "stuck",
        f"def stuck : Smv.Program := smv {{\n{stuck}}}\ntheorem t : stuck.Incorrect := by mc_hammer",
        "satisfies its specifications",
    )
    rejects(
        tmp,
        "unguarded",
        f"def guard : Smv.Program := smv {{\n{guard}}}\ntheorem t : guard.Correct := by mc_hammer",
        "-- Loop starts here",
    )
    # Written in place: braces nest, and those in comments are skipped.
    lean(
        lean_file(
            tmp,
            "flip",
            "def flip : Smv.Program := smv {\n  MODULE main -- }\n  VAR x : boolean; /-- } --/\n"
            "  ASSIGN init(x) := {FALSE}; next(x) := !x;\n  INVARSPEC NAME stays := !x\n}\n"
            'theorem flipViolates : flip.Violates (flip.spec "stays") := by mc_hammer',
        )
    )
    rejects(tmp, "block", "def p : Smv.Program := smv { MODULE main VAR x : }", "expected a type")
    rejects(
        tmp,
        "starve",
        'def p : Smv.Program := by load_smv "examples/smv/mutex_starve.smv"\ntheorem holds : p.Correct := by mc_hammer',
        "cannot be proved; use `p.Violates",
    )
    # A satisfied specification `G F c` becomes `FAIRNESS c`; with every specification proved apart, rIC3 does not run
    # again.
    ticking = (
        "def p : Smv.Program := smv {\n  MODULE main\n  VAR t : boolean; r : boolean;\n"
        "  ASSIGN init(t) := FALSE; next(t) := !t; init(r) := FALSE; next(r) := t;\n"
        "  LTLSPEC NAME ticks := G F t\n  LTLSPEC G F r\n}\n"
    )
    ticks = lambda name: f'theorem {name} : p.Correct := by\n  have h : p.Satisfies (p.spec "ticks") := by mc_hammer\n'
    out = lean(lean_file(tmp, "gf", ticking + ticks("gf") + "  mc_hammer\nset_option pp.proofs true in\n#print gf"))
    if "constrainFairness" not in out:
        raise Failed(f"gf: `G F t` not added as FAIRNESS in\n{out[-2000:]}")
    out = lean(
        lean_file(
            tmp, "each", ticking + ticks("each") + "  have h' : p.Satisfies (.ltl 1) := by mc_hammer\n  mc_hammer"
        )
    )
    if out.count("mc_hammer rIC3:") != 2:
        raise Failed(f"each: rIC3 runs once all specifications are proved apart in\n{out[-2000:]}")
    # Every kind of hypothesis at once, one of them twice.
    comm = "(Smv.Expr.bin .eq (.bin .mul (.{0} 0) (.{0} 1)) (.bin .mul (.{0} 1) (.{0} 0)))"
    by_comm = "simp [Smv.Expr.holds, Smv.Expr.eval, Smv.BinOp.eval, Int.mul_comm]"
    lean(
        lean_file(
            tmp,
            "mixed",
            "def p : Smv.Program := smv {\n  MODULE main\n"
            "  VAR a : 0..15; b : 0..15; x : 0..225; y : 0..225;\n"
            "  ASSIGN init(x) := 0; init(y) := 0; next(x) := a * b; next(y) := b * a;\n"
            "  INVARSPEC NAME comm := a * b = b * a\n  INVARSPEC x = y\n}\n"
            "theorem mixed : p.Correct := by\n"
            f'  have g : p.Satisfies (p.spec "comm") := by smv_valid; intro s _; {by_comm}\n'
            f"  have i : p.Initially {comm.format('var')} := by intro π _; {by_comm}\n"
            f"  have v : p.Invariant {comm.format('var')} := by intro π n _; {by_comm}\n"
            f"  have t : p.StepInvariant {comm.format('next')} := by intro π n _; {by_comm}\n"
            "  have f : p.InfinitelyOften (.const 1) := fun _ _ _ k => ⟨k, Nat.le_refl k, rfl⟩\n"
            "  have g' := g\n  mc_hammer",
        )
    )
    rejects(
        tmp,
        "valid",
        'def p : Smv.Program := by load_smv "examples/smv/mutex_starve.smv"\n'
        'example : p.Satisfies (p.spec "no_starvation0") := by smv_valid',
        "is not an invariant specification",
    )
    # A program with an unbounded `integer`: no circuit stores it.
    counter = (
        "MODULE main\n  VAR x : integer;\n"
        "  ASSIGN init(x) := 0; next(x) := case x < 2 : x + 1; TRUE : 0; esac;\n  INVARSPEC x <= 2\n"
    )
    (tmp / "counter.smv").write_text(counter)
    unbounded = "has the unbounded type integer"
    if unbounded not in run("lake", "exe", "mc-hammer", tmp / "counter.smv", ok=(2,)):
        raise Failed(f"mc-hammer: expected `{unbounded}` for an unbounded counter")
    counter = f"def p : Smv.Program := smv {{\n{counter}}}\n"
    rejects(tmp, "unbounded", counter + "theorem t : p.Correct := by mc_hammer", unbounded)
    # Its bounds: a name that is not an `integer`, an empty interval, a missing bound, bounds that do not cover the
    # reachable states (the counter reaches 2).
    rejects(
        tmp,
        "bounds",
        counter
        + "".join(
            f"example : p.Correct := by mc_hammer bounds {b}\n"
            for b in ('[("x", 0, 2), ("y", 0, 1)]', '[("x", 2, 0)]', "[]", '[("x", 0, 1)]')
        ),
        "`y` is not an `integer` variable",
        "the interval of `x` is empty",
        "the `integer` variable `x` has no bound",
        "does not prove that the bounds cover every reachable state",
    )
    # A counterexample of the program with inferred bounds refutes the program.
    lean(
        lean_file(
            tmp,
            "bounded",
            "def p : Smv.Program := smv {\n  MODULE main\n  VAR x : integer;\n"
            "  ASSIGN init(x) := 0; next(x) := x + 1;\n  INVARSPEC x < 3\n}\n"
            "theorem t : p.Violates (.invar 0) := by mc_hammer bounds",
        )
    )
    # An `integer` input that a step out of a state where `a` is false does not bound, given or inferred.
    rejects(
        tmp,
        "input",
        "def q : Smv.Program := smv {\n  MODULE main\n  VAR x : integer;\n"
        "  IVAR n : integer; a : boolean;\n  ASSIGN init(x) := 0; next(x) := case a : n; TRUE : x; esac;\n"
        "  TRANS a -> 0 <= n & n <= 3\n  INVARSPEC x <= 3\n}\n"
        'example : q.Correct := by mc_hammer bounds [("x", 0, 3), ("n", 0, 3)]\n'
        "example : q.Correct := by mc_hammer bounds",
        "failing for `n`",
        "`n` has no inferred bound",
    )
    # The clients and arbiter of examples/smv/compose.lean, varied: an environment assumption that stays (warned), and
    # in one file the compositions that fail closed.
    text = Path("examples/smv/compose.lean").read_text()
    clients, arbiter = (
        re.search(rf"^def {n} : Program := smv {{\n(.*?)^}}", text, re.MULTILINE | re.DOTALL)[1]
        for n in ("clients", "arbiter")
    )
    assumption = "INVAR !(g1 & g2)"
    programs = {
        "clients": clients,
        "arbiter": arbiter,
        "env": clients.replace("total : 0..7;", "total : 0..7;  r1 : boolean;").replace(
            assumption, assumption + " INVAR !r1"
        ),
        "strong": clients.replace(assumption, "INVAR !g1"),
        "stepped": clients.replace(assumption, "TRANS !next(g1) | !g2"),
        "both": clients.replace("init(n1) := 0;", "init(n1) := 0;  init(g1) := FALSE;"),
        "broken": arbiter.replace("next(g2) := r2 & (!r1 | !last2);", "next(g2) := r2;"),
        "assuming": arbiter.replace("last2 : boolean;", "last2 : boolean;  n1 : 0..7;") + "INVAR n1 < 7\n",
        "typed": "MODULE main\nVAR g1 : 0..3;\n",
    }
    for name, program in programs.items():
        (tmp / f"{name}.smv").write_text(program)
    defs = "".join(
        f'def {name} : Smv.Program := by load_smv "{(tmp / f"{name}.smv").resolve()}"\n' for name in programs
    )
    out = lean(lean_file(tmp, "composed", defs + "theorem env_ok : (env.compose arbiter).Correct := by mc_hammer"))
    if "keeps constraints on names that neither program assigns" not in out or "INVAR !r1 (env)" not in out:
        raise Failed(f"composed: no warning of the environment assumption in\n{out[-2000:]}")
    failing = [
        ("strong", "arbiter", "!g1 is violated, so `(strong.guarantee arbiter).Correct` cannot be proved"),
        ("stepped", "arbiter", "only INVAR assumptions about a component are supported"),
        ("both", "arbiter", "`g1` is assigned by both"),
        ("clients", "broken", "is violated, so `(clients.guarantee broken).Correct` cannot be proved"),
        ("clients", "assuming", "a component cannot assume anything of its context"),
        ("clients", "typed", "cannot be composed"),
    ]
    out = run(
        "lake",
        "lean",
        lean_file(
            tmp,
            "uncomposed",
            defs + "\n".join(f"example : ({a}.compose {b}).Correct := by mc_hammer" for a, b, _ in failing),
        ),
        ok=(1,),
    )
    for a, b, message in failing:
        if message not in out:
            raise Failed(f"{a}.compose {b}: expected `{message}` in\n{out[-3000:]}")
    # The DEFINE chain dᵢ := (dᵢ₋₁ & aᵢ) | (!dᵢ₋₁ & bᵢ): a tree of 2⁴⁰ nodes, exponential without sharing.
    n = 40
    lines = ["MODULE main", "VAR", "  x : boolean;"]
    lines += [f"  a{i} : boolean; b{i} : boolean;" for i in range(1, n + 1)]
    lines += ["DEFINE", "  d0 := x;"]
    lines += [f"  d{i} := (d{i - 1} & a{i}) | (!d{i - 1} & b{i});" for i in range(1, n + 1)]
    all_set = " & ".join(f"a{i} & b{i}" for i in range(1, n + 1))
    lines += ["ASSIGN", "  init(x) := FALSE;", f"  next(x) := d{n};"]
    lines += [f"INVARSPEC NAME chain := ({all_set}) -> d{n}"]
    (tmp / "chain.smv").write_text("\n".join(lines) + "\n")
    lean(
        lean_file(
            tmp,
            "chain",
            f"""
def chain : Smv.Program := by load_smv "{(tmp / "chain.smv").resolve()}"
theorem chainCorrect : chain.Correct := by mc_hammer
""",
        ),
        capped=True,
    )


def build_suite(suite: Path) -> set[str]:
    """Dump the model/witness pairs of the examples' proved circuits not yet in `suite`; their names."""
    suite.mkdir(parents=True, exist_ok=True)
    sources = [Path("examples/aiger/philosophers.aag"), Path("examples/aiger/arbiter.aag")]
    for source in sources:
        done = suite / f"{source.name.split('.')[0]}.done"
        if not done.exists():
            run("lake", "exe", "tests", "sizes", "--dump", suite, source, capped=True)
            done.touch()
    return {source.name.split(".")[0] for source in sources}


# Profiling: every file runs in its own 8 GB, 900 s scope whose cgroup gives CPU time and peak memory, of Lean and rIC3
# together.
SCOPE = r"""cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); limit=$1; shift; timeout $limit "$@"; rc=$?
cpu=$(sed -n 's/^usage_usec //p' $cg/cpu.stat); oom=$(sed -n 's/^oom_kill //p' $cg/memory.events)
echo "scope rc=$rc cpu_us=$cpu peak=$(cat $cg/memory.peak) oom=$oom" >&2
[ $rc = 124 ] && echo 1 > $cg/cgroup.kill"""
# `ric3_s` is the time of rIC3's runs and `own_s` the rest of the wall time, mc-hammer's: Lean's start-up (`startup_s`,
# the imports alone), `load_aiger`/`load_smv` (`load_s`), the goals, and the kernel's type checking (`kernel_s`, from
# Lean's profiler). With `--repeat`, the measures are medians and `wall_min_s`, `wall_max_s` show the spread. The sizes
# come from the line `mc_hammer sizes:` of each goal (the target's inputs, latches, AND gates; for a certificate the
# obligation `Aig` gates and the CNF variables, clauses, and LRAT bytes summed over the nine; for a counterexample its
# steps) and the proof term's objects, summed over a file's goals.
SIZES = ["inputs", "latches", "ands", "gates", "vars", "clauses", "lrat", "steps", "objects"]
HEAD = [
    "workload",
    "file",
    "outcome",
    "wall_s",
    "wall_min_s",
    "wall_max_s",
    "ric3_s",
    "own_s",
    "cpu_s",
    "peak_mb",
    "max_ric3",
    "ric3_procs",
    "goals",
    "runs",
    "startup_s",
    "load_s",
    "goals_s",
    "kernel_s",
] + SIZES


def ric3_processes() -> tuple[int, int]:
    """rIC3 processes now, and those whose parent is not one: its portfolio forks workers, so the second
    number is the runs at once."""
    comms = {}
    for stat in Path("/proc").glob("[0-9]*/stat"):
        try:
            text = stat.read_text()
            end = text.rindex(")")
            comms[int(stat.parent.name)] = (text[text.index("(") + 1 : end], int(text[end + 2 :].split()[1]))
        except (OSError, ValueError):
            pass
    ric3 = [(pid, ppid) for pid, (comm, ppid) in comms.items() if comm == "ric3"]
    return len(ric3), sum(comms.get(ppid, ("",))[0] != "ric3" for _, ppid in ric3)


def scoped(*cmd: str | Path, limit: int = 900) -> dict:
    """Run a command in the scope for at most `limit` seconds: outcome (ok, timeout, oom, error), wall and
    CPU seconds, peak memory of the scope in MB, the most rIC3 runs and processes seen at once, and the
    output. An out-of-memory scope is killed whole, so it reports no CPU time and the cap as its peak."""
    started = time.monotonic()
    proc = subprocess.Popen(
        SCOPE_CMD + ["bash", "-c", SCOPE, "scope", str(limit), *map(str, cmd)],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    out, seen = [], [0, 0]
    reader = threading.Thread(target=lambda: out.append(proc.stdout.read()))
    reader.start()
    while proc.poll() is None:
        procs, runs = ric3_processes()
        seen = [max(seen[0], runs), max(seen[1], procs)]
        time.sleep(0.1)
    reader.join()
    wall = time.monotonic() - started
    text = out[0]
    info = re.search(r"scope rc=(\d+) cpu_us=(\d+) peak=(\d+) oom=(\d*)", text)
    rc, cpu, peak, oom = (int(g or 0) for g in info.groups()) if info else (-9, 0, 8 * 2**30, 1)
    outcome = "ok" if rc == 0 else "timeout" if rc == 124 else "oom" if oom else "error"
    return {
        "outcome": outcome,
        "wall_s": wall,
        "cpu_s": cpu / 1e6,
        "peak_mb": peak // 2**20,
        "max_ric3": seen[0],
        "ric3_procs": seen[1],
        "out": text,
    }


def goal_phases(out: str) -> tuple[dict[str, float], int, int, float]:
    """Seconds per phase summed over the `mc_hammer` calls of a Lean output, the number of goals and of rIC3 runs,
    and the goals' total."""
    phases: dict[str, float] = {}
    for label, ms in re.findall(r"^mc_hammer (.*?): ([\d.]+) ms$", out, re.MULTILINE):
        phases[label] = phases.get(label, 0) + float(ms) / 1000
    total = phases.pop("total", 0)
    count = lambda line: len(re.findall(rf"^mc_hammer {line}: ", out, re.MULTILINE))
    return phases, count("total"), count("rIC3"), total


def goal_sizes(out: str) -> dict[str, int]:
    """The `mc_hammer sizes:` values and proof term objects of a Lean output, summed over its goals."""
    sizes = dict.fromkeys(SIZES, 0)
    for key, value in re.findall(r"(\w+)=(\d+)", "".join(re.findall(r"^mc_hammer sizes: (.*)$", out, re.MULTILINE))):
        sizes[key] += int(value)
    sizes["objects"] = sum(map(int, re.findall(r"^mc_hammer proof term: (\d+) objects", out, re.MULTILINE)))
    return sizes


def profiled(out: str, what: str) -> float:
    """Seconds the Lean profiler (`-Dprofiler=true`) reports for `what`, summed."""
    return sum(
        float(t) / (1000 if unit == "ms" else 1)
        for t, unit in re.findall(rf"^{what} took ([\d.]+)(ms|s)$", out, re.MULTILINE)
    )


def profile_lean(workload: str, path: Path, startup: float) -> dict:
    """The file's goals run concurrently, so `goals_s` and the phases are sums over goals and can exceed the
    wall time."""
    row = scoped("lake", "lean", path, "--", "-Dprofiler=true", "-Dprofiler.threshold=1")
    phases, goals, runs, goals_s = goal_phases(row["out"])
    load_s = sum(float(ms) for ms in re.findall(r"^load_(?:aiger|smv): ([\d.]+) ms$", row["out"], re.MULTILINE)) / 1000
    return row | {
        "workload": workload,
        "file": path.stem,
        "goals": goals,
        "runs": runs,
        "startup_s": startup,
        "load_s": load_s,
        "goals_s": goals_s,
        "ric3_s": phases.get("rIC3", 0),
        "kernel_s": profiled(row["out"], "type checking"),
        **goal_sizes(row["out"]),
        **{f"phase:{k}": v for k, v in phases.items()},
    }


def median_row(rows: list[dict]) -> dict:
    """The repeats of one file as one row: medians, the spread of the wall time, and the first failure."""
    row = dict(rows[0])
    for key in {k for r in rows for k in r if k not in ("out", "workload", "file", "outcome")}:
        median = statistics.median(r.get(key, 0) for r in rows)
        row[key] = round(median) if isinstance(rows[0].get(key, 0), int) else median
    walls = [r["wall_s"] for r in rows]
    row |= {
        "wall_min_s": min(walls),
        "wall_max_s": max(walls),
        "outcome": next((r["outcome"] for r in rows if r["outcome"] != "ok"), "ok"),
    }
    return row | {"own_s": row["wall_s"] - row["ric3_s"]}


def repeated(measure, repeat: int) -> dict:
    """`measure()` `repeat` times (once more only while it is ok), as one row."""
    rows = []
    while len(rows) < repeat and all(r["outcome"] == "ok" for r in rows):
        rows.append(measure())
    return median_row(rows)


def check_profile(level, tmp, args):
    """Profile the named suites' demos and examples (all by default): time (rIC3's and mc-hammer's own), CPU, peak
    memory, phases, sizes, and outcome per file, medians of `--repeat` runs (`--csv`; only when named)."""
    run("lake", "build", "MCHammer", "MCHammer.ModelCheck", "tests")
    imports = tmp / "imports.lean"
    imports.write_text("import MCHammer.ModelCheck\n")
    scoped("lake", "lean", imports)
    startup = scoped("lake", "lean", imports)["wall_s"]
    print(f"  start-up (imports only): {startup:.2f} s; times in seconds, own = wall - rIC3", flush=True)
    files = [(f"{suite}-demo", Path(f), Path(f).stem) for suite in args.suites for f in DEMOS[suite]]
    ww, fw = max(len(w) for w, *_ in files), max(len(n) for *_, n in files)
    times = ["wall_s", "ric3_s", "own_s", "load_s", "kernel_s", "cpu_s"]
    print(
        f"  {'workload':{ww}}  {'file':{fw}}  outcome    wall    rIC3     own    load  kernel     cpu  peak MB  goals",
        flush=True,
    )
    rows = []
    for workload, file, name in files:
        row = repeated(functools.partial(profile_lean, workload, file, startup), args.repeat)
        rows.append(row)
        notes = [f"wall {row['wall_min_s']:.1f}-{row['wall_max_s']:.1f}"] if args.repeat > 1 else []
        notes += [f"{row['runs']} rIC3 runs"] if row["runs"] != row["goals"] else []
        notes += [f"{row['max_ric3']} rIC3 runs at once"] if row["max_ric3"] > 1 else []
        print(
            f"  {workload:{ww}}  {name:{fw}}  {row['outcome']:7}  "
            + "  ".join(f"{row[k]:6.1f}" for k in times)
            + f"  {row['peak_mb']:7}  {row['goals']:5}"
            + (f"  ({', '.join(notes)})" if notes else ""),
            flush=True,
        )
    if "aiger" in args.suites:
        names = build_suite(args.suite)
        pairs = [m for m in sorted(args.suite.glob("*.model.aag")) if m.name.split(".")[0] in names]
        mw = max((len(m.name.removesuffix(".model.aag")) for m in pairs), default=5)
        print(
            f"  the checker alone on rIC3's certificates (`tests time`):\n"
            f"  {'model':{mw}}  outcome    wall     cpu  prepare   solve  verify  peak MB",
            flush=True,
        )
        for model in pairs:
            row = repeated(functools.partial(timing_row, model), args.repeat)
            rows.append(row)
            print(
                f"  {row['file']:{mw}}  {row['outcome']:7}  {row['wall_s']:6.1f}  {row['cpu_s']:6.1f}  "
                f"{row['phase:prepare']:7.1f}  {row['phase:solve certificates']:6.1f}  "
                f"{row['phase:verify certificates']:6.1f}  {row['peak_mb']:7}",
                flush=True,
            )
    labels = sorted({k for r in rows for k in r if k.startswith("phase:")})
    if args.csv:
        with open(args.csv, "w", newline="") as f:
            csv.writer(f).writerows(
                [HEAD + labels]
                + [
                    [f"{r.get(k, 0):.3f}" if isinstance(r.get(k, 0), float) else r.get(k, 0) for k in HEAD + labels]
                    for r in rows
                ]
            )
    done = [r for r in rows if r["workload"] != "timing"]
    total = lambda key: sum(r[key] for r in done)
    spread = f" ({total('wall_min_s'):.1f}-{total('wall_max_s'):.1f})" if args.repeat > 1 else ""
    print(
        f"  total of {len(done)} files: wall {total('wall_s'):.1f} s{spread}, rIC3 {total('ric3_s'):.1f} s, "
        f"own {total('own_s'):.1f} s, cpu {total('cpu_s'):.1f} s, "
        f"peak at most {max((r['peak_mb'] for r in done), default=0)} MB"
    )
    failed = [r["file"] for r in rows if r["outcome"] != "ok"]
    if failed:
        print(f"  not ok: {', '.join(failed)}")


def timing_row(model: Path) -> dict:
    """The checker alone on rIC3's certificate for a proved circuit (`tests time`)."""
    row = scoped(TESTS, "time", "1", model)
    lines = [l for l in row["out"].splitlines() if "," in l and not l.startswith("pair,")]
    fields = lines[-1].split(",") if lines else ["0"] * 8
    prepare, solve, verify = (float(x) / 1000 for x in fields[1:4])
    vars, clauses = map(int, fields[5:7])
    return row | {
        "workload": "timing",
        "file": model.name.removesuffix(".model.aag"),
        "goals": 1,
        "runs": 0,
        "startup_s": 0,
        "load_s": 0,
        "goals_s": 0,
        "kernel_s": 0,
        "max_ric3": 0,
        "ric3_procs": 0,
        "ric3_s": 0,
        "vars": vars,
        "clauses": clauses,
        "phase:prepare": prepare,
        "phase:solve certificates": solve,
        "phase:verify certificates": verify,
    }


def num(row: dict, key: str) -> float:
    """A column of a table row; 0 where the table has none."""
    return float(row.get(key) or 0)


def compare(paths: list[str]) -> None:
    """Per workload, a line per table and under each but the first its ratios to the first: files, failures, the time
    and CPU totals, the highest peak memory, and the summed sizes. Then the largest phase sums (over the goals of a
    file, which can overlap) and per file the ratios to the first table."""
    tables = [list(csv.DictReader(Path(p).read_text().splitlines())) for p in paths]
    tables = [{(r["workload"], r["file"]): r for r in table} for table in tables]
    names = [Path(p).name for p in paths] if len({Path(p).name for p in paths}) == len(paths) else paths
    columns = [
        ("wall s", "wall_s", sum),
        ("rIC3 s", "ric3_s", sum),
        ("own s", "own_s", sum),
        ("cpu s", "cpu_s", sum),
        ("peak MB", "peak_mb", max),
        ("ands", "ands", sum),
        ("gates", "gates", sum),
        ("clauses", "clauses", sum),
        ("lrat", "lrat", sum),
        ("steps", "steps", sum),
        ("objects", "objects", sum),
    ]
    workloads = list(dict.fromkeys(w for table in tables for w, _ in table))
    ww, tw = max(map(len, workloads + ["workload"])), max(map(len, names + ["ratio"]))
    widths = [max(len(h), 8) for h, *_ in columns]
    # Seconds with 1 digit, counts with 0, ratios with 2.
    cell = lambda v, n, digits: f"{v:>{n}.{digits}f}" if v else f"{'-':>{n}}"
    print(
        f"{'workload':{ww}}  {'table':{tw}}  files  not ok  "
        + "  ".join(f"{h:>{n}}" for (h, *_), n in zip(columns, widths))
    )
    for workload in workloads:
        base = None
        for name, table in zip(names, tables):
            rows = [r for (w, _), r in table.items() if w == workload]
            values = [agg(num(r, k) for r in rows) if rows else 0 for _, k, agg in columns]
            print(
                f"{workload:{ww}}  {name:{tw}}  {len(rows):5}  {sum(r['outcome'] != 'ok' for r in rows):6}  "
                + "  ".join(cell(v, n, int(k.endswith("_s"))) for v, n, (_, k, _) in zip(values, widths, columns))
            )
            if base is None:
                base = values
            else:
                print(
                    f"{'':{ww}}  {'ratio':{tw}}  {'':5}  {'':6}  "
                    + "  ".join(cell(v / b if b else 0, n, 2) for v, b, n in zip(values, base, widths))
                )
    print("phases of at least 0.5 s, seconds summed over each file's goals (they can overlap), per table:")
    for workload in workloads:
        sums = []
        for table in tables:
            phases: dict[str, float] = {}
            for (w, _), r in table.items():
                for k, v in r.items():
                    if w == workload and (k.startswith("phase:") or k in ("load_s", "kernel_s")):
                        label = k.removeprefix("phase:").removesuffix("_s")
                        phases[label] = phases.get(label, 0) + float(v or 0)
            sums.append(phases)
        top = sorted(
            {k for p in sums for k, v in p.items() if v >= 0.5}, key=lambda k: -max(p.get(k, 0) for p in sums)
        )[:6]
        if top:
            print(f"  {workload}: " + ", ".join(f"{k} " + " → ".join(f"{p.get(k, 0):.1f}" for p in sums) for k in top))
    measures = [("wall", "wall_s"), ("own", "own_s"), ("peak", "peak_mb"), ("ands", "ands")]
    for name, table in zip(names[1:], tables[1:]):
        lines = []
        for (w, f), r in table.items():
            base = tables[0].get((w, f))
            if base and r["outcome"] != base["outcome"]:
                lines.append(f"  {w:{ww}}  {f.removeprefix(w + '-')}: {base['outcome']} → {r['outcome']}")
            elif base and r["outcome"] == "ok" and num(base, "wall_s") >= 1:
                ratios = (cell(num(r, k) / num(base, k) if num(base, k) else 0, 5, 2) for _, k in measures)
                lines.append(
                    f"  {w:{ww}}  {num(base, 'wall_s'):6.1f}  " + "  ".join(ratios) + f"  {f.removeprefix(w + '-')}"
                )
        print(f"per file with a wall time of at least 1 s, {name} / {names[0]}:")
        print(f"  {'workload':{ww}}  wall s  " + "  ".join(f"{m:>5}" for m, _ in measures) + "  file")
        print("\n".join(lines) if lines else "  (none)")


CHECKS = {
    "build": check_build,
    "aiger": check_aiger,
    "ltl": check_ltl,
    "machine": check_machine,
    "profile": check_profile,
}
OPT_IN = {"profile"}  # only when named


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("checks", nargs="*", help="checks to run (default: all but profile)")
    parser.add_argument("--level", choices=["correctness", "easy"], default="easy")
    parser.add_argument("--list", action="store_true", help="list the checks")
    parser.add_argument(
        "--suite",
        type=Path,
        default=Path("/tmp/mc-hammer-suite"),
        help="`profile`: checker timing pairs (default: /tmp/mc-hammer-suite)",
    )
    parser.add_argument("--csv", help="write the table of `profile` to this file")
    parser.add_argument("--repeat", type=int, default=1, help="`profile`: runs per file, reported as medians")
    parser.add_argument("--compare", nargs="+", metavar="CSV", help="compare profile tables")
    args = parser.parse_args()
    if args.list:
        for name, check in CHECKS.items():
            print(f"{name:8} {' '.join((check.__doc__ or '').split())}")
        return 0
    if args.compare:
        compare(args.compare)
        return 0
    # Beside `profile`, `aiger`, `ltl`, and `machine` select the suites they run on, not checks.
    suites = [c for c in args.checks if c in DEMOS and OPT_IN & set(args.checks)]
    args.suites = suites or list(DEMOS)
    checks = [c for c in args.checks if c not in suites]
    unknown = [c for c in checks if c not in CHECKS]
    if unknown:
        parser.error(f"unknown checks: {', '.join(unknown)}")
    selected = checks or [n for n in CHECKS if n not in OPT_IN]
    failures = []
    for name in selected:
        started = time.monotonic()
        print(f"{name} ...", flush=True)
        try:
            with tempfile.TemporaryDirectory() as tmp:
                CHECKS[name](args.level, Path(tmp), args)
            print(f"{name}: ok ({time.monotonic() - started:.1f} s)", flush=True)
        except Failed as error:
            print(f"{name}: FAILED ({time.monotonic() - started:.1f} s)\n{error}", flush=True)
            failures.append(name)
            if name == "build":
                break
    print("all passed" if not failures else f"failed: {', '.join(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
