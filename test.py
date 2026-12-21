#!/usr/bin/env python3
"""mc-hammer's test suite. Run from the repository root.

    python3 test.py                build, demos & examples, and correctness checks
    python3 test.py ltl            run only the named check(s), e.g. the LTL suite
    python3 test.py --list

The checks cover the build, all demos and examples (`demos`), and the `aiger`, `ltl`, and `machine`
correctness suites (readers and rejected inputs, encodings, CLI, failing closed, and sharing).

Lean files run in an 8 GB, 900 s systemd scope when available, so a blow-up kills only that file.
"""

from __future__ import annotations

import argparse
import functools
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# An 8 GB scope without swap; `run`'s capped commands run in one.
SCOPE_CMD = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]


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


def expect(name: str, out: str, *messages: str) -> None:
    for message in messages:
        if message not in out:
            raise Failed(f"{name}: expected `{message}` in\n{out[-3000:]}")


def rejects(tmp: Path, name: str, body: str, *messages: str) -> None:
    """`mc_hammer` fails closed on the goals of `body`, with `messages`."""
    expect(name, run("lake", "lean", lean_file(tmp, name, body), ok=(1,)), *messages)


# Checks. Each takes (temporary directory, options).


def check_build(tmp, args):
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
    if f"Lean {lean_version}" not in Path("README.md").read_text():
        raise Failed(f"README.md does not name Lean {lean_version} of lean-toolchain")


def check_demos(tmp, args):
    """All demos and examples elaborate cleanly through `mc_hammer`."""
    files = [
        Path("AigerDemo.lean"),
        Path("SmvDemo.lean"),
        Path("MachineDemo.lean"),
        *sorted(Path("examples").glob("*/*.lean")),
    ]
    for path in files:
        lean(path, capped=True)


def check_aiger(tmp, args):
    """Lean unit tests (AIGER reader, `Aig` and CNF encoding, certificates), the `mc-hammer` CLI (accepts
    rIC3 certificates, rejects a mismatched witness, model checks a safe, an unsafe, and a not-live circuit), and no
    proof of `IsSafe` of an unsafe circuit."""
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


def check_machine(tmp, args):
    """No proof of a property that a run violates, whose error lists the run's cycles, nor of the negation
    of one that holds, nor of an LTL property that a lasso violates or that is not a formula, nor `Violates` of one
    that holds; reflection errors for a definition not unfolded and a type without bits; an integer without a
    bound, with a bound that a step leaves, in the input without an assumption or with one that does not bound it, a
    bound of a name that is not a number, a box `within` that a step leaves; `x % 0 = x`, as Lean has it. A proof
    over a structure of 128 `Nat` counters (appended `BitVec.ofNat`, instance search, the compiler's depth), and
    of a named step copying one `Nat` field to another (`valid` unfolded in its instances)."""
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


def check_ltl(tmp, args):
    """Lean unit tests (the SMV reader, rejected inputs including CTL, the packed form), the `mc-hammer` CLI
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
    expect("gf", out, "constrainFairness")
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
    expect("mc-hammer", run("lake", "exe", "mc-hammer", tmp / "counter.smv", ok=(2,)), unbounded)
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
    expect("composed", out, "keeps constraints on names that neither program assigns", "INVAR !r1 (env)")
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
        expect(f"{a}.compose {b}", out, message)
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


CHECKS = {
    "build": check_build,
    "demos": check_demos,
    "aiger": check_aiger,
    "ltl": check_ltl,
    "machine": check_machine,
}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("checks", nargs="*", help="checks to run (default: all)")
    parser.add_argument("--list", action="store_true", help="list the checks")
    args = parser.parse_args()
    if args.list:
        for name, check in CHECKS.items():
            print(f"{name:8} {' '.join((check.__doc__ or '').split())}")
        return 0
    checks = args.checks
    unknown = [c for c in checks if c not in CHECKS]
    if unknown:
        parser.error(f"unknown checks: {', '.join(unknown)}")
    selected = checks or list(CHECKS)
    failures = []
    for name in selected:
        started = time.monotonic()
        print(f"{name} ...", flush=True)
        try:
            with tempfile.TemporaryDirectory() as tmp:
                CHECKS[name](Path(tmp), args)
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
