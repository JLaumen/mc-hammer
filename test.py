#!/usr/bin/env python3
"""All of mc-hammer's checks behind one entry point. Run from the repository root.

    python3 test.py          build, then the Lean unit tests
    python3 test.py aiger    only the named checks
    python3 test.py --list
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import time
from pathlib import Path


class Failed(Exception):
    pass


def run(*cmd: str | Path) -> str:
    """Run a command and return its output; fail unless it exits with 0."""
    cmd = [str(c) for c in cmd]
    result = subprocess.run(cmd, capture_output=True, text=True)
    out = result.stdout + result.stderr
    if result.returncode != 0:
        raise Failed(f"`{' '.join(cmd)}` exited with {result.returncode}:\n{out[-2000:]}")
    return out


def check_build():
    """Library and executables build without warnings."""
    out = run("lake", "build", "MCHammer", "mc-hammer", "tests")
    if "warning:" in out:
        raise Failed("build warnings:\n" + out[-2000:])


def check_aiger():
    """Lean unit tests: AIGER reader, `Aig` and CNF encoding, certificates."""
    run("lake", "exe", "tests", "aiger")


CHECKS = {"build": check_build, "aiger": check_aiger}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("checks", nargs="*", help="checks to run (default: all)")
    parser.add_argument("--list", action="store_true", help="list the checks")
    args = parser.parse_args()
    if args.list:
        for name, check in CHECKS.items():
            print(f"{name:8} {check.__doc__}")
        return 0
    unknown = [c for c in args.checks if c not in CHECKS]
    if unknown:
        parser.error(f"unknown checks: {', '.join(unknown)}")
    failures = []
    for name in args.checks or list(CHECKS):
        started = time.monotonic()
        print(f"{name} ...", flush=True)
        try:
            CHECKS[name]()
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
