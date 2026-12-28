#!/usr/bin/env python3
"""
RANKRING unified CLI (`rankring`).
License: Apache-2.0 · Zero runtime dependencies (Python 3.9+ stdlib).

Subcommands:
  rankring verify   <target.json> <witness.json> [--json]
  rankring residual <target.json> <witness.json> [--json]
  rankring submit   <witness.json> [--handle NAME] [--solver NAME] [--summary TEXT]
  rankring brief    --target <id> [--json]
  rankring fight    --target <id> --wasm <file.wasm> [--time-sec N]
  rankring evolve   --fighter-c <file.c> --target <id> [--json]
  rankring version
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

from . import __version__

ARENA_DIR = Path(__file__).resolve().parent

COMMANDS = {
    "verify": ARENA_DIR / "verify_exact.py",
    "residual": ARENA_DIR / "residual.py",
    "submit": ARENA_DIR / "submit.py",
    "brief": ARENA_DIR / "bounty_brief.py",
    "fight": ARENA_DIR / "run_arena.py",
    "evolve": ARENA_DIR / "evolve_step.py",
}


def main(argv: list[str] | None = None) -> None:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in {"-h", "--help", "help"}:
        print(
            f"RANKRING CLI v{__version__} — https://rankring.fun | https://rankring.org\n\n"
            "Usage:\n"
            "  rankring verify   <target.json> <witness.json> [--json]\n"
            "  rankring residual <target.json> <witness.json> [--json]\n"
            "  rankring submit   <witness.json> [--handle NAME] [--solver NAME]\n"
            "  rankring brief    --target <id> [--json]\n"
            "  rankring fight    --target <id> --wasm <file.wasm> [--time-sec 5]\n"
            "  rankring evolve   --fighter-c <file.c> --target <id> [--json]\n"
            "  rankring version\n"
        )
        sys.exit(0)

    cmd = args[0]
    rest = args[1:]
    if cmd in {"version", "--version", "-V"}:
        print(f"rankring {__version__}")
        sys.exit(0)

    script = COMMANDS.get(cmd)
    if script is None:
        print(f"Unknown rankring subcommand: {cmd!r}. Run `rankring --help`.", file=sys.stderr)
        sys.exit(2)

    proc = subprocess.run([sys.executable, str(script), *rest])
    sys.exit(proc.returncode)


if __name__ == "__main__":
    main()
