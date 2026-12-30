"""Asking the Lean decoder oracle and reporting what differs, for the fuzzers."""

from __future__ import annotations

import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

DECODER = (
    Path(__file__).resolve().parent.parent
    / ".lake"
    / "build"
    / "bin"
    / "s7-lean-decode"
)


def text_hex(text: str) -> str:
    return text.encode().hex() or "-"


def ask(lines: list[str]) -> list[str]:
    """The oracle's answer to each line."""
    answers = subprocess.run(
        [str(DECODER)],
        input="".join(f"{line}\n" for line in lines),
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    if len(answers) != len(lines):
        sys.exit(f"oracle answered {len(answers)} of {len(lines)} lines")
    return answers


def compare(cases: list[tuple[str, str]], seed: int, examples: int = 3) -> int:
    """Compare python-snap7's verdict on each request with the oracle's.

    ``cases`` are the oracle requests with python-snap7's verdict in the oracle's form,
    ``reject`` when it raises. Returns the exit status: 1 when any differs.
    """
    counts: Counter[tuple[str, str]] = Counter()
    differing: defaultdict[tuple[str, str], list[str]] = defaultdict(list)
    for (line, python), lean in zip(cases, ask([c[0] for c in cases]), strict=True):
        if lean == python:
            group = "both-reject" if lean == "reject" else "both-accept-equal"
        elif "reject" in (lean, python):
            group = "lean-rejects" if lean == "reject" else "python-rejects"
        else:
            group = "accept-different"
        key = (line.split(" ", 1)[0], group)
        counts[key] += 1
        if lean != python:
            differing[key].append(
                f"{line}\n        lean {lean}\n        python {python}"
            )
    print(f"{len(cases)} inputs, seed {seed}")
    for key, count in sorted(counts.items()):
        print(f"  {key[0]:12} {key[1]:20} {count}")
        for text in sorted(differing.get(key, []), key=len)[:examples]:
            print(f"      {text}")
    return 1 if differing else 0
