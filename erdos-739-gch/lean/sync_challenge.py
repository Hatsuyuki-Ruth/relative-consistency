#!/usr/bin/env python3
"""Regenerate the standalone Challenge from the definitions and theorem signature."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CHALLENGE = ROOT / "Challenge.lean"


def render() -> str:
    definitions = (ROOT / "PalomarStatement.lean").read_text(encoding="utf-8")
    solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    end = "\nend Erdos739.Palomar\n"
    target = "\ntheorem relativeConsistency :\n"
    if not definitions.endswith(end) or solution.count(target) != 1:
        raise ValueError("Expected the Palomar namespace and one relativeConsistency theorem")
    before, after = solution.split(target)
    doc = before[before.rindex("/-- "):]
    signature, proof = after.split(" :=\n", 1)
    if not doc.endswith("-/") or not proof.endswith(end):
        raise ValueError("Expected a documented theorem at the end of Solution.lean")
    return (
        definitions[:-len(end)] + "\n\n" + doc + target + signature
        + " := by\n  sorry\n" + end
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if Challenge.lean is stale")
    args = parser.parse_args()
    expected = render().encode("utf-8")
    if args.check:
        if not CHALLENGE.is_file() or CHALLENGE.read_bytes() != expected:
            raise SystemExit("Challenge.lean is stale. Run python3 sync_challenge.py")
        print("Challenge.lean matches the definitions and theorem signature.")
    else:
        CHALLENGE.write_bytes(expected)


if __name__ == "__main__":
    main()
