#!/usr/bin/env python3
"""Check source texts, the list of theorems and links to the statements and proofs."""

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def blocks(text):
    """Match the direct proof applications and the explicit tactic blocks."""
    result = []
    for m in re.finditer(r"(?ms)^theorem (\S+) .*? :=(?= by(?: sorry)?\n|\n  Residues\.)", text):
        result.append((m[1], m[0], text[:m.start()].count("\n") + 1))
    return result


def main():
    statement = (ROOT / "ResiduesChallenge.lean").read_text()
    proof = (ROOT / "ResiduesSolution.lean").read_text()
    require(len(statement.encode()) <= 100 * 1024 and len(statement.splitlines()) <= 1000,
            "Excessive specification size")
    header = statement.split("/-!", 1)[0].splitlines()
    require(header[0] == "module" and all(not row or row.startswith("public import Mathlib.")
                                          for row in header[1:]), "Unexpected Challenge import")
    require("public import PrimeResidues\n" in proof, "Missing proof library")
    require("ResiduesChallenge" not in proof, "Challenge import")
    require("sorry" not in proof and "admit" not in proof, "Unexpected proof placeholder")
    left, right = blocks(statement), blocks(proof)
    names = CONFIG["theorem_names"]
    require(CONFIG["challenge_module"] == "ResiduesChallenge" and
            CONFIG["solution_module"] == "ResiduesSolution", "Unexpected modules")
    require(names and len(set(names)) == len(names) == len(left) == len(right),
            "Inconsistent lists of statements")
    require(len(names) == statement.count("sorry") == statement.count(":= by sorry"),
            "Unexpected placeholder count")
    require(sorted(CONFIG["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected axiom policy")
    audit = (ROOT / "scripts/Audit.lean").read_text().splitlines()
    require([line.split()[-1] for line in audit if line.startswith("#print axioms ")] == names,
            "Incomplete axiom audit")
    doc = (ROOT / "docs/statements.md").read_text()
    for name, a, b in zip(names, left, right):
        require(name.endswith("." + a[0]) and a[:2] == b[:2], "Statement text differs for " + name)
        for tag, module, line in [(name, "ResiduesChallenge", a[2]), ("proof", "ResiduesSolution", b[2])]:
            link = f"[{tag}](../{module}.lean#L{line})"
            require(link in doc, "Update the proof map for " + name)
    for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        for link in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", path.read_text()):
            if "://" not in link:
                require((path.parent / link).exists(), "Broken local link " + link)
    print(f"{len(names)} matching statement texts, with all targets in the proof map")


if __name__ == "__main__":
    main()
