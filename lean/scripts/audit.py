#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the solution sources, statement inventory, and printed axiom dependencies."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|debug\.skipKernelTC)\b"
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inventory():
    config = json.loads((ROOT / "comparator.json").read_text())
    require(set(config["permitted_axioms"]) == ALLOWED, "Unexpected axiom policy")
    names = config["theorem_names"]
    with (ROOT / "CLAIM_MAP.tsv").open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    targets = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    require(names == targets and len(names) == len(set(names)) > 0, "Statement inventory mismatch")
    return names


def check_sources(names):
    lean_files = sorted(
        [*ROOT.glob("*.lean"), *(ROOT / "MultilinearErgodic").rglob("*.lean")]
    )
    for source in lean_files:
        content = source.read_text()
        if source == ROOT / "RegistryChallenge.lean":
            require(
                content.count(":= by sorry") == len(names),
                f"Incorrect challenge count: {content.count(':= by sorry')} != {len(names)}",
            )
            content = content.replace(":= by sorry", "")
        match = BANNED.search(content)
        require(not match, f"Forbidden construct in {source}: {match}")
    probe = (ROOT / "PrintAxioms.lean").read_text()
    require(re.findall(r"^#print axioms (\S+)", probe, re.M) == names, "Axiom probe mismatch")


def parse_report(report, names):
    found = {}
    for name, dependencies in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
        require(name not in found, f"Duplicate result for {name}")
        found[name] = {dep.strip() for dep in dependencies.split(",") if dep.strip()}
        require(found[name] <= ALLOWED, f"Unexpected axiom in {name}: {found[name] - ALLOWED}")
    require(set(found) == set(names), "Incomplete axiom report")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        assert parse_report("'case' depends on axioms: [propext]", ["case"]) == {
            "case": {"propext"}
        }
        for invalid in ["", "'case' depends on axioms: [sorryAx]"]:
            try:
                parse_report(invalid, ["case"])
            except SystemExit:
                continue
            raise AssertionError("Unexpected acceptance")
        print("Parser tests passed")
        return
    names = inventory()
    check_sources(names)
    if not args.scan:
        result = subprocess.run(
            ["lake", "env", "lean", "PrintAxioms.lean"],
            cwd=ROOT,
            check=True,
            text=True,
            stdout=subprocess.PIPE,
        )
        print(result.stdout, end="")
        parse_report(result.stdout, names)
        print(f"Checked the axiom dependencies of {len(names)} declarations.")


if __name__ == "__main__":
    main()
