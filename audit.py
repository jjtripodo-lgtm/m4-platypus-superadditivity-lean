"""Audit the source bundle separately from the kernel and comparator."""
import hashlib
import json
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Use Python without optimization")
root = Path(__file__).resolve().parent
config = json.loads((root / "comparator.json").read_text())
names = config["theorem_names"]
assert len(set(names)) == len(names) == 8
assert not config["definition_names"]
assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
order = (root / "BUILD_ORDER.txt").read_text().split()
assert len(set(order)) == len(order) == 265
seen = set()
for mod in order + ["Solution", "Verify", "BellBridge"]:
    text = (root / (mod.replace(".", "/") + ".lean")).read_text()
    for dep in re.findall(r"^(?:public )?import ([\w.]+)", text, re.M):
        assert dep.startswith("Mathlib.") or dep in seen, (mod, dep)
    assert not re.search(r"^\s*(?:sorry|admit|axiom|unsafe|native_decide)\b", text, re.M), mod
    seen.add(mod)
challenge = (root / "Challenge.lean").read_text()
solution = (root / "Solution.lean").read_text()
verify = (root / "Verify.lean").read_text()
table = (root / "THEOREMS.md").read_text()
assert len(re.findall(r"^  sorry$",challenge,re.M)) == 8
for name in names:
    short = name.split(".")[-1]
    def statement(source):
        return " ".join(source.split("theorem "+short,1)[1].split(" := by",1)[0].split())
    assert statement(challenge) == statement(solution), name
    assert "#print axioms " + name in verify and "| " + short + " | yes |" in table
rows = json.loads((root / "theorem-map.json").read_text())
assert len(rows) == len({x["declaration"] for x in rows}) == 17
assert {x["declaration"] for x in rows if x["comparator"]} == set(names)
for row in rows:
    mod = (root / (row["module"].replace(".", "/") + ".lean")).read_text()
    short = row["declaration"].split(".")[-1]
    assert "theorem "+short in mod and "| "+short+" |" in table
    if row["module"] == "BellBridge":
        assert "#print axioms "+short in mod
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ",1)
    assert hashlib.sha256((root / path).read_bytes()).hexdigest() == digest, path
print("PASS: module order, eight source statements, target map, axiom policy and file hashes")
