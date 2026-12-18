"""Verify the import closure and pins. Optionally compare a public git checkout."""
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REV = "eec70cc4219e5fe361e903cd09ef17f7cb06d969"
PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"


def check(test, msg):
    if not test:
        sys.exit(msg)


def git_blob(name):
    return subprocess.check_output(
        ["git", "-C", sys.argv[1], "show", REV + ":" + name])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def locked(folder):
    check((folder / "lean-toolchain").read_text().strip() ==
          "leanprover/lean4:v4.19.0", "Lean pin drift")
    pkgs = json.loads((folder / "lake-manifest.json").read_text())["packages"]
    pins = {p["name"]: p["rev"] for p in pkgs if p["type"] == "git"}
    check(pins.get("mathlib") == PIN, "Mathlib pin drift")
    return pins


check(len(sys.argv) <= 2, "usage: python3 verify.py [public-checkout]")
check(locked(ROOT) == locked(ROOT / "downstream"), "client pin drift")
with (ROOT / "ORIGINS.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
edges = {}
for row in rows:
    path = ROOT / row["packaged"]
    name = row["original"]
    data = path.read_bytes()
    check(digest(data) == row["packaged_sha256"], "changed file " + name)
    original = re.sub(rb"^import FieldNerve\.Internal\.", b"import GLC",
                      data, flags=re.M)
    check(digest(original) == row["original_sha256"], "original hash mismatch " + name)
    if len(sys.argv) == 2:
        check(git_blob(name) == original, "source mismatch " + name)
    deps = re.findall(r"^import (GLC\w+)", original.decode(), re.M)
    check((",".join(deps) or "-") == row["local_imports"], "edge drift " + name)
    edges[Path(name).stem] = deps

seen = set()
stack = ["GLCDgShiftComposition", "GLCNerveAssembly"]
while stack:
    name = stack.pop()
    if name not in seen:
        seen.add(name)
        stack.extend(edges[name])
check(len(rows) == len(seen) == 38 and seen == set(edges), "import closure drift")
check({ROOT / r["packaged"] for r in rows} ==
      set((ROOT / "FieldNerve/Internal").glob("*.lean")), "unexpected internal file")
files = [ROOT / "FieldNerve.lean", *list((ROOT / "FieldNerve").rglob("*.lean"))]
check(len(files) == 40, "package module count drift")
for path in files + [ROOT / "Tests.lean", ROOT / "downstream/Client.lean"]:
    src = path.read_text()
    for dep in re.findall(r"^import (\S+)", src, re.M):
        check(dep.split(".")[0] in {"Mathlib", "FieldNerve"}, "foreign import " + dep)
    check(not re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b", src),
          "review proof or implementation in " + str(path))
if len(sys.argv) == 2:
    script = git_blob("check.sh").decode().splitlines(keepends=True)
    tests = (ROOT / "Tests.lean").read_text()
    for start, end in [(16738, 16917), (26733, 26768)]:
        check("".join(script[start-1:end]) in tests, "upstream regression drift")
print("Verified 38 source modules, import closure, Lean and Mathlib pins")
