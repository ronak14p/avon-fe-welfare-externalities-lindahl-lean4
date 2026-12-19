"""Check coverage and the dependency whitelist for the public theorem inventory."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
names = []
for module in ("Prices", "Spillovers", "Replicas", "Welfare"):
    code = (root / (module + ".lean")).read_text()
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", code):
        raise SystemExit(f"review forbidden source construct in {module}")
    names.extend(re.findall(r"^(?:theorem|lemma) (\w+)", code, re.M))
expected = "import Welfare\n\n" + "".join(f"#print axioms Welfare.{n}\n" for n in names)
if (root / "Audit.lean").read_text() != expected:
    raise SystemExit("audit inventory mismatch")
record = re.findall(r"\\record\{(\w+)\}", (root / "main.tex").read_text())
if sorted(record) != sorted(names):
    raise SystemExit("assumption record mismatch")
report = subprocess.check_output(["lake", "env", "lean", "Audit.lean"], cwd=root, text=True)
rows = re.findall(r"'Welfare\.(\w+)' depends on axioms: \[([^\]]*)\]", report)
if [n for n, _ in rows] != names:
    raise SystemExit(report)
for name, deps in rows:
    if set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"unexpected dependency in {name}")
(root / "axioms.txt").write_text(report)
print(f"PASS  {len(names)} theorems, standard dependencies only")
