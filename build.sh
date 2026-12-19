#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$HOME/.local/bin:$PATH"
export LEAN_NUM_THREADS=4 SOURCE_DATE_EPOCH=1797638400
lean --version
lake build
python3 audit.py
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex
if grep -E 'Overfull|Underfull|Warning|undefined references' main.log; then
    exit 1
fi
rm main.log
pages=$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')
test "$pages" = 14
echo "PASS  $pages pages"
python3 - <<'PY'
from pathlib import Path
import subprocess
expected = {row.split("  ",1)[1] for row in Path("SHA256SUMS.txt").read_text().splitlines()}
files = {f.name for f in Path(".").iterdir() if f.is_file() and f.name != "SHA256SUMS.txt"}
if expected != files:
    raise SystemExit(f"Manifest difference {expected ^ files}")
content = b"\n".join(Path(f).read_bytes() for f in files)
for cmd in (["pdfinfo", "main.pdf"], ["pdftotext", "main.pdf", "-"]):
    content += subprocess.check_output(cmd)
for item in (str(Path.cwd()), str(Path.home()), Path.home().name):
    if len(item) >= 6 and item.encode() in content:
        raise SystemExit("Local identifier in distribution")
PY
sha256sum --check SHA256SUMS.txt
