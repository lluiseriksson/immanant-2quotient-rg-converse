#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. LEAN 4.36.0 (-DwarningAsError=true) ==="
lean -DwarningAsError=true lean/Immanant2QuotientRG.lean > lean_audit.log 2>&1
echo "LEAN_EXIT=0"
echo "AXIOM_LINES=$(grep -c 'depends on axioms\|does not depend on any axioms' lean_audit.log || true)"
if grep -q 'Classical.choice' lean_audit.log; then
  echo "ERROR: Classical.choice detected!"
  grep 'Classical.choice' lean_audit.log
  exit 1
else
  echo "ZERO_CLASSICAL_CHOICE=OK"
fi

echo "=== 2. ZERO-FLOAT EXACT-Q VERIFIER (C01..C16) ==="
/srv/venv/science/bin/python3 verify_immanant_2quotient_rg.py

echo "=== 3. ADVERSARIAL PYTEST ==="
/srv/venv/science/bin/pytest -q tests/test_adversarial.py

echo "=== 4. GENERATE 300-DPI FIGURES ==="
/srv/venv/science/bin/python3 scripts/generate_figures.py

echo "=== 5. COMPILE PDFLATEX + BIBTEX ==="
cd paper
pdflatex -interaction=nonstopmode main.tex > /dev/null
bibtex main > /dev/null
pdflatex -interaction=nonstopmode main.tex > /dev/null
pdflatex -interaction=nonstopmode main.tex > latex_final.log 2>&1
grep -E 'Overfull|Output written|Error' latex_final.log || true
sha256sum main.pdf
stat -c '%s bytes' main.pdf
