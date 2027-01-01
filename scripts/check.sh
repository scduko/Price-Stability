#!/usr/bin/env bash
# Build every source, lint one library at a time and check the proof environments.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/check-headers.sh
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
checker=.lake/packages/matheconlib/scripts/check-proof-integrity.py
if [[ ! -f "$checker" ]]; then
  lake exe cache get
fi
scripts/check_imports.sh
python3 scripts/links.py
python3 "$checker" --root . --build-only
scripts/lint.sh
python3 "$checker" --root . --audit-only --jobs "${AUDIT_JOBS:-2}" \
  --report "${AUDIT_REPORT:-.lake/proof-integrity/report.json}"
