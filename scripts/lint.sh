#!/usr/bin/env bash
# Use the Batteries linter and library list pinned in lakefile.toml.
# Run each library in a separate process to bound peak memory.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build batteries/runLinter
status=0
targets=$(python3 -c 'import tomllib
print("\n".join(tomllib.load(open("lakefile.toml", "rb"))["lintDriverArgs"]))')
while IFS= read -r mod; do
  printf 'Checking %s\n' "$mod"
  if lake env .lake/packages/batteries/.lake/build/bin/runLinter --no-build "$mod" < /dev/null; then
    printf 'Passed %s\n' "$mod"
  else
    code=$?
    printf 'Failed %s (exit %s)\n' "$mod" "$code"
    status=$code
  fi
done <<< "$targets"
exit "$status"
