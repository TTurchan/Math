#!/bin/sh
# Build the mathlib-clean formalisations (Lean 4.36.0, Mathlib v4.36.0).
# Typechecks each file with `lake env lean` (narrow Mathlib imports only;
# no wholesale `import Mathlib` anywhere). Exits 0 iff every file compiles
# with no errors and no sorry.
# First-time setup in a fresh checkout: `lake update && lake exe cache get`
# (fetches Mathlib v4.36.0 and its prebuilt oleans), then run this script.
set -e
cd "$(dirname "$0")"
LAKE="${LAKE:-$HOME/.elan/bin/lake}"
for f in BusyBeaverSorting/*.lean Factoring/*.lean NewFieldsQuantumDP/*.lean; do
  out=$("$LAKE" env lean "$f" 2>&1) || { echo "ERROR: $f failed to compile" >&2; echo "$out" >&2; exit 1; }
  if echo "$out" | grep -qF 'uses `sorry`'; then echo "ERROR: $f uses sorry" >&2; echo "$out" >&2; exit 1; fi
done
echo "mathlib-clean: all files compile, no sorry"
