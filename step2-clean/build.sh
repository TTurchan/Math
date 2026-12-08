#!/bin/sh
# Build the step2-clean formalisations (core Lean 4.36.0 only, no Mathlib).
# Typechecks each file directly with plain lean (no .olean files).
# Exits 0 iff every file compiles with no errors and no sorry.
set -e
cd "$(dirname "$0")"
LEAN="${LEAN:-$HOME/.elan/bin/lean}"
for f in BusyBeaverSorting/*.lean DLP/*.lean Factoring/*.lean Meyniel/*.lean NewFieldsQuantumDP/*.lean; do
  out=$("$LEAN" "$f" 2>&1) || { echo "ERROR: $f failed to compile" >&2; echo "$out" >&2; exit 1; }
  if echo "$out" | grep -qF 'uses `sorry`'; then echo "ERROR: $f uses sorry" >&2; echo "$out" >&2; exit 1; fi
done
echo "step2-clean: all files compile, no sorry"
