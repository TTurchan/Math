#!/bin/sh
# Build the quantum-lifting formalisations (Lean 4.36.0, Mathlib v4.36.0).
# `lake build` compiles the Research library (including the aggregator
# Research.lean, which needs the modules' oleans) and fails on any error.
# The per-file loop then re-typechecks every file to catch any `sorry`
# (`lake build` alone only warns on sorry, it does not fail).
# First-time setup in a fresh checkout: `lake update && lake exe cache get`
# (fetches Mathlib v4.36.0 and its prebuilt oleans), then run this script.
set -e
cd "$(dirname "$0")"
LAKE="${LAKE:-$HOME/.elan/bin/lake}"
"$LAKE" build || { echo "ERROR: lake build failed" >&2; exit 1; }
for f in Research/*.lean Research.lean; do
  out=$("$LAKE" env lean "$f" 2>&1) || { echo "ERROR: $f failed to compile" >&2; echo "$out" >&2; exit 1; }
  if echo "$out" | grep -qF 'uses `sorry`'; then echo "ERROR: $f uses sorry" >&2; echo "$out" >&2; exit 1; fi
done
echo "quantum-lifting: all files compile, no sorry"
