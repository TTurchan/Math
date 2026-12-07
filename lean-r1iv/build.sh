#!/bin/sh
# Build the lean-r1iv formalisation (core Lean 4.36.0 only, no Mathlib).
# Each file is self-contained (no imports); compile directly with lean.
# Exits 0 iff every file compiles with no errors and no sorry.
set -e
cd "$(dirname "$0")"
LEAN="${LEAN:-$HOME/.elan/bin/lean}"
"$LEAN" R1ivConstants.lean
"$LEAN" R1ivMonotone.lean
"$LEAN" R1ivRescale.lean
"$LEAN" R1ivThreshold.lean
if grep -rn "sorry" --include="*.lean" . | grep -v "no sorry" | grep -v 'no `sorry`' ; then
  echo "ERROR: sorry found" >&2
  exit 1
fi
echo "lean-r1iv: all files compile, no sorry"
