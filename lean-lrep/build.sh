#!/bin/sh
# Build the lean-lrep formalisation (core Lean 4.36.0 only, no Mathlib).
# Compiles Fib.lean and Instances.lean to .olean, then Assessment.lean.
# Exits 0 iff every file compiles with no errors and no sorry.
set -e
cd "$(dirname "$0")"
LEAN="${LEAN:-$HOME/.elan/bin/lean}"
"$LEAN" -o Fib.olean Fib.lean
"$LEAN" -o Instances.olean Instances.lean
LEAN_PATH=. "$LEAN" -o Assessment.olean Assessment.lean
if grep -rn "sorry" --include="*.lean" . | grep -v "no sorry" ; then
  echo "ERROR: sorry found" >&2
  exit 1
fi
echo "lean-lrep: all files compile, no sorry"
