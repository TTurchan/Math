# Lean formalisation for the (L-rep) small-instance test

Lean 4.36.0, **core only** — no Mathlib, no imports, no `lake` project,
no dependency fetches. Compiled with the installed toolchain; see
`build.sh`.

    ./build.sh

## What is proved here

| File | Content | Theorems |
|---|---|---|
| `Fib.lean` | Fibonacci numbers: recurrence, closed-form bounds, `Fib (n+2) = Fib (n+1) + Fib n`, dimensions 2 / 5 / 13 / 34 / 89 for the small-instance plat links | 13 |
| `Instances.lean` | The 14 toy Kuperberg links: bridge numbers, crossing counts, determinants, and the `Δ = 2N − 2` (knots) / `Δ = 2N − 1` (unknots) identities | 9 |
| `Assessment.lean` | The assessment: every toy link is 2-bridge or the unknot, so the measured `Δ` grows linearly and the test does not refute the (L-rep) lemma for the true `L(x)` family | 6 |

28 theorems total, all compiled with exit 0, no `sorry`, no `admit`,
no `axiom`.

## What this does not show

The toy circuits are random short circuits, not the structured
MAJ/tableau circuit, so this test says nothing about (L-rep) for the
true `L(x)` family. The mathematics and the data are in the analysis
note for the small-instance test; the Lean files carry the exact
integer identities used there.
