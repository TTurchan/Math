# Lean formalisation for Jones R1-iv (no-amplification theorem)

Lean 4.36.0, **core only** — no Mathlib, no imports, no `lake` project,
no dependency fetches. Each file is self-contained and is compiled
directly with the installed toolchain:

    ~/.elan/bin/lean R1ivConstants.lean   # etc.

The Mathlib snapshot under `~/workspace/lean-formalization/.lake/` is
**not** used, imported, built, or loaded here; that step is gated on
a separate go-ahead for the other formalisation goal.

## What is proved here

| File | Content | Theorems |
|---|---|---|
| `R1ivConstants.lean` | Bidegree identity; rational lower bounds for 2^c; the five F5 shadow inequalities with exact minimal n0 | 16 |
| `R1ivMonotone.lean` | Composition shrinks R (general + concrete product 0.3643382691); tensor powers decrease R; unknot neutrality | 10 |
| `R1ivThreshold.lean` | `log2_le_of_le_pow`; Lemma T integer shadow (threshold floor p ≥ n − 2·log2 T − 3, Aaronson p = 2n+2 above it); postselection correction | 13 |
| `R1ivRescale.lean` | L0 values and geometric decay; §3.5 copy-count fractions; re-presentation cap integer core; root-change values increasing | 11 |

50 theorems total, all compiled with exit 0, no `sorry`, no `admit`,
no `axiom` (the word "sorry" appears once, in a comment stating there
is none).

## What is NOT in Lean (ledger)

Real-number content that core Lean cannot state without ℝ — the
Beals et al. degree bound, Minsky–Papert symmetrisation, Markov's
inequality, the unitarity bound R ≤ 1, the values of φ, d_r and log2 φ,
and the bracket identities — is proved mathematically in
`../analysis-jones-r1-noamplification.md` (§B) and checked numerically
in `../verify-jones-r1-noamplification.py`. The Lean files carry the
*integer shadows* of those statements: the exact rational bounds and
the arithmetic consequences. See the formalisation ledger in the note
(§F) for the full proved / stated-with-external-hypotheses / informal
breakdown.
