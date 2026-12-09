# Lean step-2 triage (research run, 2026-12-07 ~09:45 PST)

Step 1 is complete (72 cluster files, 351 code sorries, nothing compiled).
This note records the first real compile checks, done with
`lake env lean` (Lean 4.36.0) on the no-import "core Lean" files, so step 2
does not start blind. All checks run 2026-12-07, machine RAM ~210 MB free
at the time — full-`import Mathlib` compilation was NOT attempted (OOM risk);
that check is still open for step 2.

## Verified: 3 files compile clean (0 errors, 0 sorries)

- `LeanFormalization/NewFieldsQuantumDP/F34ClassificationCount.lean`
  (109 lines, 18 theorems) — the 72,280 classification-count identity.
- `LeanFormalization/BusyBeaverSorting/HydraSortTable.lean` (164 lines)
- `LeanFormalization/BusyBeaverSorting/WormTraces.lean` (122 lines)

These three are the first genuinely finished formalizations from step 1.

## Failures among the other 5 no-import, zero-sorry core files tested

- `DLP/CoreJones.lean` — 2 errors: `decide` on exponents 609 / 1230 hits
  "maximum recursion depth"; kernel `decide` does not scale here.
- `DLP/CoreRank31.lean` — 1 error: same `maxRecDepth` class (exponent 6144).
- `BusyBeaverSorting/GoodsteinTable.lean` — 1 error: same `maxRecDepth` class.
- `DLP/CoreRank30.lean` — 1 error: `omega` cannot prove the goal
  (counterexample constraints c ≥ 0, b ≥ 8) — a real proof gap, not a
  performance limit; the stated lemma may be false as written or needs a
  missing hypothesis.
- `BusyBeaverSorting/OverflowWitness.lean` — 2 errors: `containsPat` fails
  termination inference, and a `decide` then fails to reduce.

## Systematic issue: "core Lean, no imports" is not literally true

- `ℕ` notation is defined in Mathlib (`Mathlib/Data/Nat/Notation.lean`),
  not in core Lean. Verified: a trivial file using `ℕ`, `Nat.Prime` or
  `Odd` fails under both plain `lean` and `lake env lean` with
  "unknown identifier / unknown constant".
- 12 no-`import Mathlib` files use `ℕ`, including the claimed zero-sorry
  wins `Factoring/Miller.lean` (also uses `Nat.Prime`, `Odd`) and
  `BusyBeaverSorting/BB5Champion.lean`, `HydraWitnesses.lean`,
  `ExactRepair.lean`, `MarkerMachine.lean`, `Meyniel/Rank35ExactS.lean`,
  `Meyniel/Rank69Shadows.lean`, `Meyniel/Rank71Triangles.lean`,
  `BusyBeaverSorting/AITotals.lean`, and the three `CoreShadows*.lean`
  duplicates. 26 files have no import line at all.
- Step 2 must decide per file: add a light import, add `import Mathlib`,
  or rewrite `ℕ` → `Nat` (and `Nat.Prime`/`Odd` to core equivalents).
  `Miller.lean` was the test case: it fails at line 15 on exactly this.

## Error classes for step 2 (in order of frequency so far)

1. `maxRecDepth` on kernel `decide` with large exponents — needs
   `set_option maxRecDepth`, `native_decide`, or a restructured proof.
2. Missing-notation/import (`ℕ`, `Nat.Prime`, `Odd`) in 12 files.
3. Genuine proof gaps (`omega` counterexample in CoreRank30; termination
   in OverflowWitness) — need human/coordinator attention, not just
   option tweaks.
4. Not yet tested: all 47 `import Mathlib` files (RAM), the 4 Meyniel
   placeholder axioms, the CoreShadowsA/B duplication, and Lemma M
   (recorded false as stated in the degree-3 draft).

## Suggested step-2 order

1. Bank the 3 clean files (they are done; include in any GitHub bundle).
2. Fix the 12 `ℕ`-import files (mechanical, high yield).
3. Attack the `maxRecDepth` class (CoreJones, CoreRank31, GoodsteinTable).
4. Then the genuine gaps (CoreRank30, OverflowWitness), then Mathlib
   drafts, then the axioms/duplicates.

Logs: /tmp/step2triage/*.log (per-file lean output from this run).

## Step-2 progress (2026-12-07, coordinator-verified)

Step 2 was authorized 2026-12-07 12:51 PST. Core (no-import) phase is
COMPLETE; Mathlib phase is running (two agents, 47 files).

**Core phase — all 22 no-import files compile with exit 0** (each
re-compiled fresh by the coordinator, not just by the workers):
- Banked clean (0 errors, 0 sorries): F34ClassificationCount,
  HydraSortTable, WormTraces (verified earlier by the main agent).
- Core-A batch (10 ℕ files): all compile; sorries 14 → 9. Closed:
  AITotals `bTotal_firings` (needed `2n ≤ 2^n`, not `1 ≤ 2^n`),
  CoreShadows bogobogo/worm/slowsort sorries, Rank71
  `triangles_general` (local Pascal `binom`). Miller's main theorem
  restated with `2 ≤ p`/`2 ≤ q` hypotheses (the proof only ever used
  that; `Odd`/`Nat.Prime` are Mathlib-only). No `import Mathlib` added
  anywhere. Report: `step2-coreA.md`.
- Core-B batch (10 files): all compile; errors 25 → 0, sorries 9 → 5.
  7 fully clean (CoreJones, CoreRank31, CoreRank30, CoreRank75,
  GoodsteinTable, OverflowWitness, QuantumDPShadows); BoundaryMark 3,
  BracketLockstep 1, ConePatternF25 1 remaining. CoreRank30's statement
  was TRUE (triage misattributed the failing `omega`); BoundaryMark's
  invariance claim was genuinely FALSE (`[0]` steps to `[]`) and was
  restated honestly with the counterexample preserved in a comment.
  ConePatternF25's census statement is FALSE as written (getD length
  loophole — needs an `as.length = 21` hypothesis). QuantumDPShadows
  now uses two light Mathlib imports and compiles via `lake env lean`
  in ~9 s. Report: `step2-coreB.md`.
- Phase 7 dedup: CoreShadowsA/B deleted after porting 24 proved
  theorems into canonical CoreShadows.lean (0 sorries, compiles exit 0
  in ~3.4 s). No conflicts, no sorry ported. Report: `step2-dedup.md`.

**Totals after the core phase:** 70 files (72 − 2 deleted duplicates),
331 code sorries (344 − 13: 5 closed by core-A, 4 by core-B, 4 removed
with A/B). The 4 Meyniel placeholder axioms remain (a real definition
needs the unformalized cop-number/game and ER(q)-geometry frameworks;
faking one would be dishonest). The O3Failure "axiom" hit in naive
greps is the word `axiom` inside a comment, not a declaration.

**Mathlib load cost (measured):** bare `import Mathlib` takes ~636 s
warm-cache / ~818 s cold on this machine (CPU-bound). Targeted
Mathlib-module imports compile in seconds. The Mathlib agents
therefore try targeted imports first (max 3 iterations), falling back
to full `import Mathlib` per file.

## Step-2 complete (2026-12-07, coordinator-verified)

All 5 workers finished; the coordinator re-compiled every file fresh
(all 70: 22 no-import with plain `lean`, 48 with `lake env lean`;
sibling `.olean`s rebuilt for DasguptaKakde ← RoyEquivalences and the
Meyniel TheoremQ/RobberBound dependents). **Every file elaborates
with zero errors.**

**Final totals:** 70 files, 13,497 lines, **283 code sorries**
(344 − 61 closed: core-A 5, core-B 4, dedup 4 removed with A/B,
math1 25, math2 23 net). 19 files are fully clean (0 errors, 0
sorries): AITotals, BB5Champion, Conjecture24Small, CoreShadows,
GoodsteinTable, HydraSortTable, HydraWitnesses, LemmaGEquiv,
OverflowWitness, WormTraces, CoreJones, CoreRank30, CoreRank31,
CoreRank75, LpTransfer, Miller, Rank35ExactS,
F34ClassificationCount, QuantumDPShadows.

**Mathlib phase (47 files, targeted imports throughout — no
full-`import Mathlib` fallback was needed anywhere; every file
compiles in ~4–30 s):**
- MATH-1 (DLP 13 + SchanuelZauner 4 + Factoring 6): 156 → 131
  sorries. LpTransfer now sorry-free. Report: `step2-math1.md`.
- MATH-2 (Meyniel 11 + NewFields 8 + BusyBeaver 5): 161 → 138
  sorries (24 closed, 1 added for a required instance). Report:
  `step2-math2.md`.

**Statements found FALSE as stated (repaired honestly, never forced,
counterexamples documented in-file):** BoundaryMark invariance
(`[0]` steps to `[]`); ConePatternF25 census (getD length loophole);
TorusL2 `msum_collapse` (missing primitivity; ω=1, q=4
counterexample); RSDegree2 `fq_rate_value` (true ≈ 0.02463, not
0.0245); FourTwirl `axis_rho_eta_limits` (decimals are roundings);
TwistedF23 `phi`/`height` implemented the wrong labelling (3↔4
swapped); BHMSMoore exponent lemma (false at g = 0);
OrthoSpacesBase `frame_card_eq_dim` (false for infinite frames).
Lemma M was NOT attempted (recorded false as stated). The 4 Meyniel
placeholder axioms remain. `True` placeholders were deliberately left
as sorries (closing them with `trivial` would record zero content as
proved). Sibling `.olean`s live in `/tmp/step2-oleans/` (ephemeral —
rebuild to reproduce the DasguptaKakde / Meyniel-dependent compiles).
