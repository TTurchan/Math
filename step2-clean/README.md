# Step-2 clean files

Fifteen files from the step-2 compile-and-fix pass, **core Lean only** —
no Mathlib, no `lake` project, no imports at all. Every file here
compiles cleanly with plain `lean` (exit 0), with no `sorry`, no `admit`,
and no `axiom`. 334 theorems total.

These are the no-import, zero-sorry files from the 70-file bulk after
step 2. The remaining bulk (283 `sorry`s, mostly missing Mathlib
machinery) is **not** in this push.

## Contents

| File | What it proves | Theorems |
|---|---|---|
| `BusyBeaverSorting/AITotals.lean` | AI-counter totals: firing counts and the `bTotal_firings` bound | 20 |
| `BusyBeaverSorting/BB5Champion.lean` | The 5-state champion machine and its halting behaviour | 12 |
| `BusyBeaverSorting/CoreShadows.lean` | Canonical core shadows: bogo, worm and slowsort counts (absorbs the deleted `CoreShadowsA/B` duplicates) | 100 |
| `BusyBeaverSorting/GoodsteinTable.lean` | Goodstein tabulation: `G(1)` end to end, fill and skip counts | 10 |
| `BusyBeaverSorting/HydraSortTable.lean` | Hydra Sort tabulation: 85 states, 1,067 transitions | 13 |
| `BusyBeaverSorting/HydraWitnesses.lean` | Hydra witnesses and rank identities | 9 |
| `BusyBeaverSorting/OverflowWitness.lean` | Overflow witnesses for the sorting hierarchy | 12 |
| `BusyBeaverSorting/WormTraces.lean` | Bracket-worm traces | 10 |
| `DLP/CoreJones.lean` | Jones core: Fibonacci dimensions and the standard encoding | 30 |
| `DLP/CoreRank30.lean` | Rank-30 core lemmas | 8 |
| `DLP/CoreRank31.lean` | Rank-31 core lemmas | 21 |
| `DLP/CoreRank75.lean` | Rank-75 core lemmas | 41 |
| `Factoring/Miller.lean` | Miller (1976): factoring given a phi-oracle | 15 |
| `Meyniel/Rank35ExactS.lean` | Exact cop numbers for the rank-35 family | 15 |
| `NewFieldsQuantumDP/F34ClassificationCount.lean` | The 72,280 classification-count identity for F34 | 18 |

## How to build

Toolchain: Lean 4.36.0 (e.g. via elan). From this directory:

    ./build.sh

The script typechecks each file directly with plain `lean` (no `.olean`
files produced) and fails if any file errors or uses `sorry`. A note:
`CoreShadows.lean` emits exponentiation-threshold warnings (large
exponents are not evaluated by the kernel); those are warnings, not
errors, and the file still exits 0.

## Provenance

No author name, ORCID, email, or personal identifier appears anywhere
in this push; attribution is via hashes only. `MANIFEST.sha256` lists
the SHA-256 of every file in this directory (except the manifest
itself). History is linear and append-only.
