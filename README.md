# Compiled Lean formalisations

Two standalone Lean 4.36.0 formalisations, **core Lean only** — no
Mathlib, no `lake` project, no dependency fetches. Every file here
compiles cleanly with exit 0, with no `sorry`, no `admit`, and no
`axiom`. 412 theorems total.

This is the compiled-only push set. The 72-file step-1 draft bulk
is **not** in this push as a whole; after the step-2 compile-and-fix
pass, 15 of its no-import files are clean and included here under
`step2-clean/`. The rest of the bulk is prepared separately for a
later review.

## Contents

| Directory | What it proves | Theorems |
|---|---|---|
| `lean-lrep/` | The (L-rep) small-instance test: Fibonacci dimensions, the 14 toy Kuperberg links, and the assessment that the test does not refute (L-rep) for the true `L(x)` family | 28 |
| `lean-r1iv/` | The Jones R1-iv no-amplification theorem (integer shadows): F5 padding constants, monotonicity of the scale, the threshold floor (Lemma T), the re-presentation cap | 50 |
| `step2-clean/` | Fifteen no-import, zero-sorry files from the step-2 pass over the bulk: busy-beaver/sorting, DLP core, Miller, Meyniel rank-35, F34 classification count | 334 |

Each directory has its own `README.md` with the per-file breakdown
and a `build.sh`.

## How to build

Toolchain: Lean 4.36.0 (e.g. via elan). In each directory:

    ./build.sh

`lean-lrep/build.sh` compiles to `.olean` files (ignored by
`.gitignore`); `lean-r1iv/build.sh` typechecks each self-contained
file directly. Both scripts also fail if any `sorry` is present.

## What is not in this push

- The rest of the bulk: after step 2, 70 files with 283 code `sorry`s
  and 4 placeholder axioms. Not included here (19 files are clean;
  the 15 no-import ones are in `step2-clean/`).
- Mathlib: neither set imports it, and no `.lake/` directory is
  included.
- The analysis notes and check scripts the Lean files formalise:
  referenced from the per-directory READMEs, held outside this
  repository.

## Provenance

No author name, ORCID, email, or personal identifier appears
anywhere in this push; attribution is via hashes only.
`MANIFEST.sha256` lists the SHA-256 of every file in this push set
(except the manifest itself). History is linear and append-only.
