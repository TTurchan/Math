# Compiled Lean formalisations

Compiled Lean 4.36.0 formalisations. `lean-lrep/`, `lean-r1iv/` and
`step2-clean/` are **core Lean only** — no Mathlib, no `lake` project,
no dependency fetches. `mathlib-clean/` and `quantum-lifting/` are Lake
projects with narrow Mathlib imports, pinning Mathlib v4.36.0. Every
file here compiles cleanly with exit 0, with no `sorry`, no `admit`,
and no custom axioms. 529 theorems total.

This is the compiled-only push set. The 72-file step-1 draft bulk
is **not** in this push as a whole; after the step-2 compile-and-fix
pass, 19 of its files are clean and included here: 15 no-import files
under `step2-clean/` and 4 Mathlib-importing files under
`mathlib-clean/`. Separately, `quantum-lifting/` is a 19-module set
from the complexity-theory / quantum lifting audits, not part of the
step-1 bulk.

## Contents

| Directory | What it proves | Theorems |
|---|---|---|
| `lean-lrep/` | The (L-rep) small-instance test: Fibonacci dimensions, the 14 toy Kuperberg links, and the assessment that the test does not refute (L-rep) for the true `L(x)` family | 28 |
| `lean-r1iv/` | The Jones R1-iv no-amplification theorem (integer shadows): F5 padding constants, monotonicity of the scale, the threshold floor (Lemma T), the re-presentation cap | 50 |
| `step2-clean/` | Fifteen no-import, zero-sorry files from the step-2 pass over the bulk: busy-beaver/sorting, DLP core, Miller, Meyniel rank-35, F34 classification count | 334 |
| `mathlib-clean/` | Four Mathlib-importing clean files from the step-2 pass (Lake project, Mathlib v4.36.0): Conjecture 24 at n ≤ 5, Lemma G equivalence, LP-transfer numerical exhibit (labelled — see its README flag), quantum-DP arithmetic shadows | 40 |
| `quantum-lifting/` | Nineteen modules formalizing quantum query-to-communication lifting, QSZK/QD cores, GCT/APS barriers, FFS M-Betti and torus HSP (Lake project, Mathlib v4.36.0); zero sorry, zero custom axioms, verified by `#print axioms` | 77 |

Each directory has its own `README.md` with the per-file breakdown
and a `build.sh`.

## How to build

Toolchain: Lean 4.36.0 (e.g. via elan). In each directory:

    ./build.sh

`lean-lrep/build.sh` compiles to `.olean` files (ignored by
`.gitignore`); `lean-r1iv/build.sh` typechecks each self-contained
file directly. Both scripts also fail if any `sorry` is present.
`mathlib-clean/` and `quantum-lifting/` need `lake update && lake
exe cache get` once, then `./build.sh`.

## What is not in this push

- The rest of the bulk: after step 2, 70 files with 283 code `sorry`s
  and 4 placeholder axioms. Not included here (all 19 clean files
  are now in this push: 15 under `step2-clean/`, 4 under
  `mathlib-clean/`).
- Mathlib: `lean-lrep/`, `lean-r1iv/` and `step2-clean/` do not import
  it; `mathlib-clean/` and `quantum-lifting/` do (narrow imports,
  pinned v4.36.0). No `.lake/` directory is included.
- The analysis notes and check scripts the Lean files formalise:
  referenced from the per-directory READMEs, held outside this
  repository.

## Provenance

`MANIFEST.sha256` lists the SHA-256 of every file in this push set
(except the manifest itself). History is linear and append-only.
