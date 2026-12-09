# Mathlib-clean files

Four files from the step-2 compile-and-fix pass, **zero `sorry`, zero
`axiom`** — but they import Mathlib, so they do not fit the standalone
core-Lean format of `lean-lrep/`, `lean-r1iv/` and `step2-clean/`. They
live here as their own Lake project pinning Mathlib v4.36.0. 40 theorems
total.

These are the last four clean files from the 70-file bulk after step 2:
19 files were fully clean, 15 no-import ones were pushed under
`step2-clean/`, and these 4 are the remainder.

## Contents

| File | What it proves | Theorems |
|---|---|---|
| `BusyBeaverSorting/Conjecture24Small.lean` | Conjecture 24 at `n ≤ 5`, conditional on the externally proved `S(5) = 47,176,870` (carried as an explicit hypothesis — not proved here) | 9 |
| `BusyBeaverSorting/LemmaGEquiv.lean` | Lemma G ⟺ "some maximizer is SC" (the stronger "every maximizer is SC" form is kept separate and does not follow) | 2 |
| `Factoring/LpTransfer.lean` | Numerical exhibit only — see the flag below | 4 |
| `NewFieldsQuantumDP/QuantumDPShadows.lean` | Exact-integer shadows of the quantum-DP lower bound: `C(100,50)`, the `⌈N(1−1/p)⌉` ceilings, the `N−1` pinning | 25 |

## Flag: LpTransfer

`LpTransfer` proves only the numerical exhibit (`log₂(2^61)` gap) as
theorems. Every transfer verdict in its source note is **conditional on
the unverified OpenAI strongly-polynomial LP paper** (four days old at
writing, no peer review, no independent check; its Lean formalization
proves only the rational, fixed-RAM-program version, not the headline
real-coefficient theorem). The verdicts live in comments, not as
theorems. This file is pushed with this label, not excluded: only the
numerical exhibit is proved as theorems; do not present it as a proved
transfer result.

## What is NOT proved here

- `Conjecture24Small`: the Turing-machine framework and the `S(5)`
  value are explicit hypotheses; Conjecture 24 remains OPEN at `n ≥ 6`.
- `QuantumDPShadows`: only the arithmetic shadows. The query-complexity
  statements (Thm 2.1 / Cor. 2.2, the adversary bound) have no formal
  framework here and are not stated as theorems. `prime_184753` is
  proved by `native_decide`.
- All four files use narrow, targeted Mathlib imports only — no
  wholesale `import Mathlib`.

## How to build

Toolchain: Lean 4.36.0 (e.g. via elan). From this directory, first
time only:

    lake update && lake exe cache get

then:

    ./build.sh

The script typechecks each file with `lake env lean` and fails if any
file errors or uses `sorry`.

## Provenance

`MANIFEST.sha256` lists the SHA-256 of every file in this directory (except the manifest
itself). History is linear and append-only.
