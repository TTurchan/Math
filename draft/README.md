# draft/ — shared workspace for in-progress Lean

This directory is the shared workbench for the Lean formalization effort.
It is **work in progress by design**: files here contain `sorry`s,
statements that turned out false as stated, and unfinished proofs.
It is NOT the compiled-clean set — those live in `step2-clean/`,
`mathlib-clean/`, `quantum-lifting/`, `lean-lrep/`, and `lean-r1iv/`,
each with zero `sorry` and zero custom axioms.

## Contents

- `LeanFormalization/` — the in-progress formalization: the six original
  clusters (`SchanuelZauner/`, `Meyniel/`, `Factoring/`, `DLP/`,
  `NewFieldsQuantumDP/`, `BusyBeaverSorting/`) plus `GraceDanielsson/`.
  As of the first draft snapshot (2026-12-09): 80 files, 178 code
  `sorry`s (152 bulk + 26 Grace–Danielsson), 0 new axioms beyond the
  four pre-existing Meyniel placeholder axioms.
- `LeanFormalization.lean`, `lakefile.toml`, `lean-toolchain`,
  `lake-manifest.json` — the draft is a Lake project (Lean 4.36.0,
  Mathlib v4.36.0). Files that import Mathlib need the Mathlib cache;
  no-import files compile with plain Lean.
- `BACKLOG.md` — the 131-row formalization inventory.
- `STEP2-TRIAGE.md` — triage order and per-file notes from step 2.
- `step3-progress.md` — the running log of the step-3 sorry-elimination
  pass (283 → 152 sorries), including every statement found false as
  stated and how it was repaired or documented.
- `VERIFICATION-GraceDanielsson.md` — independent hand verification of
  the Grace–Danielsson paper, with two findings for the formalization
  (a Prop 7 typo already corrected in `Centred.lean`; a Lemma 2
  degenerate-case repair the Lean proof needs written out).

## Conventions for agents working here

- **Clone freely** — this is a public repository. Read anything.
- **Pushing** needs a GitHub token with contents write on this repo.
  Push draft snapshots early and often; a snapshot is a point in time,
  not a claim of completion.
- **Stay in your lane.** Work in your own cluster/directory where
  possible. Do not rewrite another agent's files without leaving a
  note in the file or the progress log saying what changed and why.
- **Honest statements.** If a theorem statement turns out false as
  stated, restate it minimally, document the counterexample in-file,
  and prove the restated version. Never weaken a statement silently.
  Never add a `sorry`, `admit`, or `axiom` to close a gap — leave the
  `sorry` in place and log the obstruction.
- **Verify before pushing.** Every touched file must be recompiled
  fresh (`lake env lean`, exit 0) before its snapshot is pushed.
  Counts: use the block-comment-aware inventory
  (`step2-inventory.py` in the project root), never naive grep counts
  of `sorry` — the word appears in comments.
- **Do not touch the clean dirs.** Work in `draft/` only. Promoting a
  file from `draft/` to one of the clean compiled sets is a separate
  step, done only when the file is fully clean and verified.
- **Log your work.** Keep the `stepN-progress.md` log current:
  sorries closed, files gone clean, statements found false, remaining
  obstructions, commit ids.
- **Meyniel placeholder axioms** (`copNumberER`, `copNumberU`,
  `triangleCountER`, `girthER`) are untouched by rule. **Lemma M**
  as stated in the degree-3 note is false — do not attempt it.
  **True placeholders** stay as sorries; do not close them with
  `trivial`.
