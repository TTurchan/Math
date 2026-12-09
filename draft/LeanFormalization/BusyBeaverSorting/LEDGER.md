# Ledger — Busy Beaver + Sorting cluster (Lean formalization, step 1: writing)

**Date:** 2026-12-06. **Status:** WRITE-ONLY. Nothing in this directory was compiled
(no `lean` / `lake build` run anywhere in this step); every proof script is
unverified draft for step 2. Mathlib was assumed unavailable when writing;
per the programme record the Mathlib fetch has since completed
(9117/9117 cache files, `Mathlib.olean` present), so the five `import Mathlib`
drafts below are ready for a step-2 build. No file outside this directory was
modified by this cluster's work.

**Scope:** BACKLOG.md §1E (busy beaver + sorting), ranks 1, 8, 18, 20–23, 38, 39,
41, 54–57, 82–85, 100–103, 105. **Totals: 19 files, 3,788 lines, 30 tactic
`Sorry`s, every one carrying a `-- TODO (step 2):` comment** (verified by
script: block-comment and line-comment mentions of the word "sorry" excluded).
8 files have zero sorries. Core files use no imports and no
`ring`/`linarith`/`nlinarith` (the only `linarith`/`ring` tactic uses are in
`SortAsymptotics.lean`, a Mathlib draft where they are available).

## Per-file status

| File | Rank(s) | Lines | Sorries | Notes |
|---|---|---|---|---|
| `ExactRepair.lean` | 8 | 327 | 2 | Decidable SCC/repair predicate; necessity proved; sufficiency + full 6,384,320-machine enumeration as sorries. Small cases (M2, repairable example) by `decide`. |
| `MarkerMachine.lean` | 18 | 207 | 1 | O1 (max turn 12291 < 12294), O2 (no halt on 1), O3 (no restorative left over 0) all proved; exhaustive 33,554,432-code search as sorry. O1–O3 not yet combined into one "no 7-state marker machine" theorem (step 2). |
| `BB5Champion.lean` | 20 | 114 | 0 | Three g-map cost identities + 15 macro-steps summing to 47,176,870. Total also stated conditionally on the g-map↔TM correspondence (verified only at x ≤ 12). |
| `AITotals.lean` | 23 | 147 | 1 | Bₙ = 4·2ⁿ − n − 3, leg totals, level-2/3 factory totals. Sorry: telescoping identity (needs `1 ≤ 2^n` for truncated subtraction). Tool/P8/P9 claims out of scope (meta-claims). |
| `HydraWitnesses.lean` | 54 | 227 | 0 | Genuine `hydraStep` at k = 1; W1/W2/W3 witness pairs checked by `decide`; W1 non-functionality as a proved conditional theorem. "Non-affine update" half is a comment only. |
| `HydraSortTable.lean` | 22 | 164 | 0 | Counts (85 states / 1067 transitions / 18-symbol alphabet), step counts 37 hydra / 52,296 TM for [0,2,3,1,4], final word `10`, Lehmer rank 8. **Gap:** full 1067-transition table NOT embedded (lives in `sorting-badness/hydra_sort_table.json`); TM step counts are simulator outputs, not derived. |
| `OverflowWitness.lean` | 56 | 127 | 0 | Word `1111000100`: trailing-0 run 2, last-leaf depth 2, scan counter max 3. "Depth" = note's nesting depth (root = 1), stated explicitly. |
| `BoundaryMark.lean` | 57 | 231 | 4 | Parent-depth / depth-invariance / round-trip checked on all 65 plane trees ≤ 6 nodes; collision on explicit chain(3) tape. General lemmas (parent-depth, invariance, bijection, general collision) are the 4 sorries. |
| `GoodsteinTable.lean` | 85 | 131 | 0 | Counts (19,808 states / 58,956 transitions), G(1) halts m = 0, b = 3 in 5,622 steps, G(2)/G(3) fill-needed data. **Gap:** full partial table NOT embedded (`goodstein_sort_table.json`); rank-4 run length is a definition only. |
| `WormTraces.lean` | 100 | 122 | 0 | Beklemishev rule + worked example stages 1–4 by `decide`; one-stage shift identity by `rfl`; totals (1,) = 3, (2,) = 51. 15-state budget recorded as draft estimate. |
| `BracketLockstep.lean` | 101 | 237 | 1 | 197-tree count (Catalan sum), chain totals 1/3/37, both all-`0`-tail facts on all 197 words. Sorry: full lockstep over all 197 trees to the 300-step cap. **Note:** the 197-tree enumeration is the writer's own generator (the note lists no trees); 5 trees do not halt within 300 steps. |
| `CoreShadows.lean` | 1, 21, 38, 39, 41, 55, 82, 83, 84, 102, 103 | 563 | 3 | **Canonical shadow file** — covers all 11 shadow ranks. FGH chain for rank 1 (symbolic, giant exponent never evaluated); Hardy data record; bogobogo product identity; slowsort DP (T(2048) by `native_decide`); worm totals; Hardy values by a step-counting function. |
| `CoreShadowsA.lean` | 1, 21, 38, 39, 41 | 203 | 1 | **Duplicate of part of `CoreShadows.lean`** (see below). Slowsort T(2048) as sorry (WF-recursion `decide` infeasible); good digit-count note. |
| `CoreShadowsB.lean` | 55, 82, 83, 84, 102, 103 | 257 | 3 | **Duplicate of part of `CoreShadows.lean`** (see below). Worm (3,) cap + two Hardy closed forms as sorries. Percentages stated as bounds, not exact counts. |
| `HardyHierarchy.lean` | 21, 102 | 194 | 7 | `import Mathlib`. CNF framework built from scratch (`List (ℕ × ℕ)`), `hardyStep`, `HardyData` with recursion equations as hypotheses. H(ω²,n) closed form, H(ω³,2) = 22,539,988,369,405 etc. as sorries. First missing: Mathlib ordinals + Hardy hierarchy by well-founded recursion. |
| `SortAsymptotics.lean` | 38, 39, 41 | 188 | 5 | `import Mathlib`. Θ statements as sorries; exact identities proved (E(5), E(6), slowsort values, L!−1 small cases, config-count bound). `no_top_sort` stated over eventually-positive costs (degenerate zero-cost case would falsify it). First missing: `Asymptotics.IsTheta` + probability/expectation model. |
| `Conjecture24Small.lean` | 55 | 137 | 0 | `import Mathlib`. TM framework as section variables; S(5) = 47,176,870 as explicit external hypothesis `hS5`; `conjecture24_le_five` proved from it. Wythagoras / C24-open-at-n ≥ 6 are comments only. |
| `BozoBogo.lean` | 83 | 75 | 2 | `import Mathlib`. Flatto–Odlyzko–Wales / Gruber Thm 11 as explicit hypothesis `hFOW`; exact values 9/2, 99/4 proved from `hSmall`. Gruber Conjecture 13 recorded open, not stated. |
| `LemmaGEquiv.lean` | 105 | 137 | 0 | `import Mathlib`. Lemma G ⟺ "some maximizer is SC" proved both ways (the "every maximizer" form is strictly stronger and does not follow — stated explicitly). "No local-transformation proof" meta-claim is a comment only. |

## Duplication (from a misattributed worker error)

The first CoreShadows writer's error was misattributed to the shadow file; it
was in fact the core-part-1 writer. Two replacement shadow writers were
spawned before the original shadow file landed, so the shadows exist in three
files: `CoreShadows.lean` (complete, 11 ranks, 3 sorries) plus the partial
duplicates `CoreShadowsA.lean` (5 ranks, 1 sorry) and `CoreShadowsB.lean`
(6 ranks, 3 sorries). **Step 2 should keep `CoreShadows.lean` as canonical and
delete A/B after reconciling any better proof** (A's slowsort DP and B's
worm/Hardy treatments were written independently and may contain usable
variants). The three files were cross-checked against each other where they
overlap: bogobogo n = 6 (17,915,903,999), worm totals (3, 51, 19), Hardy
values (13, 36, 9, 12), C24 fractions (247/157 per mille) all agree.

## Scale / feasibility flags (for step 2)

- **Kernel `decide` will not scale to millions of cases.** The 6,384,320-machine
  exact-repair enumeration (rank 8) and the 33,554,432-code marker search
  (rank 18) are sorries pending a `native_decide` replay of the C enumerators
  (`bb_ws4_enum`, `bb_ws2_search`) or a verified replay — not a kernel proof.
- **Huge integers stay symbolic.** `3·2^402653211 − 3` (121,210,695 digits) is
  a definition only, never evaluated. `T(2048)` and the worm (3,) cap are
  `native_decide` candidates, not kernel `decide`.
- **Tables not embedded.** The Hydra 1067-transition table and the Goodstein
  19,808-state partial table live in `sorting-badness/*.json`; the Lean files
  carry counts + verified step counts only. Step 2 must decide whether to
  embed, generate, or reference them.
- **Simulator outputs are data, not derivations.** Hydra TM steps
  (60/364/52,296), Goodstein G(1) 5,622 steps, G(2)/G(3) fill-needed runs,
  bracket/TM step counts, and the ~340 / ~75–90 state budgets are recorded as
  data from the notes' simulators.
- **External hypotheses carried explicitly:** S(5) = 47,176,870 (and S(1..4)),
  Flatto–Odlyzko–Wales / Gruber Thm 11, the g-map↔TM correspondence (checked
  only at x ≤ 12), the Goodstein-sequence identification for [0,1,4,2,3].
- **Open items recorded as comments, not theorems:** Conjecture 24 at n ≥ 6,
  Gruber Conjecture 13, the PA-unprovability of Goodstein Sort (rank 1 full
  statement), the 1-consistency-of-PA equivalence (rank 84), the 21–26
  Goodstein state estimate (rank 103).

## (c) rows skipped (per the task brief)

- Rank 1 full statement (PA-unprovability / ε₀-induction) — needs formalised
  PA and Kirby–Paris; no Mathlib home. Only the step-count identity is here.
- Rank 84 full statement (Worm Sort ≡ 1-consistency of PA) — needs
  formalised PA/EA and GLP worm calculus. Only the worm totals are here.
- Rank 103 as a theorem ("Full Goodstein does NOT fit 15 states") — a budget
  estimate, not a proved lower bound. Only the borrow-path sub-count is here.
- Rank 104 (restart towers) — concerns a sketched, hole-ridden machine with
  no established total; no theorem to formalise.
- Rank 106 (Lipton reduction / Galois theory verdicts) — negative meta-claims
  about method applicability; no single formal statement.

## What was NOT verified (step 1 limits)

- **Nothing was compiled.** All `decide`/`rfl`/`omega`/`simp` proofs, all
  `native_decide` uses, and all definition elaborations (mutual rose-tree
  recursions, well-founded `slowT`, equation-compiler definitions) are
  untested. Step 2 must compile core files first, then the Mathlib drafts
  once the project builds.
- Numbers were checked against the cited notes and, where the writers did so,
  against independent Python mirrors of the Lean definitions — not by Lean
  and not by re-running the C enumerators / simulators.
- No primary external source was re-read beyond the notes (Flatto–Odlyzko–
  Wales, Beklemishev/Weiermann, Gruber, Kirby–Paris all as cited).
- The 197-tree enumeration, the worm-step function, and the Hardy
  step-counting function are the writers' own definitions matching the notes'
  counts; they were Python-mirrored but not kernel-checked.
