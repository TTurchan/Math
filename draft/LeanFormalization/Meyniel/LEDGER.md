# Meyniel Cluster — Lean Writing Ledger (Step 1: Writing)

**Date:** 2026-12-06. **Status:** WRITING step complete. **Nothing was compiled** — no `lean`, `lake build`, or any typechecking was run on any file in this directory. All proof scripts are untested; bug-fixing is step 2.

**Scope:** the Meyniel cluster of the formalization backlog (`~/workspace/lean-formalization/BACKLOG.md` §1C). Four writers worked in parallel; this ledger synthesizes and checks their reports. Totals below were re-verified by the coordinator with grep/python (theorem counts, sorry counts, TODO coverage).

**Grand totals:** 14 files, 135 theorems, 90 proved without `sorry`, 45 `sorry` tactics (every one carries a `-- TODO (step 2):` comment — verified: all 45 have a TODO on the same line or in the preceding comment block). **4 placeholder `axiom`s** (see §3 — these must be replaced by definitions in step 2; they are not theorems).

**Conventions used.** Core files have no imports and prove with `decide`/`omega`/`simp` on Nat shadows. Mathlib drafts start with `import Mathlib` and state theorems with all hypotheses explicit; unproved machinery is a hypothesis, never a silent assumption. Core Lean 4.36.0 limits respected: no `ring`/`linarith`/`nlinarith`, no `Nat.log`, no ordered-ring lemmas for ℚ, no consecutive `/-- -/` doc comments.

---

## §1. Files written

### Core (no imports)

| File | Rank | Theorems (proved / sorry) | Definitions as data | First missing item / notes |
|---|---|---|---|---|
| `Rank69Shadows.lean` | 69 | 13 (9 / 4) | 9 (state counts 74,382 / 446,292 / 187,314,350 / 45,562,100; placement `[0, 18, 19, 20]`; n = 21, 31, 73, 91) | Solver runs are data only, not formalized (see §3). Cop-number claims are sorry over placeholder axioms `copNumberER`, `copNumberU`. |
| `Rank71Triangles.lean` | 71 | 12 (9 / 3) | 1 (measured table 1, 4, 10, 20, 56, 84, 120 for q = 2, 3, 4, 5, 7, 8, 9) | All 7 concrete identities `q(q−1)(q+1) = 6·value` proved by `decide` (re-checked by coordinator with independent Python). General `Nat.choose` identity and girth claim are sorry; geometry is Mathlib-scale. Placeholder axioms `triangleCountER`, `girthER` (see §3). |
| `Rank35ExactS.lean` | 35 | 15 (15 / 0) | 7 (full §2.2 table incl. 833 at L = 10⁴, β = 1; 111 at L = 1000, β = 1; slack-root floors 791, 103) | No sorry in this file. The asymptotic bound s ≤ √L + (3/2)log₂log₂n + o(1) is real analysis and was deliberately NOT stated in core Lean; recorded as a Mathlib-queue TODO in a file comment. Real slack roots (791.8, 103.1) recorded as floors, stated explicitly. |

### Mathlib drafts — group A (Theorem Q, robber bound, secant bounds, domination)

| File | Rank | Theorems (proved / sorry) | Definitions | First missing lemma / framework |
|---|---|---|---|---|
| `TheoremQ.lean` | 3 | 4 (2 / 2) | 6 (`BIBD`, `incidenceGraph`, `GameState`, `CopsWinFrom`, `CopsWin`, `copNumber`) | Aigner–Fromme + Fisher's inequality as explicit hypotheses; the ≤3-round strategy is the sorry. The cops-and-robbers game framework lives here; `RobberBound`, `SecantBounds`, `Domination` import it. |
| `RobberBound.lean` | 26 | 9 (6 / 3) | 4 (`B'`, `IsERGraph`, `IsAbsolute`, `coverNumber`) | Character sum Σχ(t²+d) = −1 as an explicit hypothesis; ER(q) is only an order/degree shadow — polarity construction and line geometry are hypotheses. B′(7) = 5, B′(11) = 7, B′(13) = 7 by `decide` (re-checked by coordinator). |
| `SecantBounds.lean` | 36 | 10 (9 / 1) | 4 (`secantBound1`, `secantBound3`, `OneMoveWin`, `Bsec`) | Finite-field geometry of secant placements as hypotheses. Both count tables proved by `decide`; q ≡ 3 bound values (4, 6, 9, 14, 17, 20, 22) kept distinct from exact smallest counts (3, 5, 8, 13, 16, 18, 20). |
| `Domination.lean` | 70 | 6 (4 / 2) | 3 (`closedNbhd`, `Dominating`, `dominationNumber`) | Counting lower bound + `copNumber ≤ dominationNumber` are sorry; tangent-line construction is a hypothesis. `ceil_count` is an attempted real proof (unverified). |

### Mathlib drafts — group B (exact cop numbers)

| File | Rank | Theorems (proved / sorry) | Definitions as data | First missing lemma / framework |
|---|---|---|---|---|
| `CopER11.lean` | 37 | 15 (11 / 4) | 3 (`robberBoundBPrime`, `er11Placement`, `er11FailingExternal`) | ER(q) graph + game framework; WS3 lemmas FORCE/TRAP/A-capture as hypotheses. **Contains the ER(11) count correction (see §4).** |
| `CopER7.lean` | 25 | 18 (13 / 5) | 3 (`robberBoundBPrime`, `er7Placement`, `er7SecantLine`) | Same framework. The 55,590,390-state retrograde solver run is a hypothesis only — flagged not kernel-feasible, not formalized. The 52 recorded reply moves are referenced, not embedded. |
| `CopER13.lean` | 13 (unranked) | 11 (9 / 2) | 2 (`robberBoundBPrime`, `er13Placement8`) | Same framework; 78 trap witnesses are hypotheses. (L*) is NOT stated as a theorem (open); described in a comment only. |

### Mathlib drafts — group C (caps, collisions, BHMS, blow-up)

| File | Rank | Theorems (proved / sorry) | Definitions | First missing lemma / framework |
|---|---|---|---|---|
| `KSTCaps.lean` | 62 | 5 (1 / 4) | 0 | Kővári–Sós–Turán itself as a hypothesis. The Nat shadow `4(t−1) ≤ t²` is an induction + `omega` attempt (unverified). |
| `CollisionClassification.lean` | 66 | 6 (0 / 6) | 2 (`PolaritySetup`, `collideCount`) | Finite-field polarity geometry / collision quadratics. Thm B1 converse flagged as the later WS-B proof (computational in the mechanism note). Thm B3 "≤ 3" constant flagged for a check against the note in step 2. |
| `BHMSMoore.lean` | 67 | 5 (2 / 3) | 0 | BHMS + Moore bound as cited hypotheses. Exponent comparison proved by `omega` for the Nat form (unverified). See §4 for the floor correction. |
| `BlowUp.lean` | 68 | 6 (0 / 6) | 10 (`FinGraph`, `card`, `ball`, `expansion`, opaque `copNumber`, `lexProd`, `completeGraph`, `emptyGraph`, 2 abbrevs) | Cop-number game framework; `copNumber` carried as an opaque quantity. The open general-fibre claim β(G[H]) ≥ β(G) appears only in a comment, never as a theorem. Lexicographic-product adjacency is exactly as in WS4 §3b. |

---

## §2. Skipped (c) rows — not written, per backlog

| Rank | One-line reason (from backlog) |
|---|---|
| 33 (q = 19 non-existence) | Proof is a 368,151,648-force-move enumeration; not practically replayable in Lean. |
| 34 (expander-architecture barrier) | Negative/meta claim about a proof architecture, not a standalone graph theorem. |
| 63 (threat-required deficit* = 1) | Aggregate computational claim over an incomplete batch resting on a 135M-force-move scan. |
| 64 (Theorem D ingredients insufficient) | Meta-foreclosure claim about what a set of proof ingredients can prove. |
| 65 (minimal conflict exactly 5) | Proved only by complete enumeration of 50,808,384 force moves. |
| 72 (complete enumeration at (23,4)) | Proof is a 7,075,575,360-force-move enumeration. |
| 114 (expander question itself) | Open question; no theorem to formalize. |

## Open lemmas — no statements written

- **(L-rep)** (re-presentation: g − b(L(x)) = o(n)) and **(L-cab)** (cabling: no (p,q)-cable with p = O(1) amplifies R) are OPEN. No Lean statement was written for either, anywhere in this directory (verified by grep). They are recorded here only as open.

---

## §3. Honesty flags — what is NOT proved here (step 2 must address)

1. **Placeholder axioms (4).** `Rank69Shadows.lean`: `axiom copNumberER : ℕ → ℕ`, `axiom copNumberU : ℕ → ℕ`. `Rank71Triangles.lean`: `axiom triangleCountER : ℕ → ℕ`, `axiom girthER : ℕ → ℕ`. These are placeholders for unformalized definitions, flagged in file comments. Step 2 must replace them with real definitions; until then, every theorem depending on them is conditional on the axioms.
2. **Solver runs are data, not proofs.** The ER(7) k = 4 LOSE run (55,590,390 states), the ER(8) k = 4 LOSE run (187,314,350 states), and the U(2)/ER(5) runs (≤ 446,292 states) are recorded as stated counts/outcomes only. No solver run is replayed or kernel-checked; the cop-number theorems over them are sorry/hypotheses. `decide` over 55M/187M states will not reduce in the kernel — do not attempt it.
3. **Conditional "proved" theorems.** Several no-sorry theorems rest on sorry lemmas and are only truly proved once those close: `robber_bound_seven/eleven/thirteen` rest on `robber_bound`; `domination_er` rests on `domination_lower`; `copNumber_er_le` rests on `copNumber_le_domination`; the STS/AG corollaries rest on `theoremQ`. Step 2 must close the underlying sorries first.
4. **Unverified proof attempts.** Nothing was compiled. In particular: `decide` on `∀ x ∈ list, …` statements (`U2_winPlacement_entries_lt_n`, `triangles_measured_all`) relies on `List.decidableBAll`; `Nat.choose` behaviour in core 4.36.0; `Nat.le_induction` / `interval_cases` in `kst_nat_shadow`; `omega` on Nat division/modulo in the BHMS exponent lemmas and `ceil_count`; lemma names used from memory (`Nat.sInf_le`, `Nat.sInf_mem`, `Nat.add_mul_div_left`, `Nat.div_eq_of_lt`, `ZMod.card`, `min_eq_left`, `Real.sqrt_mul`, `Finset.sum_le_sum_of_subset_of_nonneg`, etc.); `open Classical` supplying `DecidablePred` for `Finset.univ.filter`; `opaque` declarations and cross-file imports resolving under the `LeanFormalization` lib name. Step 2 must compile everything and fix call sites.
5. **Game content not replayed.** The finite checks (126-start ER(11) verification, mask-DP trap tests, the 52 recorded ER(7) reply moves, the 78 ER(13) trap witnesses) are hypotheses/data references, not replayed computations. The ER(7) reply-move table is not embedded in any file.
6. **Rank 35 asymptotic bound omitted.** The bound s ≤ √L + (3/2)log₂log₂n + o(1) and the √log n fixed-point claim are real analysis; deliberately not stated in core Lean. Mathlib-queue TODO in a file comment.

---

## §4. Findings while writing (verified by coordinator)

1. **ER(11) note count inconsistency — found and reconciled.** The secant-generalization note §3 states "61 E-starts (5 in S; 51 one-round; the 10 failing …)". The breakdown sums to 5 + 51 + 10 = 66, not 61, and the three category totals as stated sum to 12 + 55 + 61 = 128 ≠ 133. Reconciliation (recorded in `CopER11.lean` as a comment and as theorems, re-checked by coordinator with independent arithmetic): the E total is q(q+1)/2 = 66, so **61 is the number of external starts outside S** (66 − 5); S = ℓ ∩ (A ∪ E) has 7 points (2 absolute + 5 external). Outside-S accounting is A 10 + E 61 + I 55 = 126 = 133 − 7, matching WS4's independent 76 + 40 + 10 = 126 (76 captures = A 10 + E 51 + I 15; 40 one-round traps + 15 captures = 55 I). Full accounting 12 + 55 + 66 = 133. The file formalizes the corrected counts; the note's "61" appears only as the outside-S count, and `er11_noteSum : 12 + 55 + 61 = 128` exhibits the shortfall. WS3's "≤ 5 plies" vs WS4's "≤ 3 rounds" is consistent (capture on the cops' third move is the 5th ply), not an inconsistency.
2. **BHMS equality case — floor, not real quotient.** While writing `BHMSMoore.lean` the writer caught that the equality case must use ⌊(g−1)/4⌋, not the real quotient (g−1)/4, which would make equality trivial. The Nat shadow's equality case is honestly stated as g ≡ 1 or 2 (mod 4), with a comment explaining it is coarser than the sharp real claim (equality only at g ≡ 1 mod 4).
3. **Worker-3 total-row slip (corrected here).** The group-B report's total row said 8 sorry; the per-file numbers (4 + 5 + 2) sum to 11. Per-file numbers are correct; the grand total in this ledger uses 11 (45 sorries overall, not 42).

---

## §5. What was NOT verified

- **Nothing was compiled or typechecked.** Every proof script is untested until step 2.
- **No Mathlib API was checked** against Mathlib v4.36.0; lemma names and signatures are from memory (see §3.4).
- **No primary external sources were re-read** for this ledger (Kuperberg, Aigner–Fromme, Kővári–Sós–Turán, BHMS, etc.); statements are as the Meyniel notes cite them, including the notes' own caveats.
- **The (a)/(b) column judgements** are the backlog's assessments, not verified formalization attempts; the core items still need to compile to know they go through.
- **No files outside this directory were touched.** `LeanFormalization.lean`, `lakefile.toml`, `lean-toolchain`, `.lake`, and `BACKLOG.md` are unmodified. No GitHub, Twitter, or (L-rep) work was done. No Lean process was run (no `.olean` artifacts exist in this directory — verified).
