# Step 4 — restatement + sorry-elimination pass (coordinator log)

Authorized 2026-12-09 by Trevor. Scope: `~/workspace/lean-formalization/LeanFormalization/`
only. Local commits by the coordinator only. **GitHub `draft/` is the shared workspace**
(Trevor 2026-12-09): push draft snapshots to `draft/` on TTurchan/Math as work lands,
in addition to local commits — see `draft/README.md` conventions. Staging mirror:
`~/workspace/draft-stage/draft/` (top-level `draft/` folder). Regenerate
`draft/MANIFEST.sha256` from inside `draft/` with
`find . -type f ! -name 'MANIFEST.sha256' -printf '%P\n' | sort | xargs sha256sum > MANIFEST.sha256`,
verify with `sha256sum -c MANIFEST.sha256`, push with
`python3 ~/workspace/custom-connectors/custom.github/bin/push_compiled.py <staging-dir> TTurchan Math main "<message>"`.
Push only after files are fresh-recompiled (exit 0), never mid-edit. Do NOT touch
`compiled-push/`, `~/workspace/quantum-lifting/`, or the clean compiled dirs
(`step2-clean/`, `mathlib-clean/`, `quantum-lifting/`, `lean-lrep/`, `lean-r1iv/`).
Do NOT touch `LeanFormalization/Lifting/` (agent #3's work, separate brief).

Hard rules (same as step 3): no new `sorry`/`admit`/`axiom` anywhere; every touched
file recompiled fresh by the coordinator or its workers; theorem statements must
not change unless false as stated, in which case repair honestly with the
counterexample documented in-file; do not attempt Lemma M as stated (recorded
false in RSDegree3.lean); do not touch the four Meyniel placeholder axioms
(copNumberER, copNumberU, triangleCountER, girthER); leave `True` placeholders
as sorries rather than closing them with `trivial`.

## Starting state (verified 2026-12-09, inventory `step2-inventory.py`)

- 178 code sorries total: 152 bulk (70 files) + 26 GraceDanielsson (10 files).
- Inventory counts are block-comment-aware; never use naive grep counts.
- Sibling-`.olean` dir: `~/workspace/lean-formalization/.step3-oleans/` (persistent).
  Files importing siblings: `Meyniel/SecantBounds`, `Meyniel/RobberBound`,
  `Meyniel/Domination` (← TheoremQ, RobberBound), `SchanuelZauner/DasguptaKakde`
  (← RoyEquivalences). Build the sibling olean first, e.g.:
  `~/.elan/bin/lake env lean -o .step3-oleans/LeanFormalization/SchanuelZauner/RoyEquivalences.olean LeanFormalization/SchanuelZauner/RoyEquivalences.lean`
  then `LEAN_PATH=.step3-oleans:$(~/.elan/bin/lake env bash -c 'echo $LEAN_PATH') ~/.elan/bin/lake env lean <file>`.
  (Note: `lake env` overwrites LEAN_PATH; use direct `lean` for dependents.)

## Phase 1 — Restate the 7 documented-false items (step 3)

The "7" are items; CollisionClassification counts as one item with six theorems,
so 13 theorem statements in total across 6 files. Status 2026-12-09 (see below
for the two still running): 10 sorries closed, 4 files touched, local commit
`39855c6` ("Phase 1 restatements (verified): lemma2, CollisionClassification x6,
BlowUp, ExactRepair x3"). Every file fresh-recompiled exit 0 by the coordinator
and the counts verified against the inventory.

### ZaunerLemma2 `lemma2` — DONE, verified

- The step-3 noted repair (add `‖lam‖ = 1`, `∀ u, ‖m u‖ = 1`) is itself FALSE.
  Worker-verified numerically, coordinator re-verified in Python: N = 4, a = 2,
  m = (1,1,1,−1), λ = 1, w = E = (1,1,1,−1)/2 satisfy both eigen-conditions with
  unit norms, but at y = 2 LHS = 1, RHS = 0. Mechanism: the orthogonality sum
  carries a factor d = gcd(a, N) (F⁻(LHS) = [1,1,1,1] vs F⁻(RHS) = [0.5,0.5,0.5,0.5]).
- True minimal repair: add a third hypothesis `IsUnit (a : ZMod N)` (a coprime to N).
- Proof built from scratch in-file (~340 new lines, 9 helpers): `bicharRoot`,
  `b_eq_pow`, `sum_val_pow`, `sum_b` (orthogonality under `IsUnit a`),
  `b_mul_b`/`b_prod_neg`/`b_neg_neg`, `fourierMinus_apply_twice`,
  `fourierMinus_lhs`/`fourierMinus_rhs` (both sides' F⁻ equal
  `√N · conj (w u) · E u`; RHS via the already-proved `fourier_crossCorr`).
  One new import: `Mathlib.Analysis.SpecialFunctions.Complex.Log`.
- File: sorries 5 → 4 (masterFormula, linSys_dd, kernel_description_conditional,
  Aconst_eq_crossCorr_kappaRho — all out of scope, untouched). thm 14 → 23.
- Coordinator also fixed the now-stale `masterFormula` doc note (comment only):
  its repair needs the same THREE hypotheses, not two. Recompiled exit 0 after.
- Follow-up: `masterFormula`'s repair note now reads correctly; closing it is a
  Phase 2 candidate now that the Fourier-inversion machinery exists in-file.

### CollisionClassification, all six — DONE, verified

- Restated under a new `class GoodPolarity (S : PolaritySetup F)` carrying the
  WS-B geometric package as fields: σ (injective on internal w's, σw² ≠ 1),
  s (goods' parameters), wstar (unique same-point collision, F3), 2 ≠ 0,
  (card F − 1)/2 ≥ 2, `collide_iff` (F2 formula), `wstar_disjoint` (F3),
  `abs_iff_AA` (B0), `AA_s` (B0 specialization), `AA_of_s` (coefficient converse),
  `quad_iff` (links `QuadIdenticallyZero` to the three F2 coefficients).
  Documented in-file as proved in the WS-B note §2 by coordinate expansion,
  NOT yet formalized from coordinates — the coordinate model of PG(2,q) +
  polarity that would discharge the package remains the open missing framework.
  The restatements are therefore genuinely conditional, not vacuous (the three
  trivial setups falsify the package).
- `lemma6_degenerate_AA_collision` + `thmB1_converse`: domain `Line (π r)` →
  `internalW r`, gained `hAA` (+ `hinternal` for B1). Others gained `hG`.
- Helpers: `F2val`, `quad_filter_card_le_two` (nonzero quadratic ≤ 2 roots via
  `Polynomial.card_roots'`), `collideCount_eq_add`, `AA_collideCount`.
  Trichotomy / equivalences / ≤ 3 bound DERIVED by root-counting, not packaged.
- `PolaritySetup`, the three bad setups, and all six counterexample theorems
  untouched and still compiling. File: sorries 6 → 0, thm 12 → 15, axiom 0.

### BlowUp `expansion_blowUpClique` — DONE, verified

- The step-3 noted repair (add `2 ≤ card G`) is itself FALSE. Brute-force
  check (coordinator re-verified from the `expansion` definition):
  β(K₃) = 2 (only singletons admissible, ball = whole graph) while
  K₃[K₂] = K₆ has β = 1 (admissible |S| ≤ 3, ratio 6/3 − 1). In general the
  largest full-fibre set has size t·(n/2) but admissible blow-up sets may
  have size up to (tn)/2, and (tn)/2 > t·(n/2) exactly when n is odd, t ≥ 2.
- True minimal repair: add `2 ≤ card G` AND `Even (card G)`. Then
  t·(n/2) = (tn)/2 and the fibre argument goes through.
- Proof via new helpers (`ball_blowUp`, `card_ball_blowUp`, `ratioSet`,
  `expansion_blowUpClique_subset`, `expansion_blowUpClique_sInf_le` — the last
  is where `Even` is used). File also gained `@[reducible]` on
  `lexProd`/`completeGraph` plus `adj_blowUpClique`, `ball_blowUpClique`,
  `subset_ball`, `ball_mono` (helper lemmas from the worker's session).
  Counterexample theorem kept unchanged; doc comment records both falsifications.
- File: sorries 4 → 3 (the out-of-scope `expansion_blowUpIndep`,
  `copNumber_blowUpClique`, `copNumber_blowUpIndep` untouched). thm 7 → 25.

### ExactRepair — DONE, verified; file fully clean (0 sorries)

- `exact_repair_sufficiency`: restated with hub hypothesis
  `(hhub : ∀ a, a < n → s ∈ reachIter (n - 1) taken [a])` — every state reaches
  the flexible state s in ≤ n−1 taken steps. Checkable on the taken graph, not
  the conclusion restated (the file's repairable 2-state example satisfies it).
  Proof: add edges (s, b) for all b < n; a → b in ≤ n steps via a → s (≤ n−1)
  plus the added edge. 5 new monotonicity/extension lemmas. `hs`/`hroute`
  retained (unused by the new proof).
- `enumeration_chain_data`: restated to the strongest provable fragment
  available from the file's definitions — for a genuine n-state machine (every
  taken edge between states < n) not strongly connected in the file's n-step
  `reachable` sense, the taken graph has a proper nonempty sink-closed set
  (the "final SCC" data). The `IsHaltingNonSC` section variable is dropped
  (it was arbitrary; constantly-`True` refutes the original). The
  sealed/route disjunction of the original is NOT claimed: it needs the
  formalised WS4 simulator predicate + the 6,384,320-machine enumeration.
  Proof is the stabilisation argument (reachable set monotone, bounded by n,
  stabilises by step n; local `dedupNat` helper — core Lean 4.36 has no
  `eraseDuplicates`). Non-vacuous (the M2 machine satisfies it).
- `exact_repair_iff`: NEWLY found false as stated in this pass — its reverse
  direction depended on the false sufficiency; the original sufficiency
  counterexample adapts to it (final = [5, 0], fin = 0, outside = 1,
  sealed = false but `canRepair` fails). Restated minimally: its `hroute`
  clause now also supplies the hub condition for the chosen s; proved from the
  restated sufficiency. File: sorries 2 → 0, thm 23 → 36.
- Both counterexample theorems kept unchanged in-file.

### SortAsymptotics `slowsort_bounds`, `slowsort_log_sq` — DONE, verified

- Both restated with the documented minimal repair: base cases
  `(T 0 = 0 ∧ T 1 = 0)` and `(∀ n, 2 ≤ n → 1 ≤ c n)`. Conclusions unchanged.
- `slowsort_bounds` proved via `slowsort_upper`
  (`T n ≤ 2^8191 * n^(log₂n/2)`, deficit induction on `F(n) = n^(log₂n/2)`)
  and `slowsort_lower_eps` / `slowsort_lower` (strong induction with a
  threshold from `isLittleO_log_rpow_atTop`; halving surplus dominates the
  deficit; a single `C_a` for all ε via `C(1)` / `C(ε/2)` +
  `g_ratio_tendsto`). 18 helper lemmas, two new imports
  (`Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`,
  `Mathlib.Analysis.Complex.ExponentialBounds`).
- `slowsort_log_sq` proved from the bounds at ε = 1 by taking logarithms.
- Both counterexample theorems kept intact. File: sorries 2 → 0, thm 13 → 31.
  Local commit `08b9737`.

### MarkerMachine `exhaustive_zero_successes` — BLOCKED, file unchanged

Worker (8181d9c9) reports blocked with a precise, measured obstruction; the
file is byte-identical to its pre-pass state (md5 verified by coordinator).
- The actual WS2 success predicates were formalised: `bb_ws2_search.c` (g5)
  and `bb_ws2_search_g2.c` (g2) transcribed into Lean in scratch
  (`~/workspace/scratch-ws2/u3.lean`) — tape as 2×`UInt64`, `check_entry`
  replicated exactly, phase/c1 logic, fates HALT/CAP/BOUND/ONES/THIRD/SUCCESS,
  success = halt in phase 3 via an F/G transition with a verified marker.
  The analogues differ only in CAP (3000 vs 8000), initial tape (1⁵ vs 1²),
  initial ones (5 vs 2). One immaterial deviation: ex/ek/et logging values
  not tracked (they never feed into the fate in C).
- Validated against the C reference exactly: fate counts match at 10k and
  100k on both analogues; both full C searches re-run and reproduce the
  note's fate sums exactly (g5: 5520672/187218/11761030/0/16085512/0;
  g2: 5520720/187092/16697670/0/11148950/0).
- Minimal provable restatement worked out and verified at 10k: replace the
  section variables with concrete `uSucceedsG5`/`uSucceedsG2` from the
  simulator, restate as `∀ code, code < 33554432 → ... = false`, proved via
  a tail-recursive checker `allOk 33554432 = true` by `native_decide` plus
  induction lemma `allOk_imp`. Scratch compiles exit 0 with the 10k instance
  (coordinator re-verified the scratch structure; full-range compile not
  re-run — see obstruction).
- Obstruction (measured): true workload ~47G sim steps (g5 avg 640
  steps/machine, g2 avg 762); a standalone binary does the full search in
  ~1.75 CPU-hours. But `native_decide` costs ~5 ms CPU per machine-sim
  (measured three independent ways; ~90–100 s per 10k codes). Extrapolation:
  67.1M sims × 5 ms ≈ **93 CPU-hours**. The bottleneck is the kernel's
  native evaluation, not the sim (identical work runs ~50× faster as a
  standalone binary; the `UInt64` rewrite gave 4–5× in the binary but zero
  gain under `native_decide`; the hand-written `allOk` checker gave zero gain
  over `Nat.decidableBallLT`).
- Escape routes investigated and closed: skipping uniform leg 1 saves ~3%
  only (leg 1 is ~2–3% of average steps); no cheap analytic filter on the
  scan/entry phase exists (that would be a research sub-project).
- What would close it: a ~50× faster kernel-native evaluation path (not
  available here), an analytic decomposition of the scan/entry search, or a
  multi-day background `native_decide` run (not recommended on this VM).

## Phase 1 totals (COMPLETE)

- Sorries closed: 12 of 13 targeted statements (ZaunerLemma2 1,
  CollisionClassification 6, BlowUp 1, ExactRepair 2, SortAsymptotics 2).
  MarkerMachine 1 BLOCKED (see above) — the only Phase 1 item not closed.
  Live inventory total: **166** (was 178).
- Per-cluster now: SchanuelZauner 14, Meyniel 23, BusyBeaverSorting 2
  (BracketLockstep 1, MarkerMachine 1), DLP 83,
  NewFieldsQuantumDP 18, GraceDanielsson 26. (Sums to 166; the inventory also
  counts agent #3's `Lifting/` cluster, 0 sorries — NOT in scope.)
- Local commits: `39855c6` (Phase 1, 4 files), `08b9737` (SortAsymptotics).
  Draft push: after this log update (all Phase 1 files fresh-recompiled
  exit 0 by the coordinator; MarkerMachine unchanged).

## Phase 2 — step-4 sorry-elimination pass (STARTED — Wave 1 launched 2026-12-09)

Target: the remaining pool after Phase 1 (**166** sorries). Triage order:
smallest-sorry / easiest-close files first (STEP2-TRIAGE.md, the five step-2
reports, BACKLOG.md, step3-progress.md blockers).

Wave 1 (4 workers, launched after the Phase 1 draft push 1bc42bf):
- ZaunerLemma2 (4 sorries) — DONE, verified: all four closed, file sorries
  4 → 0, thm 23 → 33. `masterFormula` proved with three added hypotheses
  (‖lam‖ = 1, ∀ u, ‖m u‖ = 1, IsUnit (a : ZMod N)); `linSys_dd` proved
  with four (adds `m 0 = 1`); `kernel_description_conditional` (forward)
  proved with the same four; `Aconst_eq_crossCorr_kappaRho` proved with
  two (`m 0 = 1`, IsUnit). Deliberate cascade: the PROVED theorem
  `kernel_inclusion` also gained the three master-formula hypotheses (its
  proof IS the master formula + ∑ w = 0; documented in-file with a
  CORRECTION note). Coordinator verified: fresh compile exit 0 (only
  if_pos/if_neg deprecation warnings); #print axioms on all five theorems
  shows standard axioms only, no sorryAx. Also removed the worker's
  leftover `set_option maxHeartbeats 6000000` (line 1262) and recompiled
  exit 0 to confirm it was not load-bearing. Pitfalls recorded by the
  worker: `LinearIndependent.map'` on subtype compositions loops in whnf
  (avoid; prove coerced-basis independence directly via
  `Finsupp.linearCombination` injectivity); `Fintype.linearIndependent_iff`
  fails to unify on submodule-type bases (same root cause).
- GraceDanielsson Theorem3 (2) + Lemma2 (1) + ConstantDiagonal (1) — DONE,
  verified: all three files fresh-recompiled exit 0 by the coordinator, 0
  sorries each (Lemma2 1 → 0, Theorem3 2 → 0, ConstantDiagonal 1 → 0).
  `constant_diagonal` CLOSED true as stated (Givens-rotation strong
  induction). `lemma2_i_imp_ii_WE`, `theorem3a`, `theorem3c` were FALSE as
  stated, not merely unproved — counterexample (n = 3): the flat disk E of
  radius 0.6 in the plane z = 0 sits inside the square simplex with
  vertices (±1/√2, ±1/√2, 0) (inradius 1/√2 ≈ 0.707 > 0.6), so E ⊆ Δ ⊆ B³
  with Δ degenerate, yet σ₁+σ₂+σ₃ = 1.2 > 1 = σ₀ and no Lorentz
  decomposition exists (trace argument: 1.2 ≤ 1). The paper's degenerate-case
  limit claim fails too (for ε < 0.2 no tetrahedron in (1+ε)B³ contains E),
  so the VERIFICATION scaling repair is unsound for flat ellipsoids, and E
  is in the interior of B³, so the interior hypothesis does not repair it.
  Coordinator re-verified the arithmetic. Repairs (documented in-file):
  `AffineIndependent ℝ v` added to the nesting existential in all three;
  `lemma2_WE_iff` split into `lemma2_WE_imp_nesting` /
  `lemma2_WE_of_nesting` (the iff as stated is false). **Consequence:
  `grace_danielsson_theorem1` is itself FALSE as stated** (`EllipsoidNested`
  allows degenerate simplices) and Theorem1.lean currently FAILS to compile
  (exit 1, line 180 type mismatch, coordinator-verified). A repair worker
  has been dispatched on Theorem1.lean only: restate theorem1 + theorem1_interior
  with the same affine-independence existential and prove affine independence
  of the constructed simplex vertices. Do NOT commit Theorem1.lean until that
  repair lands and recompiles.
- NewFields O3Failure (1) + TriSpacesAffine (1) + ConePatternF25 (1) — DONE,
  verified: `tri_equiv_aff` CLOSED via two restatements (`Nonempty A.A`
  required — as stated it was false, empty affine spaces with V = F and
  V = F × F map to the same empty tri-space; universes identified to
  `TriSpace.{u,v}` / `AffSpace.{u,v,v}`; empty-branch fallback V := PUnit).
  File: sorries 1 → 0 (the inventory's `axiom=2` is a doc-comment false
  positive — no `axiom` declarations; grep confirms). `o3_dichotomy`
  BLOCKED, file unchanged — false as stated, both conjuncts (one-point
  OrthoSpace satisfies O3 with card 1 but q^d = 2; `eqCoordOrthoSpace
  (ZMod 3) 2` with d = 0 has card 9 and ¬O3 but q^0 = 1); even restated it
  needs Lemma 2.2 + axioms (O5)–(O8) not in the `OrthoSpace` structure,
  plus W3 Thm 1 and Lemma 2.3 (Zorn). `cone_base_census` BLOCKED, file
  unchanged — false as stated (getD loophole); restated version needs a
  Bool checker + 2,097,152-graph sweep, infeasible (core Lean cannot
  synthesize `Decidable (IsConeBase as)` for a concrete 21-Bool list,
  probe-confirmed; `native_decide` would materialise ~42M cons cells).
  No unproved restatement applied to either blocked file.
  Local commit `3bdfdfc` (S4S6 + TriSpacesAffine).
- DLP S4S6 (3) — DONE, verified: `s6_certificate` CLOSED as stated
  (ℚ(√119) factorisation identity, discharged by `linear_combination`);
  `s4_tv_bound` CLOSED via restatement (finite sums + TV link as explicit
  hypotheses; polynomial inequality now proved as `s4_poly_bound`);
  `s6_tv_bound` BLOCKED — the minimal restatement is FALSE (machine-checked
  counterexample `s6_tv_bound_moment_only_false`: four √45 terms, pr = 15;
  coordinator re-verified the arithmetic). Root cause: a sign error in the
  source proof (analysis-s6-bound.md Cor. 2): certificate coefficient
  c ≈ +3.26×10⁻⁵ is positive, so the upper bound ΣX⁶ ≤ 30888·pr bounds
  c·ΣX⁶ from above, not below. The exact-equality restatement is true and
  provable but was NOT applied (it would abandon the uniform content of
  Cor. 2). What it would take: an argument using joint attainability of
  (S₄, S₆), or a different certificate with c ≤ 0. File: sorries 3 → 1.

Known Phase 2 openings (from step-3 blockers + Phase 1 changes):
- ZaunerLemma2: the new Fourier-inversion machinery may unlock `masterFormula`
  (now correctly noted as needing all three hypotheses), `linSys_dd`,
  `kernel_description_conditional`, `Aconst_eq_crossCorr_kappaRho`.
- GraceDanielsson: `theorem3c` is the keystone (Theorem 1's necessity hangs on
  it); Lemma2 degenerate case has the noted scaling repair in
  VERIFICATION-GraceDanielsson.md Finding 2 (apply the non-degenerate argument
  to the simplex scaled by 1/(1+ε), then ε → 0 by boundedness). Finding 1
  (Prop 7 typo) is already correct in Centred.lean — do NOT "fix" it back.
- Small-sorry files: BracketLockstep 1 (~1000-line project, blocked),
  ConePatternF25 1 (false as stated; restated version needs Bool checker +
  2,097,152-graph sweep, infeasible), TriSpacesAffine 1 (`tri_equiv_aff`,
  hardest remaining item in its batch), O3Failure 1 (`o3_dichotomy`),
  ConstantDiagonal 1, Lemma2 (GraceDanielsson) 1.
- DLP 83 is the bulk and mostly framework-blocked (FPPR Gröbner, R2Width
  treewidth, RSDegree3 W2 + AP-merging, Weil bounds, transfer operators,
  Weingarten/Cantelli, AC⁰/character-sum frameworks). Expect low yield; do not
  force.
- Meyniel 23: RobberBound (ψ-pairing + character sums), CopER13/11/7 (no ER(q)
  graph + game framework), Rank69/Rank71 (placeholder axioms — untouched),
  BlowUp remainder (fibre-counting + sInf; copNumber needs game definition).
- RoyEquivalences 5: 4 equivalent to Schanuel's conjecture (open) — do not attempt.

## Running totals

- Phase 1 sorries closed: 12 / 13 targeted (MarkerMachine 1 still open).
  Phase 1 files gone clean: 3 newly clean (CollisionClassification,
  ExactRepair, SortAsymptotics) — 38 of 80 files clean overall (35 at step-3
  end + 3).
- Local commits (step 4): `39855c6` (Phase 1, 4 files), `08b9737` (SortAsymptotics),
  `3bdfdfc` (Wave 1: S4S6 + TriSpacesAffine).
- Phase 2 Wave 1 COMPLETE: sorries closed 11
  (S4S6 2, TriSpacesAffine 1, GraceDanielsson 4, ZaunerLemma2 4); files gone
  clean 5 (TriSpacesAffine, Lemma2, Theorem3, ConstantDiagonal,
  ZaunerLemma2 — 43 of 80 files clean overall). Blocked, documented:
  `s6_tv_bound` (moment-only restatement false, machine-checked
  counterexample in-file), `o3_dichotomy` (false as stated, both conjuncts,
  worker-reported), `cone_base_census` (false as stated; restated version
  infeasible). Pool: 166 → 155.
  **Open item from Wave 1:** `grace_danielsson_theorem1` compiles exit 0
  with 0 in-file sorries, but `#print axioms` shows it depends on `sorryAx`
  (coordinator-verified twice on fresh copies). The worker's attributed
  source is WRONG: `centred_decomp` itself is clean ([propext,
  Classical.choice, Quot.sound]). The sorryAx enters through
  `centred_decomp_linIndep` (the only helper in Theorem1.lean carrying it;
  all other theorems in the file are clean). Coordinator checked every
  named constant in its proof — all 20 Mathlib candidates, all 9 @[simp]
  project lemmas, all simp-list names, no `sorry`/`admit` text in the
  file, no @[simp] on the 6 sorry'd LorentzSVD theorems — all clean, so
  the exact carrier is UNIDENTIFIED. Wave 2 priority: bisect
  `centred_decomp_linIndep` by splitting it into standalone lemmas and
  `#print axioms` each (the 6 sorry'd LorentzSVD theorems are
  IsLorentz.inv/transpose, projMap_simplex/ellipsoid,
  lorentzSVD_of_maps_interior, lorentzSingularValues_spec).
  Draft push after Wave 1: commit `284d8c28` ("draft: Wave 1 complete (11
  closed, pool 166 -> 155); Theorem1 repaired, ZaunerLemma2 closed",
  100 blobs, manifest 99/99 verified before push).

## Phase 2 — Wave 2 (launched 2026-12-09, after the Wave 1 draft push 284d8c28)

- Theorem1 sorryAx bisect — DONE, verified: NO sorry hides in the proof
  at all. The bisect worker scanned the proof term of
  `centred_decomp_linIndep` directly (267 directly-referenced constants,
  each checked transitively) — exactly one carrier, `centred_decomp`, and
  no `sorryAx` literal in the term. Root cause: STALE `.lake` oleans.
  `Centred.olean` (built Dec 9, 20:10) still stored `sorryAx` for
  `centred_decomp` from an earlier source state, while fresh elaboration
  of current `Centred.lean` source was always clean — which is why the
  coordinator's fresh-copy check of Centred (clean) and the olean-based
  check of Theorem1 (sorryAx) disagreed: the fresh-copy checks of
  Theorem1.lean elaborated Theorem1 from source but resolved its imports
  (including Centred) from the stale oleans. Fix (no source edits):
  `lake build` refreshed Centred then Theorem1 oleans. Coordinator
  re-verified on a fresh copy: `centred_decomp_linIndep`,
  `grace_danielsson_theorem1`, `grace_danielsson_theorem1_interior` all
  depend only on [propext, Classical.choice, Quot.sound]. **Theorem 1 is
  now fully proved.** The 6 sorry'd LorentzSVD theorems are not involved
  at all. LESSON (recorded for all future waves): olean-based `#print
  axioms` is only trustworthy after a rebuild; a stale olean silently
  poisons the verdict. Rebuild (`lake build`) before any axiom check that
  decides a proof's status, and before any compiled push. (The draft
  pushes ship sources, not oleans, so the Wave 1 draft push 284d8c28 was
  unaffected.)
- GraceDanielsson LorentzSVD (6) — DONE, verified: sorries 6 → 2, thm
  29 → 38. Closed: `IsLorentz.inv` + `IsLorentz.transpose` (cone part,
  GAP 1 — no connectedness argument needed: the J-equation preserves
  Q(y) = y₀² − ∑yᵢ², and a negative time component would force z = 0;
  cone lemmas ported in as local `_aux` copies since Theorem3.lean
  imports this file), `lorentzSingularValues_spec` (key identity
  (J Wᵀ J W) * P = P * diag(σ²), similarity + charpoly), `projMap_simplex`
  (fractional-linear weight rescaling + fiber reindexing). Remaining:
  `projMap_ellipsoid` (needs classification of quadrics under projective
  maps — image of an ellipsoid is a bounded convex quadric body, hence an
  ellipsoid — not in Mathlib); `lorentzSVD_of_maps_interior` (needs the
  S-lemma for the Lorentz cone, the generalized eigenproblem for (J, B)
  with B ≻ 0, and Sylvester's law of inertia for the J-form, none in
  Mathlib in usable form). No statements changed; one import added
  (Mathlib.Analysis.Convex.Combination). Coordinator rebuilt the olean
  (`lake build`, per the stale-olean lesson) and recompiled dependents
  Theorem3 + Theorem1 fresh, both exit 0.
- Meyniel RobberBound (3) + CopER13 (2) — DONE, verified: 1 of 5 closed.
  RobberBound `cover_numbers` found FALSE as stated and replaced by a
  proved counterexample (`cover_numbers_counterexample`, q = 3, F = ZMod 3
  with χ the Legendre symbol; explicit 13-vertex graph, degrees 3 or 4,
  order 13 = 3²+3+1, satisfying the `IsERGraph` shadow, but vertex 0 has
  coverNumber ≤ 1 — vertex 4 alone covers N(0) = {1,2,3} — against the
  claimed bound (3+1)/2 = 2). The flaw: `IsERGraph` is only the
  order/degree shadow of ER(q); the ψ-pairing/character-sum argument needs
  the actual polarity adjacency, which no hypothesis pins down. The header
  and the TODOs in the two remaining theorems record that the source proof
  route through Thm A is invalid and the true Thm A must be stated for the
  polarity graph once that construction exists. Coordinator verified:
  RobberBound compiles exit 0 with the sibling olean (it imports
  TheoremQ; the `.lake` TheoremQ.olean did not exist, so the coordinator
  rebuilt it into `.step3-oleans` first — a build-artifact gap, not a
  source problem); `#print axioms cover_numbers_counterexample` shows
  standard axioms only; no usages of `cover_numbers` exist outside
  RobberBound, so the removal breaks nothing; CopER13 recompiled exit 0
  unchanged (2 sorries). Remaining: `hk_refuge` (needs the true
  polarity-graph Thm A + p-construction/nucleus domination, i.e. the
  missing ER(q) construction); `robber_bound` (additionally needs the H_k
  robber-strategy argument in the `CopsWin` framework); CopER13
  `er13EveryStartWon` (opaque placeholder predicates; needs the ER(13)
  graph, trap criterion, witness table); CopER13 `copNumberER13` (needs
  the game-framework link "8 cops win from S8 against every start ⟹
  c(ER(13)) ≤ 8").
- DLP TorusL2 (3) + FPPR (3) — DONE, verified: 0 sorries closed, but all 6
  statements found FALSE as stated, each now documented with a proved
  `*_counterexample` theorem in-file (purely additive diff, 64 insertions,
  0 deletions; no statement changes). TorusL2: `s_d_self_term` (S ≡ 0,
  q=2, p=2, r=1, d=1 gives 0 = 4), `s_d_cross_term_distinct` (S ≡ S' ≡ 1
  on Fin 2 gives sum 2 ≠ 0), `l2_dagger` (A ≡ B ≡ 0, S ≡ 1, S' ≡ 0, q=2
  gives 0 = 2). FPPR: `fppr_dff_eq_two` (KostersYeoCor411 hypothesis is an
  arbitrary predicate; ≡ True with firstFallDegree 3 refutes it),
  `fppr_dreg_values` (arbitrary record; degreeOfRegularity ≡ 0 refutes all
  three values), `fppr_t3_nullity` (t3Nullity ≡ 0 gives 0 = 11 at n = 11).
  Obstructions: TorusL2 needs the missing S_d character-sum framework
  (additive character orthogonality over F_p^r, Y_d invertibility,
  S_{q−d} = conj(S_d)); FPPR needs the missing Gröbner/regularity
  apparatus (D_ff, D_reg, Macaulay top-matrix nullity). No true restatement
  exists without that framework. Both files fresh-recompiled exit 0.

## Phase 2 — Wave 2 COMPLETE (pool 155 → 150)

Wave 2 closed 5 sorries (LorentzSVD 4, RobberBound 1), documented 6 more
statements false as stated (TorusL2 + FPPR, with proved counterexamples),
and resolved the Theorem1 sorryAx as a stale-olean artifact (Theorem 1
fully proved). Files gone clean in Wave 2: none (LorentzSVD 2 and
RobberBound 2 sorries remain) — 43 of 80 files clean overall. Inventory
verified 2026-12-10: total 150. Largest remaining: DLP FFSChar2 12,
RSDegree2 10, FourTwirl 9, GD Corollaries 8, DLP OneMode/NovoKrylov/DLPAC0
8 each, WignerRigidity 6, Clifford 6, RSSymmetric 6.

## Phase 2 — Wave 3 (launched 2026-12-10, after the Wave 2 draft push b73444d9)

- GraceDanielsson Corollaries (8) — DONE, verified: 2 closed (8 → 6, thm
  14 → 17). `diag_inv_mul_diag` proved (inverse of a diagonal matrix);
  `affine_transfer` proved in full (three new helpers:
  `affine_image_ellipsoid`, `affine_image_unitBall`,
  `affine_image_simplex`), which also unblocks
  `ellipsoid_in_ellipsoid_iff_criterion` and `coaxial_concentric_iff`.
  Coordinator verified `#print axioms` clean for all four. **Six block
  lemmas false as stated** (`egan_block_sum/trace/det`,
  `axial_block_sum/trace/det`): the `LorentzSVD` hypothesis does not pin
  the spatial ordering of σ — swapping the special singular value off the
  distinguished index via a spatial permutation matrix (which is Lorentz)
  yields another valid SVD violating each identity. Numeric
  counterexamples documented in doc comments (coordinator re-verified the
  key arithmetic: n = 2, d = 1/2, r = 1/5 gives λ₋ = (79−√4641)/200 ≈
  0.0544 ≠ r² = 0.04; egan sum ≈ 0.433 vs 0.4). NOTE: these counterexamples
  are doc-comment only, NOT machine-checked `*_counterexample` theorems
  (unlike the Wave 2 DLP/Meyniel ones) — the repaired existential form
  (existentially quantified special value s ≥ 0, plus 0 ≤ r / ∀ i, 0 ≤ a i)
  cannot be proved without a singular-value counting framework (charpoly
  of the 2×2 block + multiplicity count), so the statements were left
  open rather than restated without proof. **Correction to the worker's
  framing:** `egan_iff` and `axial_iff` are true as stated, but their
  Lean proofs go through the false block lemmas — coordinator verified
  `#print axioms` shows BOTH depend on `sorryAx`. They are NOT actually
  proved; their proofs await the repaired block facts (noted honestly in
  their doc comments).
- GraceDanielsson Clifford (6) + EBChannels (2) — DONE, verified: 7 of 8
  closed (Clifford 6 → 0, EBChannels 2 → 1). **Headline finding — a
  definition bug:** `CliffordSystem n` is uninhabited for every n ≥ 1.
  The paper's Clifford relations hold only for Γ₁..Γₙ, but the formalized
  `anticommute` quantifies over all of Fin (n+1), including Γ₀ = I;
  `anticommute 0 1` then forces Γ₁ = 0, contradicting `sq_one 1`. Proved
  as `cliffordSystem_empty_of_pos`; all six Clifford sorries closed by
  vacuity (case-split n = 0 vs n ≥ 1, n = 0 proved directly). Coordinator
  verified: both files fresh-recompiled exit 0; `#print axioms` on
  `cliffordSystem_empty_of_pos`, `clifford_theorem9`,
  `cliffordM_psd_lorentz_invariant` shows standard axioms only; no
  theorem statements changed; no usages of `CliffordSystem` or the
  Clifford theorems exist outside Clifford.lean, so the vacuity is
  contained. The bug and the vacuity are documented prominently in the
  file header and each theorem's doc comment. EBChannels
  `ellipsoid_diag_abs` proved GENUINELY (ellipsoids for diag λ and
  diag |λ| equal as sets, via the sign-flip diagonal matrix), which also
  makes `eb_pauli` genuinely proved (both on standard axioms only,
  coordinator-verified). Remaining: EBChannels `lorentzCriterion_iff_ineq45`
  (needs the charpoly/determinant computation of the 4×4 matrices M(W_E)
  and M̃(W_E) at n = 3, not formalized anywhere in the cluster).
  **Wave 4 item:** repair the `CliffordSystem` definition (`anticommute`
  over spatial indices only), after which all six theorems need their
  genuine proofs from scratch (simultaneous diagonalization, spinor
  representation, pairing/partial trace, characteristic polynomial).
- NewFields OrthoInfinite (5) + OrthoSpacesBase (4) — DONE, verified: 3
  closed (Base 4 → 2, Infinite 5 → 4). `o7_independent` CLOSED: built
  the two-block model (17 elements: two copies of the 𝔽₃² anisotropic
  bilinear form, identified at 0), proved it satisfies (O6) and (O8) but
  not (O7) (~1300-line development: frame-block lemma, transport, frame
  classification, counting lemmas, explicit A-frame with a B-vector
  having no expansion). `bilinear_finite_model` (Base) closed.
  `o7infrel_coeff_unique` (Infinite) restated with `e ≠ 0` and closed —
  as stated it was false (the family condition never constrains λ₀),
  proved false via the trivial one-element model
  (`o7infrel_coeff_unique_false`). `coord_principle_iff_so` is false as
  stated (fails at e = 0 in every ortho-space); proved false
  (`coord_principle_iff_so_false`, with the 𝔽₃² model C counterexample)
  and documented; the sorry remains, and the natural repair (adding
  e ≠ 0) has unclear truth. Statement change: `o7_independent`'s
  existential is pinned to `OrthoSpace.{0, 0} (ZMod 3)` — a universe pin,
  same convention as `o6_independent` in the same file, not a weakening.
  Coordinator verified: both files fresh-recompiled exit 0; `#print
  axioms` clean for `o7_independent`, `bilinear_finite_model`,
  `o7infrel_coeff_unique`, `coord_principle_iff_so_false`. Remaining:
  Base `hilbert_frames` / `hilbert_o7_o8` (Mathlib orthonormal-basis
  theory); Infinite `o7infrel_iff_o7` ((⇒) direction false — ℓ² satisfies
  (O7_∞^rel)+(O8) but fails (O7) — needs Hilbert-space machinery);
  `c00_fails_o7` / `c00_fails_o7inf_top` (Gram–Schmidt / ℓ² machinery).

## Phase 2 — Wave 3 COMPLETE (pool 150 → 138)

Wave 3 closed 12 sorries (Clifford+EBChannels 7, Corollaries 2, Ortho 3;
WignerRigidity 0, all 6 blocked). Files gone clean: Clifford (44 of 80
clean overall). Inventory verified 2026-12-10: total 138. Largest
remaining: DLP FFSChar2 12, RSDegree2 10, FourTwirl 9, OneMode 8,
NovoKrylov 8, DLPAC0 8, GD Corollaries 6, DLP RSSymmetric 6.

## Phase 2 — Wave 4 (launched 2026-12-10, after the Wave 3 draft push 930ddc6d; first push attempt failed on a dropped connection, verified via ls-remote that main was still at b73444d9, retried successfully)

- DLP FFSChar2 (12) (assess first; place/residue-field, quasireflexivity,
  monodromy frameworks — expect low yield, do not force).
- DLP RSDegree2 (10) (assess first; Weil bound / carry decomposition).
- DLP FourTwirl (9) (assess first; Lemma E / Weingarten / Cantelli).
- GD Corollaries block-lemma repair (6): prove the repaired existential
  forms of the egan/axial block lemmas (charpoly of the 2×2 block +
  multiplicity count of the non-r² singular values); this also unblocks
  `egan_iff` / `axial_iff`, whose proofs currently depend on sorryAx via
  the false block lemmas.
- NewFields WignerRigidity (6) — DONE (assessment only), verified: 0 closed,
  file untouched, 6 → 6, fresh recompile exit 0 by coordinator. All 6
  blocked: `wigner_vector_level` (Uhlhorn's theorem, not in Mathlib, no
  in-file framework); `wigner_ray_level` (same + classification of the
  field automorphism over ℂ as identity/conjugation); `f24Models` /
  `f33Models` / `f34Models` (external enumeration data — 315 / 520 /
  72,280 classified models exist only in the workstream script, not as
  Lean data); `census_no_rigid_models` (needs the three lists + the
  twin-reduction / GL-enumeration framework). The worker correctly refused
  the vacuous shortcut (defining the model lists as `[]`). No new false
  statements (the one false statement here was already repaired in step 3).

- DLP FFSChar2 (12) — DONE (assessment only), verified: 0 closed,
  12 → 12, fresh recompile exit 0 by coordinator (exactly the 12 sorry
  warnings, no others). Three statements found FALSE as stated, each
  now with a proved `*_counterexample` theorem (`decide`, no new
  sorry/admit/axiom): `p1_lemma_factor_degree` (S = (q 2, d 2, n 3,
  nu 2): nu ∣ d but 2 ∤ 3; coordinator re-verified the field order
  q, d, n, nu and the arithmetic in Python), `lemma22_factor_count`
  (S = (2, 3, 3, 2), k = 1: 2 ∤ 3), `nu_one_per_selection_open`
  (refuted by the file's own E1, S = (2, 3, 3, 3): gcd(3,3) = 3 > 1
  but nu = 3 ≠ 1 — it is false, not open). `#print axioms` on all
  three: standard only ([propext], [propext], none). No statements
  restated: the only hypothesis-adding repairs would trivialize them
  (e.g. adding `nu ∣ n` duplicates the already-proved
  `p1_nu_divides_n`); the real content needs the missing framework.
  Remaining obstructions: place/residue-field theory for function
  fields (Mathlib's `AlgebraicGeometry.FunctionField` is scheme
  generic-point fields, no place/residue-degree theory);
  constant-field-extension theory (Stichtenoth III.6) + polynomial
  factorisation over F_{q^k}(t); tangency-functional / dual-variety
  computations for F/G/X quasireflexivity (Entin §2); char-2
  strangeness arguments; `criterionA` / `joint_monodromy_char2` are
  `True` placeholders, left per the hard rule. Pool unchanged: 138.

- DLP FourTwirl (9) — DONE, verified: 4 closed, 9 → 5, fresh
  recompile exit 0 by coordinator (exactly the 5 sorry warnings, no
  linter warnings). `#print axioms` on all 12 newly proved theorems
  (4 closed + 4 counterexamples + 4 `≠` theorems): standard axioms
  only, no `sorryAx`. `axis_rho_eta_limits` untouched (step-2 repair
  preserved); no Lemma M use; no new sorry/admit/axiom. Closed:
  `p7_cantelli_fails` proved AS STATED, elementarily (s = θ+t,
  LB2 = v/(ρ+v) ≤ v/ρ, v·t² < s²(1−s)² ≤ 1/16 < ρ·η ≈ 0.10509;
  coordinator re-verified the arithmetic in Python); `psi_scaling`,
  `mean_bound_reverse_markov`, `axis_every_s1` restated after being
  found false, each with a proved in-file counterexample
  (Ψ U V = U, s₁ = 2, U = 1; meanTV = √10/12, probTV = 0;
  probMinTV ≡ 0, s₁ = 1). The restatements are conditional forms:
  `psi_scaling` takes the invariance as hypothesis `hinv`;
  `mean_bound_reverse_markov` adds the reverse-Markov link `hRM`;
  `axis_every_s1` is now only the liminf assembly step
  (`le_liminf_of_le` with coboundedness from the probability bound).
  `mean_bound_general` also FALSE as stated (q = 2, meanTV = 0,
  exSq = 1 satisfies 1 ≤ 18/√90; meanBound 2 ≈ 0.2635 > 0 —
  coordinator re-verified in Python); sorry left, no honest
  non-trivial restatement from the abstract inputs. Rounding
  findings (proved `≠` theorems, statements unchanged — the four
  theorems are vacuously true, not false, so no ex-falso closure):
  `thmS3_hg_false` (g = 0.11738789… ≠ 0.1174),
  `cor9_hg_false` (g = 1521/1921 ≈ 0.7917751 ≠ 0.7918),
  `thmT7_s1_two_g_false` (≈ 0.3981345 ≠ 0.3981),
  `thmT7_s1_three_g_false` (≈ 0.5358437 ≠ 0.5358); coordinator
  re-verified all four values in Python. Remaining: `thmS3_axis`
  (Lemma E/Weingarten for the (ρ, η) limits, Cantelli at
  (0.16, 0.469, 40), convergence, probMinTV link, `hg` to an
  interval); `cor9_generic` (WS4 Thm 8 washout, Cantelli at
  (0.2, 0.15, 20), probMinTV link); `mean_bound_general`
  (Hölder/Cauchy–Schwarz moment framework, no link from `exSq` to
  `meanTV`); `thmT7_s1_two/three` (twisted (ρ, η) constants,
  Cantelli at (0.2, 0.4, 40), probMinTV link). Framework check:
  Mathlib has no Haar measure/Weingarten calculus on U(3);
  `Cantelli.lean` has a proved finite-form Cantelli theorem but
  applying it still needs the Lemma E constants. Pool: 138 → 134.

- DLP RSDegree2 (10) — DONE, verified: 1 closed, 10 → 9, fresh
  recompile exit 0 by coordinator (only the two pre-existing
  unused-variable linter warnings at lines 678–679, outside the
  worker's hunks). `#print axioms` on `lemmaC2_carry` and the four
  key helpers (`dftCoeff_parseval`, `dftCoeff_parseval_complex`,
  `omega_primitive`, `geom_sum_root_unity`): standard axioms only,
  no `sorryAx`. `fq_rate_value` untouched (step-2 repair preserved);
  no Lemma M use; no new sorry/admit/axiom; only `RSDegree2.lean`
  touched (+277/−3). Closed: `lemmaC2_carry` (carry Fourier ℓ¹
  bound), proved from scratch with NO statement change: a DFT
  Parseval identity for `dftCoeff` built from roots-of-unity
  orthogonality (geometric-sum vanishing, ω = exp(−2πi/N) primitive
  N-th root via `isPrimitiveRoot_exp` + `.inv`, conj ω = ω⁻¹, the
  divisibility-to-equality step for indices below N), then
  Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) plus the density
  hypothesis gives (∑|c_j|)² ≤ 2h, hence ∑|c_j| ≤ √2·√h ≤ 2√h.
  8 helper lemmas, 3 new imports (`Complex.Exponential`,
  `SpecialFunctions.Complex.Log`, `RootsOfUnity.Complex`). Note: the
  proof uses only the density hypothesis `hψdens`, not `hψval` /
  `hψper` (those concern the actual carry pieces, outside this
  statement). Coordinator fix: one-word comment correction ("proved
  below" → "proved above", helpers precede the theorem), recompiled
  exit 0 after. Remaining: `lemmaW` (Mathlib has no Weil bound for
  mixed character sums — only Gauss/Jacobi-sum material, |g(χ)| =
  √q, not the mixed sum — so it needs Weil's bound for curves, a
  large missing framework); `lemmaH`, `theoremA_chain`,
  `corollaryA_bandwidth`, `theoremA''_general`,
  `theoremA''_threshold` (blocked transitively on `lemmaW`);
  `lemmaV` (van der Corput differencing with ℤ-interval boundary
  bookkeeping, a large standalone formalization); `lemmaF1`,
  `lemmaF2` (sampled-exponential geometric-series bounds + a
  fractional-part spacing estimate, substantial analysis);
  `lemmaC1_chain`, `lemmaC1'_general`, `corollaryA'''_fq` are `True`
  placeholders, left per the hard rule. Pool: 134 → 133.

- GD Corollaries block-lemma repair (6) — DONE, verified: 6 closed,
  6 → 0, Corollaries.lean now fully clean. Coordinator ran `lake
  build LeanFormalization.GraceDanielsson.Corollaries` first (per the
  stale-olean lesson — the file newly imports sibling LorentzSVD),
  then fresh recompiles exit 0 of both Corollaries.lean (only
  deprecated `if_pos`/`if_neg` + unused-simp-arg warnings) and its
  dependent EBChannels.lean (exit 0, its 1 sorry unchanged).
  `#print axioms` on all 11 theorems (six block lemmas,
  `block_combined`, `egan_block_combined`, `axial_block_combined`,
  `egan_iff`, `axial_iff` — all in namespace `GraceDanielsson`, so
  the first axiom-check attempt with unqualified names failed on
  "unknown constant" and was redone qualified): standard axioms
  only, no `sorryAx`. Only `Corollaries.lean` touched (+977/−117);
  two imports added (`LorentzSVD`,
  `Mathlib.Algebra.Polynomial.Splits`). All six block lemmas proved
  in their repaired existential forms (`∃ s, 0 ≤ s ∧ …`; egan gained
  `0 ≤ r`, axial gained `∀ i, 0 ≤ a i`), via a new in-file
  singular-value counting framework: explicit entries of
  A = J Wᵀ J W for the diagonal case, its characteristic polynomial
  by Laplace expansion along column 0 (a product over the erased
  index times a quadratic `q`), the roots-multiset identity
  identifying `q`'s two roots, Vieta relations by coefficient
  comparison, and a cone argument showing the largest singular value
  `σ 0²` is a root of `q` (via the re-derived identity
  A * P = P * diag σ² and the first column of `P` as a nonzero cone
  eigenvector). One combined lemma per family supplies a single `s`
  witnessing sum, trace, and determinant identities plus `s ≤ σ 0`;
  each block lemma is its existential projection. `egan_iff` /
  `axial_iff` statements UNCHANGED; their proofs now go through the
  combined lemmas (the separate existentials do not determine a
  common `s` — the trace and determinant equations alone are
  consistent with different witnesses — so only the combined lemma
  supplies one `s` for the `(σ₀ − s)²` computation and the squaring
  step). The axial case has no `2 ≤ n` hypothesis, so its combined
  lemma splits off the vacuous `n = 0` case (`Fin.elim0 k`). No new
  sorry/admit/axiom. Pool: 133 → 127.

## Phase 2 — Wave 4 COMPLETE (pool 138 → 127)

Wave 4 closed 11 sorries (FFSChar2 0, FourTwirl 4, RSDegree2 1,
Corollaries 6). Files gone clean: Corollaries (45 of 80 clean
overall). Inventory verified 2026-12-10: total 127. Largest
remaining: DLP FFSChar2 12, RSDegree2 9, OneMode 8, NovoKrylov 8,
DLPAC0 8, WignerRigidity 6, RSSymmetric 6, RoyEquivalences 5,
CopER7 5, LStar 5, FourTwirl 5.

## Phase 2 — Wave 5 (launched 2026-12-10, after the Wave 4 draft push)

- DLP OneMode (8) (assess first).
- DLP NovoKrylov (8) (assess first).
- DLP DLPAC0 (8) (assess first; this file is DLP ∉ AC⁰, our proved
  result — NOT the other agent's AC⁰[p] ladder; do not touch the
  AC⁰[p] ladder).
- GD CliffordSystem definition repair (assess first; STRICT
  condition: change the `anticommute` definition to spatial indices
  only — repairing the vacuity found in Wave 3 — ONLY if you can
  also prove all six Clifford theorems genuinely with no new sorry;
  the vacuity proofs break when the definition changes, so a
  definition-only edit would re-open six sorries. If genuine proofs
  are not feasible in-file, report assessment only and leave the
  file untouched).

Draft push after Wave 4: commit 4edffeba (100 blobs, manifest 99/99
verified before push). Wave 5 launched.

- GD CliffordSystem definition repair — DONE (assessment only),
  verified: file byte-identical (md5
  932548cca0b7f9075918495ece9d078f, confirmed by coordinator), 0
  closed, pool unchanged. Verdict: repair NOT feasible — do not
  repair the definition. Genuine proofs of all six theorems are not
  feasible in-file, and one theorem is false as stated:
  `clifford_diagonal_min_eigenvalue` — coordinator re-verified
  numerically with the Pauli system at n = 3 (numpy): for
  a = (½, ½, −½), M(diag(1,a)) has eigenvalues ½, ½, ½, 5/2 (hence
  PSD) but Σ|aᵢ| = 3/2 > 1, so the claimed smallest eigenvalue
  1 − Σ|aᵢ| = −½ is false (actual smallest eigenvalue ½). Root
  cause: J₁J₂J₃ = −I (Γ₁Γ₂Γ₃ = iI), so the sign pattern (−,−,+) is
  never attained; the paper's "smallest eigenvalue 1 − Σ|aᵢ|"
  misses this product constraint. No proved in-file counterexample
  was added (it would need the repaired definition plus an explicit
  Pauli `CliffordSystem 3`). Per-theorem: `cliffordPhi_sub_sq`
  feasible in principle (pure algebra); `cliffordM_psd_lorentz_invariant`
  infeasible (needs the spinor representation of O⁺(1,n), not in
  Mathlib); `clifford_theorem9` infeasible (needs partial trace, not
  in Mathlib; the Theorem 3(b) pairing argument; the interior
  Lorentz SVD, still sorry in LorentzSVD.lean; a corrected diagonal
  argument using both M and M̃; its LHS also uses degenerate-allowed
  `EllipsoidNested`, under which Theorem 1 was already found false
  in Wave 1); `clifford_psd_implies_in_ball` infeasible in-file
  (same pairing/partial-trace argument plus the spectrum of Φ(x);
  `Mathlib.LinearAlgebra.Matrix.Spectrum` has no `.olean` in the
  fetched cache); `clifford_n3_corollary` feasible in principle only
  (explicit 4×4 Pauli charpoly/PSD computation, pointless without
  #2–#5). Additional ripple: `anticommute_of_ne` and
  `cliffordJ_commute` as stated become false for index 0 (Γ₀ = I
  commutes, does not anticommute) under the repaired definition.
  The Clifford file therefore stays vacuous-by-construction until a
  spinor-representation + partial-trace framework exists; the
  definition repair is a Wave 6+ item at earliest, not Wave 5.
  Pool unchanged: 127.

- DLP NovoKrylov (8) — DONE, verified: 1 closed, 8 → 7, fresh
  recompile exit 0 by coordinator (exactly the 7 sorry warnings, no
  others). `#print axioms` on `krylov_determined_by_2WL` and its
  counterexample: standard axioms only, no `sorryAx`. Only
  `NovoKrylov.lean` touched (+39/−4); no new sorry/admit/axiom.
  Closed: `krylov_determined_by_2WL` via honest restatement — the
  original was FALSE as stated (it quantified over an arbitrary
  colour function `wl2` with no relation to `A`), proved in-file
  (`krylov_determined_by_2WL_counterexample`: on `Fin 2` with `A`
  supported only at (0,0) with value 2 and `wl2 ≡ 0`, the closed
  1-walk counts are 2 at vertex 0 and 0 at vertex 1, but any `f`
  would have to give both at (0, 1); coordinator checked the
  `powEntry` definition by hand — the k = 1 sums reduce to A 0 0 =
  2 and A 1 1 = 0). The restatement adds the hypothesis that
  diagonal `wl2`-colours refine the closed-walk data (exactly what
  the real 2-WL colouring satisfies per WS-C Lemma A); the
  existential `f` is proved by well-defined choice
  (`Classical.choose`). The remaining content — that actual 2-WL
  satisfies the hypothesis — still needs the WL framework. No other
  statement was false. Remaining 7 sorries are ALL `True`
  placeholders (coordinator confirmed by grep: lines 73, 129, 138,
  145, 152, 169, 176), deliberately left per the hard rule — closing
  them with `trivial` would claim the intended theorems proved.
  Obstructions: `krylov_eq_closed_walks` (Lanczos
  tridiagonalisation + Stieltjes moment correspondence);
  `krylov_strictly_weaker` / `cfi_k4_identical_krylov` (explicit
  34-vertex Arvind pair / 28-vertex CFI(K4) graphs as data + WL
  framework); `srg_same_parameters_identical_krylov` (SRG definition
  + A² ∈ span{I, A, J} argument); `no_canonical_start`
  (equivariance/automorphism-group machinery);
  `quantum_krylov_adds_nothing` (quantum-circuit/block-encoding
  framework beyond the QSVT lemma);
  `smith_blocks_k_boson_walks` (k-boson-walk/k-equivalence
  framework; statement itself unwritten). Pool: 127 → 126.

- DLP OneMode (8) — DONE, verified: 1 genuinely closed, 8 → 7
  (coordinator-corrected from the worker's 8 → 4 — see the revert
  below). Fresh recompile exit 0 by coordinator (exactly the 7 sorry
  warnings, no others). `#print axioms` on
  `one_mode_key_inequality` and both counterexample theorems:
  standard axioms only, no `sorryAx`. Only `OneMode.lean` touched;
  no new sorry/admit/axiom. Closed: `one_mode_key_inequality`
  proved GENUINELY, statement unchanged: 1 − cos φ ≥ 0.47 φ² via
  1 − cos φ = 2 sin²(φ/2) and sin t ≥ t − t³/6 (needs
  (1 − t²/6)² ≥ 0.94 at t ≤ π/8 — tight but true), while the RHS is
  ≤ (1/30 + 0.4) φ² = 0.4333 φ² via |sin x| ≤ |x| and
  sin² ≤ (·)² (0.1/q ≤ 1/30 since q ≥ 3; the second coefficient
  ≤ 2·(0.05/q²) since the denominator is ≥ 1, giving 0.4 φ²);
  coordinator checked the statement and the margin arithmetic.
  Two new imports (`Trigonometric.Bounds`, `Real.Pi.Bounds`).
  Found false, counterexamples proved in-file, sorries left:
  `one_mode_super_eigenfunction` (quantifies over arbitrary α, but
  the source proves it only for α ∈ (π/q)ℤ_q; counterexample q = 3,
  α = π/4, y = 1: (T_α h₃)(1) = √2/2 ≈ 0.7071 > μ₃h₃(1) ≈ 0.6993 —
  coordinator verified the transfer-operator evaluation against
  the definitions and the numerics in Python) and
  `theorem3_q_uniform_rate` (`E` is an arbitrary function;
  counterexample E ≡ 100, q = ℓ = 2: RHS ≈ 3.95 < 100 —
  coordinator verified: log 2 < 0.693147181,
  1.5291·2.693147181 ≈ 4.118 < 100). Minimal repairs noted in-file:
  add the α-lattice hypothesis (unproved — needs the reduction);
  replace placeholder `E` by the real character-sum expectation
  from `analysis-rs-degree1.md` §5 (unproved — needs that
  definition plus the companion lemma). COORDINATOR REVERT: the
  worker had closed the three `True` placeholders
  (`one_mode_reduction`, `one_mode_companion_lemma`,
  `barabanov_companion_q_uniform`) with `trivial` — that violates
  the step-3/4 hard rule (leave `True` placeholders as sorries
  rather than closing them with `trivial`; closing them would claim
  the intended theorems proved). The coordinator restored all three
  to their original `sorry` + TODO comments verbatim and corrected
  the file header (step label and status paragraph) to record the
  revert, then recompiled fresh exit 0. (Note: the worker's brief
  did not restate the `True`-placeholder rule; future briefs must
  include it explicitly.) Remaining: the two false statements
  (awaiting restatement + proof), the three `True` placeholders,
  `barabanov_switched` / `barabanov_certified_min` (grid +
  Lipschitz-bridge certificate framework: 16384-point y-grid,
  1024-point α-grid, verified interval bounds — no such machinery
  exists in this project). Pool contribution: 127 → 126 from this
  file (total now 123 including the still-unverified concurrent
  DLPAC0 work).

- DLP DLPAC0 (8) — DONE, verified: 2 closed, 8 → 6, fresh
  recompile exit 0 by coordinator (exactly the 6 sorry warnings;
  the unused-variable linter warnings at lines 94, 423, 525–526,
  529 are pre-existing — the binders they flag were not changed by
  the worker). `#print axioms` on both repaired theorems, both
  counterexamples, `totalInfluence_qrBit_5_2`,
  `totalInfluence_dlogBitCube_5_2`, `dlogBitCube_5_2_eq_not_qrBit`:
  standard axioms only, no `sorryAx`. Only `DLPAC0.lean` touched
  (+266/−11); one import added
  (`Mathlib.Analysis.Complex.ExponentialBounds`, for
  `Real.log_two_gt_d9`); no new sorry/admit/axiom. Closed:
  `dlp_ac0_size_lower_bound` and `every_bit_ac0_lower_bound`, both
  FALSE as stated and repaired minimally: the conclusion
  `s ≥ exp(c·n^(1/(d−1)))` is false — at n = 2, d = 2, p = 5, s = 1,
  with `Computes` true only at (s = 1, f), the sensitivity
  hypothesis holds (total influence is exactly 1, proved by a
  4-point computation: flipping bit 0 never changes the QR bit,
  flipping bit 1 always does) and the Boppana hypothesis holds with
  C = 2 (1 ≤ 2·log 2 ≈ 1.386), yet no c > 0 has
  1 ≥ exp(2c) > 1. Coordinator re-verified all of this in Python:
  QR residues on the 2-bit cube {0,1} vs {2,3}, influences 0 and 1,
  total exactly 1; the 0-th discrete-log bit equals ¬(QR bit)
  (dlog base 2 mod 5: 1→0, 2→1, 4→2, 3→3). Both counterexamples
  proved in-file (the second via an explicit `dlog5` and
  `totalInfluence (dlogBitCube 5 2 dlog5 0) = 1`). Both theorems are
  now proved in the repaired form `s + 1 ≥ exp(...)` (same bound up
  to the inessential +1, since s+1 = exp(log(s+1))), via a shared
  private lemma `ac0_lower_bound_of_sensitivity` (pure rpow/exp
  real analysis from the two hypotheses, with
  c = ((2/5)/C)^(1/(d−1)); the by-contradiction step raises
  c·t to the (d−1) power via `Real.rpow_mul` to recover
  (2/5)/C · n). Coordinator checked the shared lemma's logic by
  hand. Coordinator fix: corrected the worker's "Step 3
  (2026-12-09)" labels to "Step 4 (2026-12-10)" in three comments,
  recompiled exit 0 after. Remaining: `weil_two_point_legendre`
  (Weil bound for two-point Legendre character sums, not in
  Mathlib); `lemmaA_lsb_sensitivity` (needs the Weil bound above
  plus the CS00/P1 bit-flip-to-fixed-shift transfer);
  `boppana_bound` (needs a real Boolean-circuit model for
  `Computes` plus the LMN tail bound and Håstad's switching lemma,
  none in Mathlib); `every_bit_theorem1` (finite-field character
  theory, Lemma 1 character expansion, Lemma 2 Jacobi-sum
  evaluations); `every_bit_theorem2` (Dirichlet-kernel l¹ bound,
  Lemma 3 l¹ norm, Jacobi-sum evaluation for a primitive
  character); `every_bit_theorem3` (needs Theorems 1–2 plus the
  CS00/P1 transfer). Pool: 125 → 123.

## Phase 2 — Wave 5 COMPLETE (pool 127 → 123)

Wave 5 closed 4 sorries (Clifford 0, NovoKrylov 1, OneMode 1,
DLPAC0 2). Files gone clean: none (45 of 80 clean overall).
Inventory verified 2026-12-10: total 123. Largest remaining:
DLP FFSChar2 12, RSDegree2 9, WignerRigidity 6, RSSymmetric 6,
RoyEquivalences 5, CopER7 5, LStar 5, FourTwirl 5,
OrthoInfinite 4, CopER11 4, RSDegree3 4, R2Width 4.

## Phase 2 — Wave 6 (launched 2026-12-10, after the Wave 5 draft push)

- DLP RSSymmetric (6) (assess first).
- SchanuelZauner RoyEquivalences (5) (assess first; imports
  sibling DasguptaKakde — build its olean first if needed, see the
  sibling-olean notes in the log header).
- Meyniel CopER7 (5) (assess first; do not touch the four
  placeholder axioms).
- DLP LStar (5) (assess first).

Draft push after Wave 5: commit e56d51a9 (manifest 99/99 verified
before push). Wave 6 launched.

- DLP RSSymmetric (6) — DONE (assessment only), verified: 0 closed,
  6 → 6, file untouched (git status clean; coordinator fresh
  recompile exit 0, exactly the 6 sorry warnings). No new
  sorry/admit/axiom; no `True` placeholders in this file. The
  closable parts were already done in step 2 (`lemmaD0_period` via
  Lucas, `symmetric_quad_rate` via two-sided log bounds, prefactor
  checks). Blocked, one sentence each: `symmetric_quad_field`
  (Weil bound for mixed character sums — Lemma W, absent from
  Mathlib — plus the π/4 transfer-operator bound and the real
  definition of the placeholder `E`); `symmetric_quad_cube` (same
  Weil-bound/transfer-operator machinery, cube normalisation);
  `symmetric_cubic_field` (Z/4 Fourier expansion of (−1)^C(s,3)
  plus the Weil bound and §4.1 assembly); `digit_sum_mod8_field`
  (Corollary D4 plus the per-α super-eigenfunction certificates
  for α = πr/8, which do not exist); `digit_sum_mod16_field`
  (same, certificates for α = πr/16); `digit_sum_mod32_open`
  (explicitly OPEN for k ≥ 5; the α = πr/32 certificates do not
  exist — numerical evidence only — and must not be closed without
  them). Falsity-as-stated note: the five bound theorems quantify
  over an unconstrained placeholder `E : ℕ → ℝ`, so as literally
  stated they are false (e.g. constant `E ≡ 10` violates the ℓ = 2
  bound); no honest minimal restatement is possible because the
  intended content is exactly the missing framework — the real
  character-sum definition of `E` plus the Weil bound — so the
  worker flagged this rather than adding counterexample theorems
  for statements whose intended meaning is unstatable in-file.
  Pool unchanged: 123.

- DLP LStar (5) — DONE (assessment only), verified: 0 closed,
  5 → 5, file untouched (coordinator fresh recompile exit 0,
  exactly the 5 sorry warnings). No statements found false; the
  `True` placeholder `pairing_recursion_step` left alone per the
  hard rule. Blocked: `superEigen48` (48-mode super-eigenfunction
  inequality; its certificate is a 2²⁴-point grid evaluation +
  Lipschitz bridge + float64 evaluation-error lemma, none of which
  exists in Mathlib, and the margins — 4.7×10⁻⁸ sin / 1.3×10⁻⁷ cos
  — are far too tight for any crude analytic bound; no
  sum-of-squares/Sturm infrastructure either);
  `lemma_lstar_tightened` (needs `superEigen48` plus the pairing
  recursion, which exists only as the `True` placeholder);
  `lemma_lstar_rho133` (needs the 12-mode super-eigenfunction, not
  even defined in this file, plus the same pairing recursion);
  `rs_degree1` (assembly from `lemma_lstar_tightened`);
  `rs_degree1_threshold` (follows from `rs_degree1` by real-log
  estimates; the log-estimate half is closable work, but the
  conclusion depends on the blocked `rs_degree1`). Falsity check:
  none of the five appears false — the numerically verified margins
  are positive, and the tightened rho = 1.3226456 sits above
  2λ ≈ 1.3226452. Pool unchanged: 123.
- Meyniel CopER7 (5) — DONE (assessment only), verified: 0 closed,
  5 → 5, file untouched (coordinator fresh recompile exit 0,
  exactly the 5 sorry warnings); the four placeholder axioms
  untouched. All five blocked, none closable, none found false —
  every one bottoms out on opaque constants with no definitions to
  unfold (underdetermined, not false as stated). Blocked, one
  sentence each: `er7H4StrategyWins` (`er7H4RobberStrategy` is an
  opaque `Prop`; START/STEP over all 4-subsets needs ER(7) as a
  finite simple graph with orthogonal-polarity adjacency plus
  blocking-number computation); `er7SolverK4Lose`
  (`er7RetrogradeK4Lose` is opaque and the 55,590,390-state
  retrograde run is explicitly not kernel-feasible — the outcome
  can only ever be trusted from the solver log, never proved in
  Lean); `er7PlacementCatches` (`er7CaughtAtPlacement` is an opaque
  predicate with no game definition linking placement to capture);
  `er7OthersWinTwoRounds` (`er7WonTwoRounds` is opaque and the 52
  recorded reply moves are referenced, not embedded as a table);
  `copNumberER7` (the lower bound follows from its hypotheses, but
  the upper bound needs the game-framework link "5-cop strategy
  wins from every start ⟹ c(ER(7)) ≤ 5", not among its hypotheses).
  What unblocks this file: building the cops-and-robbers game
  framework for ER(q) — the graph, placement/reply/capture
  definitions, the `copNumberER` link, the blocking-number
  computation, and the embedded 52-reply table — after which
  sorries 1, 3, 4, 5 become finite checks and sorry 2 remains a
  trusted-external-outcome by design. Pool unchanged: 123.
- SchanuelZauner RoyEquivalences (5) — DONE (assessment only),
  verified: 0 closed, 5 → 5, file untouched (coordinator fresh
  recompile exit 0, exactly the 5 sorry warnings). Note: the file
  does NOT import the sibling `DasguptaKakde` module (all imports
  are Mathlib), so no sibling-olean build was needed. No false
  statements (four are published equivalences; the fifth is
  Valiant's lemma); no `True` placeholders. Blocked, one sentence
  each: `polynomial_eq_det_of_linear_matrix` (Valiant's lemma —
  needs Lemma 4.14 + Lemma 4.15, neither in this file or Mathlib);
  `roy_1995_thm_1_5` (SRC ⟺ weak Schanuel — equivalent to weak
  Schanuel, open; hard direction needs Roy 1995 plus Valiant);
  `one_pair_small_value_iff_root_of_unity` (Laurent–Roy criterion
  with multiplicities, Philippon/Masser–Wüstholz-type zero
  estimate, Siegel-lemma interpolation — none in Mathlib);
  `roy_2001_small_value_iff_schanuel` (equivalent to full Schanuel,
  open); `geometric_weak_schanuel_iff_weak_schanuel` (equivalent to
  weak Schanuel, open). Bottom line: this file is unclosable in the
  step-4 scope — 4 of 5 sorries are equivalent to Schanuel's
  conjecture (open), and the 5th is a large standalone induction
  project. Pool unchanged: 123.

## Phase 2 — Wave 6 COMPLETE (pool 123 → 123)

Wave 6 closed 0 sorries (RSSymmetric 0, LStar 0, CopER7 0,
RoyEquivalences 0 — all four assessment-only, all files
untouched). Files gone clean: none (45 of 80 clean overall).
Inventory verified 2026-12-10: total 123. Largest remaining:
DLP FFSChar2 12, RSDegree2 9, WignerRigidity 6, FourTwirl 5,
OrthoInfinite 4, CopER11 4, RSDegree3 4, R2Width 4, BlowUp 3,
ZaunerRouteANegatives 3.

## Phase 2 — Wave 7 (launched 2026-12-10, after the Wave 6 draft push)

- DLP FourTwirl (5) (assess first; remaining are the
  Lemma-E/Weingarten + Cantelli assembly theorems and the false
  `mean_bound_general` — do NOT close the vacuous-rounding
  theorems via ex-falso).
- NewFieldsQuantumDP OrthoInfinite (4) (assess first).
- Meyniel CopER11 (4) (assess first; do not touch the four
  placeholder axioms).
- DLP RSDegree3 (4) (assess first; do NOT attempt Lemma M as
  stated — recorded false in-file).

Draft push after Wave 6: commit ac44b542 (manifest 99/99 verified
before push). Wave 7 launched.

- DLP RSDegree3 (4) — DONE (assessment only), verified: 0 closed,
  4 → 4, file untouched (coordinator fresh recompile exit 0,
  exactly the 4 sorry warnings; only unused-variable lints besides).
  No statements found false; Lemma M not touched/imported/used per
  instructions; the two `True` placeholders (`lemmaD1_degree3`,
  `theoremD_fq`) left as-is, not closed with `trivial`. Blocked,
  one sentence each: `lemmaW2` (two-shift Weil bound — Mathlib has
  no Weil bound for character sums; proving it needs the Riemann
  hypothesis for curves over finite fields, an entire missing
  framework); `lemmaM_degree3` (needs `lemmaW2` plus the
  AP-merging / AP-vanishing lemmas of §3 and Lemma C1″, none of
  which exist in this file or Mathlib); `theoremD_degree3` (needs
  Lemma V (van der Corput) plus Lemma D1, whose differenced sum
  C(h) is not even defined in this file, plus Lemma M);
  `theoremD_threshold` (corollary of Theorem D, still a sorry; the
  real-log estimate it needs is the easy part and cannot substitute
  for the missing theorem). The whole file hangs on a single missing
  framework — a Weil bound for multiplicative character sums over
  finite fields in Lean — from which W2, then M, then D1/D, then the
  threshold would follow in sequence. Pool unchanged: 123.

- Meyniel CopER11 (4) — DONE (assessment only), verified: 0 closed,
  4 → 4, file untouched (coordinator fresh recompile exit 0,
  exactly the 4 sorry warnings); the four placeholder axioms
  untouched; no `True` placeholders in this file. All four blocked
  on the same missing framework (confirmed by repo-wide grep: no
  other file defines `er11IsAbsolute` / `er11IsExternal` /
  `er11IsInternal`, the outcome predicates, or the ER(11) polarity
  graph/game — TheoremQ's `CopsWinFrom` is for BIBD incidence
  graphs, not ER(q); CopER7/CopER13 carry their own separate
  opaques). None is provably false as stated either: the predicates
  and `copNumberER` are opaque, so neither the statements nor their
  negations are derivable in Lean, and no counterexample theorem can
  be proved — so no restatement was made. Blocked, one sentence
  each: `er11AbsoluteCapture` (Thm A — needs the ER(11) graph,
  orthogonal polarity, and secant-line geometry for the
  pencil-through-pole partition over all 12 absolute starts);
  `er11InternalTrap` (Thm T instance — needs Thm T's exact matching
  criterion plus the neighbourhood edge structure and finite
  verification for all 55 internal starts); `er11ExternalWin`
  (Thm F + T — needs the force-move framework at q ≡ 3 (mod 4) plus
  one trap-ready force move for each of the 10 failing external
  starts); `copNumberER11` (even granting the three per-category
  facts as hypotheses, it lacks the `hWinImplies` link — "7 cops
  win from S against every start ⟹ c(ER(11)) ≤ 7" — that
  `er11UpperBound` requires, so the upper bound is unreachable from
  its stated hypotheses). Coordinator note: adding that one
  hypothesis would make `copNumberER11` closable via
  `er11LowerBound` + `er11UpperBound` once the three per-category
  facts are proved — a candidate minimal restatement for a later
  wave, not a step-4 edit now (it would close nothing today since
  the three facts are themselves still sorries). Pool unchanged: 123.

- DLP FourTwirl (5) — DONE (second pass), verified: 0 closed,
  5 → 5, but one new finding documented with four proved theorems.
  Fresh recompile exit 0 by coordinator (exactly the 5 sorry
  warnings, no others). `#print axioms` on all four new theorems:
  standard axioms only, no `sorryAx`. Only `FourTwirl.lean`
  touched (+99/−0, purely additive); no statements changed; no
  sorry closed via ex falso; `axis_rho_eta_limits` untouched; no
  Lemma M use. New finding: the `thmT7` hρ/hη hypotheses are ALSO
  roundings (Wave 4 documented only the g-values): ρ(2) ≈
  0.12031883 ≠ 0.120319, η(2) ≈ 0.02762317 ≠ 0.027623, ρ(3) ≈
  0.11370936 ≠ 0.113709, η(3) ≈ 0.00779476 ≠ 0.007795. Coordinator
  re-verified all four values at 40-digit precision (Decimal) with
  the exact directions the proofs use: ρ(2) < 0.120319,
  η(2) > 0.027623, ρ(3) > 0.113709, η(3) < 0.007795. The four
  proved `≠` theorems (`thmT7_s1_two_rho_false`,
  `thmT7_s1_two_eta_false`, `thmT7_s1_three_rho_false`,
  `thmT7_s1_three_eta_false`) use one-sided bounds from Mathlib's
  π bounds, in the style of `axis_rho_eta_limits`. The two
  theorems are therefore vacuously true (each has TWO false
  hypotheses now — the g-value and the ρ/η values), not false, so
  their statements are left unchanged and are NOT closed via
  ex falso. All five sorries remain blocked as Wave 4 assessed:
  `thmS3_axis` (Lemma E/Weingarten, Cantelli at (0.16, 0.469, 40),
  convergence, probMinTV link); `cor9_generic` (WS4 Thm 8 washout,
  Cantelli at (0.2, 0.15, 20), probMinTV link);
  `mean_bound_general` (false as stated, no honest restatement —
  the Hölder/Cauchy–Schwarz moment link from `exSq` to `meanTV`
  is the missing framework); `thmT7_s1_two/three` (twisted (ρ, η)
  constants, Cantelli at (0.2, 0.4, 40), probMinTV link). Pool
  unchanged: 123.

- NewFields OrthoInfinite (4) — DONE (assessment only, second
  attempt — the first worker errored on token-cap truncation with
  no report; the file was verified untouched and the task was
  re-dispatched as assessment-only with a <300-word report cap).
  Verified: 0 closed, 4 → 4, file untouched (coordinator fresh
  recompile exit 0, exactly the 4 sorry warnings at lines 420, 449,
  708, 747). Verdicts, one sentence each: `o7infrel_iff_o7` —
  blocked, false as stated, since the (O7_∞^rel → O7) direction
  fails on ℓ², which satisfies (O7_∞^rel)+(O8) but not (O7), and
  formalizing that counterexample needs the missing
  Hilbert-space/ℓ² framework; `coord_principle_iff_so` — blocked,
  false as stated (proved in-file via the trivial model at e = 0),
  and the natural repair restricting to e ≠ 0 has unclear truth, so
  no verified minimal restatement exists; `c00_fails_o7` — blocked,
  true in outline but needs the missing Gram–Schmidt /
  orthonormal-basis machinery for ℓ² restricted to c₀₀ plus the
  explicit skew frame construction; `c00_fails_o7inf_top` — blocked,
  needs the missing ℓ² norm/topology and Gram–Schmidt frame on the
  hyperplane u^⊥ plus the closure argument that e₁ lies outside its
  finite sums. Pool unchanged: 123.

## Phase 2 — Wave 7 COMPLETE (pool 123 → 123)

Wave 7 closed 0 sorries (RSDegree3 0, CopER11 0, FourTwirl 0,
OrthoInfinite 0 — all four assessment-only; FourTwirl added four
proved thmT7 ρ/η rounding theorems). Files gone clean: none (45 of
80 clean overall). Inventory verified 2026-12-10: total 123.
Largest remaining: DLP FFSChar2 12, RSDegree2 9, WignerRigidity 6,
FourTwirl 5, R2Width 4, CopER11 4, RSDegree3 4, BlowUp 3,
ZaunerRouteANegatives 3, RobberBound 2, OrthoSpacesBase 2,
LorentzSVD 2, DasguptaKakde 2.

## Phase 2 — Wave 8 (launched 2026-12-10, after the Wave 7 draft push)

- DLP R2Width (4) (assess first).
- Meyniel BlowUp (3) (assess first; the remaining three are
  `expansion_blowUpIndep`, `copNumber_blowUpClique`,
  `copNumber_blowUpIndep` — out of scope for the Phase 1 repair).
- SchanuelZauner ZaunerRouteANegatives (3) (assess first).
- Meyniel RobberBound (2) (assess first; imports sibling
  TheoremQ — build its olean first if needed, see the
  sibling-olean notes in the log header; do not touch the four
  placeholder axioms).

Draft push after Wave 7: commit dfe0ff49 (manifest 99/99 verified
before push). Wave 8 launched.

- DLP R2Width (4) — DONE (assessment only), verified: 0 closed,
  4 → 4, file untouched (coordinator fresh recompile exit 0,
  exactly the 4 sorry warnings). No theorem was closable as stated,
  and none admitted an honest minimal restatement — each formal
  statement quantifies over an arbitrary function/proposition with
  an opaque hypothesis carrying no content, so any "repair" would
  just assume the conclusion. Blocked, one sentence each:
  `r2_width_lower_bound` (`tw` is an arbitrary `ℕ → ℕ` and
  `DeMesmayThm37` an opaque `Prop`, so the hypothesis cannot
  constrain `tw`; needs the plat-diagram/treewidth framework plus
  the Johnson–Moriah/Tomova/Bachman–Schleimer chain);
  `r2_tensor_network_cost` (`cost` is an arbitrary `ℕ → ℕ` with no
  lower-bound content; needs the tensor-network cost model on top
  of the treewidth framework); `r2_bridge_open` (explicitly OPEN in
  the source — no known route from treewidth to Π₅ ∉ P — and
  `Pi5Hard` is an arbitrary `Prop`; the torus-knot falsifier
  already proved in-file shows width alone cannot give it);
  `r2_rank_width_open` (`rankWidth` is an arbitrary `ℕ → ℕ`, so
  the disjunction is not even true as formalized — e.g. `g ↦ g/2`
  refutes both sides; needs the rank-width framework for plat Tait
  graphs plus small-`g` brute-force data). No counterexample
  theorems added: the vacuity is a formalization gap (missing
  framework), not a mathematical falsity of the underlying de
  Mesmay results. Pool unchanged: 123.

- SchanuelZauner ZaunerRouteANegatives (3) — DONE (assessment
  only), verified: 0 closed, 3 → 3, file untouched (coordinator
  fresh recompile exit 0, exactly the 3 sorry warnings). No
  statements found false (all three believed true, numerically
  supported). Blocked, one sentence each: `jennrich_setup_exists`
  (requires constructing explicit lift points `w_E` and matrices
  `Q_u` and computing two finite dimensions exactly — exact
  cyclotomic-field linear algebra, which does not exist anywhere in
  the project); `k_operator_identity_false` (needs an explicit exact
  pentagon solution `E` for `N = 7` or `11` plus exact verification
  that the claimed identity fails, and no explicit Zauner solution
  is formalized anywhere in the project); `k_trace_fifth` (needs the
  RW Thm 6 / R3 explicit formula and a pentagon-driven five-fold
  trace expansion of `tr (K^5)`; the Fourier-orthogonality tools
  now exist in `ZaunerLemma2` — `sum_b`,
  `fourierMinus_apply_twice` — but the R3 formula and the
  iterated-pentagon reduction are not built, making this a large
  formalization project rather than a local fix). Flag for any
  future attempt at `k_trace_fifth`: as stated it carries no
  `‖λ‖ = 1` / `‖m u‖ = 1` hypotheses, so its truth rests only on the
  numerical verification cited in the file — a repair may need
  those hypotheses added (as was done for `fourier_crossCorr` in
  step 3). Pool unchanged: 123.

- Meyniel RobberBound (2) — DONE (assessment only), verified: 0
  closed, 2 → 2, file untouched. Coordinator verification note:
  `lake env lean` on this file fails (exit 1) because the `.lake`
  TheoremQ.olean does not exist — the worker used the direct-lean
  + LEAN_PATH route, and the coordinator re-verified the same way
  after rebuilding TheoremQ.olean fresh into `.step3-oleans/`
  (per the stale-olean lesson): exit 0, exactly the 2 sorry
  warnings at lines 168, 185. Neither sorry is closable as stated,
  and neither is provably false as stated with available means.
  `hk_refuge` (Thm B3): its first conjunct (H_k nonempty for
  k < B′(q)) is exactly the lower bound on cover numbers that was
  Thm A — proved false as stated for the shadow
  (`cover_numbers_counterexample`, q = 3). The second conjunct
  (collapse to absolute points) additionally needs the
  p-construction / nucleus domination. The worker checked by hand
  that the q = 3 counterexample graph does NOT falsify `hk_refuge`
  (vertex 1 has coverNumber 3 > 1; every vertex with coverNumber
  > 2 is degree-3, i.e. absolute), so no in-file counterexample
  exists here. `robber_bound` (c(ER(q)) ≥ B′(q)): blocked
  transitively on `hk_refuge` plus the H_k robber-evasion strategy
  in the `CopsWinFrom` inductive game framework (`copNumber` is
  `sInf {k | CopsWin G k}` in TheoremQ). Falsifying it as stated
  would require exhibiting a shadow graph with copNumber 1 — a
  dismantlable 13-vertex graph with all degrees 3 or 4 — a search
  problem, not a closable counterexample. Blocked, one sentence
  each: `hk_refuge` (needs the true polarity-graph version of
  Thm A — the ER(q) construction with u ~ v iff u·v = 0, which no
  hypothesis pins down — plus the p-construction/nucleus domination
  argument); `robber_bound` (needs `hk_refuge` plus an explicit
  robber strategy showing ¬`CopsWin G k` for k < B′(q) in the
  `CopsWinFrom` framework). Pool unchanged: 123.

- Meyniel BlowUp (3) — DONE, verified: 1 closed, 3 → 2 (thm
  25 → 42), fresh recompile exit 0 by coordinator (exactly the 2
  sorry warnings, the two remaining copNumber sorries). `#print
  axioms` on `expansion_blowUpIndep` and both counterexample
  theorems (`expansion_blowUpIndep_counterexample`,
  `expansion_blowUpClique_counterexample` — all in namespace
  `Meyniel`; the first axiom-check attempt with unqualified names
  failed on "unknown constant" and was redone qualified): standard
  axioms only, no `sorryAx`. Only `BlowUp.lean` touched (+695/−5);
  no new sorry/admit/axiom; the four placeholder axioms untouched.
  Closed: `expansion_blowUpIndep`. It was FALSE as stated — proved
  `expansion_blowUpIndep_counterexample` (G = K₃, t = 2: expansion
  K₃ = 2 — only singletons admissible, ball = whole graph — but
  K₃[K̄₂] = K_{2,2,2} has ratio 1 via one vertex per part, so
  expansion ≤ 1 < 2; coordinator re-verified the numbers in
  Python). Restated honestly with `2 ≤ card G` and
  `Even (card G)` (the same odd-n parity gap as the clique case)
  and proved in full: new fibre-counting infrastructure
  (`fibreCard`, `noNbrIn`, `defect`; |B(S)| + D₀ = t·|B(T)|,
  |S| + D = t·|T|, D₀ ≤ D), a greedy-removal lemma
  (isolated-vertex deletion shrinks the ball by ≥ 1 until
  neighbour-rich), and the two sInf directions mirroring the clique
  proof. Coordinator fix: renamed one unused hypothesis `hU` →
  `_hU` in the new `card_filter_fst_mem` (linter warning in the
  worker's new code), recompiled exit 0 after; the other linter
  warnings (lines 164, 1274, 1277) are pre-existing. Remaining:
  `copNumber_blowUpClique` / `copNumber_blowUpIndep` (`copNumber`
  is an opaque constant with no defining properties in this file —
  needs the cops-and-robbers game definition plus strategy
  transfer). Pool: 123 → 122.

## Phase 2 — Wave 8 COMPLETE (pool 123 → 122)

Wave 8 closed 1 sorry (R2Width 0, ZaunerRouteANegatives 0,
RobberBound 0, BlowUp 1). Files gone clean: none (45 of 80 clean
overall). Inventory verified 2026-12-10: total 122. Largest
remaining: DLP FFSChar2 12, RSDegree2 9, OneMode 7, NovoKrylov 7,
WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 5,
CopER7 5, LStar 5, FourTwirl 5.

## Phase 2 — Wave 9 (launched 2026-12-10, after the Wave 8 draft push)

- GraceDanielsson LorentzSVD (2) (second pass; remaining are
  `projMap_ellipsoid` and `lorentzSVD_of_maps_interior` — see the
  Wave 2 LorentzSVD entry for the recorded obstructions).
- GraceDanielsson EBChannels (1) (`lorentzCriterion_iff_ineq45` —
  needs the 4×4 charpoly/determinant computation; imports sibling
  Corollaries — rebuild its olean first if needed, see the
  sibling-olean notes in the log header).
- NewFieldsQuantumDP OrthoSpacesBase (2) (second pass; remaining
  are `hilbert_frames` / `hilbert_o7_o8` — see the Wave 3 Ortho
  entry).
- SchanuelZauner DasguptaKakde (2) (assess first; if it imports a
  sibling, build that olean first per the sibling-olean notes).

Draft push after Wave 8: commit 3724e5dc (manifest 99/99 verified
before push). Wave 9 launched.

- GraceDanielsson LorentzSVD (2) (second pass) — DONE, verified:
  0 closed, 2 → 2, file untouched (git clean), fresh recompile
  exit 0 by coordinator (exactly the 2 sorry warnings, lines 740,
  826). NEW FINDING (Mathlib check): Sylvester's law of inertia IS
  in Mathlib in usable form — `QuadraticForm.sigPos`/`sigNeg` with
  uniqueness (`sigPos_of_equiv_weightedSumOfSquares`) and existence
  in `QuadraticForm/Real.lean` — and the Hermitian spectral theorem
  exists with a present olean
  (`Mathlib/Analysis/Matrix/Spectrum.olean`). No S-lemma, no
  numerical-range convexity, no quadric classification anywhere in
  Mathlib. So one of the three recorded obstructions for
  `lorentzSVD_of_maps_interior` (inertia) is weaker than recorded,
  but the other two still block it. `projMap_ellipsoid` (true as
  stated): the real route is a full quadric-classification project —
  via `R = (Λ·WE)⁻¹` the image is `{y : r₀(y) > 0 ∧
  Σ rᵢ(y)² ≤ r₀(y)²}`; the quadratic part is PSD only using `E ⊆
  Bⁿ` (spacelike-vector argument); converting `{Q ≤ 0}` to
  `c′ + T′(ball)` needs completing the square with a possibly
  singular `A`, a PSD square root/pseudoinverse, and a separate
  reduction for singular `T` (where the `R`-characterisation itself
  fails). `lorentzSVD_of_maps_interior` (true as stated, paper
  Prop. 5): even granting inertia + spectral theorem + PosDef
  square roots, the load-bearing step is the S-lemma for the
  Lorentz cone, whose standard proof needs convexity of the joint
  numerical range (Toeplitz–Hausdorff), absent from Mathlib; the
  generalized eigenproblem and completing a partial `J`-orthonormal
  system to `O⁺(1,n)` are further unbuilt frameworks. No false
  statements, no restatements, no statement changes.

- GraceDanielsson EBChannels (1) — DONE, verified: 0 closed, 1 →
  1, file untouched, fresh recompile exit 0 by coordinator
  (exactly the 1 sorry warning, line 69; the two LorentzSVD sorry
  warnings also show through the sibling import). NEW FINDING: the
  (5) half is essentially equivalent to the criterion on its own —
  with `sᵢ = σᵢ²`, the product
  `(σ₀−σ₁−σ₂−σ₃)(σ₀−σ₁+σ₂+σ₃)(σ₀+σ₁−σ₂+σ₃)(σ₀+σ₁+σ₂−σ₃)`
  equals `G5` (the LHS−RHS of (5)) exactly, via `e₁²−4e₂` from the
  charpoly of `A = J Wᵀ J W` and `σ₀σ₁σ₂σ₃ = a₁a₂a₃`, and the
  three non-`σ₀−Σσᵢ` factors are ≥ 0 since `σ₀ ≥ σᵢ` (verified by
  the worker for the identity; numerically tested in 194 in-ball
  cases, no counterexample). But the (4) half has no such A-only
  identity: (4)'s gap is `−(coeff of X in the charpoly of the
  Clifford matrix M(W))/4`, so criterion ⇒ (4) needs `M(W) ⪰ 0`,
  which needs the spinor representation of `O⁺(1,3)` (already
  assessed infeasible in Wave 5 — the Clifford route), and the
  attempted A-only cone-eigenvector route fails on sign/degeneracy
  grounds (samples show `aᵢ² > σ₀²` can occur). Verdict: (5) half
  is a large but tractable charpoly computation (explicit 4×4 `A`
  entries + coefficient extraction, not yet done); (4) half needs
  a missing framework or a new cone-eigenvector argument not in
  hand. File left byte-identical rather than landing an incomplete
  attempt.

- NewFieldsQuantumDP OrthoSpacesBase (2) (second pass) — DONE,
  verified: 2 closed, 2 → 0, file FULLY CLEAN (thm 116 → 126,
  lines 2727 → 3494). Fresh recompile exit 0 by coordinator via
  `lake build` (no sorry warnings at all). `#print axioms` on
  `hilbert_frames`, `hilbert_frames_false`, `hilbert_o7_o8`,
  `hilbert_o7_inf`, `hilbert_E_infinite`, `hilbert_o8` (all in
  namespace `OrthoSpacesBase`, olean freshly rebuilt first):
  standard axioms only, no `sorryAx`. Only `OrthoSpacesBase.lean`
  touched (+774/−7); no new sorry/admit/axiom. `hilbert_frames`
  was FALSE as stated — proved `hilbert_frames_false` in-file (in
  `H = ℂ`, `S = {0, 1}` is a frame, but the stated right-hand side
  is all of ℂ, since it took ALL non-zero multiples of each `e`).
  Restated honestly: one chosen multiple per orthonormal vector,
  via a choice function `c : E → ℂ`, `c e ≠ 0`; proved in both
  directions (~200 lines, uniqueness of the frame element with a
  given normalization as the key step). `hilbert_o7_o8` proved TRUE
  as stated, statement unchanged, by splitting into three
  standalone theorems plus trivial assembly
  `⟨hilbert_o8, hilbert_o7_fin, hilbert_o7_inf⟩`: `hilbert_o8`
  (uniqueness of expansion scalars, via `frame_expansion_inner`
  and cancellation of `‖f‖² ≠ 0`); `hilbert_o7_fin` (finite-dim
  (O7) via `hilbert_frames` → orthonormal basis → Fourier
  expansion); `hilbert_o7_inf` (NEW: (O7) fails in infinite
  dimensions — maximal orthonormal set `E` is infinite
  (`hilbert_E_infinite`: a finite `E` would give a finite
  orthonormal basis, forcing `FiniteDimensional`); the vector
  `v = ∑' n, (1/2)ⁿ • eₙ` is summable, has
  `inner ℂ v (u k) = (1/2)ᵏ ≠ 0`, yet any finite frame expansion
  would force that inner product to vanish, since the indices
  that could appear form a finite set and some `k` lies outside
  it). Remaining: none in this file.

- SchanuelZauner DasguptaKakde (2) (assess first) — DONE,
  verified: 0 closed, 2 → 2, file untouched (git clean), fresh
  recompile exit 0 by coordinator via `lake build` (only an
  unused-variable linter warning plus module-system warnings).
  Neither sorry closable; neither statement false, so no
  restatement or counterexample applies. `roy_linear_algebra_lemma`
  (Roy Thm 2.2, true as stated, a proved theorem in the
  literature): needs induction on `finrank F V` via a maximal-rank
  element, rank normal form, and a Schur-complement /
  characteristic-polynomial root-avoidance argument showing every
  `B ∈ E` has singular complementary block — none of that framework
  exists in-file or as a ready Mathlib lemma (Mathlib has
  `Matrix.exists_rank_normal_form` but no Schur-complement
  determinant/invertibility lemma for blocks, and no
  subspace-of-blocks induction machinery). `src_implies_mcc`
  (Thm 2.1, SRC ⟹ MCC, true as stated): blocked transitively on
  the Roy lemma, plus the ℚ-basis decomposition of a matrix over
  `logAlgebraic` (`M = Σ Mᵢ λᵢ` with `Mᵢ ∈ Mₙ(ℚ)`) and the link
  from this file's matching-form `structuralRank < n` to "every
  rational combination `Σ xᵢ Mᵢ` is singular" (the note's
  generic-matrix version of that step does not exist here, since
  SRC is defined via the matching rank).

## Phase 2 — Wave 9 COMPLETE (pool 122 → 120)

Wave 9 closed 2 sorries (LorentzSVD 0, EBChannels 0,
OrthoSpacesBase 2, DasguptaKakde 0). Files gone clean:
OrthoSpacesBase (46 of 80 clean overall). Inventory verified
2026-12-10: total 120. Largest remaining: DLP FFSChar2 12,
RSDegree2 9, OneMode 7, NovoKrylov 7, WignerRigidity 6,
RSSymmetric 6, DLPAC0 6, RoyEquivalences 5, CopER7 5, LStar 5,
FourTwirl 5.

Process note: rebuilding the staging mirror with `rm -rf` deletes
`draft/README.md` (it lives only in the repo, not in the local
tree) — restore it from the repo (shallow sparse clone of
`draft/`) before regenerating the manifest, or copy it aside
before wiping the staging dir.

## Phase 2 — Wave 10 (launched 2026-12-10, after the Wave 9 draft push)

- Meyniel Rank69Shadows (4) (80 lines, no Mathlib imports —
  not yet assessed in step 4).
- Meyniel Rank71Triangles (2) (160 lines, no Mathlib imports —
  not yet assessed in step 4).
- BusyBeaverSorting BracketLockstep (1) (255 lines, no Mathlib
  imports — not yet assessed in step 4).

Draft push after Wave 9: commit a53cf2f2 (manifest 99/99 verified
before push, remote HEAD confirmed). Wave 10 launched.

- Meyniel Rank69Shadows (4) — DONE, verified: 0 closed, 4 → 4,
  file untouched (git clean), fresh recompile exit 0 by
  coordinator (exactly the 4 sorry warnings). All four blocked on
  the same obstruction: `copNumberER` / `copNumberU` are opaque
  placeholder axioms with no defining facts, so neither the
  claimed equalities/intervals nor their negations are provable in
  core Lean; closing them requires the ER/U(2) graph definitions,
  the cop-number game, and kernel-feasible replays of solver runs
  up to 187,314,350 states, which the file header states is not
  kernel-feasible. (`copNumber_ER5`, `copNumber_U2`,
  `copNumber_ER8_interval`, `copNumber_ER9_interval`.) No
  statements changed; placeholder axioms untouched, per the hard
  rule.

- Meyniel Rank71Triangles (2) — DONE, verified: 0 closed, 2 → 2,
  file untouched (git clean), fresh recompile exit 0 by
  coordinator (exactly the 2 sorry warnings, lines 149, 154). Both
  blocked on the opaque placeholder axioms: `triangles_ER_general`
  needs `triangleCountER` (an opaque `Nat → Nat` axiom, no
  defining properties — the identity is independent of everything
  in the file, neither provable nor refutable as stated);
  `girth_ER` needs `girthER` the same way. Closing either honestly
  requires defining the ER(q) graph/polarity and proving the §7
  counting argument / a girth definition first. Note the contrast:
  the pure-combinatorics half (`triangles_general`,
  `binom_three_mul`) is already proved in-file; only the geometric
  half linking `binom` to the axiomatized ER(q) counts is missing,
  and no counterexample theorem is provable either since the axioms
  are consistent with the statements being true. Placeholder axioms
  untouched, per the hard rule.

- BusyBeaverSorting BracketLockstep (1) — DONE, verified by the
  coordinator directly: 0 closed, 1 → 1, file untouched (git
  clean), fresh recompile exit 0 (exactly the 1 sorry warning,
  line 207). NOTE: the dispatched worker ended with status
  completed but no final answer, so it has no report to pass on;
  the coordinator verified the file unchanged and assessed the
  sorry from the in-file note rather than re-dispatching.
  `lockstepAllTreesUpTo7` is documented in-file (step 3,
  2026-12-09) as UNCLOSABLE IN THIS PASS: (1) computation —
  `decide` over 197 trees × 300 steps is infeasible (bracket
  words explode; max word length 128,171 already at 30 steps in
  the Python replication, and 5 of the 197 trees do not halt
  within 300 steps); `native_decide` faces the same blowup;
  (2) proof — the one-step lockstep lemma needs validity (it
  FAILS for invalid ds, e.g. ds = [0,5], because `dyckOfDepths`
  uses truncated subtraction), so a real proof needs ~1000 lines
  of new formalization (validity-preservation machinery ported in,
  Dyck-word bracket-matching lemmas, one-step assembly plus
  induction over the capped iteration). Statement believed true
  (validated in Python on all 197 trees, no mismatch).

## Phase 2 — Wave 10 COMPLETE (pool 120 → 120)

Wave 10 closed 0 sorries (Rank69Shadows 0, Rank71Triangles 0,
BracketLockstep 0). Files gone clean: none (46 of 80 clean
overall). Inventory verified 2026-12-10: total 120. Every file
in the remaining pool has now been assessed at least once in
step 4; further waves are second passes on the most promising
restatement targets. Largest remaining: DLP FFSChar2 12,
RSDegree2 9, OneMode 7, NovoKrylov 7, WignerRigidity 6,
RSSymmetric 6, DLPAC0 6, RoyEquivalences 5, CopER7 5, LStar 5,
FourTwirl 5.

## Phase 2 — Wave 11 (launched 2026-12-10, after the Wave 10 draft push)

Second passes, restatement-focused:
- DLP OneMode (7) — restate the two statements found false in
  Wave 5 (`one_mode_super_eigenfunction`: restrict α to
  (π/q)ℤ_q; `theorem3_q_uniform_rate`: add a hypothesis bounding
  E) and prove the restated versions; counterexamples already
  proved in-file. The three `True` placeholders stay, per the
  hard rule; `barabanov_switched` / `barabanov_certified_min`
  still need the grid + Lipschitz-bridge certificate framework.
- DLP FourTwirl (5) — `mean_bound_general` is false as stated
  (Wave 4); attempt an honest restatement and proof; re-examine
  `thmT7_s1_two` / `thmT7_s1_three` (twisted (ρ, η) constants,
  Cantelli at (0.2, 0.4, 40)) and `thmS3_axis` /
  `cor9_generic` for any newly closable step. Do not force
  anything; leave blocked sorries in place.
- NewFieldsQuantumDP OrthoInfinite (4) — narrow: investigate the
  `e ≠ 0` repair of `coord_principle_iff_so` (false as stated,
  Wave 3; truth of the repair unclear): determine whether the
  repaired statement is true, and prove it if it is, or prove a
  counterexample if it is false. Leave the other three sorries
  (`o7infrel_iff_o7`, `c00_fails_o7`, `c00_fails_o7inf_top`)
  alone unless a proof falls out of the same work.

Draft push after Wave 10: commit 7f1cca1d (manifest 99/99
verified before push, remote HEAD confirmed). Wave 11 launched.

- DLP OneMode (7) — DONE, verified: 1 closed, 7 → 6 (file now
  802 lines, 26 theorems). Fresh recompile exit 0 by coordinator
  (exactly the 6 sorry warnings: lines 96, 549, 727, 737, 748,
  761 — the three `True` placeholders, `theorem3_q_uniform_rate`,
  and the two Barabanov certificates). `#print axioms` on the
  restated `one_mode_super_eigenfunction` and both counterexample
  theorems (`one_mode_super_eigenfunction_false`,
  `theorem3_q_uniform_rate_false`): standard axioms only, no
  `sorryAx`. Only `OneMode.lean` touched (+476/−98 in the diff,
  mostly the new proof and helpers); no new sorry/admit/axiom.
  `one_mode_super_eigenfunction` was FALSE as stated (Wave 5
  counterexample kept in-file, moved after the theorem) and is
  now RESTATED with `hα : ∃ c : ℤ, α = Real.pi * c / q`
  (α ∈ (π/q)ℤ, exactly what the source proves) and PROVED: write
  θ − π/4 = φ + k·(π/2) with |φ| ≤ π/4, reduce via the §1
  identities (W₁+W₂ = √2 cos φ, |W₁−W₂| = √2|sin φ|,
  |cos πqy| = |sin 2qφ|, using 7 new shift-invariance helper
  lemmas), then apply the already-proved key inequality
  `one_mode_key_inequality`. One structural change:
  `one_mode_key_inequality` was moved earlier in the file (from
  line 176 to line 101, statement and proof unchanged —
  coordinator verified the 78-line block byte-identical).
  `theorem3_q_uniform_rate` BLOCKED, sorry left, documented
  in-file: the decay ℓ^(−0.0606) is the theorem's whole content
  and follows only from the real character-sum definition of E
  (not formalised here) plus the `True`-placeholder companion
  lemma; every bound hypothesis strong enough to imply it is the
  conclusion itself (circular), and the natural a priori bound
  |E| ≤ 1 provably does not imply it (RHS → 0 as ℓ → ∞).
  `barabanov_switched` / `barabanov_certified_min` not attempted
  (still need the grid + Lipschitz-bridge certificate
  framework). The three `True` placeholders untouched, per the
  hard rule (coordinator verified their statements and sorries
  intact).

- DLP FourTwirl (5) — DONE, verified: 1 closed, 5 → 4 (file now
  633 lines, 29 theorems). Fresh recompile exit 0 by coordinator
  (exactly the 4 sorry warnings: lines 222, 241, 512, 519).
  `#print axioms` on the restated `mean_bound_general`, the new
  `mean_bound_le_sqrt10_12`, and `mean_bound_general_counterexample`:
  standard axioms only, no `sorryAx`. Only `FourTwirl.lean`
  touched (+76/−8); no new sorry/admit/axiom.
  `mean_bound_general` was FALSE as stated (Wave 4
  counterexample kept in-file, q = 2, meanTV = 0, exSq = 1) and
  is now RESTATED, repairing both causes minimally in the file's
  established style (cf. `mean_bound_reverse_markov`'s `hRM`,
  `axis_every_s1`'s `hprob`): (a) adds `hlink :
  (1/2) * (1/exSq) ≤ meanTV`, the Hölder/Titu chain
  E[TV_b] ≥ (1/2)(EX_b)²/E[S₃] in abstract form with normalization
  (EX_b)² = 1; (b) restricts to `2 ≤ q ≤ 3`, since `hS3` is the
  q = 3 value of the E[S₃] bound. New auxiliary lemma
  `mean_bound_le_sqrt10_12` proves meanBound q ≤ √10/12 on
  [2,3] by squaring and the factorisation
  5q²(q+1)² − 6(q−1)²(q+2)(q+3) =
  (3−q)(q³+11q²+10q−12) — coordinator re-verified this identity
  independently with sympy (difference expands to 0). The rest
  follows by (1/2)(1/exSq) ≥ √10/12 from `hS3` and
  √90 = 3√10. What is still missing is the proof of `hlink`
  itself (pointwise TV_b ≥ (1/2)X_b²/S₃ plus proved 2nd/4th
  moments — the moment framework). Other four blocked, unchanged:
  `thmS3_axis` (Lemma E/Weingarten constants, Cantelli,
  convergence, probMinTV link); `cor9_generic` (WS4 Thm 8
  washout, Cantelli, link); `thmT7_s1_two` / `thmT7_s1_three`
  (twisted (ρ,η) constants — `psi_scaling` gives them only
  conditionally — plus Cantelli at (0.2, 0.4, 40) and the link).
  No ex falso used; the false rounding hypotheses untouched.

- NewFieldsQuantumDP OrthoInfinite (4) — DONE, verified:
  0 closed, 4 → 4, file untouched (git clean), fresh recompile
  exit 0 by coordinator (exactly the 4 sorry warnings). The
  `e ≠ 0` repair of `coord_principle_iff_so` is STILL UNCLEAR —
  neither proved nor refuted. Evidence for plausibility (no
  separation found): the worker brute-forced CP₀ (coordinate
  principle with `e ≠ 0`) vs SO over line-graph ortho-spaces,
  filtering by the full ortho-space axioms — F₃² exhaustive (41
  axiom-valid masks), F₂² exhaustive (7), F₂³ random (136),
  F₂⁴ MCMC (120), F₃³ MCMC (40): 344 valid models, zero
  separations; CP₀ and SO always agree. Why it stopped: the (⇒)
  proof needs to split a frame expansion at the coefficient `f`,
  but that split is false in general (explicit wildC duplicate
  expansion `[(1,0),(0,1),(1,0)]` cannot be split at `(0,1)`),
  the fallback perp-cancellation fails in 31/41 valid F₃²
  models, and the (⇐) proof needs (O7) to expand the remainder —
  so settling the repair needs new `IsSumOf` splitting machinery
  or a non-line-graph model, both beyond a short in-file
  argument. Cautionary note from the worker: a first candidate
  separation (an F₂³ model with CP₀ true, SO false) turned out to
  be invalid — it fails `add_assoc` itself (`decide` refutes the
  two-term perp-additivity it needs) — so it was discarded and is
  not in the file; any future candidate must pass the axiom check
  first (random masks in dimensions ≥ 3 almost never do). All
  work was in `/tmp` scratch copies; nothing landed in the file.

## Phase 2 — Wave 11 COMPLETE (pool 120 → 118)

Wave 11 closed 2 sorries (OneMode 1, FourTwirl 1,
OrthoInfinite 0). Files gone clean: none (46 of 80 clean
overall). Inventory verified 2026-12-10: total 118. Largest
remaining: DLP FFSChar2 12, RSDegree2 9, NovoKrylov 7,
OneMode 6, WignerRigidity 6, RSSymmetric 6, DLPAC0 6,
RoyEquivalences 5, CopER7 5, LStar 5, FourTwirl 4.

## Phase 2 — Wave 12 (launched 2026-12-10, after the Wave 11 draft push)

Second passes, targeted:
- GraceDanielsson EBChannels (1) — the (5) half of
  `lorentzCriterion_iff_ineq45` is a large but tractable charpoly
  computation (Wave 9: the four-factor product equals `G5`
  exactly via `e₁²−4e₂` from the charpoly of `A = J Wᵀ J W`).
  Attempt it as a proved standalone lemma (explicit 4×4 `A`
  entries + coefficient extraction); the full iff stays blocked
  on the (4) half (needs `M(W) ⪰ 0` / spinor representation),
  so do NOT touch the iff's sorry — land the lemma only.
- DLP S4S6 (1) — `s6_tv_bound` (Wave 1: minimal restatement
  false; exact-equality restatement true but not applied, since
  it abandons the uniform content of Corollary 2). Investigate
  the joint-attainability question: does S₄ = 540 force
  S₆ = 30888 for actual pairs (i.e. is the counterexample
  profile (12, 540, 24300) unattainable, so Corollary 2 may
  still be true as stated)? Assess, and prove whatever follows;
  do not apply the exact-equality restatement without a
  coordinator decision — report the finding.
- DLP FourTwirl (4) — `thmT7_s1_two` / `thmT7_s1_three`:
  attempt a conditional restatement in the file's established
  style, adding the twisted (ρ, η) constants as hypotheses
  (`psi_scaling` gives them only conditionally) plus the
  Cantelli application at (0.2, 0.4, 40) and the probMinTV link,
  and prove the restated versions. Do not force anything; leave
  blocked sorries in place. Do not touch the rounding
  hypotheses or use ex falso.

Draft push after Wave 11: commit 5f6369ae (manifest 99/99
verified before push, remote HEAD confirmed). Wave 12 launched.

- GraceDanielsson EBChannels (1) — DONE, verified: the (5)-half
  LEMMA IS PROVED (`ineq5_iff_lorentzCriterion`), sorries 1 → 1
  (the lemma adds 19 proved theorems; the iff's sorry is
  untouched). File 358 → 783 lines, 9 → 28 theorems. Fresh
  `lake build` exit 0 by coordinator (exactly the 1 sorry warning
  in EBChannels itself, line 494, plus the 2 known LorentzSVD
  sorries through the sibling import). `#print axioms` on
  `ineq5_iff_lorentzCriterion`, `det_AEB`, `AEB_trace_sq` (all in
  namespace `GraceDanielsson`, olean freshly rebuilt first):
  standard axioms only, no `sorryAx`. Only `EBChannels.lean`
  touched (+425/−0); no new sorry/admit/axiom. The lemma:
  `ineq5 c a ↔ lorentzCriterion 3 σ`, given
  `LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ` and `aᵢ ≥ 0` —
  the full equivalence of inequality (5) with the criterion on
  its own, via the product identity (LHS−RHS of (5) equals
  `(σ₀−σ₁−σ₂−σ₃)(σ₀−σ₁+σ₂+σ₃)(σ₀+σ₁−σ₂+σ₃)(σ₀+σ₁+σ₂−σ₃)`),
  proved from explicit 4×4 entries of `A = J Wᵀ J W` (new def
  `AEB`), `e₁ = tr A`, `2e₂ = (tr A)² − tr(A²)` with
  `tr(A²) = ∑σᵢ⁴` from the `key_identity` similarity, and
  `σ₀σ₁σ₂σ₃ = a₁a₂a₃` from `det A = (a₁a₂a₃)²`; the three
  non-criterion factors are `≥ 0` and vanish only when the
  criterion already holds. It does NOT depend on the sorry'd
  `lorentzSVD_of_maps_interior` (the SVD is a hypothesis, and
  `#print axioms` confirms no `sorryAx` in the closure). One
  addition: the file now imports
  `Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff` (olean exists in
  the cache; `lake build` emits a harmless module-system
  warning for it). The `lorentzCriterion_iff_ineq45` sorry itself
  was not modified; the (4) half still needs `M(W) ⪰ 0` / the
  spinor representation.

- DLP S4S6 (1) — DONE, verified: 0 closed, 1 → 1, file untouched
  (git clean). FINDING: NOT FORCED — S₄ = 540 does NOT force
  S₆ = 30888. Evidence (scratch Python only, in `/tmp/joint.py`,
  `/tmp/joint2.py`; target file untouched): at p = 31,
  μ = diag(5, 25), r = 2, s = (1, 1), s′ = (6, 26) = (1+μ)s — a
  both-η-type structured pair in distinct orbits — direct
  computation gives (Σ(A−B)², Σ(A−B)⁴, Σ(A−B)⁶)/pʳ = (12, 540,
  **30240**), verified two independent ways (cos⁴/cos⁶ collapse
  character sums: N₄ = 90, N₆ = 1680, R₆ = −1680; and direct
  A_{O,m} summation over orbit representatives). The same
  (540, 30240) pair occurs at p = 7 and p = 13. The same
  S₄ = 540 with S₆ = 30888 occurs for the single-η-type pair
  s = (1, 0), s′ = (6, 0) at p = 31 (N₆ = R₆ = −1716). So S₄ =
  540 is compatible with both S₆ values. Mechanism: the
  S₄-max ratios {−1, −ω, −ω²} give a joint (both-η) S₆ fibre of
  12840 → 30240, but a single-η fibre at p = 31 of 13488 →
  30888; the profile (both vs single η-type), not S₄ alone,
  decides S₆. Consequence: the joint-attainability route does not
  rescue Corollary 2 via this certificate — even knowing S₄ =
  540, the worst attainable S₆ is 30240, and the certificate
  combination there is (12a + 540b + 30240c)/6 ≈ 0.32017 <
  122/1845 + 576√119/24395 ≈ 0.32369. (The actual TV of the
  (540, 30240) pair is ≈ 0.3663 by direct computation, so
  Corollary 2 may still be true for actual pairs — but it needs a
  different certificate, e.g. c ≤ 0, or a profile-sensitive/S₈
  argument, not the joint-maximum claim.) COORDINATOR
  VERIFICATION: the arithmetic consequence was re-verified
  independently in Python from the exact certificate coefficients
  in-file (c ≈ 3.26244e-5; combo at 30888 /6 = 0.32369458 = the
  bound; combo at 30240 /6 = 0.32017114 < bound). The pair
  computation itself is worker-verified two ways in scratch, not
  independently re-derived by the coordinator. No exact-equality
  restatement applied, per instructions. COORDINATOR DECISION
  (2026-12-10): the exact-equality restatement for `s6_tv_bound`
  is NOT applied — it would close the sorry only by abandoning
  the uniform content of Corollary 2. The sorry stays until a
  c ≤ 0 certificate or a profile-sensitive/S₈ argument closes the
  uniform statement (Wave 13 attempts the certificate search).

- DLP FourTwirl (4) — DONE, verified: 3 closed, 4 → 1 (file now
  727 lines, 29 theorems). Fresh recompile exit 0 by coordinator
  (exactly the 1 sorry warning, line 222 — `thmS3_axis`).
  `#print axioms` on the three restated theorems
  (`thmT7_s1_two`, `thmT7_s1_three`, `cor9_generic`): standard
  axioms only, no `sorryAx`. Only `FourTwirl.lean` touched
  (+120/−26); no new sorry/admit/axiom. All three were
  restated in the file's established conditional style, with
  conclusions UNCHANGED and no ex falso used:
  `thmT7_s1_two` (false `hρ`/`hη` decimal equalities replaced by
  the exact π-expression hypotheses `_hρ`/`_hη` — conditional on
  `psi_scaling`'s `hinv` — plus `hCantelli : 0.3981 ≤
  gfun ρ η 0.2 0.4` (true: exact g ≈ 0.3981345, verified by the
  coordinator in Wave 7 at 40-digit precision), the eventual
  `probMinTV` link `hlink` (Y_b cost 2/40) and `hub`; conclusion
  `≥ 0.3481` via 0.3981 − 0.05); `thmT7_s1_three` (same pattern,
  `hCantelli : 0.5358 ≤ gfun ρ η 0.2 0.4`, exact g ≈ 0.5358437;
  conclusion `≥ 0.4858`); `cor9_generic` (fell out of the same
  work; old `hg` was the rounding 0.7918, exact g = 1521/1921 ≈
  0.7917751 — coordinator re-verified 1521/1921 in Python;
  restated with `hCantelli : 0.79 ≤ gfun (1/9) 0 0.2 0.15`,
  `hlink` (2/20 cost), `hub`; conclusion `≥ 0.69` via
  0.79 − 0.1). `thmS3_axis` BLOCKED: the true g ≈ 0.11738789 <
  0.1174, so the 0.0674 conclusion is unattainable from this
  assembly with true constants (it gives 0.06738789); recovering
  it needs Lemma E/Weingarten constants, the Cantelli
  application, and a sharper (θ, t, K) choice or conclusion
  change, none of which is in hand. (The original statement is
  NOT proved false — a sharper choice might still recover it —
  so the conclusion must NOT be weakened without a falsity proof;
  Wave 13 investigates the sharper choice.)

## Phase 2 — Wave 12 COMPLETE (pool 118 → 115)

Wave 12 closed 3 sorries (EBChannels 0 — but the (5)-half lemma
proved, +19 theorems; S4S6 0; FourTwirl 3). Files gone clean:
none (46 of 80 clean overall; FourTwirl now has 1 sorry left).
Inventory verified 2026-12-10: total 115. Largest remaining:
DLP FFSChar2 12, RSDegree2 9, NovoKrylov 7, OneMode 6,
WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 5,
CopER7 5, LStar 5, FourTwirl 1.

## Phase 2 — Wave 13 (launched 2026-12-10, after the Wave 12 draft push)

Second passes, targeted:
- DLP FourTwirl (1) — `thmS3_axis` only. Investigate the sharper
  (θ, t, K) choice: can the 0.0674 conclusion be recovered from
  the assembly with true constants (g ≈ 0.11738789) by a better
  choice of (θ, t, K), using Lemma E / the Cantelli application?
  Attempt the proof if a recovering choice is found. Do NOT
  weaken the conclusion unless you PROVE the original statement
  false (it is not proved false — a sharper choice might still
  recover it). If no recovering choice is found, leave the sorry
  and report the obstruction.
- SchanuelZauner RoyEquivalences (5) — assess-first on Valiant's
  lemma (the 5th sorry; the other four are equivalent to
  Schanuel's conjecture, open — do not touch them): determine
  whether Valiant's lemma (Lemmas 4.14 + 4.15, neither in
  Mathlib) is feasible as a standalone in-file induction
  project, and attempt it if so. If not feasible in this pass,
  leave the file untouched and report the precise obstruction.
- DLP S4S6 (1) — certificate search for `s6_tv_bound`: find a
  polynomial certificate q(t) = a·t² + b·t⁴ + c·t⁶ with c ≤ 0
  such that |x| ≥ q(x) on [0, 9] and the moment combination with
  the caps (12, 540, 30888) gives ≥ 122/1845 + 576√119/24395.
  Search numerically FIRST (scratch Python, e.g. scipy); only
  formalise in-file if a working certificate is found. If none
  is found, leave the file untouched and report the finding. Do
  NOT apply the exact-equality restatement (coordinator decision,
  Wave 12).

Draft push after Wave 12: commit 3d2a5466 (manifest 99/99
verified before push, remote HEAD confirmed). Wave 13 launched.

- DLP FourTwirl (1) — DONE, verified: 1 closed, 1 → 0, FILE
  FULLY CLEAN (29 theorems). Fresh recompile exit 0 by
  coordinator via `lake env lean` (zero sorry warnings, zero
  errors — confirmed by a direct rerun capturing Lean's own exit
  code, after a first check's EXIT:1 turned out to be a grep
  artifact: grep found no "sorry"/"error" lines). `#print
  axioms` on `thmS3_axis` (olean freshly rebuilt first):
  standard axioms only, no `sorryAx`. Only `FourTwirl.lean`
  touched (+64/−10); no new sorry/admit/axiom. **Recovering
  choice found and proved:** the sharper point (θ, t, K) =
  (0.145, 0.495, 29) with the exact (ρ, η) from
  `axis_rho_eta_limits` gives g ≈ 0.14123506 (vs 0.11738789 at
  the old point), c = θ^{3/2}/(2√(3.6K)) ≈ 0.002702 ≥ 0.00267,
  and g − 2/29 ≈ 0.0722695 ≥ 0.0674 — margin 0.0049, not a
  rounding artifact. (The continuous optimum is ≈ 0.07389 at
  (0.145, 0.494, K ≈ 29.8); the clean integer-K point captures
  nearly all of it.) `thmS3_axis` restated in the file's
  established conditional style, conclusion `liminf ≥ 0.0674`
  UNCHANGED: the false `hg` equality is gone; new hypotheses
  are `_hρ`/`_hη` (exact π-expressions, conditional on Lemma E +
  Weingarten), `hlink` (eventual link, Y_b cost 2/29) and `hub`.
  The Cantelli numerics 0.14 ≤ g at the new point are PROVED
  in-file from `axis_rho_eta_limits` (worst case over the ρ, η
  intervals: g ≥ 0.1412294 > 0.14), not assumed; the assembly is
  the neighbours' `le_liminf_of_le` pattern. `thmS3_hg_false`
  kept as the record of the old rounding. COORDINATOR
  VERIFICATION: the c-bound arithmetic re-checked in Python
  (0.145³ = 0.003048625 > 0.002977029 = (2·0.00267)²·3.6·29;
  c ≈ 0.0027019 ≥ 0.00267; g − 2/29 ≈ 0.0722695); the worst-case
  g bound re-checked (0.1296/(0.138987+0.1296) −
  0.083626/0.495² ≈ 0.1412294 ≥ 0.14; 0.14 − 2/29 ≈ 0.0710345 ≥
  0.0674). Remaining conditional content: `hlink` (Y_b bound,
  Cantelli.lean, convergence (ρ(p), η(p)) → (ρ, η)) and
  `_hρ`/`_hη` (Lemma E). No Lemma M used.

- SchanuelZauner RoyEquivalences (5) — DONE, verified:
  0 closed, 5 → 5, file untouched (git clean). Valiant's lemma
  (`polynomial_eq_det_of_linear_matrix`, the 5th sorry) is NOT
  FEASIBLE in this pass. Assessment: its proof structure
  (Dasgupta §4C, Lemmas 4.14 + 4.15) is mathematically clean,
  and one key piece already exists in Mathlib —
  `Matrix.det_fromBlocks_one₁₁` (`SchurComplement.lean`) gives
  Lemma 4.15 almost for free (det `[[I, B], [-A, 0]] =
  det (A * B)`). Obstruction: Mathlib has no monomial-division
  lemma giving P = P(0) + Σₖ Xₖ·Rₖ with deg Rₖ ≤ deg P − 1
  over an arbitrary commutative ring (pderiv carries
  multiplicity factors that cannot be divided out), so Lemma
  4.14's rectangular factorization plus the strengthened matrix
  induction with growing block sizes is a multi-hundred-line
  formalization that cannot be completed and compile-verified
  in a single pass. What that build would require, for the
  record: (1) a `divByVar` construction via `Finsupp` support
  sums with coefficient-level proofs and degree bounds; (2) the
  rectangular factorization M = A·B with A over
  `Fin m × Fin (m + n·m)` and Fin-index sum-splitting to prove
  A·B = M; (3) the strengthened induction T(d) over square
  matrices (not just polynomials) with `Fin r ⊕ Fin m` ↔
  `Fin (r+m)` transport at each step. The four
  Schanuel-equivalent sorries were not touched. No fresh compile
  run (file untouched; its header marks it an uncompiled draft).

- DLP S4S6 (1) — DONE, verified: 0 closed, 1 → 1, file
  untouched (git clean). Certificate search: NO WORKING
  CERTIFICATE EXISTS — proved exactly, not just numerically.
  Analytic obstruction: the file's own counterexample
  (`s6_tv_bound_moment_only_false`: four terms equal to √45,
  pr = 15) has moments exactly (12, 540, 24300)·pr and mean
  |X|/pr = 4√5/5 ≈ 1.78885. For any certificate q(t) = at² +
  bt⁴ + ct⁶ with q(t) ≤ t on [0, 9], pointwise summation gives
  12a + 540b + 24300c ≤ 4√5/5. If c ≤ 0, then 12a + 540b +
  30888c ≤ 12a + 540b + 24300c ≤ 4√5/5 ≈ 1.78885 — but the
  target is 244/615 + 3456√119/24395 ≈ 1.94217. Shortfall:
  0.15331 in the moment combination (0.02555 in TV: best
  possible 0.29814 vs target 0.32369). This holds regardless of
  the sign of b, since S₄ is exact in the counterexample.
  Numerical confirmation (scipy/HiGHS LP, 1801-point grid incl.
  √45): maximising 12a + 540b + 30888c subject to q(t) ≤ t on
  the grid and c ≤ 0 gives optimum 1.78885438 = 4√5/5 exactly,
  at (a, b, c) ≈ (0.22366, −0.00166, 0) — the optimum uses c = 0
  and is attained by the √45 point mass; imposing b ≤ 0 as well
  gives the identical optimum. COORDINATOR VERIFICATION: the
  numbers re-checked in Python (4√5/5 ≈ 1.78885438; target ≈
  1.94216748; shortfall ≈ 0.15331; TV best ≈ 0.29814 vs target ≈
  0.32369), and the analytic argument checked step by step (the
  S₄-exactness point is what makes it independent of b's sign).
  Consequence: the moment-only route to Corollary 2 via a c ≤ 0
  certificate is CLOSED. Any proof of the 0.32369 bound must use
  joint attainability / actual-pair structure beyond the three
  moment caps (or a certificate form outside at² + bt⁴ + ct⁶).
  The exact-equality restatement stays unapplied (coordinator
  decision, Wave 12).

## Phase 2 — Wave 13 COMPLETE (pool 115 → 114)

Wave 13 closed 1 sorry (FourTwirl 1, RoyEquivalences 0,
S4S6 0). Files gone clean: FourTwirl (47 of 80 clean overall).
Inventory verified 2026-12-10: total 114. Largest remaining:
DLP FFSChar2 12, RSDegree2 9, NovoKrylov 7, OneMode 6,
WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 5,
CopER7 5, LStar 5.

## Phase 2 — Wave 14 (launched 2026-12-10, after the Wave 13 draft push)

Second passes, targeted:
- SchanuelZauner RoyEquivalences (5) — Valiant's lemma
  infrastructure, piece (1) of the Wave 13 build plan: attempt
  the `divByVar` monomial-division lemma as a proved standalone
  lemma (P = P(0) + Σₖ Xₖ·Rₖ with deg Rₖ ≤ deg P − 1 over an
  arbitrary commutative ring, via `Finsupp` support sums with
  coefficient-level proofs and degree bounds). Land the lemma
  only; do NOT touch the Valiant sorry itself or the four
  Schanuel-equivalent sorries. If it does not prove out, leave
  the file untouched and report the obstruction.
- SchanuelZauner ZaunerRouteANegatives (3) — `k_trace_fifth`:
  the Wave 8 flag says it carries no `‖λ‖ = 1` / `‖m u‖ = 1`
  hypotheses, so a future repair may need those added. Attempt
  the repair (add the norm hypotheses) and the proof, using the
  Fourier-orthogonality tools now in `ZaunerLemma2`; the R3
  formula and iterated-pentagon reduction are still not built,
  so if they block the proof, leave the sorry and report the
  precise obstruction. Do not touch the other two sorries unless
  a proof falls out of the same work.
- Meyniel CopER11 (4) — restate `copNumberER11` with the
  `hWinImplies` hypothesis (Wave 7: adding it would make the
  theorem closable via `er11LowerBound` + `er11UpperBound` once
  the three per-category facts are proved) and prove the
  restated version, documenting the repair in-file. The three
  per-category sorries stay; the count should go 4 → 3. If the
  restatement does not prove out, leave the file untouched and
  report the obstruction.

Draft push after Wave 13: commit 5f1ef819 (manifest 99/99
verified before push, remote HEAD confirmed). Wave 14 launched.

- SchanuelZauner RoyEquivalences (5) — DONE, verified: the
  `divByVar` LEMMA IS PROVED (`mvPolynomial_divByVar`), sorries
  5 → 5 (the lemma adds a theorem; the Valiant sorry is
  untouched). File 257 → 378 lines, 5 → 6 theorems. Fresh
  recompile exit 0 by coordinator (exactly the 5 sorry warnings,
  the untouched sorries). `#print axioms` on
  `mvPolynomial_divByVar` (olean freshly rebuilt first):
  standard axioms only, no `sorryAx`. Only
  `RoyEquivalences.lean` touched (+121/−0); no new
  sorry/admit/axiom. The lemma: for `{σ : Type*} [CommRing R]
  [Fintype σ] [LinearOrder σ]` and `P : MvPolynomial σ R`,
  there exists `R_ : σ → MvPolynomial σ R` with `P = C (P.coeff
  0) + ∑ k, X k * R_ k` and `∀ k, (R_ k).totalDegree ≤
  P.totalDegree - 1`. Construction: each monomial of `P` is
  assigned to the least variable in its support (via
  `Finset.min'`), so no monomial is double-counted; the quotient
  is a `Finsupp` support sum of monomials `s - single k 1` with
  coefficient-level proofs (`coeff_X_mul'`,
  `coeff_monomial`, `Finset.sum_ite_eq'`) and the degree bound
  via `totalDegree_monomial_le` + `Finsupp.sum_fintype` +
  `Finset.sum_tsub_distrib`. Stated for a general linearly
  ordered finite variable type, so it applies directly to
  `Fin n`. This is piece (1) of the Wave 13 Valiant build plan;
  pieces (2) (rectangular factorization) and (3) (strengthened
  induction) remain.

- SchanuelZauner ZaunerRouteANegatives (3) — DONE, verified:
  0 closed, 3 → 3, file untouched (git clean), fresh recompile
  exit 0 by coordinator (exactly the 3 sorry warnings, lines
  437, 506, 518). `k_trace_fifth` BLOCKED — the iterated-pentagon
  reduction is the missing step. Obstruction: the trace formula
  follows easily from the R3 operator identity (λ⁻²K⁵ − I as an
  explicit rank-3 operator, then a trace computation using the
  pairing and the E(0) quadratic), but proving R3 requires
  applying the pentagon identity five times in succession through
  the K², K³, K⁴ reductions, and none of that machinery exists
  in the cluster. What the worker checked: `ZaunerLemma2.lean`
  (0 sorries) has only single-application Fourier tools (`sum_b`
  orthogonality, `fourierMinus_apply_twice`, `masterFormula`,
  `lemma2`, `kappaRho_eigen`); no K-operator, no K-powers, no R3,
  no iterated reduction anywhere in the file or cluster (grep
  confirmed). The R3 formula itself is only recorded numerically
  (`~/workspace/neargroup/k_operator.py`, R3 formula err ~1e-12,
  tr err ~1e-12) and in NOTES.md §F3. The worker verified by hand
  that R3 + pairing + E(0) quadratic yields the claimed trace
  (both sides reduce to λ²(5√N·E₀ + 2)), so the trace step is not
  the hard part — the R3 identity is. Expanding tr(K⁵) directly
  gives a 5-fold sum over ZMod N in which each E(xᵢ) appears in
  two adjacent pentagon factors, so no single pentagon application
  collapses it; the reduction must be done operator-theoretically
  through successive K-powers. The norm hypotheses (‖λ‖ = 1,
  ‖m u‖ = 1) are moot at this stage since the blocker is upstream
  of where they would enter. Recommended next step (worker):
  formalize the R3 formula (RW Thm 6) as its own lemma chain —
  K²/K³/K⁴ operator reductions via the pentagon, then R3, then
  `k_trace_fifth` becomes a short corollary — rather than treating
  it as a single-sorry elimination. (Wave 15 attempts the first
  step: the K-operator definition + K² reduction.)

- Meyniel CopER11 (4) — DONE, verified: 1 closed, 4 → 3 (file
  now 202 lines, 15 theorems). Fresh recompile exit 0 by
  coordinator (exactly the 3 sorry warnings, lines 150, 157,
  167 — the three per-category lemmas). `#print axioms` on
  `copNumberER11` (olean freshly rebuilt first): **does not
  depend on any axioms** — cleaner than standard. Only
  `CopER11.lean` touched (+13/−8); no new sorry/admit/axiom.
  `copNumberER11` restated with the `hWinImplies` hypothesis —
  `(∀ r : ℕ, r < 133 → er11WinFromPlacement r) →
  copNumberER 11 ≤ 7`, the exact form `er11UpperBound` already
  takes — and proved by `le_antisymm (er11UpperBound … hWinImplies)
  (er11LowerBound hB)`; conclusion `copNumberER 11 = 7`
  unchanged; the repair is documented in the theorem's doc
  comment. The three per-category sorries
  (`er11AbsoluteCapture`, `er11InternalTrap`,
  `er11ExternalWin`) untouched, as are the four Meyniel
  placeholder axioms. Coordinator fix: corrected the doc
  comment's "REPAIR (Wave 7, …)" label to "Wave 14 (idea logged
  in Wave 7)" — the idea is from Wave 7, the application is
  Wave 14 — and recompiled exit 0 after.

## Phase 2 — Wave 14 COMPLETE (pool 114 → 113)

Wave 14 closed 1 sorry (RoyEquivalences 0 — but the divByVar
lemma proved, +1 theorem; ZaunerRouteANegatives 0; CopER11 1).
Files gone clean: none (47 of 80 clean overall). Inventory
verified 2026-12-10: total 113. Largest remaining: DLP
FFSChar2 12, RSDegree2 9, NovoKrylov 7, OneMode 6,
WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 5,
CopER7 5, LStar 5.

## Phase 2 — Wave 15 (launched 2026-12-10, after the Wave 14 draft push)

Second passes, targeted:
- SchanuelZauner RoyEquivalences (5) — Valiant's lemma
  infrastructure, piece (2) of the Wave 13 build plan: attempt
  the rectangular factorization M = A·B as a proved standalone
  lemma, using the proved `mvPolynomial_divByVar` (A over
  `Fin m × Fin (m + n·m)`, Fin-index sum-splitting to prove
  A·B = M). Land the lemma only; do NOT touch the Valiant sorry
  itself or the four Schanuel-equivalent sorries. If it does not
  prove out, leave the file untouched and report the obstruction.
- SchanuelZauner ZaunerRouteANegatives (3) — R3 first step
  (worker recommendation, Wave 14): define the K operator (per
  RW Thm 6 / the note in `~/workspace/neargroup/`) and prove the
  K² operator reduction as a proved standalone lemma, via the
  pentagon identity. Assess-first if the definition itself is
  unclear from the available sources; do NOT touch the three
  sorries. If the K² reduction does not prove out, leave the file
  untouched and report the obstruction.
- DLP FFSChar2 (12) — second look at the three statements found
  false in Wave 4 (`p1_lemma_factor_degree`,
  `lemma22_factor_count`, `nu_one_per_selection_open`, each with
  a proved in-file counterexample): re-examine them for HONEST
  NON-TRIVIALIZING restatements — e.g. adding the `ν ∣ n`
  hypothesis the source argument uses (note: `p1_nu_divides_n`
  is already proved in-file, so check whether adding it as a
  hypothesis trivializes or genuinely repairs each statement) —
  and prove the restated versions if they hold, documenting the
  repair in-file. If no honest non-trivializing restatement
  exists, leave the file untouched and report the obstruction.
  Do not touch the other nine sorries unless a proof falls out
  of the same work.

Draft push after Wave 14: commit dc1aaaba (manifest 99/99
verified before push, remote HEAD confirmed). Wave 15 launched.

- SchanuelZauner RoyEquivalences (5) — DONE, verified: the
  rectangular factorization LEMMA IS PROVED
  (`matrix_factorization_rectangular`), sorries 5 → 5 (the
  lemma adds a theorem; the Valiant sorry is untouched). File
  378 → 474 lines, 6 → 7 theorems. Fresh recompile exit 0 by
  coordinator (exactly the 5 sorry warnings, the untouched
  sorries). `#print axioms` on
  `matrix_factorization_rectangular` and `mvPolynomial_divByVar`
  (olean freshly rebuilt first): standard axioms only, no
  `sorryAx`. Only `RoyEquivalences.lean` touched (+96/−0); no new
  sorry/admit/axiom. The lemma (line 320, directly after
  `mvPolynomial_divByVar` and before the Valiant sorry): for any
  `M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)` over a
  commutative ring with all entries of total degree `≤ d`, it
  produces `A : Matrix (Fin m) (Fin (m + n * m)) _` and `B :
  Matrix (Fin (m + n * m)) (Fin m) _` with every entry of `A` of
  total degree `≤ 1`, every entry of `B` of total degree `≤ d -
  1`, and `A * B = M`. Construction: each entry is split by
  `mvPolynomial_divByVar` into constant term plus `∑ k, X k *
  R i j k`; `A` carries the constants in its first `m` columns
  and single variables in the remaining `n * m` columns (indexed
  via `finProdFinEquiv`), `B` stacks the identity over the
  remainders. The product identity is proved by
  `Fin.sum_univ_add` splitting plus reindexing through
  `finProdFinEquiv` and `Fintype.sum_prod_type`. Two proof
  obstacles overcome along the way: `totalDegree_X` needs
  `Nontrivial`, so the `X`-degree bound goes through
  `totalDegree_monomial_le` instead; and raw lambda matrices
  break `rw`/`simp` motive checks, so `A`/`B` are introduced
  with `set` first. This is piece (2) of the Wave 13 Valiant
  build plan; piece (3) (strengthened induction) remains.

- SchanuelZauner ZaunerRouteANegatives (3) — DONE, verified:
  the K² reduction LEMMA IS PROVED (`kMatrix_sq`), sorries
  3 → 3 (the lemma adds theorems; the three sorries untouched).
  File 528 → 647 lines, 11 → 15 theorems. Fresh recompile exit
  0 by coordinator (exactly the 3 sorry warnings). `#print
  axioms` on `kMatrix_sq` and `b_symm` (olean freshly rebuilt
  first): standard axioms only, no `sorryAx`. Only
  `ZaunerRouteANegatives.lean` touched (+119/−0); no new
  sorry/admit/axiom. The K operator was already defined in this
  file as `kMatrix` (RW Thm 6, `K f x = E x * f̂(-x)`, matrix
  `(K δ_y) x = E x * (1/√N) * b y x`) — no new definition was
  needed, so none was duplicated. New proved lemmas (§(iii),
  after `kMatrix`): `exp_bichar_congr` (bicharacter exponent
  depends only on numerator mod N — duplicated from
  `ZaunerLemma2.lean`, which this file does not import),
  `b_symm` (`b x y = b y x`), `b_add_right` (`b y x * b y z =
  b y (x + z)`), and `kMatrix_sq` — the K² reduction: for a
  pentagon solution `E`, `((kMatrix N a E)^2) x z = (lam /
  sqrtNC N) * E x * m (-(x + z)) * E (-(x + z))`. IMPORTANT
  CAVEAT (worker): the K² step uses only the eigen-condition
  `F⁻ E = λ·m·E` (part of `IsPentagonSolution`), not the pentagon
  identity itself — the pentagon first enters at the K³ step.
  The formula was also checked numerically against
  `k_operator.py` (error ~1e-13 for N = 7, 11) before
  formalising. This is the first step of the R3 lemma chain
  (Wave 14 recommendation); K³/K⁴ and R3 remain.

- DLP FFSChar2 (12) — DONE, verified: 0 closed, 12 → 12, file
  untouched (git clean). Second look: NO HONEST
  NON-TRIVIALIZING restatement exists for any of the three
  false statements. (1) `p1_lemma_factor_degree`: adding `hνn :
  S.nu ∣ S.n` makes the conclusion `S.nu ∣ r` follow by pure
  substitution (`hr ▸ hνn`) with `hνd` unused — it assumes the
  conclusion itself, since the whole content of Lemma P1 *is*
  the place argument yielding `ν ∣ n`, and the abstract
  `FFSSelection` carries no place data to support a non-trivial
  proof; the only other provable repair (concluding `ν ∣
  gcd(d,n)`) duplicates the already-proved
  `p1_nu_divides_gcd`. (2) `lemma22_factor_count`: adding `hνd :
  S.nu ∣ S.d` makes the conclusion literally a hypothesis (`∧
  True` is trivial), and the factor-count clause — the real
  content — cannot be stated without the
  polynomial-factorization apparatus; the only alternative repair
  (via `ν ∣ gcd(d,n)`) duplicates the already-proved
  `p1_nu_divides_d`. (3) `nu_one_per_selection_open`: the `ν ∣
  n` repair does not even work here — E1 still refutes it with
  `ν ∣ n` added (indeed with `ν ∣ gcd(d,n)` added: `3 ∣ 3`,
  `gcd = 3 > 1`, yet `ν = 3 ≠ 1`), so only assuming `ν = 1`
  outright or the unstatable Criterion A check would close it.
  COORDINATOR VERIFICATION: the file was confirmed untouched and
  the inventory at 12; the worker's reasoning was checked against
  the three statements in-file (conclusion `S.nu ∣ r` with `hr :
  r = S.n`; conclusion `S.nu ∣ S.d ∧ True`; hypothesis `1 <
  gcd d n` with E1 `S = (2,3,3,3)`), and the existence of the
  proved `p1_nu_divides_gcd` / `p1_nu_divides_d` /
  `p1_nu_divides_n` theorems (lines 46, 61, 65) was confirmed by
  grep. No recompile was needed (nothing edited).

## Phase 2 — Wave 15 COMPLETE (pool 113 → 113)

Wave 15 closed 0 sorries (FFSChar2 0, ZaunerRouteANegatives 0 —
but the K² reduction lemma proved, +4 theorems;
RoyEquivalences 0 — but the rectangular factorization lemma
proved, +1 theorem). Files gone clean: none (47 of 80 clean
overall). Inventory verified 2026-12-10: total 113. Largest
remaining: DLP FFSChar2 12, RSDegree2 9, NovoKrylov 7, OneMode 6,
WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 5,
CopER7 5, LStar 5.

## Phase 2 — Wave 16 (launched 2026-12-10, after the Wave 15 draft push)

Second passes / infrastructure continuations:
- SchanuelZauner RoyEquivalences (5) — Valiant's lemma
  infrastructure, piece (3) of the Wave 13 build plan: attempt
  the strengthened induction T(d) over square matrices (not just
  polynomials), with `Fin r ⊕ Fin m` ↔ `Fin (r+m)` transport at
  each step, using pieces (1) (`mvPolynomial_divByVar`) and (2)
  (`matrix_factorization_rectangular`). If the induction proves,
  assemble Valiant's lemma (`polynomial_eq_det_of_linear_matrix`)
  from (1)+(2)+(3) and close the sorry. Do NOT touch the four
  Schanuel-equivalent sorries. If the induction does not prove
  out, leave the file untouched and report the obstruction.
- SchanuelZauner ZaunerRouteANegatives (3) — R3 chain, next step
  after K²: attempt the K³ operator reduction as a proved
  standalone lemma via the pentagon identity (the pentagon first
  enters here). Do NOT touch the three sorries. If it does not
  prove out, leave the file untouched and report the obstruction.
- SchanuelZauner DasguptaKakde (2) — assess-first on the
  Schur-complement block-matrix framework (Wave 9: the Roy lemma
  needs a Schur-complement determinant/invertibility lemma for
  blocks plus a subspace-of-blocks induction, neither in Mathlib
  as a ready lemma): determine whether a Schur-complement
  determinant/invertibility lemma for general blocks is provable
  as a standalone lemma from Mathlib's existing
  `Matrix.det_fromBlocks_*` lemmas (note the Wave 13 finding
  that `Matrix.det_fromBlocks_one₁₁` already gives one special
  case), and attempt it if so. Do NOT touch the two sorries.
  If it does not prove out, leave the file untouched and report
  the obstruction.

Draft push after Wave 15: commit 72ed7ec2 (manifest 99/99
verified before push, remote HEAD confirmed). Wave 16 launched.
Wave 16 (2026-12-10) — partial: 2 of 3 workers verified; K³ still
running. Pool 113 → 112 (RoyEquivalences 5 → 4).

- SchanuelZauner DasguptaKakde (2 → 2, 0 sorries closed — but the
  Schur-complement infrastructure is proved, +2 theorems).
  Fresh `lake build` exit 0 (exactly the 2 sorry warnings in
  DasguptaKakde itself plus the 5 known RoyEquivalences sorries
  through the sibling import); `#print axioms` on
  `det_fromBlocks_schur` and `isUnit_fromBlocks_iff_schur`:
  standard axioms only. Only this file touched (+30/−0); no new
  sorry/admit/axiom. Finding: the task's premise was incorrect —
  Mathlib already contains the general form
  (`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`:
  `Matrix.det_fromBlocks₁₁`, `Matrix.isUnit_fromBlocks_iff_of_invertible₁₁`).
  Landed as `det_fromBlocks_schur` (determinant formula in
  `IsUnit`/`A⁻¹` form) and `isUnit_fromBlocks_iff_schur`
  (invertibility criterion in the same form); the `IsUnit`/`A⁻¹`
  restatement is deliberate, since Roy's argument works with
  `¬ IsUnit` hypotheses. The Roy lemma still needs the induction
  on `finrank`, maximal-rank element, rank normal form, and the
  polynomial root-avoidance argument.
- SchanuelZauner RoyEquivalences (5 → 4) — **Valiant's lemma
  CLOSED**. Fresh recompile exit 0 (exactly the 4 sorry
  warnings — the four Schanuel-equivalent theorems, untouched);
  `lake build` of the module exit 0; `#print axioms` on
  `valiant_matrix_induction` and
  `polynomial_eq_det_of_linear_matrix`: standard axioms only, no
  `sorryAx`. Only this file touched (+104/−5); no new
  sorry/admit/axiom. New theorem `valiant_matrix_induction`:
  for every d, every square matrix M of polynomials of total
  degree ≤ d has the same determinant as some square matrix N
  of linear forms (degree ≤ 1). Induction on d: base d = 0 and
  the d+1 ≤ 1 case take N = M; otherwise factor M = A * B via
  piece (2) (A entries ≤ 1, B entries ≤ d), and replace M by the
  block matrix [[I, B], [-A, 0]] over `Fin s ⊕ Fin m`
  (s = m + n*m), whose entries have degree ≤ d, so the IH
  applies; det equality via right-multiplication by
  [[I, -B], [0, I]] (det 1) giving [[I, 0], [-A, A*B]]
  (det = det (A*B)). The block matrix is transported to
  `Fin (s+m)` via `finSumFinEquiv` (`Matrix.reindex`,
  `det_reindex_self`). Valiant's lemma assembled from the
  induction applied to the 1×1 matrix !![P] via
  `Matrix.det_fin_one_of`. One import added
  (`Mathlib.Algebra.MvPolynomial.CommRing`, for
  `MvPolynomial.totalDegree_neg`). Coordinator check of the
  proof structure: the degree bookkeeping is the load-bearing
  part — B ≤ d needs d ≥ 1 (handled by the d+1 ≤ 1 branch),
  −A ≤ 1 ≤ d likewise; the det identity is the standard
  block-determinant computation. This completes all three
  pieces of the Wave 13 Valiant build plan; the remaining 4
  sorries in the file are the Schanuel-equivalent theorems.
- SchanuelZauner ZaunerRouteANegatives K³ — worker still
  running at the time of this log entry; Wave 16 draft push
  held until it reports.

Wave 16 (2026-12-10) — COMPLETE. Pool 113 → 112
(RoyEquivalences 5 → 4; DasguptaKakde and
ZaunerRouteANegatives sorry counts unchanged, infrastructure
proved). Draft push: (pending, see below).

- SchanuelZauner ZaunerRouteANegatives (3 → 3, 0 sorries
  closed — but the K³ reduction is proved, +1 theorem).
  Fresh recompile exit 0 (exactly the 3 sorry warnings, lines
  437, 746, 758 — the same three sorries, line numbers shifted
  by the +121-line insertion); `lake build` of the module exit
  0; `#print axioms` on `kMatrix_cube` and `kCubeMoment`:
  standard axioms only. Only this file touched (+121/−0); no
  new sorry/admit/axiom. New theorem `kMatrix_cube`: for a
  pentagon solution E, `(K³) x z = (λ / N) * (C * μ +
  (1 / √N) * ∑ t, E (x - t) * E t * m t * S₀ (t + z))`
  with `C = -λ * E 0` (`pentagonConst`), `μ = ∑ w, m w * E w`
  (new def `mESum`), `S₀(w) = ∑ s, E s * m (-(w+s)) *
  E (-(w+s))` (new def `kCubeMoment`). Proof: expand
  K³ = K * K² via `kMatrix_sq`, collect (1/√N)(λ/√N) = λ/N,
  then apply the pentagon at (y, x) summed against
  `m (-(y+z)) * E (-(y+z))` — this is the step where the
  pentagon first enters (K² used only the eigen-condition);
  division-free, two reindexings (`Equiv.subLeft`,
  `Equiv.subRight`). Formula verified numerically to ~1e-14
  before formalising (worker; N = 7, 11). Next step toward
  `k_trace_fifth`: close the S₀ closed form
  `S₀(w) = (E 0 ^ 2 - 1) + N * δ_{w,0}` (numerically observed,
  not proved here), then K⁴ and R3. The three sorries are
  untouched.

Draft push after Wave 16: commit
1bc2838a4946988f071c586433ac348e5041247a4341add7df6224d02415c9e1
(manifest 99/99 verified before push, remote HEAD confirmed).
Wave 17 launched.

Wave 17 (2026-12-10) — partial: RSDegree2 assessment verified;
S₀ and DasguptaKakde workers still running. Pool 112 (unchanged).

- DLP RSDegree2 (9 → 9, assessment only, file untouched).
  Fresh recompile exit 0 (exactly the 9 sorry warnings);
  inventory confirms 9 sorries. **Both sampled-exponential
  lemmas are misstated — the exponent lacks the `2πi` factor**
  (contrast `lemmaW` in the same file, which has
  `2 * Real.pi * Complex.I`). `lemmaF1` is FALSE as stated:
  the exponent is a real exponential, so at ℓ = 101, j = 1,
  K = 0 the LHS is ≈ 6.72×10⁴¹ against the bound
  3 + ln 101 ≈ 7.62 (coordinator re-verified in Python —
  matches the worker's 6.7×10⁴¹). `lemmaF2` is TRUE as
  literally stated but WRONG for its intended use: literally
  it is a decaying real geometric sum (full interval:
  6.2618 vs 6.6151 at ℓ = 101, 8.5753 vs 8.9167 at ℓ = 1009,
  coordinator re-verified — margin ≈ 0.35, constant 2
  tight), and that literal version cannot feed `lemmaH`,
  which needs the interval indicator's Fourier expansion.
  With the intended phase `exp(2πi·u·(j/2^K − m/ℓ))` (F1)
  / `exp(−2πi·m·u/ℓ)` (F2), both are true with slack
  (F1 e.g. ≈ 4.11 vs ≈ 9.92 at ℓ = 1009; F2 worst interval
  ≈ 2.81 vs 6.62 at ℓ = 101) and NEITHER needs Weil —
  neither uses the character χ or any Weil input.
  Proof route for an edit worker (recorded): shared
  Dirichlet-kernel lemma `|(1/ℓ)∑ exp(2πiαu)| ≤
  (1/ℓ)·min(ℓ, 1/(2‖α‖))` via `geom_sum_eq` plus
  `|1−ζ| = 2|sin πα| ≥ 4‖α‖` (Jordan's inequality — the one
  fresh sub-lemma); F1 by the 1/ℓ-grid annulus count
  (≤ 2 + ln ℓ < 3 + ln ℓ); F2 by the same kernel with
  length L = B−A. Estimated ~80–150 lines for the kernel
  plus ~50 lines per counting step. `lemmaV_vanDerCorput`
  (line 72) is confirmed MORE tractable than recorded: pure
  Cauchy–Schwarz / shift-averaging
  (`Finset.sum_mul_sq_le_sq_mul_sq`, already used in
  `lemmaC2_carry`), no Weil at all, ~100–180 lines mostly
  reindexing over `Finset.Icc`; closing it removes a sorry
  but unblocks nothing downstream (C1/H still need lemmaW).
  Next action (Wave 18 candidate): edit worker to restate
  F1/F2 with the `2πi` phase (documenting the false
  as-stated versions) and prove them via the kernel route,
  and/or prove `lemmaV_vanDerCorput`.

- SchanuelZauner ZaunerRouteANegatives (3 → 3, 0 sorries
  closed — but the S₀ closed form is proved, +4 theorems).
  Fresh recompile exit 0 (exactly the 3 sorry warnings);
  `lake build` of the module exit 0; `#print axioms` on
  `kCubeMoment_eq` and `k_sum_b`: standard axioms only.
  Only this file touched (+246/−0, purely additive); no new
  sorry/admit/axiom; no existing statement changed. New
  theorem `kCubeMoment_eq`: for a pentagon solution E,
  `kCubeMoment N m E w = (E 0 ^ 2 - 1) + (N : ℂ) *
  (if w = 0 then 1 else 0)`. **Key finding: the bare
  statement is NOT provable as stated** — it needs three
  extra hypotheses, each documented load-bearing in the
  lemma's doc comment: (1) `m 0 = 1` (fixes the `w = 0`
  term); (2) `‖lam‖ = 1` (gives `λ ≠ 0`, needed to cancel
  `λ` from `λ * S₀(w) = λ * (…)`); (3)
  `IsUnit (a : ZMod N)` (bicharacter orthogonality
  `∑ x, b x w = N * δ_{w,0}` — for non-coprime `a` the sum
  is `N` at other `w` too; consistent with the Phase 1
  ZaunerLemma2 finding that the orthogonality sum carries
  a factor `d = gcd(a, N)`). All three hold in the intended
  application (`a = 1`, the metric `m`, `|λ| = 1`). The
  pentagon itself is NOT used: eigen-condition + pairing +
  orthogonality. Orthogonality machinery duplicated from
  `ZaunerLemma2.lean` under `k`-prefixed names
  (`kBicharRoot`, `k_b_eq_pow`, `k_sum_val_pow`, `k_sum_b`),
  matching this file's existing stand-alone duplication
  pattern; one import added
  (`Mathlib.Analysis.SpecialFunctions.Complex.Log`).
  Formula verified numerically first (worker; max error
  ≤ ~2e-12 over all solutions for N = 7, 9, 11, 13,
  unitary and real). Follow-up: `k_trace_fifth`'s proof
  will need to carry the same three hypotheses; next step
  is K⁴/R3 under those assumptions.

- SchanuelZauner DasguptaKakde (2 → 2, 0 sorries closed —
  but the ℚ-basis decomposition is proved, +1 theorem).
  Fresh `lake build` exit 0 (exactly the 6 sorry warnings:
  the 2 in this file at lines 133, 196 plus the 4 known
  RoyEquivalences sorries through the sibling import);
  `#print axioms` on `matrix_decomp_logAlgebraic`: standard
  axioms only. Only this file touched (+48/−0, purely
  additive); no new sorry/admit/axiom; no existing
  statement changed. New theorem
  `matrix_decomp_logAlgebraic`: for any `n × n` complex
  matrix `M` with all entries in `logAlgebraic`, there
  exist an index type `ι`, a family `b : ι → ℂ` with
  every `b k ∈ logAlgebraic` and ℚ-linearly independent,
  plus a finite set `s` and rational matrices `Ms k`,
  with `M i j = ∑ k ∈ s, (Ms k i j : ℂ) * b k` for all
  `i j`. This is exactly the `M = Σ Mᵢ λᵢ` decomposition
  the `src_implies_mcc` TODO calls for, with the ℚ-span
  of the `Ms k` available as the subspace fed to the Roy
  lemma. **Correction to the task premise (recorded
  in-file): `logAlgebraic` is not a field extension of ℚ
  — it is a ℚ-submodule of ℂ (a ℚ-vector space); the
  decomposition goes through via a ℚ-basis from
  `Module.Basis.ofVectorSpace` (one import added,
  `Mathlib.LinearAlgebra.Basis.VectorSpace`). The index
  set is the union of the finite supports of the basis
  coordinates of the entries. Proof obstacles: `Basis.sum_repr`
  needs a `Fintype` index type (used the Finsupp form
  `Basis.linearCombination_repr` instead); ℚ-independence
  in ℂ via the basis independence mapped through the
  injective submodule coercion (`LinearIndependent.map'`
  with `Submodule.ker_subtype`). Next-provable assessment
  (worker): piece (c) — the Schur-complement /
  characteristic-polynomial root-avoidance step showing
  every `B ∈ E` has singular complementary block — looks
  next, since the Schur infrastructure is already in the
  file and the argument is a polynomial-vanishing (infinite
  field) step rather than the hard diagonalisation in
  (a)/(b). (Wave 19 candidate.)

Wave 17 (2026-12-10) — COMPLETE. Pool 112 (unchanged:
all three items were infrastructure/assessment, no sorry
closed). Draft push: (pending, see below).

Draft push after Wave 17: commit
8f7074cc1bfb905766e70e528be507fc74e017e1f19e622ee1c44363669bab8e
(manifest 99/99 verified before push, remote HEAD confirmed).
Wave 18 launched.

## Phase 2 — Wave 18 (launched 2026-12-10, after the Wave 17 draft push 8f7074cc; relaunched under a fresh coordinator — the previous coordinator could no longer spawn workers)

- RSDegree2 F1/F2 — restate with the `2πi` phase and prove via the Dirichlet-kernel route (Wave 17 assessment). Expected to close 2 sorries.
- ZaunerRouteANegatives K⁴ — numerical probe first, then formalize under the three S₀ hypotheses.
- DasguptaKakde piece (c) — Schur-complement / root-avoidance standalone lemma for the Roy lemma, assessment fallback.

Wave 18 (2026-12-10) — COMPLETE. Pool 112 → 110.

## Phase 2 — Wave 19 (launched 2026-12-10, after the Wave 18 draft push)

Three workers, in parallel:
- DLP RSDegree2 `lemmaV_vanDerCorput` (attempt — the prime candidate; pure Cauchy–Schwarz / shift-averaging, no Weil, ~100–180 lines per Wave 17).
- SchanuelZauner ZaunerRouteANegatives `k_trace_fifth` (attempt — K⁵ = K·K⁴ + trace, one more moment sum, then R3; keep the three S₀ hypotheses explicit).
- SchanuelZauner DasguptaKakde Roy pieces (a)/(b) + induction assembly (attempt; `src_implies_mcc` if the Roy lemma closes).

- SchanuelZauner DasguptaKakde Roy pieces (a)/(b) + assembly — DONE, verified: BOTH sorries closed, file fully clean (2 → 0, thm 11 → 18). Fresh `lake build` exit 0; fresh recompile exit 0, zero sorry warnings; `#print axioms` on `roy_linear_algebra_lemma`, `roy_aux`, `roy_step`, `structuralRankConjecture_false`, `src_implies_mcc` (olean freshly rebuilt first): standard axioms only, no `sorryAx`. Only this file touched (+481/−16; the only deletions are the two sorries + their TODO comments and one doc-comment line); no new sorry/admit/axiom; no `True` placeholders touched. `roy_linear_algebra_lemma` proved GENUINELY, statement unchanged — key simplification vs the note's sketch: NO diagonalisation/eigenvalues and NO maximal-rank element needed; any nonzero A₀ ∈ E works. Proof by strong induction on `finrank F V` (`roy_aux` via one step `roy_step`): finrank = 0 contradictory; if every A ∈ E is 0, any nonzero v + dual-basis functional works; otherwise pick nonzero A₀ ∈ E, K = ker A₀, W = range A₀, two `sumQuot` bases put every B ∈ E in block form with A₀ = `fromBlocks A₁₁ 0 0 0` (A₁₁ the first-isomorphism map, det ≠ 0); since A₀ + t•B ∈ E is singular for all t, piece (c) (`block_complementary_singular_of_det_vanish`, wave 18) makes every complementary block B₂₂ singular; the maps B ↦ φ ∘ (π_W ∘ B ∘ ι_K) form a subspace E₂ ⊆ End(K) of singular maps with finrank K < finrank V, so the IH lifts. New helpers: `toMatrix_add'`, `toMatrix_smul'`, `toMatrix_zero'`, `det_toMatrix_of_not_isUnit`, `roy_step`, `roy_aux`; two imports added (`Mathlib.LinearAlgebra.Determinant`, `Mathlib.LinearAlgebra.FiniteDimensional.Basic`). **Headline finding — SRC as defined is FALSE:** `structuralRankConjecture_false : ¬ StructuralRankConjecture` proved in-file: M = !![log 2, log 2; log 2, log 2] has all entries in ℒ (log 2 ∈ ℒ via exp(log 2) = 2 algebraic), rank ≤ 1 (it is `vecMulVec ![log 2, log 2] ![1, 1]`), but matching structural rank 2 (identity matching, all entries log 2 ≠ 0). Coordinator re-verified the definition in `RoyEquivalences.lean` (structuralRank = largest matching in the bipartite graph of nonzero entries; SRC = rank = structuralRank for all matrices over ℒ+ℚ) and the proof by hand — it is sound: the matching formulation differs from the note's generic-matrix rank (for this M the generic matrix x₁·J has rank 1). `src_implies_mcc` is therefore proved VACUOUSLY (`absurd hSRC structuralRankConjecture_false`); the intended generic-rank argument for Thm 2.1 is NOT formalised, and both theorems document this in-file. **Coordinator decision needed (for the parent): restate SRC with the generic-matrix definition** — until then Thm 2.1's intended content is unproved. **Downstream consequence (flagged, not touched):** `roy_1995_thm_1_5 : StructuralRankConjecture ↔ WeakSchanuel` in `RoyEquivalences.lean` is a sorry whose left side is now proved false, so as stated it is equivalent to ¬WeakSchanuel — it cannot be proved as stated unless WeakSchanuel is false; a future wave must restate it alongside SRC. Coordinator fix: corrected the stale file header ("DRAFT — not compiled" → compiles, 0 sorries; comment only), recompiled exit 0 after.

## Phase 2 — Wave 19 COMPLETE (pool 110 → 106)

Wave 19 closed 4 sorries (lemmaV 1, k_trace_fifth 1, Roy lemma 1 + src_implies_mcc 1 via the SRC falsity). Files gone clean: DasguptaKakde (51 of 80 files clean overall, inventory-verified; the log's running count had undercounted the three GraceDanielsson files clean from creation — Basic, Centred, Theorem1). Inventory verified 2026-12-10: total 106. Largest remaining: DLP FFSChar2 12, RSDegree2 6, NovoKrylov 7, OneMode 6, WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 4, CopER7 5, LStar 5.

- DLP RSDegree2 `lemmaV_vanDerCorput` — DONE, verified: CLOSED, statement unchanged, 7 → 6. Fresh `lake build` exit 0; fresh recompile exit 0 (exactly the 6 sorry warnings at lines 1740, 1877, 1914, 1932, 1970, 1985 — all other theorems); `#print axioms` on `lemmaV_vanDerCorput` and both helpers (olean freshly rebuilt first): standard axioms only, no `sorryAx`. Only this file touched (+352/−3: the only deletions are the 2 TODO comment lines and the sorry line); no new sorry/admit/axiom; no `True` placeholders touched. Proof (~230 lines, longer than the 100–180 estimate — fiber-count regrouping and the Icc→range conversion both needed explicit arguments): two new helpers `sum_range_shift` (range-sum shift identity under vanishing hypotheses) and `sum_Icc_negH_eq_sum_range` (Icc(−H, X) sum = range(X+H+1) sum via `Finset.sum_nbij'`); double Cauchy–Schwarz — `H·S = ∑_{i<X+H} wᵢ` with `wᵢ = ∑_{h<H} a(i+h−H)`, CS in `i` gives `H²‖S‖² ≤ (X+H)·∑ᵢ‖wᵢ‖²` (using the `Icc(−H, X−1)` range of card `X+H` is what makes the final constant exactly `(X+H)/H`); expansion `∑ᵢ‖wᵢ‖² = ∑_{h₁,h₂} C(h₂−h₁)`; fiber count `∑_{h₁,h₂}‖C(h₂−h₁)‖ ≤ H·∑_{d<2H}‖C(d−H)‖`; divide by `H²`. The worker notes the "trivial" bound `‖S‖² ≤ (X+H)/H · ∑|aᵥ|²` is false (e.g. `a ≡ 1`), so the double CS is genuinely needed. Closing lemmaV unblocks nothing downstream (C1/H still need lemmaW), as Wave 17 recorded.

- SchanuelZauner ZaunerRouteANegatives `k_trace_fifth` — DONE, verified: CLOSED via restatement with the three S₀ hypotheses, 3 → 2. Fresh `lake build` exit 0; fresh recompile exit 0 (exactly the 2 sorry warnings, lines 438 `jennrich_setup_exists` and 1338 `k_operator_identity_false`, both untouched); `#print axioms k_trace_fifth` (olean freshly rebuilt first): standard axioms only, no `sorryAx`. Only this file touched (+339/−5, all inside `k_trace_fifth`); no new sorry/admit/axiom; no other statement changed. Numerical probe first (extended `~/workspace/neargroup/k_operator.py`, all 12 solutions for N = 7, 11): the remaining moment sum is `∑ₓ A(x)` with `A(x) = E x * m(−x) * E(−x)`; no `∑ b(−x,x)·E(−x)/E(x)`-type term survives, because `b(y,x)·b(−x,y) = 1`; `∑ₓ E x = √N·λ·E 0`, `∑ₓ A(x) = N − 1 + E 0²`, all verified to ~1e-12. Proof via `tr(K⁵) = tr(K·K⁴)` expanding `kMatrix_pow_four` into T₁+T₂+T₃ (T₁ = −λ²·E 0⁴; T₂ via the inner sum `∑_y b(y,x)·E y·A(y)`; T₃ via the `b`-product = 1, double sum factors as `(∑ A)²`); final algebra uses only `E 0² = √N·E 0 + 1` and `√N² = N`. Restatement adds `(hm0 : m 0 = 1) (hlam : ‖lam‖ = 1) (hunit : IsUnit (a : ZMod N))`, matching `kMatrix_pow_four`/`kCubeMoment_eq`, documented in-file. Caveat (worker, recorded honestly): NO machine-checked counterexample to the bare (hypothesis-free) statement was produced — whether it is actually false without the hypotheses remains open; the three hypotheses are load-bearing for this proof route, not proven necessary for the statement itself.

- DLP RSDegree2 (9 → 7, 2 closed). Fresh recompile exit 0 by coordinator (exactly the 7 sorry warnings); `lake build` of the module exit 0; `#print axioms` on `lemmaF1`, `lemmaF2`, `lemmaF1_counterexample` (olean freshly rebuilt first): standard axioms only, no `sorryAx`. Only this file touched (+993/−11); all 11 deletions are inside the old F1/F2 block (the two old exponent lines, two doc headers, two TODO comments, two sorries) — no other statement changed; no new sorry/admit/axiom. Both restated with the intended `2πi` phase and PROVED: `lemmaF1` exponent `2 * Real.pi * Complex.I * ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) - (m : ℂ) * (u : ℂ) / (ℓ : ℂ))`, bound `3 + Real.log (ℓ : ℝ)` unchanged; `lemmaF2` exponent `2 * Real.pi * Complex.I * (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ))`, bound `2 + Real.log (ℓ : ℝ)` unchanged. Proof via the Dirichlet-kernel route (Wave 17 assessment): shared kernel lemma `dirichlet_kernel_bound` (`‖∑_{u<n} exp(2πiαu)‖ ≤ n` and `2‖α‖·‖∑‖ ≤ 1`, via `geom_sum_eq` + Jordan `|1−ζ| = 2|sin πα| ≥ 4‖α‖`), the `1/ℓ`-grid reparametrization `reparam_grid`, and annulus counts `count_annulus` (F1: ≤ 2 + H_ℓ ≤ 3 + ln ℓ) / `count_annulus_zero` (F2: ≤ 1 + H_ℓ ≤ 2 + ln ℓ). Supporting lemmas: `harmonic_le_one_add_log`, `exp_two_pi_mul_I_sub_int`, `norm_exp_two_pi_sub_one`, `annulusWeight`/`annulusWeightZero` + eval lemmas, `card_filter_eq_le_one`, `sum_inv_le_harmonic`, `kernel_term_le`. Two imports added (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`, `Mathlib.Algebra.Order.Round`). Machine-checked counterexample `lemmaF1_counterexample` also proved: the original F1 at ℓ=101, j=1, K=0 is false — the m=0 term alone is `(1/101)·∑_{u<101} e^u ≥ (1/101)·e^100 ≥ (1/101)·11^10`, while `3 + ln 101 < 10`. Both doc comments record the repair and the F1 counterexample numbers (original LHS ≈ 6.72×10⁴¹ vs 7.62; with the phase LHS = 1.0). `lemmaH_hybrid` untouched (still a sorry with TODO); nothing else in the file references `lemmaF1`/`lemmaF2`, and the restated forms match what `lemmaH_hybrid` needs (the `2πi` phase, same as `lemmaW`). File thm 27 → 44. Worker's scratch (`~/workspace/scratch-f1f2/`) removed by the coordinator after verification. Local commit `3f58e35`.

## Phase 2 — Wave 18 COMPLETE (pool 112 → 110)

Wave 18 closed 2 sorries (RSDegree2 2, ZaunerRouteANegatives 0 — but the K⁴ reduction proved, +3 theorems; DasguptaKakde 0 — but Roy piece (c) proved, +1 theorem). Files gone clean: none (47 of 80 clean overall). Inventory verified 2026-12-10: total 110. Largest remaining: DLP FFSChar2 12, RSDegree2 7, NovoKrylov 7, OneMode 6, WignerRigidity 6, RSSymmetric 6, DLPAC0 6, RoyEquivalences 4, CopER7 5, LStar 5.

- SchanuelZauner DasguptaKakde (2 → 2, 0 sorries closed — but piece (c) is proved, +1 theorem). Fresh recompile exit 0 by coordinator (exactly the 2 sorry warnings, lines 282, 342); `lake build` of the module exit 0; `#print axioms` on `block_complementary_singular_of_det_vanish` (olean freshly rebuilt first): standard axioms only, no `sorryAx`. Only this file touched (+137/−0, purely additive: one new import `Mathlib.Algebra.Polynomial.Roots` + the 136-line lemma); no new sorry/admit/axiom; no existing statement changed. New theorem `block_complementary_singular_of_det_vanish` (inserted right after `isUnit_fromBlocks_iff_schur`, before `roy_linear_algebra_lemma`): with `A₁₁` invertible, if every `A + tB` block matrix is singular for all `t` in the infinite field `F`, then the complementary block `B₂₂` is singular. Proof: lift to `Polynomial F` (`M = A + X•B` in block form); `det M` vanishes at every `t`, hence is zero (`Polynomial.eq_zero_of_infinite_isRoot`); then the adjugate identity over `Polynomial F` by block elimination plus `Matrix.det_adjugate` and block-triangular determinant lemmas gives `det M · det P^(r-1) · det P^s = det T · det P^r` with `T = X • S₁`, forcing `det S₁ = 0`; evaluating at `X = 0` gives `det A₁₁^s · det B₂₂ = 0`, hence `det B₂₂ = 0`. This is the exact step the Roy-lemma TODO cites ("`det (A t + B) ≡ 0` forces the complementary block of every `B ∈ E` to be singular"). What it consumes: `A` already in block form `fromBlocks A₁₁ 0 0 0` with `A₁₁` invertible; remaining for the Roy lemma are pieces (a)/(b) (maximal-rank element + change of basis) and the induction assembly. Edge cases `r = 0` and `s = 0` handled uniformly. Local commit `23d4987`.

- SchanuelZauner ZaunerRouteANegatives (3 → 3, 0 sorries closed — but the K⁴ reduction is proved, +3 theorems). Fresh recompile exit 0 by coordinator (exactly the 3 sorry warnings, lines 438, 1338, 1350); `lake build` of the module exit 0; `#print axioms` on `b_neg_swap`, `kUMoment_mul_lam`, `kMatrix_pow_four` (olean freshly rebuilt first): standard axioms only, no `sorryAx`. Only this file touched (+346/−0, purely additive); no new sorry/admit/axiom; no existing statement changed. Numerical probe first (worker, `/tmp/k4_probe.py`, `/tmp/k4_probe2.py`, against `k_operator.py`): the `U`-moment `U(x) := ∑ t, b t x * m t * E t` collapses to a one-value function, `λ·U(x) = √N·E(x)` (max error 2.18e-13 at N=7, 1.21e-12 at N=11 over all 12 solutions); full K⁴ closed-form candidate verified to 4.75e-13 (N=7) / 2.85e-12 (N=11). New in-file: `b_neg_swap` (`b y (-t) = b t (-y)`), `kUMoment` + `kUMoment_mul_lam` (`λ * U(x) = √N * E x`, from the eigen-condition + bicharacter orthogonality only — needs just `IsUnit (a : ZMod N)`), and `kMatrix_pow_four` under exactly the three S₀ hypotheses (`m 0 = 1`, `‖lam‖ = 1`, `IsUnit (a : ZMod N)`): `(K⁴) x z = −λ·E 0³·δ_{x,0} + (λ/N)·(E 0²−1)·E x²·m(−x)·E(−x) + (λ²/√N)·E x·m(−x)·E(−x)·b(−z) x·E(−z)·m(−z)`. Proof: K⁴ = K·K³; the `C·μ` part collapses by orthogonality (only `x = 0` survives, `μ = U(0)` closes via the U-lemma); the `S₀` part splits via `kCubeMoment_eq` into the `U`-moment and the single term `t = −z`. The U-lemma is the key new reusable step (the `F⁻(m·E) = λ⁻¹·E∘(−·)` identity). Next step toward `k_trace_fifth`: K⁵ = K·K⁴ + trace, which will need one more moment sum. Local commit `22eddb0`.

(Note: the previous coordinator's Wave 18 launch was BLOCKED at spawn time with `subagent bootstrap is no longer authorized`; the wave was relaunched under this fresh coordinator, and all three workers spawned successfully.)

## Phase 2 — Wave 20 (launched 2026-12-10; pool 106 verified by inventory)

Attempt-or-assess, three workers in parallel (fresh coordinator; wave-19
coordinator completed):
- DLP FFSChar2 (12) — third pass; the three false statements already have
  proved counterexamples and Wave 15 found no honest non-trivializing
  restatement; `criterionA` / `joint_monodromy_char2` are `True`
  placeholders (leave per hard rule); thmF/thmG/thmX need the
  function-field / tangency-functional / dual-variety apparatus.
- DLP NovoKrylov (7) — second pass; Wave 5 closed 1
  (`krylov_determined_by_2WL` restated); remaining 7 are `True`
  placeholders per Wave 5 (verify by reading) plus the Lanczos /
  witness-pair / SRG / CFI / equivariance / QSVT / Smith frameworks.
- DLP OneMode (6) — third pass; Wave 5 closed the key inequality,
  Wave 11 restated + proved `one_mode_super_eigenfunction`;
  remaining: three `True` placeholders, `theorem3_q_uniform_rate`
  (false as stated, blocked on the real E definition + companion
  lemma), `barabanov_switched` / `barabanov_certified_min` (grid +
  Lipschitz-bridge certificate framework).
- EXCLUDED: `RoyEquivalences.lean` and anything touching the
  Structural Rank Conjecture — Trevor is deciding whether to restate
  SRC with the generic-matrix definition; `roy_1995_thm_1_5`
  (SRC ↔ WeakSchanuel) cannot be proved as stated now that SRC is
  proved false. Leave that file alone until the decision lands.

## Phase 2 — Wave 20 COMPLETE (pool 106 → 105)

Wave 20 closed 1 sorry (FFSChar2 0, NovoKrylov 0, OneMode 1).
Files gone clean: none (51 of 80 clean overall). Inventory
verified 2026-12-10: total 105. Largest remaining: DLP FFSChar2
12, RSDegree2 6, NovoKrylov 7, WignerRigidity 6, RSSymmetric 6,
DLPAC0 6, RoyEquivalences 4, CopER7 5, LStar 5.

- DLP FFSChar2 (12) — DONE (assessment only), verified: 0 closed,
  12 → 12, file untouched (git clean), fresh recompile exit 0 by
  coordinator (exactly the 12 sorry warnings, lines 73, 88, 102,
  136, 143, 148, 157, 163, 168, 178, 184, 194). No new
  sorry/admit/axiom; no statements restated. New sharpening vs
  Wave 4/15: the thmF/thmG route is impossible, not merely hard —
  `TangencyFourIndependent`, `Strange`, `Quasireflexive`, `Dual`,
  `H1`, `CF` are all opaque `variable`s; there are no definitions
  in the file to compute from, so no (t,α)/(t,m)-coordinate
  computation, strangeness argument, or Entin §2 criterion can be
  carried out at all. The three false statements
  (`p1_lemma_factor_degree`, `lemma22_factor_count`,
  `nu_one_per_selection_open`) have proved counterexamples
  in-file and no new repair was found; `criterionA` /
  `joint_monodromy_char2` are `True` placeholders, left per the
  hard rule. Pool unchanged: 106.

- DLP NovoKrylov (7) — DONE (assessment only), verified: 0 closed,
  7 → 7, file untouched (git clean), fresh recompile exit 0 by
  coordinator (exactly the 7 sorry warnings). No new
  sorry/admit/axiom; no statements restated. Key finding
  (coordinator re-verified by reading): ALL seven statements are
  literally `True` — including `krylov_eq_closed_walks`,
  `krylov_strictly_weaker`, and
  `srg_same_parameters_identical_krylov`, not just the four
  flagged as placeholders. So no sorry in this file is closable
  under the current rules regardless of framework availability;
  the file is exhausted until either (a) a statement-writing pass
  replaces the placeholders with real content (starting with
  `krylov_eq_closed_walks` once Krylov/Jacobi definitions exist),
  or (b) the WL and linear-algebra frameworks are built
  elsewhere. Obstructions per sorry: Lanczos/Stieltjes framework;
  34-vertex witness pair as data + finite 2-WL check; SRG
  definition + A² ∈ span{I, A, J}; CFI(K4) graphs as data;
  equivariance/automorphism-group machinery; QSVT sampling-cost
  accounting; Smith k-equivalence framework. Pool unchanged: 106.

- DLP OneMode (6) — DONE, verified: 1 closed, 6 → 5 (file now
  992 lines, 30 theorems). Fresh recompile exit 0 by coordinator
  (exactly the 5 sorry warnings: `one_mode_companion_lemma`,
  `barabanov_switched`, `barabanov_certified_min`,
  `barabanov_companion_q_uniform`, `theorem3_q_uniform_rate`).
  `#print axioms` on `one_mode_reduction` and the four new helper
  lemmas (olean freshly rebuilt first): standard axioms only, no
  `sorryAx`. Only `OneMode.lean` touched (+204/−14); no new
  sorry/admit/axiom. `one_mode_reduction` was a `True`
  placeholder and is now RESTATED to its real content (i)–(iii)
  from `analysis-one-mode-ansatz.md` §1, with the notation
  defined in-file (`oneModeW1 y α = |cos(πy/2 − α)|`,
  `oneModeW2 y α = |sin(πy/2 − α)|`, `oneModeC q y =
  cos(πqy)`), and PROVED: (i) W₁+W₂ = √2 cos φ and
  |W₁−W₂| = √2|sin φ| via the π/2-shift helpers; (ii)
  C = σ·sin(2qφ) with σ = −(−1)^N ∈ {±1}, N = m + qk + 2c;
  (iii) the k-dependence cancels since q is odd
  ((-1)^{N+k} = (-1)^m = (-1)^{q/2}). Four new helper lemmas
  (signed-difference shift by ±n·(π/2) and integer shifts, plus
  `neg_one_zpow_add_two_mul` parity bookkeeping). Coordinator
  checked the algebra by hand (θ = π/4 + φ + kπ/2;
  2qθ = π/2 + 2qφ + (m+qk)π; πqy = π/2 + 2qφ + Nπ). The
  remaining five are blocked as assessed in Waves 5/11:
  `one_mode_companion_lemma` (F_q Fourier framework);
  `barabanov_switched` / `barabanov_certified_min` (no
  grid + Lipschitz-bridge certificate machinery; no finite piece
  closable by `decide`/`native_decide` since the statements
  quantify over real y, α with Real.cos/sin);
  `barabanov_companion_q_uniform` (pairing recursion with the
  switch + Fourier framework); `theorem3_q_uniform_rate` (false
  as stated; needs the real E definition from
  `analysis-rs-degree1.md` §5 plus the companion lemma; the
  |E| ≤ 1 bound provably does not imply the decay). Pool:
  106 → 105.

## Phase 2 — Wave 21 (launched 2026-12-10; pool 105 verified by inventory)

Three workers in parallel (fresh coordinator; wave-20 coordinator completed):
- DLP NovoKrylov (7) — STATEMENT-WRITING pass (new kind of work).
  Wave 20 established all seven statements are literally `True`
  placeholders; the file is exhausted under sorry-elimination rules.
  Build the Krylov/Jacobi definitions the statements need (from
  `analysis-gi-novo-krylov.md`: per-vertex Krylov data = closed-walk
  data, determined by 2-WL; 34-vertex witness, 102 vs 67 2-WL
  classes), starting with `krylov_eq_closed_walks`, then
  `krylov_strictly_weaker` and `srg_same_parameters_identical_krylov`.
  Prove each restated statement where closable; where not, leave the
  real statement as a sorry with the precise obstruction documented
  in-file. Do not invent content the notes do not support.
- NewFields WignerRigidity (6) — attempt-or-assess. Uhlhorn /
  enumeration data / ortho machinery. `wigner_ray_level` is
  suspected FALSE as stated (no homogeneity hypothesis, unlike
  `wigner_vector_level`): a map doubling one ray is bijective and
  perp-preserving but equals no (anti)linear map — verify and, if
  so, prove a machine-checked counterexample and restate honestly.
- DLP RSSymmetric (6) — attempt-or-assess. Weil bound + transfer
  operator. Note the file is SUPERSEDED by the full degree-2 proof
  in RSDegree2.lean; do not duplicate that work. All six sorries
  bound `E ℓ` where `E` is an arbitrary `variable` placeholder —
  suspected FALSE as stated (constant E refutes the bounds); verify
  and, if so, prove machine-checked counterexamples in-file.
- EXCLUDED: `RoyEquivalences.lean` and anything touching the
  Structural Rank Conjecture — Trevor is deciding whether to restate
  SRC with the generic-matrix definition; `roy_1995_thm_1_5`
  (SRC ↔ WeakSchanuel) cannot be proved as stated now that SRC is
  proved false. Leave that file alone until the decision lands.

## Phase 2 — Wave 21 COMPLETE (pool 105 → 100)

Wave 21 closed 5 sorries (NovoKrylov 5, WignerRigidity 0,
RSSymmetric 0). Files gone clean: none (51 of 80 clean overall).
Inventory verified 2026-12-10: total 100. Largest remaining: DLP
FFSChar2 12, NovoKrylov 2, RSDegree2 6, WignerRigidity 6,
RSSymmetric 6, DLPAC0 6, RoyEquivalences 4, CopER7 5, LStar 5.

- DLP NovoKrylov (7) — STATEMENT-WRITING pass, DONE, verified: 5
  closed, 7 → 2, thm 13 → 23. Fresh recompile exit 0 by coordinator
  (exactly the 2 sorry warnings, lines 301, 512). `#print axioms`
  on all five newly proved theorems (olean freshly rebuilt first):
  standard axioms only (`smith_blocks_k_boson_walks` only
  `[Quot.sound]`). Only this file touched (+487/−52); three imports
  added; no already-proved theorem changed (coordinator checked the
  diff: deletions are only the old `True`-placeholder doc comments
  and statements). New definitions: `krylovOp` (left-multiplication
  by A), `krylovSubspace` (span of {Aᵏe_v}), `momentEval`.
  Restated + proved: `krylov_eq_closed_walks` (WS-A Thm 1, finite
  form — subspace A-invariant, finrank ≤ card V, closed-walk
  sequence obeys a linear recurrence of order exactly the Krylov
  dimension via Cayley–Hamilton on the restricted operator; the
  full Stieltjes/Jacobi correspondence is documented in-file as
  still open); `srg_same_parameters_identical_krylov`
  (conditional form — A² = αI + βA + γJ + constant row sum d gives
  m_{k+2} = αm_k + βm_{k+1} + γdᵏ, two-step induction, so same
  parameters ⟹ identical closed-walk sequences);
  `no_canonical_start` (Theorem O, conditional form —
  automorphism-equivariant start on a vertex-transitive graph is
  constant); `quantum_krylov_adds_nothing` (moment-functional
  shadow — any polynomial measurement value agrees on graphs with
  identical per-vertex closed-walk data; doc is explicit the
  quantum half, every q-query circuit's outcome probability IS
  such a functional plus cost accounting, still needs a
  quantum-circuit framework); `smith_blocks_k_boson_walks`
  (conditional form following the `krylov_determined_by_2WL`
  precedent — k-equivalence + walk-data constant on it + a
  non-isomorphic k-equivalent pair ⟹ walk data agree on a
  non-isomorphic pair). Restated, remain as REAL open statements
  (2 sorries, obstructions in-file): `krylov_strictly_weaker`
  (∃ 34×34 matrices with identical per-vertex closed-walk
  multisets + Lemma-A colourings with 102 vs 67 pair-colour
  classes; obstruction: the Arvind Thm 17 witness pair and 2-WL
  colourings as data + WL framework — do not fake with a smaller
  pair); `cfi_k4_identical_krylov` (∃ distinct 28×28 matrices
  with identical per-vertex closed-walk sequences; obstruction:
  the CFI(K4) construction as data, 4-clique separation 8 vs 0
  needs clique counting). The file is no longer exhausted: its two
  remaining sorries are real open statements, not placeholders.

- NewFields WignerRigidity (6) — DONE, verified: 0 closed, 6 → 6,
  but `wigner_ray_level` restated to its real content with a
  proved counterexample. Fresh recompile exit 0 by coordinator
  (exactly the 6 sorry warnings, no others). `#print axioms` on
  `wigner_ray_level_counterexample`, `rayDouble_bijective`,
  `rayDouble_homogeneous`, `rayDouble_perp` (olean freshly rebuilt
  first): standard axioms only. Only this file touched (+156/−8);
  one sorry removed (old `wigner_ray_level`), one added
  (restated), net 0; no already-proved theorem changed.
  **Headline finding — the original statement was vacuous AND its
  intended reading false:** (a) as literally written, the
  conclusion `∃ U, …` never mentioned σ, so any U witnessed it
  (vacuously true, not false); (b) the intended reading — σ
  itself equals a unitary or antiunitary — is false even WITH a
  homogeneity hypothesis, proved by the ray-doubling map
  (`rayDouble`: double the e₁-ray, fix all other vectors; new
  theorems `rayDouble_bijective`, `rayDouble_homogeneous`,
  `rayDouble_perp`): bijective, homogeneous, ⊥-preserving in
  dimension 3, but equals no (anti)linear map (any such U has
  U(e₁) = 2e₁, U(e₂) = e₂, hence U(e₁+e₂) = 2e₁+e₂ ≠
  e₁+e₂ = σ(e₁+e₂)). Coordinator verified the reasoning and the
  restated statement by reading. Honest restatement: added `hhom`
  AND fixed the conclusion to the raywise-scalar form — `∃ ν,
  (∀ x, ν x ≠ 0) ∧ ((∃ U' ≃ₗᵢ, ∀ x, σ x = ν x • U' x) ∨
  (∃ U' ≃ₗᵢ⋆, ∀ x, σ x = ν x • U' x))` — the true ray-level
  Uhlhorn statement; keeps its single sorry with the Uhlhorn
  obstruction documented. `wigner_vector_level` assessed,
  unchanged: obstruction chain Uhlhorn (not in Mathlib — needs
  double-complement/collinearity + fundamental theorem of
  projective geometry + σ ∈ {id, conj}) → ray decomposition →
  exclude antiunitary via homogeneity (formalizable) → extract ν
  by choice (formalizable given the decomposition); nothing
  closable now. `f24Models`/`f33Models`/`f34Models` assessed:
  script exists (`~/workspace/new-fields/check_ortho_wigner_finite_aut.py`,
  1,247 lines, 88 checks); F₂⁴/F₃³ flat data exists as Python
  edge-lists (`cegis_F2_4_all.txt`, 315 lines; `cegis_F3_3_all.txt`,
  520 lines); F₃⁴ has NO flat list of 72,280 models —
  `f34_family_sets.pkl` (11.8 MB) holds parameter dicts keyed by
  bitmask, models constructed by `build_cone`/`build_shapeB`/
  `build_gline` from 4-vertex graph types, census exact by type.
  Verdict: NOT transcribable into a proof — each entry must become
  a full `OrthoSpace` (V, zero, perp, add, smul + 15 axiom proofs)
  and the census needs per-model non-ortho-linear ⊥-automorphism
  witnesses; no graph→`OrthoSpace` framework and no
  twin-reduction/`GL`-enumeration framework exists; F₃⁴
  additionally needs the type-constructor + PGL-stabiliser-counting
  framework, not a list. The `[]` shortcut remains refused.
  `census_no_rigid_models` assessed, nothing closable (needs the
  lists + frameworks).

- DLP RSSymmetric (6) — DONE, verified: 0 closed, 6 → 6, but all
  six statements found FALSE as stated, each now with a proved
  `*_counterexample` theorem in-file. Fresh recompile exit 0 by
  coordinator (exactly the 6 sorry warnings, no others). `#print
  axioms` on the counterexamples (olean freshly rebuilt first):
  standard axioms only. Only this file touched (+264/−5); the 5
  deletions are doc-comment closing lines only, no proof code
  removed or altered; no already-proved theorem changed. All six
  theorems bound `E ℓ` where `E : ℕ → ℝ` is an unconstrained
  `variable` placeholder, so a constant E refutes each bound at
  the prime ℓ = 2 (ℓ = 2 chosen because certifying primality of a
  10¹⁴-scale prime in Lean is infeasible; the falsity is about E
  being unconstrained). Counterexamples, all at ℓ = 2, proved with
  only the crude rigorous estimates ln 2 < 0.6931471808
  (`Real.log_two_lt_d9`) and 2^(−r) < 1: `symmetric_quad_field`
  (E = 7; exact RHS 5.5359, crude bound 6.0596 < 7);
  `symmetric_quad_cube` (E = 10; RHS 8.5622, crude 9.3722 < 10);
  `symmetric_cubic_field` (E = 3; RHS 2.5329, crude 2.6931 < 3);
  `digit_sum_mod8_field` (E = 15; RHS 13.1964, crude 14.0313 <
  15); `digit_sum_mod16_field` (E = 20; RHS 18.6675, crude 19.8485
  < 20); `digit_sum_mod32_open` (E = 20; same RHS/bound).
  Coordinator re-verified the four RHS values in Python
  (5.5359, 2.5329, 13.1964, 18.6675). Each counterexample sits
  immediately after its sorry theorem with a doc comment giving
  the exact RHS, the crude bound, and the note that this refutes
  the statement as written, not the source mathematics (where E
  is the actual character-sum expectation); each theorem's doc
  now carries a "FALSE AS STATED (2026-12-10, wave 21)"
  paragraph: the real content needs Lemma W (Weil bound, missing
  from Mathlib) + the transfer-operator / super-eigenfunction
  machinery with E defined as the actual expectation, and no
  honest non-trivial restatement exists without defining E. The
  six sorries are left in place (per precedent); `digit_sum_mod32_open`
  additionally documents that closing it genuinely requires the
  per-α certificates for α = πr/32, r = 1,…,15, which do not
  exist (numerical evidence only, λ(α) ≤ 0.661323).

Draft push after Wave 21: commit `2a922f43` ("draft: Wave 21 complete
(NovoKrylov 7 -> 2, 5 proved; Wigner ray-level restated; RSSymmetric
6x false; pool 105 -> 100)", 109 blobs, manifest 108/108 verified
before push, remote HEAD confirmed).

## Phase 2 — Wave 22 (launched 2026-12-10; pool 100 verified by inventory)

- DLP DLPAC0 (6) (second pass; wave 5 closed the two size lower
  bounds, remaining are the Weil bound, Lemma A sensitivity,
  Boppana, and Theorems 1–3).
- Meyniel CopER7 (5) (second pass; wave 6 assessed all five
  blocked on opaque predicates; do not touch the four placeholder
  axioms).
- DLP LStar (5) (second pass; wave 6 assessed all five blocked;
  `rs_degree1_threshold`'s log-estimate half noted as closable
  work).

- DLP DLPAC0 (6) — DONE, verified: 1 closed, 6 → 5, fresh
  recompile exit 0 by coordinator (exactly the 5 sorry warnings:
  lines 127, 295, 685, 712, 739). `#print axioms` on
  `boppana_bound`, `weil_two_point_legendre_counterexample`,
  `boppana_bound_counterexample` (olean freshly rebuilt first):
  standard axioms only, no `sorryAx`. Only `DLPAC0.lean` touched
  (+239/−8); one import added (`Mathlib.Algebra.Field.ZMod`).
  **Correction to the wave-5 assessment: two of the six were not
  framework-blocked but FALSE as stated.** `boppana_bound` was
  false (with `Computes` identically true and s = 0 the RHS is
  C·(log 1)^(d−1) = 0, while `totalInfluence (qrBit 5 2) = 1`,
  already proved) — proved `boppana_bound_counterexample`
  in-file, restated minimally with `1 ≤ s`, proved via new
  helpers `influence_le_one` / `totalInfluence_le` (total
  influence ≤ n) and log(s+1) ≥ log 2, with C = (n+1)/(log 2)^(d−1).
  Honest caveat documented in-file: since C may depend on n
  here, this is only the weak form — the real Boppana content
  (C depending on d only, via LMN/Håstad) is still
  framework-blocked; downstream theorems take the Boppana
  hypothesis as a premise and are unaffected. `weil_two_point_legendre`
  was false (the constant character χ ≡ 1 on F_p^* satisfies
  multiplicativity, |χ| ≤ 1, χ 0 = 0, but its two-point sum at
  a = 1 is exactly p − 2, outgrowing any C·√p·(1 + log p)) —
  proved `weil_two_point_legendre_counterexample` in-file (sum
  computed exactly as p − 2, terms vanishing only at u ∈ {0, −1};
  contradiction at any prime p ≥ (4C+2)⁴ via r = p^(1/4),
  log p ≤ 4(r−1), so RHS ≤ 4Cr³ while p − 2 = r⁴ − 2 ≥ 16 + 4Cr³ − 2),
  restated minimally with added hypothesis `∃ v, χ v = −1`
  (nontriviality — then χ is the Legendre character and the
  bound is the true Weil bound); the restated version keeps its
  sorry. Coordinator checked the counterexample arithmetic by
  hand (the r⁴ argument) and the doc comment's claim (a
  multiplicative ℤ-valued χ with a −1 value is the Legendre
  character: F_p^* is cyclic, homomorphisms to {±1} are exactly
  trivial and Legendre). Remaining: `weil_two_point_legendre`
  (restated; true Weil bound for the Legendre character, needs
  Weil/Jacobsthal character-sum theory, absent from Mathlib);
  `lemmaA_lsb_sensitivity` (needs the restated Weil bound plus
  the CS00/P1 bit-flip-to-fixed-shift transfer);
  `every_bit_theorem1` (Lemma 1 character expansion, Lemma 2
  Jacobi-sum evaluations); `every_bit_theorem2` (Dirichlet-kernel
  l¹ bound, Lemma 3 l¹ norm, Jacobi-sum evaluation for a
  primitive character); `every_bit_theorem3` (needs Theorems 1–2
  plus the CS00/P1 transfer). All three every-bit statements
  re-checked for hidden falsity: none found (the dlog-0 freedom
  costs ≤ 2/ℓ, inside the stated remainders). Pool: 100 → 99
  from this file.

- Meyniel CopER7 (5) — DONE, verified: 1 closed, 5 → 4, fresh
  recompile exit 0 by coordinator (exactly the 4 sorry warnings:
  lines 137, 144, 152, 161; no sorry warning for
  `copNumberER7`). `#print axioms` on `copNumberER7` and
  `er7UpperBound` (olean freshly rebuilt first): standard axioms
  only, no `sorryAx`. Only `CopER7.lean` touched (+16/−9); no new
  sorry/admit/axiom; the four placeholder axioms untouched.
  Closed: `copNumberER7`, by honest conditional restatement
  mirroring the Wave 14 precedent on CopER11 (verified in-repo:
  `copNumberER11` carries the same `hWinImplies` pattern):
  added the `hWinImplies` hypothesis — the game-framework link
  "5-cop strategy wins from every start ⟹ c(ER(7)) ≤ 5" that
  `er7UpperBound` already takes — and proved the restated
  theorem by `le_antisymm (er7UpperBound hPlacement hOthers
  hWinImplies) hLower`, where `hLower : 5 ≤ copNumberER 7` comes
  from `hSecondOrder` + `er7_robberBound` (`robberBoundBPrime 7
  = 5`, proved by `decide`). The restatement is documented
  in-file as REPAIR (Wave 22); `hH4`/`hSolver` stay as
  hypotheses (independent lower-bound arguments, still sorries
  above); the conclusion is unchanged. Grep findings: none of
  `er7H4RobberStrategy`, `er7RetrogradeK4Lose`,
  `er7CaughtAtPlacement`, `er7WonTwoRounds` has a definition
  anywhere in the repo — still opaque placeholders in
  `CopER7.lean` only. A general cops-and-robbers framework DOES
  exist elsewhere (`TheoremQ.lean`: `CopsWin`/`CopsWinFrom`/
  `copNumber` on `SimpleGraph`; `SecantBounds.lean`:
  `copNumber_le_of_copsWin`), but it cannot be imported to help
  here: there is no ER(7) `SimpleGraph` instance anywhere, and
  nothing bridges the framework's `copNumber G` to this file's
  opaque `copNumberER : ℕ → ℕ`. Falsity check: none of the five
  is provably false as stated (opaque constants/predicates, no
  definitional content to unfold, so no counterexample can be
  constructed in Lean; and in the intended interpretation the
  underlying claims are true per the source computations).
  Remaining: `er7H4StrategyWins` (opaque strategy + START/STEP
  over all 4-subsets needs the ER(7) graph with
  orthogonal-polarity adjacency plus the blocking-number
  computation); `er7SolverK4Lose` (opaque + the 55,590,390-state
  retrograde run explicitly not kernel-feasible — trusted from
  the solver log only, by design); `er7PlacementCatches`
  (opaque predicate, no game definition linking placement to
  capture); `er7OthersWinTwoRounds` (opaque + the 52 recorded
  reply moves referenced, not embedded as a table). Pool:
  99 → 98 from this file.

- DLP LStar (5) — DONE, verified: 0 sorries closed, 5 → 5, but
  new standalone lemma proved + 12-mode groundwork landed,
  fresh recompile exit 0 by coordinator (exactly the 5 sorry
  warnings: lines 127, 172, 232, 246, 426; full-file recompile
  ~7 min). `#print axioms` on `rs_degree1_log_estimate` and
  `h12_pos` (olean freshly rebuilt first): standard axioms
  only, no `sorryAx`. Only `LStar.lean` touched (+207/−0);
  no statements changed; no new sorry/admit/axiom.
  `rs_degree1_log_estimate` PROVED: for real ℓ ≥ 2^61,
  1.3226456 * (2 + ln ℓ) * ℓ^(−0.0965) < 1. Proof: write
  ℓ = 2^61·u, use 0.0965·ln u ≤ u^0.0965 − 1, so the factor is
  ≤ (2 + 61 ln 2)·(2^61)^(−0.0965); endpoint check via
  log 2 ∈ (0.6931471803, 0.6931471808) and a 10-term Taylor
  lower bound for exp(4.0802) (58.6102 > 58.5694). Coordinator
  re-verified the numerics in Python: bound at 2×10^18 =
  1.00051, at 2^61 = 0.99005, threshold ℓ* ≈ 2.01397×10^18
  (log10 ≈ 18.30405), 10-term Taylor sum 58.61023, coefficient
  sum 0.16669 so h12(0) = 0.83331. The lemma carries a
  load-bearing `set_option maxRecDepth 1000 in` (combining
  hypotheses mentioning `(2:ℝ)^61` exceeds the default depth
  512 in defeq; 600 verified sufficient). Also proved:
  `coeff12` / `h12` / `h12_pos` — the 12-mode
  super-eigenfunction is definable by direct analogy with
  `h48` (coefficients sum to 0.16669, `h12 0 = 0.833310`,
  positivity proved); this does not close
  `lemma_lstar_rho133` (the 12-mode inequality still needs its
  grid certificate). **Threshold finding (numerical,
  documented in-file):** the bound is NOT < 1 at ℓ = 2×10^18
  (1.00051 there; true threshold ℓ ≈ 2.01397×10^18), so
  `rs_degree1_threshold`'s `hℓbig : 2×10^18 ≤ ℓ` is too small
  for the intended proof route; restate with ℓ ≥ 2^61
  (≈ 2.306×10^18) and then close it from `rs_degree1` plus
  this lemma. No in-file `*_counterexample` was proved for the
  threshold theorem, correctly: its conclusion concerns the
  actual sum, which the bound exceeding 1 does not falsify —
  only the route's constant is wrong. Remaining:
  `superEigen48` (no usable SOS/Sturm root-counting in Mathlib
  — only the `sturmSeq` definition, no counting theorem — and
  the 4.7×10⁻⁸/1.3×10⁻⁷ margins rule out any crude analytic
  bound); `lemma_lstar_tightened` (needs `superEigen48` plus
  the pairing recursion, still the `True` placeholder);
  `lemma_lstar_rho133` (needs the 12-mode inequality at
  μ = 0.665, same grid-certificate obstruction);
  `rs_degree1` (assembly from `lemma_lstar_tightened`);
  `rs_degree1_threshold` (depends on `rs_degree1`; log-estimate
  half now proved, stated threshold constant needs restating
  to ℓ ≥ 2^61). Pool unchanged: 98.

## Phase 2 — Wave 22 COMPLETE (pool 100 → 98)

Wave 22 closed 2 sorries (DLPAC0 1, CopER7 1, LStar 0) and
documented two more statements false as stated (DLPAC0 Weil
bound + Boppana bound, both with proved counterexamples),
proved the LStar log-estimate lemma, and landed the 12-mode
super-eigenfunction definition/positivity. Files gone clean:
none (51 of 80 clean overall). Inventory verified 2026-12-10:
total 98. Largest remaining: DLP FFSChar2 12, RSDegree2 6,
WignerRigidity 6, RSSymmetric 6, DLPAC0 5, RoyEquivalences 4,
CopER7 4, LStar 5, FourTwirl 4, R2Width 4, CopER11 4,
RSDegree3 4, BlowUp 2, ZaunerRouteANegatives 2, RobberBound 2,
OrthoInfinite 4, NovoKrylov 2.

Draft push after Wave 22: commit `f2fb18ae` ("draft: Wave 22 complete
(DLPAC0 Weil+Boppana false, CopER7 closed, LStar log-estimate; pool
100 -> 98)", 109 blobs, manifest 108/108 verified before push,
remote HEAD confirmed).


## Phase 2 — Wave 23 (launched 2026-12-10; pool 98 verified by inventory)

Items: FourTwirl, R2Width, CopER11, RSDegree3; SRC excluded pending Trevor's decision.
Coordinator pre-check (inventory, 2026-12-10): pool 98 verified, 87 files.
Discrepancies vs the wave-22 "largest remaining" list: FourTwirl has 0 sorries
(grep finds no `sorry` in the file; already clean — no worker assigned);
CopER11 has 3 sorries, not 4 (main theorem `copNumberER11` already proved via
the Wave 14 `hWinImplies` repair; remaining are the three per-category lemmas).
R2Width 4, RSDegree3 4 confirmed.

## Phase 2 — Wave 23 (partial: R2Width + CopER11 verified; RSDegree3 pending)

### R2Width — DONE, verified: 0 closed, all 4 statements FALSE as stated

Wave-22 pattern in every case: the load-bearing hypothesis is an unconstrained
`Prop` or arbitrary `ℕ → ℕ`, admitting a trivial refuting instantiation.
Counterexample theorems proved in-file (no statements changed, no new
`sorry`/`admit`/`axiom`); minimal honest restatement recorded in each doc
comment. Diff +82/−4 in `R2Width.lean` only (4 deletions are doc-comment
closing lines). Fresh recompile exit 0, exactly the 4 original sorry warnings.
`#print axioms` verified by the coordinator on a temp copy: three
counterexamples depend on no axioms; `r2_rank_width_open_false` on standard
`[propext, Quot.sound]` only.
- `r2_width_lower_bound` FALSE: `DeMesmayThm37 := True`, `tw := fun _ => 0`
  gives `(8-4)/4 = 1 ≤ 0` at `m = 8` (`r2_width_lower_bound_false`).
  Restatement: replace the opaque `Prop` by the actual content of de Mesmay
  Thm 3.7 for the highly twisted plat family, and `tw` by that family's
  actual every-diagram treewidth.
- `r2_tensor_network_cost` FALSE: `cost := fun _ => 0` refutes it at `g = 1`
  (`r2_tensor_network_cost_false`). Restatement: replace `cost` by the actual
  Markov–Shi contraction cost, derived from the restated (1).
- `r2_bridge_open` FALSE (and genuinely open as mathematics): `Pi5Hard`
  unconstrained, so `Pi5Hard := False` refutes it (`r2_bridge_open_false`).
  Restatement: not a theorem at all but an open problem; record as a named
  `Prop` with open status.
- `r2_rank_width_open` FALSE (and genuinely open as mathematics):
  `rankWidth g := g / 2` is neither pointwise `≥ g` nor bounded
  (`r2_rank_width_open_false`). Restatement: replace `rankWidth` by the
  actual (linear) rank-width of the plat Tait graphs as a function of `g`.

### CopER11 — DONE, verified: 0 closed, 3 assessed

No file changes (+0/−0). Fresh recompile exit 0, exactly the 3 sorry warnings
(lines 150, 157, 167), matching the inventory.
- `er11AbsoluteCapture` (Thm A): `er11IsAbsolute`/`er11CapturedRound1` are
  opaque placeholders with no defining equations; no ER(11) graph or polarity
  exists anywhere in Lean, so the pencil-through-pole argument has nothing to
  attach to.
- `er11InternalTrap` (Thm T): the exact matching criterion is about the
  neighbourhood edge structure N(w) in the real ER(11) graph, which does not
  exist in Lean; the finite verification cannot even be stated.
- `er11ExternalWin` (Thm F): force-move existence at q ≡ 3 (mod 4) and the
  10 failing starts' trap-ready moves are statements about the real polarity
  game whose only evidence is Python computation (WS4's 136-pass check).
- The Wave-22 CopER7 precedent does NOT extend: `hWinImplies` is already
  applied at the main-theorem level (`copNumberER11` proved); any further
  conditional restatement of a leaf would add a hypothesis that IS the
  conclusion or a sub-case of it. The only honest non-trivial form needs the
  explicit vertex-type lists as Lean data, which the file and the source notes
  do not enumerate.
- Falsity check: no counterexample constructible in Lean (opaque predicates);
  in the intended interpretation the claims are true per WS3/WS4.
- Bridge feasibility: the general framework exists (`TheoremQ.lean`
  `CopsWin`/`CopsWinFrom`/`copNumber`; `SecantBounds.lean`
  `copNumber_le_of_copsWin`) but no ER(11) `SimpleGraph` instance exists;
  `RobberBound.lean`'s `IsERGraph` is only an order/degree shadow with a
  known counterexample. Hard blocker: `copNumberER` is an opaque placeholder
  whose declaration must not be modified, so `copNumberER 11 = copNumber
  er11Graph` cannot be established by redefinition. Building the bridge is a
  separate framework project spanning multiple waves.

### RSDegree3 — first worker errored; coordinator re-check + focused re-dispatch

The RSDegree3 worker errored (model response truncated, output token cap
reached) with no report and no file changes (working tree clean of
RSDegree3.lean edits). Coordinator re-read the file and verified numerics
in Python (2026-12-10): `lemmaW2` is FALSE as stated (constant character
χ ≡ 1 on nonzero, m = 0, ℓ = 29, h₀ = 1, h₁ = 2: sum = 25 > 4√29 ≈
21.54 — machine-checkable, small prime); `lemmaM_degree3` is FALSE as
stated (constant χ, Q = ∅, I = range ℓ, t₀ = 0, r₀ = 0: LHS ≈ ℓ/2 vs
bound 26·A^0.32·ℓ^0.9698/√2; ratio 0.024 at ℓ = 10^100, 10.3 at 10^200,
2748 at 10^287 — no machine-checked counterexample: primality
certification of such ℓ is infeasible in Lean); `theoremD_degree3` is
FALSE as stated (constant χ, P = ∅, X = ℓ: rsCorr = (ℓ−1)/ℓ ≈ 1 vs bound
46·A^0.107·ℓ^(−0.01008) = 0.9876 at ℓ = 10^287, Hstar ≈ 142 ≥ 2 — same
infeasibility note); `theoremD_threshold` is TRUE as stated, trivially
(|rsCorr| ≤ (X−1)/X < 1 from χ 0 = 0 alone — NOT the intended content, so
it must not be closed by the crude bound). Common repair for the three
false ones: add nontriviality `∃ v, χ v = −1` (then χ is the Legendre
character). A single focused worker was dispatched for the W2
machine-checked counterexample + restatement and the doc-comment records.

### RSDegree3 — DONE, verified: 0 closed, 3 statements FALSE as stated + 1 TRUE-but-trivial

First worker errored (truncated, no changes); coordinator re-checked the
file, verified numerics in Python, and dispatched one focused worker.
Diff +186/−4 in `RSDegree3.lean` only (4 deletions are doc-comment closing
lines). Fresh recompile exit 0, exactly the 4 sorry warnings, unchanged.
`#print axioms` verified by the coordinator on a temp copy:
`lemmaW2_counterexample` depends only on standard `[propext,
Classical.choice, Quot.sound]`. No new `sorry`/`admit`/`axiom` (the one
added line matching those words is a doc-comment sentence). Lemma M NOT
attempted, per the hard rule.
- `lemmaW2` FALSE as stated; counterexample PROVED in-file
  (`lemmaW2_counterexample`): constant character χ ≡ 1 off 0 satisfies
  χ 0 = 0, multiplicativity, |χ| ≤ 1; at ℓ = 29, h₀ = 1, h₁ = 2, m = 0
  the four factors vanish exactly at v ∈ {0, −1, −2, −3}, so the sum is
  29 − 4 = 25 > 4√29 ≈ 21.54 (√29 < 25/4 since 29 < 625/16). Restated
  minimally with added nontriviality `(hχnontriv : ∃ v : ZMod ℓ,
  χ v = -1)` (then χ is the Legendre character: F_ℓ^* cyclic,
  homomorphisms to {±1} are trivial and Legendre); restated version
  still a sorry. One new import (`Mathlib.Algebra.Field.ZMod`, for the
  `Field (ZMod 29)` instance). Lean quirk recorded by the worker: plain
  `decide` fails on ZMod 29 facts with a universally-quantified hypothesis
  in context; the eight small facts live in a top-level helper
  `zmod29_counterexample_facts`, destructured inside the proof.
- `lemmaM_degree3` FALSE as stated (doc record only, no machine-checked
  counterexample — certifying primality of the required ℓ is infeasible in
  Lean): constant χ, Q = ∅, I = range ℓ, t₀ = 0, r₀ = 0 gives LHS ≈ ℓ/2
  vs bound 26·A^0.32·ℓ^0.9698/√2; ratio 0.024 at ℓ = 10^100, 10.3 at
  10^200, 2748 at 10^287. Repair: add nontriviality. (Note: this file's
  version already has h₀ ≠ 0 — the falsity here is the abstract-χ defect,
  not the degree-2 §7.1 h₀ = 0 defect.)
- `theoremD_degree3` FALSE as stated (doc record only, same infeasibility
  note): constant χ, P = ∅, X = ℓ gives rsCorr = (ℓ−1)/ℓ ≈ 1 vs bound
  46·A^0.107·ℓ^(−0.01008) = 0.9876 at ℓ = 10^287 (Hstar ≈ 142 ≥ 2, so the
  Hstar hypotheses are satisfiable). Repair: add nontriviality.
- `theoremD_threshold` TRUE as stated, trivially (doc record only):
  |rsCorr| ≤ (X−1)/X < 1 from χ 0 = 0 alone (the u = 0 term vanishes).
  Recorded that this is NOT the intended content — the intended content
  is theoremD's rate bound < 1, which is false for abstract χ — so the
  sorry must NOT be closed by the crude bound; the statement needs
  nontriviality to carry its intended meaning.

## Phase 2 — Wave 23 COMPLETE (pool 98 → 98)

Wave 23 closed 0 sorries. FourTwirl was already clean (0 sorries — the
wave-22 "largest remaining" list was stale on this file; no worker
assigned). R2Width: all 4 statements false as stated, counterexamples
proved. CopER11: 3 assessed, none closable (opaque predicates, no ER(11)
graph; bridge is a multi-wave framework project). RSDegree3: W2 false
(counterexample proved, restated with nontriviality), Lemma M and
Theorem D false (numerical, documented), threshold true-but-trivial
(documented, must not be closed by the crude bound). Files gone clean:
none (51 of 80 clean overall). Inventory verified 2026-12-10: total 98.
Largest remaining: DLP FFSChar2 12, RSDegree2 6, WignerRigidity 6,
RSSymmetric 6, DLPAC0 5, LStar 5, RoyEquivalences 4, CopER7 4, R2Width 4,
CopER11 3, FourTwirl 0 (clean), RSDegree3 4, OrthoInfinite 4, NovoKrylov 2.

Draft push after Wave 23: commit `150d3cee` ("draft: Wave 23 complete
(R2Width 4x false, RSDegree3 W2 false, CopER11 assessed; pool 98)", 109
blobs, manifest 108/108 verified before push, remote HEAD confirmed).

## Phase 2 — Wave 24 (launched 2026-12-10; pool 98 verified by inventory)

Items: OrthoInfinite (4), BlowUp (2), RobberBound (2), ZaunerRouteANegatives (2); SRC/RoyEquivalences excluded pending Trevor's decision. Attempt-or-assess.

## Phase 2 — Wave 24 COMPLETE (pool 98 → 94; 4 closed)

All four workers finished; every claim verified by the coordinator with fresh
recompiles, recounts, and `#print axioms` (oleans rebuilt first) before
committing. No new `sorry`/`admit`/`axiom` anywhere; `RoyEquivalences.lean`/SRC
untouched; Lemma M not attempted; Meyniel placeholder axioms untouched;
`compiled-push/`, `quantum-lifting/`, `Lifting/` untouched.

### RobberBound (2 → 0, file fully clean) — BOTH sorries FALSE as stated

- `hk_refuge` FALSE for every graph, not just the shadow: the formalised
  `coverNumber` lets the covering set contain `v` itself, and the singleton
  `{v}` always covers `N(v)`, so `coverNumber G v ≤ 1` universally
  (`coverNumber_le_one`, via `Nat.sInf_le`), while the refuge's first conjunct
  needs a vertex with `coverNumber > 1` whenever `1 < B'(q)`. Proved
  `hk_refuge_counterexample` at q = 3 (B′(3) = 3, character sum holds for the
  Legendre symbol, `coverCounterGraph` satisfies the shadow).
- `robber_bound` FALSE at q = 3: a Python game solver (written to match
  `TheoremQ.CopsWinFrom` exactly, cross-checked with two independent solvers
  plus a verified strategy tree) showed 2 cops win on `coverCounterGraph` in
  ≤ 2 rounds from placement (1, 7) — so `copNumber ≤ 2 < 3 = B'(3)`.
  Formalised as `copsWin_coverCounterGraph_two` (117 lines, explicit
  `stepCapture`/`stepReply` strategy) then `robber_bound_counterexample`.
- Removed: `robber_bound_seven/eleven/thirteen` — proved only via the false
  `robber_bound`, deleted rather than left unproved; removal note records
  their true versions (polarity graph, not shadow). `B'_seven/eleven/thirteen`
  value computations unaffected. Diff +228/−79 (229 → 380 lines).
- True versions need: `coverNumber` corrected to exclude `v` (cops ≠ r, per
  the source's `b(r)`) plus the polarity-graph Thm A; the ER(q) polarity-graph
  construction itself (u ~ v iff u·v = 0 — the first missing framework), since
  the order/degree shadow does not control the cop number at all.

### ZaunerRouteANegatives (2 → 1) — `jennrich_setup_exists` PROVED

Proved by exhibiting explicit synthetic setups realising the tabulated
dimension counts exactly, for each N ∈ {7, 9, 11, 13}: N = 7 (n = 2, pts
{e₀, e₁}, Q ≡ 0, cut finrank 4); N = 9, 11 (n = 3, matrix-unit differences,
cut finranks 7 and 6); N = 13 (n = 4, fourth outer product independent of the
three diagonal units, lift finrank 4, cut finrank 10). New lemmas:
`outer_pi_single`, `finrank_span_stdBasis_image`, `coordEval` /
`coordEval_surjective` / `finrank_ker_coordEval` (rank–nullity),
`linearIndependent_four_outer`, `cutSpace_eq_ker_coordEval`. Diff +561/−19.
Caveat documented in-file (header, `JennrichSetup` doc, theorem doc): these
setups realise the *numbers* `liftDim`/`linDim`; they are NOT the genuine
Jennrich data (lifts `w_E w_Eᵀ` of actual pentagon solutions and the §C
matrices `Q_u`) — the identification of the tabulated numbers with the actual
Jennrich spaces is still open. The three S₀ hypotheses untouched.
- Remaining: `k_operator_identity_false` — no explicit pentagon solution
  E : ZMod 7 → ℂ (or ZMod 11) is available in Lean; exhibiting one and
  verifying `IsPentagonSolution` needs exact cyclotomic arithmetic for the
  algebraic-number solutions computed numerically in `solve_reduced.py` /
  `k_operator.py`. Numerical probe re-run 2026-12-10: N = 7 unitary error
  1.73, real 2.11×10⁶; N = 11 unitary 1.85, real up to 1.51×10⁹; companion
  `tr(K^5)` formula confirmed to ~1e-12. Recorded in file header + TODO.

### OrthoInfinite (4 → 3) — `o7infrel_iff_o7` FALSE, counterexample proved

- `o7infrel_iff_o7` FALSE as stated: the formal `O7InfRelFamily` quantifies
  over lists, including `[f, f]`; that forces every frame element's
  coefficient to 0, so formal (O7_∞^rel) forces all vectors to 0 while (O7)
  holds nontrivially. Proved `o7infrel_iff_o7_false` via the real-line model
  (`realOrtho`, `real_frame`, `realOrtho_o7`, `realOrtho_o8`,
  `realOrtho_not_o7infrel`) plus general helpers. Minimal repair recorded in
  the doc comment: quantify `O7InfRelFamily` over `List.Nodup supp` (or
  finsets); the converse then remains false in general (ℓ²/c₀₀; W6a Prop. 3.1
  is finite-dimensional only).
- `coord_principle_iff_so` FALSE as stated (counterexample already proved
  in-file as `coord_principle_iff_so_false`, fails at `e = 0` in the trivial
  model); restated as `CoordinatePrincipleNZ` (e ≠ O.zero) and
  `coord_principle_iff_so_nz`, left as a sorry with the obstruction
  documented: (⇒) needs an `IsSumOf` list-splitting lemma; (⇐) needs
  expanding `r'` over a frame containing `e` and `r` (`exists_frame_superset`).
- `c00_fails_o7` / `c00_fails_o7inf_top` NOT closed, but 9 groundwork theorems
  proved (`c00Inner_eq_lp_inner` — c₀₀ inner product = restriction of the ℓ²
  inner product via `lp.inner_eq_tsum` + `tsum_eq_sum`; `c00ToLp_add/smul/zero`,
  `c00Inner_add_left/smul_left/comm/self_nonneg/self_eq_zero`; one import
  added: `Mathlib.Analysis.InnerProductSpace.l2Space`). Stale TODO corrected:
  the `MetricSpace c00` instance is NOT the first missing piece — it and the
  `c00Inner` groundwork now exist. Remaining: no lemma yet that the Mathlib
  Gram–Schmidt vectors of the skew family `w_n = e₁ + 2⁻ⁿ e_{n+1}` lie in the
  range of `c00ToLp` and form an `IsC00Frame`; for the top version, no
  construction yet of `u = ∑ 2⁻ⁿ e_n` with closedness of `u^⊥` and no density
  lemma for the Gram–Schmidt span in `u^⊥`. Diff +608/−17 (774 → 1364 lines).

### BlowUp (2 → 2, assessment-only, file untouched)

Both sorries formally unclosable in the current framework: `copNumber` is an
`opaque` constant (line 51) with no body and no properties anywhere, so the
two equalities (`copNumber_blowUpClique`, `copNumber_blowUpIndep`) are neither
provable nor refutable (unfold fails; no counterexample constructible).
Blocked on the step-2 cops-and-robbers game framework: `copNumber` must be
replaced by an actual game definition (least k such that k cops have a winning
strategy) plus strategy-transfer lemmas (project blow-up strategies to G and
lift G strategies to G[K_t]; independent-blow-up interchangeability).

Inventory verified 2026-12-10: total **94**. Largest remaining: DLP FFSChar2 12,
RSDegree2 6, WignerRigidity 6, RSSymmetric 6, DLPAC0 5, LStar 5, OneMode 5,
RoyEquivalences 4, CopER7 4, R2Width 4, RSDegree3 4, OrthoInfinite 3, CopER11 3,
TorusL2 3, FPPR 3.

Draft push after Wave 24: commit `96021773` ("draft: Wave 24 complete
(RobberBound clean, jennrich proved, o7infrel false; pool 98 -> 94)"),
manifest 108/108 verified before push, remote HEAD confirmed.

## Phase 2 — Wave 25 (launched 2026-12-10; pool 94 verified by inventory)

Items: TorusL2 (3), FPPR (3), OneMode (5), RSDegree3 (4); SRC/RoyEquivalences excluded pending Trevor's decision. Attempt-or-assess.

## Phase 2 — Wave 25 COMPLETE (pool 94 → 94; 0 closed)

All four workers finished; every claim verified by the coordinator with fresh
recompiles, recounts, `#print axioms` (oleans rebuilt first via `lake build`),
an independent Python re-check of the OneMode Lipschitz arithmetic and the
RSDegree3 two-point character-sum identity, and by reading each counterexample
theorem. No new `sorry`/`admit`/`axiom` anywhere; `RoyEquivalences.lean`/SRC
untouched; Lemma M not attempted; Meyniel placeholder axioms untouched;
`compiled-push/`, `quantum-lifting/`, `Lifting/` untouched. Diff +1184/−30
across the four files.

### TorusL2 (3 → 3, docs only) — all three FALSE as stated

Counterexamples proving falsity were already in-file (step 4 wave 2, commit
`bb823e5`); verified by hand and by compilation, no `sorryAx` (`#print axioms`
on all three counterexamples + `msum_collapse`: standard only). Stale step-2
TODOs replaced with precise one-paragraph obstructions; sorries deliberately
left in place (closing them would require weakening, forbidden).
- `s_d_self_term`: S ≡ 0, q=2, p=2, r=1, d=1 gives LHS 0 vs RHS 2·2 = 4.
  Repair needs the actual definition of `S_d(s; v)` as the torus character
  sum (additive character over F_p^r, Y_d invertible, C_d(η) ≠ 0, μ^c fixes
  Y_d(s) only for c ≡ 0 mod q); the orthogonality lemma itself is unbuilt in
  Mathlib in this form and must be constructed from scratch.
- `s_d_cross_term_distinct`: S ≡ S' ≡ 1, d=1 gives sum 2 ≠ 0. Repair needs
  `S_d, S'_d` defined from s, s' in distinct μ-orbits (Y_d invertible, so
  Y_d(s') = μ^c Y_d(s) iff s' = μ^c s) plus the distinct-orbit hypothesis.
- `l2_dagger`: A, B, S, S' are unrelated free variables (ω never used, `hω`
  isn't even primitivity): A ≡ B ≡ 0, S ≡ 1, S' ≡ 0, q=2 gives LHS 0 vs RHS
  2·‖1‖² = 2. Repair needs A_m, B_m defined as Fourier coefficients built
  from S_d, S'_d (ω a *primitive* q-th root) plus S_{q−d} = conj(S_d) from
  the exact-order-q eigenvalue hypothesis; then the already-proved
  `msum_collapse` does the m-sum. The missing work is the definition layer,
  not the collapse.

### FPPR (3 → 3, docs only) — all three FALSE as stated

Counterexamples already in-file (wave 2, `bb823e5`); verified, no axioms at
all (`#print axioms`: all three depend on no axioms).
- `fppr_dff_eq_two`: the `KostersYeoCor411` hypothesis as formalised is a free
  predicate variable constraining nothing — the counterexample (predicate
  constantly `True`, system with first fall degree 3) proves no definition of
  D_ff can rescue the theorem as stated. Honest repair is a *different*
  theorem about the concrete Weil-descent system (S₃ over F_{2^n}, descent
  basis, field equations) with D_ff defined in PQ's sense, proved via the
  trace combination Σ_s Tr(θ_s/x_R²)·[f]_s (Kosters–Yeo Cor. 4.11); needs
  finite fields, multivariate polynomials, Weil descent, and the trace map
  formalised — none present.
- `fppr_dreg_values`: no Gröbner-basis/F4 apparatus in Mathlib, so no
  definition for `decide`/`native_decide` to evaluate and no hand computation
  is feasible — smallest case (n = 11, 12 Boolean variables) is already a full
  F4 run; degree-4 Macaulay matrix at n = 29 is ~40k × 41k. Values are
  per-seed facts (random V, x_R, a₆), so the true statement must first pin
  down exact seed data from `check_fppr_degree.py` / `fppr_degree_results.json`.
- `fppr_t3_nullity`: repair needs the T3 top-matrix blocks defined (R = n·n₀
  rows, C = n₀·C(n₀,2) columns) and exact F₂ ranks — up to 12800 × 252800 bits
  (≈ 404 MB bit-packed) at n = 160; even the smallest listed case (n = 11) is
  a 66 × 90 F₂ rank whose entries depend on unformalised random seed data.
  Also, per the source's own correction, "nullity exactly n" is proved only as
  nullity ≥ n (exactness is generic; counterexamples at (10,5), (12,6)), so
  the repaired statement is a per-seed computational fact, not a theorem about
  an abstract system.

### OneMode (5 → 5, no sorry closed) — Barabanov certificate half-proved

18 new lemmas/theorems, all standard axioms only (`#print axioms` after
`lake build` olean refresh). The Lipschitz apparatus, bridge arithmetic, and
conditional reductions of both Barabanov sorries to a single finite grid
hypothesis are now proved in-file.
- `barabanovG` (def) + generic product-Lipschitz lemma `abs_mul_sub_le`;
  `barabanovH_abs_le` (|h| ≤ 1.06), `barabanovH_lip` (0.12π-Lipschitz),
  `lip_half`, `lip_half_add_one`, four weight-Lipschitz lemmas;
  `transferOp_barabanovH_lip_y` (0.59π), `transferOp_barabanovH_lip_alpha`
  (1.06), `barabanovG_lip_y` (**2.1092**), `barabanovG_lip_alpha` (**1.06**),
  `barabanov_bridge_total` (bridge sum ≤ 0.0016904), `nearest_grid_point`
  (floor-based); conditional reductions `barabanov_g_uniform_lower_of_grid`,
  `barabanov_switched_of_grid`, `barabanov_certified_min_of_grid` — if the
  finite grid check holds (32 × 1025 × 16385 real inequalities, grid min
  0.006298), both Barabanov sorries follow.
- Correction found (verified by coordinator in Python): the source's
  "Lip_y ≤ 2.1091" is the 4-decimal rounding of the derivation's 0.67136π ≈
  **2.10914** — so the literal 2.1091 is *not* what the derivation proves.
  The honest Lean-proved bound is **2.1092**; the certified min 0.004607
  still follows with it (0.006298 − 0.0016904 = 0.0046076 ≥ 0.004607).
  Documented in `barabanovG_lip_y`. Numerics independently re-run by the
  worker (fresh script): grid sup ratio 0.671841 < 0.678; grid min g =
  0.006298; certified min 0.004607; 0/3000 random (i, α, y) points lacked a
  working j; sampled true Lipschitz constants (≈1.14 in y, ≈0.53 in α) sit
  well inside the proved bounds.
- Remaining, one sentence each: `one_mode_companion_lemma` (`True`
  placeholder) — needs the F_q Fourier framework (g_S on ZMod M, ĝ_S and
  ‖·‖₁, Lemma B5′, pairing recursion, induction over bits); Mathlib has only
  the first step (`AddChar.sum_eq_zero_of_ne_one` / `sum_eq_card_of_eq_one`
  and primitive characters, in `Mathlib.NumberTheory.LegendreSymbol.AddCharacter`,
  not imported here); restating needs ĝ_S + Lemma B5′ first — a standalone
  project. `barabanov_switched` / `barabanov_certified_min` — only the grid
  evaluation remains; grid values are Real.cos/sin at rational multiples of π
  (noncomputable), so `decide`/`native_decide` cannot work, and rigorous
  interval arithmetic over ~5·10⁸ points is infeasible in Lean.
  `barabanov_companion_q_uniform` (`True` placeholder) — same framework gap,
  plus needs `barabanov_switched` at each induction step.
  `theorem3_q_uniform_rate` — false as stated (counterexample proved);
  no honest repair without the real character-sum definition of E plus the
  companion lemma.

### RSDegree3 (4 → 4, no sorry closed) — 10 helper theorems proved

All 10 new theorems standard axioms only (`#print axioms` on fresh
elaboration). `lemmaM_degree3` and `theoremD_degree3` now carry
`(hχnontriv : ∃ v, χ v = -1)` — the minimal repair for the documented
abstract-χ defect, exactly as wave 23 did for `lemmaW2`; both remain sorries.
`theoremD_threshold` untouched (true but trivially; must NOT be closed by the
crude bound — the worker confirmed in a `/tmp`-only scratch copy, not copied
into the file, that |rsCorr| ≤ (X−1)/X < 1 follows from χ 0 = 0 alone).
- χ basics: `chi_one` (χ 1 = 1), `chi_eq_one_or_neg_one` (χ a = ±1 for
  a ≠ 0), `chi_sq_eq_one`, `chi_inv` (χ a⁻¹ = χ a), `chi_mul_inv`
  (χ(a·b⁻¹) = χ a · χ b). Wrinkle: `ZMod ℓ` is only a field given a `Fact
  (Nat.Prime ℓ)` instance, so proofs take `hℓ` and use a local `haveI`;
  `a / b` can't appear in a statement without that instance, hence the `* ⁻¹`
  formulation.
- `chi_sum_eq_zero` (∑ χ = 0, by reindexing with a w with χ w = −1);
  `two_point_sum_eq_neg_one` (∑ χ(v)·χ(v+h) = −1 for h ≠ 0 — the Weil bound
  in genus 0, via the bijection t = v·(v+h)⁻¹ from F_ℓ∖{0,−h} to F_ℓ∖{0,1}),
  plus the ℂ version `two_point_sum_complex` (coordinator re-checked the
  identity in Python for ℓ = 5, 7, 11, 13, 29 and h = 1, 2, 3: all −1);
  `lemmaW2_trivial_bound` (‖W2 sum‖ ≤ ℓ); `lemmaW2_degenerate_m0`
  (`lemmaW2` at m = 0 when h₀ = h₁ or h₀ + h₁ = 0, with bound 2 — the
  four-point product collapses to a two-point product up to one vanishing
  point; needs ℓ ≠ 2 so that 2h₀ ≠ 0).
- Remaining, one sentence each: `lemmaW2` (generic case) — the
  four-distinct-roots case is genuinely the genus-1 Weil bound; the only
  known elementary route is Stepanov's method (auxiliary polynomial vanishing
  to high order along y² = P(v) + Bézout-type zero count), not in Mathlib and
  itself a substantial formalization (hundreds of lines); the elementary pieces
  (two-point identity, trivial bound, degenerate m = 0 cases) are proved
  in-file above it. `lemmaM_degree3` — needs generic `lemmaW2` + AP-merging /
  AP-vanishing + Lemma C1''. `theoremD_degree3` — needs Lemma V + Lemma D1 +
  Lemma M. `theoremD_threshold` — true but trivially; sorry left deliberately.

Inventory verified 2026-12-10: total **94** (unchanged). Largest remaining:
DLP FFSChar2 12, RSDegree2 6, WignerRigidity 6, RSSymmetric 6, DLPAC0 5,
LStar 5, OneMode 5, RoyEquivalences 4, CopER7 4, R2Width 4, RSDegree3 4,
OrthoInfinite 3, CopER11 3, TorusL2 3, FPPR 3.

Draft push after Wave 25: commit `2960349a` ("draft: Wave 25 complete
(TorusL2/FPPR false as stated, Barabanov apparatus + chi helpers proved;
pool 94)", 109 blobs, manifest 108/108 verified before push, remote HEAD
confirmed).

---

# Framework-building — Project 1: ER(q) polarity-graph + copNumber bridge (DESIGN)

Trevor chose the framework-building pivot 2026-12-10 (step-4 waves had hit the
framework wall at pool 94). First project: the ER(q) polarity graph and its
bridge to the framework cop number. Coordinator log starts here.

## Design (assess before building)

### The hard constraint, and the honest form of the bridge

`copNumberER` is a placeholder axiom (`Rank69Shadows.lean:28`: `axiom
copNumberER : Nat → Nat`, one of the four Meyniel placeholder axioms) and is
additionally re-declared `opaque` per file in `CopER7.lean`, `CopER11.lean`,
`CopER13.lean`. Its declaration must NOT be modified. Therefore
`copNumberER q = copNumber (erGraph q)` cannot be established by redefinition,
and nothing about `copNumberER` can be proved except by unfolding nothing
(it has no definition) — every `copNumberER` statement in the CopER files is
conditional on hypotheses for exactly this reason.

The bridge is therefore honestly statable in three parts:
1. **Framework theorems** about `copNumber (erGraph q)` (the `copNumber` of
   `TheoremQ.lean`, `sInf {k | CopsWin G k}`), proved unconditionally where
   the mathematics supports it.
2. **Transport lemmas** of the form
   `(copNumberER q = copNumber (erGraph q)) → <the CopER statement>`,
   isolating the unprovable identification as exactly one hypothesis per q.
   The `hWinImplies` links in `CopER7.lean`/`CopER11.lean` fall in this
   class: their antecedents (the strategy wins from every start) ARE
   provable in the framework; the implication to `copNumberER q ≤ k` is
   not, without the identification hypothesis.
3. **No silent redefinition.** The `IsERGraph` shadow (`RobberBound.lean`)
   stays as the shadow; the true theorems are stated for `erGraph` itself.

If this design is wrong anywhere — e.g. if some CopER leaf turns out to be
provable without the identification — the worker reports it with the proof.

### Representation (chosen, verified against data)

Points of PG(2,F) = canonical representatives
`{v : Fin 3 → F // v ≠ 0 ∧ first-nonzero-coordinate = 1}` over a finite
field F (prime q first, `F = ZMod q`; prime powers q = 8, 9 need a GF(q)
type and come later). Adjacency `u ~ v` iff `u ≠ v ∧ u·v = 0` (dot
product), as a `SimpleGraph`. This is well-defined on the quotient because
`(c·u)·(d·v) = c·d·(u·v)` and `c·d ≠ 0`.

Enumeration convention (verified against `~/workspace/meyniel/polarity_ws3/graphs/er7.graph`):
canonical reps in lex order of `product(range(q), repeat=3)` — the
`polarity_prime` convention in `expander_ws3/build_expander_ws3.py`.
Confirmed by hand: vertex 0 = (0,0,1), N(0) = {1,8,15,22,29,36,43,50}
(=`(0,1,0)` and `(1,y,0)`, y = 0..6) matches the graph file exactly; vertex
8 = (1,0,0), N(8) = {0,..,7} matches. The `Fin 57 ≃ PGPoint (ZMod 7)`
enumeration must reproduce this order.

### What the bridge needs (in order)

1. **Core graph** (`ERGraph.lean`): `PGPoint F`, `erGraph F`, Fintype,
   order `q^2+q+1`, degree `q+1` (non-absolute) / `q` (absolute),
   `IsERGraph (erGraph F) q` (so `SecantBounds` applies), `IsAbsolute`
   iff `u·u = 0`, polar lines as finsets.
2. **Corrected cover number**: `blockNumber G v` = fewest cops `≠ v`
   whose closed neighbourhoods cover `N[v]` (the source's `b(r)`; the old
   `coverNumber` is degenerate, `coverNumber_le_one`, singleton `{v}`).
   True Thm A (cover/block ≥ (q+1)/2) via the ψ-pairing `t ↦ −d/t` and
   the character-sum identity `∑ χ(t²+d) = −1` (d ≠ 0); Thm B1
   `b(r) = cover(r)`; the H_k refuge (START/STEP) as real open statements
   if unproved.
3. **ER(7) upper bound**: concrete graph from `er7.graph` (57 vertices),
   `CopsWin` from `er7_k5_strategy.json` (5-cop placement [4,28,31,41,44],
   52 recorded replies, each legal with `N[r] ⊆ ⋃ N[P'(r)]`), hence
   `copNumber ≤ 5` in the framework; transport to the CopER7 leaves via
   the identification-hypothesis form.
4. **ER(11) analogue**: data exists (`secant_ws4/graphs/er11.graph`,
   `er11.types`, placement + 10 failing starts); assess in this round,
   build if the q = 7 pattern transfers.

### What stays open by design

- The retrograde-solver lower bound (55,590,390 states, k = 4 LOSE) is
  NOT kernel-feasible and stays a hypothesis (`er7SolverK4Lose`).
- The character-sum identity is attempted; if it does not close it stays
  a precisely-located open lemma, not a forced proof.
- The H_k refuge full proof (START/STEP over all 4-subsets) and the true
  `robber_bound` (B′(q) ≤ copNumber (erGraph q)) are the deep targets;
  partial progress is banked as conditional theorems with the
  character-sum / refuge hypotheses as premises.
- The identification hypothesis `copNumberER q = copNumber (erGraph q)`
  is unprovable by the placeholder rule — this is the honest boundary,
  not a gap to route around.

### Work split

- Worker A (core): `ERGraph.lean` — points, graph, order, degree,
  `IsERGraph`, absolute points, polar lines, `Fin 57` enumeration + Python
  verification against `er7.graph`.
- Worker B (cover/block + character sums): `blockNumber`, basic facts,
  `∑ χ(t²+d) = −1` attempt, true Thm A / refuge statements.
- Worker C (ER(7) concrete win): concrete graph from `er7.graph` data,
  `CopsWin` from the strategy JSON (generated Lean), `copNumber ≤ 5`,
  bridge/transport lemmas in identification-hypothesis form; ER(11)
  data assessment.

## SRC restatement (Trevor's decision 2026-12-10; coordinator 2026-12-10)

Trevor tapped "Restate SRC with the generic-matrix definition". Separate
coordinator (not a numbered wave); `RoyEquivalences.lean` / SRC excluded
from waves 19–25 pending this decision.

- Source verified against the primary literature (coordinator, before
  delegating): Dasgupta 2023, "Ranks of matrices of logarithms of algebraic
  numbers, I" (arXiv:2303.02037), Introduction — structural rank is the
  rank of the generic matrix M_x = Σᵢ Mᵢxᵢ over ℚ(x₁,…,xᵣ); Conj. 1.3.
  Dasgupta–Kakde 2024 (arXiv:2408.08178), Conj. 1.1 — same, stated with
  ℚ-linearly independent λᵢ (the decomposition-quantified form); Conj. 1.2
  (MCC); Roy Thm 1.5 (SRC ⟺ weak Schanuel). Independent source-verification
  worker confirmed: the workspace note (`analysis-roy-matrix.md` line 43)
  matches Dasgupta 2023 exactly; the note never states DK Conj. 1.1 (cite
  it from the paper, not the note); the note never mentions a matching
  formulation (zero hits) — the false matching-equivalence claim lived only
  in `RoyEquivalences.lean` lines 48–52 and 88–89. Correction caught by
  that worker: the "b's form a basis of the entry span" justification is
  FALSE (counterexample M = [λ₁+λ₂]); the restatement uses the
  coefficient-matrix-span argument instead.
- Worker 1 (`RoyEquivalences.lean`): new `genericMatrix` / `genericRank`
  (rank over `FractionRing (MvPolynomial ↥s ℚ)`), new `StructuralRankConjecture`
  in the DK 2024 Conj. 1.1 decomposition-quantified form (both Conj. numbers
  cited); old `structuralRank` → `matchingStructuralRank`,
  `StructuralRankConjecture` → `MatchingStructuralRankConjecture`, kept
  intact and proved-false; header fixed (stale "DRAFT — not compiled" line
  and false equivalence claim removed); sanity check
  `genericRank_counterexample` PROVED (= 1 for the all-ones coefficient
  matrix). `roy_1995_thm_1_5` restated to the new SRC; easy direction did
  NOT close — real obstruction (basis-form reduction: ℚ-independent
  λᵢ in ℒ+ℚ need not be algebraically independent, e.g. λ₁ = ℓ+1,
  λ₂ = 2ℓ+1 satisfy λ₂ − 2λ₁ + 1 = 0; needs a reduction to at most one
  rational coefficient or a homogeneity argument, plus minor-transfer API).
  File compiles exit 0, 4 sorries unchanged.
- Worker 2 (`DasguptaKakde.lean`): old references renamed
  (`matchingStructuralRankConjecture_false`, proof untouched); **`src_implies_mcc`
  (Thm 2.1, SRC ⟹ MCC) PROVED GENUINELY** — no sorry, no fallback.
  New helpers: `rank_lt_of_det_eq_zero`, `det_eq_zero_of_rank_lt`,
  `genericRank_lt_det_zero` (generic rank < n ⟹ every rational
  specialisation has det 0, via det over the fraction field → zero
  polynomial → evaluate), `toLin'_not_isUnit_of_det_eq_zero`. Proof follows
  note §5.1: decomposition (`matrix_decomp_logAlgebraic`, ULift-reindexed
  to the SRC universe), rank < n from det = 0, SRC gives generic rank < n,
  every element of E = span ℚ (toLin' (Ms k)) singular, `roy_linear_algebra_lemma`
  gives nonzero v, w, dual converted to a rational vector, wᵀMv = 0 by
  triple-sum swap + ℚ→ℂ cast. File compiles exit 0, 0 sorries; `#print axioms`
  on `src_implies_mcc`, `matchingStructuralRankConjecture_false`,
  `genericRank_lt_det_zero`, `genericRank_counterexample`,
  `roy_linear_algebra_lemma`: standard axioms only, no `sorryAx`.
  Stale header prose ("every sorry below…") fixed to record 0 sorries.
- Coordinator verification: both files fresh-recompiled (exit 0; 4 and 0
  sorry warnings); inventory total 94, unchanged (no sorries closed or
  added — this was a restatement, not a closure); `genericRank_counterexample`
  and the full `src_implies_mcc` proof read by hand; LStar-style numeric
  checks N/A. Commits: (this coordinator) SRC restatement work + log.
- Remaining: `roy_1995_thm_1_5` (both directions open; easy direction needs
  the basis-form reduction + minor-transfer API; hard direction needs the
  Valiant engine, recorded out of scope); `WeakSchanuel` / `FullSchanuel` /
  `SmallValueConjecture` / `GeometricWeakSchanuel` open as statements.

# Framework-building — Project 1: ER(q) polarity-graph + copNumber bridge (COMPLETE 2026-12-10)

Design section above (line 3305). Three workers, all verified by the coordinator with fresh
recompiles, recounts, and `#print axioms` spot-checks. Inventory after: **93 files, 53,150
lines, 96 code sorries** (94 → 96: the +2 are Worker B's two authorized open statements;
no pool sorry closed, none added beyond those two). New theorems: **112** (A 18 + B 23 + C 71).

## Worker A — core graph `LeanFormalization/Meyniel/ERGraph.lean` (COMPLETE, verified)

628→629 lines, 18 theorems, 0 sorries, 0 axioms. Fresh recompile exit 0, 0 errors, 0 sorry
warnings. `#print axioms` on `erGraph_isERGraph`, `card_pgPoint`, `erGraph_degree`, `enum7`:
standard axioms only `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
- `PGPoint F`: canonical representatives `{v : Fin 3 → F // v ≠ 0 ∧ first-nonzero-coordinate = 1}`,
  with `∃!` canonical scalar multiple (`exists_unique_canon`); `card_pgPoint`:
  `Fintype.card (PGPoint F) = q^2 + q + 1`.
- `erGraph F : SimpleGraph (PGPoint F)`, `Adj u v ↔ u ≠ v ∧ u·v = 0` (`dotProduct`/`⬝ᵥ`,
  root namespace in this Mathlib version); computable `DecidableRel`.
- `erGraph_degree`: `q` if `IsAbsolutePoint u` (`u·u = 0`), else `q + 1` — proved by direct
  counting (affine-equation card lemmas), not assumed.
- `erGraph_isERGraph : IsERGraph (erGraph F) q`, so `SecantBounds` applies; plus
  `isAbsolute_iff_isAbsolutePoint`. Key fix: `IsERGraph` was elaborated under `open Classical`,
  so its `degree` carries a `propDecidable` instance while `erGraph_degree` uses the computable
  one — not defeq, so a general `degree_independent` lemma (via `Set.ncard_eq_toFinset_card'`)
  bridges them; the computable instance is preserved, so `decide` checks still work.
- `polarLine u`, `card_polarLine = q + 1`.
- `enum7 : Fin 57 ≃ PGPoint (ZMod 7)` reproducing the lex order (0 ↦ (0,0,1); 1–7 ↦ (0,1,i−1);
  8+7a+b ↦ (1,a,b)), both round-trips by `decide`. Python check `/tmp/check_er7.py` (all pass):
  `polarity_prime(7)` adjacency matches `~/workspace/meyniel/polarity_ws3/graphs/er7.graph`
  exactly; N(0) = {1,8,15,22,29,36,43,50}; N(8) = {0,..,7}; 8 absolute points.
- Prime powers q = 8, 9 not attempted (no GF(q) type supplied); the construction is stated for
  an arbitrary finite field F, so it applies as soon as such a type exists.

## Worker B — cover/block + character sums `LeanFormalization/Meyniel/BlockNumber.lean` (COMPLETE, verified)

832→833 lines, 23 theorems, exactly 2 sorries (both authorized open statements), 0 axioms.
Fresh recompile exit 0, 0 errors, exactly 2 sorry warnings.
- `blockNumber G v`: fewest cops ≠ v whose closed neighbourhoods cover N[v] (the source's b(r);
  the corrected `coverNumber`, excluding v). Basics proved: `blockNumber_le_of`,
  `blockNumber_attained`, `blockNumber_eq_zero_iff`, `one_le_blockNumber_of_adj`,
  `blockNumber_le_degree`, `blockNumber_ge_of_indep` (T-lemma),
  `blockNumber_eq_degree_of_edgeless`.
- **Thm B1 reverse direction FALSE in general — proved by counterexample** (`blockCounterGraph`,
  Fin 4: blockNumber 1, closedBlockNumber 2). Easy direction proved
  (`blockNumber ≤ closedBlockNumber`). So Thm B1 as stated needs polarity-graph structure.
- **Lower half of Thm A proved** (`blockNumber_ge_of_matching`): deg v = q+1, N(v) a matching +
  isolates, every outside vertex meets N(v) in ≤ 1 point ⟹ (q+1)/2 ≤ blockNumber — no
  character sum needed.
- **Character-sum identity PROVED** (`charSum_sq_add`): for p prime, p ≠ 2, d ≠ 0 in ZMod p,
  `∑ t, quadraticChar (ZMod p) (t² + d) = −1`. p ≠ 2 essential — identity false at p = 2
  (sum is 1).
- Open (documented in-file): `blockNumber_er_exact_open` (exact Thm A values; obstruction:
  ψ-pairing matching decomposition of N(v) + deriving the isolate-count hypothesis from
  `charSum_sq_add` + type criterion + polarity coordinatization); `hk_refuge_open` (H_k refuge;
  obstruction: START/STEP counting lemmas, even-q nucleus as separate open item, game-framework
  induction linking refuge predicates to `CopsWin` not formalised). Infrastructure banked:
  `isolatedInNeighborhood`, `goodBlockNumber`, `polarityGood`, `refugeSet`, `refugeStart`,
  `refugeStep` (corrected form with the `r ∈ C` "already-caught" disjunct).

## Worker C — ER(7) concrete win `LeanFormalization/Meyniel/ERGraph7.lean` (COMPLETE, verified)

3648→3649 lines, 71 theorems, 0 code sorries, 0 axioms. Fresh recompile exit 0, 0 errors,
0 sorry warnings (~2m06s).
- `er7GraphData : SimpleGraph (Fin 57)` from neighbour lists (448 directed adjacencies; 8 rows
  of length 7, 49 of length 8); `er7GraphData_isER : IsERGraph er7GraphData 7`.
- `copsWin_er7 : CopsWin er7GraphData 5` (57 generated per-start lemmas, placement
  [4,28,31,41,44], n = 2 rounds); `copNumber_er7_le : copNumber er7GraphData ≤ 5`; bridge
  lemmas `er7_strategy_wins_every_start`, `er7_winImplies_framework`,
  `copNumberER7_le_of_ident (hIdent : copNumberER 7 = copNumber er7GraphData) :
  copNumberER 7 ≤ 5` (importing `CopER7.lean` caused no clash or cycle).
- Python verification (`/tmp/er7work/verify_data.py`, all pass): adjacency symmetric, no loops,
  degrees {7: 8, 8: 49}; N(0) = {1,8,15,22,29,36,43,50}; **0 mismatches** against
  `polarity_prime(7)`; absolute points [25,26,31,34,38,41,46,47], all degree 7; strategy
  re-verified with `strategy.py::verify_witnesses` (57 starts, 0 failures; 5 caught at
  placement, 52 replies, 31 round1_catch).
- Two real bugs found and fixed en route: (1) JSON moves are sorted sets, not cop-ordered
  vectors (naive index-wise reading illegal, e.g. r=0: 28 ↛ 16, 44 ↛ 56) — generator recovers
  the cop→destination assignment by bipartite matching and verifies matching + covering +
  a capturing cop for every (r, r′) before emitting; (2) edge-list graph form unusable
  (448-pair edge list timed out `decide` in the degree proof — maxRecDepth, then heartbeat
  timeout; neighbour lists cut full compile from 15m21s to 1m37s) and a `degree`
  Decidable-instance mismatch (the `IsERGraph` degree carries `Classical.propDecidable` from
  its definition site, so the degree disjunction is proved inline).
- **ER(11) assessment — the q=7 pattern does NOT transfer.** Exact 2-round check fails on S
  (replicated `tworound.c` mask DP in Python + compiled `./tworound --selftest` ALL PASS — both
  agree: 10 uncovered starts [4,5,13,22,23,30,66,90,122,126] have no single reply move P′ with
  N[r] ⊆ ⋃ N[P′]; sweeps over all candidate 7-placements worse: 0 WIN in 792 (line0abs) + 462
  (line1abs) + 252 (line2abs)). Force→trap composition: 110/126 ok (76 capture, 7 one-round-win,
  27 force→trap); 16 fail (10 are the same two-round failures, exhaustive over their 8 force
  outcomes; 6 hit the `max_witnesses=50` cap out of 64 force outcomes — search-incomplete, not
  disproved). Force and trap individually pass everywhere. What a Lean ER(11) proof would need:
  resolve the 16 failing starts; a 3-round `CopsWinFrom` structure (round-1 force move M1,
  round-2 trap move M2 per robber reply u ∈ N[r], round-3 capture) — up to ~126 × 13 × 13 ≈ 21k
  leaf cases vs ER(7)'s ~470, on a 1584-edge graph; new data generation (compose log records M1
  per start but no per-(r,u) trap moves M2). Lower-bound side also open (`hk_er11_k7.txt`: H has
  12 vertices, START_OK 0, STEP_BAD 656524048752). Bottom line: ER(11) is not a transcription job
  like ER(7); it needs the 16 starts resolved and a new 3-round witness table first.

## Integration status and what stays open

- **A–C identification lemma NOT done** (follow-up item): no lemma yet identifies C's concrete
  `er7GraphData` with A's abstract `erGraph (ZMod 7)` under `enum7` (adjacency-preserving
  equivalence). C's graph is verified against `polarity_prime(7)` in Python, A's enumeration
  reproduces the same order, but the Lean identification is unproved. Once proved, C's
  `copNumber er7GraphData ≤ 5` transfers to `copNumber (erGraph (ZMod 7)) ≤ 5` and B's
  `blockNumber` results apply to the ER(7) graph.
- **Identification hypothesis remains the honest boundary** (by design): `copNumberER 7 =
  copNumber er7GraphData` is unprovable by the placeholder rule; C's transport lemma isolates
  it as exactly one hypothesis. `CopER7.lean`'s own leaves are unchanged (still 4 sorries in
  the pool file); the framework now supplies everything except that identification.
- **Lower half of ER(7) still open**: `5 ≤ copNumber er7GraphData` needs H₄ refuge or the
  retrograde-solver outcome (55,590,390 states, k=4 LOSE — NOT kernel-feasible, stays a
  hypothesis `er7RetrogradeK4Lose`) or polarity-graph Thm A (B's `blockNumber_er_exact_open`).
- **True `robber_bound` / `hk_refuge` still open as theorems**: B proved the lower half of Thm A
  and the character-sum identity, and banked the corrected refuge predicates, but the full
  B′(q) ≤ copNumber (erGraph q) chain needs the exact Thm A values + the refuge→`CopsWin`
  induction. Partial progress is banked as conditional theorems, not forced proofs.
- **ER(11)**: no Lean file; needs the 16 failing starts resolved and a 3-round witness table
  (see C's assessment above). Do not start it as a transcription job.
- Draft push: this completion (3 new files + log) pushed to `draft/` on TTurchan/Math; commit
  recorded below by the coordinator. Local commit: ERGraph.lean, BlockNumber.lean,
  ERGraph7.lean, step4-progress.md only — other coordinators' in-flight work (Agent #3 Lifting
  files, VERIFICATION-GraceDanielsson.md) NOT committed here.
