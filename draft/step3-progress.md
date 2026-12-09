# Step 3 — sorry-elimination pass (coordinator log)

Authorized 2026-12-09 by Trevor. Scope: `~/workspace/lean-formalization/LeanFormalization/`
only. No GitHub push (needs Trevor's go-ahead). No changes to `compiled-push/`
or `~/workspace/quantum-lifting/`. Local commits by the coordinator only.

## Starting state (verified 2026-12-09, inventory `step2-inventory.py`)

- 70 files, 13,496 lines, **283 code sorries**, 19 files already clean.
- Every file elaborates with zero errors (step 2, 2026-12-07).
- Local git: `5040de6` (initial), `8e61f18` (step 2), `0e36aea` (header scrubs).
- Sibling-`.olean` dir for this pass: `~/workspace/lean-formalization/.step3-oleans/`
  (persistent; `/tmp/step2-oleans/` from step 2 is gone).
  Files importing siblings: `Meyniel/SecantBounds`, `Meyniel/RobberBound`,
  `Meyniel/Domination` (← TheoremQ, RobberBound), `SchanuelZauner/DasguptaKakde`
  (← RoyEquivalences). Build the sibling olean first, e.g.:
  `~/.elan/bin/lake env lean -o .step3-oleans/LeanFormalization/SchanuelZauner/RoyEquivalences.olean LeanFormalization/SchanuelZauner/RoyEquivalences.lean`
  then `LEAN_PATH=.step3-oleans:$(~/.elan/bin/lake env bash -c 'echo $LEAN_PATH') ~/.elan/bin/lake env lean <file>`.

## Totals by cluster (sorries)

| Cluster | Files w/ sorries | Sorries |
|---|---|---|
| BusyBeaverSorting | 7 | 21 |
| Factoring | 5 | 13 |
| SchanuelZauner | 4 | 22 |
| DLP | 13 | 96 |
| NewFieldsQuantumDP | 9 | 87 |
| Meyniel | 13 | 44 |
| **Total** | **51** | **283** |

## Wave plan (triage order: smallest-sorry / easiest-close first)

- Wave 1 (launched 2026-12-09): BusyBeaverSorting, Factoring, SchanuelZauner.
  All three DONE and coordinator-verified: 35 sorries closed (BB 15, Factoring
  13, SchanuelZauner 7).
- Wave 2 (launched 2026-12-09 after wave 1): DLP, NewFieldsQuantumDP, Meyniel.

## Results

### Wave 1

#### BusyBeaverSorting — DONE (verified by coordinator, fresh recompile of all 7 files)
**21 → 6 sorries (15 closed).** BoundaryMark 3→0, BozoBogo 2→0, HardyHierarchy
7→0, SortAsymptotics 5→2, BracketLockstep 1→1, MarkerMachine 1→1,
ExactRepair 2→2. No new sorry/admit/axiom; no theorem statement changed.
Coordinator-verified: each file recompiled fresh, exit 0; compiler sorry-warning
counts match the inventory exactly (BracketLockstep 1, MarkerMachine 1,
ExactRepair 2, SortAsymptotics 2, others 0); `slowsort_values` proof spot-checked
— genuine (statement claims only upper bounds T 5 ≤ 8, T 6 ≤ 13, T 10 ≤ 57,
proved by unfolding the recurrence at n=2..10 with `c n ≤ 1` + `omega`).
- Closed: BoundaryMark `parentDepthLemma`, `depthInvariance`, `depthWordBijection`
  (`depthInvariance` via 9 new helpers: validity survives `dropLast`, validity
  preserved when appending copies of a valid segment whose junctions fit);
  BozoBogo `bozo_theta`, `bozo_faster_than_bogo`; HardyHierarchy all 7
  (closed forms via strip/pass induction, ω³/ω⁴ phase-chain replays);
  SortAsymptotics `bogobogosort_theta` (2 sorries: IsTheta algebra,
  IsLittleO irreflexivity) and `slowsort_values`.
- Five statements found FALSE (documented with machine-checked counterexample
  theorems, sorries left in place — see "Statements found false" below).
  DEVIATION NOTE: the worker did NOT restate-and-prove these (the step-2
  pattern), because the restated versions are themselves unproved/hard
  (SortAsymptotics restated bounds are the hard part of the file;
  ExactRepair needs a transitive-closure redesign; MarkerMachine needs the
  WS2 predicates formalised). Nothing false is claimed as proved; the
  sorries remain with the falsity documented. Whether to restate any of them
  (SortAsymptotics' minimal repair is spelled out) is a decision for Trevor.
- BracketLockstep `lockstepAllTreesUpTo7` unclosable in this pass: needs (a) a
  port of the validity-preservation machinery (~500 lines in BoundaryMark),
  (b) new Dyck-word bracket-matching lemmas, (c) one-step assembly + capped
  induction — estimated ~1000 lines. Validated in Python on all 197 trees,
  believed true. Obstruction documented in-file.
- Local commit: `1c9b45b` ("Step 3: BusyBeaverSorting 21 -> 6 sorries").

#### Factoring — DONE (verified by coordinator, fresh recompile of all 5 files)
**13 → 0 sorries (13 closed). All 5 files now clean.** PollardPminus1 1→0,
Sumset 1→0, M1 2→0, PepsMera 2→0, Cogentic 7→0. No new sorry/admit/axiom.
Coordinator-verified: each file recompiled fresh, exit 0 (PollardPminus1
carries the pre-existing unused-`hpq` linter warning, also present in step 2).
- Closed: `dvd_lcmRange_iff` (prime-factorization machinery);
  `sumset_Q_lower_bound` (statement unchanged; proof via new `private`
  aux lemma in 4 stages: AM–GM bounds, sum identity `∑ h = P(P−1)`,
  support bound, Cauchy–Schwarz assembly; file 111 → 516 lines);
  `deltaC_lower_bound`, `deltaC_pos` (ceiling bounds on √(4xyN),
  rationalized square-root differences); `schmidt_rank_shor` (repaired,
  see below), `op_schmidt_rank_two_register_mul` (rank bounds via
  `Matrix.rank_le_card_height` + identity submatrix); all 7 Cogentic
  numerics (rpow technique + `Real.log_two_gt_d9` / `Real.log_two_lt_d9`,
  as flagged closable in step 2).
- `schmidt_rank_shor` was FALSE as stated — repaired: added hypothesis
  `(hN : 0 < N)`; counterexample documented in-file (N=0, M=1, a=2, r=1:
  image `{2^0 % 0} = {1}` has card 1 but the matrix is 1×0, rank 0).
- Process note: a service restart wiped /tmp mid-run, destroying the
  worker's Sumset scratch file; it was rebuilt from the session record
  at the durable path `~/workspace/scratch_sum.lean`, re-verified, and
  ported into Sumset.lean. The scratch file was redundant after porting
  (lemma names confirmed present in Sumset.lean) and was deleted by the
  coordinator.
- Local commit: `accced2` ("Step 3: Factoring 13 -> 0 sorries").

#### SchanuelZauner — DONE (verified by coordinator, fresh recompile of all 4 files)
**22 → 15 sorries (7 closed).** DasguptaKakde 3→2, RoyEquivalences 5→5 (untouched),
ZaunerRouteANegatives 6→3, ZaunerLemma2 8→5. No new sorry/admit/axiom.
Coordinator-verified: each file recompiled fresh, exit 0 (DasguptaKakde via
direct `lean` with `LEAN_PATH=.step3-oleans:$BASE` — `lake env` overwrites
LEAN_PATH; RoyEquivalences olean rebuilt into `.step3-oleans/`).
- Closed: DasguptaKakde `mcc_two_iff_four_exponentials` (forward direction,
  determinant identities via `linear_combination`); ZaunerRouteANegatives
  `autocorr_zero`, `cubic_moment_closure`, `summed_pentagon_y0_collapse`;
  ZaunerLemma2 `sum_eigen`, `fourier_crossCorr` (repaired, see below),
  `crossCorr_injective` (repaired, see below).
- `fourier_crossCorr` was FALSE as stated — repaired: added hypothesis
  `(hw : IsEigen N a m lam w)`; counterexample documented in-file (N=2,
  a=1, m≡1, λ=1, E=(1, √2−1), w=δ₀; at u=1 LHS √2−1 ≈ 0.414, RHS 0).
- `crossCorr_injective` was FALSE as stated — repaired: restated as
  injectivity on the eigenspace subtype `{w // IsEigen w}` for a pentagon
  solution E (plus ‖λ‖=1, ‖m‖=1); counterexample documented in-file
  (N=2, E≡1, w=(½,−½) gives `A_w ≡ 0` with `w ≠ 0`).
- `lemma2` FALSE as stated — documented with counterexample in-file
  (N=3, a=1, m=(1,2,½), λ≈0.9988−0.0492i; at y=1 LHS≈0.6259−0.1296i vs
  RHS≈0.6259+0.1296i); minimal repair noted (add ‖lam‖=1, ∀ u ‖m u‖=1);
  left unproved (needs Fourier inversion/orthogonality of `b`, not built here).
- Remaining blockers: RoyEquivalences 5 (4 equivalent to Schanuel's conjecture —
  open; `polynomial_eq_det_of_linear_matrix` is Valiant, a large induction
  project); DasguptaKakde `roy_linear_algebra_lemma` (induction through
  diagonalisation over an extension), `src_implies_mcc` (needs Roy lemma +
  generic-matrix/basis machinery); ZaunerRouteANegatives `jennrich_setup_exists`
  (exact cyclotomic-field linear algebra), `k_operator_identity_false` (needs
  explicit exact counterexample, N=7 or 11), `k_trace_fifth` (pentagon/RW Thm 6
  trace computation); ZaunerLemma2 `masterFormula` (needs repaired lemma2 +
  pentagon; also missing ‖λ‖=1, ‖m‖=1 hypotheses), `linSys_dd` (needs m 0 = 1
  and ‖λ‖=1, not hypotheses), `kernel_description_conditional` fwd (needs
  dimension counting for w ↦ A_w), `Aconst_eq_crossCorr_kappaRho` (needs
  Lemma R1 + injectivity of `fourierMinus`).
- Common remaining blocker across the cluster: Fourier inversion /
  orthogonality of the bicharacter `b`.
- Local commit: `fd43dec` ("Step 3: SchanuelZauner 22 -> 15 sorries").

NOTE (2026-12-09): the inventory script scans all of `LeanFormalization/`,
so it now also counts the 8 `GraceDanielsson/` files (25 sorries) being written
concurrently by a SEPARATE effort (parent agent, Grace–Danielsson paper
formalization — NOT step 3, NOT touched by step-3 workers). Step-3 totals
below are for the original 70 files only: script total minus GraceDanielsson
subtotal. Do NOT commit, edit, or count the GraceDanielsson files or
`VERIFICATION-GraceDanielsson.md` in this pass.

### Wave 2

#### DLP — DONE (verified by coordinator, fresh recompile of all 7 touched files)
**96 → 83 sorries (13 closed).** S4S6 5→3, TorusL2 5→3, LStar 7→5, RSSymmetric
8→6, OneMode 10→8, FourTwirl 10→9, RSDegree2 12→10; FPPR 3, R2Width 4,
RSDegree3 4, DLPAC0 8, NovoKrylov 8, FFSChar2 12 untouched. No new
sorry/admit/axiom. Coordinator-verified: each touched file recompiled fresh,
exit 0; compiler sorry-warning counts match the inventory exactly. No file went
fully clean in this batch.
- Closed: S4S6 `cos4_sum`, `cos6_sum` (multiple-angle expansions + vanishing
  cube-root-of-unity sums); TorusL2 `torus_L2_summed_over_v` (finite-sum
  assembly via `Complex.normSq_sub`/`Complex.re_sum`); LStar `h48_pos` (exact
  48-coefficient sum 0.167749485) and `lstar_rate_lower` (log(1.3226456) bounds
  via 6-term Taylor lower bound on exp + `Real.log_two_gt_d9`); RSSymmetric
  `lemmaD0_period` (Lucas's theorem) and `symmetric_quad_rate` (rigorous
  two-sided log bounds); OneMode `one_mode_rate_q3`, `one_mode_table_q3`
  (log₂(1+0.05/9) bounds, μ₃ via √2 bounds); RSDegree2 `lemmaW_zero`
  (repaired, see below) and `fq_rate_value` (repaired, see below); FourTwirl
  `axis_rho_eta_limits` (repaired, see below).
- Shared tool built this session: reusable Taylor-tail helper `exp_le_taylor6`
  (exp x ≤ 6-term Taylor sum + x⁶/(120(6−x)) for 0 ≤ x ≤ 1), proved from
  `Real.exp_eq_tsum_div` + geometric tail, duplicated into RSDegree2 /
  RSSymmetric / OneMode (files don't import each other).
- Four statements found FALSE, all repaired minimally and proved (see
  "Statements found false" below): TorusL2 `msum_collapse`, RSDegree2
  `lemmaW_zero` (new find: zero character), RSDegree2 `fq_rate_value`,
  FourTwirl `axis_rho_eta_limits`.
- Flagged (no counterexample theorem added): TorusL2 `l2_dagger` (and
  `s_d_self_term`, `s_d_cross_term_distinct`) quantify over arbitrary
  A/B/S/S′ — e.g. `l2_dagger` with A=B=0, S≡1, S′≡0 gives 0 = q(q−1) — so
  they depend on the missing S_d definitions.
- Remaining blockers: FPPR (Gröbner/regularity apparatus), R2Width
  (de Mesmay/treewidth framework), RSDegree3 (W2 + AP-merging; Lemma M not
  attempted per instructions), S4S6 `s4_tv_bound`/`s6_tv_bound` (unclosable as
  stated — tv/moment-sum link is not a hypothesis), `s6_certificate`
  (ℚ(√119) algebra), LStar (super-eigenfunction certificate, pairing
  recursion), DLPAC0 (AC⁰/character-sum framework), NovoKrylov (WL/quantum
  frameworks; 6 are `True` placeholders), RSSymmetric (Weil bound +
  transfer-operator machinery; `digit_sum_mod32_open` explicitly OPEN),
  OneMode (real-analysis/Fourier frameworks; 3 `True` placeholders),
  FourTwirl (Lemma E / Weingarten / Cantelli inputs), RSDegree2 (Weil bound /
  carry decomposition), FFSChar2 (place/residue-field, quasireflexivity,
  monodromy).
- Local commit: `5d7d988` ("Step 3: DLP 96 -> 83 sorries").

#### NewFieldsQuantumDP — _not started_
#### Meyniel — DONE (verified by coordinator, fresh recompile of all 13 files)
**44 → 30 sorries (14 closed).** SecantBounds 1→0, Domination 2→0, BHMSMoore
3→0, KSTCaps 4→0, TheoremQ 2→0, BlowUp 6→4; RobberBound 3, CopER13 2,
CopER11 4, CopER7 5, Rank69Shadows 4, Rank71Triangles 2 unchanged. No new
sorry/admit/axiom; the 4 placeholder axioms untouched (Rank69/Rank71 files
unmodified). Coordinator-verified: each file recompiled fresh, exit 0 —
dependents via direct `lean` with `LEAN_PATH=.step3-oleans:$BASE` against
rebuilt TheoremQ/RobberBound oleans (rebuilt by the coordinator); compiler
sorry-warning counts match the inventory exactly. Five files newly clean.
- Closed: SecantBounds `even_line_lower`; Domination `domination_lower`,
  `copNumber_le_domination`; BHMSMoore `bhms_moore_cancellation`,
  `bhms_equality_iff`, `no_bhms_certificate_above_sqrt`; KSTCaps
  `kst_ratio_le_half`, `kst_certificate_cap`, `companion_finite`,
  `companion_asymptotic`; TheoremQ `sts9_reserveNecessary` and **`theoremQ`**
  (the upper bound — `copNumber (incidenceGraph D) ≤ k` via the ≤3-round
  block-placement strategy: cops on the points of one block B₀; robber on a
  meeting block (capture round 1), on a disjoint block (round 2 captures a
  fleeing point, round 3 a staying robber), on a point outside B₀ (one cop
  moves, k−1 in reserve; round 2 the reserve covers the robber's block, round
  3 captures). Statement unchanged: `copNumber (incidenceGraph D) = k` from
  hypotheses `hAF : min k r ≤ copNumber` + Fisher `k ≤ r`. The `copNumber`
  here is the file's own game definition (`CopsWinFrom`), axiom count 0 —
  not the placeholder axioms. TheoremQ.lean 168 → 638 lines.)
- BlowUp `card_lexProd`, `copRatio_blowUp` closed.
- Seven statements found FALSE, all documented with machine-checked
  counterexample theorems, sorries left in place (see "Statements found
  false" below): BlowUp `expansion_blowUpClique`, CollisionClassification
  all six.
- Remaining blockers: RobberBound `cover_numbers`, `hk_refuge` (need the
  ψ-pairing `t ↦ −d/t` + character-sum machinery), `robber_bound` (assembly
  from Thm A/B3 not straightforward; the "robber stays in H_k" invariant is
  not captured by `hk_refuge` as stated); CopER13/11/7 (opaque predicates,
  no ER(q) graph + game framework; `copNumberER*` upper bounds lack the
  `hWinImplies` framework link; `er7SolverK4Lose` not replayed — 55,590,390
  states, not kernel-feasible); Rank69/Rank71 (all sorries over the 4
  placeholder axioms — left per hard rules); BlowUp `expansion_blowUpIndep`
  (full fibre-counting + sInf argument), `copNumber_blowUpClique/Indep`
  (`copNumber` opaque, needs game definition + strategy transfer);
  CollisionClassification (all six false as stated; restoring them needs the
  polarity geometry and collision quadratics as axioms/definitions in the
  setup).
- Local commit: `d061298` ("Step 3: Meyniel 44 -> 30 sorries").

#### NewFieldsQuantumDP — 87 → 18 sorries (69 closed; worker report corrected: worker wrote "19" but its own per-file counts sum to 18, and the inventory confirms 18)

- TickTock 2 → 0 (clean): `ticktock_unstable`, `ticktock_stable`
  (restated, see false statements below). `ticktock_vs_sync_boundary`
  first component restated likewise.
- TwistedF23 8 → 0 (clean): the three `OrthoLinearAutGroup` subgroup-closure
  fields, `card_ortho_linear_auts` (= 8, frame-image listing + `autToFin`
  bijection — not `native_decide`, which would add a custom axiom),
  `ortho_linear_auts_listed`, `ortho_linear_group_is_dihedral` (via
  `dihedralToOrtho_mulEquiv`), `ambient_linear_split`, `card_perp_auts`
  (= 48, via height-preserving perms: `height_preserving_of_perp_aut`,
  `perp_aut_of_height_preserving`, `restrictPerm`/`extendPerm`,
  `card_height_preserving` giving 2!·4!). Note: proved-by-`decide` helper
  `r_squared` was deleted in the refactor; its content survives inline in
  `ortho_linear_auts_listed` (line 247).
- PhaseTropical 16 → 0 (clean): `ptAdd_comm`, `ptAdd_zero`, `ptAdd_neg`,
  `ptAdd_distrib`, `ptAdd_not_assoc`, `ptAdd_not_idempotent`, `cramer_fails`,
  `thm77_two_solutions`, `ptDet2_not_multiplicative`, `ptMatMul_not_assoc`,
  `ptDet3_enumeration_dependent`, `thm76_no_solution`,
  `ptDet2_invertible_iff` (adjugate argument), `ptAddMax_distrib_iff`
  (⇒ via the `Complex.arg` construction, φ = arg lam ≠ 0, two cases),
  `ptVal_mul` and `ptVal_tie_defect` (restated, see false statements below).
- O3Failure 15 → 1: all 11 model-axiom fields closed (`smul_one`,
  `smul_mul`, `smul_zero`, `smul_zero'`, `perp_symm`, `perp_zero`,
  `perp_irrefl`, `add_comm`, `add_zero`, `smul_perp`, `smul_add`,
  `add_assoc` — last via new height lemmas `height_eq_sup`/`height_xor`/…),
  `o3_fails`, `eqCoord_counts` (restated, see false statements below).
  Remaining: `o3_dichotomy` (needs Lemma 2.2 frame counting via ratio sets
  A_{ij} + the W3 Theorem 1 coordinate bijection). The `axiom=1` inventory
  hit is a doc-comment false positive ("axiom proofs are deferred…" inside
  a `/-- -/` comment) — verified, no declaration.
- OrthoInfinite 6 → 5: `coord_principle_fails` closed (wild model C on
  F₃²: `lineOf`/`perpWild`/`wildC`, frame ((0,1),(1,0)), v = (1,1) with two
  expansions giving different coefficients; statement universe-pinned to
  `OrthoSpace.{0, 0}`). Remaining: `o7infrel_coeff_unique`,
  `o7infrel_iff_o7`, `coord_principle_iff_so`, `c00_fails_o7`,
  `c00_fails_o7inf_top` (need Zorn frame extension / Gram–Schmidt / ℓ²
  orthonormal-basis machinery + IsSumOf split/reassociation machinery).
- OrthoSpacesBase 6 → 4: `o8_independent` (3-element model on F₂, carrier
  `Fin 3`, perp: 0 with everything, a⊥b; two expansions of a over the
  whole-space frame differing at b), `o6_independent` (disjoint-support
  model on F₂⁴; frames of card 3 vs card 5). Remaining: `hilbert_frames`,
  `hilbert_o7_o8` (need Mathlib orthonormal-basis theory);
  `bilinear_finite_model` (needs the general anisotropic bilinear-space
  frame classification, general prime q, non-square a); `o7_independent`
  (needs that classification + the two-block construction, 17 elements).
- WignerRigidity 8 → 6: `dim_two_no_rigidity` closed (scale-jump map on
  `EuclideanSpace ℂ (Fin 2)`, doubling the e₁-axis);
  `wigner_ortho_linear_iff` restated (see false statements below).
  Remaining: `wigner_vector_level`, `wigner_ray_level` (need Uhlhorn's
  theorem, not in Mathlib); `f24Models`, `f33Models`, `f34Models`
  (noncomputable defs holding external enumeration data — 315 / 520 /
  72,280 models — that does not exist as Lean data);
  `census_no_rigid_models` (needs those lists + twin-reduction /
  GL-enumeration framework).
- ConePatternF25 1 → 1 (unchanged): `cone_base_census` FALSE as stated
  (step-2 finding; `IsConeBase` uses `getD`, so a census entry with an extra
  element appended still satisfies it but is not in the census; completeness
  needs an `as.length = 21` hypothesis or bounded `∀ as ∈ boolLists 21`).
  Even restated, proving it needs a Bool-valued checker + a 2,097,152-graph
  sweep (kernel `decide` hopeless; `native_decide` would materialise
  `boolLists 21`, ~42M cons cells); core Lean cannot synthesize
  `Decidable (IsConeBase as)` for one concrete 21-Bool list. Left as-is.
- TriSpacesAffine 25 → 1: `tern_repr`, `middle_para_assoc`,
  `v_o_vector_space`, `vOAddCommGroup` (layered AddMonoid → SubNegMonoid →
  AddGroup → `AddCommGroup.mk` via `nsmulRec`/`zsmulRec`), `vOModule`,
  `translation_is_iso`, all `dualTriSpace` axiom fields,
  `triDualAddCommGroup`, `triDualModule`, `dual_dim`, `dual_dual_dim`
  (`Module.finrank F (TriDual (dualTriSpace S)) = n + 2`, via a direct linear
  equivalence `TriDual (dualTriSpace S) ≃ₗ[F] ((B.erase o) ⊕ Bool → F)` from
  the affine expansion of Ψ in the V₀-basis `{1, ℓ_e}`), `tri_linear_iff_affine`
  (restated, see false statements below). Remaining: `tri_equiv_aff` — the
  hardest remaining item in the batch; needs a choice of origin per tri-space
  (`Classical.choice`), the `AffSpace` round-trip (`toTri (toAff T) = T`
  needs funext on tern/dil + proof irrelevance for the axiom fields), and an
  `IsAffIso` with a linear equiv. No live attack in this pass.
- Coordinator verification (2026-12-09): all 9 files recompiled fresh by me,
  exit 0; sorry counts match the inventory exactly (ConePatternF25 1,
  TickTock 0, OrthoInfinite 5, OrthoSpacesBase 4, WignerRigidity 6,
  TwistedF23 0, O3Failure 1, PhaseTropical 0, TriSpacesAffine 1 = 18).
  No new `sorry`/`admit`/`axiom` (the two `^axiom` grep hits and one `admit`
  hit are words inside comments). Statement changes audited via
  `git diff`: exactly the 6 repaired theorems below had statement changes
  (plus byte-identical re-indents of `middle_para_assoc`,
  `card_ortho_linear_auts`, `ortho_linear_group_is_dihedral`, and the
  deletion of the proved-by-`decide` helper `r_squared`). Git status shows
  only the 8 NewFields files modified (ConePatternF25 untouched).
- Local commit: `f4a0198` ("Step 3: NewFieldsQuantumDP 87 -> 18 sorries").

## Statements found false (repaired honestly, counterexample documented in-file)

- ZaunerLemma2 `fourier_crossCorr` (step 3): missing eigen-condition on `w`;
  repaired by adding `(hw : IsEigen N a m lam w)`; counterexample N=2, a=1,
  m≡1, λ=1, E=(1, √2−1), w=δ₀ (LHS √2−1 ≈ 0.414, RHS 0).
- ZaunerLemma2 `crossCorr_injective` (step 3): restated as injectivity on the
  eigenspace subtype `{w // IsEigen w}`; counterexample N=2, E≡1, w=(½,−½)
  gives `A_w ≡ 0` with `w ≠ 0`.
- ZaunerLemma2 `lemma2` (step 3): documented FALSE with counterexample
  (N=3, a=1, m=(1,2,½), λ≈0.9988−0.0492i); minimal repair noted (add ‖lam‖=1,
  ∀ u ‖m u‖=1); left unproved.
- BlowUp `expansion_blowUpClique` (step 3): FALSE as stated — machine-checked
  counterexample theorem `expansion_blowUpClique_counterexample` (G = K₁,
  t = 2: `expansion K₁ = sInf ∅ = 0` (no admissible S, since `card K₁ / 2 = 0`),
  while `K₁[K₂] = K₂` has ratio set `{1}`, so `expansion (K₁[K₂]) = 1`).
  The note's claim needs an extra hypothesis (e.g. `2 ≤ card G`) or a different
  empty-ratio-set convention. Sorry left in place. NOT restated.
- CollisionClassification, all six theorems (step 3): FALSE as stated — the
  abstract `PolaritySetup` carries no axioms linking `IsAbsolute`/`Line`/
  `collideAt`/`IsAA`/`QuadIdenticallyZero`, so trivial instances falsify each
  one. Six machine-checked counterexample theorems proved
  (`lemma6_degenerate_AA_collision_false`, `thmB1_converse_false`,
  `thmB2_AA_trichotomy_false`, `thmB2_all_iff_false`,
  `thmB3_nonAA_bound_false`, `thmB3_degenerate_characterisation_false`)
  from three `@[reducible]` setups (`badSetupA1`/`badSetupA2` over `ZMod 2`,
  `badSetupB` over `ZMod 7`: count 2 ∉ {0,1,3}; `α₀α₁ = −1` with no absolute
  point). Restoring these theorems needs the polarity geometry and collision
  quadratics as axioms/definitions in the setup. Sorries left in place.
  NOT restated.
- TorusL2 `msum_collapse` (step 3): repaired by replacing hypothesis `ω^q = 1`
  with `IsPrimitiveRoot ω q`; counterexample q=4, ω=1, d+d′=2 (sum is 4, right
  side says 0), documented in-file.
- RSDegree2 `lemmaW_zero` (step 3): FALSE as stated — the zero character χ ≡ 0
  satisfies the hypotheses but the sum is 0, not −1. Repaired by adding
  hypothesis `(hχ1 : χ 1 = 1)` (true for the Legendre symbol); proved via the
  w = v/(v+h) bijection. Counterexample documented in-file.
- RSDegree2 `fq_rate_value` (step 3): claimed `= 0.0245` is false; true value
  0.0246446… (log₂1.340 = 0.4222330…). Restated as the tight interval
  `0.0246 < r < 0.0247` and proved.
- FourTwirl `axis_rho_eta_limits` (step 3): the decimals are roundings, not
  exact values — true ρ = 0.13898611… ≠ 0.138986, true η = 0.0836250097… ≠
  0.083625. Restated as tight intervals (ρ ∈ (0.138986, 0.138987),
  η ∈ (0.083624, 0.083626)) and proved from the Mathlib π bounds. The
  `hρ`/`hη` hypotheses of `thmT7_s1_two/three` are unaffected (hypotheses,
  not claims).
- Factoring `schmidt_rank_shor` (step 3): repaired by adding `(hN : 0 < N)`;
  counterexample N=0, M=1, a=2, r=1 (image `{1}`, card 1, but matrix 1×0,
  rank 0).
- MarkerMachine `exhaustive_zero_successes` (step 3): FALSE as stated —
  machine-checked counterexample theorem `exhaustive_zero_successes_counterexample`
  (apply to constantly-`true` success functions, code `0`); `succeedsG5`/
  `succeedsG2` are arbitrary section-variable functions, so the claim can only
  hold for the specific WS2 success predicates, which are not formalised here.
  Sorry left in place, falsity documented. NOT restated.
- ExactRepair `exact_repair_sufficiency` (step 3): FALSE as stated —
  machine-checked counterexample theorem (n=2, taken=[(1,100),(100,101),
  (101,0),(0,5)], flexible=(· == 5), s=5, route=[5,1,100,101,0] satisfies
  `RepairRoute` but `¬ canRepair`: added edges must start at flexible state 5,
  and `reachIter 2 (taken++added) [1] = [1,100,100,101]` for every such `added`,
  so `1` never reaches `0`). Root cause: `RepairRoute` doesn't bound route
  length, and `reachable taken n` isn't transitive in general. A provable
  restatement needs transitive-closure reachability — a redesign, not a minimal
  restatement. NOT restated.
- ExactRepair `enumeration_chain_data` (step 3): FALSE as stated —
  machine-checked counterexample theorem (with `IsHaltingNonSC := fun _ _ _ => True`,
  n=2, taken=[(0,1),(1,0)] 2-cycle, flexible=fun _ => false: any sink `final`
  containing `0` must contain `1` and vice versa, so `fin ∈ final` forces
  `final = {0,1}`, leaving no `outside < 2` outside `final`). Intended claim
  needs the formalised WS4 simulator predicate + the 6,384,320-machine
  enumeration. NOT restated.
- SortAsymptotics `slowsort_bounds` (step 3): FALSE as stated — machine-checked
  counterexample theorem `slowsort_bounds_counterexample` (T ≡ 0, c ≡ 0 satisfy
  the hypotheses, but the lower bound would need `C_a · n^(log₂n/(2+ε)) ≤ 0`
  eventually for `C_a > 0`, impossible since the power is positive for n ≥ 2).
  Minimal repair documented (not applied): add base cases (T 0 = 0 ∧ T 1 = 0)
  and a lower bound on `c` (∀ n, 2 ≤ n → 1 ≤ c n).
- SortAsymptotics `slowsort_log_sq` (step 3): FALSE as stated — machine-checked
  counterexample theorem `slowsort_log_sq_counterexample` (same T ≡ 0, c ≡ 0;
  then `log (T n) ≡ 0` while `(log n)² → ∞`, so the Θ claim would force
  `(log n)² =O 0`, contradicting `log n > 0` for n ≥ 2). Minimal repair
  documented as for `slowsort_bounds` (not applied). Numerical check this
  session: the `c ≡ 1` recurrence gives T(2048) = 4943762111823189 (matches the
  documented value); T(n)/n^(log₂n/2.1) still falling at n = 8192 (0.0036),
  consistent with the lower bound only biting at very large n.
- TickTock `ticktock_stable` (step 3): FALSE with hypothesis `0 ≤ c` — at
  c = 0 the recurrence is w(n+2) = w(n+1), so the sequence is constantly b
  for n ≥ 1 and does not tend to 0 (a = 0, b = 1). Machine-checked
  counterexample theorem `ticktock_stable_false_at_zero`. Restated with
  `(hc0 : 0 < c)` and proved (energy identity `tickTockSeq_energy`; three
  cases c < 1/4, c = 1/4, 1/4 < c < 1, explicit closed forms + squeeze);
  `ticktock_vs_sync_boundary` first component restated likewise.
- WignerRigidity `wigner_ortho_linear_iff` (step 3): FALSE as stated
  (conclusion `∃ c : ℂ, ∀ x, ν x = c`) — the scalar at 0 is invisible to
  additivity since U 0 = 0. Machine-checked counterexample theorem
  `wigner_ortho_linear_iff_counterexample` (H = `EuclideanSpace ℂ (Fin 3)`,
  f = id, ν = 2 at 0 and 1 elsewhere). Restated with conclusion
  `∃ c : ℂ, ∀ x, x ≠ 0 → ν x = c` and proved (linear-independence argument
  via `LinearIndependent.pair_iff'`).
- O3Failure `eqCoord_counts` (step 3): FALSE as stated — `EqCoordCarrier`
  is `Option ((Fin d → Bool) × Fˣ)`, which includes the (0-vector, c) pairs,
  so the true count is `1 + 2^d * (q - 1)`, not `1 + (2^d - 1) * (q - 1)`.
  Machine-checked counterexample theorem `eqCoord_counts_false` (q = 2,
  d = 2: carrier has 5 elements, not the claimed 4). Restated minimally
  and proved.
- PhaseTropical `ptVal_mul` (step 3): FALSE as stated — with a = 0, b = 2 the
  left side is v(0) = 0 while the right side is v(0) + v(2) = log 2 ≠ 0.
  Machine-checked counterexample theorem `ptVal_mul_false`. Restated with
  `(ha : a ≠ 0) (hb : b ≠ 0)` and proved.
- PhaseTropical `ptVal_tie_defect` (step 3): FALSE as stated at b = −a
  (a ⊕ b = 0, so the middle equality's left side is v(0) = 0 while the right
  side is v(a) ≠ 0). Restated minimally with `(hab : a + b ≠ 0)` and proved;
  falsity documented in-file (no separate counterexample theorem).
- TriSpacesAffine `tri_linear_iff_affine` (step 3): FALSE as stated for
  empty `S.T` — the empty map is vacuously tri-linear, but `IsAffineMap`
  needs an origin `o : S.T`. New def `emptyTriSpace (F)` and machine-checked
  counterexample theorem `tri_linear_iff_affine_false`. Restated with
  `(ho : Nonempty S.T)` and proved.
- ConePatternF25 `cone_base_census` (step 2, confirmed step 3): FALSE as
  stated (see NewFieldsQuantumDP results above); NOT restated — even restated
  it needs a Bool-valued checker + 2M-graph sweep, infeasible in this pass.
- (Step-2 precedents: BoundaryMark invariance, ConePatternF25 census,
  TorusL2 msum_collapse, RSDegree2 fq_rate_value, FourTwirl
  axis_rho_eta_limits, TwistedF23 phi/height, BHMSMoore exponent lemma,
  OrthoSpacesBase frame_card_eq_dim.)

## Blocked / unclosable (with obstruction)

- BracketLockstep `lockstepAllTreesUpTo7`: needs validity-preservation port
  (~500 lines) + new Dyck-word bracket-matching lemmas + one-step assembly +
  capped induction; ~1000 lines total. Computation infeasible (Python: max word
  length 128,171 already at 30 steps; 5 of 197 trees don't halt within 300 steps).
- MarkerMachine `exhaustive_zero_successes`: statement FALSE (see above); needs
  the WS2 success predicates formalised.
- ExactRepair `exact_repair_sufficiency`, `enumeration_chain_data`: statements
  FALSE (see above); need transitive-closure reachability redesign / WS4
  simulator + 6,384,320-machine enumeration.
- SortAsymptotics `slowsort_bounds`, `slowsort_log_sq`: statements FALSE (see
  above); restated versions are the hard part of the file (quasi-polynomial
  induction on the recurrence with the n/2 halving branch).
- SchanuelZauner RoyEquivalences 5: 4 equivalent to Schanuel's conjecture (open);
  `polynomial_eq_det_of_linear_matrix` (Valiant) is a large induction project.
  DasguptaKakde `roy_linear_algebra_lemma` / `src_implies_mcc`: need Roy lemma +
  generic-matrix/basis machinery. Zauner cluster generally blocked on Fourier
  inversion / orthogonality of the bicharacter `b`.
- DLP: FPPR (Gröbner/regularity apparatus), R2Width (de Mesmay/treewidth
  framework), RSDegree3 (W2 + AP-merging; Lemma M not attempted), S4S6
  `s4_tv_bound`/`s6_tv_bound` (unclosable as stated — tv/moment-sum link is not
  a hypothesis) and `s6_certificate` (ℚ(√119) algebra), LStar
  (super-eigenfunction certificate, pairing recursion), DLPAC0 (AC⁰/character-sum
  framework), NovoKrylov (WL/quantum frameworks), RSSymmetric (Weil bound +
  transfer-operator machinery), OneMode (real-analysis/Fourier frameworks),
  FourTwirl (Lemma E / Weingarten / Cantelli inputs), RSDegree2 (Weil bound /
  carry decomposition), FFSChar2 (place/residue-field, quasireflexivity,
  monodromy). TorusL2 `l2_dagger` / `s_d_self_term` / `s_d_cross_term_distinct`
  quantify over arbitrary A/B/S/S′ and depend on the missing S_d definitions.
- Meyniel: RobberBound (`cover_numbers`, `hk_refuge` — ψ-pairing + character
  sums; `robber_bound` assembly), CopER13/11/7 (no ER(q) graph + game
  framework; `hWinImplies` link missing; `er7SolverK4Lose` 55.6M-state replay
  not kernel-feasible), Rank69/Rank71 (placeholder axioms), BlowUp
  (`expansion_blowUpIndep` fibre-counting + sInf; `copNumber_blowUp*` need
  game definition + strategy transfer), CollisionClassification (all six false;
  need polarity geometry + collision quadratics in the setup).
- NewFieldsQuantumDP: TriSpacesAffine `tri_equiv_aff` (hardest remaining
  item; needs origin choice per tri-space, the `AffSpace` round-trip, and an
  `IsAffIso` with a linear equiv — no live attack); ConePatternF25
  `cone_base_census` (false as stated; restated version needs a Bool checker
  + 2,097,152-graph sweep, infeasible in this pass); O3Failure
  `o3_dichotomy` (needs Lemma 2.2 frame counting + W3 Theorem 1 coordinate
  bijection); OrthoInfinite 5 (Zorn frame extension / Gram–Schmidt / ℓ²
  orthonormal-basis machinery + IsSumOf machinery); OrthoSpacesBase 4
  (`hilbert_frames`, `hilbert_o7_o8` need Mathlib orthonormal-basis theory;
  `bilinear_finite_model` / `o7_independent` need the general anisotropic
  bilinear-space frame classification); WignerRigidity 6 (`wigner_vector_level`,
  `wigner_ray_level` need Uhlhorn's theorem, not in Mathlib; `f24Models` /
  `f33Models` / `f34Models` / `census_no_rigid_models` need the external
  enumeration data as Lean data + twin-reduction / GL-enumeration framework).

## Running totals

- Sorries closed: 131 / 283 (SchanuelZauner 7 + Factoring 13 + BusyBeaverSorting 15
  + DLP 13 + Meyniel 14 + NewFieldsQuantumDP 69, coordinator-verified; verified
  basis 283 − 131 = 152 remaining for the original 70. The live inventory
  figure is 178 total, of which 26 are the separate GraceDanielsson files
  (NOT step 3): 178 − 26 = 152, matching.)
- Files gone clean: 16 newly clean (Factoring 5, BusyBeaverSorting 3, Meyniel 5:
  SecantBounds, Domination, BHMSMoore, KSTCaps, TheoremQ; NewFieldsQuantumDP 3:
  TickTock, TwistedF23, PhaseTropical) — 35 of 70 clean overall (19 at start + 16)
- Local commits: `fd43dec` (SchanuelZauner batch + log), `accced2` (Factoring
  batch + log), `1c9b45b` (BusyBeaverSorting batch + log), `5d7d988` (DLP batch
  + log), `d061298` (Meyniel batch + log), `f4a0198` (NewFieldsQuantumDP batch
  + log)
