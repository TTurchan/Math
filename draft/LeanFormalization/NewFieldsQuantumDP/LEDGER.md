/- LEDGER — NewFields + QuantumDP + TickTock cluster (write-only step 1)
   Date: 2026-12-06. Status: WRITTEN, NOT COMPILED. Nothing in this directory
   has been run through Lean (no `lean`, no `lake build`, no `lake env lean`).
   Bug-fixing is step 2, not here.
   Note: during this step the background Mathlib fetch COMPLETED (9117/9117
   cache files, Mathlib.olean present, per MEMORY.md 2026-12-06). These files
   were written as if Mathlib were unavailable, per the brief — but step 2
   can now compile the `import Mathlib` drafts against the real Mathlib.
   Core files (no imports) need no Mathlib at all.
   Verification by the coordinator: all 11 files exist; every Mathlib draft
   starts with exactly one `import Mathlib`; core files have no imports;
   112 bare `sorry`s total, every one with a `-- TODO (step 2):` comment
   within the preceding 12 lines (checked by script — zero silent sorrys);
   LeanFormalization.lean, lakefile.toml, lean-toolchain, .lake and
   BACKLOG.md untouched; no GitHub/Twitter/(L-rep) work.
   Theorem counts below are the writers' own counts (theorems + lemmas);
   the coordinator re-counted `^theorem|^lemma` lines and they agree up to
   the writers counting a few `lemma`s the grep also catches. -/

# Ledger — NewFieldsQuantumDP (step 1: write-only)

## Files

| File | Rank(s) | Kind | Theorems | Defs/structures | Bare sorrys |
|---|---|---|---|---|---|
| F34ClassificationCount.lean | 17 | core, no imports | 18 | 0 | 0 |
| ConePatternF25.lean | 109 | core, no imports | 14 | 14 | 1 |
| TwistedF23.lean | 107 | Mathlib draft | 14 | 11 | 8 |
| WignerRigidity.lean | 11 | Mathlib draft | 6 | 5 + 3 census defs | 8 |
| PhaseTropical.lean | 16 | Mathlib draft | 15 | 6 | 16 |
| O3Failure.lean | 58 | Mathlib draft | 5 | 8 | 15 |
| TriSpacesAffine.lean | 59 | Mathlib draft | 9 | 11 | 35 |
| OrthoSpacesBase.lean | 108 | Mathlib draft | 11 | 8 | 13 |
| OrthoInfinite.lean | 110 | Mathlib draft | 7 | 13 | 8 |
| QuantumDPShadows.lean | 14, 40 (shadows) | core, no imports | 25 | 0 | 2 |
| TickTock.lean | 60 | Mathlib draft | 9 + 2 defs | 2 | 6 |
| **Total** | | **11 files** | **~133** | | **112** |

## Per-file notes

- **F34ClassificationCount.lean (rank 17, core-proved, 0 sorrys).** Census identity
  20800 + 62920 − 11440 = 72280 plus the factor counts exactly as the note states
  them (40·520 = 20800; 40·13·22 = 11440; 130·22·22 = 62920; 130·22·4 = 11440
  overlap; 286+286−52 = 520 for 𝔽₃³). The classification itself is stated
  conditionally (predicates + two-family decomposition + counts as hypotheses);
  the CEGIS-completeness argument is explicitly not a core-Lean statement.
  Scale flag: a `decide` over all graphs on 40 points is 2^780 cases — not
  pretended feasible.
- **ConePatternF25.lean (rank 109, sorry-draft, 1 sorry).** Cone predicate from
  Thm 4's (H-a,b,c) specialization of (C1)–(C4) over explicit Fano lines on
  PG(2,2); graphs as `List Bool` edge-assignments over the 21 pairs; 13 of 14
  theorems `decide`-proved (2^21 = 2,097,152 graphs; Thm 7's 520 = 286 + 234
  breakdown). The 1 sorry is the census itself (`cone_base_census`: exactly 21
  cone graphs, all flags), stated as an explicit 21-element list with a TODO to
  exhibit the 21 W3 Thm 4 flag masks and check both inclusions. No
  `Finset.filter`/`native_decide` was used — no fake decidability claim.
  Out of scope (noted in file): the general-G predicate (G-a)–(G-d), the
  pencil-graph construction (Thm 5 / Cor. 5.2, q ≥ 3), full flag-mask
  identification.
- **TwistedF23.lean (rank 107, Mathlib draft, 8 sorrys).** Definitions copied
  faithfully from the note §1 (`phi`, `height`, `TwistedPerp`, `xorAdd`,
  `twistedAdd` with the four twisted pairs, `IsOrthoLinear` Def 10.1,
  `IsOrthoLinearAut`, `rPerm`, `sPerm`). `frame_expansion` and
  `ortho_linear_determined_by_frame` written with full proofs (`decide` +
  case split); r/s ortho-linearity, orders (r 4, s 2), `srs = r⁻¹`, `r²` stated
  as `by decide`. Sorry'd: the 8-count, the full 8-element listing, the D₈
  `MulEquiv`, the 4-linear/4-non-linear split, the |Aut_⊥| = 48 count, subgroup
  closure. First missing lemma (in file): no ortho-space material in Mathlib.
  Step-2 risks (flagged by writer): `Decidable` instances through the
  definitions for the `by decide` proofs; `Nat.xor_lt_two_pow` lemma name;
  `DihedralGroup 4` / `Fintype.card` elaboration.
- **WignerRigidity.lean (rank 11, Mathlib draft, 8 sorrys).** First missing
  lemma: Uhlhorn's theorem. Genuinely proved (no sorry): `twin_reduction_c4_example`
  (6!·6!·2 = 1,036,800). Census model lists are opaque sorry-defined
  enumerations; the (R1)–(R5) catalogue verdicts and phase hyperfield are
  comments, not theorems.
- **PhaseTropical.lean (rank 16, Mathlib draft, 16 sorrys).** Thms 7.6/7.7 as
  explicit complex identities (`thm76_no_solution`, `thm77_two_solutions` with
  (1,0) and (1,½), det = −2); Thm 6.3's 14−2i vs 24+8i with both enumerations
  as explicit left-folds. Genuinely proved: `field_axiom_audit` and
  `rank_does_not_control_solvability` (assembled from the audit lemmas).
  First missing framework: Mathlib complex-number identities + matrix /
  determinant machinery for the explicit counterexamples.
- **O3Failure.lean (rank 58, Mathlib draft, 15 sorrys).** `smul_perp` field is
  deliberately only the diagonal form (Lemma 2.1); (O3) is the separate
  predicate `SatisfiesO3`. Genuinely proved: `diagonal_o3_from_o4`.
  First missing framework: the (O0)–(O8) structure as a Mathlib structure +
  finite-field linear algebra for the frame counting in Thm 2.
- **TriSpacesAffine.lean (rank 59, Mathlib draft, 35 sorrys).** Dual correction
  explicit (`dual_dim`: finrank = n+1; `dual_dual_dim`: = n+2, so T** ≄ T);
  tensor impossibility as the count `(m+1)(n+1) = mn+m+n+1` (proved by `ring`).
  First missing framework: Mathlib linear algebra (`Module.finrank`, bases),
  affine spaces, category theory (`CategoryTheory.Equivalence`) for Thm 8.1.
  Largest sorry count in the cluster — the Tri ≃ Aff equivalence is almost
  entirely sorry'd; step 2 should triage it first.
- **OrthoSpacesBase.lean (rank 108, Mathlib draft, 13 sorrys).** Genuinely
  proved (no sorry, from the axioms alone): `zero_mem_frame`,
  `frame_card_eq_dim` (Thm 1), `unique_frame_decomposition` (Thm 2),
  `no_splitting` (Lemma 2.2), `o5_redundant` (Prop. 1.2),
  `ortho_linear_determined` (Thm 10.4). First missing framework: Mathlib
  inner-product/Hilbert-space machinery (orthonormal bases) for Props 3.1/3.3
  and Thm 3.2; finite-model enumerations for the independence countermodels.
- **OrthoInfinite.lean (rank 110, Mathlib draft, 8 sorrys).** Q1′ stated as a
  clearly-marked open `def Q1Prime : Prop` (no theorem, no sorry) with an
  explicit DO-NOT-PROVE note. First missing framework: Mathlib functional
  analysis — sequence spaces c₀₀/ℓ², frames, norm-closures — for Thms 3–4.
- **QuantumDPShadows.lean (ranks 14, 40 shadows; core, no imports; 2 sorrys).**
  Rank 14: N = C(100,50) = 100891344545564193334812497256 (sorry + TODO —
  `decide` on `Nat.choose` unfolding not attempted); the three ceilings
  ⌈N(1−1/p)⌉ as explicit Nat-division identities, `by decide` (p=2:
  50445672272782096667406248628; p=3: 67260896363709462223208331504; p=5:
  80713075636451354667849997805, exactly as WS-A §2.4 states); n=20 Bertrand
  instance (N=C(20,10)=184756, p*=184753, ⌈N(1−1/p*)⌉=184755=N−1, `by
  decide`); `prime_184753` (sorry + TODO — verified externally by trial
  division); Thm 3.2 shadows: minimal integer simulation costs s₀ (p=2:
  5044567227278209666740625; p=3: 6726089636370946222320834; p=5:
  8071307563645135466785000) with minimality, sharpness, and 2^82 < s₀, `by
  decide`, plus cleared-denominator inequalities (`by omega`).
  Rank 40: `choose_4_2 = 6`, `choose_6_3 = 20`, `choose_8_4 = 70`,
  `choose_10_5 = 252`, `by decide`. The query-complexity statements
  themselves (Thm 2.1/Cor. 2.2, Lemma 3.1/Thm 3.2 as reduction statements,
  cert(0)=N in general, the Ω(√N) adversary bound) are NOT stated as axioms —
  no faithful framework exists in core Lean — and the file header says so.
  Numbers were recomputed in Python against the source notes and match exactly
  (log₂ s₀ ≈ 82.06/82.48/82.74 vs the note's 2^82.1/2^82.5/2^82.7); the
  `decide`/`omega` proofs certifying them in-kernel have NOT been run.
- **TickTock.lean (rank 60, Mathlib draft, 6 sorrys).** `tickTockSeq` /
  `syncSeq` definitions; `syncSeq_explicit` (w n = (1−c)^n·w 0, induction +
  `ring`); `ticktock_roots_product`, `ticktock_roots_in_unit_interval`,
  `ticktock_complex_modulus_sq` (|r|² = c); `ticktock_stable` (c<1 ⇒ →0),
  `ticktock_unstable` (c≥1), `sync_stable` (c<2), `sync_unstable` (c≥2),
  `ticktock_vs_sync_boundary` assembling both boundaries plus 1 = 2/2. The
  43/45 sweep and the kink variant are excluded (seeded simulation
  measurements, not theorems); the ηλ = 0.99/1.01 self-test is a comment only.
  Edge case flagged in-file: `ticktock_stable` at c = 0 needs the closed form
  to cover the constant trajectory.

## Skipped (c) rows — no Lean written

- Rank 61 — "no weaker natural (O9)" is a meta claim about "natural" axioms
  with no clean single theorem statement (precise Thm 6.1 separation lemmas
  would be (b), but the rank as stated is not practically formalizable).
- Rank 6 — conditional implication chain over complexity classes (#ETH, #P, PP,
  PH, NP) with no formal complexity framework in Mathlib; the bound itself is
  open.
- Rank 80 — negative setup/meta claim (no split, no oracle, no predicate)
  about the Ambainis framework, with no single formal theorem statement.
- Rank 81 — conditional bound over complexity hypotheses (#QSETH, quantum-rETH)
  with no formal complexity framework in Mathlib; the hypothesis itself is
  unproved.
- Rank 86 — literature-credibility assessment (full-text read of a preprint)
  and a non-transfer argument about another paper's lemma, not a proved
  theorem with a formal statement.
- Rank 113 — statement is open, depending on an unproved lemma; no theorem to
  formalize.
- Arithmetic shadows inside ranks 14/40 are covered by QuantumDPShadows.lean
  (see above); the 43/45 tick-tock sweep is excluded as a measurement.

## Step-2 notes (for the bug-fixing pass)

1. Compile order: core files first (F34ClassificationCount, ConePatternF25,
   QuantumDPShadows — no imports, no Mathlib needed). Then the Mathlib drafts
   against the now-complete fetch (Mathlib.olean present).
2. Triage TriSpacesAffine.lean first (35 sorrys — the Tri ≃ Aff equivalence is
   almost entirely sorry'd); then PhaseTropical.lean (16) and O3Failure.lean
   (15) for lemma-name fixes (`inner`, `inv_mul_cancel₀`, matrix `!![…]`
   notation, `EuclideanSpace.single`, structure-instance elaboration in
   `fieldTriSpace`/`dualTriSpace`, `c₀₀` definitions).
3. Kernel-feasibility checks needed: `decide` on `Nat.choose 100 50`
   (QuantumDPShadows) and on `Nat.Prime 184753`; the 2^21 cone-graph
   enumeration (ConePatternF25 — currently a sorry, do NOT try `decide`
   until feasibility is checked); the `by decide` proofs in TwistedF23.lean
   (Decidable instances through the definitions; `Nat.xor_lt_two_pow` name).
4. Duplication to clean up in step 2: each Mathlib draft defines its own local
   (O0)–(O8) / ortho-space structure (files are self-contained by design);
   consider one shared `OrthoAxioms.lean` once module paths are verified.
5. One writer errored mid-task (output cap) and was replaced by two narrower
   writers; all three of its files were delivered by the replacements.
   No other cluster files are affected.
