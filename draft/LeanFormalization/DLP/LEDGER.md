# DLP / BQP-vs-BPP / Jones cluster — Lean writing ledger (step 1: writing)

**Date:** 2026-12-06. **Status:** WRITING DONE, NOTHING COMPILED.
No Lean toolchain was invoked for any file in this directory (no `lean`, no
`lake build`, no `lake env`). Mathlib is assumed UNAVAILABLE here; every file
except the four core files starts with `import Mathlib` and is a draft for a
future Mathlib build. Bug-fixing is step 2, not now.

**Scope:** BACKLOG.md §1A/§1B rows for the DLP / BQP-vs-BPP / Jones cluster
(ranks 2, 5, 7, 9, 13, 19, 27, 30, 31, 32, 73, 75, 76, 77; post-ranking Jones
R1/R1-i/R1-ii/R1-iv cores, Novo/Krylov, R2 width). (c) rows were skipped
except their listed core shadows. The existing drafts
`LeanFormalization/Thm11.lean` and `Cantelli.lean` were NOT rewritten; they
are referenced by file name only (FourTwirl.lean). `lean-r1iv/` (50 theorems)
was NOT duplicated; CoreJones.lean adds only what it does not cover.

**Counts (grep-verified by the coordinator, 2026-12-06):**
17 files, 274 `theorem` declarations, 106 tactic `sorry`s.
Every tactic `sorry` carries a `-- TODO (step 2)` comment on the same line,
except one (CoreRank75 `delta1_ge_154`, TODO on the lines directly above).
No file contains `axiom`, `ring`, `linarith`, `nlinarith`, or `Nat.log`
(the word "sorry" also appears in 12 comment lines stating the policy;
those are not tactic sorries). Writer-claimed proved (decide/omega/simp/
norm_num, best judgement, UNCOMPILED): 168. Core files: 100 theorems,
1 sorry. Mathlib drafts: 174 theorems, 105 sorries.

**Count discrepancies to reconcile in step 2:** the writers undercounted
theorems in three files (their "stated" totals vs grep `^theorem`):
RSDegree3 (writer 7, grep 9), RSDegree2 (writer 13, grep 16), LStar
(writer 8, grep 9). The 6 extra declarations are presumably proved
(decide/omega/norm_num) helpers the writers did not count; step 2 should
confirm by compiling and recounting from the elaborated environment.

## Per-file ledger

### Core files (no imports; Nat shadows; decide/omega/simp)

| File | Source | Theorems (grep) | Sorry | Writer-claimed proved | Status / step-2 notes |
|---|---|---|---|---|---|
| CoreRank30.lean | Rank 30, analysis-generic-sampling-lower-bound.md | 8 | 0 | 8 | TV-accounting inequality as exact integer shadow (ε = a/b); Shoup's bound as explicit hypothesis variable `hShoup`, never an axiom; √(p/2)−2 corollary as `p ≤ 2*(m+2)^2`. Risk: `omega` steps combining hypotheses over nonlinear atoms (`p*b`, `p*a`) — structured to match atoms, main step-2 check. |
| CoreRank75.lean | Rank 75, analysis-torus-haar-tilt-tv.md | 41 | 1 | 40 | δ₀/δ₁ sandwiches at q = 2,3,4,5,7,11,13 (millionths); δ₁² via δ₁(q)² = q(q−1)²/(12(q+1)³); Thm 1 second-moment identities at 8 checked (q,p,r); Lemma 2 overlap sums at 7. The 1 sorry is `delta1_ge_154` (δ₁(q) ≥ 0.154 for all q ≥ 4) — needs (q+1)³/(q−1)² expansion + monotonicity; verified numerically for q = 4..300. |
| CoreRank31.lean | Rank 31, analysis-edcp-sample-complexity.md | 21 | 0 | 21 | Leaf-count identity `n*(n+1)^(log2 q − 1)` with log2 value as hypothesis; exact leaf counts + 2^e sandwiches for all four table rows (n = 256, q = 4096: 256·257¹¹ = 82699773853694169202930942208 ∈ [2^96, 2^97)); demand/supply gap; Route A exponents via `Nat.log2`. |
| CoreJones.lean | Jones R1/R1-i post-ranking rows | 30 | 0 | 30 | No duplication of lean-r1iv (verified against its README/ledger). Added: R-value ordering + \|V\|/φ bracket sandwiches (trefoil/figure-eight/Hopf); two new composition products (fig8×Hopf = 291796050312, trefoil×fig8 = 728676538200); φ⁴, φ⁹⁹, φ¹⁹⁹; Khovanov ε sandwiches (m = 100/1000) + 5× fact; BQP gap squared; tableau cells (T+1)T, T² computed; α = 1/2 identities (p = 2n+2, g = 2n²+2n+4); OR non-affinity ([0,1,1,1], odd parity, `decide` over all 8 constant choices). |

### Mathlib drafts (each starts `import Mathlib`; first missing lemma named in header)

| File | Source | Theorems (grep) | Sorry | Writer-claimed proved | First missing lemma / step-2 notes |
|---|---|---|---|---|---|
| RSDegree3.lean | Rank 2, analysis-degree3-rs.md | 9 | 4 | 3 (+2 uncounted, see above) | **Lemma W2** (4-point/two-shift Weil bound ≤ 4√ℓ). Lemma M (h₀ = 0 caveat: M as literally stated in degree-2 §7.1 is FALSE, (ℓ−1)/2 counterexample); Lemma D1 + 𝔽_q corollary are `True` placeholders (C(h) / 𝔽_q phase undefined yet); degree-4 conditional on opaque `M3`. Proved: ε₃ = ε₂/3, rate safety, 0.01008/3 = 0.00336. |
| RSDegree2.lean | Rank 5, analysis-degree2-nonsymmetric.md | 16 | 12 | 1 (+3 uncounted) | **Lemma W** (Weil bound for mixed character sums ≤ 3√ℓ). Lemma V (van der Corput), C2 (carry Fourier; piece hypotheses stated, actual pieces satisfying them unproved), F1/F2, W m = 0 case, H, C1/C1′ (`True` placeholders), Thm A (chain), Cor. A′, Thm A″, threshold 1.87×10¹⁷⁸, 𝔽_q Cor. A‴ (`True` placeholder; rate 0.0245 equality may need to be an inequality — rounding direction unverified). Proved: 0.0278 < 1/6. |
| LStar.lean | Rank 7, analysis-lstar-proof.md, analysis-rho-tightening.md | 9 | 7 | 1 (+1 uncounted) | **Super-eigenfunction inequality T_w h ≤ μ·h with a verifiable certificate** (grid + Lipschitz bridge + float64 error lemma; no Mathlib infrastructure). Full 48-mode coefficient list as `coeff48`; `superEigen48` (μ = 0.6613228); Lemma L* (‖f̂_S‖₁ ≤ 1.3226456^{m+1}); rate lower bound 0.5 − log₂(1.3226456) > 0.0965 (sorry — needs real-log bounds). Proved: 1.3226456 = 2 × 0.6613228. ρ ≤ 1.322645 unreachability recorded as comment only. |
| DLPAC0.lean | Rank 9, analysis-dlp-ac0.md, analysis-dlp-every-bit-sensitivity.md | 9 | 8 | 1 | **Weil character-sum bound (CS00 two-point) / Boppana bound as citable lemmas.** AC⁰ framework gap explicit: no circuit definition — opaque predicate `Computes d s f` as hypothesis binder; Boppana conditional on it; circuit model + LMN/Håstad flagged as framework work. CS00 Thm 5/6-not-read caveat and growing-j OPEN recorded. Proved: 1/(2−1) = 1. |
| TorusL2.lean | Rank 13, analysis-torus-general-pair-l2.md | 22 | 9 | 13 | **m-sum collapse** (`msum_collapse`, roots-of-unity orthogonality). Exact identity Σ(A−B)² = 2q(q−1)·p^r (summed + orbit forms); TV ≥ (q−1)/q², 2/9 at q = 3; HSP orbit identification with O(log p) samples (Chernoff step as explicit hypothesis). Proved: L² constants at q = 3/5/7 and composite q = 4/6/9/12; TV bounds 2/9, 4/25, 6/49. |
| FourTwirl.lean | Rank 19, analysis-4twirl-axis.md, analysis-axis-s1-neq-1.md | 16 | 12 | 4 | **Equidistribution Lemma E + Weingarten 4-twirl on U(3)** (exact S_b/S_c/S_d constants, hence (ρ,η)). Thm S3 liminf ≥ 0.0674; Cor. 9′ ≥ 0.69 at 0.0053; mean bound E[TV_b] ≥ √10/12 + reverse-Markov corollary; scaling identity Ψ_{s₁}(U,V) = Ψ(s₁U,s₁V); Thm T7 for s₁ = 2, 3; simultaneous goodness for every fixed s₁ ≠ 0; p = 7 Cantelli failure + `p7UniformGoodness` as explicit OPEN definition (no theorem claims p = 7 goodness). Strong (0.083, ≈0.999) constants noted as not claimable (need tube M1–M3). `frac_scale` partly attempted (rewrite chain written, close left as sorry). Thm11.lean/Cantelli.lean cited by file name only. |
| S4S6.lean | Rank 27, analysis-s4-bound.md, analysis-s6-bound.md | 22 | 7 | 15 | **ℤ[ω] ratio tables / fibre argument** (signed multiplicities over 1296 monomials for S₄, M(C,D) over 46656 for S₆; fibre sums ≤ 24 / ≤ 13488). S₄ exact set {252, 324, 396, 540}, TV ≥ 0.275; S₆ ≤ 30888 attained at p = 31, TV ≥ 122/1845 + 576√119/24395; 30240 bound FALSE with explicit p = 31 counterexample; S₈ OPEN only. Risk for step 2: `omega` on a real-valued goal with a disjunctive hypothesis; `cos4_sum`/`cos6_sum` use shifted angles θ − 2πm/3. |
| FPPR.lean | Rank 32, analysis-fppr-degree-of-regularity.md | 7 | 3 | 4 | **Definition of D_ff for this system / Gröbner-basis apparatus** (no Mathlib hit). D_ff = 2 (Kosters–Yeo Cor. 4.11 as cited hypothesis), D_reg = 3, 4, 4 at n = 11, 17, 23, T3 nullity; gaps 1, 2, 2 proved; PQ Assumption 1 falsified at n = 11 proved. |
| FFSChar2.lean | Rank 73, analysis-ffs-char2-quasireflexivity.md, analysis-ffs-nu-one.md | 18 | 12 | 6 | **Function-field / algebraic-geometry apparatus** (dual varieties, tangency functionals, Riemann–Roch, places/residue fields). Thm P1 proved in core style (ν | gcd(d,n), ν = 1 when gcd = 1, via `Nat.dvd_gcd`/`Nat.dvd_one`) + counterexamples E1/E2 as finite data; Lemma P1 factor-degree, Lemma 2.2, Criterion A (`True` placeholder), Thms F/G/X with (H1)/(H2) as explicit hypotheses, joint monodromy conditional on ν = 1, ν = 1 per-selection for gcd(d,n) > 1 as explicit OPEN. Abstract predicates (`Quasireflexive`, `Strange`, `TangencyFourIndependent`, `Dual`) flagged for step 2. |
| OneMode.lean | Rank 76, analysis-one-mode-ansatz.md, analysis-barabanov.md | 14 | 10 | 4 | **Switched super-eigenfunction inequality + Lipschitz-bridge certificate** (Lip_y ≤ 2.1091, Lip_α ≤ 1.06). One-mode inequality T_α h_q ≤ μ_q·h_q (μ_q < 1/√2), companion lemma, rate r₃ ≈ 0.007993, μ₃ = 0.703200; Barabanov 32 translates (factor 0.678), certified min g = 0.004607 > 0, q-uniform rate ρ = 1.356; Thm 3 (D = 1.5291, r = 0.0606; character-sum expectation is an explicit `E : ℕ → ℝ` placeholder variable). Proved: margin 141 ≥ 130, b₃ = 0.05/9, 2·0.678 = 1.356, 1.06/0.94 = 53/47. |
| RSSymmetric.lean | Rank 77, analysis-rs-degree2-symmetric.md | 12 | 8 | 4 | **As rank 5 — the Weil bound (Lemma W, ≤ 3√ℓ).** Header marks the file SUPERSEDED by the full degree-2 proof (rank 5). Symmetric quadratics ℓ^{−0.1304}, cubics ℓ^{−0.0885}, digit-sum mod 8/16; Lucas period; digit-sum mod 32 (k ≥ 5) explicitly OPEN. Proved: prefactor checks 22458 ≤ 22500, 34764 ≤ 34800, 5208 ≤ 5210, 7365 ≤ 7370. |
| NovoKrylov.lean | Post-ranking, analysis-gi-novo-krylov.md | 12 | 9 | 3 | **Weisfeiler–Leman framework** (for the 2-WL determination half). Krylov ≡ closed-walk counts (via concrete `powEntry`/`closedWalkSeq`); determined by 2-WL (∃ f, (A^k)_{vv} = f(wl2(v,v), k)); strictly weaker via 34-vertex Arvind Thm 17 witness (102 vs 67, `decide`); SRG/CFI(K4) identical-Krylov; no canonical start; QSVT polynomial lemma; quantum adds nothing; Smith blocks k-boson walks. Several statements are `True` placeholders pending definitions — flagged for step 2. |
| R2Width.lean | Post-ranking, analysis-jones-r2-width.md | 8 | 4 | 4 | **Graph-theory / treewidth + knot-theory framework.** Treewidth ≥ (m−4)/4 for highly twisted plats, de Mesmay Thm 3.7 taken as explicit opaque hypothesis `DeMesmayThm37` (not claimed as proved); tensor-network cost exp(Ω(g)); bridge to classical time explicitly OPEN with the torus-knot falsifier (Rosso–Jones); rank-width of plat Tait graphs explicitly OPEN. Proved: torus lower bound, width-bound values (1, 2, 0), width-does-not-imply-hardness via the `torusKnot` datum. |

## Existing drafts (not ours to rewrite; referenced only)

- `LeanFormalization/Thm11.lean` — Theorem 11 full draft, `import Mathlib`, NOT compiled, NOT imported by project root.
- `LeanFormalization/Cantelli.lean` — Cantelli finite-form full draft, `import Mathlib`, NOT compiled, NOT imported by project root.
- `LeanFormalization/Basic.lean` — `def hello := "world"` only.
- `~/workspace/bqp-bpp/lean-r1iv/` — 50 theorems, core Lean, compiled, no sorry (R1-iv/R1-ii core; NOT duplicated here).

## Scale / feasibility concerns (from the writers; step 2 to confirm)

- Core `decide` on the largest literals should be kernel-feasible (binary
  bignum arithmetic) but is the heaviest work: φ⁹⁹/φ¹⁹⁹ (~2000–4100-bit
  numbers), 2^6144, the 256·257¹¹ exact leaf count (~10³³). Fallback if the
  kernel is slow: keep only the power-of-two sandwiches, drop exact literals.
- CoreRank30 `omega` steps combining hypotheses over nonlinear atoms are
  the main step-2 risk; CoreJones `xor` on Bool / `decide` over
  `∀ c0 c1 c2 : Bool` and lemma names `Nat.add_mul`, `Nat.mul_le_mul_left`,
  `Nat.pow_two` need checking.
- Mathlib-draft tactic calls, lemma names, casts, and elaboration
  (`norm_num`/`decide`/`omega` uses, `Finset` sum syntax, `Filter.liminf`,
  `Complex.abs`, `Int.fract`, `Real.logb`/`Real.rpow`, `Polynomial.degree`,
  `∑` notation in `powEntry`, `Nat.dvd_gcd`/`Nat.dvd_one` names) are all
  UNCHECKED against Lean 4.36.0 / Mathlib — step 2 must `#check` names and
  compile each file.
- Placeholder devices to revisit in step 2: `True` placeholders (Lemma D1,
  Lemma C1/C1′, 𝔽_q corollaries, pairing-recursion step, Criterion A, joint
  monodromy, several NovoKrylov statements); `E : ℕ → ℝ` expectation
  variables (OneMode, RSSymmetric); opaque hypothesis variables
  (`KostersYeoCor411`, `DeMesmayThm37`, `hShoup`/`hShoupBB` — the last two
  are deliberate, Shoup as hypothesis); abstract predicates in FFSChar2.
- `s4_bound` uses `omega` on a real-valued goal with a disjunctive
  hypothesis; `frac_scale`'s rewrite chain may not close the goal;
  `s4_reduction` is a trivial restatement of its hypothesis (counts as
  "proved" only formally).

## What was NOT verified

- NOTHING was compiled. No statement, tactic call, lemma name, cast, or
  elaboration in any of the 17 files has been checked against Lean 4.36.0
  or Mathlib. All "proved" counts are the writers' best judgement.
- The core numeric identities (sandwiches, exact leaf counts, φ powers,
  R-values, δ₁² bounds) were independently verified in Python by the core
  writer before writing; the proof scripts (`omega`/`decide`/`rw` chains)
  are best judgement only and await step-2 compilation.
- The (b) column judgements (what needs Mathlib, first missing lemmas) are
  the BACKLOG's assessments as cited in each file header, not verified
  formalization attempts.
- Real-valued statements (rates, μ_q, certified minima, thresholds) are
  recorded as stated from the notes, with rounded table values flagged as
  rounded where applicable; no real computation was verified in Lean.
- The writers did not re-read primary external sources (Kuperberg,
  Aaronson, Beals et al., Shoup, de Mesmay, etc.); statements relying on
  them are as the notes cite them, including the notes' own caveats.
- The Mathlib fetch running in the background was assumed NOT to have
  succeeded; no file depends on it having succeeded.

## Files

All under `~/workspace/lean-formalization/LeanFormalization/DLP/`:
CoreJones.lean, CoreRank30.lean, CoreRank31.lean, CoreRank75.lean,
DLPAC0.lean, FFSChar2.lean, FPPR.lean, FourTwirl.lean, LStar.lean,
NovoKrylov.lean, OneMode.lean, R2Width.lean, RSDegree2.lean,
RSDegree3.lean, RSSymmetric.lean, S4S6.lean, TorusL2.lean, LEDGER.md.

Nothing outside `DLP/` was modified. `LeanFormalization.lean`,
`lakefile.toml`, `lean-toolchain`, `.lake/`, `BACKLOG.md`, `Thm11.lean`,
`Cantelli.lean`, GitHub, Twitter, and the (L-rep) work were not touched.
