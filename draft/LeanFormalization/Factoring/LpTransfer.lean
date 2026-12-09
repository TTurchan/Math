/-
  LP → factoring: nothing transfers (rank 94).
  Source: ~/workspace/factoring/analysis-factoring-lp-transfer.md.
  Status: step 2 (2026-12-07) compiled cleanly with `lake env lean`:
  4 theorems, zero `sorry`. (Step-1 draft; the CAVEAT below still
  applies in full — only the numerical exhibit is proved as theorems.)

  CAVEAT (note §0, §7): the OpenAI strongly-polynomial LP paper is UNVERIFIED
  (four days old, no peer review, no independent check of any kind; PR merged
  64 seconds after opening; "Lean and LaTeX builds were not run for this PR";
  the Lean formalization, 1,526 files, 160,628 lines, zero `sorry`, proves only
  the rational, fixed-RAM-program version — not the headline real-coefficient
  Theorem 1 with strictly complementary optima). Every transfer verdict in the
  note is CONDITIONAL on that unproven paper. Only the numerical exhibit is
  stated as theorems here; the channel verdicts (a)–(e) are recorded in the
  comment block below and in LEDGER.md, not as Lean theorems.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-- `log₂ (2 ^ 61) = 61` exactly. -/
theorem log2_two_pow_sixty_one : Real.logb 2 ((2 : ℝ) ^ 61) = 61 := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

set_option maxRecDepth 10000

/-- Rank 94, the two-number exhibit (note §0, §4(e), §7): `2 ^ 61` (smooth)
vs `2 ^ 61 - 1` (prime, by deterministic Miller–Rabin) have `log₂`-magnitudes
within `6.3 × 10⁻¹⁹`; the note's recomputed value is `6.257 × 10⁻¹⁹`.
`log₂ (2 ^ 61) = 61` exactly; the gap is `-log₂ (1 - 2⁻⁶¹)`. -/
theorem log2_gap_pow61 :
    |Real.logb 2 ((2 : ℝ) ^ 61) - Real.logb 2 ((2 : ℝ) ^ 61 - 1)| < 6.3e-19 := by
  have hx : (0:ℝ) < (2:ℝ)^61 := by positivity
  have hx1 : (0:ℝ) < 1 - 1 / (2:ℝ)^61 := by
    have h : (1:ℝ) / (2:ℝ)^61 < 1 := by
      rw [div_lt_one hx]; norm_num
    linarith
  have hfac : (2:ℝ)^61 - 1 = (2:ℝ)^61 * (1 - 1 / (2:ℝ)^61) := by
    field_simp
  rw [hfac, Real.logb_mul (ne_of_gt hx) (ne_of_gt hx1)]
  simp only [Real.logb_pow, Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num),
    Nat.cast_ofNat, mul_one]
  have hneg : Real.logb 2 (1 - 1 / (2:ℝ)^61) < 0 := by
    rw [Real.logb_neg_iff (show (1:ℝ) < 2 by norm_num) hx1]
    have h : (0:ℝ) < 1 / (2:ℝ)^61 := by positivity
    linarith
  rw [show (61:ℝ) - (61 + Real.logb 2 (1 - 1 / (2:ℝ)^61))
        = -Real.logb 2 (1 - 1 / (2:ℝ)^61) by ring,
    abs_neg, abs_of_neg hneg]
  -- Bound `-log (1 - 2⁻⁶¹) ≤ 1 / (2⁶¹ - 1)` via `log y ≤ y - 1` at `y = 1/(1-2⁻⁶¹)`.
  have hlog : -Real.log (1 - 1 / (2:ℝ)^61) ≤ 1 / ((2:ℝ)^61 - 1) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < 1 / (1 - 1 / (2:ℝ)^61) by positivity)
    rw [one_div, Real.log_inv] at h
    have e : (1 - 1 / (2:ℝ)^61)⁻¹ - 1 = 1 / ((2:ℝ)^61 - 1) := by
      field_simp
      ring
    rwa [e] at h
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : -Real.logb 2 (1 - 1 / (2:ℝ)^61)
      ≤ (1 / ((2:ℝ)^61 - 1)) / Real.log 2 := by
    have h1 : -Real.logb 2 (1 - 1 / (2:ℝ)^61)
        = (-Real.log (1 - 1 / (2:ℝ)^61)) / Real.log 2 := by
      rw [show Real.logb 2 (1 - 1 / (2:ℝ)^61)
          = Real.log (1 - 1 / (2:ℝ)^61) / Real.log 2 from rfl, neg_div]
    rw [h1]
    exact div_le_div_of_nonneg_right hlog hlog2.le
  have h2 : (1 / ((2:ℝ)^61 - 1)) / Real.log 2 < 6.3e-19 := by
    have hgt := Real.log_two_gt_d9
    rw [div_lt_iff₀ hlog2, div_lt_iff₀ (by norm_num : (0:ℝ) < (2:ℝ)^61 - 1)]
    have hnum : (1:ℝ) < 6.3e-19 * 0.6931471803 * ((2:ℝ)^61 - 1) := by norm_num
    have hle : (6.3e-19 : ℝ) * 0.6931471803 * ((2:ℝ)^61 - 1)
        ≤ 6.3e-19 * Real.log 2 * ((2:ℝ)^61 - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hgt.le (by norm_num)
    linarith
  exact hbound.trans_lt h2

/-- Rank 94, the form 1-norm bound (note §0, §4(e)): distinguishing the exhibit
pair needs a form of 1-norm `M > 1.26 × 10⁹`. The note does not show the
derivation; the scaling is `M ~ 1 / √gap` (gap `~ 2⁻⁶¹`, so `M ~ 2 ^ (61/2)
≈ 1.52 × 10⁹`). Stated as the clean inequality: with gap `6.257 × 10⁻¹⁹`,
`1 / √gap > 1.26 × 10⁹`. -/
theorem form_norm_needed :
    (1.26e9 : ℝ) < 1 / Real.sqrt 6.257e-19 := by
  have h1 : Real.sqrt (6.257e-19 : ℝ) < 7.93e-10 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7.93e-10)]
    norm_num
  have h2 : (0 : ℝ) < Real.sqrt 6.257e-19 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (7.93e-10 : ℝ) < 1 / 1.26e9 := by norm_num
  calc (1.26e9 : ℝ) = 1 / (1 / 1.26e9) := by rw [one_div_one_div]
    _ < 1 / Real.sqrt 6.257e-19 :=
        one_div_lt_one_div_of_lt h2 (h1.trans h3)

/-- Rank 94, general scaling (note §0): `M ~ 2 ^ (k / 2)` for `k`-bit numbers;
at `k = 1024` this is `~ 10 ^ 154` (`2 ^ 512 ≈ 1.34 × 10 ^ 154`), while
Theorem 4 only preserves forms of 1-norm `≤ 2K` with `K` polynomial. -/
theorem form_norm_k1024 :
    (1.34e154 : ℝ) < (2 : ℝ) ^ 512 := by
  set_option exponentiation.threshold 1024 in
  norm_num

/-
  Transfer verdicts (note §4, lines 173–206) — recorded, not formalized.
  Each channel returns "does not pay off" with a concrete reason; the headline
  "nothing transfers" is a meta-claim over the five channels, and the LP paper
  itself is unverified (see the file header), so no Lean theorem is attempted.
  (a) Integer LP / small integer solutions: Lemma 5.4 (Frank–Tardos) rounds a
  *given* real vector; it does not solve an integer linear system, find a short
  vector in a prescribed lattice, or find a small root of a polynomial. Its
  "small" vector is not small: constant `C = 2 ^ (m (m + 1)) (4M) ^ (m + 1)`,
  exponential in dimension — entries `~ 10¹⁰⁰` already at `m = 5`, `M = 10`
  (`~ 10¹³⁵` at `M = 100`).
  (b) NFS linear algebra: field mismatch is fatal — the paper works over
  ℝ/ordered fields; finite fields admit no compatible total order (`1 > 0`
  forces characteristic 0), so the machinery has no meaning over `𝔽₂`/`𝔽_p`.
  The "sparse certificate" (Thm 1(3), `|supp y| ≤ 1 + rank A`) is sparsity in
  constraint count, not a sparse solver.
  (c) Lattices: LLL is used only as a black-box subroutine, cited twice, both
  as [95], in Lemma 5.3's proof. No new SVP/CVP bound, no BKZ, enumeration, or
  sieving, nothing about factoring lattices.
  (d) Mean-payoff games / convex QP: no number-theoretic content at all.
  Theorem 11 does solve simple stochastic games (a genuine NP ∩ coNP problem,
  Condon) in polynomial time — but solving one NP ∩ coNP member says nothing
  about another.
  (e) Other lemmas: Lemma 4.1, Lemma 5.1, Theorem 2, Lemma 3.1, §9.3
  scale-counting — all about real sign patterns, log-magnitudes, and linear
  feasibility; none takes an integer, modulus, or prime as input. The one tool
  with a stated generalisation (Remark 5.5 / Theorem 4) provably preserves the
  wrong kind of information for smoothness — the §6 exhibit above.
-/
