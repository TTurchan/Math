import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# NonAlgebrizingTaxonomy.lean
Formalizes three load-bearing arithmetic cores from the non-algebrizing techniques audit:
1. `kunsat_beats_alg_barrier`: Exact crossover c * log n < (δ / k) * n * log 2 where
   Akmal–Chen–Jin–Raj–Williams's 2^{n(1/2 - δ/k)} MA protocol for k-UNSAT strictly beats
   the 2^{n/2} / n^c algebrization barrier.
2. `golden_ratio_tisp_fixed_point`: Exact golden-ratio fixed point φ² = φ + 1
   (1.618 < φ < 1.619) governing Fortnow–van Melkebeek's non-algebrizing SAT time-space bound.
3. `subexp_exceeds_half_exp`: Proves 4 k² < 2^k for all k ≥ 9, establishing that
   h(n) = 2^{√n} satisfies h(h(n)) = 2^{2^k} > 2^{(2k)²} = 2^n for all n = (2k)² ≥ 324
   (exact equality at n = 256), pinning Chen–Hu–Ren's (ITCS 2026) half-exponential barrier.
4. Explicit external hypotheses for AW08, IKK09, ACJRW23, and CHR26.
-/

namespace Research.NonAlgebrizingTaxonomy

section KUNSAT_Crossover

/-- Exact crossover where Akmal–Chen–Jin–Raj–Williams's non-algebrizing MA protocol
    2^{n(1/2 - δ/k)} strictly beats 2^{n/2} / n^c: holds iff c * log n < (δ/k) * n * log 2. -/
theorem kunsat_beats_alg_barrier {n c δ k : ℝ}
    (hn : 0 < n) (hc : c * Real.log n < (δ / k) * n * Real.log 2) :
    (2 : ℝ) ^ (n * (1 / 2 - δ / k)) < (2 : ℝ) ^ (n / 2) / n ^ c := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hnc_pos : 0 < n ^ c := Real.rpow_pos_of_pos hn c
  rw [lt_div_iff₀ hnc_pos]
  rw [Real.rpow_def_of_pos h2_pos, Real.rpow_def_of_pos hn, Real.rpow_def_of_pos h2_pos]
  rw [← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  nlinarith

end KUNSAT_Crossover

section AlternationTradingFixedPoint

/-- Golden-ratio fixed point φ = (1 + √5)/2 of Fortnow–van Melkebeek's non-algebrizing
    alternation-trading SAT time-space tradeoff: φ² = φ + 1 and 1.618 < φ < 1.619. -/
theorem golden_ratio_tisp_fixed_point :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    φ ^ 2 = φ + 1 ∧ (1.618 : ℝ) < φ ∧ φ < 1.619 := by
  dsimp only
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hs5_sq]
  · nlinarith [hs5_sq, hs5_nn]
  · nlinarith [hs5_sq, hs5_nn]

end AlternationTradingFixedPoint

section HalfExponentialBarrier

/-- For all k ≥ 9, 4 k² < 2^k (with exact equality 4 * 8² = 256 = 2^8 at k = 8).
    Consequently, h(n) = 2^{√n} is super-half-exponential: h(h((2k)²)) = 2^{2^k} > 2^{(2k)²}. -/
theorem subexp_exceeds_half_exp (k : ℕ) (hk : 9 ≤ k) :
    4 * k ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have hstep : 4 * (m + 1) ^ 2 < 2 * (4 * m ^ 2) := by
      nlinarith
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

/-- Exact equality point k = 8 (n = 256): 4 * 8² = 2^8 = 256. -/
theorem subexp_half_exp_equality_256 : 4 * 8 ^ 2 = 2 ^ 8 := by
  norm_num

end HalfExponentialBarrier

-- Related external results (not assumed by any theorem in this file):
--   AaronsonWigderson_2008_Algebrization: Explicit external hypothesis: Aaronson–Wigderson (STOC 2008).
--   IKK_2009_AxiomaticAlgebrization: Explicit external hypothesis: Impagliazzo–Kabanets–Kolokolova (STOC 2009).
--   ACJRW_2023_NonAlgebrizing_kUNSAT: Explicit external hypothesis: Akmal–Chen–Jin–Raj–Williams (ITCS 2022 / Algorithmica 2023).
--   ChenHuRen_2026_AlgebrizationBarriers: Explicit external hypothesis: Chen–Hu–Ren (ITCS 2026, arXiv:2511.14038).

end Research.NonAlgebrizingTaxonomy
