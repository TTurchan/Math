import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# DLP_Q5_TorusHSP.lean
Formalizes the load-bearing arithmetic and algebraic cores of the q = 5 torus HSP
simultaneous-goodness proof on U(5):
1. `u5_vol_from_spheres` & `m3_q5_tube_constant`: Exact Frobenius volume
   Vol_F(U(5)) = (1024 / 9) π¹⁵ and Heintze–Karcher global tube constant 1 / 53760.
2. `five_cycle_cs_dist1` & `five_cycle_cs_dist2`: Exact 5-cycle Cauchy–Schwarz bounds
   Σ_{i=0}^4 (x_i - x_{i-1})² ≥ (5/6) (x_p - x_q)² for all pairs on C₅.
3. `q5_caseA_mon_bound`: Case A (r_min ≤ 1/4) bound (5/3) b² (a - c)² ≥ (1/127) (2(1 - a)).
4. `sin_five_sq_ge_nine_sin_sq`: 5-fold angle bound 9 sin²(x) ≤ sin²(5x) for cos²(x) ≥ 9/10.
5. `q5_orthog_mixing_sq_lb`: Row-orthogonality lift (1/√5 ≤ δ₀ + δ₁ → 1/10 ≤ δ₀² + δ₁²).
-/

namespace Research.DLP_Q5_TorusHSP

section U5_VolumeAndM3

/-- Exact Frobenius volume recursion up to U(5): Vol_F(U(5)) = (1024 / 9) π¹⁵. -/
theorem u5_vol_from_spheres :
    let vU1 : ℝ := 2 * Real.pi
    let vU2 : ℝ := 2 * (2 * Real.pi ^ 2) * vU1
    let vU3 : ℝ := 4 * (Real.pi ^ 3) * vU2
    let vU4 : ℝ := 8 * (Real.pi ^ 4 / 3) * vU3
    let vU5 : ℝ := 16 * (Real.pi ^ 5 / 12) * vU4
    vU4 = (256 / 3) * Real.pi ^ 10 ∧ vU5 = (1024 / 9) * Real.pi ^ 15 := by
  dsimp only
  constructor <;> ring

/-- Exact M3 tube constant on U(5): 240 components of T⁵ (vol 32π⁵) × 20-ball (π¹⁰ ρ²⁰ / 10!)
    divided by Vol_F(U(5)) = (1024/9) π¹⁵ equals (1 / 53760) ρ²⁰ identically. -/
theorem m3_q5_tube_constant (ρ : ℝ) :
    240 * (((2 * Real.pi) ^ 5 * (Real.pi ^ 10 / 3628800 * ρ ^ 20)) /
      ((1024 / 9) * Real.pi ^ 15)) = (1 / 53760) * ρ ^ 20 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end U5_VolumeAndM3

section FiveCycleAndCaseA

/-- 5-cycle Cauchy–Schwarz for distance-1 pair (x₀, x₁): sum ≥ (5/4)(x₀ - x₁)² ≥ (5/6)(x₀ - x₁)². -/
theorem five_cycle_cs_dist1 (x0 x1 x2 x3 x4 : ℝ) :
    (5 : ℝ) / 6 * (x0 - x1) ^ 2 ≤
      (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x4) ^ 2 + (x4 - x0) ^ 2 := by
  nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg (x2 - x3),
    sq_nonneg (x3 - x4), sq_nonneg (x4 - x0)]

/-- 5-cycle Cauchy–Schwarz for distance-2 pair (x₀, x₂): sum ≥ (5/6)(x₀ - x₂)² (sharp). -/
theorem five_cycle_cs_dist2 (x0 x1 x2 x3 x4 : ℝ) :
    (5 : ℝ) / 6 * (x0 - x2) ^ 2 ≤
      (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x4) ^ 2 + (x4 - x0) ^ 2 := by
  have hpath1 : (1 : ℝ) / 2 * (x0 - x2) ^ 2 ≤ (x0 - x1) ^ 2 + (x1 - x2) ^ 2 := by
    nlinarith [sq_nonneg ((x0 - x1) - (x1 - x2))]
  have hpath2 : (1 : ℝ) / 3 * (x0 - x2) ^ 2 ≤
      (x2 - x3) ^ 2 + (x3 - x4) ^ 2 + (x4 - x0) ^ 2 := by
    nlinarith [sq_nonneg ((x2 - x3) - (x3 - x4)),
      sq_nonneg ((x3 - x4) - (x4 - x0)),
      sq_nonneg ((x4 - x0) - (x2 - x3))]
  linarith

/-- Case A bound for q = 5 (r_min ≤ 1/4):
    if a ≥ b ≥ c ≥ 0, a² + 4 b² ≥ 1, and c ≤ 1/4, then (5/3) b² (a - c)² ≥ (1/127) (2(1 - a)). -/
theorem q5_caseA_mon_bound {a b c : ℝ}
    (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hnorm : 1 ≤ a ^ 2 + 4 * b ^ 2) (hc_le : c ≤ 1 / 4) :
    (1 : ℝ) / 127 * (2 * (1 - a)) ≤ (5 / 3) * b ^ 2 * (a - c) ^ 2 := by
  have ha0 : 0 ≤ a := le_trans hc0 (le_trans hcb hba)
  have hb0 : 0 ≤ b := le_trans hc0 hcb
  have h5a2 : 1 ≤ 5 * a ^ 2 := by nlinarith
  have ha_gt : (4 : ℝ) / 9 < a := by nlinarith
  have hdiff : (7 : ℝ) / 36 < a - c := by linarith
  have hdiff_sq : (49 : ℝ) / 1296 ≤ (a - c) ^ 2 := by nlinarith
  have h1ma : 2 * (1 - a) ≤ 8 * b ^ 2 := by nlinarith
  have hb2_nn : 0 ≤ b ^ 2 := sq_nonneg b
  nlinarith

end FiveCycleAndCaseA

section CaseB_AndLift

/-- 5-fold angle inequality for Case B: whenever cos²(x) ≥ 9/10 (which holds on |x| ≤ π/10),
    we have 9 sin²(x) ≤ sin²(5x). -/
theorem sin_five_sq_ge_nine_sin_sq {x : ℝ} (hcos : (9 : ℝ) / 10 ≤ Real.cos x ^ 2) :
    9 * Real.sin x ^ 2 ≤ Real.sin (5 * x) ^ 2 := by
  have hcs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hsin5 : Real.sin (5 * x) = Real.sin x * (16 * Real.cos x ^ 4 - 12 * Real.cos x ^ 2 + 1) := by
    have h5 : (5 : ℝ) * x = 2 * x + (2 * x + x) := by ring
    rw [h5, Real.sin_add, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-4 * Real.sin x * Real.cos x ^ 2) * hcs
  rw [hsin5, mul_pow]
  have hpoly : 3 ≤ 16 * Real.cos x ^ 4 - 12 * Real.cos x ^ 2 + 1 := by
    nlinarith
  have hpoly_sq : 9 ≤ (16 * Real.cos x ^ 4 - 12 * Real.cos x ^ 2 + 1) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg (Real.sin x)]

/-- Row-orthogonality mixing lower bound for U(5): if δ₀ + δ₁ ≥ 1/√5, then δ₀² + δ₁² ≥ 1/10. -/
theorem q5_orthog_mixing_sq_lb {δ0 δ1 : ℝ} (hsum : 1 / Real.sqrt 5 ≤ δ0 + δ1) :
    (1 : ℝ) / 10 ≤ δ0 ^ 2 + δ1 ^ 2 := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hsq : (1 / Real.sqrt 5) ^ 2 ≤ (δ0 + δ1) ^ 2 := by
    have hpos : 0 ≤ 1 / Real.sqrt 5 := by positivity
    nlinarith
  have hinv : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
    rw [div_pow, one_pow, hs5_sq]
  rw [hinv] at hsq
  nlinarith [sq_nonneg (δ0 - δ1)]

end CaseB_AndLift

-- Related external results (not assumed by any theorem in this file):
--   HeintzeKarcher_U5_T5: Explicit external hypothesis: Heintze–Karcher (1978, Thm 2.1) applied to T⁵ ⊂ U(5).

end Research.DLP_Q5_TorusHSP
