import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Lifting

/-- Binary entropy (in bits) of a Bernoulli parameter `p`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p / Real.log 2 + (1 - p) * Real.log (1 - p) / Real.log 2)

/-- The binary entropy at `p = 1/3`, in closed form. -/
theorem binEntropy_third : binEntropy (1 / 3) = Real.log 3 / Real.log 2 - 2 / 3 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  have h2 : Real.log (1 - 1 / 3 : ℝ) = Real.log 2 - Real.log 3 := by
    have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h23, Real.log_div (by norm_num) (by norm_num)]
  unfold binEntropy
  rw [h1, h2]
  field_simp
  ring

/-- The numeric log bound: `3 < 2 ^ (5/3)`, via cubing both sides. -/
theorem three_lt_two_rpow_five_thirds : (3 : ℝ) < 2 ^ (5 / 3 : ℝ) := by
  have h27 : (27 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) = 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
  have h32 : (32 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) = 2 ^ (5 / 3 : ℝ) := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
  have hlt : (27 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) < (32 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [h27, h32] at hlt
  exact hlt

/-- `log 3 / log 2 < 5 / 3`, i.e. `log₂ 3 < 5/3`. -/
theorem log_three_div_log_two_lt : Real.log 3 / Real.log 2 < 5 / 3 := by
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ h2pos]
  have h : Real.log 3 < Real.log (2 ^ (5 / 3 : ℝ)) :=
    Real.log_lt_log (by norm_num) three_lt_two_rpow_five_thirds
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  exact h

/-- The binary entropy at `p = 1/3` is strictly below 1 (its value is ≈ 0.918). -/
theorem one_minus_binEntropy_third_pos : 0 < 1 - binEntropy (1 / 3) := by
  rw [binEntropy_third]
  linarith [log_three_div_log_two_lt]

end Lifting
