import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# YaoZhouInfoPotential.lean
Formalizes the load-bearing algebraic cores of Yao–Zhou (arXiv:2609.39328, Sep 2026):
1. `petz_kernel_bounds_on_1_2`: 2/9 ≤ u / (1 + u)² ≤ 1/4 on [1, 2].
2. `completing_the_square_gap`: Exact quadratic variational completing-the-square identity.
3. `cauchy_schwarz_round_penalty`: (∑ f_i)² ≤ |s| * ∑ f_i².
4. `one_over_r_sqrt_ceiling`: Exact √(c n) ceiling at r = √(c n).
-/

namespace Research.YaoZhouInfoPotential

section PetzKernelBounds

theorem petz_kernel_bounds_on_1_2 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    (2 : ℝ) / 9 ≤ u / (1 + u) ^ 2 ∧ u / (1 + u) ^ 2 ≤ 1 / 4 := by
  have hden : 0 < (1 + u) ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hden]
    nlinarith
  · rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (u - 1)]

end PetzKernelBounds

section CompletingTheSquareGap

theorem completing_the_square_gap {a b c m : ℝ} (hab : 0 < a + b) :
    let m_star := c / (a + b)
    (2 * c * m_star - (a + b) * m_star ^ 2) - (2 * c * m - (a + b) * m ^ 2) =
      (a + b) * (m_star - m) ^ 2 ∧
    0 ≤ (a + b) * (m_star - m) ^ 2 := by
  intro m_star
  have hne : a + b ≠ 0 := ne_of_gt hab
  refine ⟨?_, by positivity⟩
  dsimp [m_star]
  field_simp
  ring

end CompletingTheSquareGap

section RoundPenaltyAndSqrtCeiling

theorem cauchy_schwarz_round_penalty {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hstep1 :
        ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
          ∑ i ∈ s, ∑ j ∈ s, ((f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hstep1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem one_over_r_sqrt_ceiling {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    let r := Real.sqrt (c * n)
    max r (c * n / r) = Real.sqrt (c * n) := by
  intro r
  have hcn_pos : 0 < c * n := mul_pos hc hn
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hcn_pos
  have hdiv : c * n / r = r := by
    rw [div_eq_iff (ne_of_gt hr_pos)]
    exact (Real.mul_self_sqrt (le_of_lt hcn_pos)).symm
  rw [hdiv, max_self]

end RoundPenaltyAndSqrtCeiling

-- Related external results (not assumed by any theorem in this file):
--   Petz_1986_ResolventRepresentation
--   YaoZhou_2026_AND_and_DISJ

end Research.YaoZhouInfoPotential
