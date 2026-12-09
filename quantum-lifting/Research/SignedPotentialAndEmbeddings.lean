import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# SignedPotentialAndEmbeddings.lean
Formalizes the load-bearing algebraic cores of the signed-adversary potential and
non-product QIC direct-sum embedding audit:
1. `signed_functional_unbounded`: Unboundedness under any negative eigenvalue a + u * b < 0.
2. `signed_split_loses_monotonicity`: Δ₊ - Δ₋ loses nonnegativity.
3. `positive_adv_ed_gap`: (2n)³ < n⁴ for n > 8 (√(2n) < n^{2/3}).
4. `monochromatic_embedding_bs_balance`: √(c * bs) ≤ max r (c * bs / r).
-/

namespace Research.SignedPotentialAndEmbeddings

section SignedPotentialObstructions

theorem signed_functional_unbounded {a b u c : ℝ} (hneg : a + u * b < 0) (B : ℝ) :
    ∃ m : ℝ, B < 2 * c * m - (a + u * b) * m ^ 2 := by
  set d : ℝ := -(a + u * b)
  have hd : 0 < d := by linarith
  set m : ℝ := (|B| + 2 * |c| + 1) / d + 1
  refine ⟨m, ?_⟩
  have hm_gt_one : 1 < m := by
    have hfrac : 0 < (|B| + 2 * |c| + 1) / d := by positivity
    linarith
  have hdm : d * m = |B| + 2 * |c| + 1 + d := by
    dsimp [m]
    field_simp
  have hc_ge : -|c| ≤ c := neg_abs_le c
  have hB_le : B ≤ |B| := le_abs_self B
  have hlin : |B| + 1 < d * m + 2 * c := by linarith
  have hlin_pos : 0 < d * m + 2 * c := by
    have : 0 ≤ |B| := abs_nonneg B
    linarith
  have hprod : |B| + 1 < m * (d * m + 2 * c) := by nlinarith
  have hrew : 2 * c * m - (a + u * b) * m ^ 2 = m * (d * m + 2 * c) := by
    dsimp [d]
    ring
  rw [hrew]
  linarith

theorem signed_split_loses_monotonicity :
    ∃ d_pos d_neg : ℝ, 0 ≤ d_pos ∧ 0 ≤ d_neg ∧ d_pos - d_neg < 0 := by
  exact ⟨1, 2, by norm_num, by norm_num, by norm_num⟩

theorem positive_adv_ed_gap {n : ℝ} (hn : 8 < n) :
    (2 * n) ^ 3 < n ^ 4 := by
  have hn_pos : 0 < n := by linarith
  have h3_pos : 0 < n ^ 3 := pow_pos hn_pos 3
  have hrew : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
  have h4 : n ^ 4 = n * n ^ 3 := by ring
  rw [hrew, h4]
  nlinarith

end SignedPotentialObstructions

section MonochromaticEmbeddingCeiling

theorem monochromatic_embedding_bs_balance {r c bs : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hbs : 0 ≤ bs) :
    Real.sqrt (c * bs) ≤ max r (c * bs / r) := by
  have hcb : 0 ≤ c * bs := mul_nonneg hc hbs
  by_cases h : Real.sqrt (c * bs) ≤ r
  · exact le_trans h (le_max_left _ _)
  · push Not at h
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ hr]
    have hsq : Real.sqrt (c * bs) * r ≤ Real.sqrt (c * bs) * Real.sqrt (c * bs) :=
      mul_le_mul_of_nonneg_left (le_of_lt h) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt hcb] at hsq

end MonochromaticEmbeddingCeiling

end Research.SignedPotentialAndEmbeddings
