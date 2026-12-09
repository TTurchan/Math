import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# QuantumLiftingAudit.lean
Formalizes three load-bearing algebraic cores of the quantum query-to-communication lifting audit:
1. `gdm_duality_margin`: Generalized Discrepancy Method perturbation core.
2. `wyy_hybrid_tradeoff_dichotomy`: Wu–Yang–Yao (ICALP 2026) hybrid tradeoff split.
3. `poly_method_quartic_gap_loss`: ABK quartic separation loss d / Q ≤ 1 / (C * d³).
-/

namespace Research.QuantumLiftingAudit

section GeneralizedDiscrepancyCore

theorem gdm_duality_margin {ι : Type*} (s : Finset ι) (F P Ψ : ι → ℝ) {α ε : ℝ}
    (hcorr : α * ∑ i ∈ s, |Ψ i| ≤ ∑ i ∈ s, F i * Ψ i)
    (happrox : ∀ i ∈ s, |P i - F i| ≤ ε) :
    (α - ε) * ∑ i ∈ s, |Ψ i| ≤ ∑ i ∈ s, P i * Ψ i := by
  have hdiff : ∑ i ∈ s, (F i - P i) * Ψ i ≤ ε * ∑ i ∈ s, |Ψ i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h1 : (F i - P i) * Ψ i ≤ |(F i - P i) * Ψ i| := le_abs_self _
    have h2 : |(F i - P i) * Ψ i| = |P i - F i| * |Ψ i| := by
      rw [abs_mul, abs_sub_comm]
    have h3 : |P i - F i| * |Ψ i| ≤ ε * |Ψ i| :=
      mul_le_mul_of_nonneg_right (happrox i hi) (abs_nonneg _)
    linarith
  have hsplit : ∑ i ∈ s, F i * Ψ i - ∑ i ∈ s, P i * Ψ i = ∑ i ∈ s, (F i - P i) * Ψ i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  nlinarith

end GeneralizedDiscrepancyCore

section WuYangYaoTradeoff

theorem wyy_hybrid_tradeoff_dichotomy {c q M : ℝ}
    (hq : 0 ≤ q) (hM : 0 ≤ M) (htrade : M ≤ c + q ^ 2) :
    M / 2 ≤ c ∨ Real.sqrt (M / 2) ≤ q := by
  by_cases hc : M / 2 ≤ c
  · exact Or.inl hc
  · right
    have hq2 : M / 2 ≤ q ^ 2 := by linarith
    have hsqrt : Real.sqrt (M / 2) ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt hq2
    rwa [Real.sqrt_sq hq] at hsqrt

end WuYangYaoTradeoff

section PolynomialMethodGap

theorem poly_method_quartic_gap_loss {Q d C : ℝ}
    (hd : 0 < d) (hC : 0 < C) (hsep : C * d ^ 4 ≤ Q) :
    d / Q ≤ 1 / (C * d ^ 3) := by
  have hCd3_pos : 0 < C * d ^ 3 := by positivity
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hsep
  rw [div_le_div_iff₀ hQ_pos hCd3_pos]
  nlinarith

end PolynomialMethodGap

-- Related external results (not assumed by any theorem in this file):
--   Sherstov_2011_PatternMatrix
--   WuYangYao_2026_HybridLifting
--   WangZhang_2025_SampleToQueryLifting
--   ABK_ABKRT_DegreeQueryRelations

end Research.QuantumLiftingAudit
