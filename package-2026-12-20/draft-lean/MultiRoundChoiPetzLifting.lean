import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# MultiRoundChoiPetzLifting.lean
Algebraic/analytic cores of a claimed Arbitrary-Round Entanglement-Assisted
Quantum Lifting Theorem on masked IP_b^n (b ≥ 2) via Choi–Jamiolkowski + Petz χ²:
1. `elementary_V_exp_bound`: exp(x) ≤ 1 + V * exp(x / V) for V ∈ (0, 1], x ≥ 0.
2. `bernoulli_chi2_ref_min_ge`: p̄²/q + (1 - p̄)²/(1 - q) ≥ 1 and
   1/q + 1/(1 - q) ≥ 4 for q ∈ (0, 1).
3. `multi_round_influence_lifting_chain`: chains hypothesized
   (1 - 2 ε)² * I_f ≤ E_p and E_p * logM ≤ 2 q to yield
   (1 / 2) * (1 - 2 ε)² * logM * I_f ≤ q.

Scope: analytic/algebraic cores only. Choi states, Petz χ², protocols,
influence, Ψ_M(p), and the hypothesized bounds are not defined or proved here.
-/

namespace Research.MultiRoundChoiPetzLifting

section HypercubeDirichletMGF

/-- For V ∈ (0, 1] and x ≥ 0, Real.exp x ≤ 1 + V * Real.exp (x / V). -/
theorem elementary_V_exp_bound {V x : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1) (hx0 : 0 ≤ x) :
    Real.exp x ≤ 1 + V * Real.exp (x / V) := by
  have hVne : V ≠ 0 := ne_of_gt hV0
  rcases le_total 1 x with hx1 | hx1
  · have hdiff : 1 / V - 1 ≤ x / V - x := by
      have h1 : 0 ≤ 1 / V - 1 := by
        rw [sub_nonneg, le_div_iff₀ hV0]; linarith
      have h2 : x / V - x = x * (1 / V - 1) := by field_simp
      rw [h2]
      nlinarith
    have hexp1 : 1 / V ≤ Real.exp (1 / V - 1) := by
      have := Real.add_one_le_exp (1 / V - 1)
      linarith
    have hexp2 : Real.exp (1 / V - 1) ≤ Real.exp (x / V - x) := Real.exp_le_exp.mpr hdiff
    have hexp3 : 1 / V ≤ Real.exp (x / V) / Real.exp x := by
      rw [← Real.exp_sub]
      exact le_trans hexp1 hexp2
    have hmul : Real.exp x ≤ V * Real.exp (x / V) := by
      have hex_pos : 0 < Real.exp x := Real.exp_pos x
      rw [div_le_div_iff₀ hV0 hex_pos] at hexp3
      linarith
    linarith
  · have hlin : x / V ≤ Real.exp (x / V - 1) := by
      have := Real.add_one_le_exp (x / V - 1)
      linarith
    have hVe : Real.exp 1 * x ≤ V * Real.exp (x / V) := by
      rw [Real.exp_sub] at hlin
      have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [div_le_div_iff₀ hV0 he1_pos] at hlin
      linarith
    have hconv : Real.exp x ≤ (1 - x) * Real.exp 0 + x * Real.exp 1 := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
      simpa using h
    rw [Real.exp_zero, mul_one] at hconv
    linarith

end HypercubeDirichletMGF

section BernoulliMeasurementCollapse

/-- For q ∈ (0, 1), p_bar² / q + (1 - p_bar)² / (1 - q) ≥ 1 and
    1 / q + 1 / (1 - q) ≥ 4. -/
theorem bernoulli_chi2_ref_min_ge {q p_bar : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 : ℝ) ≤ p_bar ^ 2 / q + (1 - p_bar) ^ 2 / (1 - q) ∧
      (4 : ℝ) ≤ 1 / q + 1 / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hprod : 0 < q * (1 - q) := mul_pos hq0 h1mq
  constructor
  · have hEq :
        p_bar ^ 2 / q + (1 - p_bar) ^ 2 / (1 - q) - 1 =
          (p_bar - q) ^ 2 / (q * (1 - q)) := by
      field_simp
      ring
    have hnn : 0 ≤ (p_bar - q) ^ 2 / (q * (1 - q)) := div_nonneg (sq_nonneg _) (le_of_lt hprod)
    linarith
  · have hEq : 1 / q + 1 / (1 - q) - 4 = (1 - 2 * q) ^ 2 / (q * (1 - q)) := by
      field_simp
      ring
    have hnn : 0 ≤ (1 - 2 * q) ^ 2 / (q * (1 - q)) := div_nonneg (sq_nonneg _) (le_of_lt hprod)
    linarith

/-- Chained influence bound from hypothesized E_p bounds. -/
theorem multi_round_influence_lifting_chain {eps I_f E_p logM q : ℝ}
    (hlogM : 0 < logM)
    (hEp : (1 - 2 * eps) ^ 2 * I_f ≤ E_p)
    (hMGF : E_p * logM ≤ 2 * q) :
    (1 / 2 : ℝ) * (1 - 2 * eps) ^ 2 * logM * I_f ≤ q := by
  have h1 : ((1 - 2 * eps) ^ 2 * I_f) * logM ≤ E_p * logM :=
    mul_le_mul_of_nonneg_right hEp (le_of_lt hlogM)
  linarith

end BernoulliMeasurementCollapse

end Research.MultiRoundChoiPetzLifting
