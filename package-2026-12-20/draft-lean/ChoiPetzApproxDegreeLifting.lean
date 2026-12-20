import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# ChoiPetzApproxDegreeLifting.lean
Algebraic cores of a claimed 5-Line Entanglement-Assisted
Approximate-Degree Lifting Theorem on masked IP_b^n via Choi–Petz χ².
Scope: algebraic cores only; dual witnesses, Choi-Petz quantities,
polynomials, protocols are not defined or proved here.
-/

namespace Research.ChoiPetzApproxDegreeLifting

section PartialDualMargin

theorem partial_dual_mass_lower_bound {P_D N_D : ℝ}
    (hpos : 0 < P_D - (1 / 3 : ℝ) * (P_D + N_D) - ((1 / 2 : ℝ) - N_D)) :
    (3 / 4 : ℝ) < P_D + N_D ∧ (1 / 8 : ℝ) < (1 / 6 : ℝ) * (P_D + N_D) := by
  constructor <;> linarith

end PartialDualMargin

section GeometricTailAndInversion

theorem geom_tail_le_two_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (d m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ (d + j) ≤ 2 * r ^ d := by
  have haux : ∀ m : ℕ, (1 - r) * (∑ j ∈ Finset.range m, r ^ j) = 1 - r ^ m := by
    intro k
    induction k with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_j : ∑ j ∈ Finset.range m, r ^ j ≤ 2 := by
    have h1 := haux m
    have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
    have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    nlinarith
  have hfactor : ∑ j ∈ Finset.range m, r ^ (d + j) = r ^ d * ∑ j ∈ Finset.range m, r ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact pow_add r d j
  rw [hfactor]
  have hrd : 0 ≤ r ^ d := pow_nonneg hr0 d
  nlinarith

theorem choi_petz_cs_inversion {δ D_ψ S_p r_pow : ℝ}
    (hr : 0 < r_pow) (hSp : 0 ≤ S_p)
    (hD_ub : D_ψ ≤ 2 * r_pow)
    (hcs : δ ^ 2 ≤ D_ψ * S_p) :
    2 * δ ^ 2 / r_pow ≤ 1 + 4 * S_p := by
  have h1 : δ ^ 2 ≤ (2 * r_pow) * S_p := le_trans hcs (mul_le_mul_of_nonneg_right hD_ub hSp)
  have h2 : 2 * δ ^ 2 / r_pow ≤ 4 * S_p := by
    rw [div_le_iff₀ hr]
    linarith
  linarith

theorem static_choi_petz_approx_deg_ceiling {M_pow var4 : ℝ}
    (hM : 0 ≤ M_pow) (hvar : var4 ≤ 1) :
    1 + M_pow * var4 ≤ 1 + M_pow := by
  nlinarith

end GeometricTailAndInversion

end Research.ChoiPetzApproxDegreeLifting
