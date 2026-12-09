import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# QSZKLiftingCore.lean
Formalizes the load-bearing algebraic and metric cores of QSZK / QD lifting:
1. `qszk_to_qd_exact_margin`: Exact constant-free core of QD(f) ≤ QSZK(f).
2. `pure_state_trace_dist_iff_fidelity`: √(1 - F) ≥ 1/6 ↔ F ≤ 35/36.
3. `kremer_reduced_state_psd`: ρ_{x,y}^{(B)} = B(y) A(x) B(y)† is PSD.
-/

namespace Research.QSZKLiftingCore

section QSZK_to_QD_Exact

theorem qszk_to_qd_exact_margin {α : Type*} (d : α → α → ℝ)
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    {ρx σx ρy σy : α}
    (h1 : (2 : ℝ) / 3 ≤ d ρx σx)
    (h0 : d ρy σy ≤ 1 / 3) :
    (1 : ℝ) / 6 ≤ (1 / 2) * (d ρx ρy + d σx σy) := by
  have hstep1 : d ρx σx ≤ d ρx ρy + d ρy σx := htri ρx ρy σx
  have hstep2 : d ρy σx ≤ d ρy σy + d σy σx := htri ρy σy σx
  have hswap : d σy σx = d σx σy := hsym σy σx
  linarith

theorem pure_state_trace_dist_iff_fidelity {F : ℝ} (hF1 : F ≤ 1) :
    (1 : ℝ) / 6 ≤ Real.sqrt (1 - F) ↔ F ≤ 35 / 36 := by
  have h1m : 0 ≤ 1 - F := by linarith
  constructor
  · intro h
    have hsq : ((1 : ℝ) / 6) ^ 2 ≤ Real.sqrt (1 - F) ^ 2 := by
      have hpos : (0 : ℝ) ≤ 1 / 6 := by norm_num
      nlinarith
    rw [Real.sq_sqrt h1m] at hsq
    linarith
  · intro h
    have hle : ((1 : ℝ) / 6) ^ 2 ≤ 1 - F := by linarith
    have hsqrt := Real.sqrt_le_sqrt hle
    have h16 : Real.sqrt (((1 : ℝ) / 6) ^ 2) = 1 / 6 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith

end QSZK_to_QD_Exact

section KremerReducedStatePSD

theorem kremer_reduced_state_psd {d r : ℕ}
    (A : Fin r → Fin r → ℂ) (B : Fin d → Fin r → ℂ)
    (hA : ∀ u : Fin r → ℂ,
      0 ≤ (∑ m : Fin r, ∑ m' : Fin r, (starRingEnd ℂ) (u m) * A m m' * u m').re)
    (v : Fin d → ℂ) :
    0 ≤ (∑ i : Fin d, ∑ j : Fin d,
      (starRingEnd ℂ) (v i) *
        (∑ m : Fin r, ∑ m' : Fin r, B i m * A m m' * (starRingEnd ℂ) (B j m')) * v j).re := by
  let u : Fin r → ℂ := fun m => ∑ j : Fin d, (starRingEnd ℂ) (B j m) * v j
  have hu : 0 ≤ (∑ m : Fin r, ∑ m' : Fin r, (starRingEnd ℂ) (u m) * A m m' * u m').re := hA u
  have hident :
      (∑ i : Fin d, ∑ j : Fin d,
        (starRingEnd ℂ) (v i) *
          (∑ m : Fin r, ∑ m' : Fin r, B i m * A m m' * (starRingEnd ℂ) (B j m')) * v j) =
        ∑ m : Fin r, ∑ m' : Fin r, (starRingEnd ℂ) (u m) * A m m' * u m' := by
    have hconj : ∀ m : Fin r,
        (starRingEnd ℂ) (u m) = ∑ i : Fin d, B i m * (starRingEnd ℂ) (v i) := by
      intro m
      dsimp [u]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_mul, RingHomCompTriple.comp_apply]
      simp [mul_comm]
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          (starRingEnd ℂ) (v i) *
            (∑ m : Fin r, ∑ m' : Fin r, B i m * A m m' * (starRingEnd ℂ) (B j m')) * v j
        = ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin r, ∑ m' : Fin r,
            (B i m * (starRingEnd ℂ) (v i)) * A m m' * ((starRingEnd ℂ) (B j m') * v j) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m' _
            ring
      _ = ∑ m : Fin r, ∑ m' : Fin r, ∑ i : Fin d, ∑ j : Fin d,
            (B i m * (starRingEnd ℂ) (v i)) * A m m' * ((starRingEnd ℂ) (B j m') * v j) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext m
              rw [Finset.sum_comm]
              arg 2; ext i
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext m
              rw [Finset.sum_comm]
      _ = ∑ m : Fin r, ∑ m' : Fin r, (starRingEnd ℂ) (u m) * A m m' * u m' := by
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro m' _
            rw [hconj m]
            dsimp [u]
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
  rw [hident]
  exact hu

end KremerReducedStatePSD

-- Related external results (not assumed by any theorem in this file):
--   Watrous_2009_QSD_Complete_QSZK
--   BenDavidKothari_2019_QSZK_LiftingReduction

end Research.QSZKLiftingCore
