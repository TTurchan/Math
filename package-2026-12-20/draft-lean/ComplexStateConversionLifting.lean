import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# ComplexStateConversionLifting.lean
Formalizes the load-bearing algebraic cores of complex-weight state-conversion lifting:
1. `real_sym_trace_pure_imag_hermitian_zero`: Tr(Γ A) = 0 for real sym Γ, skew A.
2. `bargmann_invariant_diagonal_gauge` & `bloch_3state_bargmann_distinct`.
3. `complex_global_message_collapse`: inner / (2 ‖Γ‖) ≤ C / 2.
-/

namespace Research.ComplexStateConversionLifting

section RealAdversaryVanishing

theorem real_sym_trace_pure_imag_hermitian_zero {m : ℕ}
    (Γ : Fin m → Fin m → ℝ) (A : Fin m → Fin m → ℂ)
    (hsym : ∀ i j, Γ i j = Γ j i)
    (hskew : ∀ i j, A i j = -A j i) :
    ∑ i : Fin m, ∑ j : Fin m, (Γ i j : ℂ) * A j i = 0 := by
  set S : ℂ := ∑ i : Fin m, ∑ j : Fin m, (Γ i j : ℂ) * A j i
  have hswap : S = -S := by
    dsimp [S]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [hsym j i, hskew i j]
    ring
  have hadd : S + S = 0 := by
    have h := congrArg (fun z : ℂ => z + S) hswap
    simpa [neg_add_cancel] using h
  have h2 : (2 : ℂ) * S = 0 := by
    calc
      (2 : ℂ) * S = S + S := by ring
      _ = 0 := hadd
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end RealAdversaryVanishing

section BargmannGaugeInvariance

theorem bargmann_invariant_diagonal_gauge {u0 u1 u2 r01 r12 r20 : ℂ}
    (hu0 : (starRingEnd ℂ) u0 * u0 = 1)
    (hu1 : (starRingEnd ℂ) u1 * u1 = 1)
    (hu2 : (starRingEnd ℂ) u2 * u2 = 1) :
    ((starRingEnd ℂ) u0 * r01 * u1) *
        ((starRingEnd ℂ) u1 * r12 * u2) *
        ((starRingEnd ℂ) u2 * r20 * u0) =
      r01 * r12 * r20 := by
  calc
    ((starRingEnd ℂ) u0 * r01 * u1) *
        ((starRingEnd ℂ) u1 * r12 * u2) *
        ((starRingEnd ℂ) u2 * r20 * u0)
      = (r01 * r12 * r20) * ((starRingEnd ℂ) u0 * u0) *
          ((starRingEnd ℂ) u1 * u1) * ((starRingEnd ℂ) u2 * u2) := by ring
    _ = r01 * r12 * r20 := by rw [hu0, hu1, hu2]; ring

theorem bloch_3state_bargmann_distinct :
    (⟨(1 : ℝ) / 4, 1 / 4⟩ : ℂ) ≠ ⟨(1 : ℝ) / 4, -(1 / 4)⟩ := by
  intro h
  have him := congrArg Complex.im h
  exact absurd him (by norm_num)

end BargmannGaugeInvariance

section ComplexGlobalMessageCollapse

theorem complex_global_message_collapse {inner normG C : ℝ}
    (hpos : 0 < normG) (hbound : inner ≤ C * normG) :
    inner / (2 * normG) ≤ C / 2 := by
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hpos) (by norm_num : (0 : ℝ) < 2)]
  linarith

end ComplexGlobalMessageCollapse

-- Related external results (not assumed by any theorem in this file):
--   LMRSS_2011_StateConversion
--   BelovsYolcu_2023_SubspaceConversion

end Research.ComplexStateConversionLifting
