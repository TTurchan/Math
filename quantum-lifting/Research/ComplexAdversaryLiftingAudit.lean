import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# ComplexAdversaryLiftingAudit.lean
Formalizes the load-bearing algebraic cores of the complex-amplitude adversary & lifting audit:
1. `complex_psd_real_part_psd`: Real-part averaging preserves PSD (Adv^ℂ = Adv^±, γ₂^ℂ = γ₂^ℝ).
2. `complex_real_constraint_preserved` & `real_inner_complex_witness_eq`.
3. `global_message_adversary_collapse`: ‖Γ‖ / (2 ‖Γ‖) = 1/2.
-/

namespace Research.ComplexAdversaryLiftingAudit

section ComplexCollapseTheorem

private lemma quad_term_real_part_avg (vi vj xij : ℂ) :
    ((starRingEnd ℂ) vi * (xij.re : ℂ) * vj).re =
      (1 / 2 : ℝ) * ((starRingEnd ℂ) vi * xij * vj).re +
        (1 / 2 : ℝ) * ((starRingEnd ℂ) ((starRingEnd ℂ) vi) * xij * (starRingEnd ℂ) vj).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem complex_psd_real_part_psd {m : ℕ} (X : Fin m → Fin m → ℂ)
    (hpsd : ∀ v : Fin m → ℂ, 0 ≤ (∑ i : Fin m, ∑ j : Fin m, (starRingEnd ℂ) (v i) * X i j * v j).re)
    (v : Fin m → ℂ) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, (starRingEnd ℂ) (v i) * ((X i j).re : ℂ) * v j).re := by
  have h1 : 0 ≤ (∑ i : Fin m, ∑ j : Fin m, (starRingEnd ℂ) (v i) * X i j * v j).re := hpsd v
  have h2 :
      0 ≤ (∑ i : Fin m, ∑ j : Fin m,
        (starRingEnd ℂ) ((starRingEnd ℂ) (v i)) * X i j * (starRingEnd ℂ) (v j)).re :=
    hpsd (fun i => (starRingEnd ℂ) (v i))
  simp only [Complex.re_sum] at h1 h2 ⊢
  have hrew :
      ∑ i : Fin m, ∑ j : Fin m, ((starRingEnd ℂ) (v i) * ((X i j).re : ℂ) * v j).re =
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, ((starRingEnd ℂ) (v i) * X i j * v j).re) +
          (1 / 2 : ℝ) *
            (∑ i : Fin m, ∑ j : Fin m,
              ((starRingEnd ℂ) ((starRingEnd ℂ) (v i)) * X i j * (starRingEnd ℂ) (v j)).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    exact quad_term_real_part_avg (v i) (v j) (X i j)
  rw [hrew]
  linarith

theorem complex_real_constraint_preserved {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hsum : ∑ k ∈ s, f k = 1) :
    ∑ k ∈ s, (f k).re = 1 := by
  have h := congrArg Complex.re hsum
  simpa [Complex.re_sum] using h

end ComplexCollapseTheorem

section PrimalWitnessAndGlobalMessage

theorem real_inner_complex_witness_eq {ι : Type*} (s : Finset ι) (F : ι → ℝ) (Ψ : ι → ℂ) :
    (∑ i ∈ s, (F i : ℂ) * Ψ i).re = ∑ i ∈ s, F i * (Ψ i).re := by
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem global_message_adversary_collapse {normG : ℝ} (hpos : 0 < normG) :
    normG / (2 * normG) = 1 / 2 := by
  have hne : normG ≠ 0 := ne_of_gt hpos
  field_simp

end PrimalWitnessAndGlobalMessage

end Research.ComplexAdversaryLiftingAudit
