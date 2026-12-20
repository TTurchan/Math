import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# ABDKAdversaryAudit.lean
Formalizes the load-bearing algebraic cores of Anshu–Ben-David–Kundu (CCC 2021, arXiv:2012.03415):
1. `min_le_sqrt_mul` & `sum_min_le_sum_sqrt`: Adv^+(f) ≤ CAdv(f).
2. `abdk_quadratic_relation_core`: CAdv(f) ≤ 2 · Adv^+(f)² universally.
3. `abdk_bounded_round_sherstov_ceiling`: √(c A) ≤ √(c C) · d.
-/

namespace Research.ABDKAdversaryAudit

section MinimaxAdversaryEquivalence

theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hmin_nn : 0 ≤ min a b := le_min ha hb
  rw [← Real.sqrt_sq hmin_nn]
  apply Real.sqrt_le_sqrt
  have h1 : min a b ≤ a := min_le_left a b
  have h2 : min a b ≤ b := min_le_right a b
  nlinarith

theorem sum_min_le_sum_sqrt {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i) :
    ∑ i ∈ S, min (p i) (q i) ≤ ∑ i ∈ S, Real.sqrt (p i * q i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact min_le_sqrt_mul (hp i hi) (hq i hi)

private lemma finset_cauchy_schwarz_sq {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp :
      ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2)) - 2 * (∑ i ∈ S, a i * b i) ^ 2 := by
    have h1 :
        ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
          ∑ i ∈ S, ∑ j ∈ S,
            ((a i) ^ 2 * (b j) ^ 2 - 2 * ((a i * b i) * (a j * b j)) + (a j) ^ 2 * (b i) ^ 2) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem abdk_quadratic_relation_core {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hp_sum : ∑ i ∈ S, p i ≤ 1) (hq_sum : ∑ i ∈ S, q i ≤ 1) :
    (∑ i ∈ S, Real.sqrt (p i * q i)) ^ 2 ≤ 2 * ∑ i ∈ S, min (p i) (q i) := by
  let a : ι → ℝ := fun i => Real.sqrt (min (p i) (q i))
  let b : ι → ℝ := fun i => Real.sqrt (max (p i) (q i))
  have hprod : ∑ i ∈ S, Real.sqrt (p i * q i) = ∑ i ∈ S, a i * b i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a, b]
    rw [← Real.sqrt_mul (le_min (hp i hi) (hq i hi))]
    congr 1
    rcases le_total (p i) (q i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]
  rw [hprod]
  have hcs := finset_cauchy_schwarz_sq S a b
  have ha2 : ∑ i ∈ S, (a i) ^ 2 = ∑ i ∈ S, min (p i) (q i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (le_min (hp i hi) (hq i hi))
  have hb2 : ∑ i ∈ S, (b i) ^ 2 = ∑ i ∈ S, max (p i) (q i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (le_trans (hp i hi) (le_max_left _ _))
  have hmax_le : ∑ i ∈ S, max (p i) (q i) ≤ 2 := by
    have hpt : ∑ i ∈ S, max (p i) (q i) ≤ ∑ i ∈ S, (p i + q i) := by
      apply Finset.sum_le_sum
      intro i hi
      rcases le_total (p i) (q i) with hle | hle
      · rw [max_eq_right hle]; linarith [hp i hi]
      · rw [max_eq_left hle]; linarith [hq i hi]
    rw [Finset.sum_add_distrib] at hpt
    linarith
  have hmin_nn : 0 ≤ ∑ i ∈ S, min (p i) (q i) :=
    Finset.sum_nonneg (fun i hi => le_min (hp i hi) (hq i hi))
  rw [ha2, hb2] at hcs
  nlinarith

end MinimaxAdversaryEquivalence

section BoundedRoundCeiling

theorem abdk_bounded_round_sherstov_ceiling {A d c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hd : 0 ≤ d) (hdeg : A ≤ C * d ^ 2) :
    Real.sqrt (c * A) ≤ Real.sqrt (c * C) * d := by
  have hmul : c * A ≤ (c * C) * d ^ 2 := by nlinarith
  have h1 : Real.sqrt (c * A) ≤ Real.sqrt ((c * C) * d ^ 2) := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (mul_nonneg hc hC), Real.sqrt_sq hd] at h1
  exact h1

end BoundedRoundCeiling

-- Related external results (not assumed by any theorem in this file):
--   ABDK_2021_MainTheorems
--   BCS_2012_Active2PCInsecurity

end Research.ABDKAdversaryAudit
