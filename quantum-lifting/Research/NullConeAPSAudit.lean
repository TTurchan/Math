import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# NullConeAPSAudit.lean
Formalizes three load-bearing algebraic cores of the Null-Cone / APS audit:
1. `aps_witness_no_exact_zero` & `aps_witness_approx_zero`: f₁(x,y) = x, f₂(x,y) = xy - 1.
2. `mrv_no_pos_val_root_of_c0_max`: Non-archimedean valuation core of MRV_k.
3. `sl2_capacity_lower_bound`: 2|ad - bc| ≤ a² + b² + c² + d².
-/

namespace Research.NullConeAPSAudit

section APS_vs_HN_Witness

theorem aps_witness_no_exact_zero :
    ¬ ∃ x y : ℝ, x = 0 ∧ x * y - 1 = 0 := by
  rintro ⟨x, y, hx, hxy⟩
  rw [hx] at hxy
  norm_num at hxy

theorem aps_witness_approx_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y : ℝ, |x| ≤ δ ∧ x * y - 1 = 0 := by
  refine ⟨δ, δ⁻¹, ?_, ?_⟩
  · rw [abs_of_pos hδ]
  · rw [mul_inv_cancel₀ (ne_of_gt hδ), sub_self]

end APS_vs_HN_Witness

section ResultantValuationCore

private lemma ultra_sum_lt {ι K : Type*} [AddCommGroup K]
    (nrm : K → ℝ) (hzero : nrm 0 = 0)
    (hultra : ∀ x y, nrm (x + y) ≤ max (nrm x) (nrm y))
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 < B)
    (hlt : ∀ i ∈ s, nrm (f i) < B) :
    nrm (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [hzero] using hB
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt : nrm (f a) < B := hlt a (Finset.mem_insert_self a t)
    have ht_lt : nrm (∑ i ∈ t, f i) < B :=
      ih (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
    exact lt_of_le_of_lt (hultra _ _) (max_lt ha_lt ht_lt)

theorem mrv_no_pos_val_root_of_c0_max {K : Type*} [CommRing K]
    (nrm : K → ℝ)
    (hnn : ∀ x, 0 ≤ nrm x)
    (hzero : nrm 0 = 0)
    (hneg : ∀ x, nrm (-x) = nrm x)
    (hultra : ∀ x y, nrm (x + y) ≤ max (nrm x) (nrm y))
    (hmul : ∀ x y, nrm (x * y) = nrm x * nrm y)
    (c0 α : K) (c : ℕ → K) (D : ℕ)
    (hc0 : 0 < nrm c0) (hα : nrm α < 1)
    (hdom : ∀ i ∈ Finset.Icc 1 D, nrm (c i) ≤ nrm c0) :
    c0 + ∑ i ∈ Finset.Icc 1 D, c i * α ^ i ≠ 0 := by
  have hpow : ∀ k : ℕ, 1 ≤ k → nrm (α ^ k) ≤ nrm α := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      rw [pow_succ, hmul]
      have h1 : nrm (α ^ m) * nrm α ≤ nrm α * nrm α :=
        mul_le_mul_of_nonneg_right ih (hnn α)
      have h2 : nrm α * nrm α ≤ nrm α * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hα) (hnn α)
      linarith
  have hterms : ∀ i ∈ Finset.Icc 1 D, nrm (c i * α ^ i) < nrm c0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hmul]
    have hci_le : nrm (c i) ≤ nrm c0 := hdom i hi
    have hαi_le : nrm (α ^ i) ≤ nrm α := hpow i hi1
    have h1 : nrm (c i) * nrm (α ^ i) ≤ nrm c0 * nrm α :=
      mul_le_mul hci_le hαi_le (hnn _) (le_of_lt hc0)
    have h2 : nrm c0 * nrm α < nrm c0 * 1 := mul_lt_mul_of_pos_left hα hc0
    linarith
  have hsum_lt : nrm (∑ i ∈ Finset.Icc 1 D, c i * α ^ i) < nrm c0 :=
    ultra_sum_lt nrm hzero hultra hc0 hterms
  intro hroot
  have heq : c0 = -(∑ i ∈ Finset.Icc 1 D, c i * α ^ i) := eq_neg_of_add_eq_zero_left hroot
  have hnrm_eq : nrm c0 = nrm (∑ i ∈ Finset.Icc 1 D, c i * α ^ i) := by
    rw [heq, hneg]
  linarith

end ResultantValuationCore

section SL2_CapacityCore

theorem sl2_capacity_lower_bound (a b c d : ℝ) :
    2 * |a * d - b * c| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have h1 : 2 * (a * d - b * c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have h2 : -(2 * (a * d - b * c)) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    nlinarith [sq_nonneg (a + d), sq_nonneg (b - c)]
  rw [show 2 * |a * d - b * c| = |2 * (a * d - b * c)| by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  exact abs_le.mpr ⟨by linarith, h1⟩

end SL2_CapacityCore

-- Related external results (not assumed by any theorem in this file):
--   BSTW_2026_APS_In_CH
--   AHPS_2026_OrbitClosure_CH
--   BFGOWW_2018_TensorScaling
--   MakamWigderson_2020_SDIT_NotNullCone

end Research.NullConeAPSAudit
