import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# LasVegasGamma2AndHighDimQSZK.lean
Formalizes the load-bearing algebraic cores of:
1. `gamma2_lv_weak_duality`: Weak duality for the Las Vegas factorization norm γ₂^{LV}(F).
2. `sink_gamma2_triangle_collapse`: γ₂(SINK ∘ XOR) ≤ t.
3. `schatten_2m_threshold_shrinks`: 2^{4m-1} < 6^{2m-1} for all m ≥ 2.
4. `closeness_testing_nayak_bound`: Universal closeness-testing + Nayak inversion.
-/

namespace Research.LasVegasGamma2AndHighDimQSZK

section LasVegasGamma2Duality

private lemma lv_pointwise_min_le_mul {w p : ℝ} (hp_lo : (1 : ℝ) / 2 ≤ p) (hp_hi : p ≤ 1) :
    min ((1 / 2 : ℝ) * w) w ≤ w * p := by
  rcases le_total 0 w with hw | hw
  · have hmin : min ((1 / 2 : ℝ) * w) w = (1 / 2) * w := min_eq_left (by linarith)
    rw [hmin]
    nlinarith
  · have hmin : min ((1 / 2 : ℝ) * w) w = w := min_eq_right (by linarith)
    rw [hmin]
    nlinarith

theorem gamma2_lv_weak_duality {ι : Type*} (s : Finset ι)
    (F : ι → Bool) (P W : ι → ℝ)
    (hzero : ∀ i ∈ s, F i = false → P i = 0)
    (hone : ∀ i ∈ s, F i = true → (1 : ℝ) / 2 ≤ P i ∧ P i ≤ 1) :
    ∑ i ∈ s.filter (fun i => F i = true), min ((1 / 2 : ℝ) * W i) (W i) ≤
      ∑ i ∈ s, W i * P i := by
  have hsplit :
      ∑ i ∈ s, W i * P i =
        ∑ i ∈ s.filter (fun i => F i = true), W i * P i +
          ∑ i ∈ s.filter (fun i => ¬ (F i = true)), W i * P i := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun i => F i = true) (fun i => W i * P i)).symm
  have hzero_sum : ∑ i ∈ s.filter (fun i => ¬ (F i = true)), W i * P i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hmem : i ∈ s := (Finset.mem_filter.mp hi).1
    have hnot : ¬ (F i = true) := (Finset.mem_filter.mp hi).2
    have hfalse : F i = false := Bool.eq_false_iff.mpr hnot
    rw [hzero i hmem hfalse, mul_zero]
  rw [hsplit, hzero_sum, add_zero]
  apply Finset.sum_le_sum
  intro i hi
  have hmem : i ∈ s := (Finset.mem_filter.mp hi).1
  have htrue : F i = true := (Finset.mem_filter.mp hi).2
  rcases hone i hmem htrue with ⟨hlo, hhi⟩
  exact lv_pointwise_min_le_mul hlo hhi

theorem sink_gamma2_triangle_collapse {ι : Type*} (s : Finset ι) (a : ι → ℝ) (g : ℝ)
    (htri : g ≤ ∑ v ∈ s, a v) (hunit : ∀ v ∈ s, a v ≤ 1) :
    g ≤ (s.card : ℝ) := by
  calc
    g ≤ ∑ v ∈ s, a v := htri
    _ ≤ ∑ _v ∈ s, (1 : ℝ) := Finset.sum_le_sum hunit
    _ = (s.card : ℝ) := by simp

end LasVegasGamma2Duality

section HighDimQSZKBounds

private lemma four_pow_lt_three_pow_odd (m : ℕ) (hm : 2 ≤ m) :
    4 ^ m < 3 ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have h4 : (4 : ℕ) ^ (k + 1) = 4 ^ k * 4 := by rw [pow_succ]
    have h3 : (3 : ℕ) ^ (2 * (k + 1) - 1) = 3 ^ (2 * k - 1) * 9 := by
      have hsub : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [hsub, pow_add, show (3 : ℕ) ^ 2 = 9 by norm_num]
    rw [h4, h3]
    calc 4 ^ k * 4 < 3 ^ (2 * k - 1) * 4 :=
          mul_lt_mul_of_pos_right ih (by norm_num)
      _ ≤ 3 ^ (2 * k - 1) * 9 :=
          Nat.mul_le_mul_left _ (by norm_num)

theorem schatten_2m_threshold_shrinks (m : ℕ) (hm : 2 ≤ m) :
    2 ^ (4 * m - 1) < 6 ^ (2 * m - 1) := by
  have haux := four_pow_lt_three_pow_odd m hm
  have h2 : 2 ^ (4 * m - 1) = 2 ^ (2 * m - 1) * 4 ^ m := by
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, ← pow_add]
    congr 1
    omega
  have h6 : 6 ^ (2 * m - 1) = 2 ^ (2 * m - 1) * 3 ^ (2 * m - 1) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  rw [h2, h6]
  exact Nat.mul_lt_mul_of_pos_left haux (pow_pos (by norm_num : (0 : ℕ) < 2) _)

theorem closeness_testing_nayak_bound {n C D q : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hnayak : n ≤ C * D * q) :
    n / (C * D) ≤ q := by
  exact (div_le_iff₀ (mul_pos hC hD)).mpr (by linarith)

end HighDimQSZKBounds

end Research.LasVegasGamma2AndHighDimQSZK
