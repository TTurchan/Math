import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# QSZKSecondMomentAndQ0.lean
Formalizes the load-bearing algebraic cores of:
1. `traceless_l2_le_two_D_sq` & `traceless_l2_ge_four_D_sq_div_d`: Traceless ℓ₁-vs-ℓ₂ sandwich.
2. `qszk_second_moment_gap_d_le_7` & `qszk_second_moment_holevo_lb`: 2-copy SWAP-test Ω(n) for d ≤ 7.
3. `neq_nrank_le_three_identity`: nrank(NEQ_n) ≤ 3 via (x - y)².
-/

namespace Research.QSZKSecondMomentAndQ0

section TracelessL1L2Sandwich

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht_nn : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht_nn
    have hih := ih ht_nn
    nlinarith

theorem traceless_l2_le_two_D_sq {ι : Type*} (s : Finset ι) (v : ι → ℝ) (D : ℝ)
    (htr : ∑ i ∈ s, v i = 0) (hl1 : ∑ i ∈ s, |v i| = 2 * D) :
    ∑ i ∈ s, (v i) ^ 2 ≤ 2 * D ^ 2 := by
  let p : ι → ℝ := fun i => max (v i) 0
  let n : ι → ℝ := fun i => max (-(v i)) 0
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun i _ => le_max_right _ _
  have hn_nn : ∀ i ∈ s, 0 ≤ n i := fun i _ => le_max_right _ _
  have hdiff : ∀ i, v i = p i - n i := by
    intro i; dsimp [p, n]
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -(v i))]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -(v i) ≤ 0)]; ring
  have habs : ∀ i, |v i| = p i + n i := by
    intro i; dsimp [p, n]
    rcases le_total (v i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -(v i))]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -(v i) ≤ 0)]; ring
  have hsq : ∀ i, (v i) ^ 2 = (p i) ^ 2 + (n i) ^ 2 := by
    intro i; dsimp [p, n]
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -(v i))]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -(v i) ≤ 0)]; ring
  have hsum_diff : ∑ i ∈ s, p i - ∑ i ∈ s, n i = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ i ∈ s, (p i - n i) = ∑ i ∈ s, v i := Finset.sum_congr rfl (fun i _ => (hdiff i).symm)
      _ = 0 := htr
  have hsum_add : ∑ i ∈ s, p i + ∑ i ∈ s, n i = 2 * D := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i ∈ s, (p i + n i) = ∑ i ∈ s, |v i| := Finset.sum_congr rfl (fun i _ => (habs i).symm)
      _ = 2 * D := hl1
  have hsp : ∑ i ∈ s, p i = D := by linarith
  have hsn : ∑ i ∈ s, n i = D := by linarith
  have hp2 : ∑ i ∈ s, (p i) ^ 2 ≤ (∑ i ∈ s, p i) ^ 2 := sum_sq_le_sq_sum_of_nonneg s p hp_nn
  have hn2 : ∑ i ∈ s, (n i) ^ 2 ≤ (∑ i ∈ s, n i) ^ 2 := sum_sq_le_sq_sum_of_nonneg s n hn_nn
  rw [hsp] at hp2
  rw [hsn] at hn2
  have htot : ∑ i ∈ s, (v i) ^ 2 = ∑ i ∈ s, (p i) ^ 2 + ∑ i ∈ s, (n i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsq i)
  linarith

theorem traceless_l2_ge_four_D_sq_div_d {ι : Type*} (s : Finset ι) (v : ι → ℝ) (D : ℝ)
    (hl1 : ∑ i ∈ s, |v i| = 2 * D) :
    4 * D ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (v i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (|v i| - |v j|) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (v i) ^ 2) - 2 * (∑ i ∈ s, |v i|) ^ 2 := by
    have h1 :
        ∑ i ∈ s, ∑ j ∈ s, (|v i| - |v j|) ^ 2 =
          ∑ i ∈ s, ∑ j ∈ s, ((v i) ^ 2 - 2 * (|v i| * |v j|) + (v j) ^ 2) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hi : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
      have hj : |v j| ^ 2 = (v j) ^ 2 := sq_abs (v j)
      nlinarith
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hl1] at hexp
  linarith

end TracelessL1L2Sandwich

section SecondMomentHolevoLB

theorem qszk_second_moment_gap_d_le_7 {d : ℕ} (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    2 * ((1 : ℝ) / 3) ^ 2 < 4 * ((2 : ℝ) / 3) ^ 2 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hd_le : (d : ℝ) ≤ 7 := by exact_mod_cast hd7
  rw [lt_div_iff₀ hd_pos]
  nlinarith

theorem qszk_second_moment_holevo_lb {Δ L q n : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < L) (hn : 0 < n) (hq : 0 ≤ q)
    (hpinsker : Δ ≤ 4 * Real.sqrt (L * q / n)) :
    Δ ^ 2 / (16 * L) * n ≤ q := by
  have harg_nn : 0 ≤ L * q / n := by positivity
  have hsq : Δ ^ 2 ≤ (4 * Real.sqrt (L * q / n)) ^ 2 := by nlinarith
  have hrew : (4 * Real.sqrt (L * q / n)) ^ 2 = 16 * (L * q / n) := by
    rw [mul_pow, Real.sq_sqrt harg_nn]
    norm_num
  rw [hrew] at hsq
  have h1 : Δ ^ 2 * n ≤ 16 * L * q := by
    have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hn)
    have hsimp : 16 * (L * q / n) * n = 16 * L * q := by field_simp
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * L)]
  linarith

end SecondMomentHolevoLB

section NondeterministicRankCollapse

theorem neq_nrank_le_three_identity (x y : ℝ) :
    (x - y) ^ 2 = x ^ 2 * 1 + (-2 * x) * y + 1 * y ^ 2 ∧
      ((x - y) ^ 2 = 0 ↔ x = y) := by
  constructor
  · ring
  · rw [sq_eq_zero_iff, sub_eq_zero]

end NondeterministicRankCollapse

end Research.QSZKSecondMomentAndQ0
