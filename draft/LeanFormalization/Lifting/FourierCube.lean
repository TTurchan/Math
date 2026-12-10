import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting/FourierCube.lean

Boolean-cube Fourier analysis: the Fourier layer for the Sherstov /
Lee–Zhang approximate-degree lifting core.

Citations:
* Sherstov, "The Pattern Matrix Method", ECCC TR07-100, §2–§3:
  §2 for Fourier characters, Fourier coefficients and approximate degree
  (Def 2.6), §3.3 (Thm 3.3, orthogonality principle / LP duality) and
  Cor 3.3.1 (dual polynomial).
* Lee–Zhang, arXiv:1003.1443, §2.1 (dual polynomial, Lemma 1) and §4
  (Thm 8, the lifting bound).

This file supplies only the Fourier layer. A later worker builds
`DualPolynomial.lean` and `PatternMatrix.lean` on top of the definitions
here, so the definitions below are kept exactly as specified in the task:
`char`, `fourierCoeff`, `degLE`, `ApproxDegLE`.

Conventions: functions are on the Boolean cube `Fin t → Bool`, valued in `ℝ`.
The Fourier coefficient is defined with the `2 ^ (-(t : ℤ))` normalisation,
i.e. `fourierCoeff φ S = (∑ z, φ z * char S z) / 2 ^ t`
(see `fourierCoeff_eq_div`).
-/

open scoped symmDiff

namespace Lifting

/-- The Fourier character `χ_S` on the Boolean cube: the product over
`j ∈ S` of `-1` if `z j` is true and `1` otherwise. -/
noncomputable def char {t : ℕ} (S : Finset (Fin t)) (z : Fin t → Bool) : ℝ :=
  ∏ j ∈ S, (if z j then (-1 : ℝ) else 1)

/-- The Fourier coefficient `φ̂(S) = 2 ^ (-t) * ∑ z, φ z * χ_S z`. -/
noncomputable def fourierCoeff {t : ℕ} (φ : (Fin t → Bool) → ℝ)
    (S : Finset (Fin t)) : ℝ :=
  (2 : ℝ) ^ (-(t : ℤ)) * ∑ z, φ z * char S z

/-- `φ` has Fourier degree at most `d`: all coefficients above degree `d`
vanish. -/
def degLE {t : ℕ} (φ : (Fin t → Bool) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin t), d < S.card → fourierCoeff φ S = 0

/-- `f` is `ε`-approximated by a function of Fourier degree at most `d`
(Sherstov Def 2.6 / Lee–Zhang `deg_ε`, in the `{0, 1}`-valued-function form). -/
def ApproxDegLE {t : ℕ} (ε : ℝ) (f : (Fin t → Bool) → ℝ) (d : ℕ) : Prop :=
  ∃ φ : (Fin t → Bool) → ℝ, degLE φ d ∧ ∀ z, |f z - φ z| ≤ ε

/-- The character as a product over all coordinates. -/
private theorem char_prod_univ {t : ℕ} (S : Finset (Fin t)) (z : Fin t → Bool) :
    char S z = ∏ j : Fin t, (if j ∈ S then (if z j then (-1 : ℝ) else 1) else 1) := by
  unfold char
  have h : ∏ j ∈ S, (if z j then (-1 : ℝ) else 1)
      = ∏ j ∈ Finset.univ.filter (· ∈ S), (if z j then (-1 : ℝ) else 1) := by
    congr 1
    ext j
    simp
  rw [h, Finset.prod_filter]

theorem char_empty {t : ℕ} (z : Fin t → Bool) : char (∅ : Finset (Fin t)) z = 1 := by
  simp [char]

theorem char_singleton {t : ℕ} (a : Fin t) (z : Fin t → Bool) :
    char ({a} : Finset (Fin t)) z = if z a then (-1 : ℝ) else 1 := by
  simp [char]

/-- Each character takes values in `{±1}`; in particular its absolute value is `1`. -/
theorem char_abs {t : ℕ} (S : Finset (Fin t)) (z : Fin t → Bool) :
    |char S z| = 1 := by
  induction S using Finset.induction with
  | empty => simp [char]
  | insert a S ha ih =>
      have hprod : char (insert a S) z
          = (if z a then (-1 : ℝ) else 1) * char S z := by
        simp [char, Finset.prod_insert ha]
      rw [hprod, abs_mul, ih]
      by_cases hz : z a <;> simp [hz]

theorem char_mul {t : ℕ} (S T : Finset (Fin t)) (z : Fin t → Bool) :
    char S z * char T z = char (S ∆ T) z := by
  rw [char_prod_univ S, char_prod_univ T, char_prod_univ (S ∆ T),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> by_cases hz : z j <;>
    simp [hS, hT, hz, Finset.mem_symmDiff]

/-- The sum of a character over the whole cube. -/
theorem sum_char {t : ℕ} (U : Finset (Fin t)) :
    ∑ z : Fin t → Bool, char U z = if U = ∅ then (2 : ℝ) ^ t else 0 := by
  have hstep : ∑ z : Fin t → Bool, char U z
      = ∏ j : Fin t, ∑ b : Bool,
          (if j ∈ U then (if b then (-1 : ℝ) else 1) else 1) := by
    have h1 : ∑ z : Fin t → Bool, char U z
        = ∑ z : Fin t → Bool, ∏ j : Fin t,
            (if j ∈ U then (if z j then (-1 : ℝ) else 1) else 1) :=
      Finset.sum_congr rfl (fun z _ => char_prod_univ U z)
    rw [h1]
    have h2 : (Finset.univ : Finset (Fin t → Bool))
        = Fintype.piFinset (fun _ : Fin t => (Finset.univ : Finset Bool)) :=
      Fintype.piFinset_univ.symm
    rw [show (∑ z : Fin t → Bool, ∏ j : Fin t,
        (if j ∈ U then (if z j then (-1 : ℝ) else 1) else 1))
        = ∑ z ∈ (Finset.univ : Finset (Fin t → Bool)), ∏ j : Fin t,
        (if j ∈ U then (if z j then (-1 : ℝ) else 1) else 1) from rfl]
    rw [h2]
    exact Finset.sum_prod_piFinset Finset.univ
      (fun j (b : Bool) => if j ∈ U then (if b then (-1 : ℝ) else 1) else 1)
  rw [hstep]
  have hinner : ∀ j : Fin t, (∑ b : Bool,
        (if j ∈ U then (if b then (-1 : ℝ) else 1) else 1))
      = if j ∈ U then (0 : ℝ) else 2 := by
    intro j
    by_cases hj : j ∈ U
    · simp only [hj, ite_true]
      have hbool : (∑ b : Bool, (if b then (-1 : ℝ) else 1)) = 0 := by
        rw [show (Finset.univ : Finset Bool) = {false, true} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton]
      exact hbool
    · simp only [hj, ite_false]
      simp
  rw [Finset.prod_congr rfl (fun j _ => hinner j)]
  by_cases hU : U = ∅
  · subst hU
    simp
  · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
    obtain ⟨j, hj⟩ := hne
    simp only [hU, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

/-- Orthogonality of characters. -/
theorem char_orth {t : ℕ} (S T : Finset (Fin t)) :
    ∑ z : Fin t → Bool, char S z * char T z
      = if S = T then (2 : ℝ) ^ t else 0 := by
  have h : ∑ z : Fin t → Bool, char S z * char T z
      = ∑ z : Fin t → Bool, char (S ∆ T) z :=
    Finset.sum_congr rfl (fun z _ => char_mul S T z)
  rw [h, sum_char]
  by_cases hST : S = T
  · subst hST
    simp
  · have hne : S ∆ T ≠ ∅ := by
      intro hEq
      exact hST (Finset.symmDiff_eq_empty.mp hEq)
    simp [hne, hST]

/-- `2 ^ (-t) * 2 ^ t = 1`, the normalisation identity used throughout. -/
private theorem zpow_two_mul_pow {t : ℕ} :
    (2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ t = 1 := by
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ t ≠ 0)]

private theorem pow_mul_zpow_two {t : ℕ} :
    (2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)) = 1 := by
  rw [mul_comm]
  exact zpow_two_mul_pow

/-- The `2 ^ (-t)` normalisation is division by `2 ^ t`. -/
theorem fourierCoeff_eq_div {t : ℕ} (φ : (Fin t → Bool) → ℝ)
    (S : Finset (Fin t)) :
    fourierCoeff φ S = (∑ z, φ z * char S z) / (2 : ℝ) ^ t := by
  unfold fourierCoeff
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]

/-- Summing a product over all subsets: `∑ S, ∏ j ∈ S, a j = ∏ j, (1 + a j)`. -/
private theorem sum_prod_subset {t : ℕ} (a : Fin t → ℝ) :
    ∑ S : Finset (Fin t), ∏ j ∈ S, a j = ∏ j : Fin t, (1 + a j) := by
  have huniv : (Finset.univ : Finset (Finset (Fin t))) = Finset.univ.powerset := by
    ext S
    simp
  have h := Finset.prod_add a (fun _ => (1 : ℝ)) (Finset.univ : Finset (Fin t))
  simp only [Finset.prod_const_one, mul_one] at h
  have hsum : ∑ S : Finset (Fin t), ∏ j ∈ S, a j
      = ∑ S ∈ Finset.univ.powerset, ∏ j ∈ S, a j := by
    rw [← huniv]
  rw [hsum, ← h]
  apply Finset.prod_congr rfl
  intro j _
  rw [add_comm]

/-- The dual orthogonality sum: summing `χ_S w * χ_S z` over all `S`. -/
private theorem sum_char_mul_char {t : ℕ} (w z : Fin t → Bool) :
    ∑ S : Finset (Fin t), char S w * char S z
      = if w = z then (2 : ℝ) ^ t else 0 := by
  have h1 : ∑ S : Finset (Fin t), char S w * char S z
      = ∑ S : Finset (Fin t), ∏ j ∈ S,
          ((if w j then (-1 : ℝ) else 1) * (if z j then (-1 : ℝ) else 1)) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [char, char, ← Finset.prod_mul_distrib]
  rw [h1, sum_prod_subset]
  by_cases h : w = z
  · rw [show (if w = z then (2 : ℝ) ^ t else 0) = (2 : ℝ) ^ t by simp [h]]
    subst h
    have : ∀ j : Fin t, (1 : ℝ) + (if w j then (-1 : ℝ) else 1)
        * (if w j then (-1 : ℝ) else 1) = 2 := by
      intro j
      by_cases hj : w j <;> simp [hj] <;> norm_num
    rw [Finset.prod_congr rfl (fun j _ => this j)]
    simp [Finset.prod_const, Finset.card_univ]
  · rw [show (if w = z then (2 : ℝ) ^ t else 0) = 0 by simp [h]]
    have hex : ∃ j : Fin t, w j ≠ z j := by
      by_contra hcon
      exact h (funext fun j => by
        by_contra hj
        exact hcon ⟨j, hj⟩)
    obtain ⟨j, hj⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have ha : (if w j then (-1 : ℝ) else 1) * (if z j then (-1 : ℝ) else 1)
        = -1 := by
      cases hw : w j <;> cases hz : z j <;> simp_all
    rw [ha]
    norm_num

/-- Fourier inversion. -/
theorem fourier_inversion {t : ℕ} (φ : (Fin t → Bool) → ℝ) (z : Fin t → Bool) :
    φ z = ∑ S : Finset (Fin t), fourierCoeff φ S * char S z := by
  have hRHS : ∑ S : Finset (Fin t), fourierCoeff φ S * char S z = φ z := by
    calc ∑ S : Finset (Fin t), fourierCoeff φ S * char S z
        = ∑ S : Finset (Fin t), ∑ w : Fin t → Bool,
            (2 : ℝ) ^ (-(t : ℤ)) * (φ w * char S w) * char S z := by
          apply Finset.sum_congr rfl
          intro S _
          unfold fourierCoeff
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ w : Fin t → Bool, ∑ S : Finset (Fin t),
            (2 : ℝ) ^ (-(t : ℤ)) * (φ w * char S w) * char S z :=
          Finset.sum_comm
      _ = ∑ w : Fin t → Bool, (2 : ℝ) ^ (-(t : ℤ)) * φ w *
            (∑ S : Finset (Fin t), char S w * char S z) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          ring
      _ = ∑ w : Fin t → Bool, (2 : ℝ) ^ (-(t : ℤ)) * φ w *
            (if w = z then (2 : ℝ) ^ t else 0) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [sum_char_mul_char]
      _ = ∑ w : Fin t → Bool,
            (if w = z then (2 : ℝ) ^ (-(t : ℤ)) * φ w * (2 : ℝ) ^ t else 0) := by
          apply Finset.sum_congr rfl
          intro w _
          by_cases hw : w = z <;> simp [hw]
      _ = (2 : ℝ) ^ (-(t : ℤ)) * φ z * (2 : ℝ) ^ t := by
          rw [Finset.sum_ite_eq' Finset.univ z
            (fun w => (2 : ℝ) ^ (-(t : ℤ)) * φ w * (2 : ℝ) ^ t)]
          simp
      _ = φ z := by
          calc (2 : ℝ) ^ (-(t : ℤ)) * φ z * (2 : ℝ) ^ t
              = φ z * ((2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ t) := by ring
            _ = φ z := by rw [zpow_two_mul_pow, mul_one]
  exact hRHS.symm

/-- Sherstov Prop 2.1 in the form `|φ̂(S)| ≤ 2 ^ (-t) ‖φ‖₁`. -/
theorem fourierCoeff_bound {t : ℕ} (φ : (Fin t → Bool) → ℝ)
    (S : Finset (Fin t)) :
    |fourierCoeff φ S| ≤ (2 : ℝ) ^ (-(t : ℤ)) * ∑ z, |φ z| := by
  unfold fourierCoeff
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(t : ℤ)) :=
    zpow_pos (by norm_num : (0 : ℝ) < 2) _
  rw [abs_mul, abs_of_pos hpos]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hpos)
  calc |∑ z, φ z * char S z| ≤ ∑ z, |φ z * char S z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |φ z| := by
        apply Finset.sum_congr rfl
        intro z _
        rw [abs_mul, char_abs, mul_one]

/-- Parseval's identity. -/
theorem parseval {t : ℕ} (φ : (Fin t → Bool) → ℝ) :
    ∑ z, (φ z) ^ 2 = (2 : ℝ) ^ t * ∑ S, (fourierCoeff φ S) ^ 2 := by
  have hsum : ∀ S : Finset (Fin t), ∑ z, φ z * char S z
      = (2 : ℝ) ^ t * fourierCoeff φ S := by
    intro S
    unfold fourierCoeff
    rw [← mul_assoc, pow_mul_zpow_two, one_mul]
  calc ∑ z, (φ z) ^ 2
      = ∑ z, φ z * (∑ S, fourierCoeff φ S * char S z) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [pow_two, fourier_inversion φ z]
    _ = ∑ z, ∑ S : Finset (Fin t),
          φ z * (fourierCoeff φ S * char S z) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
    _ = ∑ S : Finset (Fin t), ∑ z,
          φ z * (fourierCoeff φ S * char S z) := Finset.sum_comm
    _ = ∑ S : Finset (Fin t), fourierCoeff φ S * (∑ z, φ z * char S z) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
    _ = ∑ S : Finset (Fin t), fourierCoeff φ S *
          ((2 : ℝ) ^ t * fourierCoeff φ S) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [hsum]
    _ = (2 : ℝ) ^ t * ∑ S, (fourierCoeff φ S) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring

/-- Fourier degree is monotone in the degree bound. -/
theorem degLE_mono {t : ℕ} {φ : (Fin t → Bool) → ℝ} {d d' : ℕ}
    (h : degLE φ d) (hle : d ≤ d') : degLE φ d' := by
  intro S hS
  exact h S (lt_of_le_of_lt hle hS)

/-- The approximating function in `ApproxDegLE` has the claimed degree. -/
theorem degLE_of_approxDegLE {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ} {d : ℕ}
    (h : ApproxDegLE ε f d) :
    ∃ φ : (Fin t → Bool) → ℝ, degLE φ d ∧ ∀ z, |f z - φ z| ≤ ε :=
  h

/-- Approximate degree is monotone in the error tolerance. -/
theorem approxDegLE_mono_eps {t : ℕ} {ε ε' : ℝ} {f : (Fin t → Bool) → ℝ}
    {d : ℕ} (h : ApproxDegLE ε f d) (hle : ε ≤ ε') : ApproxDegLE ε' f d := by
  obtain ⟨φ, hdeg, happ⟩ := h
  exact ⟨φ, hdeg, fun z => le_trans (happ z) hle⟩

/-- Approximate degree is monotone in the degree bound. -/
theorem approxDegLE_mono_deg {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ}
    {d d' : ℕ} (h : ApproxDegLE ε f d) (hle : d ≤ d') : ApproxDegLE ε f d' := by
  obtain ⟨φ, hdeg, happ⟩ := h
  exact ⟨φ, degLE_mono hdeg hle, happ⟩

end Lifting
