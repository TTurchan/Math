import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CoherentSchmidtLifting.lean
Formalizes the load-bearing algebraic cores of the coherent / Schmidt-rank lifting audit:
1. `phase_conj_bit_normSq`, `phase_conj_fourier_sq`, `flat_spectrum_approx_schmidt_rank`.
2. `or_uniform_schmidt_collapse`: (1 - 2/2^n)² ≥ 1 - 4/2^n.
3. `osr_protocol_lower_bound`: R ≤ 4^q → log R ≤ q log 4.
-/

namespace Research.CoherentSchmidtLifting

section FlatComplexSpectrum

theorem phase_conj_bit_normSq :
    Complex.normSq (⟨(1 : ℝ) / 2, 1 / 2⟩ : ℂ) = 1 / 2 ∧
      Complex.normSq (⟨(1 : ℝ) / 2, -(1 / 2)⟩ : ℂ) = 1 / 2 := by
  constructor <;> simp [Complex.normSq_apply] <;> norm_num

theorem phase_conj_fourier_sq {k n : ℕ} (hk : k ≤ n) :
    ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ (n - k)) = (1 / 2 : ℝ) ^ n := by
  rw [← pow_add, Nat.add_sub_of_le hk]

theorem flat_spectrum_approx_schmidt_rank {r ε : ℝ} (n : ℕ)
    (hcap : (1 - ε) ^ 2 ≤ r * ((1 / 2 : ℝ) ^ n)) :
    (1 - ε) ^ 2 * (2 : ℝ) ^ n ≤ r := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul : (1 - ε) ^ 2 * (2 : ℝ) ^ n ≤ (r * ((1 / 2 : ℝ) ^ n)) * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right hcap (le_of_lt h2n)
  have hcancel : ((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hrew : (r * ((1 / 2 : ℝ) ^ n)) * (2 : ℝ) ^ n = r := by
    rw [mul_assoc, hcancel, mul_one]
  linarith

end FlatComplexSpectrum

section UniformCollapseAndOSR

theorem or_uniform_schmidt_collapse (n : ℕ) :
    1 - 4 / (2 : ℝ) ^ n ≤ (1 - 2 / (2 : ℝ) ^ n) ^ 2 := by
  have hexp : (1 - 2 / (2 : ℝ) ^ n) ^ 2
      = 1 - 4 / (2 : ℝ) ^ n + (2 / (2 : ℝ) ^ n) ^ 2 := by
    ring
  rw [hexp]
  have h := sq_nonneg (2 / (2 : ℝ) ^ n)
  linarith

theorem osr_protocol_lower_bound {R : ℝ} (q : ℕ) (hR : 0 < R) (hosr : R ≤ (4 : ℝ) ^ q) :
    Real.log R ≤ (q : ℝ) * Real.log 4 := by
  have h := Real.log_le_log hR hosr
  rwa [Real.log_pow] at h

end UniformCollapseAndOSR

-- Related external results (not assumed by any theorem in this file):
--   ASTVW_JRS_StateGenerationComplexity
--   ABT_2019_QuantumLARC_Refutation
--   BenDavid_2019_ZeroError_QSZK_Reduction

end Research.CoherentSchmidtLifting
