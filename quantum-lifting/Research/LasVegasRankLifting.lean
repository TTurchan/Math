import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LasVegasRankLifting.lean
Formalizes the load-bearing algebraic cores of entanglement-free Las Vegas rank lifting:
1. `alon_perturbed_identity_reduction`: If P_{ii} = 0 and 1/2 ≤ P_{ij} ≤ 1 (i ≠ j),
   then B = (3/4) J - P satisfies B_{ii} = 3/4 and |B_{ij}| ≤ 1/4 (Alon perturbed identity).
2. `ecc_neq_lv_matrix_bounds`: An ε-biased linear ECC with relative distance in [1/3, 2/3]
   yields P = (3/2) * (d_H / m) ∈ [1/2, 1] off-diagonal and 0 on-diagonal.
3. `one_sided_pattern_matrix_lifting_core`: Pattern-matrix duality algebra proving
   η * m^{(d+1)/2} ≤ R from η * ‖ψ‖₁ ≤ ⟨Ψ, P⟩ ≤ ‖ψ‖₁ * m^{-(d+1)/2} * R.
4. `nor_ind16_exponential_lv_lb`: At m = 16 (√m = 4), η = 2^{-(n+1)} gives
   2^{-(n+1)} * 4^n = (1/2) * 2^n, proving log₂ γ₂^{LV}(NOR_n ∘ g_{16}^n) ≥ n - 1.
-/

namespace Research.LasVegasRankLifting

section AlonAndECC

/-- Alon perturbed-identity reduction for NEQ_n:
    setting B = 3/4 - P maps diagonal 0 to 3/4 and off-diagonal [1/2, 1] to [-1/4, 1/4]. -/
theorem alon_perturbed_identity_reduction {p_diag p_off : ℝ}
    (hdiag : p_diag = 0) (hoff_lo : (1 : ℝ) / 2 ≤ p_off) (hoff_hi : p_off ≤ 1) :
    (3 : ℝ) / 4 - p_diag = 3 / 4 ∧ |(3 : ℝ) / 4 - p_off| ≤ 1 / 4 := by
  constructor
  · linarith
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- ε-biased ECC upper-bound core for rank^{LV}(NEQ_n) = O(n):
    if d_H / m ∈ [1/3, 2/3] for x ≠ y, then P = (3/2) * (d_H / m) ∈ [1/2, 1]. -/
theorem ecc_neq_lv_matrix_bounds {rel_dist : ℝ}
    (hlo : (1 : ℝ) / 3 ≤ rel_dist) (hhi : rel_dist ≤ 2 / 3) :
    (1 : ℝ) / 2 ≤ (3 / 2) * rel_dist ∧ (3 / 2) * rel_dist ≤ 1 := by
  constructor <;> linarith

end AlonAndECC

section OneSidedPatternMatrixLifting

/-- Algebraic core of the One-Sided Pattern Matrix Lifting Theorem:
    if η * norm_psi ≤ inner and inner ≤ norm_psi * inv_contr * R (with norm_psi > 0,
    contr > 0, inv_contr * contr = 1), then η * contr ≤ R. -/
theorem one_sided_pattern_matrix_lifting_core {η norm_psi inner contr inv_contr R : ℝ}
    (hpsi : 0 < norm_psi) (hcontr : 0 < contr)
    (hinv : inv_contr * contr = 1)
    (hlb : η * norm_psi ≤ inner)
    (hub : inner ≤ norm_psi * inv_contr * R) :
    η * contr ≤ R := by
  have h1 : η * norm_psi ≤ norm_psi * inv_contr * R := le_trans hlb hub
  have h2 : η ≤ inv_contr * R := by
    have hmul : norm_psi * η ≤ norm_psi * (inv_contr * R) := by linarith
    exact le_of_mul_le_mul_left hmul hpsi
  have h3 : η * contr ≤ (inv_contr * R) * contr :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt hcontr)
  have hrew : (inv_contr * R) * contr = R := by
    calc
      (inv_contr * R) * contr = (inv_contr * contr) * R := by ring
      _ = 1 * R := by rw [hinv]
      _ = R := one_mul R
  linarith

/-- Quadratic jump over deg̃(NOR_n) = Θ(√n) at gadget size m = 16 (√m = 4):
    η(NOR_n, n - 1) * (√16)^n = (1 / 2)^{n + 1} * 4^n = (1 / 2) * 2^n. -/
theorem nor_ind16_exponential_lv_lb (n : ℕ) :
    ((1 / 2 : ℝ) ^ (n + 1)) * ((4 : ℝ) ^ n) = (1 / 2 : ℝ) * ((2 : ℝ) ^ n) := by
  rw [pow_succ]
  have h4 : ((1 / 2 : ℝ) ^ n) * ((4 : ℝ) ^ n) = (2 : ℝ) ^ n := by
    rw [← mul_pow]
    congr 1
    norm_num
  calc
    (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) * (4 : ℝ) ^ n
      = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n) * ((4 : ℝ) ^ n)) := by ring
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by rw [h4]

end OneSidedPatternMatrixLifting

-- Related external results (not assumed by any theorem in this file):
--   Alon_2009_PerturbedIdentityRank: Explicit external hypothesis: Alon (2009) & Gál–Syed (ECCC 2019/006). Any N × N perturbed identity matrix (|B_{ii}| ≥ 3/4, |B_{ij}| ≤ 1/4) has rank Ω(log N).
--   Sherstov_2011_MaskedIND_SpectralNorm: Explicit external hypothesis: Sherstov (STOC 2008 / SICOMP 2011). Pattern matrix spectral contraction for masked IND_m: ‖Ψ‖₂ ≤ ‖ψ‖₁ m^{-(d+1)/2} / √(|X||Y|).

end Research.LasVegasRankLifting
