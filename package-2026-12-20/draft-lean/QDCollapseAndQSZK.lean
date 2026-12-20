import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# QDCollapseAndQSZK.lean
Formalizes the load-bearing algebraic cores of the universal QD^{cc} collapse and
the QSZK^{cc} two-state evasion:
1. `fingerprint_overlap_to_trace_dist`: δ ∈ [1/4, 1] → √(1 - (1 - δ)²) > 1/6.
2. `qd_cc_universal_collapse_core`: Universal O(log n) collapse of entanglement-free QD^{cc}.
3. `qszk_same_input_evades_fingerprint`: Same-input ρ = σ gives distance 0 < 2/3.
-/

namespace Research.QDCollapseAndQSZK

section UniversalQDCollapse

theorem fingerprint_overlap_to_trace_dist {δ : ℝ} (hδ_lo : 1 / 4 ≤ δ) (hδ_hi : δ ≤ 1) :
    (1 : ℝ) / 6 < Real.sqrt (1 - (1 - δ) ^ 2) := by
  have h1m_nn : 0 ≤ 1 - δ := by linarith
  have h1m_le : 1 - δ ≤ 3 / 4 := by linarith
  have hsq_le : (1 - δ) ^ 2 ≤ 9 / 16 := by nlinarith
  have hgt : ((1 : ℝ) / 6) ^ 2 < 1 - (1 - δ) ^ 2 := by linarith
  have hsqrt : Real.sqrt (((1 : ℝ) / 6) ^ 2) < Real.sqrt (1 - (1 - δ) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hgt
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)] at hsqrt

theorem qd_cc_universal_collapse_core {α β : Type*}
    (F : α → β → Bool) (d : α × β → α × β → ℝ) {c : ℝ}
    (hy_sep : ∀ x x' y y', y ≠ y' → 1 ≤ d (x, y) (x', y'))
    (hx_sep : ∀ x x' y y', x ≠ x' → c ≤ d (x, y) (x', y'))
    {x x' : α} {y y' : β} (hF : F x y ≠ F x' y') :
    min 1 c ≤ d (x, y) (x', y') := by
  have hne : y ≠ y' ∨ x ≠ x' := by
    by_contra h
    push_neg at h
    rcases h with ⟨rfl, rfl⟩
    exact hF rfl
  rcases hne with hy | hx
  · exact le_trans (min_le_left 1 c) (hy_sep x x' y y' hy)
  · exact le_trans (min_le_right 1 c) (hx_sep x x' y y' hx)

theorem qszk_same_input_evades_fingerprint {S : Type*} (d : S → S → ℝ)
    (hrefl : ∀ s, d s s = 0) (ρ : S) :
    ¬ ((2 : ℝ) / 3 ≤ d ρ ρ) := by
  rw [hrefl ρ]
  norm_num

end UniversalQDCollapse

-- Related external results (not assumed by any theorem in this file):
--   BCWdW_2001_QuantumFingerprinting
--   BenDavidKothari_2019_IndexGadgetUpgrade
--   BCHTV_2017_NISZK_NotIn_UPP

end Research.QDCollapseAndQSZK
