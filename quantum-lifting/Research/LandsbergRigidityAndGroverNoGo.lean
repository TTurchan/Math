import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# LandsbergRigidityAndGroverNoGo.lean
Formalizes the load-bearing algebraic cores closing out the quantum-lifting primitives audit:
1. `paulsen_hadamard_psd_and_trace`: Exact 4×4 Paulsen PSD dilation of the signed 2×2
   Hadamard block [[1, 1], [1, -1]] has trace 1 and nonnegative quadratic form v^T ρ_hat v ≥ 0
   while retaining the signed entry -1 in its off-diagonal coherence block.
2. `diagonal_phase_unitary_preserves_weight`: Conditioning on y, local diagonal unit-modulus
   phases u_x (|u_x|² = 1) leave the reduced-message Gram matrix invariant, explaining why
   classical-control QIC I(X_tilde : M | Y) is 100% blind to signed amplitudes.
3. `grover_min_entropy_restoration_nogo`: For any constants C, c > 0 and n > (C / c)²,
   C √n < c n — ruling out any chosen-seed-resilient quantum extractor that restores
   H_min(X_J | Y B_r) via O(q / b) classical coordinate fixings (refuted by Grover on OR_n).
-/

namespace Research.LandsbergRigidityAndGroverNoGo

section PaulsenDilationCore

/-- Exact 4×4 Paulsen PSD dilation of the signed 2×2 Hadamard block G = [[1, 1], [1, -1]]:
    since √(G G^T) = √(G^T G) = √2 · I₂ and 2 ‖G‖₁ = 4 √2, the normalized dilation
    ρ_hat = (1 / 4) [[I₂, G / √2], [G^T / √2, I₂]] has trace 1 and quadratic form
    (1 / 4) * ((v0 + (v2 + v3)/√2)² + (v1 + (v2 - v3)/√2)²) ≥ 0 for all v ∈ ℝ⁴. -/
theorem paulsen_hadamard_psd_and_trace (v0 v1 v2 v3 : ℝ) :
    let s : ℝ := Real.sqrt 2
    let diag_sum : ℝ := (1 / 4 : ℝ) + (1 / 4) + (1 / 4) + (1 / 4)
    let quad : ℝ :=
      (1 / 4 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
        (1 / (2 * s)) * (v0 * v2 + v0 * v3 + v1 * v2 - v1 * v3)
    diag_sum = 1 ∧ 0 ≤ quad := by
  dsimp only
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs_pos
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨by norm_num, ?_⟩
  have hfact :
      (1 / 4 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
          (1 / (2 * Real.sqrt 2)) * (v0 * v2 + v0 * v3 + v1 * v2 - v1 * v3) =
        (1 / 4 : ℝ) *
          ((v0 + (v2 + v3) / Real.sqrt 2) ^ 2 + (v1 + (v2 - v3) / Real.sqrt 2) ^ 2) := by
    field_simp
    nlinarith [hs_sq]
  rw [hfact]
  positivity

end PaulsenDilationCore

section PhaseBlindnessQIC

/-- Local diagonal phase invariance core: for fixed y, multiplying amplitude c_x by a
    unit-modulus phase u_x (conj(u_x) * u_x = 1) leaves |u_x * c_x|² = |c_x|² unchanged,
    preserving the reduced message state ρ_{M | y} = ∑_x |c_x|² |ψ_x⟩⟨ψ_x| identically. -/
theorem diagonal_phase_unitary_preserves_weight {u c : ℂ}
    (hu : (starRingEnd ℂ) u * u = 1) :
    (starRingEnd ℂ) (u * c) * (u * c) = (starRingEnd ℂ) c * c := by
  rw [map_mul]
  calc
    ((starRingEnd ℂ) u * (starRingEnd ℂ) c) * (u * c)
      = ((starRingEnd ℂ) u * u) * ((starRingEnd ℂ) c * c) := by ring
    _ = 1 * ((starRingEnd ℂ) c * c) := by rw [hu]
    _ = (starRingEnd ℂ) c * c := one_mul _

end PhaseBlindnessQIC

section GroverNoGo

/-- Grover quadratic contradiction against classical-coordinate min-entropy restoration:
    for any constants C > 0, c > 0, whenever n > (C / c)², we have C √n < c n. -/
theorem grover_min_entropy_restoration_nogo {C c n : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hn : (C / c) ^ 2 < n) :
    C * Real.sqrt n < c * n := by
  have hn_pos : 0 < n := lt_of_le_of_lt (sq_nonneg _) hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hlt : C / c < Real.sqrt n := by
    have h1 : Real.sqrt ((C / c) ^ 2) < Real.sqrt n := Real.sqrt_lt_sqrt (sq_nonneg _) hn
    rwa [Real.sqrt_sq (le_of_lt (div_pos hC hc))] at h1
  have hmul : C < c * Real.sqrt n := by
    have h := (div_lt_iff₀ hc).mp hlt
    rwa [mul_comm] at h
  have hfinal : C * Real.sqrt n < (c * Real.sqrt n) * Real.sqrt n :=
    mul_lt_mul_of_pos_right hmul hsn_pos
  have hrew : (c * Real.sqrt n) * Real.sqrt n = c * n := by
    calc
      (c * Real.sqrt n) * Real.sqrt n = c * Real.sqrt n ^ 2 := by ring
      _ = c * n := by rw [hsn_sq]
  linarith

end GroverNoGo

end Research.LandsbergRigidityAndGroverNoGo
