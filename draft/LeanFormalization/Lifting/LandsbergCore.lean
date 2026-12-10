import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Lifting/LandsbergCore.lean

Ported, fully proved algebraic cores from
`~/workspace/quantum-lifting/Research/LandsbergRigidityAndGroverNoGo.lean`
(statements verbatim modulo namespace; source cited above each theorem).

Corrected scope notes — read before citing these results:

* Thm 1 (`paulsen_hadamard_psd_and_trace`) is a Paulsen/PSD-dilation
  identity for the signed 2×2 Hadamard block `G = [[1, 1], [1, -1]]`,
  relevant to γ₂-style arguments: the normalized dilation
  `ρ_hat = (1/4) [[I₂, G/√2], [Gᵀ/√2, I₂]]` has trace 1 and a
  nonnegative quadratic form. Here `‖G‖₁` means the *trace norm* (sum of
  singular values): `‖G‖₁ = 2√2`, so `2‖G‖₁ = 4√2`. Nothing here proves a
  rigidity or lifting theorem by itself.
* Thm 2 (`diagonal_phase_unitary_preserves_weight`) is a narrow
  populations-only observation: a diagonal unit-modulus phase `u` leaves
  `|u * c|² = |c|²`. It does NOT show that QIC (or any information measure)
  is "100% blind to signed amplitudes": relative phases change off-diagonal
  Gram entries — `|+⟩` vs `|−⟩` are orthogonal states with identical
  Z-populations. The proved statement is only about the diagonal weights.
* Thm 3 (`grover_min_entropy_restoration_nogo`) is an elementary scaling
  fact: `C√n < c·n` whenever `n > (C/c)²`. It is NOT a proved Grover
  no-go: no OR function, extractor, or min-entropy appears in the file,
  and no such conclusion is drawn from the inequality alone.
-/

namespace Lifting

section PaulsenDilationCore

/-- Source: `LandsbergRigidityAndGroverNoGo.lean`,
`paulsen_hadamard_psd_and_trace`.

Exact 4×4 Paulsen PSD dilation of the signed 2×2 Hadamard block
G = [[1, 1], [1, -1]]: since √(G Gᵀ) = √(Gᵀ G) = √2 · I₂ and
2 ‖G‖₁ = 4 √2 (‖·‖₁ = trace norm), the normalized dilation
ρ_hat = (1 / 4) [[I₂, G / √2], [Gᵀ / √2, I₂]] has trace 1 and quadratic form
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

/-- Source: `LandsbergRigidityAndGroverNoGo.lean`,
`diagonal_phase_unitary_preserves_weight`.

Populations-only observation: for fixed `y`, multiplying an amplitude `c`
by a unit-modulus phase `u` (conj(u) * u = 1) leaves `|u * c|² = |c|²`
unchanged. This says nothing about off-diagonal Gram entries or about
signed amplitudes in general — relative phases do change them
(`|+⟩` vs `|−⟩` are orthogonal with identical Z-populations). -/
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

/-- Source: `LandsbergRigidityAndGroverNoGo.lean`,
`grover_min_entropy_restoration_nogo`.

Elementary scaling fact: for any constants `C > 0`, `c > 0`, whenever
`n > (C / c)²`, we have `C √n < c n`. No OR function, extractor, or
min-entropy appears in this statement; it is not by itself a Grover
no-go. -/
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

end Lifting
