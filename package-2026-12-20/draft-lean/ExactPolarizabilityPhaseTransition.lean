import Mathlib.Tactic

/-!
# ExactPolarizabilityPhaseTransition.lean
Formalizes the load-bearing algebraic cores of the Quantum-vs-Classical LDC Polarizability
Phase Transition Theorem:
1. Classical k = 4 secant cores: the secant-line lemma, the leftover
   `classical_k4_secant_I_core` bound, the interior-peak bound
   `classical_k4_secant_II_u1_ge_half_peak`, and `max_le_convex_interp`.
   These are algebraic ingredients for the bounds 3 E_+ - 2 E_- ≤ 1 and
   3 E_- - 2 E_+ ≤ 1; E_+ and E_- themselves are not defined in this module.
2. `classical_induction_max_envelope`: Exact 3-line induction step
   (1/2) * (max |B + u| U + max |B - u| U) ≤ max |B| (U + u), lifting k = 4 to ALL k ≥ 4.
3. `quantum_isometry_polarizability_obstruction`: Proves that combining α₁ ≤ Λ₁ α₀ with
   1 - α₀² ≤ Λ₂⁺ (1 - α₁²) and Λ₂⁺ ≤ 1 + 1 / Λ₁² forces α₁² ≤ α₀.
   The channel-theoretic derivation of those hypotheses and the k ≥ 34
   threshold are external to this module.
-/

namespace Research.ExactPolarizabilityPhaseTransition

section ClassicalK4AndInduction

/-- Secant-line lemma: for all x ∈ [1/2, 1], x² ≤ (3/2) x - 1/2. -/
theorem sq_le_secant_half_one {x : ℝ} (hlo : (1 : ℝ) / 2 ≤ x) (hhi : x ≤ 1) :
    x ^ 2 ≤ (3 / 2 : ℝ) * x - 1 / 2 := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)]

/-- Core leftover bound for Classical (I) at k = 4:
    for u1 ≥ u2 ≥ u3 ≥ u4 ≥ 0 with u1 + u2 + u3 + u4 = 1 and B ∈ [0, 1],
    3 * max B |u1 - u2 - u3 + u4| ≤ 1 + 2 * max B |1 - 2 u1|. -/
theorem classical_k4_secant_I_core {u1 u2 u3 u4 B : ℝ}
    (h4 : 0 ≤ u4) (h34 : u4 ≤ u3) (h23 : u3 ≤ u2) (h12 : u2 ≤ u1)
    (hsum : u1 + u2 + u3 + u4 = 1) (_hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    3 * max B |u1 - u2 - u3 + u4| ≤ 1 + 2 * max B |1 - 2 * u1| := by
  have h1 : 3 * B ≤ 1 + 2 * max B |1 - 2 * u1| := by
    have := le_max_left B |1 - 2 * u1|
    linarith
  have h2 : 3 * |u1 - u2 - u3 + u4| ≤ 1 + 2 * max B |1 - 2 * u1| := by
    have hmb : |1 - 2 * u1| ≤ max B |1 - 2 * u1| := le_max_right B |1 - 2 * u1|
    rcases le_total 0 (u1 - u2 - u3 + u4) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have habs : 2 * u1 - 1 ≤ |1 - 2 * u1| := by
        rw [abs_sub_comm]; exact le_abs_self (2 * u1 - 1)
      linarith
    · rw [abs_of_nonpos hneg]
      have habs : 1 - 2 * u1 ≤ |1 - 2 * u1| := le_abs_self (1 - 2 * u1)
      linarith
  have hmax : max (3 * B) (3 * |u1 - u2 - u3 + u4|) ≤ 1 + 2 * max B |1 - 2 * u1| :=
    max_le h1 h2
  have heq : 3 * max B |u1 - u2 - u3 + u4| = max (3 * B) (3 * |u1 - u2 - u3 + u4|) :=
    mul_max_of_nonneg B |u1 - u2 - u3 + u4| (by norm_num)
  rw [heq]
  exact hmax

/-- Core interior-maximum bound for Classical (II) at k = 4 when u1 ≥ 1/2:
    g(a₂) = 2 u3 + 4 u4 ≤ 4 (1 - u1). -/
theorem classical_k4_secant_II_u1_ge_half_peak {u1 u2 u3 u4 : ℝ}
    (h4 : 0 ≤ u4) (h34 : u4 ≤ u3) (h23 : u3 ≤ u2) (hsum : u1 + u2 + u3 + u4 = 1) :
    2 * u3 + 4 * u4 ≤ 4 * (1 - u1) := by
  linarith

/-- Core convex bound for Classical (II) at k = 4 when u1 ≤ 1/2:
    for every x ∈ [0, 1] and B ∈ [0, 1], max B x ≤ (1 - B) * x + B. -/
theorem max_le_convex_interp {B x : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    max B x ≤ (1 - B) * x + B := by
  apply max_le
  · nlinarith
  · nlinarith

/-- Exact induction-envelope core used in lifting the classical bound from k = 4 to k ≥ 4:
    for all B ∈ ℝ, u ≥ 0, U ≥ 0,
    (1/2) * (max |B + u| U + max |B - u| U) ≤ max |B| (U + u). -/
theorem classical_induction_max_envelope {B u U : ℝ} (hu : 0 ≤ u) (hU : 0 ≤ U) :
    (1 / 2 : ℝ) * (max |B + u| U + max |B - u| U) ≤ max |B| (U + u) := by
  have h1 : |B + u| + |B - u| ≤ 2 * max |B| (U + u) := by
    have hleB : |B| ≤ max |B| (U + u) := le_max_left _ _
    have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
    rcases le_total 0 B with hBp | hBn
    · have hBabs : |B| = B := abs_of_nonneg hBp
      rw [abs_of_nonneg (by linarith : 0 ≤ B + u)]
      rcases le_total u B with huB | hBu
      · rw [abs_of_nonneg (by linarith : 0 ≤ B - u)]; linarith
      · rw [abs_of_nonpos (by linarith : B - u ≤ 0)]; linarith
    · have hBabs : |B| = -B := abs_of_nonpos hBn
      rw [abs_of_nonpos (by linarith : B - u ≤ 0)]
      rcases le_total (-B) u with hBu | huB
      · rw [abs_of_nonneg (by linarith : 0 ≤ B + u)]; linarith
      · rw [abs_of_nonpos (by linarith : B + u ≤ 0)]; linarith
  have h2 : |B + u| + U ≤ 2 * max |B| (U + u) := by
    have htri : |B + u| ≤ |B| + u := by
      calc |B + u| ≤ |B| + |u| := abs_add_le B u
      _ = |B| + u := by rw [abs_of_nonneg hu]
    have hleB : |B| ≤ max |B| (U + u) := le_max_left _ _
    have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
    linarith
  have h3 : U + |B - u| ≤ 2 * max |B| (U + u) := by
    have htri : |B - u| ≤ |B| + u := by
      calc |B - u| ≤ |B| + |u| := abs_sub B u
      _ = |B| + u := by rw [abs_of_nonneg hu]
    have hleB : |B| ≤ max |B| (U + u) := le_max_left _ _
    have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
    linarith
  have h4 : U + U ≤ 2 * max |B| (U + u) := by
    have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
    linarith
  rcases le_total |B + u| U with hA | hA <;> rcases le_total |B - u| U with hB | hB
  · rw [max_eq_right hA, max_eq_right hB]; linarith
  · rw [max_eq_right hA, max_eq_left hB]; linarith
  · rw [max_eq_left hA, max_eq_right hB]; linarith
  · rw [max_eq_left hA, max_eq_left hB]; linarith

end ClassicalK4AndInduction

section QuantumIsometryCeiling

/-- Quantum isometry / unitary non-polarizability algebraic core:
    if α₁ ∈ [0, 1], α₀ ∈ [0, 1], Λ₁ > 0, α₁ ≤ Λ₁ α₀, 1 - α₀² ≤ Λ₂⁺ (1 - α₁²),
    and Λ₂⁺ ≤ 1 + 1 / Λ₁², then α₁² ≤ α₀. -/
theorem quantum_isometry_polarizability_obstruction {α1 α0 Λ1 Λ2p : ℝ}
    (hα1_0 : 0 ≤ α1) (hα1_1 : α1 ≤ 1) (hα0_0 : 0 ≤ α0)
    (hΛ1 : 0 < Λ1)
    (h1copy : α1 ≤ Λ1 * α0)
    (h2copy : 1 - α0 ^ 2 ≤ Λ2p * (1 - α1 ^ 2))
    (hcap : Λ2p ≤ 1 + 1 / Λ1 ^ 2) :
    α1 ^ 2 ≤ α0 := by
  by_contra hlt
  push Not at hlt
  -- From α0 < α1² ≤ α1 ≤ 1, we get α1 > 0 and α1 < 1 (if α1 = 1 then α0 < 1, impossible by h2copy)
  have hα1_pos : 0 < α1 := by
    by_contra h0
    have hzero : α1 = 0 := le_antisymm (not_lt.mp h0) hα1_0
    rw [hzero] at hlt
    nlinarith
  have hα1_lt1 : α1 < 1 := by
    by_contra hge
    have hone : α1 = 1 := le_antisymm hα1_1 (not_lt.mp hge)
    rw [hone] at h2copy hlt
    have h0sq : 1 - α0 ^ 2 ≤ 0 := by linarith
    nlinarith
  -- Step 1: 1 / Λ1 < α1 (since α1 ≤ Λ1 α0 < Λ1 α1²)
  have hα1_gt_inv : 1 / Λ1 < α1 := by
    rw [div_lt_iff₀ hΛ1]
    have hmul : α1 < Λ1 * α1 ^ 2 := by nlinarith
    nlinarith
  -- Step 2: 1 / Λ1² < α1², hence Λ2p < 1 + α1²
  have hL2_lt : Λ2p < 1 + α1 ^ 2 := by
    have hsq : (1 / Λ1) ^ 2 < α1 ^ 2 := by
      have hpos : 0 < 1 / Λ1 := by positivity
      nlinarith
    rw [div_pow, one_pow] at hsq
    linarith
  -- Step 3: 1 - α0² > 1 - α1⁴ = (1 + α1²)(1 - α1²) > Λ2p (1 - α1²), contradicting h2copy!
  have h1m_pos : 0 < 1 - α1 ^ 2 := by nlinarith
  have h0_sq_lt : α0 ^ 2 < α1 ^ 4 := by nlinarith
  have hfact : 1 - α1 ^ 4 = (1 + α1 ^ 2) * (1 - α1 ^ 2) := by ring
  nlinarith

end QuantumIsometryCeiling

end Research.ExactPolarizabilityPhaseTransition
