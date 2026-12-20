import Mathlib.Tactic

/-!
# Transport DM / Λ^α, t=0 inequality: algebraic core (2026-12-20)

SCAFFOLDING ONLY. This file formalizes the inequality-chaining arithmetic
of `transport-dm-t0-proof-2026-12-20.md` §3/§7, taking the information-
theoretic steps as hypotheses:

* `hDG : D ≤ G`            (data processing, β ≥ 0)
* `hShearer : G ≤ Q / b`   (directional Shearer, random basis of F₂^b)
* `hDirect : Q ≤ G + C`    (direct-sum decomposition, C = I(X:S|Y,W))
* `hCap : C ≤ κ * q`       (κ = 1 classical, κ = 2 quantum superdense)
* `hDelta : Δ = (1 - 1/M) * D`

Conclusion: `Δ ≤ κ * (1 - 1/M) / (b - 1) * q`. At b = 2, M = 3:
classical α₂ ≤ 2/3, quantum α₂ ≤ 4/3. The entropy steps themselves
(data processing, Shearer, direct sum, Araki–Lieb cap) are NOT formalized
here; see the note for those proofs. Do not cite this file as proving
the named theorem.
-/

namespace TransportDMt0

/-- Main chaining: (b-1) * G ≤ C from Shearer + direct sum. -/
theorem sub_one_mul_G_le {b G Q C : ℝ} (hb : 0 < b)
    (hShearer : G ≤ Q / b) (hDirect : Q ≤ G + C) :
    (b - 1) * G ≤ C := by
  have h1 : b * G ≤ Q := by
    rw [le_div_iff₀ hb] at hShearer
    linarith [hShearer]
  linarith

/-- Δ bound from the chaining, general b ≥ 2, M ≥ 2. -/
theorem delta_le {b M D G Q C q κ Δ : ℝ}
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hDG : D ≤ G) (hShearer : G ≤ Q / b) (hDirect : Q ≤ G + C)
    (hCap : C ≤ κ * q) (hDelta : Δ = (1 - 1 / M) * D) :
    Δ ≤ κ * (1 - 1 / M) / (b - 1) * q := by
  have hb1 : (0 : ℝ) < b - 1 := by linarith
  have hcoef : (0 : ℝ) ≤ 1 - 1 / M := by
    have : (1 : ℝ) / M ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) hM
    linarith
  have hG : (b - 1) * G ≤ κ * q :=
    le_trans (sub_one_mul_G_le (by linarith) hShearer hDirect) hCap
  have hD : (b - 1) * D ≤ κ * q := by
    have := mul_le_mul_of_nonneg_left hDG hb1.le
    linarith
  rw [hDelta]
  rw [div_mul_eq_mul_div, le_div_iff₀ hb1]
  have h := mul_le_mul_of_nonneg_left hD hcoef
  -- h : (1 - 1/M) * ((b-1) * D) ≤ (1 - 1/M) * (κ * q)
  have h2 : (1 - 1 / M) * D * (b - 1) ≤ κ * (1 - 1 / M) * q := by
    linarith [h]
  exact h2

/-- Classical b = 2, M = 3, κ = 1: α₂ ≤ 2/3. -/
theorem delta_le_classical_b2 {D G Q C q Δ : ℝ} (hq : 0 ≤ q)
    (hDG : D ≤ G) (hShearer : G ≤ Q / 2) (hDirect : Q ≤ G + C)
    (hCap : C ≤ 1 * q) (hDelta : Δ = (1 - 1 / 3) * D) :
    Δ ≤ (2 / 3) * q := by
  have h := delta_le (b := 2) (M := 3) (κ := 1) (by norm_num) (by norm_num)
    hq (by norm_num) hDG hShearer hDirect hCap hDelta
  norm_num at h ⊢
  linarith [h]

/-- Quantum b = 2, M = 3, κ = 2 (superdense cap): α₂ ≤ 4/3. -/
theorem delta_le_quantum_b2 {D G Q C q Δ : ℝ} (hq : 0 ≤ q)
    (hDG : D ≤ G) (hShearer : G ≤ Q / 2) (hDirect : Q ≤ G + C)
    (hCap : C ≤ 2 * q) (hDelta : Δ = (1 - 1 / 3) * D) :
    Δ ≤ (4 / 3) * q := by
  have h := delta_le (b := 2) (M := 3) (κ := 2) (by norm_num) (by norm_num)
    hq (by norm_num) hDG hShearer hDirect hCap hDelta
  norm_num at h ⊢
  linarith [h]

/-- Pad lower-bound arithmetic: α_b ≥ (1 - 1/M)/b is necessary, and the
proved classical bound (1 - 1/M)/(b - 1) is within factor b/(b-1) of it. -/
theorem bound_within_factor {b M : ℝ} (hb : 2 ≤ b) (hM : 2 ≤ M) :
    (1 - 1 / M) / (b - 1) = (b / (b - 1)) * ((1 - 1 / M) / b) := by
  field_simp

#print axioms delta_le
#print axioms delta_le_classical_b2
#print axioms delta_le_quantum_b2
#print axioms bound_within_factor

end TransportDMt0
