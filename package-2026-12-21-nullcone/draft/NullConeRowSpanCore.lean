import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Algebraic cores for the stepwise-Kempf row-span / missing-lemma (ML)
analysis in `nullcone-2026-12-21-rowspan.md`.

Contents (algebraic cores only; no GIT, no proof-complexity assembly):
1. `annihilator_block`: a row dependency γ of the complement block ΦR,
   together with ΦP = 0 in block form, kills the C-block up to det PC.
   This is the identity behind the annihilator-minor partial dependency:
   γᵀΦ vanishes on complement coordinates by repeated-row determinant
   identities, and on C-coordinates modulo det PC using earlier vanishing
   equations ΦP = 0.
2. `selection_identity_iff`: bordered-determinant numerator
   `be * det A - e ⬝ᵥ (adjugate A *ᵥ b)` vanishes iff the extra row
   equation `e ⬝ᵥ x = be` holds for a solution `A *ᵥ x = b` (det A ≠ 0).
3. `graded_perturbation_det`: explicit 2×2×2 example bordered determinant
   equals `-eps`, while graded (min-positive-weight) entries are fixed.
-/

namespace NullConeRowSpan

open Matrix

variable {R : Type*} [CommRing R]
variable {m c r : Type*} [Fintype m] [Fintype c] [Fintype r] [DecidableEq c]

/-- Annihilator block lemma.  `ΦC * PC + ΦR * PR = 0` is `Φ * P = 0`
split into coordinate blocks `C` (size = number of earlier vectors,
so `PC` is square) and complement `R`.  If `γ` is a dependency of the
complement block rows, then `det PC • (γ ᵥ* ΦC) = 0`. -/
theorem annihilator_block
    (ΦC : Matrix m c R) (ΦR : Matrix m r R)
    (PC : Matrix c c R) (PR : Matrix r c R)
    (γ : m → R)
    (hΦP : ΦC * PC + ΦR * PR = 0)
    (hγ : γ ᵥ* ΦR = 0) :
    PC.det • (γ ᵥ* ΦC) = 0 := by
  have h1 : (γ ᵥ* ΦC) ᵥ* PC = 0 := by
    rw [vecMul_vecMul]
    have h2 : ΦC * PC = -(ΦR * PR) := eq_neg_of_add_eq_zero_left hΦP
    rw [h2, vecMul_neg, ← vecMul_vecMul, hγ]
    simp
  calc PC.det • (γ ᵥ* ΦC)
      = (γ ᵥ* ΦC) ᵥ* (PC.det • (1 : Matrix c c R)) := by
        rw [vecMul_smul, vecMul_one]
    _ = (γ ᵥ* ΦC) ᵥ* (PC * adjugate PC) := by rw [mul_adjugate]
    _ = ((γ ᵥ* ΦC) ᵥ* PC) ᵥ* adjugate PC := (vecMul_vecMul (γ ᵥ* ΦC) PC (adjugate PC)).symm
    _ = 0 := by rw [h1, zero_vecMul]

/-- Selection-identity equivalence over a field: for `A *ᵥ x = b` with
`det A ≠ 0`, the bordered-determinant numerator vanishes iff the extra
row equation holds. -/
theorem selection_identity_iff
    {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (b e x : n → K) (be : K)
    (hAx : A *ᵥ x = b) (hdet : A.det ≠ 0) :
    be * A.det - e ⬝ᵥ (adjugate A *ᵥ b) = 0 ↔ e ⬝ᵥ x = be := by
  have hadj : adjugate A *ᵥ b = A.det • x := by
    rw [← hAx, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [hadj, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have h' : A.det * be = A.det * (e ⬝ᵥ x) := by
      have := sub_eq_zero.mp h
      rw [mul_comm be] at this
      exact this
    exact (mul_left_cancel₀ hdet h').symm
  · intro h
    rw [h, mul_comm]
    exact sub_self _

/-- Graded-perturbation example: bordered matrix for `A = I`, `b = (1,0)`,
extra row `e = (eps, 0)`, `be = 0` has determinant `-eps`.  In the tensor
reading (weights `(-1,1)` per mode) `eps = T₀₀₀` has weight `-3`, so the
graded min-positive-weight entries are unchanged as `eps` varies, while
the bordered determinant moves. -/
theorem graded_perturbation_det (eps : ℚ) :
    (Matrix.of ![![1, 0, 1], ![0, 1, 0], ![eps, 0, 0]] : Matrix (Fin 3) (Fin 3) ℚ).det
      = -eps := by
  simp [Matrix.det_fin_three]

#print axioms annihilator_block
#print axioms selection_identity_iff
#print axioms graded_perturbation_det

end NullConeRowSpan
