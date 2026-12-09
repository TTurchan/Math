import LeanFormalization.GraceDanielsson.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix

/-!
# Grace–Danielsson §5: the constant-diagonal lemma (Lemma 6)

Lemma 6 of the paper: every real symmetric `K ∈ ℝ^{N×N}` is orthogonally
similar to a matrix whose diagonal entries all equal `tr K / N`.

The paper's proof is a Givens-rotation induction: if some diagonal entry
differs from `t = tr K / N`, there are `i, j` with `K_ii > t > K_jj`; a
Givens rotation in the `(i, j)`-plane moves the `(i, i)` entry continuously
from `K_ii` (at angle `0`) to `K_jj` (at angle `π/2`), so some angle makes
it equal `t`; removing index `i` and repeating on the remaining principal
block (whose mean diagonal is still `t`) finishes after at most `N - 1`
rotations. (Schur–Horn gives the same conclusion.)

Mathlib has no Schur–Horn theorem (only a passing mention in
`Mathlib.LinearAlgebra.Matrix.Spectrum`, whose `.olean` is not in the
fetched cache, so it cannot be imported here). Formalizing the
Givens-rotation induction would require an induction over principal
submatrices together with a continuity / intermediate-value argument for
the rotated diagonal entry; that is left open below and the main
statement is recorded faithfully with a `sorry`. The two supporting
lemmas that are proved here — invariance of the trace under orthogonal
conjugation (the mean diagonal is preserved at every step of the
induction) and the `N = 1` case — are genuine steps of the argument.
-/

namespace GraceDanielsson

/-- Lemma 6 (Constant-diagonal lemma), paper §5: every real symmetric
matrix is orthogonally similar to a matrix with all diagonal entries
equal to `tr K / N`.

Proof sketch (paper): Givens-rotation induction as described in the
module header. The missing formal steps are: (a) the single-rotation
lemma — a Givens rotation in the `(i, j)`-plane with `K_ii > t > K_jj`
can be chosen so the new `(i, i)` entry is exactly `t` (continuity of
the rotated entry in the angle plus the intermediate value theorem);
(b) the induction step — after fixing the `(i, i)` entry to `t`, the
remaining principal block is symmetric with mean diagonal still `t`,
so the induction hypothesis applies to it, and the block rotation
extends to a rotation of the whole matrix that preserves the fixed
entry. -/
theorem constant_diagonal {N : ℕ} (hN : 0 < N) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : Kᵀ = K) :
    ∃ O : Matrix (Fin N) (Fin N) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        ∀ i, (Oᵀ * K * O) i i = Matrix.trace K / (N : ℝ) := by
  sorry

/-- The trace — hence the mean diagonal — is unchanged by orthogonal
conjugation. This is what makes the induction in Lemma 6 work: after a
rotation fixes one diagonal entry to `t = tr K / N`, the remaining
principal block still has mean diagonal `t`. -/
theorem trace_orthogonal_conj {N : ℕ} (O K : Matrix (Fin N) (Fin N) ℝ)
    (hO : O * Oᵀ = 1) :
    Matrix.trace (Oᵀ * K * O) = Matrix.trace K := by
  rw [Matrix.trace_mul_comm (Oᵀ * K) O, ← Matrix.mul_assoc, hO, Matrix.one_mul]

/-- Lemma 6 in the case `N = 1`, where `O = 1` works. -/
theorem constant_diagonal_one (K : Matrix (Fin 1) (Fin 1) ℝ) (_hK : Kᵀ = K) :
    ∃ O : Matrix (Fin 1) (Fin 1) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        ∀ i, (Oᵀ * K * O) i i = Matrix.trace K / (1 : ℝ) := by
  refine ⟨1, by simp, by simp, ?_⟩
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp [Matrix.trace]

end GraceDanielsson
