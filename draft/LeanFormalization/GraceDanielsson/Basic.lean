import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix

/-!
# Grace–Danielsson: simplices between ellipsoids (core definitions)

Formalization of Trevor Turchan, "Simplices between ellipsoids:
an n-dimensional Grace–Danielsson theorem via the Lorentz group",
Nov 2026 (`~/workspace/user/files/Grace-Danielsson.pdf`).

Main result (Theorem 1): an ellipsoid `E` in the unit ball `Bⁿ` admits
an `n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `σ₁ + ... + σₙ ≤ σ₀`, where
the `σᵢ` are the Lorentz singular values of the matrix `W_E` (Eq. (2)).
The proof goes through a Lorentz singular value decomposition
(Proposition 5), a constant-diagonal lemma (Lemma 6, Schur–Horn), and
the centred case (Proposition 7).

This file holds the shared definitions: the Lorentz metric `J`, the
future Lorentz cone `L`, the unit ball, ellipsoids, the matrix `W_E`,
the Lorentz group `O⁺(1,n)`, Lorentz SVD data, simplices, and the
nesting predicate. The paper's theorems live in the sibling files:
`Lemma2.lean`, `Theorem3.lean`, `LorentzSVD.lean`,
`ConstantDiagonal.lean`, `Centred.lean`, `Clifford.lean`,
`Corollaries.lean`, `EBChannels.lean`.

Conventions (paper §1): simplices may be degenerate (convex hull of
`n + 1` points, not necessarily affinely independent). The outer radius
is normalised to `R = 1`; general `R` follows by scaling.
`L = {x : x₀ ≥ |x⃗|}` is the Lorentz cone over `Bⁿ`.

Note: `Mathlib.LinearAlgebra.Matrix.Spectrum` is deliberately NOT
imported anywhere in this cluster — its `.olean` is not in the fetched
Mathlib cache. The spectral identification of the Lorentz singular
values is recorded as a separate lemma in `LorentzSVD.lean`, stated via
`Matrix.HasEigenvalue` / `Matrix.charpoly`, which do not need it.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-- The Lorentz metric matrix `J = diag(1, -1, ..., -1)` on `ℝ^{n+1}`.
Paper §1, Eq. (2). -/
noncomputable def lorentzJ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun i => if i = 0 then 1 else -1

/-- The (future) Lorentz cone `L = {x : x₀ ≥ |x⃗|}`. Paper §1.
We use the squared form: `x₀ ≥ 0` and `∑ xᵢ² ≤ x₀²` over the spatial
coordinates. -/
def LorentzCone : Set (Fin (n + 1) → ℝ) :=
  {x | 0 ≤ x 0 ∧ ∑ i : Fin n, (x i.succ) ^ 2 ≤ (x 0) ^ 2}

/-- The closed unit ball `Bⁿ` in `ℝⁿ`. -/
def unitBall : Set (Fin n → ℝ) :=
  {x | ∑ i, (x i) ^ 2 ≤ 1}

/-- An ellipsoid `E = {c + T u : |u| ≤ 1}`. Paper §1. -/
def Ellipsoid (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ u : Fin n → ℝ, (∑ i, (u i) ^ 2 ≤ 1) ∧ x = c + T *ᵥ u}

/-- The matrix `W_E` of the paper, Eq. (2): the `(n+1) × (n+1)` block
matrix `(1 0; c T)`. Rows/columns are indexed by `Fin (n+1)`, with
index `0` the time coordinate and `i.succ` the spatial coordinates.
Written with `Fin.cases` so the block structure is definitional. -/
noncomputable def WE (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (if j = 0 then (1 : ℝ) else 0)
      (fun i' => Fin.cases (c i') (fun j' => T i' j') j) i

/-- The Lorentz group `O⁺(1,n)`: matrices preserving `J` and the future
cone `L`. Paper §4. -/
def IsLorentz (Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  Λᵀ * lorentzJ n * Λ = lorentzJ n ∧
    ∀ x ∈ LorentzCone n, Λ *ᵥ x ∈ LorentzCone n

/-- Lorentz singular value data for `W`: matrices `Λ, P ∈ O⁺(1,n)` and
numbers `σ₀ > 0`, `σᵢ ≥ 0` with `σᵢ ≤ σ₀` such that `W * P = Λ * diag σ`.
Paper Proposition 5. The identification of the `σᵢ²` with the
eigenvalues of `J Wᵀ J W` is recorded separately as
`LorentzSVD.lorentzSingularValues_spec` in `LorentzSVD.lean`. -/
def LorentzSVD (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (σ : Fin (n + 1) → ℝ) : Prop :=
  ∃ Λ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    IsLorentz n Λ ∧ IsLorentz n P ∧ W * P = Λ * Matrix.diagonal σ ∧
      0 < σ 0 ∧ ∀ i, 0 ≤ σ i ∧ σ i ≤ σ 0

/-- An `n`-simplex: convex hull of `n + 1` points (possibly degenerate).
Paper §1 conventions. -/
def Simplex (v : Fin (n + 1) → Fin n → ℝ) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range v)

/-- Nesting: `E ⊆ Δ ⊆ Bⁿ`. -/
def Nesting (E Δ : Set (Fin n → ℝ)) : Prop :=
  E ⊆ Δ ∧ Δ ⊆ unitBall n

/-- The nesting predicate for an ellipsoid: there is a simplex `Δ` with
`E ⊆ Δ ⊆ Bⁿ`. -/
def EllipsoidNested (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v : Fin (n + 1) → Fin n → ℝ, Nesting n (Ellipsoid n c T) (Simplex n v)

/-- The Lorentz singular value criterion of Theorem 1:
`σ₁ + ... + σₙ ≤ σ₀`. -/
def lorentzCriterion (σ : Fin (n + 1) → ℝ) : Prop :=
  ∑ i : Fin n, σ i.succ ≤ σ 0

/-! ### Basic API for `J` -/

@[simp]
theorem lorentzJ_apply (i : Fin (n + 1)) :
    lorentzJ n i i = if i = 0 then 1 else -1 := by
  simp [lorentzJ]

theorem lorentzJ_transpose : (lorentzJ n)ᵀ = lorentzJ n := by
  simp [lorentzJ, Matrix.diagonal_transpose]

theorem lorentzJ_mul_self : lorentzJ n * lorentzJ n = 1 := by
  have h : ∀ i : Fin (n + 1),
      (if i = 0 then (1 : ℝ) else -1) * (if i = 0 then (1 : ℝ) else -1) = 1 := by
    intro i
    split <;> norm_num
  rw [lorentzJ, Matrix.diagonal_mul_diagonal]
  simp only [h, Matrix.diagonal_one]

/-! ### Basic API for `W_E` -/

@[simp]
theorem WE_apply_zero_zero (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    WE n c T 0 0 = 1 := by
  simp [WE]

@[simp]
theorem WE_apply_zero_succ (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : WE n c T 0 j.succ = 0 := by
  simp [WE]

@[simp]
theorem WE_apply_succ_zero (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : WE n c T i.succ 0 = c i := by
  simp [WE]

@[simp]
theorem WE_apply_succ_succ (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : WE n c T i.succ j.succ = T i j := by
  simp [WE]

/-! ### The Lorentz cone -/

/-- Membership in the Lorentz cone, unfolded. -/
theorem mem_lorentzCone {x : Fin (n + 1) → ℝ} :
    x ∈ LorentzCone n ↔ 0 ≤ x 0 ∧ ∑ i : Fin n, (x i.succ) ^ 2 ≤ (x 0) ^ 2 :=
  Iff.rfl

/-- Self-duality of the Lorentz cone: the dot product of two future
vectors is nonnegative. Used in the proof of Lemma 2 (paper §2).
Proof by Cauchy–Schwarz: `|x⃗ ⬝ y⃗| ≤ |x⃗| |y⃗| ≤ x₀ y₀`. -/
theorem lorentzCone_dotProduct_nonneg {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ LorentzCone n) (hy : y ∈ LorentzCone n) :
    0 ≤ x ⬝ᵥ y := by
  obtain ⟨hx0, hx2⟩ := hx
  obtain ⟨hy0, hy2⟩ := hy
  -- Cauchy–Schwarz on the spatial parts, then use `∑ xᵢ² ≤ x₀²`, `∑ yᵢ² ≤ y₀²`.
  have hCS : (∑ i : Fin n, x i.succ * y i.succ) ^ 2 ≤ (x 0) ^ 2 * (y 0) ^ 2 := by
    calc (∑ i : Fin n, x i.succ * y i.succ) ^ 2
        ≤ (∑ i : Fin n, (x i.succ) ^ 2) * ∑ i : Fin n, (y i.succ) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (x 0) ^ 2 * (y 0) ^ 2 :=
          mul_le_mul hx2 hy2
            (Finset.sum_nonneg fun i _ => sq_nonneg _)
            (sq_nonneg _)
  have h1 : |∑ i : Fin n, x i.succ * y i.succ| ≤ x 0 * y 0 :=
    abs_le_of_sq_le_sq (by rw [mul_pow]; exact hCS) (mul_nonneg hx0 hy0)
  have h2 : -(x 0 * y 0) ≤ ∑ i : Fin n, x i.succ * y i.succ := by
    have h := neg_abs_le (∑ i : Fin n, x i.succ * y i.succ)
    linarith
  have h3 : 0 ≤ x 0 * y 0 := mul_nonneg hx0 hy0
  change 0 ≤ ∑ i, x i * y i
  rw [Fin.sum_univ_succ]
  linarith

end GraceDanielsson
