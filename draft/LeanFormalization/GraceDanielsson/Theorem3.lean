import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.Lemma2
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped Matrix
open scoped Kronecker
open scoped ComplexOrder

/-!
# Grace–Danielsson: Theorem 3 (paper §3)

Theorem 3 is the general necessary condition for nesting an ellipsoid
in a simplex inside an arbitrary compact convex outer body `C`.
Let `E = {c + T u : u ∈ B^m}` and suppose `E ⊆ Δ ⊆ C` for a simplex
`Δ` with `k + 1` vertices, with `W_E = (1 0; c T)` of size
`(n+1) × (m+1)`. Then:

(a) `W_E = Σ_{j=0}^k α_j (1, v_j) (1, m_j)ᵀ` with `α_j ≥ 0`,
    `v_j ∈ C` and `m_j ∈ B^m`;

(b) for all linear maps `Φ_A : ℝ^{n+1} → Herm(d_A)` and
    `Φ_B : ℝ^{m+1} → Herm(d_B)` with `Φ_A (1, x) ⪰ 0` for `x ∈ C`
    and `Φ_B (1, y) ⪰ 0` for `y ∈ B^m`, the matrix
    `Σ_{μν} (W_E)_{μν} Φ_A (e_μ) ⊗ Φ_B (e_ν) ⪰ 0`;

(c) if `C = Bⁿ`, `m = n` and `E` lies in the interior of `Bⁿ`, then
    `σ₁ + ⋯ + σₙ ≤ σ₀`.

Part (a) is the barycentric-coordinates argument of Lemma 2 (see
`lemma2_i_imp_ii_WE`); part (b) follows from (a) since each term maps
to a tensor product of positive semidefinite matrices; part (c) is the
trace argument of the paper, proved after Proposition 5.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-- The rectangular matrix `W_E` of Theorem 3: the `(n+1) × (m+1)`
block matrix `(1 0; c T)` (paper §3). Written with `Fin.cases` like
`WE`, so the block structure is definitional. -/
noncomputable def WEgen {m : ℕ} (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (if j = 0 then (1 : ℝ) else 0)
      (fun i' => Fin.cases (c i') (fun j' => T i' j') j) i

/-- A general ellipsoid `E = {c + T u : u ∈ B^m}` (paper §3). -/
def EllipsoidGen {m : ℕ} (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin m) ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ u : Fin m → ℝ, (∑ i, (u i) ^ 2 ≤ 1) ∧ x = c + T *ᵥ u}

/-- The vector `(1, x) ∈ ℝ^{n+1}` for `x ∈ ℝⁿ`. A named abbreviation
so that the `Fin.cons` motive is fixed once and for all. -/
noncomputable def coneVec (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 x

/-- The decomposition of Theorem 3(a): `W` is a nonnegative combination
of rank-one terms `(1, v_j) (1, m_j)ᵀ` with `v_j ∈ C`, `m_j ∈ B^m`. -/
def HasLorentzDecompGen {m : ℕ} (k : ℕ) (C : Set (Fin n → ℝ))
    (W : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : Prop :=
  ∃ (α : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Fin n → ℝ)
    (μ : Fin (k + 1) → Fin m → ℝ),
    (∀ j, 0 ≤ α j) ∧ (∀ j, v j ∈ C) ∧ (∀ j, μ j ∈ unitBall m) ∧
      W = ∑ j, α j • Matrix.vecMulVec (coneVec n (v j)) (coneVec m (μ j))

/-! ### Theorem 3(a) -/

/-- Theorem 3(a) (paper §3): nesting `E ⊆ Δ ⊆ C` in a simplex with
`k + 1` vertices gives the decomposition of `W_E`.

Proof sketch (paper §3, not formalised): this is the proof of Lemma 2
with `m_j = β_j / α_j`; terms with `α_j = 0` have `β_j = 0` and are
dropped. As in `lemma2_i_imp_ii_WE`, the proof uses barycentric
coordinates `λ_j (c + T u) = α_j + β_jᵀ u` on the simplex, with
`α_j ≥ |β_j|`, and compares coefficients to get `W_E` in the stated
form. The case `m = n`, `C = Bⁿ` is exactly `lemma2_i_imp_ii_WE`.
Formalising this requires barycentric coordinates on simplices and,
for the affinely dependent case, the limiting argument of Lemma 2,
which are not attempted here. -/
theorem theorem3a {m k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {C : Set (Fin n → ℝ)}
    (h : ∃ v : Fin (k + 1) → Fin n → ℝ,
      EllipsoidGen n c T ⊆ SimplexGen n k v ∧ SimplexGen n k v ⊆ C) :
    HasLorentzDecompGen n k C (WEgen n c T) := by
  sorry

/-! ### Helpers for Theorem 3(b) -/

/-- A vector is the sum of its coordinates times the standard basis
vectors. -/
theorem pi_eq_sum_pi_single {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x = ∑ μ, x μ • Pi.single μ (1 : ℝ) := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro μ _ hμi
    rw [Pi.single_eq_of_ne hμi.symm, mul_zero]
  · simp

/-- The Kronecker product distributes over finite sums on the left. -/
theorem kronecker_sum_left {ι : Type*} [DecidableEq ι] {dA dB : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]

/-- The Kronecker product distributes over finite sums on the right. -/
theorem kronecker_sum_right {ι : Type*} [DecidableEq ι] {dA dB : ℕ} (s : Finset ι)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (f : ι → Matrix (Fin dB) (Fin dB) ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.kronecker_add, ih]

/-- Bilinearity of the Kronecker product for finite sums. -/
theorem kronecker_sum_smul {dA dB : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a : ι → ℝ) (b : κ → ℝ)
    (A : ι → Matrix (Fin dA) (Fin dA) ℂ) (B : κ → Matrix (Fin dB) (Fin dB) ℂ) :
    (∑ μ, a μ • A μ) ⊗ₖ (∑ ν, b ν • B ν)
      = ∑ μ, ∑ ν, (a μ * b ν) • (A μ ⊗ₖ B ν) := by
  have hterm : ∀ μ ν, (a μ • A μ) ⊗ₖ (b ν • B ν)
      = (a μ * b ν) • (A μ ⊗ₖ B ν) := by
    intro μ ν
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, ← mul_smul]
  calc (∑ μ, a μ • A μ) ⊗ₖ (∑ ν, b ν • B ν)
      = ∑ μ, (a μ • A μ) ⊗ₖ (∑ ν, b ν • B ν) :=
        kronecker_sum_left Finset.univ _ _
    _ = ∑ μ, ∑ ν, (a μ • A μ) ⊗ₖ (b ν • B ν) :=
        Finset.sum_congr rfl fun μ _ => kronecker_sum_right Finset.univ _ _
    _ = ∑ μ, ∑ ν, (a μ * b ν) • (A μ ⊗ₖ B ν) :=
        Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => hterm μ ν

/-! ### Theorem 3(b) -/

/-- Theorem 3(b) (paper §3): the positivity test. Given the
decomposition of part (a), the matrix
`Σ_{μν} (W_E)_{μν} Φ_A (e_μ) ⊗ Φ_B (e_ν)` equals
`Σ_j α_j Φ_A (1, v_j) ⊗ Φ_B (1, m_j)`, a nonnegative combination of
Kronecker products of positive semidefinite matrices, hence positive
semidefinite. Here `e_μ` is the standard basis vector `Pi.single μ 1`,
and `Φ_A`, `Φ_B` are linear maps into Hermitian matrices, represented
as complex matrices with `Matrix.PosSemidef`. -/
theorem theorem3b {m k : ℕ} {dA dB : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {C : Set (Fin n → ℝ)}
    (ΦA : (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix (Fin dA) (Fin dA) ℂ)
    (ΦB : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin dB) (Fin dB) ℂ)
    (hA : ∀ x ∈ C, (ΦA (coneVec n x)).PosSemidef)
    (hB : ∀ y ∈ unitBall m, (ΦB (coneVec m y)).PosSemidef)
    (hdec : HasLorentzDecompGen n k C (WEgen n c T)) :
    (∑ μ, ∑ ν, WEgen n c T μ ν •
      (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1))).PosSemidef := by
  obtain ⟨α, v, w, hα, hvC, hwB, hW⟩ := hdec
  -- Linearity: `Φ_A` and `Φ_B` of the cone vectors, expanded in the basis.
  have hΦA : ∀ j, ΦA (coneVec n (v j))
      = ∑ μ, (coneVec n (v j)) μ • ΦA (Pi.single μ 1) := by
    intro j
    conv_lhs => rw [pi_eq_sum_pi_single (coneVec n (v j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _
  have hΦB : ∀ j, ΦB (coneVec m (w j))
      = ∑ ν, (coneVec m (w j)) ν • ΦB (Pi.single ν 1) := by
    intro j
    conv_lhs => rw [pi_eq_sum_pi_single (coneVec m (w j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν _ => map_smul _ _ _
  -- Entries of `W_E` from the decomposition.
  have hWentry : ∀ μ ν, WEgen n c T μ ν
      = ∑ j, α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν := by
    intro μ ν
    rw [hW]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
  -- The double sum equals the sum over `j` of the positive terms.
  have hS : (∑ μ, ∑ ν, WEgen n c T μ ν •
        (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)))
      = ∑ j, α j • (ΦA (coneVec n (v j)) ⊗ₖ ΦB (coneVec m (w j))) := by
    have step1 : ∀ μ ν, WEgen n c T μ ν •
          (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1))
        = ∑ j, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)) := by
      intro μ ν
      rw [hWentry μ ν, Finset.sum_smul]
    have step2 : (∑ μ, ∑ ν, ∑ j, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)))
        = ∑ j, ∑ μ, ∑ ν, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)) := by
      rw [show (∑ μ, ∑ ν, ∑ j, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
              (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)))
          = ∑ μ, ∑ j, ∑ ν, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
              (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)) from
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm]
      exact Finset.sum_comm
    have step3 : ∀ j, (∑ μ, ∑ ν, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)))
        = α j • (ΦA (coneVec n (v j)) ⊗ₖ ΦB (coneVec m (w j))) := by
      intro j
      have hfactor : ∀ μ ν, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1))
          = α j • (((coneVec n (v j)) μ * (coneVec m (w j)) ν) •
              (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1))) := by
        intro μ ν
        simp only [mul_smul]
      rw [Finset.sum_congr rfl (fun μ _ =>
        Finset.sum_congr rfl (fun ν _ => hfactor μ ν))]
      simp only [← Finset.smul_sum]
      congr 1
      rw [← kronecker_sum_smul, ← hΦA j, ← hΦB j]
    calc (∑ μ, ∑ ν, WEgen n c T μ ν •
          (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)))
        = ∑ μ, ∑ ν, ∑ j, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)) :=
          Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => step1 μ ν
      _ = ∑ j, ∑ μ, ∑ ν, (α j * (coneVec n (v j)) μ * (coneVec m (w j)) ν) •
            (ΦA (Pi.single μ 1) ⊗ₖ ΦB (Pi.single ν 1)) := step2
      _ = ∑ j, α j • (ΦA (coneVec n (v j)) ⊗ₖ ΦB (coneVec m (w j))) :=
          Finset.sum_congr rfl fun j _ => step3 j
  rw [hS]
  apply Matrix.posSemidef_sum
  intro j _
  apply Matrix.PosSemidef.smul
  · exact Matrix.PosSemidef.kronecker (hA (v j) (hvC j)) (hB (w j) (hwB j))
  · exact hα j

/-! ### Theorem 3(c) -/

/-- Theorem 3(c) (paper §3, proved after Proposition 5): if `C = Bⁿ`,
`m = n` and `E` lies in the interior of `Bⁿ`, then
`σ₁ + ⋯ + σₙ ≤ σ₀`. Stated here, as prescribed, from the nesting
predicate and the Lorentz SVD data of Proposition 5
(`LorentzSVD`, whose `σ` are the Lorentz singular values of `W_E`).

Proof sketch (paper §3, not formalised): by Lemma 2, nesting means
`W = Σ_j x_j y_jᵀ` with `x_j, y_j ∈ L`. By Lemma 4(d) and Proposition 5,
the same holds for the diagonal matrix `D := Σ / σ₀ =
diag(1, a₁, …, aₙ)` with `aᵢ = σᵢ / σ₀ ≥ 0`. Then
`Σᵢ aᵢ = Σ_j x⃗_jᵀ y⃗_j ≤ Σ_j |x⃗_j| |y⃗_j| ≤ Σ_j x_{j0} y_{j0}
= D₀₀ = 1`, where the first inequality is Cauchy–Schwarz and the
second is `|x⃗| ≤ x₀` for `x ∈ L`. Hence `Σᵢ σᵢ ≤ σ₀`.
Note: the paper's proof assumes `E` lies in the interior of `Bⁿ`
(to apply Lemma 4(d) and Proposition 5 to `D`); the statement here
follows the prescribed form, which omits that hypothesis, so a complete
formal proof would also need to discharge or circumvent it. -/
theorem theorem3c {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (n + 1) → ℝ}
    (hnest : EllipsoidNested n c T)
    (hsvd : LorentzSVD n (WE n c T) σ) :
    lorentzCriterion n σ := by
  sorry

end GraceDanielsson
