import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.Lemma2
import LeanFormalization.GraceDanielsson.LorentzSVD
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.DotProduct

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
    `v_j ∈ C` and `m_j ∈ B^m` (for an affinely independent simplex —
    see the restatement note at `theorem3a`);

(b) for all linear maps `Φ_A : ℝ^{n+1} → Herm(d_A)` and
    `Φ_B : ℝ^{m+1} → Herm(d_B)` with `Φ_A (1, x) ⪰ 0` for `x ∈ C`
    and `Φ_B (1, y) ⪰ 0` for `y ∈ B^m`, the matrix
    `Σ_{μν} (W_E)_{μν} Φ_A (e_μ) ⊗ Φ_B (e_ν) ⪰ 0`;

(c) if `C = Bⁿ`, `m = n` and the simplex is affinely independent,
    then `σ₁ + ⋯ + σₙ ≤ σ₀` (see the restatement note at `theorem3c`).

Part (a) is the barycentric-coordinates argument of Lemma 2 (see
`lemma2_i_imp_ii_WE`); part (b) follows from (a) since each term maps
to a tensor product of positive semidefinite matrices; part (c) is the
trace argument of the paper, proved after Proposition 5. Both (a) and
(c) are RESTATED with an affine-independence hypothesis (2026-12-09):
as stated in the paper they are false — the flat-disk counterexample
in the docstrings of `theorem3a` / `theorem3c` shows the conclusion
fails for an affinely dependent simplex. The paper's degenerate-case
claim (a simplex is a limit of nondegenerate simplices in `(1+ε)Bⁿ`
containing `E`) is false for flat ellipsoids.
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

/-- Entries of the rectangular matrix `W_E` (analogues of `WE_apply_*`). -/
@[simp]
theorem WEgen_apply_zero_zero {m : ℕ} (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin m) ℝ) :
    WEgen n c T 0 0 = 1 := by
  simp [WEgen]

@[simp]
theorem WEgen_apply_zero_succ {m : ℕ} (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin m) ℝ)
    (j : Fin m) : WEgen n c T 0 j.succ = 0 := by
  simp [WEgen]

@[simp]
theorem WEgen_apply_succ_zero {m : ℕ} (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : WEgen n c T i.succ 0 = c i := by
  simp [WEgen]

@[simp]
theorem WEgen_apply_succ_succ {m : ℕ} (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : WEgen n c T i.succ j.succ = T i j := by
  simp [WEgen]

/-- The spatial dot product of two future-cone vectors is bounded by the
product of their time components (Cauchy–Schwarz + the cone bounds). -/
theorem lorentzCone_spatial_dot_le {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ LorentzCone n) (hy : y ∈ LorentzCone n) :
    ∑ i : Fin n, x i.succ * y i.succ ≤ x 0 * y 0 := by
  obtain ⟨hx0, hx2⟩ := hx
  obtain ⟨hy0, hy2⟩ := hy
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
  exact le_trans (le_abs_self _) h1

/-- `J` preserves the future Lorentz cone (flips spatial signs). -/
theorem lorentzJ_mem_cone' {x : Fin (n + 1) → ℝ} (hx : x ∈ LorentzCone n) :
    lorentzJ n *ᵥ x ∈ LorentzCone n := by
  rw [mem_lorentzCone] at hx ⊢
  obtain ⟨hx0, hx2⟩ := hx
  have hJ : ∀ i, (lorentzJ n *ᵥ x) i = (if i = 0 then (1 : ℝ) else -1) * x i := by
    intro i
    simp only [lorentzJ, Matrix.mulVec_diagonal]
  constructor
  · rw [hJ 0]
    simpa using hx0
  · have h0 : (lorentzJ n *ᵥ x) 0 = x 0 := by rw [hJ 0]; simp
    rw [h0]
    calc ∑ i : Fin n, ((lorentzJ n *ᵥ x) i.succ) ^ 2
        = ∑ i : Fin n, (x i.succ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hJ i.succ, ite_eq_right (Fin.succ_ne_zero i)]
          ring
      _ ≤ (x 0) ^ 2 := hx2

/-- The Lorentz quadratic form, as a dot product. -/
theorem lorentzJ_dotProduct (x : Fin (n + 1) → ℝ) :
    (lorentzJ n *ᵥ x) ⬝ᵥ x = (x 0) ^ 2 - ∑ i : Fin n, (x i.succ) ^ 2 := by
  have hJ : ∀ i, (lorentzJ n *ᵥ x) i = (if i = 0 then (1 : ℝ) else -1) * x i := by
    intro i
    simp only [lorentzJ, Matrix.mulVec_diagonal]
  rw [dotProduct, Fin.sum_univ_succ, hJ 0]
  simp only [ite_true, one_mul]
  have hs : (∑ i : Fin n, (lorentzJ n *ᵥ x) i.succ * x i.succ)
      = -∑ i : Fin n, (x i.succ) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hJ i.succ]
      simp only [Fin.succ_ne_zero, ite_false]
      ring
  rw [hs]
  ring

/-- The `J`-equation for the inverse `J Λᵀ J` of a Lorentz matrix. -/
theorem lorentz_inv_J_eq {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) :
    (lorentzJ n * Λᵀ * lorentzJ n)ᵀ * lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n)
      = lorentzJ n := by
  have h2 := lorentz_mul_J_mul_transpose n hΛ.1
  have t1 : (lorentzJ n * Λᵀ * lorentzJ n)ᵀ = lorentzJ n * Λ * lorentzJ n := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      lorentzJ_transpose, Matrix.mul_assoc]
  have t2 : lorentzJ n * Λ * lorentzJ n * lorentzJ n = lorentzJ n * Λ := by
    rw [Matrix.mul_assoc, lorentzJ_mul_self, Matrix.mul_one]
  have t3 : (lorentzJ n * Λ) * (lorentzJ n * Λᵀ * lorentzJ n) = lorentzJ n := by
    have he : (lorentzJ n * Λ) * (lorentzJ n * Λᵀ * lorentzJ n)
        = lorentzJ n * (Λ * lorentzJ n * Λᵀ) * lorentzJ n := by
      simp only [Matrix.mul_assoc]
    rw [he, h2, lorentzJ_mul_self, Matrix.one_mul]
  rw [t1, t2]
  exact t3

/-- GAP 1, inverse direction: the inverse `Λ⁻¹ = J Λᵀ J` of a Lorentz
matrix preserves the future cone. -/
theorem lorentz_inv_mem_cone {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {z : Fin (n + 1) → ℝ} (hz : z ∈ LorentzCone n) :
    (lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z ∈ LorentzCone n := by
  classical
  -- The quadratic form is preserved: `Q y = Q z` for `y = Λ⁻¹ z`.
  have hAT : ((lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n))ᵀ *
        (lorentzJ n * Λᵀ * lorentzJ n))ᵀ = lorentzJ n := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    exact lorentz_inv_J_eq n hΛ
  have hQ : (lorentzJ n *ᵥ ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)) ⬝ᵥ
        ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)
      = (lorentzJ n *ᵥ z) ⬝ᵥ z := by
    have e1 : lorentzJ n *ᵥ ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)
        = (lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n)) *ᵥ z :=
      Matrix.mulVec_mulVec z _ _
    rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.mulVec_transpose, hAT]
  have hQ' : (((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) 0) ^ 2
        - ∑ i : Fin n, (((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) i.succ) ^ 2
      = (z 0) ^ 2 - ∑ i : Fin n, (z i.succ) ^ 2 := by
    rw [← lorentzJ_dotProduct n ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z),
      ← lorentzJ_dotProduct n z, hQ]
  have hzQ : 0 ≤ (z 0) ^ 2 - ∑ i : Fin n, (z i.succ) ^ 2 := by linarith [hz.2]
  have hyQ : 0 ≤ (((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) 0) ^ 2
      - ∑ i : Fin n, (((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) i.succ) ^ 2 := by
    linarith
  -- The time component is nonnegative: otherwise `-y ∈ L` forces `z = 0`.
  have hy0 : 0 ≤ ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) 0 := by
    by_contra hcon
    have hcon : ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) 0 < 0 := lt_of_not_ge hcon
    have hΛy : Λ *ᵥ ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec z Λ (lorentzJ n * Λᵀ * lorentzJ n),
        lorentz_right_inv n hΛ.1, Matrix.one_mulVec]
    have hnegy : (-((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)) ∈ LorentzCone n := by
      constructor
      · show 0 ≤ (-((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)) 0
        rw [Pi.neg_apply]
        linarith
      · show ∑ i : Fin n, ((-((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)) i.succ) ^ 2
          ≤ ((-((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)) 0) ^ 2
        simp only [Pi.neg_apply, neg_sq]
        linarith
    have hnegz : (-z) ∈ LorentzCone n := by
      have h := hΛ.2 _ hnegy
      rw [show Λ *ᵥ (-((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z)) = -z by
        rw [Matrix.mulVec_neg, hΛy]] at h
      exact h
    have hz0 : z 0 = 0 := le_antisymm (by have := hnegz.1; simpa using this) hz.1
    have hzsum : ∑ i : Fin n, (z i.succ) ^ 2 = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      calc ∑ i : Fin n, (z i.succ) ^ 2 ≤ (z 0) ^ 2 := hz.2
        _ = 0 := by rw [hz0]; norm_num
    have hzi : ∀ i : Fin n, z i.succ = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (z i.succ))).mp hzsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hz_eq : z = 0 := by
      funext i
      simp only [Pi.zero_apply]
      refine Fin.cases ?_ ?_ i
      · exact hz0
      · exact fun i' => hzi i'
    have hy_eq : (lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z = 0 := by
      rw [hz_eq]
      simp
    rw [hy_eq] at hcon
    simp at hcon
  constructor
  · exact hy0
  · linarith

/-- GAP 1, transpose direction: the transpose of a Lorentz matrix
preserves the future cone, since `Λᵀ = J Λ⁻¹ J`. -/
theorem lorentz_transpose_mem_cone {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {z : Fin (n + 1) → ℝ} (hz : z ∈ LorentzCone n) :
    Λᵀ *ᵥ z ∈ LorentzCone n := by
  have hT : Λᵀ = lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n) * lorentzJ n := by
    have h1 : lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n) * lorentzJ n
        = (lorentzJ n * lorentzJ n) * Λᵀ * (lorentzJ n * lorentzJ n) := by
      simp only [Matrix.mul_assoc]
    rw [h1, lorentzJ_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact lorentzJ_mem_cone' n (lorentz_inv_mem_cone n hΛ (lorentzJ_mem_cone' n hz))

/-! ### Theorem 3(a) -/

/-- Theorem 3(a) (paper §3): nesting `E ⊆ Δ ⊆ C` in a simplex with
`k + 1` vertices gives the decomposition of `W_E`.

RESTATEMENT (2026-12-09): the paper states this for an arbitrary simplex,
but that is FALSE without affine independence of the vertices. Counterexample
(`n = 3`): the flat disk `E` of radius `0.6` in the plane `z = 0` lies in the
square simplex with vertices `(±1/√2, ±1/√2, 0)` (affinely dependent), yet
`σ₁ + σ₂ + σ₃ = 1.2 > 1 = σ₀`, so no Lorentz decomposition of `W_E` exists
(the trace argument of part (c) gives `1.2 ≤ 1`). The paper's claim that `Δ`
is a limit of nondegenerate simplices in `(1+ε)Bⁿ` containing `E` fails here
too: for `ε < 0.2` no tetrahedron in `(1+ε)B³` contains `E`. The statement
below adds the affine-independence hypothesis; with it the barycentric
argument (`barycentric_coeffs`) is correct.

Proof: with `λ_j (c + T u) = α_j + β_jᵀ u` from `barycentric_coeffs`, set
`μ_j = β_j / α_j` (and `0` when `α_j = 0`, in which case `β_j = 0`); then
`μ_j ∈ B^m` since `Σᵢ (β_j i)² ≤ (α j)²`, and the coefficient identities give
`W_E = Σ_j α_j (1, v_j) (1, μ_j)ᵀ`. -/
theorem theorem3a {m k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {C : Set (Fin n → ℝ)}
    (h : ∃ v : Fin (k + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      EllipsoidGen n c T ⊆ SimplexGen n k v ∧ SimplexGen n k v ⊆ C) :
    HasLorentzDecompGen n k C (WEgen n c T) := by
  obtain ⟨v, hv, hEΔ, hΔC⟩ := h
  have hE : ∀ u ∈ unitBall m, c + T *ᵥ u ∈ convexHull ℝ (Set.range v) := by
    intro u hu
    exact hEΔ ⟨u, hu, rfl⟩
  obtain ⟨α, β, hα0, hcone, hαsum, hαc, hβsum, hβT⟩ := barycentric_coeffs n hv hE
  have hβ0 : ∀ j, α j = 0 → β j = 0 := by
    intro j hj
    funext i
    have hsum0 : ∑ i, (β j i) ^ 2 = 0 := by
      have hcc := hcone j
      rw [hj] at hcc
      have hnn : 0 ≤ ∑ i, (β j i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h0] at hcc
      exact le_antisymm hcc hnn
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (β j i))).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hαμ : ∀ j, α j • (fun i => if α j = 0 then (0 : ℝ) else β j i / α j) = β j := by
    intro j
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with hαj
    · simp [hβ0 j hαj]
    · rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hαj
  have hterm : ∀ j, α j • Matrix.vecMulVec (coneVec n (v j))
        (coneVec m (fun i => if α j = 0 then (0 : ℝ) else β j i / α j))
      = Matrix.vecMulVec (Fin.cons (1 : ℝ) (v j)) (Fin.cons (α j) (β j)) := by
    intro j
    rw [← Matrix.vecMulVec_smul]
    have h1 : coneVec n (v j) = Fin.cons (1 : ℝ) (v j) := rfl
    rw [h1]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [coneVec]
    · intro i'
      have hj := congrFun (hαμ j) i'
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      simp only [coneVec, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
      exact hj
  refine ⟨α, v, fun j i => if α j = 0 then (0 : ℝ) else β j i / α j, hα0, ?_, ?_, ?_⟩
  · intro j
    exact hΔC (subset_convexHull ℝ _ (Set.mem_range_self j))
  · intro j
    show ∑ i, ((fun i => if α j = 0 then (0 : ℝ) else β j i / α j) i) ^ 2 ≤ 1
    by_cases hαj : α j = 0
    · have hμ0 : (fun i => if α j = 0 then (0 : ℝ) else β j i / α j) = 0 := by
        funext i
        simp [hαj]
      rw [hμ0]
      simp
    · have hsum : ∑ i, ((fun i => if α j = 0 then (0 : ℝ) else β j i / α j) i) ^ 2
          = (∑ i, (β j i) ^ 2) / (α j) ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [hαj, ite_false, div_pow]
      rw [hsum]
      have hα2 : 0 < (α j) ^ 2 :=
        pow_pos (lt_of_le_of_ne (hα0 j) (Ne.symm hαj)) 2
      rw [div_le_iff₀ hα2]
      simpa using hcone j
  · rw [show (∑ j, α j • Matrix.vecMulVec (coneVec n (v j))
        (coneVec m (fun i => if α j = 0 then (0 : ℝ) else β j i / α j)))
      = ∑ j, Matrix.vecMulVec (Fin.cons (1 : ℝ) (v j)) (Fin.cons (α j) (β j)) from
        Finset.sum_congr rfl fun j _ => hterm j]
    ext i j'
    rw [Matrix.sum_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j', rfl⟩
    · rw [WEgen_apply_zero_zero]
      simp only [Matrix.vecMulVec_apply, Fin.cons_zero, one_mul]
      exact hαsum.symm
    · rw [WEgen_apply_zero_succ]
      simp only [Matrix.vecMulVec_apply, Fin.cons_zero, Fin.cons_succ, one_mul]
      exact (hβsum j').symm
    · rw [WEgen_apply_succ_zero]
      have hsum : (∑ j, (Fin.cons (1 : ℝ) (v j) : Fin (n + 1) → ℝ) i.succ *
            (Fin.cons (α j) (β j) : Fin (m + 1) → ℝ) 0)
          = (∑ j, α j • v j) i := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, mul_comm]
      simp only [Matrix.vecMulVec_apply]
      rw [hsum, hαc]
    · rw [WEgen_apply_succ_succ]
      simp only [Matrix.vecMulVec_apply, Fin.cons_succ]
      exact (hβT i j').symm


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
`m = n`, then `σ₁ + ⋯ + σₙ ≤ σ₀`.

RESTATEMENT (2026-12-09): the paper states this from the nesting predicate
alone, but that is FALSE without affine independence of the simplex vertices:
the flat-disk counterexample of Theorem 3(a) (`n = 3`, radius `0.6`) satisfies
`EllipsoidNested` and `LorentzSVD` with `σ = (1, 0.6, 0.6, 0)` yet
`σ₁ + σ₂ + σ₃ = 1.2 > 1`. The statement below takes the nesting with an
affinely independent simplex as hypothesis. NOTE: this changes the
hypothesis of the keystone lemma, so `Theorem1.lean` (which applies
`theorem3c` to `EllipsoidNested` directly) and `grace_danielsson_theorem1`
itself need the same affine-independence repair.

Proof: by Lemma 2 the nesting gives `W_E = Σ_j x_j y_jᵀ` with
`x_j, y_j ∈ L`. Conjugating by the inverse Lorentz matrix
`Λ⁻¹ = J Λᵀ J` (which preserves `L`, proved here since the corresponding
`IsLorentz` lemmas in `LorentzSVD.lean` are still `sorry`) and by `Pᵀ`
(which preserves `L` since `Pᵀ = J P⁻¹ J`), the diagonal matrix
`diag σ` has the same form, and the trace argument gives
`Σᵢ σᵢ = Σ_j x⃗_jᵀ y⃗_j ≤ Σ_j x_{j0} y_{j0} = σ₀`, the middle inequality
being Cauchy–Schwarz plus `|x⃗| ≤ x₀` on `L`. The interior hypothesis
mentioned in the paper's proof is NOT needed: `hsvd` already supplies the
Lorentz SVD data, so Proposition 5's hypothesis is discharged. -/
theorem theorem3c {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (n + 1) → ℝ}
    (hnest : ∃ v : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      Nesting n (Ellipsoid n c T) (SimplexGen n n v))
    (hsvd : LorentzSVD n (WE n c T) σ) :
    lorentzCriterion n σ := by
  obtain ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩ := hsvd
  obtain ⟨X, Y, hXL, hYL, hW⟩ := lemma2_i_imp_ii_WE n hnest
  have hdiag : Matrix.diagonal σ
      = ∑ j, Matrix.vecMulVec ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ X j) (Pᵀ *ᵥ Y j) := by
    have h1 : Matrix.diagonal σ
        = (lorentzJ n * Λᵀ * lorentzJ n) * (WE n c T) * P := by
      rw [Matrix.mul_assoc, hWP, ← Matrix.mul_assoc, lorentz_left_inv n hΛ.1,
        Matrix.one_mul]
    rw [h1, hW, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
  have hentry : ∀ i, σ i
      = ∑ j, ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ X j) i * (Pᵀ *ᵥ Y j) i := by
    intro i
    have h := congrFun (congrFun hdiag i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.vecMulVec_apply] at h
    exact h
  have hle : ∀ j, ∑ i : Fin n,
        ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ X j) i.succ * (Pᵀ *ᵥ Y j) i.succ
      ≤ ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ X j) 0 * (Pᵀ *ᵥ Y j) 0 := by
    intro j
    exact lorentzCone_spatial_dot_le n
      (lorentz_inv_mem_cone n hΛ (hXL j)) (lorentz_transpose_mem_cone n hP (hYL j))
  show ∑ i : Fin n, σ i.succ ≤ σ 0
  calc ∑ i : Fin n, σ i.succ
      = ∑ j, ∑ i : Fin n,
          ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ X j) i.succ * (Pᵀ *ᵥ Y j) i.succ := by
        rw [Finset.sum_congr rfl (fun i _ => hentry i.succ), Finset.sum_comm]
    _ ≤ ∑ j, ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ X j) 0 * (Pᵀ *ᵥ Y j) 0 :=
        Finset.sum_le_sum fun j _ => hle j
    _ = σ 0 := (hentry 0).symm


end GraceDanielsson
