import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.Centred
import LeanFormalization.GraceDanielsson.Lemma2
import LeanFormalization.GraceDanielsson.LorentzSVD
import LeanFormalization.GraceDanielsson.Theorem3

open scoped Matrix

/-!
# Grace–Danielsson Theorem 1: the main theorem

Paper §4 (Theorem 1). Let `E` be an ellipsoid in the unit ball `Bⁿ` with
associated matrix `W_E`, and let `σ₀ ≥ σ₁ ≥ ⋯ ≥ σₙ` be its Lorentz singular
values (the singular values of `W_E` relative to the Lorentz group). Then
there is an `n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `σ₁ + ⋯ + σₙ ≤ σ₀`.

* Necessity is Theorem 3(c) (`Theorem3.lean`): a nested simplex gives a
  Lorentz decomposition of `W_E`, and the trace argument gives the
  criterion. It is a `sorry` there; this file only applies it.
* Sufficiency is the assembly done here: the Lorentz SVD
  (`LorentzSVD.lean`, Proposition 5) writes `W_E = Λ · diag σ · P⁻¹`;
  writing `diag σ = σ₀ · D` with `D = diag (1, σ₁/σ₀, …, σₙ/σ₀)` and
  using the centred decomposition of `D` (`Centred.lean`, Proposition 7)
  gives a Lorentz decomposition of `W_E`; Lemma 2 (ii)⇒(i)
  (`Lemma2.lean`) then produces the simplex, and `E_{W_E} = E`
  (`steeringSet_WE`) identifies it with `E`.

The paper states Theorem 1 for `E` contained in the *interior* of `Bⁿ`
(that is the hypothesis of Proposition 5: `W_E` maps `L ∖ {0}` into the
interior of `L`). The main theorem below takes that hypothesis in its
`W_E`-form, as required by Lemma 2; `WE_maps_cone_of_ellipsoid_interior`
derives it from the paper's hypothesis, and
`grace_danielsson_theorem1_interior` restates the theorem in the paper's
form.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-- `J` preserves the future Lorentz cone: it flips the spatial signs,
so `x₀` and `∑ xᵢ²` are unchanged. -/
theorem lorentzJ_mem_cone {x : Fin (n + 1) → ℝ} (hx : x ∈ LorentzCone n) :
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

/-- The Lorentz cone is closed under nonnegative scaling. -/
theorem lorentzCone_smul {x : Fin (n + 1) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ LorentzCone n) : r • x ∈ LorentzCone n := by
  rw [mem_lorentzCone] at hx ⊢
  obtain ⟨hx0, hx2⟩ := hx
  constructor
  · show 0 ≤ (r • x) 0
    rw [Pi.smul_apply]
    exact mul_nonneg hr hx0
  · have hsum : ∑ i : Fin n, ((r • x) i.succ) ^ 2
        = r ^ 2 * ∑ i : Fin n, (x i.succ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply]
      ring
    have h0 : (r • x) 0 = r * x 0 := Pi.smul_apply _ _ _
    rw [hsum, h0, mul_pow]
    exact mul_le_mul_of_nonneg_left hx2 (sq_nonneg r)

/-- `SimplexGen` with `k = n` is the `n`-simplex of `Basic.lean`. -/
theorem simplexGen_eq_simplex (v : Fin (n + 1) → Fin n → ℝ) :
    SimplexGen n n v = Simplex n v := rfl

/-- If `E` is contained in the interior of the ball, then `W_E` maps
nonzero future vectors to nonzero future vectors (the hypothesis of
Proposition 5; paper §4). Proof sketch: for `y ∈ L ∖ {0}`, `y₀ > 0`,
and `u = y⃗ / y₀` has `∑ uᵢ² ≤ 1`, so `c + Tu ∈ E` lies in the
interior of the ball; `W_E y = y₀ · (1, c + Tu)`, hence `(W_E y)₀ = y₀`
and `∑ (W_E y)ᵢ² = y₀² ∑ (c + Tu)ᵢ² < y₀²`. -/
theorem WE_maps_cone_of_ellipsoid_interior {c : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ x ∈ Ellipsoid n c T, ∑ i, (x i) ^ 2 < 1) :
    ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n c T *ᵥ y ∈ LorentzCone n ∧ WE n c T *ᵥ y ≠ 0 := by
  intro y hy hyne
  have hy0 : 0 < y 0 := lorentzCone_pos_of_ne_zero n hy hyne
  have hy0' : y 0 ≠ 0 := ne_of_gt hy0
  -- Entries of `W_E *ᵥ y`.
  have hWE0 : (WE n c T *ᵥ y) 0 = y 0 := by
    show (∑ j, WE n c T 0 j * y j) = y 0
    rw [Fin.sum_univ_succ]
    simp [WE]
  have hWEsucc : ∀ i : Fin n,
      (WE n c T *ᵥ y) i.succ = c i * y 0 + (T *ᵥ fun j => y j.succ) i := by
    intro i
    show (∑ j, WE n c T i.succ j * y j) = c i * y 0 + (T *ᵥ fun j => y j.succ) i
    rw [Fin.sum_univ_succ]
    simp only [WE_apply_succ_zero, WE_apply_succ_succ]
    congr 1
  -- The point `c + Tu` is in `E`, where `u = y⃗ / y₀`.
  set u : Fin n → ℝ := fun j => y j.succ / y 0 with hu_def
  have hu_sum : ∑ i, (u i) ^ 2 ≤ 1 := by
    have h1 : ∑ i, (u i) ^ 2 = (∑ i : Fin n, (y i.succ) ^ 2) / (y 0) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow]
    rw [h1, div_le_one (pow_pos hy0 2)]
    exact hy.2
  have hz : c + T *ᵥ u ∈ Ellipsoid n c T := ⟨u, hu_sum, rfl⟩
  have hzlt := hE _ hz
  -- `(W_E y) i.succ = y₀ * (c + Tu) i`.
  have hsucc_eq : ∀ i : Fin n,
      (WE n c T *ᵥ y) i.succ = y 0 * (c + T *ᵥ u) i := by
    intro i
    rw [hWEsucc i]
    have hTu : (T *ᵥ fun j => y j.succ) i = y 0 * (T *ᵥ u) i := by
      show (∑ j, T i j * y j.succ) = y 0 * ∑ j, T i j * u j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hu_def]
      field_simp
    rw [hTu]
    simp only [Pi.add_apply]
    ring
  constructor
  · rw [mem_lorentzCone]
    refine ⟨by rw [hWE0]; exact le_of_lt hy0, ?_⟩
    rw [hWE0]
    calc ∑ i : Fin n, ((WE n c T *ᵥ y) i.succ) ^ 2
        = (y 0) ^ 2 * ∑ i, ((c + T *ᵥ u) i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hsucc_eq i]
          ring
      _ ≤ (y 0) ^ 2 := by
          have h1 : (y 0) ^ 2 * ∑ i, ((c + T *ᵥ u) i) ^ 2 ≤ (y 0) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hzlt) (le_of_lt (pow_pos hy0 2))
          simpa using h1
  · intro hzero
    have h0 : (WE n c T *ᵥ y) 0 = 0 := by
      rw [hzero]
      rfl
    rw [hWE0] at h0
    exact absurd h0 hy0'

/-- **Theorem 1 (Grace–Danielsson, paper §4).** Let `E` be the ellipsoid
with data `(c, T)`, let `σ` be its Lorentz singular values (a Lorentz
SVD of `W_E`), and assume `W_E` maps nonzero future vectors to nonzero
future vectors (equivalently, `E` lies in the interior of the ball;
see `WE_maps_cone_of_ellipsoid_interior`). Then `E` admits an
`n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `σ₁ + ⋯ + σₙ ≤ σ₀`.

Necessity is Theorem 3(c) (a `sorry` there); sufficiency is proved here
from the Lorentz SVD, the centred decomposition (Proposition 7), and
Lemma 2 (ii)⇒(i). -/
theorem grace_danielsson_theorem1 {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (n + 1) → ℝ}
    (hW : ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n c T *ᵥ y ∈ LorentzCone n ∧ WE n c T *ᵥ y ≠ 0)
    (hsvd : LorentzSVD n (WE n c T) σ) :
    EllipsoidNested n c T ↔ lorentzCriterion n σ := by
  constructor
  · intro hnest
    exact theorem3c n hnest hsvd
  · intro hcrit
    obtain ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩ := hsvd
    -- Scaled singular values `aᵢ = σᵢ₊₁ / σ₀`, satisfying `∑ aᵢ ≤ 1`.
    set a : Fin n → ℝ := fun i => σ i.succ / σ 0 with ha_def
    have ha_nonneg : ∀ i, 0 ≤ a i :=
      fun i => div_nonneg (hσ i.succ).1 hσ0.le
    have ha_sum : ∑ i, a i ≤ 1 := by
      have hsum : ∑ i, a i = (∑ i : Fin n, σ i.succ) / σ 0 := by
        simp only [ha_def, Finset.sum_div]
      rw [hsum, div_le_one hσ0]
      exact hcrit
    obtain ⟨u, huL, huD⟩ := centred_decomp n a ha_nonneg ha_sum
    -- `diag σ = σ₀ • diag (1, a₁, …, aₙ)`.
    have hdiag : Matrix.diagonal σ
        = σ 0 • Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) a) := by
      ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
      · by_cases hij : i' = j'
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            Fin.cons_succ, ha_def, smul_eq_mul]
          field_simp
        · have hne : i'.succ ≠ j'.succ := by simpa using hij
          simp [Matrix.diagonal_apply_ne _ hne]
    -- `W_E = Λ · diag σ · (J Pᵀ J)`, since `P⁻¹ = J Pᵀ J`.
    have hPinv : P * (lorentzJ n * Pᵀ * lorentzJ n) = 1 := lorentz_right_inv n hP.1
    have hWmat : WE n c T
        = Λ * Matrix.diagonal σ * (lorentzJ n * Pᵀ * lorentzJ n) := by
      have h1 : WE n c T * (P * (lorentzJ n * Pᵀ * lorentzJ n))
          = Λ * Matrix.diagonal σ * (lorentzJ n * Pᵀ * lorentzJ n) := by
        rw [← Matrix.mul_assoc, hWP]
      rwa [hPinv, Matrix.mul_one] at h1
    -- Substitute the diagonal and the centred decomposition.
    rw [hdiag, huD] at hWmat
    -- `(J Pᵀ J)ᵀ = J P J`.
    have hMT : (lorentzJ n * Pᵀ * lorentzJ n)ᵀ = lorentzJ n * P * lorentzJ n := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        lorentzJ_transpose, Matrix.mul_assoc]
    -- The Lorentz decomposition of `W_E` (Lemma 2 (ii)).
    have hdecomp : HasLorentzDecomp n n (WE n c T) := by
      refine ⟨fun k => σ 0 • (Λ *ᵥ u k), fun k => (lorentzJ n * P * lorentzJ n) *ᵥ u k,
        ?_, ?_, ?_⟩
      · intro k
        exact lorentzCone_smul n (le_of_lt hσ0) (hΛ.2 _ (huL k))
      · intro k
        have h3 : lorentzJ n *ᵥ (P *ᵥ (lorentzJ n *ᵥ u k)) ∈ LorentzCone n :=
          lorentzJ_mem_cone n (hP.2 _ (lorentzJ_mem_cone n (huL k)))
        have h4 : (lorentzJ n * P * lorentzJ n) *ᵥ u k
            = lorentzJ n *ᵥ (P *ᵥ (lorentzJ n *ᵥ u k)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        show (lorentzJ n * P * lorentzJ n) *ᵥ u k ∈ LorentzCone n
        rwa [h4]
      · rw [hWmat, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
          Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro k _
        beta_reduce
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.smul_vecMulVec]
        congr 1
        rw [← Matrix.mulVec_transpose, hMT]
    -- Lemma 2 (ii)⇒(i) gives the simplex; `E_{W_E} = E` identifies it.
    obtain ⟨v, hv⟩ := lemma2_ii_imp_i n hW hdecomp
    rw [steeringSet_WE n, simplexGen_eq_simplex] at hv
    exact ⟨v, hv⟩

/-- **Theorem 1 in the paper's form:** `E` contained in the interior of
the ball. -/
theorem grace_danielsson_theorem1_interior {c : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} {σ : Fin (n + 1) → ℝ}
    (hE : ∀ x ∈ Ellipsoid n c T, ∑ i, (x i) ^ 2 < 1)
    (hsvd : LorentzSVD n (WE n c T) σ) :
    EllipsoidNested n c T ↔ lorentzCriterion n σ :=
  grace_danielsson_theorem1 n (WE_maps_cone_of_ellipsoid_interior n hE) hsvd

end GraceDanielsson
