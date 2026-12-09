import LeanFormalization.GraceDanielsson.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination

open scoped Matrix

/-!
# Grace–Danielsson: Lemma 2 (paper §2)

Lemma 2 reformulates the simplex-nesting problem as a rank-limited
separability problem. For a matrix `W` with `W (L ∖ {0}) ⊆ L ∖ {0}`,
the *steering set* is `E_W = π(W (L ∖ {0}))`, where `π(x) = x⃗ / x₀`.
The lemma relates

(i) there is a simplex `Δ` with `k + 1` vertices such that `E_W ⊆ Δ ⊆ Bⁿ`;

(ii) `W = Σ_{j=0}^k x_j y_jᵀ` with `x_j, y_j ∈ L`.

Then (ii)⇒(i) for every such `W`, and (i)⇒(ii) for `W = W_E`.

The proof of (ii)⇒(i) uses self-duality of the Lorentz cone
(`lorentzCone_dotProduct_nonneg`, proved in `Basic.lean`): for
`y ∈ L ∖ {0}`, `W y = Σ (y_jᵀ y) x_j` is a nonnegative combination of
the `x_j`, so `π(W y)` is a convex combination of the `π(x_j)`.

The proof of (i)⇒(ii) for `W_E` uses barycentric coordinates on the
simplex: `λ_j (c + T u) = α_j + β_jᵀ u` with `α_j ≥ |β_j|`, and comparing
coefficients gives `W_E = Σ (1, v_j) (α_j, β_j)ᵀ`. Barycentric
coordinates on a general (possibly degenerate) simplex, and the
limiting argument for the affinely dependent case, are not formalised
here; the statement is recorded faithfully with a `sorry` and a
proof sketch.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-- Projectivisation `π(x) = x⃗ / x₀` (paper §1). Defined for all `x`
by the convention `a / 0 = 0`; it is used only for `x₀ > 0`. -/
noncomputable def proj (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => x i.succ / x 0

/-- The steering set `E_W = π(W (L ∖ {0}))` (paper §2). -/
def SteeringSet (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ y ∈ LorentzCone n, y ≠ 0 ∧ z = proj n (W *ᵥ y)}

/-- Condition (ii) of Lemma 2: `W` is a finite sum of rank-one terms
`x_j y_jᵀ` with `x_j, y_j ∈ L` (paper §2). -/
def HasLorentzDecomp (k : ℕ) (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∃ x y : Fin (k + 1) → Fin (n + 1) → ℝ,
    (∀ j, x j ∈ LorentzCone n) ∧ (∀ j, y j ∈ LorentzCone n) ∧
      W = ∑ j, Matrix.vecMulVec (x j) (y j)

/-- A simplex with `k + 1` vertices (possibly degenerate): the convex
hull of `k + 1` points. Paper §2 uses simplices with an arbitrary
number of vertices; `Simplex n` is the case `k = n`. -/
def SimplexGen (k : ℕ) (v : Fin (k + 1) → Fin n → ℝ) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range v)

/-! ### Helper lemmas -/

/-- A nonzero vector in the future cone has positive time component. -/
theorem lorentzCone_pos_of_ne_zero {x : Fin (n + 1) → ℝ}
    (hx : x ∈ LorentzCone n) (hx0 : x ≠ 0) : 0 < x 0 := by
  obtain ⟨hx0', hx2⟩ := hx
  rcases hx0'.eq_or_lt with h | h
  · exfalso
    apply hx0
    have hsum : ∑ i : Fin n, (x i.succ) ^ 2 = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      calc ∑ i : Fin n, (x i.succ) ^ 2 ≤ (x 0) ^ 2 := hx2
        _ = 0 := by rw [← h]; norm_num
    have hxi : ∀ i : Fin n, x i.succ = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (x i.succ))).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    funext i
    simp only [Pi.zero_apply]
    refine Fin.cases ?_ ?_ i
    · exact h.symm
    · exact fun i' => hxi i'
  · exact h

/-- The projectivisation of a nonzero future vector lies in the unit ball. -/
theorem proj_mem_unitBall {x : Fin (n + 1) → ℝ}
    (hx : x ∈ LorentzCone n) (hx0 : x ≠ 0) : proj n x ∈ unitBall n := by
  have hpos : 0 < x 0 := lorentzCone_pos_of_ne_zero n hx hx0
  obtain ⟨_, hx2⟩ := hx
  have hsum : ∑ i : Fin n, (x i.succ / x 0) ^ 2
      = (∑ i : Fin n, (x i.succ) ^ 2) / (x 0) ^ 2 := by
    simp only [div_pow, ← Finset.sum_div]
  change ∑ i : Fin n, (x i.succ / x 0) ^ 2 ≤ 1
  rw [hsum, div_le_one (pow_pos hpos 2)]
  exact hx2

/-- The closed unit ball is convex. -/
theorem convex_unitBall : Convex ℝ (unitBall n) := by
  intro x hx y hy a b ha hb hab
  have hx' : ∑ i, (x i) ^ 2 ≤ 1 := hx
  have hy' : ∑ i, (y i) ^ 2 ≤ 1 := hy
  have key : ∀ i, (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
    intro i
    have hident : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2
        = a * b * (x i - y i) ^ 2 := by
      have h : (a + b) * (a * (x i) ^ 2 + b * (y i) ^ 2) - (a * x i + b * y i) ^ 2
          = a * b * (x i - y i) ^ 2 := by ring
      rw [hab] at h
      simpa using h
    have hnonneg : 0 ≤ a * b * (x i - y i) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  simp only [unitBall, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i, (a * x i + b * y i) ^ 2
      ≤ ∑ i, (a * (x i) ^ 2 + b * (y i) ^ 2) :=
        Finset.sum_le_sum fun i _ => key i
    _ = a * ∑ i, (x i) ^ 2 + b * ∑ i, (y i) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha)
          (mul_le_mul_of_nonneg_left hy' hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- A rank-one matrix applied to a vector (real case). -/
theorem vecMulVec_mulVec_real (u v w : Fin (n + 1) → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Lemma 2 -/

/-- Lemma 2, direction (ii)⇒(i) (paper §2): if `W` is a finite sum of
rank-one terms `x_j y_jᵀ` with `x_j, y_j ∈ L`, and `W` maps `L ∖ {0}`
into itself, then the steering set `E_W` is contained in the simplex
spanned by the `π(x_j)`, which lies in `Bⁿ`. -/
theorem lemma2_ii_imp_i {k : ℕ} {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hW : ∀ y ∈ LorentzCone n, y ≠ 0 → W *ᵥ y ∈ LorentzCone n ∧ W *ᵥ y ≠ 0)
    (hdec : HasLorentzDecomp n k W) :
    ∃ v : Fin (k + 1) → Fin n → ℝ,
      Nesting n (SteeringSet n W) (SimplexGen n k v) := by
  obtain ⟨x, y, hxL, hyL, hWdec⟩ := hdec
  classical
  -- The vertices of the simplex: the projectivisations of the `x j`
  -- (with `0` standing in for the dropped terms with `x j = 0`).
  set v : Fin (k + 1) → Fin n → ℝ :=
    fun j => if x j = 0 then 0 else proj n (x j) with hv_def
  refine ⟨v, ⟨?_, ?_⟩⟩
  · -- `E_W ⊆ Δ`: write `π(W y₀)` as a convex combination of the `π(x j)`.
    intro z hz
    obtain ⟨y₀, hy₀L, hy₀ne, rfl⟩ := hz
    obtain ⟨hwL, hwne⟩ := hW y₀ hy₀L hy₀ne
    have hwpos : 0 < (W *ᵥ y₀) 0 := lorentzCone_pos_of_ne_zero n hwL hwne
    have hw0ne : (W *ᵥ y₀) 0 ≠ 0 := ne_of_gt hwpos
    -- The coefficients `c j = y j ⬝ᵥ y₀` are nonnegative (self-duality).
    set c : Fin (k + 1) → ℝ := fun j => y j ⬝ᵥ y₀ with hc_def
    have hc0 : ∀ j, 0 ≤ c j :=
      fun j => lorentzCone_dotProduct_nonneg n (hyL j) hy₀L
    -- `W y₀ = Σ j, (c j) • x j`.
    have hWy : W *ᵥ y₀ = ∑ j, c j • x j := by
      rw [hWdec, Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun j _ => vecMulVec_mulVec_real n (x j) (y j) y₀
    -- Time and space components of `W y₀`.
    have hw0 : (W *ᵥ y₀) 0 = ∑ j, c j * x j 0 := by
      rw [hWy]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hws : ∀ i : Fin n, (W *ᵥ y₀) i.succ = ∑ j, c j * x j i.succ := by
      intro i
      rw [hWy]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- The convex weights `w j = c j * x j 0 / (W y₀) 0`.
    set wgt : Fin (k + 1) → ℝ := fun j => c j * x j 0 / (W *ᵥ y₀) 0 with hwgt_def
    have hwgt0 : ∀ j ∈ Finset.univ, 0 ≤ wgt j := by
      intro j _
      simp only [hwgt_def]
      exact div_nonneg (mul_nonneg (hc0 j) (hxL j).1) (le_of_lt hwpos)
    have hwgtsum : ∑ j, wgt j = 1 := by
      simp only [hwgt_def]
      rw [← Finset.sum_div, ← hw0]
      exact div_self hw0ne
    -- The centre of mass of the `v j` with weights `wgt` is `π(W y₀)`.
    have hcm : Finset.univ.centerMass wgt v = proj n (W *ᵥ y₀) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwgtsum]
      funext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ j, wgt j * v j i = c j * x j i.succ / (W *ᵥ y₀) 0 := by
        intro j
        by_cases hj : x j = 0
        · simp [hwgt_def, hv_def, hj]
        · have hxj0 : x j 0 ≠ 0 :=
            ne_of_gt (lorentzCone_pos_of_ne_zero n (hxL j) hj)
          have hvj : v j = proj n (x j) := by simp [hv_def, hj]
          rw [hvj]
          change (c j * x j 0 / (W *ᵥ y₀) 0) * (x j i.succ / x j 0)
            = c j * x j i.succ / (W *ᵥ y₀) 0
          rw [div_mul_div_comm,
            show c j * x j 0 * x j i.succ = (c j * x j i.succ) * x j 0 by ring,
            mul_div_mul_right _ _ hxj0]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div, ← hws i]
      rfl
    rw [← hcm]
    change Finset.univ.centerMass wgt v ∈ convexHull ℝ (Set.range v)
    exact Finset.centerMass_mem_convexHull Finset.univ hwgt0
      (by rw [hwgtsum]; exact one_pos) (fun j _ => Set.mem_range_self j)
  · -- `Δ ⊆ Bⁿ`: every vertex is in `Bⁿ` and `Bⁿ` is convex.
    apply convexHull_min
    · intro z hz
      obtain ⟨j, rfl⟩ := hz
      by_cases hj : x j = 0
      · simp [hv_def, hj, unitBall]
      · have h := proj_mem_unitBall n (hxL j) hj
        simpa [hv_def, hj] using h
    · exact convex_unitBall n

/-- Lemma 2, direction (i)⇒(ii), for `W = W_E` (paper §2): if the
ellipsoid `E` is contained in a simplex `Δ` with `k + 1` vertices
inside `Bⁿ`, then `W_E` admits a Lorentz decomposition with `k + 1`
terms.

Proof sketch (paper §2, not formalised): let `Δ = conv{v₀, …, v_k}`.
If the `v_j` are affinely independent, their barycentric coordinates
`λ_j(x)` are affine functions on `aff Δ`, so
`λ_j(c + T u) = α_j + β_jᵀ u` for some `α_j ∈ ℝ`, `β_j ∈ ℝⁿ`.
Nonnegativity of `λ_j` on `|u| ≤ 1` gives `α_j ≥ |β_j|`. Comparing
coefficients in `c + T u = Σ_j (α_j + β_jᵀ u) v_j` and `Σ_j λ_j = 1`
gives `Σ_j α_j = 1`, `Σ_j β_j = 0`, `Σ_j α_j v_j = c` and
`Σ_j v_j β_jᵀ = T`. These identities say exactly that
`W_E = Σ_j (1, v_j) (α_j, β_j)ᵀ`, and `(1, v_j) ∈ L` (since
`v_j ∈ Δ ⊆ Bⁿ`) and `(α_j, β_j) ∈ L` (since `α_j ≥ |β_j|`).
If the `v_j` are affinely dependent, `Δ` is a limit of nondegenerate
simplices in `(1 + ε) Bⁿ` containing `E`; the corresponding
decompositions have bounded terms (the `α_j` sum to `1`), so a
convergent subsequence gives the decomposition for `Δ`.
Formalising this requires barycentric coordinates on simplices and a
compactness/limit argument, which are not attempted here. -/
theorem lemma2_i_imp_ii_WE {k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : ∃ v : Fin (k + 1) → Fin n → ℝ,
      Nesting n (Ellipsoid n c T) (SimplexGen n k v)) :
    HasLorentzDecomp n k (WE n c T) := by
  sorry

/-! ### The matrix `W_E` acting on vectors -/

/-- The time component of `W_E y` is `y₀` (paper §2, Eq. (2)). -/
theorem WE_mulVec_zero {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (y : Fin (n + 1) → ℝ) : (WE n c T *ᵥ y) 0 = y 0 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
  simp

/-- The spatial components of `W_E y` are `c y₀ + T y⃗`. -/
theorem WE_mulVec_succ {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (y : Fin (n + 1) → ℝ) (i : Fin n) :
    (WE n c T *ᵥ y) i.succ = c i * y 0 + (T *ᵥ fun j => y j.succ) i := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
  simp [Matrix.mulVec_apply_eq_sum]

/-- The steering set of `W_E` is the ellipsoid `E` itself
(paper §2: `W_E (1, u) = (1, c + T u)`, so `E_{W_E} = E`). -/
theorem steeringSet_WE {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ} :
    SteeringSet n (WE n c T) = Ellipsoid n c T := by
  ext z
  constructor
  · rintro ⟨y, hyL, hyne, rfl⟩
    have hy0 : 0 < y 0 := lorentzCone_pos_of_ne_zero n hyL hyne
    have hy0ne : y 0 ≠ 0 := ne_of_gt hy0
    refine ⟨fun i => y i.succ / y 0, ?_, ?_⟩
    · -- `y⃗ / y₀ ∈ Bⁿ` since `y ∈ L`.
      change ∑ i : Fin n, (y i.succ / y 0) ^ 2 ≤ 1
      have hsum : ∑ i : Fin n, (y i.succ / y 0) ^ 2
          = (∑ i : Fin n, (y i.succ) ^ 2) / (y 0) ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
      rw [hsum, div_le_one (pow_pos hy0 2)]
      exact hyL.2
    · -- `π(W_E y) = c + T *ᵥ (y⃗ / y₀)`.
      funext i
      have hT : (T *ᵥ fun j => y j.succ / y 0) i
          = (T *ᵥ fun j => y j.succ) i / y 0 := by
        rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
        simp only [← mul_div_assoc, ← Finset.sum_div]
      change (WE n c T *ᵥ y) i.succ / (WE n c T *ᵥ y) 0
        = (c + T *ᵥ fun j => y j.succ / y 0) i
      rw [WE_mulVec_succ, WE_mulVec_zero, Pi.add_apply, hT]
      field_simp
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Fin.cons 1 u, ?_, ?_, ?_⟩
    · -- `(1, u) ∈ L` since `u ∈ Bⁿ`.
      constructor
      · simp
      · simp only [Fin.cons_succ, Fin.cons_zero]
        simpa using hu
    · -- `(1, u) ≠ 0`.
      intro hcon
      have h1 : (Fin.cons 1 u : Fin (n + 1) → ℝ) 0 = 0 := by rw [hcon]; rfl
      simp at h1
    · -- `π(W_E (1, u)) = c + T *ᵥ u`.
      funext i
      change (c + T *ᵥ u) i
        = (WE n c T *ᵥ Fin.cons 1 u) i.succ / (WE n c T *ᵥ Fin.cons 1 u) 0
      rw [WE_mulVec_succ, WE_mulVec_zero, Pi.add_apply]
      simp

/-- Lemma 2 for `W_E`, both directions combined: nesting of `E` in a
`(k+1)`-vertex simplex inside `Bⁿ` is equivalent to a Lorentz
decomposition of `W_E` with `k + 1` terms, whenever `W_E` maps
`L ∖ {0}` into itself (which is the case exactly when `E ⊆ Bⁿ`,
paper §2). The (i)⇒(ii) direction is the `sorry` in
`lemma2_i_imp_ii_WE` above. -/
theorem lemma2_WE_iff {k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n c T *ᵥ y ∈ LorentzCone n ∧ WE n c T *ᵥ y ≠ 0) :
    HasLorentzDecomp n k (WE n c T) ↔
      ∃ v : Fin (k + 1) → Fin n → ℝ,
        Nesting n (Ellipsoid n c T) (SimplexGen n k v) := by
  constructor
  · intro hdec
    obtain ⟨v, hnest⟩ := lemma2_ii_imp_i n hW hdec
    rw [steeringSet_WE n] at hnest
    exact ⟨v, hnest⟩
  · intro hnest
    exact lemma2_i_imp_ii_WE n hnest

end GraceDanielsson
