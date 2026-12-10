import LeanFormalization.GraceDanielsson.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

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
coefficients gives `W_E = Σ (1, v_j) (α_j, β_j)ᵀ`. The barycentric
coordinates are formalised in `barycentric_coeffs` below, for an
affinely independent simplex. Affine independence is essential: the
statement without it is false (see the counterexample in the
docstring of `lemma2_i_imp_ii_WE`), and the paper's limiting
argument for the affinely dependent case does not hold as written.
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

/-! ### Barycentric coordinates on a simplex -/

/-- Weights for a point of the convex hull of `v`: if `v` is affinely
independent, every point of `conv (range v)` is a convex combination
of the `v j` with weights indexed by `j`. -/
theorem exists_weights_of_mem_convexHull_range {k : ℕ}
    {v : Fin (k + 1) → Fin n → ℝ} (hv : AffineIndependent ℝ v)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Fin (k + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      x = ∑ j, w j • v j := by
  have hvinj : Function.Injective v := hv.injective
  have hrange : Set.range v = ↑(Finset.univ.image v) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hrange, Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hwsum, hcm⟩ := hx
  have hcm' : (Finset.univ.image v).centerMass w id
      = ∑ y ∈ Finset.univ.image v, w y • y := by
    simpa only [id_eq] using Finset.centerMass_eq_of_sum_1 _ id hwsum
  rw [hcm'] at hcm
  refine ⟨fun j => w (v j), fun j => hw0 _ (Finset.mem_image_of_mem v (Finset.mem_univ j)), ?_, ?_⟩
  · have hsum : ∑ j, w (v j) = ∑ y ∈ Finset.univ.image v, w y := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hvinj hab
    rw [hsum, hwsum]
  · rw [← hcm, Finset.sum_image]
    intro a _ b _ hab
    exact hvinj hab

/-- The lifted vertices `(1, v j)` are linearly independent when the
`v j` are affinely independent. -/
theorem linearIndependent_coneVec_of_affineIndependent {k : ℕ}
    {v : Fin (k + 1) → Fin n → ℝ} (hv : AffineIndependent ℝ v) :
    LinearIndependent ℝ (fun j => (Fin.cons (1 : ℝ) (v j) : Fin (n + 1) → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg0 : ∑ j, g j = 0 := by
    have h := congrFun hg 0
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero,
      mul_one, Pi.zero_apply] using h
  have hg1 : ∑ j, g j • v j = 0 := by
    funext i
    have h := congrFun hg i.succ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ,
      Pi.zero_apply] using h
  have h := (affineIndependent_iff (p := v)).mp hv Finset.univ g hg0 hg1
  intro i
  exact h i (Finset.mem_univ i)

/-- The barycentric-coefficient lemma (paper §2, proof of Lemma 2,
non-degenerate case): for an affinely independent simplex containing
the ellipsoid `E = {c + T u : |u| ≤ 1}`, the barycentric coordinates
`λ j (c + T u) = α j + (β j) ⬝ᵥ u` satisfy `α j ≥ |β j|` and the
coefficient identities that give `W_E = Σ (1, v j) (α j, β j)ᵀ`. -/
theorem barycentric_coeffs {m k : ℕ} {v : Fin (k + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v)
    {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    (hE : ∀ u ∈ unitBall m, c + T *ᵥ u ∈ convexHull ℝ (Set.range v)) :
    ∃ (α : Fin (k + 1) → ℝ) (β : Fin (k + 1) → Fin m → ℝ),
      (∀ j, 0 ≤ α j) ∧
      (∀ j, ∑ i, (β j i) ^ 2 ≤ (α j) ^ 2) ∧
      (∑ j, α j = 1) ∧
      (∑ j, α j • v j = c) ∧
      (∀ i, ∑ j, β j i = 0) ∧
      (∀ i i', ∑ j, v j i * β j i' = T i i') := by
  classical
  -- The lifted vertices, and the coordinate-evaluation formulas.
  set V : Fin (k + 1) → Fin (n + 1) → ℝ :=
    fun j => (Fin.cons (1 : ℝ) (v j) : Fin (n + 1) → ℝ) with hVdef
  have hVlin : LinearIndependent ℝ V :=
    linearIndependent_coneVec_of_affineIndependent n hv
  have ev0 : ∀ a : Fin (k + 1) → ℝ, (∑ j, a j • V j) 0 = ∑ j, a j := by
    intro a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hVdef]
    exact Finset.sum_congr rfl fun j _ => by rw [Fin.cons_zero, mul_one]
  have evs : ∀ (a : Fin (k + 1) → ℝ) (i : Fin n),
      (∑ j, a j • V j) i.succ = (∑ j, a j • v j) i := by
    intro a i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hVdef]
    exact Finset.sum_congr rfl fun j _ => by rw [Fin.cons_succ]
  -- Uniqueness of coordinates.
  have huniq : ∀ a b : Fin (k + 1) → ℝ,
      (∑ j, a j • V j) = (∑ j, b j • V j) → a = b := by
    intro a b hab
    have hsub : (∑ j, (a j - b j) • V j) = 0 := by
      have h1 : (∑ j, (a j - b j) • V j)
          = ∑ j, (a j • V j - b j • V j) := by
        exact Finset.sum_congr rfl fun j _ => sub_smul _ _ _
      rw [h1, Finset.sum_sub_distrib, hab, sub_self]
    have h0 := (Fintype.linearIndependent_iff (v := V)).mp hVlin _ hsub
    funext j
    exact sub_eq_zero.mp (h0 j)
  -- The unit ball facts.
  have h0mem : (0 : Fin m → ℝ) ∈ unitBall m := by
    show ∑ i, ((0 : Fin m → ℝ) i) ^ 2 ≤ 1
    simp
  have hsinglemem : ∀ i : Fin m, Pi.single i (1 : ℝ) ∈ unitBall m := by
    intro i
    show ∑ i', (Pi.single i (1 : ℝ) i') ^ 2 ≤ (1 : ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      rw [Pi.single_eq_of_ne hi']
      simp
    · simp
  -- `α` from the weights of `c`.
  have hc_mem : c ∈ convexHull ℝ (Set.range v) := by
    have h := hE 0 h0mem
    rwa [Matrix.mulVec_zero, add_zero] at h
  obtain ⟨α, hα0, hαsum, hαc⟩ := exists_weights_of_mem_convexHull_range n hv hc_mem
  have hAα : (∑ j, α j • V j) = (Fin.cons (1 : ℝ) c : Fin (n + 1) → ℝ) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rw [ev0, hαsum]; rfl
    · rw [evs, hαc]; rfl
  -- `β` from the weights of `c + T eᵢ`, shifted by `α`.
  have hw : ∀ i' : Fin m, ∃ w : Fin (k + 1) → ℝ, (∀ j, 0 ≤ w j) ∧
      ∑ j, w j = 1 ∧ c + T *ᵥ Pi.single i' (1 : ℝ) = ∑ j, w j • v j := by
    intro i'
    have hmem : c + T *ᵥ Pi.single i' (1 : ℝ) ∈ convexHull ℝ (Set.range v) :=
      hE _ (hsinglemem i')
    obtain ⟨w, hw0, hwsum, hwx⟩ := exists_weights_of_mem_convexHull_range n hv hmem
    exact ⟨w, hw0, hwsum, hwx⟩
  choose w hw0 hwsum hwx using hw
  set β : Fin (k + 1) → Fin m → ℝ := fun j i' => w i' j - α j with hβdef
  have hAβ : ∀ i' : Fin m, (∑ j, β j i' • V j)
      = (Fin.cons (0 : ℝ) (T *ᵥ Pi.single i' (1 : ℝ)) : Fin (n + 1) → ℝ) := by
    intro i'
    have h1 : (∑ j, β j i' • V j)
        = (∑ j, w i' j • V j) - (∑ j, α j • V j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hβdef]; exact sub_smul _ _ _
    have h2 : (∑ j, w i' j • V j)
        = (Fin.cons (1 : ℝ) (c + T *ᵥ Pi.single i' (1 : ℝ)) : Fin (n + 1) → ℝ) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
      · rw [ev0, hwsum i']; rfl
      · rw [evs, ← hwx i']; rfl
    rw [h1, h2, hAα]
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
    · simp [Fin.cons_zero, Pi.sub_apply]
    · simp [Fin.cons_succ, Pi.sub_apply]
  -- Coefficient identities from the `0`-th and spatial coordinates.
  have hβsum : ∀ i', ∑ j, β j i' = 0 := by
    intro i'
    have h := congrFun (hAβ i') 0
    rw [ev0] at h
    simpa only [Fin.cons_zero] using h
  have hβT : ∀ i i', ∑ j, v j i * β j i' = T i i' := by
    intro i i'
    have h := congrFun (hAβ i') i.succ
    rw [evs] at h
    have hTe : (T *ᵥ Pi.single i' (1 : ℝ)) i = T i i' := by
      rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single i']
      · simp
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, mul_zero]
      · simp
    rw [Fin.cons_succ, hTe] at h
    have hsum : (∑ j, β j i' • v j) i = ∑ j, v j i * β j i' := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsum] at h
    exact h
  -- Nonnegativity of `α j + (β j) ⬝ᵥ u` for `u ∈ B^m`.
  have hnonneg : ∀ u ∈ unitBall m, ∀ j, 0 ≤ α j + ∑ i', u i' * β j i' := by
    intro u hu j
    obtain ⟨wu, hwu0, hwusum, hwu⟩ := exists_weights_of_mem_convexHull_range n hv (hE u hu)
    have hAwu : (∑ j, wu j • V j) = (Fin.cons (1 : ℝ) (c + T *ᵥ u) : Fin (n + 1) → ℝ) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
      · rw [ev0, hwusum]; rfl
      · rw [evs, ← hwu]; rfl
    have hAcomb : (∑ j, (α j + ∑ i', u i' * β j i') • V j)
        = (Fin.cons (1 : ℝ) (c + T *ᵥ u) : Fin (n + 1) → ℝ) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
      · rw [ev0]
        have h1 : ∑ j, (α j + ∑ i', u i' * β j i')
            = (∑ j, α j) + ∑ i', u i' * (∑ j, β j i') := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.mul_sum]
        rw [h1, hαsum]
        simp [hβsum]
      · rw [evs]
        have h1 : (∑ j, (α j + ∑ i', u i' * β j i') • v j) i0
            = (∑ j, α j • v j) i0 + (T *ᵥ u) i0 := by
          have h2 : ∑ j, (α j + ∑ i', u i' * β j i') * v j i0
              = (∑ j, α j * v j i0) + ∑ i', u i' * (∑ j, β j i' * v j i0) := by
            simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          have h3 : ∀ i', (∑ j, β j i' * v j i0) = T i0 i' := by
            intro i'
            rw [← hβT i0 i']
            exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
          rw [Finset.sum_apply, Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          have h4 : ∑ i', u i' * (∑ j, β j i' * v j i0)
              = ∑ i', u i' * T i0 i' :=
            Finset.sum_congr rfl fun i' _ => by rw [h3 i']
          rw [h2, h4, Matrix.mulVec_apply_eq_sum]
          congr 1
          exact Finset.sum_congr rfl fun i' _ => mul_comm _ _
        rw [h1, hαc]
        simp [Pi.add_apply]
    have hwu_eq : wu = fun j => α j + ∑ i', u i' * β j i' :=
      huniq _ _ (by rw [hAwu, hAcomb])
    have hge := hwu0 j
    rw [hwu_eq] at hge
    exact hge
  -- `α j ≥ |β j|`, hence the Lorentz-cone inequality.
  have hcone : ∀ j, ∑ i, (β j i) ^ 2 ≤ (α j) ^ 2 := by
    intro j
    by_cases hβ0 : (fun i => β j i) = 0
    · have h1 : ∀ i, β j i = 0 := fun i => congrFun hβ0 i
      simp only [h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact sq_nonneg _
    · have hpos : 0 < ∑ i, (β j i) ^ 2 := by
        have hne : ∃ i, β j i ≠ 0 := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          exact hβ0 (funext hcon)
        obtain ⟨i0, hi0⟩ := hne
        apply Finset.sum_pos' (fun i _ => sq_nonneg (β j i))
        exact ⟨i0, Finset.mem_univ i0, by positivity⟩
      set s := Real.sqrt (∑ i, (β j i) ^ 2) with hsdef
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      have hs2 : s ^ 2 = ∑ i, (β j i) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      set u : Fin m → ℝ := fun i => -(β j i) / s with hudef
      have hsne : s ≠ 0 := ne_of_gt hspos
      have humem : u ∈ unitBall m := by
        show ∑ i, (u i) ^ 2 ≤ 1
        have h1 : ∑ i, (u i) ^ 2 = (∑ i, (β j i) ^ 2) / s ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by
            show (-(β j i) / s) ^ 2 = (β j i) ^ 2 / s ^ 2
            rw [neg_div, neg_sq, div_pow]
        rw [h1, hs2, div_self (ne_of_gt hpos)]
      have hge := hnonneg u humem j
      have hdot : ∑ i', u i' * β j i' = -s := by
        have h1 : ∀ i', u i' * β j i' = -((β j i') ^ 2) / s := by
          intro i'
          show (-(β j i') / s) * β j i' = -((β j i') ^ 2) / s
          rw [neg_div, neg_mul, div_mul_eq_mul_div, ← pow_two, neg_div]
        rw [Finset.sum_congr rfl (fun i' _ => h1 i'), ← Finset.sum_div,
          Finset.sum_neg_distrib, ← hs2, neg_div, pow_two,
          mul_div_cancel_left₀ _ hsne]
      have hle : s ≤ α j := by linarith
      rw [← hs2, pow_two, pow_two]
      exact mul_le_mul hle hle hspos.le (le_trans hspos.le hle)
  exact ⟨α, β, hα0, hcone, hαsum, hαc.symm, hβsum, hβT⟩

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
ellipsoid `E` is contained in a simplex `Δ` with `k + 1` *affinely
independent* vertices inside `Bⁿ`, then `W_E` admits a Lorentz
decomposition with `k + 1` terms.

Affine independence is essential, and the statement as the paper
writes it (without it) is FALSE. Counterexample: `n = 3`, `E` the
flat disk of radius `0.6` in the plane `z = 0` (`c = 0`,
`T = diag (0.6, 0.6, 0)`), and `Δ` the square with vertices
`(±1/√2, ±1/√2, 0)`. Then `E ⊆ Δ ⊆ B³`, the Lorentz singular values
are `σ = (1, 0.6, 0.6, 0)`, but no Lorentz decomposition of `W_E`
exists: the trace argument of Theorem 3(c) would give
`0.6 + 0.6 + 0 = Σᵢ (W_E)ᵢᵢ = Σⱼ x⃗ⱼ ⬝ᵥ y⃗ⱼ ≤ Σⱼ xⱼ₀ yⱼ₀ = (W_E)₀₀
= 1`, a contradiction. So the paper's degenerate-case claim — that
`Δ` is a limit of nondegenerate simplices in `(1+ε)Bⁿ` containing
`E` — fails here: for `ε < 0.2` no tetrahedron in `(1+ε)B³` contains
`E` (the same trace bound, with vertices of norm `≤ 1+ε`, gives
`1.2 ≤ 1+ε`). The paper itself notes the conclusion fails for
polytopes with more than `n+1` vertices (the octahedron example,
§3); the same failure occurs with exactly `n+1` affinely dependent
vertices and a flat ellipsoid. With affine independence the
barycentric-coordinate argument (`barycentric_coeffs` above) is
correct, and this is the version Theorem 3(c) uses.

Proof: let `Δ = conv{v₀, …, v_k}`. The barycentric coordinates
`λ_j(x)` are affine functions on `aff Δ`, so
`λ_j(c + T u) = α_j + β_jᵀ u` for some `α_j ∈ ℝ`, `β_j ∈ ℝⁿ`.
Nonnegativity of `λ_j` on `|u| ≤ 1` gives `α_j ≥ |β_j|`. Comparing
coefficients in `c + T u = Σ_j (α_j + β_jᵀ u) v_j` and `Σ_j λ_j = 1`
gives `Σ_j α_j = 1`, `Σ_j β_j = 0`, `Σ_j α_j v_j = c` and
`Σ_j v_j β_jᵀ = T`. These identities say exactly that
`W_E = Σ_j (1, v_j) (α_j, β_j)ᵀ`, and `(1, v_j) ∈ L` (since
`v_j ∈ Δ ⊆ Bⁿ`) and `(α_j, β_j) ∈ L` (since `α_j ≥ |β_j|`). -/
theorem lemma2_i_imp_ii_WE {k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : ∃ v : Fin (k + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      Nesting n (Ellipsoid n c T) (SimplexGen n k v)) :
    HasLorentzDecomp n k (WE n c T) := by
  obtain ⟨v, hv, hEΔ, hΔB⟩ := h
  have hE : ∀ u ∈ unitBall n, c + T *ᵥ u ∈ convexHull ℝ (Set.range v) := by
    intro u hu
    exact hEΔ ⟨u, hu, rfl⟩
  obtain ⟨α, β, hα0, hcone, hαsum, hαc, hβsum, hβT⟩ :=
    barycentric_coeffs n hv hE
  refine ⟨fun j => (Fin.cons (1 : ℝ) (v j) : Fin (n + 1) → ℝ),
    fun j => (Fin.cons (α j) (β j) : Fin (n + 1) → ℝ), ?_, ?_, ?_⟩
  · intro j
    have hvj : v j ∈ unitBall n := by
      apply hΔB
      exact subset_convexHull ℝ _ (Set.mem_range_self j)
    constructor
    · simp
    · show ∑ i : Fin n, ((Fin.cons (1 : ℝ) (v j) : Fin (n + 1) → ℝ) i.succ) ^ 2 ≤ (1 : ℝ) ^ 2
      simp only [Fin.cons_succ]
      have := hvj
      show ∑ i : Fin n, (v j i) ^ 2 ≤ (1 : ℝ) ^ 2
      rw [one_pow]
      exact hvj
  · intro j
    constructor
    · exact hα0 j
    · show ∑ i : Fin n, ((Fin.cons (α j) (β j) : Fin (n + 1) → ℝ) i.succ) ^ 2 ≤ (α j) ^ 2
      simp only [Fin.cons_succ]
      exact hcone j
  · ext i j'
    rw [Matrix.sum_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j', rfl⟩
    · rw [WE_apply_zero_zero]
      simp only [Matrix.vecMulVec_apply, Fin.cons_zero, one_mul]
      exact hαsum.symm
    · rw [WE_apply_zero_succ]
      simp only [Matrix.vecMulVec_apply, Fin.cons_zero, Fin.cons_succ, one_mul]
      exact (hβsum j').symm
    · rw [WE_apply_succ_zero]
      have hsum : (∑ j, (Fin.cons (1 : ℝ) (v j) : Fin (n + 1) → ℝ) i.succ *
            (Fin.cons (α j) (β j) : Fin (n + 1) → ℝ) 0)
          = (∑ j, α j • v j) i := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, mul_comm]
      simp only [Matrix.vecMulVec_apply]
      rw [hsum, hαc]
    · rw [WE_apply_succ_succ]
      simp only [Matrix.vecMulVec_apply, Fin.cons_succ]
      exact (hβT i j').symm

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

/-- Lemma 2 for `W_E`, direction (ii)⇒(i): a Lorentz decomposition of
`W_E` with `k + 1` terms gives a simplex with `k + 1` vertices with
`E ⊆ Δ ⊆ Bⁿ`, whenever `W_E` maps `L ∖ {0}` into itself (which is the
case exactly when `E ⊆ Bⁿ`, paper §2). -/
theorem lemma2_WE_imp_nesting {k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n c T *ᵥ y ∈ LorentzCone n ∧ WE n c T *ᵥ y ≠ 0)
    (hdec : HasLorentzDecomp n k (WE n c T)) :
    ∃ v : Fin (k + 1) → Fin n → ℝ,
      Nesting n (Ellipsoid n c T) (SimplexGen n k v) := by
  obtain ⟨v, hnest⟩ := lemma2_ii_imp_i n hW hdec
  rw [steeringSet_WE n] at hnest
  exact ⟨v, hnest⟩

/-- Lemma 2 for `W_E`, direction (i)⇒(ii): nesting of `E` in a
`(k+1)`-vertex simplex with affinely independent vertices inside `Bⁿ`
gives a Lorentz decomposition of `W_E` with `k + 1` terms.

The two directions do NOT combine into an iff as the paper states
it: the (i)⇒(ii) direction is false without affine independence
(see the counterexample in the docstring of `lemma2_i_imp_ii_WE`),
while the (ii)⇒(i) direction produces a simplex whose vertices need
not be affinely independent. -/
theorem lemma2_WE_of_nesting {k : ℕ} {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hnest : ∃ v : Fin (k + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      Nesting n (Ellipsoid n c T) (SimplexGen n k v)) :
    HasLorentzDecomp n k (WE n c T) :=
  lemma2_i_imp_ii_WE n hnest

end GraceDanielsson
