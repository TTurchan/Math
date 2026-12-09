import LeanFormalization.GraceDanielsson.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix

open scoped Matrix

/-!
# Grace–Danielsson §4–§5: Lorentz invariance and the Lorentz SVD

Formalization of Lemma 4 (invariance under `O⁺(1,n)`) and Proposition 5
(Lorentz singular value decomposition) of Trevor Turchan,
"Simplices between ellipsoids: an n-dimensional Grace–Danielsson theorem
via the Lorentz group", Nov 2026 (`~/workspace/user/files/Grace-Danielsson.pdf`).

## Status

* Lemma 4 (a), (b), (d) are proved, modulo the two recorded gaps below
  (the inverse and the transpose of a Lorentz matrix preserve the cone).
* Lemma 4 (c): inclusion preservation and the fact that the projective map
  sends the unit ball onto itself are proved. The simplex-image and
  ellipsoid-image statements are stated faithfully and left with `sorry`,
  with the precise obstruction recorded (segment preservation for a
  fractional-linear map; the projective image of a quadric).
* Proposition 5: the existence statement is recorded faithfully with a
  `sorry` and a detailed proof sketch (the paper's proof uses the S-lemma,
  a generalized eigenproblem, and Sylvester's law of inertia — none of
  which is in Mathlib in usable form). The ordering consequences of the
  `LorentzSVD` predicate are proved. The spectral identification is stated
  faithfully with a `sorry` and a sketch.

## Recorded gaps (all marked `sorry` in place)

1. `IsLorentz.inv` / `IsLorentz.transpose`, cone part: the inverse
   `Λ⁻¹ = J Λᵀ J` and the transpose `Λᵀ = J Λ⁻¹ J` of an orthochronous
   Lorentz matrix preserve the future cone. The `J`-equation part of both
   is proved here; only cone preservation is a gap. The obstruction is
   that the `J`-equation alone does not distinguish the two components of
   the light cone: one must show a `J`-orthogonal matrix preserving `L`
   cannot swap future and past, which needs the connectedness / continuity
   argument (or the explicit boost–rotation decomposition) for `O⁺(1,n)`.
2. `projMap_simplex`: needs that a projective map with positive
   denominator on `Bⁿ` sends segments to segments, hence convex hulls of
   finite sets to convex hulls of their images.
3. `projMap_ellipsoid`: needs that a projective map sends quadrics to
   quadrics (the image of an ellipsoid is a bounded convex quadric body,
   hence an ellipsoid).
4. `lorentzSVD_of_maps_interior` and `lorentzSingularValues_spec`:
   the S-lemma / generalized-eigenproblem argument of the paper; see the
   sketches at those theorems.

Note on the eigenvalue statement: Mathlib has no `Matrix.HasEigenvalue`.
The canonical form is `Module.End.HasEigenvalue` applied to `M.toLin'`,
which is what `lorentzSingularValues_spec` uses.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-! ### Projectivisation and the steering set -/

/-- Projectivisation `π(x) = x⃗ / x₀`. Paper §1 conventions. -/
noncomputable def projPoint (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => x i.succ / x 0

/-- The lift `(1, ·) : ℝⁿ → ℝⁿ⁺¹`. -/
def liftPoint (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Matrix.vecCons 1 x

/-- The projective map `Λ̂ = π ∘ Λ ∘ (1, ·)` of the paper, Lemma 4 (b):
the action of `Λ ∈ O⁺(1,n)` on the ball `Bⁿ` in the Klein model. -/
noncomputable def projMap (Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  projPoint n (Λ *ᵥ liftPoint n x)

/-- The steering set `E_W = π(W(L ∖ {0}))` of the paper, §2. -/
def steeringSet (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Set (Fin n → ℝ) :=
  {y | ∃ x, x ∈ LorentzCone n ∧ x ≠ 0 ∧ y = projPoint n (W *ᵥ x)}

/-- The interior of the Lorentz cone: strictly timelike future vectors.
Paper Proposition 5 hypothesis: `W` maps `L ∖ {0}` into `int L`. -/
def LorentzConeInterior : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ LorentzCone n ∧ 0 < x 0 ∧ ∑ i : Fin n, (x i.succ) ^ 2 < (x 0) ^ 2}

theorem mem_lorentzConeInterior {x : Fin (n + 1) → ℝ} :
    x ∈ LorentzConeInterior n ↔
      x ∈ LorentzCone n ∧ 0 < x 0 ∧ ∑ i : Fin n, (x i.succ) ^ 2 < (x 0) ^ 2 :=
  Iff.rfl

/-- The rank-`k+1` separability decomposition of Lemma 2 (ii):
`W = ∑ j, x_j y_jᵀ` with `x_j, y_j ∈ L`. -/
def Lemma2Decomp (k : ℕ) (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∃ x y : Fin (k + 1) → Fin (n + 1) → ℝ,
    (∀ j, x j ∈ LorentzCone n ∧ y j ∈ LorentzCone n) ∧
      W = ∑ j, Matrix.vecMulVec (x j) (y j)

/-! ### Lorentz matrices: inverses -/

/-- The matrix `J Λᵀ J` is a left inverse of `Λ` whenever `Λ` is
`J`-orthogonal: `J Λᵀ J Λ = J (Λᵀ J Λ) = J² = 1`. -/
theorem lorentz_left_inv {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Λᵀ * lorentzJ n * Λ = lorentzJ n) :
    lorentzJ n * Λᵀ * lorentzJ n * Λ = 1 := by
  have h2 : Λᵀ * (lorentzJ n * Λ) = lorentzJ n := by
    rw [← Matrix.mul_assoc]; exact h
  calc lorentzJ n * Λᵀ * lorentzJ n * Λ
      = lorentzJ n * (Λᵀ * (lorentzJ n * Λ)) := by simp only [Matrix.mul_assoc]
    _ = lorentzJ n * lorentzJ n := by rw [h2]
    _ = 1 := lorentzJ_mul_self n

/-- The same matrix is also a right inverse: square matrices over a field
form a Dedekind-finite monoid (`mul_eq_one_comm`). -/
theorem lorentz_right_inv {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Λᵀ * lorentzJ n * Λ = lorentzJ n) :
    Λ * (lorentzJ n * Λᵀ * lorentzJ n) = 1 :=
  mul_eq_one_comm.1 (lorentz_left_inv n h)

/-- A `J`-orthogonal matrix satisfies `Λ J Λᵀ = J` as well. -/
theorem lorentz_mul_J_mul_transpose {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Λᵀ * lorentzJ n * Λ = lorentzJ n) :
    Λ * lorentzJ n * Λᵀ = lorentzJ n := by
  have hr := lorentz_right_inv n h
  have e : Λ * (lorentzJ n * Λᵀ * lorentzJ n) * lorentzJ n
      = Λ * lorentzJ n * Λᵀ := by
    simp only [Matrix.mul_assoc, lorentzJ_mul_self, Matrix.mul_one]
  rw [hr] at e
  simpa using e.symm

/-- The inverse `Λ⁻¹ = J Λᵀ J` of a Lorentz matrix is Lorentz.
The `J`-equation is proved; cone preservation is GAP 1 (see header):
it needs that a `J`-orthogonal matrix preserving `L` cannot swap the
two components of the light cone. -/
theorem IsLorentz.inv {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) :
    IsLorentz n (lorentzJ n * Λᵀ * lorentzJ n) := by
  refine ⟨?_, ?_⟩
  · -- `(J Λᵀ J)ᵀ J (J Λᵀ J) = J Λ J Λᵀ J = J`, using `Λ J Λᵀ = J`.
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
  · intro x hx
    sorry

/-- The transpose of a Lorentz matrix is Lorentz. The `J`-equation is
proved (`(Λᵀ)ᵀ J Λᵀ = Λ J Λᵀ = J`); cone preservation is GAP 1:
`Λᵀ = J Λ⁻¹ J`, so it follows from `IsLorentz.inv` once the inverse
preserves the cone (the two `J`'s swap future and past twice). -/
theorem IsLorentz.transpose {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) : IsLorentz n Λᵀ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact lorentz_mul_J_mul_transpose n hΛ.1
  · intro x hx
    sorry

/-- A Lorentz matrix is injective: it sends nonzero vectors to nonzero
vectors (its left inverse is `J Λᵀ J`). -/
theorem IsLorentz.apply_ne_zero {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {x : Fin (n + 1) → ℝ} (hx : x ≠ 0) :
    Λ *ᵥ x ≠ 0 := by
  intro h0
  apply hx
  have hleft := lorentz_left_inv n hΛ.1
  calc x = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x :=
        (Matrix.one_mulVec x).symm
    _ = (lorentzJ n * Λᵀ * lorentzJ n * Λ) *ᵥ x := by rw [hleft]
    _ = (lorentzJ n * Λᵀ * lorentzJ n) *ᵥ (Λ *ᵥ x) :=
        (Matrix.mulVec_mulVec x (lorentzJ n * Λᵀ * lorentzJ n) Λ).symm
    _ = 0 := by rw [h0]; simp

/-- A Lorentz matrix is surjective on the cone (modulo GAP 1, via
`IsLorentz.inv`): every `x ∈ L` is `Λ *ᵥ y` for some `y ∈ L`. -/
theorem IsLorentz.exists_preimage_cone {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {x : Fin (n + 1) → ℝ} (hx : x ∈ LorentzCone n) :
    ∃ y ∈ LorentzCone n, Λ *ᵥ y = x := by
  refine ⟨(lorentzJ n * Λᵀ * lorentzJ n) *ᵥ x, (IsLorentz.inv n hΛ).2 x hx, ?_⟩
  have hcomp : Λ *ᵥ ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ x)
      = (Λ * (lorentzJ n * Λᵀ * lorentzJ n)) *ᵥ x :=
    Matrix.mulVec_mulVec x Λ (lorentzJ n * Λᵀ * lorentzJ n)
  rw [hcomp, lorentz_right_inv n hΛ.1, Matrix.one_mulVec]

/-! ### Cone facts -/

/-- A nonzero cone vector has strictly positive time component: if
`x₀ = 0` then `∑ xᵢ² ≤ 0` forces every spatial coordinate to vanish. -/
theorem mem_lorentzCone_pos_of_ne_zero {x : Fin (n + 1) → ℝ}
    (hx : x ∈ LorentzCone n) (hx0 : x ≠ 0) : 0 < x 0 := by
  obtain ⟨h0, hsum⟩ := hx
  rcases eq_or_lt_of_le h0 with h | h
  · exfalso
    apply hx0
    have hsum0 : ∑ i : Fin n, (x i.succ) ^ 2 = 0 := by
      have hsum' : ∑ i : Fin n, (x i.succ) ^ 2 ≤ 0 := by
        have hle := hsum
        rw [h.symm] at hle
        simpa using hle
      exact le_antisymm hsum' (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hall : ∀ i : Fin n, x i.succ = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (x i.succ))).1 hsum0 i (Finset.mem_univ i)
      simpa using hi
    funext j
    exact Fin.cases h.symm (fun i => hall i) j
  · exact h

/-- Projectivisation is invariant under nonzero rescaling. -/
theorem projPoint_smul {x : Fin (n + 1) → ℝ} {c : ℝ} (hc : c ≠ 0) :
    projPoint n (c • x) = projPoint n x := by
  funext i
  simp [projPoint, Pi.smul_apply, mul_div_mul_left _ _ hc]

/-- Lifting a projectivisation recovers the vector up to scale. -/
theorem liftPoint_projPoint {x : Fin (n + 1) → ℝ} (hx0 : x 0 ≠ 0) :
    liftPoint n (projPoint n x) = (x 0)⁻¹ • x := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [liftPoint, Matrix.cons_val_zero, Pi.smul_apply,
      inv_mul_cancel₀ hx0]
  · intro i
    simp [liftPoint, Matrix.cons_val_succ, projPoint, div_eq_inv_mul]

/-- Projectivisation commutes with a Lorentz map (Lemma 4 (b) at the
level of points): `Λ̂(π z) = π(Λ z)` when `z₀ ≠ 0`. -/
theorem projMap_eq_proj {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {z : Fin (n + 1) → ℝ} (hz0 : z 0 ≠ 0) :
    projMap n Λ (projPoint n z) = projPoint n (Λ *ᵥ z) := by
  unfold projMap
  rw [liftPoint_projPoint n hz0, Matrix.mulVec_smul, projPoint_smul n (inv_ne_zero hz0)]

/-- Projectivising a lifted point recovers it. -/
theorem projPoint_vecCons {x : Fin n → ℝ} :
    projPoint n (Matrix.vecCons 1 x) = x := by
  funext i
  simp [projPoint, Matrix.cons_val_succ, Matrix.cons_val_zero]

/-- The squared norm of a projectivisation, as a ratio. -/
theorem projPoint_sum_sq {z : Fin (n + 1) → ℝ} :
    ∑ i : Fin n, (projPoint n z i) ^ 2
      = (∑ i : Fin n, (z i.succ) ^ 2) / (z 0) ^ 2 := by
  rw [show (∑ i : Fin n, (z i.succ) ^ 2) / (z 0) ^ 2
      = (∑ i : Fin n, (z i.succ) ^ 2) * ((z 0) ^ 2)⁻¹ from div_eq_mul_inv _ _,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    show (z i.succ / z 0) ^ 2 = (z i.succ) ^ 2 * ((z 0) ^ 2)⁻¹
    rw [div_pow, div_eq_mul_inv]

/-! ### Lemma 4 (a): right multiplication does not change the steering set -/

/-- Lemma 4 (a): `E_{W Λ_B} = E_W`. `Λ_B` is a bijection of `L`
(modulo GAP 1 for surjectivity), so precomposing with it does not
change the set of projectivised images. -/
theorem steeringSet_mul_right {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ΛB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : IsLorentz n ΛB) :
    steeringSet n (W * ΛB) = steeringSet n W := by
  ext y
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨ΛB *ᵥ x, hB.2 x hx, IsLorentz.apply_ne_zero n hB hx0,
      by rw [show (W * ΛB) *ᵥ x = W *ᵥ (ΛB *ᵥ x) from
        (Matrix.mulVec_mulVec x W ΛB).symm]⟩
  · rintro ⟨z, hz, hz0, rfl⟩
    obtain ⟨x, hx, hxx⟩ := IsLorentz.exists_preimage_cone n hB hz
    refine ⟨x, hx, ?_, ?_⟩
    · intro hx0
      apply hz0
      rw [← hxx, hx0]
      simp
    · rw [show (W * ΛB) *ᵥ x = W *ᵥ (ΛB *ᵥ x) from
        (Matrix.mulVec_mulVec x W ΛB).symm, hxx]

/-! ### Lemma 4 (b): left multiplication is the projective map -/

/-- Lemma 4 (b): `E_{Λ_A W} = Λ̂_A (E_W)`, under the hypothesis that
`W` sends nonzero cone vectors to nonzero cone vectors (the paper's
setting: `W (L ∖ {0}) ⊆ L ∖ {0}`). -/
theorem steeringSet_mul_left {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ΛA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (_hA : IsLorentz n ΛA)
    (hW : ∀ x ∈ LorentzCone n, x ≠ 0 → W *ᵥ x ∈ LorentzCone n ∧ W *ᵥ x ≠ 0) :
    steeringSet n (ΛA * W) = projMap n ΛA '' steeringSet n W := by
  ext y
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    obtain ⟨hWx, hWx0⟩ := hW x hx hx0
    refine ⟨projPoint n (W *ᵥ x), ⟨x, hx, hx0, rfl⟩, ?_⟩
    rw [show (ΛA * W) *ᵥ x = ΛA *ᵥ (W *ᵥ x) from
      (Matrix.mulVec_mulVec x ΛA W).symm]
    exact projMap_eq_proj n (ne_of_gt (mem_lorentzCone_pos_of_ne_zero n hWx hWx0))
  · rintro ⟨z, ⟨x, hx, hx0, rfl⟩, rfl⟩
    obtain ⟨hWx, hWx0⟩ := hW x hx hx0
    refine ⟨x, hx, hx0, ?_⟩
    rw [show (ΛA * W) *ᵥ x = ΛA *ᵥ (W *ᵥ x) from
      (Matrix.mulVec_mulVec x ΛA W).symm]
    exact projMap_eq_proj n
      (ne_of_gt (mem_lorentzCone_pos_of_ne_zero n hWx hWx0))

/-! ### Lemma 4 (c): the projective map on the ball, simplices, ellipsoids -/

/-- The lift `(1, x)` of a point of the unit ball lies in the cone. -/
theorem vecCons_one_mem_lorentzCone {x : Fin n → ℝ} (hx : x ∈ unitBall n) :
    Matrix.vecCons 1 x ∈ LorentzCone n := by
  have hx' : ∑ i, (x i) ^ 2 ≤ 1 := hx
  refine ⟨by simp, ?_⟩
  simpa [Matrix.cons_val_succ, Matrix.cons_val_zero] using hx'

/-- Lemma 4 (c), ball part: `Λ̂_A` maps the unit ball into itself
(`Λ_A` preserves `L`, and `π` sends `L ∖ {0}` to `Bⁿ`). -/
theorem projMap_mem_unitBall {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {x : Fin n → ℝ} (hx : x ∈ unitBall n) :
    projMap n Λ x ∈ unitBall n := by
  have h1x := vecCons_one_mem_lorentzCone n hx
  have hz : Λ *ᵥ Matrix.vecCons 1 x ∈ LorentzCone n := hΛ.2 _ h1x
  have hz0 : Λ *ᵥ Matrix.vecCons 1 x ≠ 0 :=
    IsLorentz.apply_ne_zero n hΛ (by
      intro h
      have h0 := congrFun h 0
      simp [Matrix.cons_val_zero] at h0)
  have hpos : 0 < (Λ *ᵥ Matrix.vecCons 1 x) 0 :=
    mem_lorentzCone_pos_of_ne_zero n hz hz0
  show ∑ i, (projMap n Λ x i) ^ 2 ≤ 1
  have hpm : projMap n Λ x = projPoint n (Λ *ᵥ Matrix.vecCons 1 x) := rfl
  rw [hpm, projPoint_sum_sq, div_le_one (sq_pos_of_pos hpos)]
  exact hz.2

/-- Lemma 4 (c), ball part, onto: `Λ̂_A` maps `Bⁿ` onto `Bⁿ`
(modulo GAP 1, via surjectivity of `Λ_A` on the cone). -/
theorem projMap_image_unitBall {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) :
    projMap n Λ '' unitBall n = unitBall n := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact projMap_mem_unitBall n hΛ hx
  · intro y hy
    have h1y := vecCons_one_mem_lorentzCone n hy
    obtain ⟨w, hw, hww⟩ := IsLorentz.exists_preimage_cone n hΛ h1y
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hww
      have h0 := congrFun hww 0
      simp [Matrix.cons_val_zero] at h0
    have hpos : 0 < w 0 := mem_lorentzCone_pos_of_ne_zero n hw hw0
    refine ⟨projPoint n w, ?_, ?_⟩
    · show ∑ i, (projPoint n w i) ^ 2 ≤ 1
      rw [projPoint_sum_sq, div_le_one (sq_pos_of_pos hpos)]
      exact hw.2
    · rw [projMap_eq_proj n (ne_of_gt hpos), hww, projPoint_vecCons]

/-- Lemma 4 (c), inclusions: `Λ̂_A` preserves inclusions (immediate:
images are monotone). -/
theorem projMap_preserves_inclusion {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {s t : Set (Fin n → ℝ)} (h : s ⊆ t) :
    projMap n Λ '' s ⊆ projMap n Λ '' t :=
  Set.image_mono h

/-- Lemma 4 (c), simplices: `Λ̂_A` sends a `(k+1)`-vertex simplex in
`Bⁿ` to the `(k+1)`-vertex simplex on the images of its vertices.
GAP 2 (see header): this needs that a projective map with positive
denominator on `Bⁿ` sends segments to segments, so convex hulls of
finite sets go to convex hulls of their images. Neither the
segment-preservation computation for a fractional-linear map nor the
finite convex-hull commutation is in Mathlib in this form. -/
theorem projMap_simplex {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) (v : Fin (n + 1) → Fin n → ℝ)
    (hv : ∀ j, v j ∈ unitBall n) :
    projMap n Λ '' Simplex n v = Simplex n (fun j => projMap n Λ (v j)) := by
  sorry

/-- Lemma 4 (c), ellipsoids: `Λ̂_A` sends an ellipsoid in `Bⁿ` to an
ellipsoid. GAP 3 (see header): a projective map sends quadrics to
quadrics, so the image is a bounded convex quadric body, hence an
ellipsoid; the quadric classification is not in Mathlib. -/
theorem projMap_ellipsoid {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hE : Ellipsoid n c T ⊆ unitBall n) :
    ∃ c' : Fin n → ℝ, ∃ T' : Matrix (Fin n) (Fin n) ℝ,
      projMap n Λ '' Ellipsoid n c T = Ellipsoid n c' T' := by
  sorry

/-! ### Lemma 4 (d): the decomposition condition is invariant -/

/-- Lemma 4 (d), forward direction: if `W = ∑ x_j y_jᵀ` with
`x_j, y_j ∈ L`, then `Λ_A W Λ_B = ∑ (Λ_A x_j) (Λ_Bᵀ y_j)ᵀ`, and
`Λ_A x_j ∈ L`, `Λ_Bᵀ y_j ∈ L` (the latter by `IsLorentz.transpose`,
modulo GAP 1). The matrix identity is `mul_vecMulVec` /
`vecMulVec_mul` together with `y ᵥ* Λ_B = Λ_Bᵀ *ᵥ y`. -/
theorem lemma2Decomp_of_mul {k : ℕ}
    {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ΛA ΛB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsLorentz n ΛA) (hB : IsLorentz n ΛB)
    (h : Lemma2Decomp n k W) : Lemma2Decomp n k (ΛA * W * ΛB) := by
  obtain ⟨x, y, hxy, hW⟩ := h
  refine ⟨fun j => ΛA *ᵥ x j, fun j => ΛBᵀ *ᵥ y j,
    fun j => ⟨hA.2 _ (hxy j).1, (IsLorentz.transpose n hB).2 _ (hxy j).2⟩, ?_⟩
  rw [hW, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]

/-- Lemma 4 (d): condition (ii) of Lemma 2 holds for `W` iff it holds
for `Λ_A W Λ_B`. The backward direction applies the forward direction
to the inverses `Λ_A⁻¹ = J Λ_Aᵀ J`, `Λ_B⁻¹ = J Λ_Bᵀ J` (Lorentz by
`IsLorentz.inv`, modulo GAP 1) and uses
`(Λ_A⁻¹ Λ_A) = 1`, `(Λ_B Λ_B⁻¹) = 1`. -/
theorem lemma2Decomp_mul_iff {k : ℕ}
    {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ΛA ΛB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsLorentz n ΛA) (hB : IsLorentz n ΛB) :
    Lemma2Decomp n k W ↔ Lemma2Decomp n k (ΛA * W * ΛB) := by
  constructor
  · exact lemma2Decomp_of_mul n hA hB
  · intro h
    have h' := lemma2Decomp_of_mul n (IsLorentz.inv n hA) (IsLorentz.inv n hB) h
    have hmat : (lorentzJ n * ΛAᵀ * lorentzJ n) * (ΛA * W * ΛB) *
          (lorentzJ n * ΛBᵀ * lorentzJ n) = W := by
      have hrB := lorentz_right_inv n hB.1
      have hlA := lorentz_left_inv n hA.1
      calc (lorentzJ n * ΛAᵀ * lorentzJ n) * (ΛA * W * ΛB) *
              (lorentzJ n * ΛBᵀ * lorentzJ n)
          = ((lorentzJ n * ΛAᵀ * lorentzJ n) * ΛA) * W *
              (ΛB * (lorentzJ n * ΛBᵀ * lorentzJ n)) := by
            simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * W * 1 := by
            rw [hlA, hrB]
        _ = W := by simp
    rwa [hmat] at h'

/-! ### Proposition 5: Lorentz singular value decomposition -/

/-- Proposition 5 (existence): if `W` maps `L ∖ {0}` into the interior
of `L`, then `W` has a Lorentz SVD: there are `Λ, P ∈ O⁺(1,n)` and
`σ₀ > 0`, `σᵢ ≥ 0` with `σᵢ ≤ σ₀` such that `W * P = Λ * diag σ`.

Proof sketch (paper §4), recorded here because the argument is not
currently formalizable in Mathlib. Let `A = Wᵀ J W`. If `xᵀ J x ≥ 0`
and `x ≠ 0`, then `x` or `-x` lies in `L ∖ {0}`, so `W x` is strictly
timelike and `xᵀ A x > 0`. By compactness, `xᵀ (A - εI) x ≥ 0` on
`{xᵀ J x ≥ 0}` for some `ε > 0`. Since `e₀ᵀ J e₀ > 0`, the S-lemma
gives `λ ≥ 0` with `A - εI - λJ ⪰ 0`, so `B := A - λJ ≻ 0`. The
generalized eigenproblem `J x = ν B x` then has a `B`-orthonormal
eigenbasis `x₀, …, xₙ` with `x_kᵀ J x_l = ν_k δ_kl` and
`x_kᵀ A x_l = (1 + λ ν_k) δ_kl`. By Sylvester's law of inertia,
exactly one `ν_k` is positive and none vanishes. Rescaling
`p_k = x_k / |ν_k|`, choosing the timelike one first and
future-pointing, gives `P ∈ O⁺(1,n)` with `Pᵀ A P` diagonal. The
columns `w_k = W p_k` are then mutually `J`-orthogonal; `w₀` is future
timelike (as `p₀ ∈ int L`), and each `w_k` with `k ≥ 1` is
`J`-orthogonal to a timelike vector, hence spacelike or zero. Put
`σ₀ = (w₀ᵀ J w₀)^{1/2}` and `σ_k = (-w_kᵀ J w_k)^{1/2}`. Normalising
the nonzero columns and completing the zero ones to a `J`-orthonormal
basis of `w₀^{⊥_J}` gives `Λ ∈ O⁺(1,n)` with `W P = Λ Σ`,
`Σ = diag(σ₀, …, σₙ)`. Finally `Σ = Λ⁻¹ W P` maps `L` into `L`;
applying it to `(1, eᵢ)` gives `σ₀ ≥ σᵢ`.

Obstructions in Lean: the S-lemma for the Lorentz cone (no Mathlib
form), the generalized eigenproblem for the pair `(J, B)` with `B ≻ 0`
(no Mathlib API), Sylvester's law of inertia for the `J`-form, and
the completion of a partial `J`-orthonormal system to a basis in
`O⁺(1,n)`. -/
theorem lorentzSVD_of_maps_interior {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hW : ∀ x ∈ LorentzCone n, x ≠ 0 → W *ᵥ x ∈ LorentzConeInterior n) :
    ∃ σ : Fin (n + 1) → ℝ, LorentzSVD n W σ := by
  sorry

/-- The leading Lorentz singular value is positive (immediate from the
`LorentzSVD` predicate). -/
theorem lorentzSVD_sigma_pos {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {σ : Fin (n + 1) → ℝ} (h : LorentzSVD n W σ) : 0 < σ 0 := by
  obtain ⟨Λ, P, _, _, _, h0, _⟩ := h
  exact h0

/-- The Lorentz singular values are nonnegative (immediate from the
`LorentzSVD` predicate). -/
theorem lorentzSVD_sigma_nonneg {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {σ : Fin (n + 1) → ℝ} (h : LorentzSVD n W σ) : ∀ i, 0 ≤ σ i := by
  obtain ⟨Λ, P, _, _, _, _, hle⟩ := h
  exact fun i => (hle i).1

/-- The leading Lorentz singular value dominates the rest (immediate
from the `LorentzSVD` predicate; this is the `σ₀ ≥ σᵢ` of
Proposition 5). -/
theorem lorentzSVD_sigma_le {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {σ : Fin (n + 1) → ℝ} (h : LorentzSVD n W σ) : ∀ i, σ i ≤ σ 0 := by
  obtain ⟨Λ, P, _, _, _, _, hle⟩ := h
  exact fun i => (hle i).2

/-- Proposition 5 (spectral identification): the `σᵢ²` are the
eigenvalues of `J Wᵀ J W`, and its characteristic polynomial is
`∏ i, (X - σᵢ²)`.

Proof sketch (paper §4): from `W P = Λ Σ` and `P⁻¹ = J Pᵀ J` one gets
`P⁻¹ (J Wᵀ J W) P = J Pᵀ (Wᵀ J W) P = J Σ Λᵀ J Λ Σ = J Σ J Σ = Σ²`,
so `J Wᵀ J W` is similar to `Σ² = diag(σ₀², …, σₙ²)`; the eigenvalue
claim is the similarity-invariance of eigenvalues, and the
characteristic-polynomial claim is similarity-invariance of the
characteristic polynomial plus `charpoly_diagonal`. The missing Lean
ingredients are the similarity computation (which needs the SVD itself)
and the eigenvector transport under conjugation. -/
theorem lorentzSingularValues_spec {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {σ : Fin (n + 1) → ℝ} (h : LorentzSVD n W σ) :
    (∀ i, Module.End.HasEigenvalue
      (lorentzJ n * Wᵀ * lorentzJ n * W).toLin' (σ i ^ 2)) ∧
      (lorentzJ n * Wᵀ * lorentzJ n * W).charpoly
        = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
  sorry

end GraceDanielsson
