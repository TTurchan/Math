import LeanFormalization.GraceDanielsson.Basic
import Mathlib.Analysis.Convex.Combination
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

* Lemma 4 (a), (b), (c), (d) are proved, except for the ellipsoid-image
  statement (GAP 3 below). The inverse and the transpose of a Lorentz
  matrix preserve the cone (GAP 1 CLOSED 2026-12-09: the `J`-equation
  preserves the quadratic form, and the sign argument in
  `lorentz_inv_mem_cone_aux` rules out swapping future and past — no
  connectedness argument is needed). The simplex-image statement is
  proved (GAP 2 CLOSED 2026-12-09, via the fractional-linear weight
  rescaling in `projPoint_sum`).
* Proposition 5: the existence statement is recorded faithfully with a
  `sorry` and a detailed proof sketch (the paper's proof uses the S-lemma,
  a generalized eigenproblem, and Sylvester's law of inertia — none of
  which is in Mathlib in usable form). The ordering consequences of the
  `LorentzSVD` predicate are proved. The spectral identification
  (`lorentzSingularValues_spec`) is proved (CLOSED 2026-12-09): from
  `W P = Λ Σ` one gets `(J Wᵀ J W) * P = P * diag(σ²)`, so `J Wᵀ J W`
  is similar to `diag(σ²)`.

## Recorded gaps (all marked `sorry` in place)

1. CLOSED (2026-12-09): `IsLorentz.inv` / `IsLorentz.transpose`, cone
   part — see `lorentz_inv_mem_cone_aux` / `lorentz_transpose_mem_cone_aux`.
2. CLOSED (2026-12-09): `projMap_simplex` — see `projPoint_sum` and
   `mem_simplex_iff`.
3. `projMap_ellipsoid`: needs that a projective map sends quadrics to
   quadrics (the image of an ellipsoid is a bounded convex quadric body,
   hence an ellipsoid).
4. `lorentzSVD_of_maps_interior` (existence only; the spectral
   identification is proved): the S-lemma / generalized-eigenproblem
   argument of the paper; see the sketch at that theorem.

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

/-- `J` preserves the future Lorentz cone: it flips the spatial signs,
so `x₀` and `∑ xᵢ²` are unchanged. Local copy of the proof in
`Theorem3.lean` (`lorentzJ_mem_cone'`): that file imports this one, so
the lemma cannot be shared. -/
theorem lorentzJ_mem_cone_aux {x : Fin (n + 1) → ℝ} (hx : x ∈ LorentzCone n) :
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

/-- The Lorentz quadratic form, as a dot product (local copy of the
proof in `Theorem3.lean`). -/
theorem lorentzJ_dotProduct_aux (x : Fin (n + 1) → ℝ) :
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

/-- The `J`-equation for the inverse `J Λᵀ J` of a Lorentz matrix
(local copy of the proof in `Theorem3.lean`). -/
theorem lorentz_inv_J_eq_aux {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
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

/-- The inverse `Λ⁻¹ = J Λᵀ J` of a Lorentz matrix preserves the
future cone. Proof (local copy of the proof in `Theorem3.lean`): the
`J`-equation gives `Q(Λ⁻¹ z) = Q(z) ≥ 0`, so only the sign of the
time component is at issue; if it were negative, `-Λ⁻¹ z ∈ L` would
force `-z ∈ L`, hence `z = 0`, contradicting negativity. This closes
GAP 1 for the inverse — no connectedness argument is needed. -/
theorem lorentz_inv_mem_cone_aux {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {z : Fin (n + 1) → ℝ} (hz : z ∈ LorentzCone n) :
    (lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z ∈ LorentzCone n := by
  classical
  -- The quadratic form is preserved: `Q y = Q z` for `y = Λ⁻¹ z`.
  have hAT : ((lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n))ᵀ *
        (lorentzJ n * Λᵀ * lorentzJ n))ᵀ = lorentzJ n := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    exact lorentz_inv_J_eq_aux n hΛ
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
    rw [← lorentzJ_dotProduct_aux n ((lorentzJ n * Λᵀ * lorentzJ n) *ᵥ z),
      ← lorentzJ_dotProduct_aux n z, hQ]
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

/-- The transpose of a Lorentz matrix preserves the future cone, since
`Λᵀ = J Λ⁻¹ J` (local copy of the proof in `Theorem3.lean`). This
closes GAP 1 for the transpose. -/
theorem lorentz_transpose_mem_cone_aux {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) {z : Fin (n + 1) → ℝ} (hz : z ∈ LorentzCone n) :
    Λᵀ *ᵥ z ∈ LorentzCone n := by
  have hT : Λᵀ = lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n) * lorentzJ n := by
    have h1 : lorentzJ n * (lorentzJ n * Λᵀ * lorentzJ n) * lorentzJ n
        = (lorentzJ n * lorentzJ n) * Λᵀ * (lorentzJ n * lorentzJ n) := by
      simp only [Matrix.mul_assoc]
    rw [h1, lorentzJ_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact lorentzJ_mem_cone_aux n
    (lorentz_inv_mem_cone_aux n hΛ (lorentzJ_mem_cone_aux n hz))

/-- The inverse `Λ⁻¹ = J Λᵀ J` of a Lorentz matrix is Lorentz.
The `J`-equation is proved above, and cone preservation is
`lorentz_inv_mem_cone_aux` (GAP 1 is closed: the `J`-equation
preserves the quadratic form, and the sign argument in that lemma
rules out swapping future and past). -/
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
    exact lorentz_inv_mem_cone_aux n hΛ hx

/-- The transpose of a Lorentz matrix is Lorentz. The `J`-equation is
proved (`(Λᵀ)ᵀ J Λᵀ = Λ J Λᵀ = J`); cone preservation is
`lorentz_transpose_mem_cone_aux` (`Λᵀ = J Λ⁻¹ J`, so it follows from
`IsLorentz.inv` once the inverse preserves the cone — the two `J`'s
swap future and past twice). -/
theorem IsLorentz.transpose {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) : IsLorentz n Λᵀ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact lorentz_mul_J_mul_transpose n hΛ.1
  · intro x hx
    exact lorentz_transpose_mem_cone_aux n hΛ hx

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

/-- A Lorentz matrix is surjective on the cone (via `IsLorentz.inv`):
every `x ∈ L` is `Λ *ᵥ y` for some `y ∈ L`. -/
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

/-- Lemma 4 (a): `E_{W Λ_B} = E_W`. `Λ_B` is a bijection of `L`, so
precomposing with it does not change the set of projectivised images. -/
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
(via surjectivity of `Λ_A` on the cone). -/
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

/-- The lift of a convex combination is the convex combination of the
lifts (the first coordinate is `1 = ∑ w j`). -/
theorem liftPoint_sum {w : Fin (n + 1) → ℝ} {v : Fin (n + 1) → Fin n → ℝ}
    (hw : ∑ j, w j = 1) :
    liftPoint n (∑ j, w j • v j) = ∑ j, w j • liftPoint n (v j) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [liftPoint, Matrix.cons_val_zero, Finset.sum_apply, hw]
  · intro i
    simp [liftPoint, Matrix.cons_val_succ, Finset.sum_apply, Pi.smul_apply]

/-- Projectivisation of a convex combination is the convex combination
of the projectivisations, with weights rescaled by the denominators:
`π(∑ w j • z j) = ∑ (w j (z j)₀ / D) • π(z j)` where
`D = ∑ w j (z j)₀`. -/
theorem projPoint_sum {w : Fin (n + 1) → ℝ} {z : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hd : ∀ j, (z j) 0 ≠ 0) (_hD : (∑ j, w j * (z j) 0) ≠ 0) :
    projPoint n (∑ j, w j • z j)
      = ∑ j, (w j * (z j) 0 / ∑ k, w k * (z k) 0) • projPoint n (z j) := by
  funext i
  simp only [projPoint, Finset.sum_apply, Pi.smul_apply]
  calc (∑ j, w j * (z j) i.succ) / (∑ j, w j * (z j) 0)
      = ∑ j, (w j * (z j) i.succ / ∑ k, w k * (z k) 0) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    _ = ∑ j, (w j * (z j) 0 / ∑ k, w k * (z k) 0) * (z j i.succ / (z j) 0) := by
        apply Finset.sum_congr rfl
        intro j _
        calc w j * z j i.succ / ∑ k, w k * (z k) 0
            = (w j * z j i.succ * (z j) 0) / ((∑ k, w k * (z k) 0) * (z j) 0) :=
              (mul_div_mul_right _ _ (hd j)).symm
          _ = (w j * (z j) 0 / ∑ k, w k * (z k) 0) * (z j i.succ / (z j) 0) := by
              rw [div_mul_div_comm]; congr 1; ring

/-- Reindexing a convex combination along a map into `Fin (n + 1)`:
grouping the terms by their image. -/
theorem sum_fiberwise_smul {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {v : Fin (n + 1) → E} {j : ι → Fin (n + 1)} :
    ∑ i ∈ t, w i • v (j i)
      = ∑ k, (∑ i ∈ t.filter (fun i => j i = k), w i) • v k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := j)
    (f := fun i => w i • v (j i)) (fun i _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- A point of the simplex on `v` is a convex combination of the
vertices `v j`, indexed by `Fin (n + 1)` itself. -/
theorem mem_simplex_iff {v : Fin (n + 1) → Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ Simplex n v ↔
      ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • v j = x := by
  constructor
  · intro hx
    unfold Simplex at hx
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, z', hw0, hw1, hz', hcm⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    have hchoice : ∀ i, ∃ k, i ∈ t → v k = z' i := by
      intro i
      by_cases hi : i ∈ t
      · obtain ⟨k, hk⟩ := hz' i hi
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose j hj using hchoice
    refine ⟨fun k => ∑ i ∈ t.filter (fun i => j i = k), w i, ?_, ?_, ?_⟩
    · intro k
      exact Finset.sum_nonneg fun i hi => hw0 i (Finset.mem_filter.mp hi).1
    · show ∑ k, (∑ i ∈ t.filter (fun i => j i = k), w i) = 1
      have h := Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := j)
        (f := w) (fun i _ => Finset.mem_univ _)
      rw [← hw1]
      exact h
    · show ∑ k, (∑ i ∈ t.filter (fun i => j i = k), w i) • v k = x
      rw [← hcm, ← sum_fiberwise_smul (t := t) (w := w) (v := v) (j := j)]
      exact Finset.sum_congr rfl fun i hi => by rw [hj i hi]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw0 hw1 (fun j => ⟨j, rfl⟩) rfl

/-- Lemma 4 (c), simplices: `Λ̂_A` sends a `(k+1)`-vertex simplex in
`Bⁿ` to the `(k+1)`-vertex simplex on the images of its vertices.
Proved via the fractional-linear weight rescaling (`projPoint_sum`):
a projective map with positive denominator sends convex combinations
to convex combinations, with weights rescaled by the denominators. -/
theorem projMap_simplex {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΛ : IsLorentz n Λ) (v : Fin (n + 1) → Fin n → ℝ)
    (hv : ∀ j, v j ∈ unitBall n) :
    projMap n Λ '' Simplex n v = Simplex n (fun j => projMap n Λ (v j)) := by
  -- The denominators `(Λ (1, v j))₀` are strictly positive.
  have hd : ∀ j, 0 < (Λ *ᵥ liftPoint n (v j)) 0 := by
    intro j
    apply mem_lorentzCone_pos_of_ne_zero n
      (hΛ.2 _ (vecCons_one_mem_lorentzCone n (hv j)))
    exact IsLorentz.apply_ne_zero n hΛ (by
      intro h
      have h0 := congrFun h 0
      simp [Matrix.cons_val_zero] at h0)
  -- The projective map of a convex combination, as a convex combination
  -- of the projective maps, with rescaled weights.
  have hmap : ∀ (w : Fin (n + 1) → ℝ) (hw : ∑ j, w j = 1)
      (hD : 0 < ∑ j, w j * (Λ *ᵥ liftPoint n (v j)) 0),
      projMap n Λ (∑ j, w j • v j)
        = ∑ j, (w j * (Λ *ᵥ liftPoint n (v j)) 0
            / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0) • projMap n Λ (v j) := by
    intro w hw hD
    have e1 : projMap n Λ (∑ j, w j • v j)
        = projPoint n (∑ j, w j • (Λ *ᵥ liftPoint n (v j))) := by
      show projPoint n (Λ *ᵥ liftPoint n (∑ j, w j • v j)) = _
      rw [liftPoint_sum n hw, Matrix.mulVec_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul]
    have e2 := projPoint_sum n (z := fun j => Λ *ᵥ liftPoint n (v j))
      (fun j => ne_of_gt (hd j)) (ne_of_gt hD)
    calc projMap n Λ (∑ j, w j • v j)
        = projPoint n (∑ j, w j • (Λ *ᵥ liftPoint n (v j))) := e1
      _ = ∑ j, (w j * (Λ *ᵥ liftPoint n (v j)) 0
            / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0)
            • projPoint n (Λ *ᵥ liftPoint n (v j)) := e2
      _ = ∑ j, (w j * (Λ *ᵥ liftPoint n (v j)) 0
            / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0) • projMap n Λ (v j) := by
          apply Finset.sum_congr rfl
          intro j _
          rfl
  -- A convex combination with total weight `1` has a positive weight.
  have hex : ∀ (w : Fin (n + 1) → ℝ), (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      ∃ k, 0 < w k := by
    intro w hw0 hw1
    by_contra h
    have hle : ∀ j, w j ≤ 0 := fun j => le_of_not_gt (fun hj => h ⟨j, hj⟩)
    have hsum0 : ∑ j, w j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hle j) (hw0 j)
    rw [hw1] at hsum0
    exact one_ne_zero hsum0
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [mem_simplex_iff] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    obtain ⟨k0, hk0⟩ := hex w hw0 hw1
    have hD : 0 < ∑ j, w j * (Λ *ᵥ liftPoint n (v j)) 0 := by
      apply Finset.sum_pos' (fun j _ => mul_nonneg (hw0 j) (hd j).le)
      exact ⟨k0, Finset.mem_univ k0, mul_pos hk0 (hd k0)⟩
    have hsum' : ∑ j, (w j * (Λ *ᵥ liftPoint n (v j)) 0
        / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0) = 1 := by
      have h1 : ∑ j, (w j * (Λ *ᵥ liftPoint n (v j)) 0
          / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0)
          = (∑ j, w j * (Λ *ᵥ liftPoint n (v j)) 0)
            / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
      rw [h1, div_self (ne_of_gt hD)]
    rw [hmap w hw1 hD]
    exact mem_convexHull_of_exists_fintype
      (fun j => w j * (Λ *ᵥ liftPoint n (v j)) 0
        / ∑ k, w k * (Λ *ᵥ liftPoint n (v k)) 0)
      (fun j => projMap n Λ (v j))
      (fun j => div_nonneg (mul_nonneg (hw0 j) (hd j).le) hD.le)
      hsum' (fun j => ⟨j, rfl⟩) rfl
  · intro y hy
    rw [mem_simplex_iff] at hy
    obtain ⟨w', hw'0, hw'1, rfl⟩ := hy
    obtain ⟨k0, hk0⟩ := hex w' hw'0 hw'1
    have hS : 0 < ∑ k, w' k / (Λ *ᵥ liftPoint n (v k)) 0 := by
      apply Finset.sum_pos' (fun k _ => div_nonneg (hw'0 k) (hd k).le)
      exact ⟨k0, Finset.mem_univ k0, div_pos hk0 (hd k0)⟩
    have hS' : (∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0) ≠ 0 := ne_of_gt hS
    -- The preimage weights: `w k = (w' k / (z k)₀) / S`.
    refine ⟨∑ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
      / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0) • v k, ?_, ?_⟩
    · rw [mem_simplex_iff]
      refine ⟨fun k => w' k / (Λ *ᵥ liftPoint n (v k)) 0
        / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0, ?_, ?_, rfl⟩
      · intro k
        exact div_nonneg (div_nonneg (hw'0 k) (hd k).le) hS.le
      · have h1 : ∑ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
            / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0)
            = (∑ k, w' k / (Λ *ᵥ liftPoint n (v k)) 0)
              / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0 := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]
        rw [h1, div_self hS']
    · -- The projective map of the preimage is `y`.
      have hwz : ∀ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
          / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0)
          * (Λ *ᵥ liftPoint n (v k)) 0
          = w' k / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0 := by
        intro k
        rw [div_div, div_mul_eq_mul_div, mul_comm (w' k) _,
          mul_div_mul_left _ _ (ne_of_gt (hd k))]
      have hD : (∑ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
          / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0)
          * (Λ *ᵥ liftPoint n (v k)) 0)
          = 1 / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0 := by
        simp only [hwz]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, hw'1]
      have hDpos : 0 < ∑ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
          / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0)
          * (Λ *ᵥ liftPoint n (v k)) 0 := by
        rw [hD]
        exact one_div_pos.mpr hS
      have hsumw : ∑ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
          / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0) = 1 := by
        have h1 : ∑ k, (w' k / (Λ *ᵥ liftPoint n (v k)) 0
            / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0)
            = (∑ k, w' k / (Λ *ᵥ liftPoint n (v k)) 0)
              / ∑ l, w' l / (Λ *ᵥ liftPoint n (v l)) 0 := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]
        rw [h1, div_self hS']
      rw [hmap _ hsumw hDpos]
      apply Finset.sum_congr rfl
      intro k _
      rw [hwz k, hD]
      congr 1
      rw [div_div, mul_one_div_cancel hS', div_one]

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
`Λ_A x_j ∈ L`, `Λ_Bᵀ y_j ∈ L` (the latter by `IsLorentz.transpose`).
The matrix identity is `mul_vecMulVec` /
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
`IsLorentz.inv`) and uses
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

Proof (paper §4), now formalized: from `W P = Λ Σ` and
`P⁻¹ = J Pᵀ J` one gets `P⁻¹ (J Wᵀ J W) P = J Σ J Σ = Σ²`, so
`J Wᵀ J W` is similar to `Σ² = diag(σ₀², …, σₙ²)`; the eigenvalue
claim follows from the eigenvector transport `P eᵢ`, and the
characteristic-polynomial claim from similarity-invariance of the
characteristic polynomial plus `charpoly_diagonal`. The key step is
the matrix identity `(J Wᵀ J W) * P = P * diag(σ²)`, proved from
`W = Λ Σ (J Pᵀ J)` and `Λᵀ J Λ = J`. -/
theorem lorentzSingularValues_spec {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {σ : Fin (n + 1) → ℝ} (h : LorentzSVD n W σ) :
    (∀ i, Module.End.HasEigenvalue
      (lorentzJ n * Wᵀ * lorentzJ n * W).toLin' (σ i ^ 2)) ∧
      (lorentzJ n * Wᵀ * lorentzJ n * W).charpoly
        = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
  obtain ⟨Λ, P, hΛ, hP, hWP, _hσ0, _hσ⟩ := h
  -- `J Pᵀ J` is the two-sided inverse of `P`.
  have hS : (lorentzJ n * Pᵀ * lorentzJ n) * P = 1 := lorentz_left_inv n hP.1
  have hPS : P * (lorentzJ n * Pᵀ * lorentzJ n) = 1 := lorentz_right_inv n hP.1
  -- `J Σ J = Σ`, hence `J Σ J Σ = Σ²`.
  have hJSig : lorentzJ n * Matrix.diagonal σ * lorentzJ n * Matrix.diagonal σ
      = Matrix.diagonal (fun i => σ i ^ 2) := by
    have h1 : lorentzJ n * Matrix.diagonal σ * lorentzJ n = Matrix.diagonal σ := by
      simp only [lorentzJ, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    calc lorentzJ n * Matrix.diagonal σ * lorentzJ n * Matrix.diagonal σ
        = (lorentzJ n * Matrix.diagonal σ * lorentzJ n) * Matrix.diagonal σ := rfl
      _ = Matrix.diagonal σ * Matrix.diagonal σ := by rw [h1]
      _ = Matrix.diagonal (fun i => σ i ^ 2) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          simp [pow_two]
  -- `W = Λ Σ (J Pᵀ J)`, from `W P = Λ Σ` and `P (J Pᵀ J) = 1`.
  have hW : W = Λ * Matrix.diagonal σ * (lorentzJ n * Pᵀ * lorentzJ n) := by
    calc W = W * 1 := (Matrix.mul_one W).symm
      _ = W * (P * (lorentzJ n * Pᵀ * lorentzJ n)) := by rw [hPS]
      _ = (W * P) * (lorentzJ n * Pᵀ * lorentzJ n) := by simp only [Matrix.mul_assoc]
      _ = (Λ * Matrix.diagonal σ) * (lorentzJ n * Pᵀ * lorentzJ n) := by rw [hWP]
  -- The transpose, using `(J Pᵀ J)ᵀ = J P J` and `Σᵀ = Σ`.
  have hWT : Wᵀ = (lorentzJ n * P * lorentzJ n) * (Matrix.diagonal σ * Λᵀ) := by
    have hST : (lorentzJ n * Pᵀ * lorentzJ n)ᵀ = lorentzJ n * P * lorentzJ n := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        lorentzJ_transpose, Matrix.mul_assoc]
    calc Wᵀ = (Λ * Matrix.diagonal σ * (lorentzJ n * Pᵀ * lorentzJ n))ᵀ := by rw [hW]
      _ = (lorentzJ n * Pᵀ * lorentzJ n)ᵀ * (Λ * Matrix.diagonal σ)ᵀ :=
          Matrix.transpose_mul _ _
      _ = (lorentzJ n * Pᵀ * lorentzJ n)ᵀ * (Matrix.diagonal σ * Λᵀ) := by
          congr 1
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = (lorentzJ n * P * lorentzJ n) * (Matrix.diagonal σ * Λᵀ) := by rw [hST]
  -- `J (J P J) = P J`.
  have hJA : lorentzJ n * (lorentzJ n * P * lorentzJ n) = P * lorentzJ n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lorentzJ_mul_self, Matrix.one_mul]
  -- The key similarity identity: `(J Wᵀ J W) * P = P * diag(σ²)`.
  have key : (lorentzJ n * Wᵀ * lorentzJ n * W) * P
      = P * Matrix.diagonal (fun i => σ i ^ 2) := by
    calc (lorentzJ n * Wᵀ * lorentzJ n * W) * P
        = lorentzJ n * Wᵀ * lorentzJ n * (W * P) := by simp only [Matrix.mul_assoc]
      _ = lorentzJ n * Wᵀ * lorentzJ n * (Λ * Matrix.diagonal σ) := by rw [hWP]
      _ = lorentzJ n * ((lorentzJ n * P * lorentzJ n) * (Matrix.diagonal σ * Λᵀ)) *
            lorentzJ n * (Λ * Matrix.diagonal σ) := by rw [hWT]
      _ = (lorentzJ n * (lorentzJ n * P * lorentzJ n)) * (Matrix.diagonal σ * Λᵀ) *
            lorentzJ n * (Λ * Matrix.diagonal σ) := by simp only [Matrix.mul_assoc]
      _ = (P * lorentzJ n) * (Matrix.diagonal σ * Λᵀ) * lorentzJ n *
            (Λ * Matrix.diagonal σ) := by rw [hJA]
      _ = P * lorentzJ n * Matrix.diagonal σ * (Λᵀ * lorentzJ n * Λ) *
            Matrix.diagonal σ := by simp only [Matrix.mul_assoc]
      _ = P * lorentzJ n * Matrix.diagonal σ * lorentzJ n * Matrix.diagonal σ := by
          rw [hΛ.1]
      _ = P * (lorentzJ n * Matrix.diagonal σ * lorentzJ n * Matrix.diagonal σ) := by
          simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i => σ i ^ 2) := by rw [hJSig]
  -- Hence `J Wᵀ J W = P * diag(σ²) * (J Pᵀ J)`.
  have hQ : lorentzJ n * Wᵀ * lorentzJ n * W
      = P * Matrix.diagonal (fun i => σ i ^ 2) * (lorentzJ n * Pᵀ * lorentzJ n) := by
    have hcon := congrArg (· * (lorentzJ n * Pᵀ * lorentzJ n)) key
    rw [Matrix.mul_assoc, hPS, Matrix.mul_one] at hcon
    exact hcon
  constructor
  · -- Eigenvalues: `P eᵢ` is an eigenvector with eigenvalue `σᵢ²`.
    intro i
    have hDsingle : Matrix.diagonal (fun j => σ j ^ 2) *ᵥ Pi.single i (1 : ℝ)
        = σ i ^ 2 • Pi.single i (1 : ℝ) := by
      funext j
      rw [Matrix.mulVec_diagonal]
      simp only [Pi.smul_apply, Pi.single_apply]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    have hv0 : P *ᵥ Pi.single i (1 : ℝ) ≠ 0 := by
      intro h0
      have h1 := congrArg ((lorentzJ n * Pᵀ * lorentzJ n) *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec] at h1
      have h2 := congrFun h1 i
      simp at h2
    have hvec : (lorentzJ n * Wᵀ * lorentzJ n * W).toLin'
          (P *ᵥ Pi.single i (1 : ℝ))
        = σ i ^ 2 • (P *ᵥ Pi.single i (1 : ℝ)) := by
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec,
        hDsingle, Matrix.mulVec_smul]
    have hne : Module.End.eigenspace
          (lorentzJ n * Wᵀ * lorentzJ n * W).toLin' (σ i ^ 2) ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨P *ᵥ Pi.single i (1 : ℝ), Module.End.mem_eigenspace_iff.mpr hvec, hv0⟩
    exact hne
  · -- Characteristic polynomial, by similarity invariance.
    calc (lorentzJ n * Wᵀ * lorentzJ n * W).charpoly
        = (P * (Matrix.diagonal (fun i => σ i ^ 2) *
            (lorentzJ n * Pᵀ * lorentzJ n))).charpoly := by
          rw [hQ, Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun i => σ i ^ 2) *
            (lorentzJ n * Pᵀ * lorentzJ n)) * P).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal (fun i => σ i ^ 2) *
            ((lorentzJ n * Pᵀ * lorentzJ n) * P)).charpoly := by
          rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => σ i ^ 2)).charpoly := by
          rw [hS, Matrix.mul_one]
      _ = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (σ i ^ 2)) :=
          Matrix.charpoly_diagonal _

end GraceDanielsson
