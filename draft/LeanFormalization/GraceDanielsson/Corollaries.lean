import LeanFormalization.GraceDanielsson.Basic

open scoped Matrix

/-!
# Grace–Danielsson: corollaries (§7 of the paper)

Formalization of Corollaries 10–12 of Trevor Turchan,
"Simplices between ellipsoids: an n-dimensional Grace–Danielsson
theorem via the Lorentz group", Nov 2026.

Every result here is stated **conditional on Theorem 1** (the Lorentz
singular value criterion), which is being proved in the sibling files:
each theorem takes as a hypothesis the instance of Theorem 1 at the
ellipsoid in question,

  `hThm : EllipsoidNested n c T ↔ lorentzCriterion n σ`,

together with the Lorentz SVD data `LorentzSVD n (WE n c T) σ`.
The remaining work is then the explicit algebra of the paper's
§7 block computations. The block computations themselves (the values
of the Lorentz singular values for the ball / axial / diagonal cases)
are recorded as separate lemmas with `sorry`, with the paper's
computation in the comments; the passage from the block data to the
closed-form inequality is proved.

Notation: `σ 0` is the largest Lorentz singular value, `σ (Fin.last n)`
is the last one (`σₙ` in the paper), and `σ i.succ` (`i : Fin n`) are
the spatial ones `σ₁, …, σₙ`.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-! ### Corollary 10: Egan's conjecture -/

/-- Paper §7, proof of Corollary 10: the coordinates `1, …, n - 1`
decouple and give `σ₁ = ⋯ = σ_{n-1} = r`, so the sum of the spatial
Lorentz singular values is `(n - 1) r + σₙ`.

TODO: prove from the Lorentz SVD (Proposition 5) and the block form
of `W_E` for `c = d eₙ`, `T = r I`. -/
theorem egan_block_sum {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    ∑ i : Fin n, σ i.succ = ((n : ℝ) - 1) * r + σ (Fin.last n) := by
  sorry

/-- Paper §7, proof of Corollary 10: the remaining `2 × 2` block
`[[1, d], [d, r]]` (in the `(0, n)` coordinates) has
`σ₀² + σₙ² = tr = 1 - d² + r²`.

TODO: prove from the Lorentz SVD and the characteristic polynomial
of the block. -/
theorem egan_block_trace {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    (σ 0) ^ 2 + (σ (Fin.last n)) ^ 2 = 1 - d ^ 2 + r ^ 2 := by
  sorry

/-- Paper §7, proof of Corollary 10: the remaining `2 × 2` block has
`σ₀ σₙ = |det| = r`.

TODO: prove from the Lorentz SVD and the characteristic polynomial
of the block. -/
theorem egan_block_det {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    σ 0 * σ (Fin.last n) = r := by
  sorry

/-- **Corollary 10 (Egan's conjecture).** A ball of radius `r` whose
centre is at distance `d` from the origin, contained in the interior
of `Bⁿ`, lies in a simplex inscribed in `Bⁿ` iff
`d² ≤ (1 - n r) (1 + (n - 2) r)`.

For `n = 2` this is Euler's inequality, and for `n = 3` the
Grace–Danielsson inequality. The proof is the paper's: from the block
facts, `(σ₀ - σₙ)² = (1 - r)² - d²`, and condition (3) reads
`σ₀ - σₙ ≥ (n - 1) r`, which is equivalent to the stated bound since
`(1 - r)² - (n - 1)² r² = (1 - n r) (1 + (n - 2) r)`. -/
theorem egan_iff {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ)
    (hThm : EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1) ↔
        lorentzCriterion n σ) :
    EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1) ↔
        d ^ 2 ≤ (1 - (n : ℝ) * r) * (1 + ((n : ℝ) - 2) * r) := by
  obtain ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩ := hSVD
  have hsum := egan_block_sum n hn ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  have htr := egan_block_trace n hn ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  have hdet := egan_block_det n hn ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  -- `(σ₀ - σₙ)² = (1 - r)² - d²`, from the trace and determinant facts.
  have hdiff : (σ 0 - σ (Fin.last n)) ^ 2 = (1 - r) ^ 2 - d ^ 2 := by
    linear_combination htr - 2 * hdet
  have hnum : (1 - (n : ℝ) * r) * (1 + ((n : ℝ) - 2) * r)
      = (1 - r) ^ 2 - (((n : ℝ) - 1) * r) ^ 2 := by ring
  have hnn1 : (0 : ℝ) ≤ ((n : ℝ) - 1) * r := by
    apply mul_nonneg _ hr
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hnn2 : (0 : ℝ) ≤ σ 0 - σ (Fin.last n) := by
    have h := (hσ (Fin.last n)).2
    linarith
  rw [hThm, hnum]
  unfold lorentzCriterion
  rw [hsum]
  constructor
  · intro h
    have hle : ((n : ℝ) - 1) * r ≤ σ 0 - σ (Fin.last n) := by linarith
    have hsq := (sq_le_sq₀ hnn1 hnn2).mpr hle
    linarith [hdiff, hsq]
  · intro h
    have hsq : (((n : ℝ) - 1) * r) ^ 2 ≤ (σ 0 - σ (Fin.last n)) ^ 2 := by
      linarith [hdiff, h]
    have hle := (sq_le_sq₀ hnn1 hnn2).mp hsq
    linarith

/-! ### Corollary 11: axial and centred ellipsoids -/

/-- **Corollary 11, centred case.** A centred ellipsoid with
semi-axes `a₁, …, aₙ` is nested iff `a₁ + ⋯ + aₙ ≤ 1`.

The Lorentz SVD data enter through `hσ0` (`σ₀ = 1`, since the
`W_E` of a centred ellipsoid is `diag(1, a₁, …, aₙ)`) and `hsum`
(the spatial Lorentz singular values sum to `∑ aᵢ`). -/
theorem centred_iff (a : Fin n → ℝ) (_ha : ∀ i, 0 ≤ a i)
    (σ : Fin (n + 1) → ℝ)
    (hThm : EllipsoidNested n 0 (Matrix.diagonal a) ↔ lorentzCriterion n σ)
    (hσ0 : σ 0 = 1) (hsum : ∑ i : Fin n, σ i.succ = ∑ i, a i) :
    EllipsoidNested n 0 (Matrix.diagonal a) ↔ ∑ i, a i ≤ 1 := by
  rw [hThm]
  change (∑ i : Fin n, σ i.succ) ≤ σ 0 ↔ ∑ i, a i ≤ 1
  rw [hsum, hσ0]

/-- Paper §7, proof of Corollary 11: for a centre at distance `d`
along the axis of `aₖ`, all coordinates except `k` decouple, so the
spatial Lorentz singular values sum to `σₖ + (∑ aᵢ - aₖ)`.

TODO: prove from the Lorentz SVD and the block form of `W_E`. -/
theorem axial_block_sum {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    ∑ i : Fin n, σ i.succ = σ k.succ + (∑ i, a i - a k) := by
  sorry

/-- Paper §7, proof of Corollary 11: the `2 × 2` block on axis `k`
has `σ₀² + σₖ² = 1 - d² + aₖ²`.

TODO: prove from the Lorentz SVD and the characteristic polynomial
of the block. -/
theorem axial_block_trace {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    (σ 0) ^ 2 + (σ k.succ) ^ 2 = 1 - d ^ 2 + (a k) ^ 2 := by
  sorry

/-- Paper §7, proof of Corollary 11: the `2 × 2` block on axis `k`
has `σ₀ σₖ = aₖ`.

TODO: prove from the Lorentz SVD and the characteristic polynomial
of the block. -/
theorem axial_block_det {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    σ 0 * σ k.succ = a k := by
  sorry

/-- **Corollary 11, axial case.** Let `E ⊆ int Bⁿ` have semi-axes
`a₁, …, aₙ`, with its centre at distance `d` along the axis of
`aₖ`. Then `E` is nested iff
`d² ≤ (1 - ∑ aᵢ) (1 - aₖ + ∑_{i ≠ k} aᵢ)`.

The proof is the paper's: from the block facts,
`(σ₀ - σₖ)² = (1 - aₖ)² - d²`, and condition (3) reads
`σₖ + (∑ aᵢ - aₖ) ≤ σ₀`, i.e. `∑ aᵢ - aₖ ≤ σ₀ - σₖ`; squaring
(both sides nonnegative) gives the stated bound, since
`(1 - aₖ)² - (∑ aᵢ - aₖ)² = (1 - ∑ aᵢ)(1 - aₖ + ∑_{i ≠ k} aᵢ)`. -/
theorem axial_iff (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (k : Fin n)
    (d : ℝ) (_hd : 0 ≤ d) (σ : Fin (n + 1) → ℝ)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ)
    (hThm : EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a) ↔
        lorentzCriterion n σ) :
    EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a) ↔
        d ^ 2 ≤ (1 - ∑ i, a i) * (1 - a k + (∑ i, a i - a k)) := by
  obtain ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩ := hSVD
  have hsum := axial_block_sum n k ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  have htr := axial_block_trace n k ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  have hdet := axial_block_det n k ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  -- `(σ₀ - σₖ)² = (1 - aₖ)² - d²`, from the trace and determinant facts.
  have hdiff : (σ 0 - σ k.succ) ^ 2 = (1 - a k) ^ 2 - d ^ 2 := by
    linear_combination htr - 2 * hdet
  have hnum : (1 - ∑ i, a i) * (1 - a k + (∑ i, a i - a k))
      = (1 - a k) ^ 2 - (∑ i, a i - a k) ^ 2 := by ring
  have hnn1 : (0 : ℝ) ≤ ∑ i, a i - a k := by
    have hle := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ k)
    linarith
  have hnn2 : (0 : ℝ) ≤ σ 0 - σ k.succ := by
    have h := (hσ k.succ).2
    linarith
  rw [hThm, hnum]
  unfold lorentzCriterion
  rw [hsum]
  constructor
  · intro h
    have hle : ∑ i, a i - a k ≤ σ 0 - σ k.succ := by linarith
    have hsq := (sq_le_sq₀ hnn1 hnn2).mpr hle
    linarith [hdiff, hsq]
  · intro h
    have hsq : (∑ i, a i - a k) ^ 2 ≤ (σ 0 - σ k.succ) ^ 2 := by
      linarith [hdiff, h]
    have hle := (sq_le_sq₀ hnn1 hnn2).mp hsq
    linarith

/-! ### Corollary 12: ellipsoid in ellipsoid -/

/-- Nesting of an ellipsoid inside another ellipsoid: there is a
simplex `Δ` with `E ⊆ Δ ⊆ F`. This is the `F`-analogue of
`EllipsoidNested` (which is nesting inside the unit ball). -/
def EllipsoidNestedIn (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v : Fin (n + 1) → Fin n → ℝ,
    Ellipsoid n c T ⊆ Simplex n v ∧ Simplex n v ⊆ Ellipsoid n f S

/-- Paper §7, proof of Corollary 12: the affine map
`x ↦ S⁻¹ (x - f)` maps `F` onto `Bⁿ`, maps simplices to simplices,
and preserves inclusion, so nesting inside `F` is equivalent to
nesting of the transformed ellipsoid inside the unit ball.

TODO: prove. The missing steps are the image of a convex hull under
an affine map (`convexHull` of the transformed vertices) and the
identification of the preimage of the unit ball with `F`. -/
theorem affine_transfer (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    EllipsoidNestedIn n c T f S ↔
      EllipsoidNested n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) := by
  sorry

/-- **Corollary 12, criterion form.** `E` satisfies `E ⊆ Δ ⊆ F` for
some simplex `Δ` iff the affine image ellipsoid
`{S⁻¹ (c - f) + S⁻¹ T u}` satisfies Theorem 1's criterion
(equivalently, by Theorem 9, the Clifford conditions). -/
theorem ellipsoid_in_ellipsoid_iff_criterion
    (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0)
    (σ : Fin (n + 1) → ℝ)
    (_hSVD : LorentzSVD n (WE n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T)) σ)
    (hThm : EllipsoidNested n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) ↔
      lorentzCriterion n σ) :
    EllipsoidNestedIn n c T f S ↔ lorentzCriterion n σ := by
  rw [affine_transfer n c T f S hS, hThm]

/-- The inverse of a diagonal matrix is the diagonal of the inverses.
Used to compute the affine image of a coaxial ellipsoid.

TODO: prove entrywise (`Matrix.inv` of a diagonal matrix). -/
theorem diag_inv_mul_diag (s a : Fin n → ℝ) (hs : ∀ i, s i ≠ 0) :
    (Matrix.diagonal s)⁻¹ * Matrix.diagonal a =
      Matrix.diagonal (fun i => a i / s i) := by
  sorry

/-- **Corollary 12, coaxial concentric case.** If `E` and `F` are
coaxial with semi-axes `aᵢ` and `sᵢ` and concentric, the condition is
`∑ aᵢ / sᵢ ≤ 1`. This follows from the centred case of Corollary 11
applied to the affine image ellipsoid, whose semi-axes are `aᵢ / sᵢ`.

(The `n = 3` form in terms of `δ² = gᵀ Q_F⁻¹ g` and the elementary
symmetric functions of the eigenvalues of `Q_F⁻¹ Q_E` is not
formalized here; it is the same statement read through Theorem 9.) -/
theorem coaxial_concentric_iff (a s : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, 0 < s i) (σ : Fin (n + 1) → ℝ)
    (_hSVD : LorentzSVD n
      (WE n 0 ((Matrix.diagonal s)⁻¹ * Matrix.diagonal a)) σ)
    (hThm : EllipsoidNested n 0 ((Matrix.diagonal s)⁻¹ * Matrix.diagonal a) ↔
      lorentzCriterion n σ)
    (hσ0 : σ 0 = 1)
    (hsum : ∑ i : Fin n, σ i.succ = ∑ i, a i / s i) :
    EllipsoidNestedIn n 0 (Matrix.diagonal a) 0 (Matrix.diagonal s) ↔
      ∑ i, a i / s i ≤ 1 := by
  have hdet : (Matrix.diagonal s).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ne_of_gt (hs i))
  have hT : (Matrix.diagonal s)⁻¹ * Matrix.diagonal a =
      Matrix.diagonal (fun i => a i / s i) :=
    diag_inv_mul_diag n s a (fun i => ne_of_gt (hs i))
  rw [hT] at hThm
  rw [affine_transfer n 0 (Matrix.diagonal a) 0 (Matrix.diagonal s) hdet, hT]
  simp only [sub_self, Matrix.mulVec_zero]
  exact centred_iff n (fun i => a i / s i)
    (fun i => div_nonneg (ha i) (le_of_lt (hs i))) σ hThm hσ0 hsum

end GraceDanielsson
