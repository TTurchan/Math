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

FALSE AS STATED (do not try to prove it). The hypothesis `LorentzSVD`
does not pin the spatial ordering of `σ`: the `2 × 2` block
`[[1 - d², -dr], [dr, r²]]` has eigenvalues `λ±` with
`λ₊ + λ₋ = 1 - d² + r²`, `λ₊λ₋ = r²`, and the special value `√λ₋`
may sit at any spatial index. Counterexample (modulo Prop 5 existence,
proved in the paper; the Lean existence lemma is still open in
`LorentzSVD.lean`): `n = 2`, `d = 1/2`, `r = 1/5`, so
`λ₋ = (79 - √4641)/200 ≈ 0.0544 ≠ 1/25 = r²`. The SVD with the special
value swapped off the last index has `σ = (√λ₊, √λ₋, 1/5)`, for which
the left side is `√λ₋ + 1/5 ≈ 0.433` but the right side is `2/5`.
The swap is realised by a spatial permutation matrix, which is Lorentz.
Repair: replace `σ (Fin.last n)` by an existentially quantified `s ≥ 0`
(and add `0 ≤ r`), i.e. `∃ s, 0 ≤ s ∧ ∑ i, σ i.succ = (n - 1) * r + s ∧ …`.
Obstruction: proving the repaired form needs the singular-value
counting framework (charpoly of the `2 × 2` block plus a multiplicity
count of the non-`r²` singular values), which does not exist in this
cluster. -/
theorem egan_block_sum {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    ∑ i : Fin n, σ i.succ = ((n : ℝ) - 1) * r + σ (Fin.last n) := by
  sorry

/-- Paper §7, proof of Corollary 10: the remaining `2 × 2` block
`[[1, d], [d, r]]` (in the `(0, n)` coordinates) has
`σ₀² + σₙ² = tr = 1 - d² + r²`.

FALSE AS STATED, same counterexample as `egan_block_sum`:
`n = 2`, `d = 1/2`, `r = 1/5`, swapped SVD `σ = (√λ₊, √λ₋, 1/5)`
with `λ₊ = (79 + √4641)/200 ≈ 0.7356`: the left side is
`λ₊ + 1/25 ≈ 0.776` but the right side is `0.79`. Repair and
obstruction as in `egan_block_sum` (replace `σ (Fin.last n)` by an
existentially quantified `s ≥ 0`). -/
theorem egan_block_trace {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    (σ 0) ^ 2 + (σ (Fin.last n)) ^ 2 = 1 - d ^ 2 + r ^ 2 := by
  sorry

/-- Paper §7, proof of Corollary 10: the remaining `2 × 2` block has
`σ₀ σₙ = |det| = r`.

FALSE AS STATED, same counterexample as `egan_block_sum`:
`n = 2`, `d = 1/2`, `r = 1/5`, swapped SVD `σ = (√λ₊, √λ₋, 1/5)`:
the left side is `√λ₊ / 5 ≈ 0.172` but the right side is `1/5`.
Repair and obstruction as in `egan_block_sum` (replace
`σ (Fin.last n)` by an existentially quantified `s ≥ 0`, and add
`0 ≤ r`, since the left side is nonnegative). -/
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
`(1 - r)² - (n - 1)² r² = (1 - n r) (1 + (n - 2) r)`.

Note: this proof as written goes through `egan_block_sum`,
`egan_block_trace`, `egan_block_det`, which are false as stated (see
there); the statement itself is true, and its proof awaits the
repaired (existential) block facts. -/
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

FALSE AS STATED (do not try to prove it). As in `egan_block_sum`, the
hypothesis does not pin the spatial ordering of `σ`: the special value
`√λ₋` (where `λ₋` is the smaller root of `X² - (1 - d² + aₖ²) X + aₖ²`)
may sit at any spatial index. Counterexample (modulo Prop 5 existence,
proved in the paper): `n = 2`, `k = 0`, `a = (1/5, 1/3)`, `d = 1/2`,
so `λ₋ = (79 - √4641)/200 ≈ 0.0544`. The SVD with the special value
swapped off index `k` has `σ = (√λ₊, 1/3, √λ₋)`, for which the left
side is `1/3 + √λ₋ ≈ 0.567` but the right side is `1/3 + 1/3 = 2/3`.
Repair: replace `σ k.succ` by an existentially quantified `s ≥ 0`
(and add `∀ i, 0 ≤ a i`, since `σ i.succ = a i` needs `a i ≥ 0`).
Obstruction: proving the repaired form needs the singular-value
counting framework (charpoly of the `2 × 2` block plus a multiplicity
count of the non-`aᵢ²` singular values), which does not exist in this
cluster. -/
theorem axial_block_sum {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    ∑ i : Fin n, σ i.succ = σ k.succ + (∑ i, a i - a k) := by
  sorry

/-- Paper §7, proof of Corollary 11: the `2 × 2` block on axis `k`
has `σ₀² + σₖ² = 1 - d² + aₖ²`.

FALSE AS STATED, same counterexample as `axial_block_sum`:
`n = 2`, `k = 0`, `a = (1/5, 1/3)`, `d = 1/2`, swapped SVD
`σ = (√λ₊, 1/3, √λ₋)`: the left side is `λ₊ + 1/9 ≈ 0.847` but
the right side is `0.79`. Repair and obstruction as in
`axial_block_sum` (replace `σ k.succ` by an existentially quantified
`s ≥ 0`). -/
theorem axial_block_trace {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    (σ 0) ^ 2 + (σ k.succ) ^ 2 = 1 - d ^ 2 + (a k) ^ 2 := by
  sorry

/-- Paper §7, proof of Corollary 11: the `2 × 2` block on axis `k`
has `σ₀ σₖ = aₖ`.

FALSE AS STATED, same counterexample as `axial_block_sum`:
`n = 2`, `k = 0`, `a = (1/5, 1/3)`, `d = 1/2`, swapped SVD
`σ = (√λ₊, 1/3, √λ₋)`: the left side is `√λ₊ / 3 ≈ 0.286` but
the right side is `1/5`. In fact it is already false for `n = 1`
when `aₖ < 0`, since the left side is nonnegative. Repair and
obstruction as in `axial_block_sum` (replace `σ k.succ` by an
existentially quantified `s ≥ 0`, with `σ 0 * s = |a k|`, or add
`0 ≤ a k`). -/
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
`(1 - aₖ)² - (∑ aᵢ - aₖ)² = (1 - ∑ aᵢ)(1 - aₖ + ∑_{i ≠ k} aᵢ)`.

Note: this proof as written goes through `axial_block_sum`,
`axial_block_trace`, `axial_block_det`, which are false as stated (see
there); the statement itself is true, and its proof awaits the
repaired (existential) block facts. -/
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

/-- Image of an ellipsoid under the affine map `x ↦ S⁻¹ (x - f)`. -/
theorem affine_image_ellipsoid (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    (fun x => S⁻¹ *ᵥ (x - f)) '' Ellipsoid n c T =
      Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) := by
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hInv2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hInv1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hA : ∀ y : Fin n → ℝ, S⁻¹ *ᵥ (S *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hInv1, Matrix.one_mulVec]
  have hB : ∀ z : Fin n → ℝ, S *ᵥ (S⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hInv2, Matrix.one_mulVec]
  have hBT : ∀ u : Fin n → ℝ, S *ᵥ ((S⁻¹ * T) *ᵥ u) = T *ᵥ u := fun u => by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hInv2, Matrix.one_mul]
  ext x
  simp only [Set.mem_image, Ellipsoid, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, hxy⟩
    refine ⟨u, hu, ?_⟩
    rw [← hxy]
    have h1 : c + T *ᵥ u - f = (c - f) + T *ᵥ u := by abel
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨S *ᵥ (S⁻¹ *ᵥ (c - f) + (S⁻¹ * T) *ᵥ u) + f, ⟨u, hu, ?_⟩, ?_⟩
    · rw [Matrix.mulVec_add, hB, hBT]
      abel
    · rw [add_sub_cancel_right, hA]

/-- Image of the ellipsoid `F` under the affine map `x ↦ S⁻¹ (x - f)`:
it is the unit ball. -/
theorem affine_image_unitBall (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.det ≠ 0) :
    (fun x => S⁻¹ *ᵥ (x - f)) '' Ellipsoid n f S = unitBall n := by
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hInv1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hA : ∀ y : Fin n → ℝ, S⁻¹ *ᵥ (S *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hInv1, Matrix.one_mulVec]
  ext x
  simp only [Set.mem_image, Ellipsoid, unitBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, hxy⟩
    rw [← hxy, add_sub_cancel_left, hA]
    exact hu
  · intro hx
    exact ⟨f + S *ᵥ x, ⟨x, hx, rfl⟩, by rw [add_sub_cancel_left, hA]⟩

/-- Image of a simplex under the affine map `x ↦ S⁻¹ (x - f)`: the
convex hull of the transformed vertices, via `AffineMap.image_convexHull`. -/
theorem affine_image_simplex (v : Fin (n + 1) → Fin n → ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v =
      Simplex n (fun i => S⁻¹ *ᵥ (v i - f)) := by
  let aff : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.mk' (fun x => S⁻¹ *ᵥ (x - f)) (Matrix.toLin' S⁻¹) 0 (by
      intro p'
      simp only [Matrix.toLin'_apply, vsub_eq_sub, sub_zero, vadd_eq_add]
      rw [Matrix.mulVec_sub, zero_sub, Matrix.mulVec_neg, sub_eq_add_neg])
  calc (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v
      = aff '' convexHull ℝ (Set.range v) := rfl
    _ = convexHull ℝ (aff '' Set.range v) := AffineMap.image_convexHull aff _
    _ = convexHull ℝ (Set.range (fun i => S⁻¹ *ᵥ (v i - f))) := by
        rw [← Set.range_comp]
        congr 1
    _ = Simplex n (fun i => S⁻¹ *ᵥ (v i - f)) := rfl

/-- Paper §7, proof of Corollary 12: the affine map
`x ↦ S⁻¹ (x - f)` maps `F` onto `Bⁿ`, maps simplices to simplices,
and preserves inclusion, so nesting inside `F` is equivalent to
nesting of the transformed ellipsoid inside the unit ball. -/
theorem affine_transfer (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    EllipsoidNestedIn n c T f S ↔
      EllipsoidNested n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) := by
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hInv2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hInv1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hAB : ∀ y : Fin n → ℝ, S⁻¹ *ᵥ (S *ᵥ y + f - f) = y := fun y => by
    rw [add_sub_cancel_right]
    rw [Matrix.mulVec_mulVec, hInv1, Matrix.one_mulVec]
  have hBA : ∀ x : Fin n → ℝ, S *ᵥ (S⁻¹ *ᵥ (x - f)) + f = x := fun x => by
    rw [Matrix.mulVec_mulVec, hInv2, Matrix.one_mulVec, sub_add_cancel]
  have hAE := affine_image_ellipsoid n c T f S hS
  have hAF := affine_image_unitBall n f S hS
  have hBE : (fun y => S *ᵥ y + f) '' Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T)
      = Ellipsoid n c T := by
    rw [← hAE, Set.image_image]
    have hid : (fun x => S *ᵥ S⁻¹ *ᵥ (x - f) + f) = id :=
      funext fun x => hBA x
    rw [hid, Set.image_id]
  have hBF : (fun y => S *ᵥ y + f) '' unitBall n = Ellipsoid n f S := by
    rw [← hAF, Set.image_image]
    have hid : (fun x => S *ᵥ S⁻¹ *ᵥ (x - f) + f) = id :=
      funext fun x => hBA x
    rw [hid, Set.image_id]
  have hBS : ∀ v : Fin (n + 1) → Fin n → ℝ,
      (fun y => S *ᵥ y + f) '' Simplex n v =
        Simplex n (fun i => S *ᵥ v i + f) := by
    intro v
    have h1 := affine_image_simplex n (fun i => S *ᵥ v i + f) f S
    have hABv : (fun i => S⁻¹ *ᵥ ((S *ᵥ v i + f) - f)) = v := by
      funext i
      exact hAB (v i)
    rw [hABv] at h1
    rw [← h1, Set.image_image]
    have hid : (fun x => S *ᵥ S⁻¹ *ᵥ (x - f) + f) = id :=
      funext fun x => hBA x
    rw [hid, Set.image_id]
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨fun i => S⁻¹ *ᵥ (v i - f), ?_, ?_⟩
    · have hsub : Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) ⊆
          (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v := by
        rw [← hAE]
        exact Set.image_mono h1
      rw [affine_image_simplex] at hsub
      exact hsub
    · have hsub : (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v ⊆
          (fun x => S⁻¹ *ᵥ (x - f)) '' Ellipsoid n f S := Set.image_mono h2
      rw [affine_image_simplex, hAF] at hsub
      exact hsub
  · rintro ⟨v, h1, h2⟩
    refine ⟨fun i => S *ᵥ v i + f, ?_, ?_⟩
    · have hsub : (fun y => S *ᵥ y + f) '' Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T)
          ⊆ (fun y => S *ᵥ y + f) '' Simplex n v := Set.image_mono h1
      rw [hBE, hBS] at hsub
      exact hsub
    · have hsub : (fun y => S *ᵥ y + f) '' Simplex n v ⊆
          (fun y => S *ᵥ y + f) '' unitBall n := Set.image_mono h2
      rw [hBS, hBF] at hsub
      exact hsub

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
Used to compute the affine image of a coaxial ellipsoid. -/
theorem diag_inv_mul_diag (s a : Fin n → ℝ) (hs : ∀ i, s i ≠ 0) :
    (Matrix.diagonal s)⁻¹ * Matrix.diagonal a =
      Matrix.diagonal (fun i => a i / s i) := by
  have hinv : (Matrix.diagonal s)⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hs i)
  rw [hinv, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [div_eq_mul_inv, mul_comm]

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
