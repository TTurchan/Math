import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# RigidityHeightCore.lean

Elementary cores for the rigidity-lemma attempt on `T_coupled(m,m)`
(see `~/workspace/quantum-lifting/rigidity-lemma.md`).

Rigidity claim attempted: every destabilizing flag of `T_coupled(m,m)`
(`n = 7m+4`, entries in `{-1,0,1,2}`) has a step of height
`H(U) = log₂ det(U ∩ ℤ^n)` equal to `2^{Ω(m)}`, matching the reported
exponential height `H(U*) = 2(2^m - 1)` of Kempf's canonical optimal flag.

Verdict of the attempt (details in the note): **blocked at the propagation
lemma**. The explicit entry list of `T_coupled` is not in the workspace, so
the exact-vanishing propagation from the pin edges through the reciprocal
loop cannot be verified. What is proved here genuinely:

* Sparse-tower forcing, line form: an integer vector on the line through a
  sparse tower vector `(1, τ, 0, …)`, `τ = 2^{2^{m-1}}`, has a coordinate
  of size `≥ τ`. Hence that line has height `≥ 2^{m-1}`.
* Sparse-tower forcing, hyperplane form: an integer normal vector `a` whose
  kernel contains the sparse tower vector, with `a₁ ≠ 0`, has `|a₀| ≥ τ`.
  Hence that hyperplane has height `≥ 2^{m-1}` (height of `ker a` for
  primitive `a` is `log₂ ‖a‖`; that lattice identity is standard and is
  NOT formalized here — the coordinate bound is).
* Conditional rigidity assembly: IF a height function `H` on rational
  subspaces satisfies intersection subadditivity
  `H(U ∩ W) ≤ H(U) + H(W) + C` (standard slope inequality, Bost–Grayson;
  hypothesis, not formalized) AND propagation holds (every destabilizing
  step `U` meets some low-height subspace `W` in a subspace of height
  `≥ 2^{m-1}`), THEN `H(U) ≥ 2^{m-1} - C - H(W)`. Propagation is exactly
  the unverified step.
* Margin arithmetic: a short flag may have margin as low as `2^{-m²}`
  (weights of denominator `2^{m²}` are still polynomial-height), while the
  optimal margin scale is `c ≲ 3δ ≈ 0.09/(m²2^m)`. The ratio is
  `≤ 2^{-m}` for `m ≥ 4`, so quantitative Kempf theory (which controls
  only 1-PS of near-maximal margin) cannot force rigidity. Numbers in
  the note.

Zero sorry/admit/axiom. External inputs are explicit hypotheses only.
-/

namespace Research.RigidityHeightCore

open scoped BigOperators

/-- Tower scale of the reciprocal-squaring loop: `τ m = 2^{2^{m-1}}`,
the size of `x_{m-1} = 2^{2^{m-1}}` in the reported construction. -/
def tower (m : ℕ) : ℚ := 2 ^ (2 ^ (m - 1))

theorem tower_pos (m : ℕ) : 0 < tower m := by
  unfold tower; positivity

theorem tower_ge_one (m : ℕ) : 1 ≤ tower m := by
  unfold tower
  exact one_le_pow₀ (by norm_num)

/-- `log₂ (tower m) = 2^{m-1}`: the height scale a sparse tower vector
forces. -/
theorem logb_tower (m : ℕ) : Real.logb 2 (tower m : ℝ) = 2 ^ (m - 1) := by
  unfold tower
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  simp

section SparseTowerForcing

variable {ι : Type*} {i₀ i₁ : ι}

/-- Line form of sparse-tower forcing. If an integer vector `w` lies on the
line through the sparse tower vector with coordinates `(1, τ)` at
`(i₀, i₁)` — encoded as `w i₁ = τ * w i₀` — and `w i₀ ≠ 0`, then
`|w i₁| ≥ τ`. In particular the primitive integer generator of that line
has sup-norm `≥ τ = 2^{2^{m-1}}`, so the line's height is `≥ 2^{m-1}`. -/
theorem sparse_tower_line {m : ℕ} {w : ι → ℤ} (hw₀ : w i₀ ≠ 0)
    (h : (w i₁ : ℚ) = tower m * w i₀) :
    tower m ≤ |(w i₁ : ℚ)| := by
  rw [h, abs_mul]
  have hτ : |(tower m : ℚ)| = tower m := abs_of_pos (tower_pos m)
  rw [hτ]
  have hw : (1 : ℚ) ≤ |(w i₀ : ℚ)| := by
    have : 1 ≤ |w i₀| := Int.one_le_abs hw₀
    exact_mod_cast this
  calc tower m = tower m * 1 := (mul_one _).symm
    _ ≤ tower m * |(w i₀ : ℚ)| :=
        mul_le_mul_of_nonneg_left hw (le_of_lt (tower_pos m))

/-- Hyperplane form of sparse-tower forcing. If an integer normal vector
`a` annihilates the sparse tower vector — encoded as `a i₀ + τ * a i₁ = 0`
— and `a i₁ ≠ 0`, then `|a i₀| ≥ τ`. For primitive `a` the height of
`ker a` is `log₂ ‖a‖ ≥ log₂ |a i₀| ≥ 2^{m-1}` (the lattice identity is
standard, not formalized here). The hypothesis `a i₁ ≠ 0` is the
nondegeneracy the pin edges are reported to supply; without it the
conclusion is false (e.g. `a = e_{i₀}^⊥` coordinate hyperplane). -/
theorem sparse_tower_hyperplane {m : ℕ} {a : ι → ℤ} (ha₁ : a i₁ ≠ 0)
    (h : (a i₀ : ℚ) + tower m * a i₁ = 0) :
    tower m ≤ |(a i₀ : ℚ)| := by
  have h' : (a i₀ : ℚ) = -(tower m * a i₁) := by linarith
  rw [h', abs_neg, abs_mul, abs_of_pos (tower_pos m)]
  have ha : (1 : ℚ) ≤ |(a i₁ : ℚ)| := by
    have : 1 ≤ |a i₁| := Int.one_le_abs ha₁
    exact_mod_cast this
  calc tower m = tower m * 1 := (mul_one _).symm
    _ ≤ tower m * |(a i₁ : ℚ)| :=
        mul_le_mul_of_nonneg_left ha (le_of_lt (tower_pos m))

end SparseTowerForcing

section ConditionalAssembly

variable {ι : Type*}

/-- Conditional rigidity assembly. Hypotheses, both explicit and neither
formalized here:

* `hsub`: intersection subadditivity of the height function `H`
  (standard slope inequality; `C = O(n log n)` in the usual normalization).
* `hprop` (PROPAGATION — the blocked step): the destabilizing step `U`
  meets a subspace `W` of height `≤ C₀` in a subspace of height
  `≥ 2^{m-1}`. For `T_coupled` this is what exact vanishing along the
  reciprocal loop, seeded by the pin edges, would have to supply; it
  cannot be verified without the explicit entry list.

Conclusion: `H U ≥ 2^{m-1} - C - C₀ = 2^{Ω(m)}`. -/
theorem rigidity_assembly {m : ℕ} {C C₀ : ℝ}
    (H : Submodule ℚ (ι → ℚ) → ℝ)
    (hsub : ∀ U W : Submodule ℚ (ι → ℚ), H (U ⊓ W) ≤ H U + H W + C)
    {U W : Submodule ℚ (ι → ℚ)}
    (hW : H W ≤ C₀)
    (hprop : (2 : ℝ) ^ (m - 1) ≤ H (U ⊓ W)) :
    (2 : ℝ) ^ (m - 1) - C - C₀ ≤ H U := by
  have h := hsub U W
  linarith

/-- Same assembly with the propagation output in tower form: if the
intersection has height at least `log₂ (tower m)`, the step `U` inherits
height `≥ 2^{m-1} - C - C₀`. -/
theorem rigidity_assembly_tower {m : ℕ} {C C₀ : ℝ}
    (H : Submodule ℚ (ι → ℚ) → ℝ)
    (hsub : ∀ U W : Submodule ℚ (ι → ℚ), H (U ⊓ W) ≤ H U + H W + C)
    {U W : Submodule ℚ (ι → ℚ)}
    (hW : H W ≤ C₀)
    (hprop : Real.logb 2 (tower m : ℝ) ≤ H (U ⊓ W)) :
    (2 : ℝ) ^ (m - 1) - C - C₀ ≤ H U := by
  rw [logb_tower] at hprop
  exact rigidity_assembly H hsub hW hprop

end ConditionalAssembly

section MarginArithmetic

/-- `m² ≤ 2^m` for `m ≥ 4`, the elementary bound behind the margin ratio. -/
theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : 1 ≤ k := by omega
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith [hk]
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := by exact Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- Margin-ratio bound. A destabilizing flag with weights of denominator
`2^{m²}` (polynomial height) can have margin as low as `2^{-m²}`, while
the optimal margin scale for `T_coupled` is `c ≲ 1/(m² 2^m)` (reported
gap `δ ≈ 0.03/(m²2^m)`, `c ≤ 3δ` in the two-step-per-mode regime).
This lemma bounds the ratio: `2^{-m²} ≤ 2^{-m} / (m² 2^m)` for `m ≥ 4`,
i.e. a short flag's margin may be a factor `≤ 2^{-m}` below the optimal
margin scale. Quantitative Kempf theory controls only near-maximal-margin
1-PS, so it cannot force a short flag to resemble the optimal flag. -/
theorem margin_ratio_le {m : ℕ} (hm : 4 ≤ m) :
    (2 : ℝ) ^ (-(m ^ 2 : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) / (m ^ 2 * 2 ^ m) := by
  have hden : (0 : ℝ) < m ^ 2 * 2 ^ m := by positivity
  have hrhs : (2 : ℝ) ^ (-(m : ℤ)) / (m ^ 2 * 2 ^ m) = 1 / (m ^ 2 * 2 ^ (2 * m)) := by
    rw [zpow_neg, zpow_natCast]
    field_simp
    rw [pow_mul']
  have hlhs : (2 : ℝ) ^ (-(m ^ 2 : ℤ)) = 1 / 2 ^ (m ^ 2) := by
    rw [zpow_neg, one_div]
    norm_cast
  rw [hrhs, hlhs]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : (m : ℝ) ^ 2 ≤ 2 ^ m := by exact_mod_cast sq_le_two_pow hm
  calc (m : ℝ) ^ 2 * 2 ^ (2 * m) ≤ 2 ^ m * 2 ^ (2 * m) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ (3 * m) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (m ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith [hm]

end MarginArithmetic

end Research.RigidityHeightCore
