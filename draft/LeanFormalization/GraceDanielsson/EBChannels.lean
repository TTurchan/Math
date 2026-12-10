import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.Corollaries
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped Matrix

/-!
# Grace–Danielsson: entanglement-breaking qubit channels (§8)

Formalization of Corollary 13 and Table 1 of Trevor Turchan,
"Simplices between ellipsoids: an n-dimensional Grace–Danielsson
theorem via the Lorentz group", Nov 2026.

A qubit channel acts on Bloch vectors as `x ↦ c + T x`, mapping the
Bloch ball onto an ellipsoid `E`. Its Choi state has a maximally
mixed reference marginal and steering ellipsoid `E`, and the channel
is entanglement-breaking iff its Choi state is separable
(Horodecki–Shor–Ruskai [5], via Jevtic et al. [6]). The quantum
definitions (channel, Choi state, separable) are **not** in Mathlib,
so the bridge is formalized in its geometric form: a channel is
entanglement-breaking iff its image ellipsoid lies in a tetrahedron
inscribed in the Bloch sphere, i.e. iff `EllipsoidNested 3 c T`
holds. Combined with Theorem 9, this is equivalent to the explicit
inequalities (4)–(5) in the principal frame (semi-axes `a₁, a₂, a₃`,
centre coordinates `c₁, c₂, c₃`).

As in `Corollaries.lean`, every result is conditional on Theorem 1
at the ellipsoid in question (`hThm`) and on the Lorentz SVD data
(`hSVD`); the passage from the Lorentz criterion to (4)–(5) is the
Theorem 9 determinant computation, recorded as a `sorry` lemma.
-/

namespace GraceDanielsson

/-! ### The bridge: entanglement-breaking = nested image ellipsoid -/

/-- A qubit channel with Bloch action `x ↦ c + T x` is
entanglement-breaking iff its image ellipsoid lies in a tetrahedron
inscribed in the Bloch sphere. By the paper's §8, this is the
geometric form of Choi-state separability (Horodecki–Shor–Ruskai);
the quantum side (channels, Choi states, separability) is not in
Mathlib, so this geometric statement is taken as the definition. -/
def EntanglementBreaking (c : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  EllipsoidNested 3 c T

/-- Paper §7, inequality (4): `|c|² + a₁² + a₂² + a₃² + 2 a₁ a₂ a₃ ≤ 1`,
in the principal frame. -/
def ineq4 (c a : Fin 3 → ℝ) : Prop :=
  ∑ i, (c i) ^ 2 + ∑ i, (a i) ^ 2 + 2 * a 0 * a 1 * a 2 ≤ 1

/-- Paper §7, inequality (5):
`(1 - |c|² - ∑ aᵢ²)² ≥ 4 (a₁²a₂² + a₂²a₃² + a₃²a₁²) + 4 ∑ aᵢ² cᵢ²
+ 8 a₁ a₂ a₃`, in the principal frame. -/
def ineq5 (c a : Fin 3 → ℝ) : Prop :=
  (1 - ∑ i, (c i) ^ 2 - ∑ i, (a i) ^ 2) ^ 2 ≥
    4 * ((a 0) ^ 2 * (a 1) ^ 2 + (a 1) ^ 2 * (a 2) ^ 2 +
      (a 2) ^ 2 * (a 0) ^ 2) +
    4 * ∑ i, (a i) ^ 2 * (c i) ^ 2 + 8 * a 0 * a 1 * a 2

/-! ### The (5)-half: determinant computation via `A = J Wᵀ J W`

The (5) half of Theorem 9, proved here as a standalone lemma
(`ineq5_iff_lorentzCriterion`): with `sᵢ = σᵢ²`, the product
`(σ₀−σ₁−σ₂−σ₃)(σ₀−σ₁+σ₂+σ₃)(σ₀+σ₁−σ₂+σ₃)(σ₀+σ₁+σ₂−σ₃)`
equals `e₁² − 4e₂ − 8σ₀σ₁σ₂σ₃`, where `e₁, e₂` are the first two
elementary symmetric functions of the `sᵢ`. The charpoly of `A`
identifies `e₁ = tr A`, `e₂ = (tr A)² − tr(A²) over 2`, and
`σ₀σ₁σ₂σ₃ = a₁a₂a₃` from `det A`; the explicit `A` entries then give
`e₁² − 4e₂ − 8a₁a₂a₃` as exactly the LHS−RHS of (5). The three
non-`(σ₀−Σσᵢ)` factors are `≥ 0` since `σ₀ ≥ σᵢ`, and each vanishes
only when the criterion already holds, so (5) is equivalent to the
criterion on its own. (The (4) half needs `M(W) ⪰ 0`, i.e. the spinor
representation of `O⁺(1,3)`, and is not attempted here.) -/

/-- The matrix `A = J Wᵀ J W` for the `n = 3` ellipsoid. -/
noncomputable def AEB (c a : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  lorentzJ 3 * (WE 3 c (Matrix.diagonal a))ᵀ * lorentzJ 3 * WE 3 c (Matrix.diagonal a)

/-- The (i,j) entry of `A` in sum form. -/
theorem AEB_entry (c a : Fin 3 → ℝ) (i j : Fin 4) :
    AEB c a i j
    = (if i = 0 then (1 : ℝ) else -1) *
      ((WE 3 c (Matrix.diagonal a)) 0 i * (WE 3 c (Matrix.diagonal a)) 0 j
       - ∑ l : Fin 3, (WE 3 c (Matrix.diagonal a)) l.succ i *
         (WE 3 c (Matrix.diagonal a)) l.succ j) := by
  have hW : AEB c a
      = lorentzJ 3 * (WE 3 c (Matrix.diagonal a))ᵀ * lorentzJ 3 *
        WE 3 c (Matrix.diagonal a) := rfl
  rw [hW]
  set W := WE 3 c (Matrix.diagonal a) with hWdef
  have h1 : ∀ x y : Fin 4, (lorentzJ 3 * Wᵀ * lorentzJ 3) x y
      = (if x = 0 then (1 : ℝ) else -1) * W y x * (if y = 0 then (1 : ℝ) else -1) := by
    intro x y
    rw [lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [Matrix.mul_apply]
  have hsum : ∑ l : Fin 4, (lorentzJ 3 * Wᵀ * lorentzJ 3) i l * W l j
      = (if i = 0 then (1 : ℝ) else -1) *
        (W 0 i * W 0 j - ∑ l : Fin 3, W l.succ i * W l.succ j) := by
    simp only [h1]
    have hfac : ∀ l : Fin 4,
        (if i = 0 then (1 : ℝ) else -1) * W l i * (if l = 0 then (1 : ℝ) else -1) * W l j
          = (if i = 0 then (1 : ℝ) else -1) *
            ((if l = 0 then (1 : ℝ) else -1) * W l i * W l j) := by
      intro l; ring
    rw [Finset.sum_congr rfl (fun l _ => hfac l), ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.succ_ne_zero, ite_false, ite_true]
    have hneg : ∀ x : Fin 3, (-1 : ℝ) * W x.succ i * W x.succ j
        = -(W x.succ i * W x.succ j) := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => hneg x), Finset.sum_neg_distrib,
      sub_eq_add_neg, one_mul]
  rw [hsum]

/-- Entry (0,0) of `A`. -/
theorem AEB_apply_zero_zero (c a : Fin 3 → ℝ) :
    AEB c a 0 0 = 1 - ∑ i, (c i) ^ 2 := by
  rw [AEB_entry]
  simp only [ite_true, one_mul, WE_apply_zero_zero, WE_apply_succ_zero, pow_two]

/-- Entry (0, j.succ) of `A`. -/
theorem AEB_apply_zero_succ (c a : Fin 3 → ℝ) (j : Fin 3) :
    AEB c a 0 j.succ = -(a j) * c j := by
  rw [AEB_entry]
  simp only [ite_true, one_mul, WE_apply_zero_zero, WE_apply_zero_succ,
    WE_apply_succ_zero, WE_apply_succ_succ, Matrix.diagonal_apply]
  have hsum : ∑ l : Fin 3, c l * (if l = j then a l else 0) = c j * a j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj]
    · simp
  rw [hsum]
  ring

/-- Entry (i.succ, 0) of `A`. -/
theorem AEB_apply_succ_zero (c a : Fin 3 → ℝ) (i : Fin 3) :
    AEB c a i.succ 0 = (a i) * c i := by
  rw [AEB_entry]
  simp only [Fin.succ_ne_zero, ite_false, WE_apply_zero_succ,
    WE_apply_succ_zero, WE_apply_succ_succ, Matrix.diagonal_apply]
  have hsum : ∑ l : Fin 3, (if l = i then a l else 0) * c l = a i * c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      simp [hli]
    · simp
  rw [hsum]
  ring

/-- Entry (i.succ, j.succ) of `A`. -/
theorem AEB_apply_succ_succ (c a : Fin 3 → ℝ) (i j : Fin 3) :
    AEB c a i.succ j.succ = if i = j then (a i) ^ 2 else 0 := by
  rw [AEB_entry]
  simp only [Fin.succ_ne_zero, ite_false, WE_apply_zero_succ,
    WE_apply_succ_succ, Matrix.diagonal_apply]
  have hsum : ∑ l : Fin 3, (if l = i then a l else 0) * (if l = j then a l else 0)
      = if i = j then (a i) ^ 2 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, pow_two]
    · intro l _ hli
      simp [hli]
    · simp
  rw [hsum]
  by_cases hij : i = j <;> simp [hij, pow_two]

/-- The trace of `A`: `e₁ = 1 − |c|² + ∑ aᵢ²`. -/
theorem AEB_trace (c a : Fin 3 → ℝ) :
    Matrix.trace (AEB c a) = 1 - ∑ i, (c i) ^ 2 + ∑ i, (a i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, AEB_apply_zero_zero,
    AEB_apply_succ_succ, ite_true]

/-- Diagonal entry (0,0) of `A²`. -/
theorem AEB_sq_apply_zero_zero (c a : Fin 3 → ℝ) :
    (AEB c a ^ 2) 0 0
      = (1 - ∑ i, (c i) ^ 2) ^ 2 - ∑ i, (a i) ^ 2 * (c i) ^ 2 := by
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_succ, AEB_apply_zero_zero]
  have hsum : ∑ j : Fin 3, AEB c a 0 j.succ * AEB c a j.succ 0
      = -∑ i, (a i) ^ 2 * (c i) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [AEB_apply_zero_succ, AEB_apply_succ_zero]
    ring
  rw [hsum]
  ring

/-- Diagonal entry (i.succ, i.succ) of `A²`. -/
theorem AEB_sq_apply_succ_succ (c a : Fin 3 → ℝ) (i : Fin 3) :
    (AEB c a ^ 2) i.succ i.succ = (a i) ^ 4 - (a i) ^ 2 * (c i) ^ 2 := by
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_succ, AEB_apply_succ_zero,
    AEB_apply_zero_succ]
  have hsum : ∑ j : Fin 3, AEB c a i.succ j.succ * AEB c a j.succ i.succ
      = (a i) ^ 4 := by
    rw [Finset.sum_eq_single i]
    · simp only [AEB_apply_succ_succ, ite_true]
      ring
    · intro j _ hji
      rw [AEB_apply_succ_succ]
      simp [Ne.symm hji]
    · simp
  rw [hsum]
  ring

/-- The trace of `A²`. -/
theorem AEB_trace_sq (c a : Fin 3 → ℝ) :
    Matrix.trace (AEB c a ^ 2)
      = (1 - ∑ i, (c i) ^ 2) ^ 2 + ∑ i, (a i) ^ 4
        - 2 * ∑ i, (a i) ^ 2 * (c i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, AEB_sq_apply_zero_zero,
    AEB_sq_apply_succ_succ]
  rw [Finset.sum_sub_distrib]
  ring

/-- `det W = a₁a₂a₃`: `W` is lower triangular with diagonal `1, a₁, a₂, a₃`. -/
theorem det_WE (c a : Fin 3 → ℝ) :
    (WE 3 c (Matrix.diagonal a)).det = a 0 * a 1 * a 2 := by
  have hsub : (WE 3 c (Matrix.diagonal a)).submatrix Fin.succ Fin.succ
      = Matrix.diagonal a := by
    ext i j
    simp only [Matrix.submatrix_apply, WE_apply_succ_succ, Matrix.diagonal_apply]
  have hvan : ∀ j ∈ Finset.univ, j ≠ 0 →
      (-1 : ℝ) ^ ((j : Fin 4) : ℕ) * (WE 3 c (Matrix.diagonal a)) 0 j *
        ((WE 3 c (Matrix.diagonal a)).submatrix Fin.succ j.succAbove).det = 0 := by
    intro j _ hj
    obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hj
    subst hj'
    rw [WE_apply_zero_succ]
    simp
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0 hvan (by simp)]
  rw [Fin.succAbove_zero, hsub, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- `det J = -1` for `n = 3`. -/
theorem det_lorentzJ3 : (lorentzJ 3).det = -1 := by
  rw [lorentzJ, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-- `det A = (a₁a₂a₃)²`. -/
theorem det_AEB (c a : Fin 3 → ℝ) :
    (AEB c a).det = (a 0 * a 1 * a 2) ^ 2 := by
  show (lorentzJ 3 * (WE 3 c (Matrix.diagonal a))ᵀ * lorentzJ 3 *
      WE 3 c (Matrix.diagonal a)).det = _
  simp only [Matrix.det_mul, Matrix.det_transpose, det_lorentzJ3, det_WE]
  ring

/-- The first elementary symmetric function of the `σᵢ²` is `tr A`. -/
theorem sum_sigma_sq (c a : Fin 3 → ℝ) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    ∑ i : Fin 4, σ i ^ 2 = Matrix.trace (AEB c a) := by
  have hspec := (lorentzSingularValues_spec 3 hSVD).2
  have hspec' : (AEB c a).charpoly
      = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (σ i ^ 2)) := hspec
  have h1 := Matrix.trace_eq_neg_charpoly_coeff
    (Matrix.diagonal (fun i : Fin 4 => σ i ^ 2))
  rw [Matrix.charpoly_diagonal, Matrix.trace_diagonal] at h1
  have h2 := Matrix.trace_eq_neg_charpoly_coeff (AEB c a)
  rw [hspec'] at h2
  linarith

/-- The product of the `σᵢ²` is `det A`. -/
theorem prod_sigma_sq (c a : Fin 3 → ℝ) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    ∏ i : Fin 4, σ i ^ 2 = (AEB c a).det := by
  have hspec := (lorentzSingularValues_spec 3 hSVD).2
  have hspec' : (AEB c a).charpoly
      = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (σ i ^ 2)) := hspec
  have h1 := Matrix.det_eq_sign_charpoly_coeff
    (Matrix.diagonal (fun i : Fin 4 => σ i ^ 2))
  rw [Matrix.det_diagonal, Matrix.charpoly_diagonal] at h1
  have h2 := Matrix.det_eq_sign_charpoly_coeff (AEB c a)
  rw [hspec'] at h2
  simp only [Fintype.card_fin] at h1 h2
  norm_num at h1 h2
  linarith

/-- `σ₀σ₁σ₂σ₃ = a₁a₂a₃` (both sides nonnegative). -/
theorem sigma_prod (c a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    σ 0 * σ 1 * σ 2 * σ 3 = a 0 * a 1 * a 2 := by
  obtain ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩ := hSVD
  have hprod : (σ 0 * σ 1 * σ 2 * σ 3) ^ 2 = (a 0 * a 1 * a 2) ^ 2 := by
    have h := prod_sigma_sq c a σ ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩
    rw [det_AEB, Fin.prod_univ_four] at h
    rw [← h]
    ring
  exact (sq_eq_sq₀
    (mul_nonneg (mul_nonneg (mul_nonneg (hσ 0).1 (hσ 1).1) (hσ 2).1) (hσ 3).1)
    (mul_nonneg (mul_nonneg (ha 0) (ha 1)) (ha 2))).mp hprod

/-- `tr(A²) = ∑ σᵢ⁴`, from the similarity `A * P = P * diag(σ²)`. -/
theorem trace_sq_sigma (c a : Fin 3 → ℝ) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    Matrix.trace (AEB c a ^ 2) = ∑ i : Fin 4, (σ i) ^ 4 := by
  obtain ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩ := hSVD
  have hkey := key_identity hΛ hP hWP
  have hAP : AEB c a * P
      = P * Matrix.diagonal (fun i => σ i ^ 2) := hkey
  have hQP : (lorentzJ 3 * Pᵀ * lorentzJ 3) * P = 1 := lorentz_left_inv 3 hP.1
  have hPQ : P * (lorentzJ 3 * Pᵀ * lorentzJ 3) = 1 := lorentz_right_inv 3 hP.1
  have hA2P : AEB c a ^ 2 * P
      = P * (Matrix.diagonal (fun i => σ i ^ 2)
        * Matrix.diagonal (fun i => σ i ^ 2)) := by
    calc AEB c a ^ 2 * P
        = AEB c a * (AEB c a * P) := by rw [pow_two, Matrix.mul_assoc]
      _ = AEB c a * (P * Matrix.diagonal (fun i => σ i ^ 2)) := by rw [hAP]
      _ = (AEB c a * P) * Matrix.diagonal (fun i => σ i ^ 2) := by
          rw [← Matrix.mul_assoc (AEB c a) P (Matrix.diagonal (fun i => σ i ^ 2))]
      _ = (P * Matrix.diagonal (fun i => σ i ^ 2))
          * Matrix.diagonal (fun i => σ i ^ 2) := by rw [hAP]
      _ = P * (Matrix.diagonal (fun i => σ i ^ 2)
          * Matrix.diagonal (fun i => σ i ^ 2)) := by
          rw [← Matrix.mul_assoc P (Matrix.diagonal (fun i => σ i ^ 2))
            (Matrix.diagonal (fun i => σ i ^ 2))]
  have hA2 : AEB c a ^ 2
      = P * (Matrix.diagonal (fun i => σ i ^ 2)
          * Matrix.diagonal (fun i => σ i ^ 2))
        * (lorentzJ 3 * Pᵀ * lorentzJ 3) := by
    calc AEB c a ^ 2 = AEB c a ^ 2 * 1 := (Matrix.mul_one _).symm
      _ = AEB c a ^ 2 * (P * (lorentzJ 3 * Pᵀ * lorentzJ 3)) := by rw [hPQ]
      _ = (AEB c a ^ 2 * P) * (lorentzJ 3 * Pᵀ * lorentzJ 3) := by
          rw [Matrix.mul_assoc (AEB c a ^ 2) P (lorentzJ 3 * Pᵀ * lorentzJ 3)]
      _ = P * (Matrix.diagonal (fun i => σ i ^ 2)
            * Matrix.diagonal (fun i => σ i ^ 2))
          * (lorentzJ 3 * Pᵀ * lorentzJ 3) := by rw [hA2P]
  calc Matrix.trace (AEB c a ^ 2)
      = Matrix.trace (P * (Matrix.diagonal (fun i => σ i ^ 2)
          * Matrix.diagonal (fun i => σ i ^ 2))
        * (lorentzJ 3 * Pᵀ * lorentzJ 3)) := by rw [hA2]
    _ = Matrix.trace ((lorentzJ 3 * Pᵀ * lorentzJ 3)
          * (P * (Matrix.diagonal (fun i => σ i ^ 2)
            * Matrix.diagonal (fun i => σ i ^ 2)))) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((lorentzJ 3 * Pᵀ * lorentzJ 3) * P)
          * (Matrix.diagonal (fun i => σ i ^ 2)
            * Matrix.diagonal (fun i => σ i ^ 2))) := by
        rw [Matrix.mul_assoc (lorentzJ 3 * Pᵀ * lorentzJ 3) P
          (Matrix.diagonal (fun i => σ i ^ 2) * Matrix.diagonal (fun i => σ i ^ 2))]
    _ = Matrix.trace (Matrix.diagonal (fun i => σ i ^ 2)
          * Matrix.diagonal (fun i => σ i ^ 2)) := by
        rw [hQP, Matrix.one_mul]
    _ = ∑ i : Fin 4, (σ i) ^ 4 := by
        have hDD : Matrix.diagonal (fun i => σ i ^ 2)
            * Matrix.diagonal (fun i => σ i ^ 2)
            = Matrix.diagonal (fun i => (σ i) ^ 4) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          show (σ i ^ 2) * (σ i ^ 2) = (σ i) ^ 4
          ring
        rw [hDD, Matrix.trace_diagonal]

/-- Pure ring identity: the four-factor product in terms of `e₁, e₂`
and the product of the `sᵢ`. -/
theorem prod_four_factors (s : Fin 4 → ℝ) :
    (s 0 - s 1 - s 2 - s 3) * (s 0 - s 1 + s 2 + s 3) * (s 0 + s 1 - s 2 + s 3)
        * (s 0 + s 1 + s 2 - s 3)
      = (∑ i, s i ^ 2) ^ 2
        - 4 * (s 0 ^ 2 * s 1 ^ 2 + s 0 ^ 2 * s 2 ^ 2 + s 0 ^ 2 * s 3 ^ 2
          + s 1 ^ 2 * s 2 ^ 2 + s 1 ^ 2 * s 3 ^ 2 + s 2 ^ 2 * s 3 ^ 2)
        - 8 * (s 0 * s 1 * s 2 * s 3) := by
  simp only [Fin.sum_univ_four]
  ring

/-- Pure ring identity: `2e₂ = e₁² − ∑ sᵢ⁴`. -/
theorem two_mul_pair_sum_sq (s : Fin 4 → ℝ) :
    2 * (s 0 ^ 2 * s 1 ^ 2 + s 0 ^ 2 * s 2 ^ 2 + s 0 ^ 2 * s 3 ^ 2
        + s 1 ^ 2 * s 2 ^ 2 + s 1 ^ 2 * s 3 ^ 2 + s 2 ^ 2 * s 3 ^ 2)
      = (∑ i, s i ^ 2) ^ 2 - ∑ i, s i ^ 4 := by
  simp only [Fin.sum_univ_four]
  ring

/-- **The (5)-half of Theorem 9.** Inequality (5) is equivalent to the
Lorentz criterion `σ₁ + σ₂ + σ₃ ≤ σ₀` on its own: the LHS−RHS of (5)
equals the four-factor product
`(σ₀−σ₁−σ₂−σ₃)(σ₀−σ₁+σ₂+σ₃)(σ₀+σ₁−σ₂+σ₃)(σ₀+σ₁+σ₂−σ₃)`,
whose last three factors are nonnegative (since `σ₀ ≥ σᵢ`) and vanish
only when the criterion already holds. -/
theorem ineq5_iff_lorentzCriterion (c a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    ineq5 c a ↔ lorentzCriterion 3 σ := by
  obtain ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩ := hSVD
  have hσge : ∀ i, 0 ≤ σ i := fun i => (hσ i).1
  have hσle : ∀ i, σ i ≤ σ 0 := fun i => (hσ i).2
  have hSVD' : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ :=
    ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩
  have he1 : (∑ i : Fin 4, σ i ^ 2) = 1 - ∑ i, (c i) ^ 2 + ∑ i, (a i) ^ 2 := by
    rw [sum_sigma_sq c a σ hSVD', AEB_trace]
  have hsum4 : (∑ i : Fin 4, (σ i) ^ 4)
      = (1 - ∑ i, (c i) ^ 2) ^ 2 + ∑ i, (a i) ^ 4
        - 2 * ∑ i, (a i) ^ 2 * (c i) ^ 2 := by
    rw [← trace_sq_sigma c a σ hSVD', AEB_trace_sq]
  have h2e2 : 2 * (σ 0 ^ 2 * σ 1 ^ 2 + σ 0 ^ 2 * σ 2 ^ 2 + σ 0 ^ 2 * σ 3 ^ 2
        + σ 1 ^ 2 * σ 2 ^ 2 + σ 1 ^ 2 * σ 3 ^ 2 + σ 2 ^ 2 * σ 3 ^ 2)
      = (1 - ∑ i, (c i) ^ 2 + ∑ i, (a i) ^ 2) ^ 2
        - ((1 - ∑ i, (c i) ^ 2) ^ 2 + ∑ i, (a i) ^ 4
          - 2 * ∑ i, (a i) ^ 2 * (c i) ^ 2) := by
    rw [← he1, ← hsum4]
    exact two_mul_pair_sum_sq σ
  have hprod : σ 0 * σ 1 * σ 2 * σ 3 = a 0 * a 1 * a 2 :=
    sigma_prod c a ha σ hSVD'
  have hG5 : (1 - ∑ i, (c i) ^ 2 - ∑ i, (a i) ^ 2) ^ 2
      - (4 * ((a 0) ^ 2 * (a 1) ^ 2 + (a 1) ^ 2 * (a 2) ^ 2
          + (a 2) ^ 2 * (a 0) ^ 2)
        + 4 * ∑ i, (a i) ^ 2 * (c i) ^ 2 + 8 * a 0 * a 1 * a 2)
      = (σ 0 - σ 1 - σ 2 - σ 3) * (σ 0 - σ 1 + σ 2 + σ 3)
        * (σ 0 + σ 1 - σ 2 + σ 3) * (σ 0 + σ 1 + σ 2 - σ 3) := by
    rw [prod_four_factors σ, hprod, he1]
    have h4e2 : 4 * (σ 0 ^ 2 * σ 1 ^ 2 + σ 0 ^ 2 * σ 2 ^ 2 + σ 0 ^ 2 * σ 3 ^ 2
          + σ 1 ^ 2 * σ 2 ^ 2 + σ 1 ^ 2 * σ 3 ^ 2 + σ 2 ^ 2 * σ 3 ^ 2)
        = 2 * ((1 - ∑ i, (c i) ^ 2 + ∑ i, (a i) ^ 2) ^ 2
          - ((1 - ∑ i, (c i) ^ 2) ^ 2 + ∑ i, (a i) ^ 4
            - 2 * ∑ i, (a i) ^ 2 * (c i) ^ 2)) := by
      linarith [h2e2]
    rw [h4e2]
    simp only [Fin.sum_univ_three]
    ring
  have hsum3 : ∑ i : Fin 3, σ i.succ = σ 1 + σ 2 + σ 3 := by
    rw [Fin.sum_univ_three]
    have e0 : (0 : Fin 3).succ = 1 := Fin.succ_zero_eq_one
    have e1 : (1 : Fin 3).succ = 2 := Fin.succ_one_eq_two
    have e2 : (2 : Fin 3).succ = 3 := by decide
    rw [e0, e1, e2]
  have hF1 : 0 ≤ σ 0 - σ 1 + σ 2 + σ 3 := by linarith [hσle 1, hσge 2, hσge 3]
  have hF2 : 0 ≤ σ 0 + σ 1 - σ 2 + σ 3 := by linarith [hσle 2, hσge 1, hσge 3]
  have hF3 : 0 ≤ σ 0 + σ 1 + σ 2 - σ 3 := by linarith [hσle 3, hσge 1, hσge 2]
  constructor
  · intro h5
    have hP : 0 ≤ (σ 0 - σ 1 - σ 2 - σ 3) * (σ 0 - σ 1 + σ 2 + σ 3)
        * (σ 0 + σ 1 - σ 2 + σ 3) * (σ 0 + σ 1 + σ 2 - σ 3) := by
      rw [← hG5]
      unfold ineq5 at h5
      linarith
    by_contra hcon
    have hlt : σ 0 < σ 1 + σ 2 + σ 3 := by
      unfold lorentzCriterion at hcon
      rw [hsum3] at hcon
      exact lt_of_not_ge hcon
    have hF1' : 0 < σ 0 - σ 1 + σ 2 + σ 3 := by
      rcases eq_or_lt_of_le hF1 with h | h
      · exfalso
        have hle : σ 1 + σ 2 + σ 3 ≤ σ 0 := by
          linarith [h, hσle 1, hσge 2, hσge 3]
        linarith [hlt, hle]
      · exact h
    have hF2' : 0 < σ 0 + σ 1 - σ 2 + σ 3 := by
      rcases eq_or_lt_of_le hF2 with h | h
      · exfalso
        have hle : σ 1 + σ 2 + σ 3 ≤ σ 0 := by
          linarith [h, hσle 2, hσge 1, hσge 3]
        linarith [hlt, hle]
      · exact h
    have hF3' : 0 < σ 0 + σ 1 + σ 2 - σ 3 := by
      rcases eq_or_lt_of_le hF3 with h | h
      · exfalso
        have hle : σ 1 + σ 2 + σ 3 ≤ σ 0 := by
          linarith [h, hσle 3, hσge 1, hσge 2]
        linarith [hlt, hle]
      · exact h
    have hd : σ 0 - σ 1 - σ 2 - σ 3 < 0 := by linarith [hlt]
    have hneg : (σ 0 - σ 1 - σ 2 - σ 3) * (σ 0 - σ 1 + σ 2 + σ 3)
        * (σ 0 + σ 1 - σ 2 + σ 3) * (σ 0 + σ 1 + σ 2 - σ 3) < 0 := by
      have h1 : (σ 0 - σ 1 - σ 2 - σ 3) * (σ 0 - σ 1 + σ 2 + σ 3) < 0 :=
        mul_neg_of_neg_of_pos hd hF1'
      have h2 : (σ 0 - σ 1 - σ 2 - σ 3) * (σ 0 - σ 1 + σ 2 + σ 3)
          * (σ 0 + σ 1 - σ 2 + σ 3) < 0 := mul_neg_of_neg_of_pos h1 hF2'
      exact mul_neg_of_neg_of_pos h2 hF3'
    linarith [hP, hneg]
  · intro hcrit
    have hle : σ 1 + σ 2 + σ 3 ≤ σ 0 := by
      unfold lorentzCriterion at hcrit
      rw [hsum3] at hcrit
      exact hcrit
    have hP : 0 ≤ (σ 0 - σ 1 - σ 2 - σ 3) * (σ 0 - σ 1 + σ 2 + σ 3)
        * (σ 0 + σ 1 - σ 2 + σ 3) * (σ 0 + σ 1 + σ 2 - σ 3) := by
      have hd : 0 ≤ σ 0 - σ 1 - σ 2 - σ 3 := by linarith [hle]
      exact mul_nonneg (mul_nonneg (mul_nonneg hd hF1) hF2) hF3
    unfold ineq5
    rw [← hG5] at hP
    linarith [hP]

/-- Theorem 9 (`n = 3`, Milne's theorem in matrix form): the Lorentz
criterion `σ₁ + σ₂ + σ₃ ≤ σ₀` is equivalent to the explicit
inequalities (4)–(5). The left-hand side of (5) minus its right-hand
side is `det M₊` in the binding chirality; when `E ⊆ B³` is known,
(5) alone suffices, since each `M±` then has at most one negative
eigenvalue.

TODO: prove from the characteristic polynomial of `M± = M, Mᶠ`
(Theorem 9) and the Lorentz SVD. -/
theorem lorentzCriterion_iff_ineq45 (c a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    lorentzCriterion 3 σ ↔ ineq4 c a ∧ ineq5 c a := by
  sorry

/-- **Corollary 13.** A qubit channel is entanglement-breaking iff
its image ellipsoid satisfies (4)–(5). Equivalently, the image
ellipsoid lies in a tetrahedron inscribed in the Bloch sphere. This
is a geometric form of Ruskai's classification of
entanglement-breaking qubit channels [8]. -/
theorem entanglementBreaking_iff_ineq45 (c a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ)
    (hThm : EllipsoidNested 3 c (Matrix.diagonal a) ↔ lorentzCriterion 3 σ) :
    EntanglementBreaking c (Matrix.diagonal a) ↔ ineq4 c a ∧ ineq5 c a := by
  unfold EntanglementBreaking
  rw [hThm]
  exact lorentzCriterion_iff_ineq45 c a ha σ hSVD

/-! ### Table 1: entanglement-breaking thresholds -/

/-- The image ellipsoid of a diagonal channel depends only on the
absolute values of the diagonal entries: flipping the sign of a
coordinate of `u` flips the sign of the corresponding entry of
`T u` without changing the ellipsoid. Proved 2026-12-09 by the
change of variables `u ↦ (εᵢ uᵢ)` with `εᵢ = sign (λᵢ)`, which is
a bijection of the unit ball (the sign-flip diagonal matrix is an
involution). -/
theorem ellipsoid_diag_abs (lam : Fin 3 → ℝ) :
    EllipsoidNested 3 0 (Matrix.diagonal lam) ↔
      EllipsoidNested 3 0 (Matrix.diagonal (fun i => |lam i|)) := by
  classical
  set ε : Fin 3 → ℝ := fun i => if 0 ≤ lam i then 1 else -1 with hε
  have hε_sq : ∀ i, ε i * ε i = 1 := by
    intro i
    by_cases h : 0 ≤ lam i <;> simp [hε, h]
  have habs : ∀ i, |lam i| = lam i * ε i := by
    intro i
    by_cases h : 0 ≤ lam i
    · simp [hε, h, abs_of_nonneg h]
    · simp [hε, h, abs_of_neg (lt_of_not_ge h)]
  have hmul : ∀ i, |lam i| * ε i = lam i := by
    intro i
    rw [habs i, mul_assoc, hε_sq i, mul_one]
  have hmul' : ∀ i, lam i * ε i = |lam i| := by
    intro i
    rw [habs i]
  have hnorm : ∀ u : Fin 3 → ℝ,
      ∑ i, ((Matrix.diagonal ε *ᵥ u) i) ^ 2 = ∑ i, (u i) ^ 2 := by
    intro u
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (Matrix.diagonal ε *ᵥ u) i = ε i * u i := by
      simp [Matrix.mulVec_diagonal]
    have h2 : (ε i) ^ 2 = 1 := by rw [pow_two]; exact hε_sq i
    rw [h1, mul_pow, h2, one_mul]
  have hvec : ∀ u : Fin 3 → ℝ,
      Matrix.diagonal (fun i => |lam i|) *ᵥ (Matrix.diagonal ε *ᵥ u) =
        Matrix.diagonal lam *ᵥ u := by
    intro u
    funext i
    simp only [Matrix.mulVec_diagonal]
    rw [← mul_assoc, hmul i]
  have hvec' : ∀ u : Fin 3 → ℝ,
      Matrix.diagonal lam *ᵥ (Matrix.diagonal ε *ᵥ u) =
        Matrix.diagonal (fun i => |lam i|) *ᵥ u := by
    intro u
    funext i
    simp only [Matrix.mulVec_diagonal]
    rw [← mul_assoc, hmul' i]
  have hset : Ellipsoid 3 0 (Matrix.diagonal lam) =
      Ellipsoid 3 0 (Matrix.diagonal (fun i => |lam i|)) := by
    ext x
    simp only [Ellipsoid, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Matrix.diagonal ε *ᵥ u, ?_, ?_⟩
      · rw [hnorm u]; exact hu
      · simp only [zero_add, hvec u]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Matrix.diagonal ε *ᵥ u, ?_, ?_⟩
      · rw [hnorm u]; exact hu
      · simp only [zero_add, hvec' u]
  unfold EllipsoidNested
  rw [hset]

/-- Table 1, row 1: the depolarising channel `c = 0`,
`T = (1 - p) I` is entanglement-breaking iff `p ≥ 2 / 3`.
Via the centred case of Corollary 11: the condition is
`3 (1 - p) ≤ 1`. -/
theorem eb_depolarising (p : ℝ) (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : Fin 4 → ℝ)
    (_hSVD : LorentzSVD 3
      (WE 3 0 (Matrix.diagonal (fun _ : Fin 3 => 1 - p))) σ)
    (hThm : EllipsoidNested 3 0 (Matrix.diagonal (fun _ : Fin 3 => 1 - p)) ↔
      lorentzCriterion 3 σ)
    (hσ0 : σ 0 = 1)
    (hsum : ∑ i : Fin 3, σ i.succ =
      ∑ i : Fin 3, (fun _ : Fin 3 => 1 - p) i) :
    EntanglementBreaking 0 ((1 - p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔
      2 / 3 ≤ p := by
  unfold EntanglementBreaking
  rw [Matrix.smul_one_eq_diagonal]
  have hcent := centred_iff 3 (fun _ : Fin 3 => 1 - p)
    (fun _ => by linarith) σ hThm hσ0 hsum
  rw [hcent]
  simp only [Fin.sum_univ_three]
  constructor <;> intro h <;> linarith

/-- Table 1, row 2: a Pauli channel `c = 0`,
`T = diag (λ₁, λ₂, λ₃)` is entanglement-breaking iff
`|λ₁| + |λ₂| + |λ₃| ≤ 1`. Via the centred case of Corollary 11
with semi-axes `|λᵢ|`, after the sign-flip identification
`ellipsoid_diag_abs`. -/
theorem eb_pauli (lam : Fin 3 → ℝ) (σ : Fin 4 → ℝ)
    (_hSVD : LorentzSVD 3
      (WE 3 0 (Matrix.diagonal (fun i => |lam i|))) σ)
    (hThm : EllipsoidNested 3 0 (Matrix.diagonal (fun i => |lam i|)) ↔
      lorentzCriterion 3 σ)
    (hσ0 : σ 0 = 1)
    (hsum : ∑ i : Fin 3, σ i.succ = ∑ i, |lam i|) :
    EntanglementBreaking 0 (Matrix.diagonal lam) ↔
      |lam 0| + |lam 1| + |lam 2| ≤ 1 := by
  unfold EntanglementBreaking
  rw [ellipsoid_diag_abs]
  have hcent := centred_iff 3 (fun i => |lam i|)
    (fun i => abs_nonneg _) σ hThm hσ0 hsum
  rw [hcent]
  simp only [Fin.sum_univ_three]

/-- Table 1, row 3: amplitude damping, `c = γ e₃`,
`T = diag (√(1 - γ), √(1 - γ), 1 - γ)`, is entanglement-breaking
iff `γ = 1`. Via the axial case of Corollary 11 with `k = 2`:
with `s = √(1 - γ)`, the axial condition is
`γ² ≤ (γ - 2 s) (γ + 2 s) = γ² - 4 s²`, which holds iff `s = 0`. -/
theorem eb_amplitude_damping (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 (Function.update (0 : Fin 3 → ℝ) 2 γ)
      (Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ])) σ)
    (hThm : EllipsoidNested 3 (Function.update (0 : Fin 3 → ℝ) 2 γ)
      (Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ]) ↔
        lorentzCriterion 3 σ) :
    EntanglementBreaking (Function.update (0 : Fin 3 → ℝ) 2 γ)
      (Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ]) ↔
        γ = 1 := by
  have ha : ∀ i : Fin 3,
      0 ≤ ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] i := by
    intro i
    fin_cases i
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _
    · exact sub_nonneg.mpr hγ1
  unfold EntanglementBreaking
  have hax := axial_iff 3
    ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] ha 2 γ hγ0 σ hSVD hThm
  rw [hax]
  have hsum_a : ∑ i : Fin 3,
        ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] i
      = 2 * Real.sqrt (1 - γ) + (1 - γ) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have ha2 : ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] (2 : Fin 3)
      = 1 - γ := by
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hsum_a, ha2]
  -- The axial condition factors: `(γ - 2s)(γ + 2s) = γ² - 4s²`.
  have hfactor : (1 - (2 * Real.sqrt (1 - γ) + (1 - γ))) *
        (1 - (1 - γ) + ((2 * Real.sqrt (1 - γ) + (1 - γ)) - (1 - γ)))
      = γ ^ 2 - 4 * (Real.sqrt (1 - γ)) ^ 2 := by ring
  rw [hfactor]
  have hs2 : (Real.sqrt (1 - γ)) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  constructor
  · intro h
    have hle : (Real.sqrt (1 - γ)) ^ 2 ≤ 0 := by linarith
    have h0 : (Real.sqrt (1 - γ)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hs0 : Real.sqrt (1 - γ) = 0 := sq_eq_zero_iff.mp h0
    have hγ : γ = 1 - (Real.sqrt (1 - γ)) ^ 2 := by linarith [hs2]
    rw [hs0] at hγ
    simpa using hγ
  · intro h
    subst h
    simp

/-- The axial condition for amplitude damping followed by
depolarising, with `q = 1 - p` and `s = √(1 - γ)`: the gap factors
as `(1 + q) (1 - (3 - 2 γ) q)` (paper Table 1, last row), so the
condition is `q ≤ 1 / (3 - 2 γ)`. -/
theorem ad_dep_axial_algebra (γ q : ℝ) (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    (q * γ) ^ 2 ≤ (1 - (2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ))) *
        (1 - q * (1 - γ) +
          ((2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ)) - q * (1 - γ)))
      ↔ q ≤ 1 / (3 - 2 * γ) := by
  have hs2 : (Real.sqrt (1 - γ)) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have h32 : (1 : ℝ) + 2 * (Real.sqrt (1 - γ)) ^ 2 = 3 - 2 * γ := by
    linarith [hs2]
  have hpos1 : (0 : ℝ) < 1 + q := by linarith
  have hpos2 : (0 : ℝ) < 3 - 2 * γ := by linarith
  have hid : (1 - (2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ))) *
        (1 - q * (1 - γ) +
          ((2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ)) - q * (1 - γ)))
        - (q * γ) ^ 2
      = (1 + q) * (1 - (1 + 2 * (Real.sqrt (1 - γ)) ^ 2) * q)
        + 2 * q * (1 - q) * ((Real.sqrt (1 - γ)) ^ 2 - (1 - γ)) := by ring
  have hcorr : 2 * q * (1 - q) * ((Real.sqrt (1 - γ)) ^ 2 - (1 - γ)) = 0 := by
    rw [hs2]; ring
  have hexp : (1 - (2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ))) *
        (1 - q * (1 - γ) +
          ((2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ)) - q * (1 - γ)))
      = (q * γ) ^ 2 + (1 + q) * (1 - (3 - 2 * γ) * q) := by
    rw [hcorr] at hid
    rw [h32] at hid
    linarith [hid]
  constructor
  · intro h
    have hge : (0 : ℝ) ≤ (1 + q) * (1 - (3 - 2 * γ) * q) := by
      linarith [hexp, h]
    have h1 : (0 : ℝ) ≤ 1 - (3 - 2 * γ) * q := by
      by_contra hc
      have hc' : 1 - (3 - 2 * γ) * q < 0 := lt_of_not_ge hc
      have hneg : (1 + q) * (1 - (3 - 2 * γ) * q) < 0 :=
        mul_neg_of_pos_of_neg hpos1 hc'
      linarith
    rw [le_div_iff₀ hpos2]
    linarith [h1]
  · intro h
    rw [le_div_iff₀ hpos2] at h
    have hge : (0 : ℝ) ≤ (1 + q) * (1 - (3 - 2 * γ) * q) :=
      mul_nonneg (by linarith) (by linarith [h])
    linarith [hexp, hge]

/-- Table 1, row 4: amplitude damping followed by depolarising
(`(1 - p)` times the amplitude-damping ellipsoid) is
entanglement-breaking iff `p ≥ 2 (1 - γ) / (3 - 2 γ)`. Via the axial
case of Corollary 11 with `k = 2` and the factorisation above. -/
theorem eb_ad_depolarising (γ p : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3
      (WE 3 (Function.update (0 : Fin 3 → ℝ) 2 ((1 - p) * γ))
        (Matrix.diagonal ![(1 - p) * Real.sqrt (1 - γ),
          (1 - p) * Real.sqrt (1 - γ), (1 - p) * (1 - γ)])) σ)
    (hThm : EllipsoidNested 3
      (Function.update (0 : Fin 3 → ℝ) 2 ((1 - p) * γ))
        (Matrix.diagonal ![(1 - p) * Real.sqrt (1 - γ),
          (1 - p) * Real.sqrt (1 - γ), (1 - p) * (1 - γ)]) ↔
        lorentzCriterion 3 σ) :
    EntanglementBreaking (Function.update (0 : Fin 3 → ℝ) 2 ((1 - p) * γ))
      (Matrix.diagonal ![(1 - p) * Real.sqrt (1 - γ),
        (1 - p) * Real.sqrt (1 - γ), (1 - p) * (1 - γ)]) ↔
        2 * (1 - γ) / (3 - 2 * γ) ≤ p := by
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hq1 : (1 : ℝ) - p ≤ 1 := by linarith
  have hpos2 : (0 : ℝ) < 3 - 2 * γ := by linarith
  have ha : ∀ i : Fin 3,
      0 ≤ ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
        (1 - p) * (1 - γ)] i := by
    intro i
    fin_cases i
    · exact mul_nonneg hq0 (Real.sqrt_nonneg _)
    · exact mul_nonneg hq0 (Real.sqrt_nonneg _)
    · exact mul_nonneg hq0 (sub_nonneg.mpr hγ1)
  unfold EntanglementBreaking
  have hax := axial_iff 3
    ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
      (1 - p) * (1 - γ)] ha 2 ((1 - p) * γ) (mul_nonneg hq0 hγ0)
    σ hSVD hThm
  rw [hax]
  have hsum_a : ∑ i : Fin 3,
        ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
          (1 - p) * (1 - γ)] i
      = 2 * ((1 - p) * Real.sqrt (1 - γ)) + (1 - p) * (1 - γ) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have ha2 : ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
        (1 - p) * (1 - γ)] (2 : Fin 3) = (1 - p) * (1 - γ) := by
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hsum_a, ha2]
  have halg := ad_dep_axial_algebra γ (1 - p) hγ0 hγ1 hq0 hq1
  have hfin : ((1 : ℝ) - p ≤ 1 / (3 - 2 * γ)) ↔
      2 * (1 - γ) / (3 - 2 * γ) ≤ p := by
    rw [le_div_iff₀ hpos2, div_le_iff₀ hpos2]
    constructor <;> intro h <;> linarith
  exact halg.trans hfin

end GraceDanielsson
