import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Nat.Notation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import LeanFormalization.SchanuelZauner.RoyEquivalences

/-!
# The Dasgupta–Kakde Matrix Coefficient Conjecture (MCC)

COMPILES — Wave 19 (2026-12-10): 0 sorries, all theorems proved
(includes `roy_linear_algebra_lemma` and `src_implies_mcc` (Thm 2.1,
SRC ⟹ MCC) genuinely — see their doc comments). Imports Mathlib (snapshot
authorised 2026-12-06; see `~/workspace/lean-formalization/STATUS.md`).

Source (taken as given; the primary literature was NOT re-read for this file):
`~/workspace/transcendence/analysis-roy-matrix.md` (2026-11-13), §§1, 5.
Backlog: `~/workspace/lean-formalization/BACKLOG.md` §1F, rank 98 (column (b)).

## Contents

* `MCC n` / `MatrixCoefficientConjecture` (Conj. 1.2): a singular `n × n`
  matrix of logarithms has a vanishing rational matrix coefficient.
* `PadicMCC`: the `p`-adic version, with the `p`-adic logarithm space `ℒ_p`
  taken as an explicit hypothesis variable over an abstract field `K`
  (no `p`-adic machinery is built here).
* Thm 2.2 (Roy's linear-algebra lemma), Thm 2.1 (SRC ⟹ MCC),
  `MCC 2 ⟺ FourExponentials`, Thm 3.1 (`p`-adic MCC ⟹ Leopoldt),
  Thm 3.2 (`p`-adic MCC ⟹ Gross–Kuz'min), and the trivial `n = 1` case.

## Caveats carried over from the note (recorded, not re-verified)

* MCC is OPEN: no unconditional case beyond the trivial `n = 1` is proved.
  In particular `MCC₂` (Four Exponentials) is not proved, and no case
  `n ≥ 2` is proved.
* The converse (MCC ⟹ SRC) is not proved and not claimed. MCC is a strict
  weakening in the direction proved; whether it is strictly weaker as a
  statement is unknown.
* The proposed strategy's construction step `(w) ⟹ (m)` — producing a
  polynomial of BK-degree `< Nⁿ` vanishing on `X(nN)` from a rank
  deficiency of 1 — is explicitly unknown in Dasgupta–Kakde 2024
  ("we do not know how to prove this statement"); only `(m) ⟹ (o)`
  (Thm 6.1) is proved. That step is NOT attempted here.
* The naive generalisation of Four Exponentials to arbitrary `n` is FALSE:
  the skew-symmetric `3 × 3` matrix with determinant `0` identically gives
  a singular matrix of logarithms with ℚ-independent rows and columns.
  MCC is designed to hold in that example (one zero coefficient, not a
  zero block).
* The `n = 2` equivalence is asserted in the paper ("it is easily seen to
  be equivalent"); the argument here follows the note §5.1.
* For Thms 3.1/3.2, the class-field / Iwasawa machinery (regulator matrices,
  isotypic decomposition by the regular representation, Frobenius group
  determinant, Minkowski unit) is NOT built. It enters as explicit
  hypotheses (the isotypic-compression predicate, the Frobenius determinant
  step, and the Minkowski-unit input). The first missing lemma is the
  isotypic compression + Minkowski unit input (see the comments at
  `padic_mcc_implies_leopoldt` / `padic_mcc_implies_gross_kuzmin`).

## Status

This file has 0 sorries (SRC restatement, 2026-12-10): `roy_linear_algebra_lemma`
(Thm 2.2) and `src_implies_mcc` (Thm 2.1, SRC ⟹ MCC) are proved genuinely;
`matchingStructuralRankConjecture_false` records that the OLD matching-form
SRC is false. `mcc_one`, the easy direction of the `n = 2` equivalence, and
the Leopoldt / Gross–Kuz'min implications (given the packaged hypotheses)
are proved; the remaining open statements (MCC itself, the `p`-adic
implications' packaged hypotheses) are statements, not sorries.
-/

/-- Conjecture 1.2 (Matrix Coefficient Conjecture, MCC; Dasgupta–Kakde 2024,
first stated in Dasgupta 2023, §6, Conj. 6.1), at size `n`: if `M ∈ Mₙ(ℒ)`
is singular, then there are nonzero rational vectors `w, v` with
`wᵀ M v = 0`. Clearing denominators, `w, v` may be taken in `ℤⁿ`. -/
-- OPEN: no unconditional case beyond the trivial `n = 1` is proved.
def MCC (n : ℕ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ,
    (∀ i j, M i j ∈ logAlgebraic) →
    M.det = 0 →
    ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧
      ∑ i, ∑ j, (w i : ℂ) * M i j * (v j : ℂ) = 0

/-- The Matrix Coefficient Conjecture (all `n`). -/
-- OPEN: see `MCC`.
def MatrixCoefficientConjecture : Prop := ∀ n, MCC n

/-- The `p`-adic Matrix Coefficient Conjecture, for an abstract field `K`
standing in for `ℂ_p` and `Lp` standing in for `ℒ_p = {log_p(x)}`, the
`p`-adic logarithm space. `Lp` is an explicit hypothesis variable; no
`p`-adic logarithm, `p`-adic field, or Iwasawa machinery is built here. -/
-- OPEN: parallel to the complex case, not easier; of interest for Leopoldt
-- and Gross–Kuz'min (Thms 3.1/3.2 below).
def PadicMCC (K : Type*) [Field K] [CharZero K] (Lp : Submodule ℚ K) : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K),
    (∀ i j, M i j ∈ Lp) →
    M.det = 0 →
    ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧
      ∑ i, ∑ j, (w i : K) * M i j * (v j : K) = 0

/-- Schur-complement determinant formula for a general 2×2 block matrix
with invertible top-left block, in `IsUnit` form with the nonsingular
inverse `A⁻¹` (Mathlib's `Matrix.det_fromBlocks₁₁` is stated with an
`Invertible A` instance and `⅟A`). Infrastructure toward
`roy_linear_algebra_lemma`: it is the determinant identity behind the
"complementary block is singular" step of Roy's argument. -/
theorem det_fromBlocks_schur
    {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsUnit A) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  letI : Invertible A := hA.invertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Schur-complement invertibility criterion for a general 2×2 block matrix
with invertible top-left block, in `IsUnit` form (cf. Mathlib's
`Matrix.isUnit_fromBlocks_iff_of_invertible₁₁`): the block matrix is a unit
iff its Schur complement `D - C * A⁻¹ * B` is. Infrastructure toward
`roy_linear_algebra_lemma`. -/
theorem isUnit_fromBlocks_iff_schur
    {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsUnit A) :
    IsUnit (Matrix.fromBlocks A B C D) ↔ IsUnit (D - C * A⁻¹ * B) := by
  letI : Invertible A := hA.invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Piece (c) of Roy's linear-algebra lemma (Thm 2.2): the Schur-complement /
characteristic-polynomial step. If `A₁₁` is an invertible `r × r` block and
every `A₁₁ + t • B₁₁ / t • B₁₂ / t • B₂₁ / t • B₂₂` block matrix is singular
(as `t` ranges over the infinite field `F`), then the complementary block
`B₂₂` is singular. The proof lifts to the polynomial ring `F[X]`: the
determinant `det (A + X • B)` is a polynomial vanishing at every `t : F`,
hence zero; the adjugate identity
`det M * det P ^ (r - 1) * det P ^ s = det T * det P ^ r` (with `T` the
Schur-complement polynomial `det P • S - R' * adj P * Q`) then forces
`det S₁ = 0` for `S₁ = det P • B₂₂ - X • (B₂₁ * adj P * B₁₂)`, and
evaluating at `X = 0` gives `det A₁₁ ^ s * det B₂₂ = 0`. -/
theorem block_complementary_singular_of_det_vanish
    {F : Type*} [Field F] [Infinite F] {r s : ℕ}
    {A₁₁ : Matrix (Fin r) (Fin r) F} {B₁₁ : Matrix (Fin r) (Fin r) F}
    {B₁₂ : Matrix (Fin r) (Fin s) F} {B₂₁ : Matrix (Fin s) (Fin r) F}
    {B₂₂ : Matrix (Fin s) (Fin s) F}
    (hA : A₁₁.det ≠ 0)
    (h : ∀ t : F, (Matrix.fromBlocks (A₁₁ + t • B₁₁) (t • B₁₂) (t • B₂₁) (t • B₂₂)).det = 0) :
    B₂₂.det = 0 := by
  classical
  -- The polynomial blocks over `Polynomial F`: `M = A + X • B` in block form.
  set P : Matrix (Fin r) (Fin r) (Polynomial F) :=
    A₁₁.map Polynomial.C + (Polynomial.X : Polynomial F) • B₁₁.map Polynomial.C with hPdef
  set Q : Matrix (Fin r) (Fin s) (Polynomial F) :=
    (Polynomial.X : Polynomial F) • B₁₂.map Polynomial.C with hQdef
  set R' : Matrix (Fin s) (Fin r) (Polynomial F) :=
    (Polynomial.X : Polynomial F) • B₂₁.map Polynomial.C with hR'def
  set S : Matrix (Fin s) (Fin s) (Polynomial F) :=
    (Polynomial.X : Polynomial F) • B₂₂.map Polynomial.C with hSdef
  set M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) (Polynomial F) :=
    Matrix.fromBlocks P Q R' S with hMdef
  -- Evaluation at `t` recovers the hypothesis.
  have heval : ∀ t : F, M.map (Polynomial.evalRingHom t) =
      Matrix.fromBlocks (A₁₁ + t • B₁₁) (t • B₁₂) (t • B₂₁) (t • B₂₂) := by
    intro t
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [hMdef, hPdef]; exact mul_comm _ _
      | inr j => simp [hMdef, hQdef]; exact mul_comm _ _
    | inr i =>
      cases j with
      | inl j => simp [hMdef, hR'def]; exact mul_comm _ _
      | inr j => simp [hMdef, hSdef]; exact mul_comm _ _
  -- Hence `det M` vanishes at every `t : F`, so it is the zero polynomial.
  have hdetM : M.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hroot : ∀ t : F, Polynomial.IsRoot M.det t := by
      intro t
      rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, heval, h t]
    have hset : {x | Polynomial.IsRoot M.det x} = Set.univ := Set.eq_univ_of_forall hroot
    rw [hset]
    exact Set.infinite_univ
  -- The Schur-complement polynomial and the block-elimination matrix.
  set T : Matrix (Fin s) (Fin s) (Polynomial F) :=
    P.det • S - R' * P.adjugate * Q with hTdef
  set L : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) (Polynomial F) :=
    Matrix.fromBlocks P.adjugate 0 (-R' * P.adjugate) (P.det • 1) with hLdef
  have hLM : L * M = Matrix.fromBlocks (P.det • (1 : Matrix (Fin r) (Fin r) (Polynomial F)))
      (P.adjugate * Q) 0 T := by
    rw [hLdef, hMdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.zero_mul, add_zero, Matrix.adjugate_mul]
    · rw [Matrix.zero_mul, add_zero]
    · have e1 : (-R' * P.adjugate) * P = -(P.det • R') := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul,
          Matrix.mul_smul, Matrix.mul_one]
      have e2 : (P.det • (1 : Matrix (Fin s) (Fin s) (Polynomial F))) * R' = P.det • R' := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [e1, e2, neg_add_cancel]
    · rw [hTdef]
      have e1 : (-R' * P.adjugate) * Q = -(R' * P.adjugate * Q) := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
      have e2 : (P.det • (1 : Matrix (Fin s) (Fin s) (Polynomial F))) * S = P.det • S := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [e1, e2, sub_eq_add_neg]
      exact add_comm _ _
  have hdetL : L.det = P.det ^ (r - 1) * P.det ^ s := by
    rw [hLdef, Matrix.det_fromBlocks_zero₁₂, Matrix.det_adjugate, Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin, Fintype.card_fin]
  have hdetLM : (L * M).det = P.det ^ r * T.det := by
    rw [hLM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
  have key : P.det ^ (r - 1) * P.det ^ s * M.det = P.det ^ r * T.det := by
    have h1 : L.det * M.det = (L * M).det := (Matrix.det_mul L M).symm
    rw [hdetL, hdetLM] at h1
    exact h1
  -- Factor `X` out of `T`: `T = X • S₁`.
  set S₁ : Matrix (Fin s) (Fin s) (Polynomial F) := P.det • B₂₂.map Polynomial.C -
    (Polynomial.X : Polynomial F) • (B₂₁.map Polynomial.C * P.adjugate * B₁₂.map Polynomial.C) with hS₁def
  have hT : T = (Polynomial.X : Polynomial F) • S₁ := by
    simp only [hTdef, hS₁def, hQdef, hR'def, hSdef, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_sub, mul_comm P.det Polynomial.X]
  have hdetT : T.det = (Polynomial.X : Polynomial F) ^ s * S₁.det := by
    rw [hT, Matrix.det_smul, Fintype.card_fin]
  -- `P.det` is a nonzero polynomial: its value at `0` is `det A₁₁ ≠ 0`.
  have hPm : P.map (Polynomial.evalRingHom 0) = A₁₁ := by
    ext i j
    simp [hPdef]
  have hP0 : P.det.eval 0 = A₁₁.det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hPm]
  have hPne : P.det ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.eval_zero] at hP0
    exact hA hP0.symm
  -- From `key` and `det M = 0`, get `det S₁ = 0`.
  have hdetS₁ : S₁.det = 0 := by
    rw [hdetM, mul_zero, hdetT] at key
    have h1 : P.det ^ r ≠ 0 := pow_ne_zero _ hPne
    have h2 : (Polynomial.X : Polynomial F) ^ s ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have h3 : P.det ^ r * (Polynomial.X ^ s * S₁.det) = 0 := key.symm
    rw [mul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact absurd h3 h1
    · rw [mul_eq_zero] at h3
      rcases h3 with h3 | h3
      · exact absurd h3 h2
      · exact h3
  -- Evaluate `det S₁` at `0`: it is `det A₁₁ ^ s * det B₂₂`.
  have hS₁0 : S₁.map (Polynomial.evalRingHom 0) = A₁₁.det • B₂₂ := by
    ext i j
    simp [hS₁def, hP0]
  have hfinal : A₁₁.det ^ s * B₂₂.det = 0 := by
    have hev : S₁.det.eval 0 = 0 := by
      rw [hdetS₁]
      simp
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hS₁0,
      Matrix.det_smul, Fintype.card_fin] at hev
    exact hev
  have hAs : A₁₁.det ^ s ≠ 0 := pow_ne_zero _ hA
  rw [mul_eq_zero] at hfinal
  rcases hfinal with hfin | hfin
  · exact absurd hfin hAs
  · exact hfin

universe uF uV

section RoyHelpers

variable {F : Type uF} [Field F] [Infinite F]

/-- `toMatrix` is additive in the linear map. -/
theorem toMatrix_add' {F : Type*} [Field F]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module F M₁] [Module F M₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι F M₁) (b₂ : Module.Basis κ F M₂) (f g : M₁ →ₗ[F] M₂) :
    LinearMap.toMatrix b₁ b₂ (f + g) = LinearMap.toMatrix b₁ b₂ f + LinearMap.toMatrix b₁ b₂ g := by
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- `toMatrix` is homogeneous in the linear map. -/
theorem toMatrix_smul' {F : Type*} [Field F]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module F M₁] [Module F M₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι F M₁) (b₂ : Module.Basis κ F M₂) (t : F) (f : M₁ →ₗ[F] M₂) :
    LinearMap.toMatrix b₁ b₂ (t • f) = t • LinearMap.toMatrix b₁ b₂ f := by
  ext i j
  simp [LinearMap.toMatrix_apply]

omit [Infinite F] in
/-- Determinant of a matrix of an endomorphism with respect to two (possibly
different) bases vanishes when the endomorphism is not a unit. -/
theorem det_toMatrix_of_not_isUnit {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι F V) (f : Module.End F V) (hf : ¬ IsUnit f) :
    (LinearMap.toMatrix b₁ b₂ f).det = 0 := by
  classical
  set P : Module.End F V := Matrix.toLin b₂ b₁ (1 : Matrix ι ι F) with hP
  have hPmat : LinearMap.toMatrix b₂ b₁ P = 1 := LinearMap.toMatrix_toLin b₂ b₁ 1
  have hdetf : LinearMap.det f = 0 := by
    by_contra hne
    exact hf ((LinearMap.isUnit_iff_isUnit_det f).mpr (isUnit_iff_ne_zero.mpr hne))
  have hcomp : LinearMap.toMatrix b₁ b₁ (P ∘ₗ f) = LinearMap.toMatrix b₁ b₂ f := by
    rw [LinearMap.toMatrix_comp b₁ b₂ b₁ P f, hPmat, Matrix.one_mul]
  have hdet : (LinearMap.toMatrix b₁ b₁ (P ∘ₗ f)).det = 0 := by
    rw [LinearMap.det_toMatrix, LinearMap.det_comp, hdetf, mul_zero]
  rw [hcomp] at hdet
  exact hdet

/-- `toMatrix` of the zero map is zero. -/
theorem toMatrix_zero' {F : Type*} [Field F]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module F M₁] [Module F M₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι F M₁) (b₂ : Module.Basis κ F M₂) :
    LinearMap.toMatrix b₁ b₂ (0 : M₁ →ₗ[F] M₂) = 0 := by
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- One induction step of Roy's lemma: given a nonzero `A0 ∈ E`, the
complementary-block argument (piece (c)) produces a subspace `E₂` of
`End (ker A0)` of singular maps, and the induction hypothesis on
`ker A0` lifts to the required pair for `V`. -/
theorem roy_step {V : Type uV} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (E : Submodule F (Module.End F V))
    (hE : ∀ A ∈ E, ¬ IsUnit A)
    (A0 : Module.End F V) (hA0E : A0 ∈ E) (hA0 : A0 ≠ 0)
    (ih : ∀ {V' : Type uV} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'],
      Module.finrank F V' < Module.finrank F V →
      ∀ (E' : Submodule F (Module.End F V')), (∀ A ∈ E', ¬ IsUnit A) →
      ∃ v : V', ∃ w : Module.Dual F V', v ≠ 0 ∧ w ≠ 0 ∧ ∀ A ∈ E', w (A v) = 0) :
    ∃ v : V, ∃ w : Module.Dual F V, v ≠ 0 ∧ w ≠ 0 ∧ ∀ A ∈ E, w (A v) = 0 := by
  classical
  -- The kernel / range and their dimensions.
  set K : Submodule F V := LinearMap.ker A0 with hKdef
  set W : Submodule F V := LinearMap.range A0 with hWdef
  set s : ℕ := Module.finrank F K with hsdef
  set r : ℕ := Module.finrank F (V ⧸ K) with hrdef
  have hrn : Module.finrank F W + Module.finrank F K = Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker A0
  have hqn : Module.finrank F (V ⧸ K) + Module.finrank F K = Module.finrank F V :=
    Submodule.finrank_quotient_add_finrank K
  have hrW : Module.finrank F W = r := by omega
  have hqW : Module.finrank F (V ⧸ W) = s := by
    have h2 := Submodule.finrank_quotient_add_finrank W
    omega
  -- Bases.
  set bK : Module.Basis (Fin s) F K := Module.finBasis F K with hbKdef
  set bQK : Module.Basis (Fin r) F (V ⧸ K) := Module.finBasis F (V ⧸ K) with hbQKdef
  set bW : Module.Basis (Fin r) F W := Module.finBasisOfFinrankEq F W hrW with hbWdef
  set bQW : Module.Basis (Fin s) F (V ⧸ W) := Module.finBasisOfFinrankEq F (V ⧸ W) hqW with hbQWdef
  -- Domain basis (quotient block first, kernel block second) and codomain basis.
  set bd : Module.Basis (Fin r ⊕ Fin s) F V :=
    (Module.Basis.sumQuot bK bQK).reindex (Equiv.sumComm (Fin s) (Fin r)) with hbddef
  set bc : Module.Basis (Fin r ⊕ Fin s) F V := Module.Basis.sumQuot bW bQW with hbcdef
  -- The section of `mkQ K` and the projection onto `W`.
  set ℓK : (V ⧸ K) →ₗ[F] V := bQK.constr F (fun i => bd (Sum.inl i)) with hℓKdef
  set pW : V →ₗ[F] W := bc.constr F (fun ij => match ij with
    | Sum.inl i => bW i | Sum.inr _ => 0) with hpWdef
  -- (B1) values of `bd`.
  have bd_inl : ∀ i : Fin r, bd (Sum.inl i) = (Module.Basis.sumQuot bK bQK) (Sum.inr i) := by
    intro i
    simp [hbddef, Module.Basis.reindex_apply]
  have bd_inr : ∀ j : Fin s, bd (Sum.inr j) = (bK j : V) := by
    intro j
    simp [hbddef, Module.Basis.reindex_apply, Module.Basis.sumQuot_inl]
  -- (B3) `ℓK` is a section of `mkQ K`.
  have hcompℓ : K.mkQ ∘ₗ ℓK = LinearMap.id := by
    apply bQK.ext
    intro i
    simp only [hℓKdef, Module.Basis.constr_basis, LinearMap.comp_apply, LinearMap.id_apply]
    rw [bd_inl, Submodule.mkQ_apply, Module.Basis.sumQuot_inr]
  have mkQ_ℓK : ∀ q : V ⧸ K, K.mkQ (ℓK q) = q := fun q => by
    have h := LinearMap.congr_fun hcompℓ q
    simpa using h
  -- (B45) computation of `pW`.
  have hpW_apply : ∀ x : V, pW x = ∑ k : Fin r, bc.repr x (Sum.inl k) • bW k := by
    intro x
    have h1 : pW x = ∑ ij : Fin r ⊕ Fin s,
        bc.repr x ij • (fun ij => match ij with
          | Sum.inl i => (bW i : ↥W) | Sum.inr _ => 0) ij := by
      simp only [hpWdef, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply]
    rw [h1, Fintype.sum_sum_type]
    simp
  -- (B4) `pW` is the identity on `W`.
  have hpW_of_mem : ∀ w : ↥W, pW (w : V) = w := by
    intro w
    rw [hpW_apply]
    have hrepr : ∀ k : Fin r, bc.repr (w : V) (Sum.inl k) = bW.repr w k := by
      intro k
      rw [hbcdef]
      exact Module.Basis.sumQuot_repr_inl_of_mem bW bQW (w : V) w.2 k
    simp_rw [hrepr]
    exact bW.sum_repr w
  -- (B5) first-block coordinates are `bW`-coordinates of `pW x`.
  have hrepr_inl : ∀ x : V, ∀ i : Fin r,
      bc.repr x (Sum.inl i) = bW.repr (pW x) i := by
    intro x i
    rw [hpW_apply x, map_sum]
    simp only [map_smul, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  -- (B6) second-block coordinates are `bQW`-coordinates of `mkQ W x`.
  have hrepr_inr : ∀ x : V, ∀ j : Fin s,
      bc.repr x (Sum.inr j) = bQW.repr (W.mkQ x) j := by
    intro x j
    rw [hbcdef]
    exact Module.Basis.sumQuot_repr_inr bW bQW x j
  -- The block form of an arbitrary endomorphism.
  have block_form : ∀ f : Module.End F V,
      LinearMap.toMatrix bd bc f =
        Matrix.fromBlocks
          (LinearMap.toMatrix bQK bW (pW ∘ₗ f ∘ₗ ℓK))
          (LinearMap.toMatrix bK bW (pW ∘ₗ f ∘ₗ K.subtype))
          (LinearMap.toMatrix bQK bQW (W.mkQ ∘ₗ f ∘ₗ ℓK))
          (LinearMap.toMatrix bK bQW (W.mkQ ∘ₗ f ∘ₗ K.subtype)) := by
    intro f
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, LinearMap.comp_apply,
          hℓKdef, Module.Basis.constr_basis, hrepr_inl]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, LinearMap.comp_apply,
          hrepr_inl, bd_inr, Submodule.coe_subtype]
    | inr i =>
      cases j with
      | inl j =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, LinearMap.comp_apply,
          hℓKdef, Module.Basis.constr_basis, hrepr_inr]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, LinearMap.comp_apply,
          hrepr_inr, bd_inr, Submodule.coe_subtype]
  -- (C1) The top-left block map of `A0` is the first-isomorphism map.
  have hA11map : pW ∘ₗ A0 ∘ₗ ℓK = (LinearMap.quotKerEquivRange A0).toLinearMap := by
    apply bQK.ext
    intro i
    apply Subtype.ext
    have hL : ((pW ∘ₗ A0 ∘ₗ ℓK) (bQK i) : V) = A0 (ℓK (bQK i)) := by
      have h1 := hpW_of_mem
        ⟨A0 (ℓK (bQK i)), LinearMap.mem_range_self A0 (ℓK (bQK i))⟩
      exact congrArg Subtype.val h1
    have hR : (((LinearMap.quotKerEquivRange A0).toLinearMap (bQK i)) : V) =
        A0 (ℓK (bQK i)) := by
      conv_lhs => rw [← mkQ_ℓK (bQK i), Submodule.mkQ_apply]
      exact LinearMap.quotKerEquivRange_apply_mk A0 (ℓK (bQK i))
    rw [hL, hR]
  -- (C2) The top-left block matrix of `A0` has nonzero determinant.
  have hA11det : (LinearMap.toMatrix bQK bW (pW ∘ₗ A0 ∘ₗ ℓK)).det ≠ 0 := by
    rw [hA11map]
    set E := LinearMap.quotKerEquivRange A0 with hEdef
    have hprod : (LinearMap.toMatrix bQK bW E.toLinearMap) *
        (LinearMap.toMatrix bW bQK E.symm.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix_comp bW bQK bW E.toLinearMap E.symm.toLinearMap]
      have hcomp : E.toLinearMap ∘ₗ E.symm.toLinearMap = LinearMap.id := by
        ext x
        simp
      rw [hcomp, LinearMap.toMatrix_id]
    have hprod2 : (LinearMap.toMatrix bW bQK E.symm.toLinearMap) *
        (LinearMap.toMatrix bQK bW E.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix_comp bQK bW bQK E.symm.toLinearMap E.toLinearMap]
      have hcomp2 : E.symm.toLinearMap ∘ₗ E.toLinearMap = LinearMap.id := by
        ext x
        simp
      rw [hcomp2, LinearMap.toMatrix_id]
    have hunit : IsUnit (LinearMap.toMatrix bQK bW E.toLinearMap) :=
      ⟨⟨LinearMap.toMatrix bQK bW E.toLinearMap,
        LinearMap.toMatrix bW bQK E.symm.toLinearMap, hprod, hprod2⟩, rfl⟩
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  -- (C3) The other blocks of `A0` vanish.
  have hB12A0 : pW ∘ₗ A0 ∘ₗ K.subtype = 0 := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have hz : A0 (x : V) = 0 := LinearMap.mem_ker.mp x.2
    show (pW (A0 (x : V)) : V) = ((0 : ↥W) : V)
    rw [hz, map_zero]
  have hB21A0 : W.mkQ ∘ₗ A0 ∘ₗ ℓK = 0 := by
    apply LinearMap.ext
    intro q
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (LinearMap.mem_range_self A0 (ℓK q))
  have hB22A0 : W.mkQ ∘ₗ A0 ∘ₗ K.subtype = 0 := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    show Submodule.Quotient.mk (A0 (x : V)) = 0
    rw [LinearMap.mem_ker.mp x.2]
    exact Submodule.Quotient.mk_zero W
  have hA0mat : LinearMap.toMatrix bd bc A0 =
      Matrix.fromBlocks (LinearMap.toMatrix bQK bW (pW ∘ₗ A0 ∘ₗ ℓK)) 0 0 0 := by
    rw [block_form A0, hB12A0, hB21A0, hB22A0, toMatrix_zero' bK bW, toMatrix_zero' bQK bQW,
      toMatrix_zero' bK bQW]
  -- (D1) The determinant condition for `A0 + t • B`, in block form.
  have hdetB : ∀ B ∈ E, ∀ t : F,
      (Matrix.fromBlocks
        (LinearMap.toMatrix bQK bW (pW ∘ₗ A0 ∘ₗ ℓK) +
          t • LinearMap.toMatrix bQK bW (pW ∘ₗ B ∘ₗ ℓK))
        (t • LinearMap.toMatrix bK bW (pW ∘ₗ B ∘ₗ K.subtype))
        (t • LinearMap.toMatrix bQK bQW (W.mkQ ∘ₗ B ∘ₗ ℓK))
        (t • LinearMap.toMatrix bK bQW (W.mkQ ∘ₗ B ∘ₗ K.subtype))).det = 0 := by
    intro B hB t
    have hAB : A0 + t • B ∈ E := E.add_mem hA0E (E.smul_mem t hB)
    have hnot : ¬ IsUnit (A0 + t • B) := hE _ hAB
    have e1 : pW ∘ₗ (A0 + t • B) ∘ₗ ℓK =
        (pW ∘ₗ A0 ∘ₗ ℓK) + t • (pW ∘ₗ B ∘ₗ ℓK) := by
      simp only [LinearMap.comp_add, LinearMap.comp_smul, LinearMap.add_comp,
        LinearMap.smul_comp]
    have e2 : pW ∘ₗ (A0 + t • B) ∘ₗ K.subtype = t • (pW ∘ₗ B ∘ₗ K.subtype) := by
      have hdist : pW ∘ₗ (A0 + t • B) ∘ₗ K.subtype =
          (pW ∘ₗ A0 ∘ₗ K.subtype) + t • (pW ∘ₗ B ∘ₗ K.subtype) := by
        simp only [LinearMap.comp_add, LinearMap.comp_smul, LinearMap.add_comp,
          LinearMap.smul_comp]
      rw [hdist, hB12A0, zero_add]
    have e3 : W.mkQ ∘ₗ (A0 + t • B) ∘ₗ ℓK = t • (W.mkQ ∘ₗ B ∘ₗ ℓK) := by
      have hdist : W.mkQ ∘ₗ (A0 + t • B) ∘ₗ ℓK =
          (W.mkQ ∘ₗ A0 ∘ₗ ℓK) + t • (W.mkQ ∘ₗ B ∘ₗ ℓK) := by
        simp only [LinearMap.comp_add, LinearMap.comp_smul, LinearMap.add_comp,
          LinearMap.smul_comp]
      rw [hdist, hB21A0, zero_add]
    have e4 : W.mkQ ∘ₗ (A0 + t • B) ∘ₗ K.subtype =
        t • (W.mkQ ∘ₗ B ∘ₗ K.subtype) := by
      have hdist : W.mkQ ∘ₗ (A0 + t • B) ∘ₗ K.subtype =
          (W.mkQ ∘ₗ A0 ∘ₗ K.subtype) + t • (W.mkQ ∘ₗ B ∘ₗ K.subtype) := by
        simp only [LinearMap.comp_add, LinearMap.comp_smul, LinearMap.add_comp,
          LinearMap.smul_comp]
      rw [hdist, hB22A0, zero_add]
    have hmat : LinearMap.toMatrix bd bc (A0 + t • B) =
        Matrix.fromBlocks
          (LinearMap.toMatrix bQK bW (pW ∘ₗ A0 ∘ₗ ℓK) +
            t • LinearMap.toMatrix bQK bW (pW ∘ₗ B ∘ₗ ℓK))
          (t • LinearMap.toMatrix bK bW (pW ∘ₗ B ∘ₗ K.subtype))
          (t • LinearMap.toMatrix bQK bQW (W.mkQ ∘ₗ B ∘ₗ ℓK))
          (t • LinearMap.toMatrix bK bQW (W.mkQ ∘ₗ B ∘ₗ K.subtype)) := by
      rw [block_form (A0 + t • B), e1, e2, e3, e4,
        toMatrix_add' bQK bW (pW ∘ₗ A0 ∘ₗ ℓK) (t • (pW ∘ₗ B ∘ₗ ℓK)),
        toMatrix_smul' bQK bW t (pW ∘ₗ B ∘ₗ ℓK),
        toMatrix_smul' bK bW t (pW ∘ₗ B ∘ₗ K.subtype),
        toMatrix_smul' bQK bQW t (W.mkQ ∘ₗ B ∘ₗ ℓK),
        toMatrix_smul' bK bQW t (W.mkQ ∘ₗ B ∘ₗ K.subtype)]
    rw [← hmat]
    exact det_toMatrix_of_not_isUnit bd bc _ hnot
  -- (D2) Piece (c): every complementary block is singular.
  have hB22 : ∀ B ∈ E,
      (LinearMap.toMatrix bK bQW (W.mkQ ∘ₗ B ∘ₗ K.subtype)).det = 0 := by
    intro B hB
    exact block_complementary_singular_of_det_vanish hA11det (hdetB B hB)
  -- (D3) The induced subspace of `End (ker A0)`.
  have hrpos : 0 < r := by
    obtain ⟨x, hx⟩ : ∃ x : V, A0 x ≠ 0 := by
      by_contra hcon
      have hall : ∀ x : V, A0 x = 0 := by
        intro x
        by_contra hx
        exact hcon ⟨x, hx⟩
      exact hA0 (LinearMap.ext hall)
    have hw : (⟨A0 x, LinearMap.mem_range_self A0 x⟩ : ↥W) ≠ 0 := by
      intro h0
      exact hx (Subtype.ext_iff.mp h0)
    have hli : LinearIndependent F
        (fun _ : Fin 1 => (⟨A0 x, LinearMap.mem_range_self A0 x⟩ : ↥W)) := by
      rw [linearIndependent_unique_iff]
      exact hw
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  have hs_lt : s < Module.finrank F V := by omega
  set φ : (V ⧸ W) ≃ₗ[F] K := LinearEquiv.ofFinrankEq (V ⧸ W) K (hqW.trans hsdef)
    with hφdef
  set Φ : Module.End F V →ₗ[F] Module.End F ↥K :=
    (LinearMap.llcomp F ↥K (V ⧸ W) ↥K φ.toLinearMap) ∘ₗ
      (LinearMap.llcomp F ↥K V (V ⧸ W) W.mkQ) ∘ₗ
      (LinearMap.lcomp F V K.subtype) with hΦdef
  have hΦapply : ∀ B : Module.End F V,
      Φ B = φ.toLinearMap ∘ₗ (W.mkQ ∘ₗ B ∘ₗ K.subtype) := by
    intro B
    ext x
    simp [hΦdef]
  set E2 : Submodule F (Module.End F ↥K) := Submodule.map Φ E with hE2def
  have hE2 : ∀ C ∈ E2, ¬ IsUnit C := by
    intro C hC
    rw [hE2def] at hC
    obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hC
    intro hunit
    have hdet0 : LinearMap.det (Φ B) = 0 := by
      rw [← LinearMap.det_toMatrix bK, hΦapply]
      rw [LinearMap.toMatrix_comp bK bQW bK φ.toLinearMap (W.mkQ ∘ₗ B ∘ₗ K.subtype),
        Matrix.det_mul, hB22 B hB, mul_zero]
    have hne : LinearMap.det (Φ B) ≠ 0 :=
      isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det (Φ B)).mp hunit)
    exact hne hdet0
  obtain ⟨v, w', hv, hw', hvw⟩ := ih (V' := ↥K) hs_lt E2 hE2
  -- (D4) Lift the pair from `ker A0` to `V`.
  refine ⟨(v : V), w' ∘ₗ φ.toLinearMap ∘ₗ W.mkQ, ?_, ?_, ?_⟩
  · intro h0
    exact hv (Submodule.coe_eq_zero.mp h0)
  · intro hw0
    obtain ⟨y, hy⟩ : ∃ y : ↥K, w' y ≠ 0 := by
      by_contra hcon
      have hall : ∀ y : ↥K, w' y = 0 := by
        intro y
        by_contra hy
        exact hcon ⟨y, hy⟩
      exact hw' (LinearMap.ext hall)
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective W (φ.symm y)
    have hwx : (w' ∘ₗ φ.toLinearMap ∘ₗ W.mkQ) x = w' y := by
      simp [LinearMap.comp_apply, hx]
    rw [hw0] at hwx
    exact hy (by simpa using hwx.symm)
  · intro B hB
    have hmem : Φ B ∈ E2 := Submodule.mem_map_of_mem hB
    have h0 := hvw (Φ B) hmem
    simp only [LinearMap.comp_apply, hΦapply] at h0 ⊢
    exact h0

/-- Strong induction on `finrank F V` for Roy's lemma. -/
theorem roy_aux : ∀ n : ℕ,
    ∀ {V : Type uV} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (E : Submodule F (Module.End F V)), (∀ A ∈ E, ¬ IsUnit A) →
      ∃ v : V, ∃ w : Module.Dual F V, v ≠ 0 ∧ w ≠ 0 ∧ ∀ A ∈ E, w (A v) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn E hE
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : ∀ x : V, x = 0 :=
        finrank_zero_iff_forall_zero.mp hn
      exfalso
      have hnot := hE 0 E.zero_mem
      apply hnot
      have h01 : (0 : Module.End F V) = 1 := by
        ext x
        simp [hzero x]
      rw [h01]
      exact isUnit_one
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases htriv : ∀ A ∈ E, A = 0
      · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hn]; exact hpos)
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        set b : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hn with hbdef
        obtain ⟨i, hi⟩ : ∃ i : Fin n, b.repr v i ≠ 0 := by
          by_contra hcon
          have hall : ∀ i : Fin n, b.repr v i = 0 := by
            intro i
            by_contra hi
            exact hcon ⟨i, hi⟩
          apply hv
          have hrepr : b.repr v = 0 := Finsupp.ext hall
          have := b.repr.injective (a₁ := v) (a₂ := 0)
          rw [hrepr, map_zero] at this
          exact this rfl
        refine ⟨v, b.coord i, hv, ?_, ?_⟩
        · intro hw0
          have h0 : b.coord i v = 0 := by simp [hw0]
          rw [Module.Basis.coord_apply] at h0
          exact hi h0
        · intro A hA
          rw [htriv A hA]
          simp
      · obtain ⟨A0, hA0⟩ := not_forall.mp htriv
        obtain ⟨hA0E, hA0⟩ := not_imp.mp hA0
        have ih' : ∀ {V' : Type uV} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'],
            Module.finrank F V' < Module.finrank F V →
            ∀ (E' : Submodule F (Module.End F V')), (∀ A ∈ E', ¬ IsUnit A) →
            ∃ v : V', ∃ w : Module.Dual F V', v ≠ 0 ∧ w ≠ 0 ∧ ∀ A ∈ E', w (A v) = 0 := by
          intro V' _ _ _ hlt E' hE'
          exact ih (Module.finrank F V') (by rwa [hn] at hlt) rfl E' hE'
        exact roy_step E hE A0 hA0E hA0 ih'

end RoyHelpers

/-- Theorem 2.2 (Roy, proof communicated to Dasgupta–Kakde): if `F` is an
infinite field, `V` finite-dimensional over `F`, and `E ⊆ End(V)` a subspace
all of whose elements are singular, then there are nonzero `v ∈ V` and
`w ∈ V*` with `⟨w, A v⟩ = 0` for all `A ∈ E`. -/
theorem roy_linear_algebra_lemma
    {F : Type*} [Field F] [Infinite F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (E : Submodule F (Module.End F V))
    (hE : ∀ A ∈ E, ¬ IsUnit A) :
    ∃ v : V, ∃ w : Module.Dual F V, v ≠ 0 ∧ w ≠ 0 ∧
      ∀ A ∈ E, w (A v) = 0 :=
  roy_aux (Module.finrank F V) rfl E hE

/-- ℚ-basis decomposition of a matrix over `logAlgebraic` (step (d) of the
Roy-lemma programme, and the first step of the proof of Thm 2.1): every
`M ∈ Mₙ(ℒ)` is a finite sum `M = Σ_{k ∈ s} (Ms k) • λₖ`, where the `λₖ`
are ℚ-linearly independent elements of `logAlgebraic` and each `Ms k` is a
rational matrix. The index set is the union of the finite supports of the
basis coordinates of the entries of `M`, for a ℚ-basis of `logAlgebraic`
(`logAlgebraic` is a ℚ-vector space, not a field, so the basis is
`Module.Basis.ofVectorSpace`, not a field basis). -/
theorem matrix_decomp_logAlgebraic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, M i j ∈ logAlgebraic) :
    ∃ (ι : Type) (b : ι → ℂ),
      (∀ k, b k ∈ logAlgebraic) ∧ LinearIndependent ℚ b ∧
      ∃ (s : Finset ι) (Ms : ι → Matrix (Fin n) (Fin n) ℚ),
        ∀ i j, M i j = ∑ k ∈ s, (Ms k i j : ℂ) * b k := by
  classical
  let b₀ := Module.Basis.ofVectorSpace ℚ ↥logAlgebraic
  let idx : Finset (Module.Basis.ofVectorSpaceIndex ℚ ↥logAlgebraic) :=
    Finset.univ.biUnion (fun p : Fin n × Fin n =>
      (b₀.repr ⟨M p.1 p.2, hM p.1 p.2⟩).support)
  refine ⟨↥(Module.Basis.ofVectorSpaceIndex ℚ ↥logAlgebraic),
    fun k => ((b₀ k : ↥logAlgebraic) : ℂ), ?_, ?_, idx,
    fun k i j => (b₀.repr ⟨M i j, hM i j⟩) k, ?_⟩
  · intro k
    exact (b₀ k).2
  · exact b₀.linearIndependent.map' (Submodule.subtype logAlgebraic)
      (Submodule.ker_subtype logAlgebraic)
  · intro i j
    have hsupp : (b₀.repr ⟨M i j, hM i j⟩).support ⊆ idx := by
      show (b₀.repr ⟨M i j, hM i j⟩).support ⊆
        Finset.univ.biUnion (fun p : Fin n × Fin n =>
          (b₀.repr ⟨M p.1 p.2, hM p.1 p.2⟩).support)
      exact Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n =>
        (b₀.repr ⟨M p.1 p.2, hM p.1 p.2⟩).support) (Finset.mem_univ (i, j))
    have hrepr : (⟨M i j, hM i j⟩ : ↥logAlgebraic)
        = ∑ k ∈ idx, (b₀.repr ⟨M i j, hM i j⟩) k • b₀ k := by
      have h1 := b₀.linearCombination_repr (⟨M i j, hM i j⟩ : ↥logAlgebraic)
      rw [Finsupp.linearCombination_apply] at h1
      conv_lhs => rw [← h1]
      show (b₀.repr ⟨M i j, hM i j⟩).sum (fun k q => q • b₀ k)
        = ∑ k ∈ idx, (b₀.repr ⟨M i j, hM i j⟩) k • b₀ k
      rw [Finsupp.sum]
      exact Finset.sum_subset hsupp (fun k _ hk => by
        rw [Finsupp.notMem_support_iff.mp hk, zero_smul])
    have h2 := congrArg (fun x : ↥logAlgebraic => (x : ℂ)) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at h2
    exact h2

/-- The matching version of the Structural Rank Conjecture as stated in
`RoyEquivalences` is false. Counterexample: `M = !![log 2, log 2; log 2, log 2]`
has all entries in `ℒ`, rank `≤ 1` (it is `vecMulVec ![log 2, log 2] ![1, 1]`),
but matching structural rank `2` (the identity matching has all entries
`log 2 ≠ 0`). The live SRC is the generic-matrix rank, not the matching rank
(see `StructuralRankConjecture` in `RoyEquivalences`); Thm 2.1 for the live
SRC is proved below as `src_implies_mcc`. -/
theorem matchingStructuralRankConjecture_false : ¬ MatchingStructuralRankConjecture := by
  intro hSRC
  classical
  set lam : ℂ := Complex.log 2 with hlamdef
  have hlam0 : lam ≠ 0 := by
    intro h
    have h1 : Complex.exp lam = 1 := by rw [h]; exact Complex.exp_zero
    rw [hlamdef, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)] at h1
    norm_num at h1
  have hAlg : IsAlgebraic ℚ (2 : ℂ) := by
    refine ⟨Polynomial.X - Polynomial.C 2, ?_, ?_⟩
    · exact Polynomial.X_sub_C_ne_zero 2
    · simp
  have hlammem : lam ∈ logAlgebraic :=
    Submodule.subset_span ⟨2, hAlg, by norm_num, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)⟩
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![lam, lam; lam, lam] with hMdef
  have hMij : ∀ i j, M i j = lam := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hMdef]
  have hMentries : ∀ i j, M i j ∈ logAlgebraicPlusRat := by
    intro i j
    rw [hMij i j]
    exact Submodule.mem_sup_left hlammem
  have hrank : M.rank ≤ 1 := by
    have hMvec : M = Matrix.vecMulVec ![lam, lam] ![1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hMdef, Matrix.vecMulVec_apply]
    rw [hMvec]
    exact Matrix.rank_vecMulVec_le _ _
  have hmem2 : (2 : ℕ) ∈ {k : ℕ | ∃ f : Fin k → Fin 2, ∃ g : Fin k → Fin 2,
      Function.Injective f ∧ Function.Injective g ∧ ∀ i, M (f i) (g i) ≠ 0} :=
    ⟨fun i => i, fun i => i, Function.injective_id, Function.injective_id,
      fun i => by rw [hMij i i]; exact hlam0⟩
  have hle : ∀ k ∈ {k : ℕ | ∃ f : Fin k → Fin 2, ∃ g : Fin k → Fin 2,
      Function.Injective f ∧ Function.Injective g ∧ ∀ i, M (f i) (g i) ≠ 0}, k ≤ 2 := by
    intro k hk
    obtain ⟨f, g, hf, hg, -⟩ := hk
    have hcard := Fintype.card_le_of_injective f hf
    simpa using hcard
  have hne : ({k : ℕ | ∃ f : Fin k → Fin 2, ∃ g : Fin k → Fin 2,
      Function.Injective f ∧ Function.Injective g ∧ ∀ i, M (f i) (g i) ≠ 0}).Nonempty :=
    ⟨0, ⟨fun _ : Fin 0 => (0 : Fin 2), fun _ : Fin 0 => (0 : Fin 2),
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
      fun i => Fin.elim0 i⟩⟩
  have hbdd : BddAbove {k : ℕ | ∃ f : Fin k → Fin 2, ∃ g : Fin k → Fin 2,
      Function.Injective f ∧ Function.Injective g ∧ ∀ i, M (f i) (g i) ≠ 0} :=
    ⟨2, fun k hk => hle k hk⟩
  have hsr : matchingStructuralRank M = 2 := by
    unfold matchingStructuralRank
    exact le_antisymm (csSup_le hne hle) (le_csSup hbdd hmem2)
  have hsrc := hSRC 2 2 M hMentries
  rw [hsr] at hsrc
  omega

/-- A square matrix over a field with determinant `0` has rank `< n`
(rank–nullity: `det = 0` gives a nonzero kernel vector). -/
theorem rank_lt_of_det_eq_zero {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (h : A.det = 0) : A.rank < n := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hker : A.mulVecLin.ker ≠ ⊥ := by
    rw [ne_eq, Submodule.eq_bot_iff]
    push_neg
    refine ⟨v, ?_, hv0⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hv
  have hrn := A.mulVecLin.finrank_range_add_finrank_ker
  have hfin : Module.finrank K (Fin n → K) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hpos : 0 < Module.finrank K ↥(A.mulVecLin.ker) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker)
  show Module.finrank K (LinearMap.range A.mulVecLin) < n
  omega

/-- A square matrix over a field with rank `< n` has determinant `0`. -/
theorem det_eq_zero_of_rank_lt {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (h : A.rank < n) : A.det = 0 := by
  by_contra hd
  push_neg at hd
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  omega

/-- Key lemma for Thm 2.1: if the generic rank of a decomposition is `< n`,
then every rational specialisation of the generic matrix is singular. The
generic determinant is a polynomial: it vanishes over the rational function
field (rank `< n` there), hence is the zero polynomial by injectivity of
`MvPolynomial → FractionRing`, hence vanishes at every rational point. -/
theorem genericRank_lt_det_zero {n : ℕ} {ι : Type*} (s : Finset ι)
    (Ms : ι → Matrix (Fin n) (Fin n) ℚ)
    (h : genericRank s Ms < n) (a : ↥s → ℚ) :
    (∑ k : ↥s, a k • Ms k).det = 0 := by
  classical
  -- The generic matrix over the rational function field has determinant `0`.
  have hdet : ((genericMatrix s Ms).map
      (algebraMap (MvPolynomial ↥s ℚ) (FractionRing (MvPolynomial ↥s ℚ)))).det = 0 := by
    apply det_eq_zero_of_rank_lt
    exact h
  -- Hence the generic determinant is the zero polynomial.
  have hpoly : (genericMatrix s Ms).det = 0 := by
    have h2 := RingHom.map_det (algebraMap (MvPolynomial ↥s ℚ)
      (FractionRing (MvPolynomial ↥s ℚ))) (genericMatrix s Ms)
    apply (IsFractionRing.injective (MvPolynomial ↥s ℚ)
      (FractionRing (MvPolynomial ↥s ℚ))).eq_iff.mp
    rw [map_zero, h2]
    exact hdet
  -- Evaluate at `a`: the evaluated generic matrix is the specialisation.
  have heval : (genericMatrix s Ms).map
      (MvPolynomial.eval₂Hom (RingHom.id ℚ) a) = ∑ k : ↥s, a k • Ms k := by
    ext i j
    simp only [Matrix.map_apply, genericMatrix, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
  have hdet2 : ((genericMatrix s Ms).map
      (MvPolynomial.eval₂Hom (RingHom.id ℚ) a)).det = 0 := by
    have h2 := RingHom.map_det (MvPolynomial.eval₂Hom (RingHom.id ℚ) a) (genericMatrix s Ms)
    rw [hpoly, map_zero] at h2
    exact h2.symm
  rwa [heval] at hdet2

/-- A rational matrix with determinant `0` is not a unit as a linear
endomorphism (via `LinearMap.det`). -/
theorem toLin'_not_isUnit_of_det_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℚ}
    (hN : N.det = 0) : ¬ IsUnit (Matrix.toLin' N) := by
  intro hu
  have h1 : IsUnit (LinearMap.det (Matrix.toLin' N)) :=
    (LinearMap.isUnit_iff_isUnit_det (Matrix.toLin' N)).mp hu
  rw [LinearMap.det_toLin', hN] at h1
  exact (isUnit_iff_ne_zero.mp h1) rfl

/-- Theorem 2.1 (Dasgupta–Kakde 2024): the Structural Rank Conjecture
implies the Matrix Coefficient Conjecture. Proved genuinely (note §5.1):
decompose `M` over a ℚ-independent family in `ℒ` (`matrix_decomp_logAlgebraic`),
use `det M = 0` to get `rank M < n`, hence the generic rank is `< n` by SRC;
every rational specialisation of the generic matrix is then singular
(`genericRank_lt_det_zero`), so the span `E` of the coefficient matrices
(as endomorphisms) consists of singular maps; Roy's linear-algebra lemma
(`roy_linear_algebra_lemma`) gives nonzero `v` and `w` annihilating all of
`E`, and the coefficient `wᵀ M v` vanishes by expanding `M` in the
decomposition. -/
theorem src_implies_mcc :
    StructuralRankConjecture → MatrixCoefficientConjecture := by
  intro hSRC n M hM hdet
  obtain ⟨ι, b, hb_mem, hb_indep, s, Ms, hdecomp⟩ := matrix_decomp_logAlgebraic M hM
  -- Lift the decomposition to the universe `u_1` of the SRC hypothesis:
  -- `ULift` reindexes the (Type 0) decomposition at an arbitrary universe.
  -- (The index set is finite, so this is just a reindexing.)
  set b₁ : ULift.{u_1, 0} ι → ℂ := fun k => b k.down with hb₁def
  set s₁ : Finset (ULift.{u_1, 0} ι) := s.map ⟨ULift.up, ULift.up_injective⟩ with hs₁def
  set Ms₁ : ULift.{u_1, 0} ι → Matrix (Fin n) (Fin n) ℚ := fun k => Ms k.down with hMs₁def
  have hb_mem₁ : ∀ k, b₁ k ∈ logAlgebraic := fun k => hb_mem k.down
  have hb_indep₁ : LinearIndependent ℚ b₁ :=
    hb_indep.comp ULift.down ULift.down_bijective.injective
  have hdecomp₁ : ∀ i j, M i j = ∑ k ∈ s₁, (Ms₁ k i j : ℂ) * b₁ k := by
    intro i j
    rw [hs₁def, Finset.sum_map]
    exact hdecomp i j
  have hrank : M.rank < n := rank_lt_of_det_eq_zero hdet
  have hgen := hSRC n n M (fun i j => Submodule.mem_sup_left (hM i j)) s₁ Ms₁ b₁
      (fun k => Submodule.mem_sup_left (hb_mem₁ k)) hb_indep₁ hdecomp₁
  have hgenlt := hgen ▸ hrank
  -- The span of the coefficient matrices, as endomorphisms of `ℚⁿ`.
  set E : Submodule ℚ (Module.End ℚ (Fin n → ℚ)) :=
    Submodule.span ℚ (Set.range fun k : ↥s₁ => Matrix.toLin' (Ms₁ k)) with hEdef
  have hE : ∀ A ∈ E, ¬ IsUnit A := by
    intro A hA
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hA
    have hsum : ∑ k : ↥s₁, c k • Matrix.toLin' (Ms₁ k)
        = Matrix.toLin' (∑ k : ↥s₁, c k • Ms₁ k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
    have hdetN : (∑ k : ↥s₁, c k • Ms₁ k).det = 0 :=
      genericRank_lt_det_zero s₁ Ms₁ hgenlt c
    rw [← hc, hsum]
    exact toLin'_not_isUnit_of_det_eq_zero hdetN
  obtain ⟨v, w, hv, hw, hwv⟩ := roy_linear_algebra_lemma E hE
  -- The dual vector as a rational vector.
  set wv : Fin n → ℚ := fun i => w (Pi.single i 1) with hwvdef
  have hwv_apply : ∀ x : Fin n → ℚ, w x = ∑ i, wv i * x i := by
    intro x
    have hx : x = ∑ i, x i • Pi.single i (1 : ℚ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hx, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hwv_ne : wv ≠ 0 := by
    intro h0
    apply hw
    apply LinearMap.ext
    intro x
    rw [hwv_apply x, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : wv i = 0 := congrFun h0 i
    simp [hi]
  refine ⟨wv, v, hwv_ne, hv, ?_⟩
  have hinner : ∀ k : ↥s₁, (∑ i, ∑ j, wv i * Ms₁ k i j * v j : ℚ) = 0 := by
    intro k
    have hmem : Matrix.toLin' (Ms₁ k) ∈ E := Submodule.subset_span ⟨k, rfl⟩
    have hw0 := hwv (Matrix.toLin' (Ms₁ k)) hmem
    rw [hwv_apply (Matrix.toLin' (Ms₁ k) v)] at hw0
    rw [← hw0]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc ∑ i, ∑ j, (wv i : ℂ) * M i j * (v j : ℂ)
      = ∑ i, ∑ j, ∑ k ∈ s₁, ((wv i : ℂ) * (Ms₁ k i j : ℂ) * (v j : ℂ)) * b₁ k := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [hdecomp₁ i j, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        ring
    _ = ∑ i, ∑ k ∈ s₁, ∑ j, ((wv i : ℂ) * (Ms₁ k i j : ℂ) * (v j : ℂ)) * b₁ k := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    _ = ∑ k ∈ s₁, ∑ i, ∑ j, ((wv i : ℂ) * (Ms₁ k i j : ℂ) * (v j : ℂ)) * b₁ k :=
        Finset.sum_comm
    _ = ∑ k ∈ s₁, ((∑ i, ∑ j, (wv i : ℂ) * (Ms₁ k i j : ℂ) * (v j : ℂ)) * b₁ k) := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
    _ = ∑ k ∈ s₁, (((∑ i, ∑ j, wv i * Ms₁ k i j * v j : ℚ) : ℂ) * b₁ k) := by
        apply Finset.sum_congr rfl; intro k _
        congr 1
        norm_cast
    _ = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [hinner ⟨k, hk⟩, Rat.cast_zero, zero_mul]

/-- The Four Exponentials conjecture (Schneider 1957, Problem 1), in the
matrix form used in the note (§5.1): a singular `2 × 2` matrix of logarithms
has a rational row dependence or a rational column dependence. In classical
form: if `x₁, x₂` are ℚ-linearly independent and `y₁, y₂` are ℚ-linearly
independent, then one of `e^{xᵢ yⱼ}` is transcendental. -/
-- OPEN: since Schneider 1957.
def FourExponentials : Prop :=
  ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, M i j ∈ logAlgebraic) → M.det = 0 →
    (∃ w : Fin 2 → ℚ, w ≠ 0 ∧ ∀ j, ∑ i, (w i : ℂ) * M i j = 0) ∨
    (∃ v : Fin 2 → ℚ, v ≠ 0 ∧ ∀ i, ∑ j, M i j * (v j : ℂ) = 0)

/-- `n = 2`: MCC is equivalent to Four Exponentials (Dasgupta–Kakde 2024,
§2; "it is easily seen to be equivalent"). -/
theorem mcc_two_iff_four_exponentials : MCC 2 ↔ FourExponentials := by
  constructor
  · intro h M hM hdet
    obtain ⟨w, v, hw, hv, hwv⟩ := h M hM hdet
    -- Expand the determinant and the bilinear sum.
    have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
      rw [Matrix.det_fin_two] at hdet
      exact hdet
    simp only [Fin.sum_univ_two] at hwv
    -- `a, b` are the two components of `M v`.
    set a : ℂ := M 0 0 * (v 0 : ℂ) + M 0 1 * (v 1 : ℂ) with ha_def
    set b : ℂ := M 1 0 * (v 0 : ℂ) + M 1 1 * (v 1 : ℂ) with hb_def
    have hwv' : (w 0 : ℂ) * a + (w 1 : ℂ) * b = 0 := by
      rw [ha_def, hb_def]
      linear_combination hwv
    -- `det M = 0` gives the two proportionality relations between `a, b`
    -- and the rows of `M`.
    have hI : a * M 1 0 = b * M 0 0 := by
      rw [ha_def, hb_def]
      linear_combination -(v 1 : ℂ) * hdet2
    have hII : a * M 1 1 = b * M 0 1 := by
      rw [ha_def, hb_def]
      linear_combination (v 0 : ℂ) * hdet2
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · -- `M v = 0`: the column dependence, with the same `v`.
        right
        refine ⟨v, hv, ?_⟩
        intro i
        fin_cases i
        · simp only [Fin.sum_univ_two]
          rw [ha_def] at ha
          exact ha
        · simp only [Fin.sum_univ_two]
          rw [hb_def] at hb
          exact hb
      · -- `a = 0`, `b ≠ 0`: the first row vanishes, so `w' = (1, 0)` works.
        left
        have hM00 : M 0 0 = 0 := by
          rw [ha, zero_mul] at hI
          exact (mul_eq_zero.mp hI.symm).resolve_left hb
        have hM01 : M 0 1 = 0 := by
          rw [ha, zero_mul] at hII
          exact (mul_eq_zero.mp hII.symm).resolve_left hb
        refine ⟨![1, 0], ?_, ?_⟩
        · intro h0
          have h00 := congrFun h0 0
          simp at h00
        · intro j
          fin_cases j <;> simp [Fin.sum_univ_two, hM00, hM01]
    · -- `a ≠ 0`: then `w 1 ≠ 0`, and `b = t * a` with
      -- `t = -w 0 / w 1 ∈ ℚ`, so the second row is `t` times the first:
      -- the row dependence.
      have hw1 : (w 1 : ℂ) ≠ 0 := by
        intro hw1
        have hw0 : (w 0 : ℂ) = 0 := by
          rw [hw1, zero_mul, add_zero] at hwv'
          exact (mul_eq_zero.mp hwv').resolve_right ha
        apply hw
        funext i
        fin_cases i
        · exact_mod_cast hw0
        · exact_mod_cast hw1
      have hba : b = (-(w 0 : ℂ) / (w 1 : ℂ)) * a := by
        field_simp
        linear_combination hwv'
      have hM10 : M 1 0 = (-(w 0 : ℂ) / (w 1 : ℂ)) * M 0 0 := by
        have h : a * M 1 0 = a * ((-(w 0 : ℂ) / (w 1 : ℂ)) * M 0 0) := by
          rw [hI, hba]; ring
        exact mul_left_cancel₀ ha h
      have hM11 : M 1 1 = (-(w 0 : ℂ) / (w 1 : ℂ)) * M 0 1 := by
        have h : a * M 1 1 = a * ((-(w 0 : ℂ) / (w 1 : ℂ)) * M 0 1) := by
          rw [hII, hba]; ring
        exact mul_left_cancel₀ ha h
      left
      refine ⟨![-(w 0 / w 1), -1], ?_, ?_⟩
      · intro h0
        have h11 := congrFun h0 1
        simp at h11
      · intro j
        fin_cases j
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast
          rw [hM10]; ring
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast
          rw [hM11]; ring
  · intro h M hM hdet
    rcases h M hM hdet with ⟨w, hw, hwM⟩ | ⟨v, hv, hvM⟩
    · -- Row dependence `wᵀ M = 0` gives `wᵀ M v = 0` for any `v ≠ 0`.
      refine ⟨w, ![1, 0], hw, ?_, ?_⟩
      · intro h0
        have h00 := congrFun h0 0
        simp at h00
      · have h0 := hwM 0
        simp only [Fin.sum_univ_two] at h0
        simpa [Fin.sum_univ_two] using h0
    · -- Column dependence `M v = 0` gives `wᵀ M v = 0` for any `w ≠ 0`.
      refine ⟨![1, 0], v, ?_, hv, ?_⟩
      · intro h0
        have h00 := congrFun h0 0
        simp at h00
      · have h0 := hvM 0
        simp only [Fin.sum_univ_two] at h0
        simpa [Fin.sum_univ_two] using h0

/-- The common core of Thms 3.1 and 3.2: given the `p`-adic MCC and the
packaged class-field input — (i) a singular regulator factors through a
singular isotypic compression (Frobenius group determinant), (ii) every
isotypic compression has its entries in `ℒ_p`, (iii) the Minkowski-unit
input, i.e. no vanishing rational matrix coefficient can occur in an
isotypic compression — the regulator is invertible (full rank). -/
theorem padic_mcc_implies_regulator_full_rank
    {K : Type*} [Field K] [CharZero K] (Lp : Submodule ℚ K)
    {r : ℕ} (R : Matrix (Fin r) (Fin r) K)
    (IsCompression : Matrix (Fin r) (Fin r) K → Matrix (Fin r) (Fin r) K → Prop)
    (hSLp : ∀ S, IsCompression R S → ∀ i j, S i j ∈ Lp)
    (hFrobenius : R.det = 0 → ∃ S, IsCompression R S ∧ S.det = 0)
    (hMinkowski : ∀ S, IsCompression R S →
      ∀ w v : Fin r → ℚ, w ≠ 0 → v ≠ 0 →
        (∑ i, ∑ j, (w i : K) * S i j * (v j : K)) ≠ 0)
    (hPadic : PadicMCC K Lp) :
    R.det ≠ 0 := by
  intro hdet
  obtain ⟨S, hS, hSdet⟩ := hFrobenius hdet
  obtain ⟨w, v, hw, hv, hwv⟩ := hPadic r S (hSLp S hS) hSdet
  exact hMinkowski S hS w v hw hv hwv

/-- Theorem 3.1 (Dasgupta–Kakde 2024): `p`-adic MCC implies Leopoldt's
conjecture. Here `R` is the Leopoldt regulator matrix (entries in `ℒ_p`),
and `IsCompression` is the isotypic compression onto the `G_∞`-fixed
subspace (decomposition by the regular representation). The conclusion is
the regulator's invertibility, i.e. full rank `r`.

First missing lemma (step 2): the isotypic compression + Minkowski-unit
input — that the compression exists with entries in `ℒ_p`, that the
Frobenius determinant step holds, and that the only ℚ-relation among the
`log_p σ(u)` is that their sum is `0` (Minkowski unit) together with
irreducibility of `π`, so a vanishing coefficient contradicts it. -/
theorem padic_mcc_implies_leopoldt
    {K : Type*} [Field K] [CharZero K] (Lp : Submodule ℚ K)
    {r : ℕ} (R : Matrix (Fin r) (Fin r) K)
    (IsCompression : Matrix (Fin r) (Fin r) K → Matrix (Fin r) (Fin r) K → Prop)
    (hR : ∀ i j, R i j ∈ Lp)
    (hSLp : ∀ S, IsCompression R S → ∀ i j, S i j ∈ Lp)
    (hFrobenius : R.det = 0 → ∃ S, IsCompression R S ∧ S.det = 0)
    (hMinkowski : ∀ S, IsCompression R S →
      ∀ w v : Fin r → ℚ, w ≠ 0 → v ≠ 0 →
        (∑ i, ∑ j, (w i : K) * S i j * (v j : K)) ≠ 0)
    (hPadic : PadicMCC K Lp) :
    R.det ≠ 0 :=
  padic_mcc_implies_regulator_full_rank Lp R IsCompression hSLp hFrobenius
    hMinkowski hPadic

/-- Theorem 3.2 (Dasgupta–Kakde 2024): `p`-adic MCC implies the
Gross–Kuz'min conjecture. Same shape as Thm 3.1, with `IsCompression`
the isotypic compression onto the `G_𝔭`-fixed subspace instead of the
`G_∞`-fixed one.

First missing lemma (step 2): the isotypic compression + Minkowski-unit
input for the Gross–Kuz'min regulator, as in `padic_mcc_implies_leopoldt`. -/
theorem padic_mcc_implies_gross_kuzmin
    {K : Type*} [Field K] [CharZero K] (Lp : Submodule ℚ K)
    {r : ℕ} (R : Matrix (Fin r) (Fin r) K)
    (IsCompression : Matrix (Fin r) (Fin r) K → Matrix (Fin r) (Fin r) K → Prop)
    (hR : ∀ i j, R i j ∈ Lp)
    (hSLp : ∀ S, IsCompression R S → ∀ i j, S i j ∈ Lp)
    (hFrobenius : R.det = 0 → ∃ S, IsCompression R S ∧ S.det = 0)
    (hMinkowski : ∀ S, IsCompression R S →
      ∀ w v : Fin r → ℚ, w ≠ 0 → v ≠ 0 →
        (∑ i, ∑ j, (w i : K) * S i j * (v j : K)) ≠ 0)
    (hPadic : PadicMCC K Lp) :
    R.det ≠ 0 :=
  padic_mcc_implies_regulator_full_rank Lp R IsCompression hSLp hFrobenius
    hMinkowski hPadic

/-- The trivial `n = 1` case of MCC: a `1 × 1` singular matrix is `(0)`,
so `w = v = 1` works. This is the only unconditional case of MCC proved
in the literature (note §5.1). -/
theorem mcc_one : MCC 1 := by
  intro M hM hdet
  refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · have h00 : M 0 0 = 0 := by
      rw [Matrix.det_fin_one] at hdet
      exact hdet
    simp only [Fin.sum_univ_one]
    simp [h00]
