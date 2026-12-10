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
import LeanFormalization.SchanuelZauner.RoyEquivalences

/-!
# The Dasgupta–Kakde Matrix Coefficient Conjecture (MCC)

DRAFT — not compiled, not imported by the project root. Do NOT build or load
this file until approval is given for processing the Mathlib snapshot
(see `~/workspace/lean-formalization/STATUS.md`). It is a text draft only:
no Lean process has touched it.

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

Every `sorry` below carries a `-- TODO (step 2):` comment naming what is
missing. `mcc_one`, the easy direction of the `n = 2` equivalence, and the
Leopoldt / Gross–Kuz'min implications (given the packaged hypotheses) are
attempted as real proofs; the rest are statements with `sorry` + TODO.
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
      ∀ A ∈ E, w (A v) = 0 := by
  -- TODO (step 2): needs the induction on `dim V` sketched in the note
  -- (§5.1): diagonalise a nonzero `A ∈ E`, and use that `det (A t + B) ≡ 0`
  -- forces the complementary block of every `B ∈ E` to be singular.
  -- The diagonalisation step is the hard part in Lean (it passes through
  -- an eigenvalue over an extension / the algebraic closure).
  sorry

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

/-- Theorem 2.1 (Dasgupta–Kakde 2024): the Structural Rank Conjecture
implies the Matrix Coefficient Conjecture. -/
theorem src_implies_mcc :
    StructuralRankConjecture → MatrixCoefficientConjecture := by
  intro hSRC n M hM hdet
  -- TODO (step 2): needs the argument in the note (§5.1). Write
  -- `M = Σ Mᵢ λᵢ` with `λᵢ` a ℚ-basis of the span of the entries of `M`
  -- and `Mᵢ ∈ Mₙ(ℚ)`; let `E` be the ℚ-span of the `Mᵢ`. SRC says the
  -- generic matrix has rank `< n`, so every element of `E` is singular;
  -- `roy_linear_algebra_lemma` then gives `w, v` annihilating all of `E`,
  -- in particular `wᵀ M v = 0`.
  sorry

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
