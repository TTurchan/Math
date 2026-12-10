import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-!
# Roy's equivalences: weak Schanuel ⟺ Structural Rank, full Schanuel ⟺ small-value

Source (taken as given; the primary literature was NOT re-read for this file):
`~/workspace/transcendence/analysis-roy-matrix.md` (2026-11-13), §§0–1, 4.
Backlog: `~/workspace/lean-formalization/BACKLOG.md` §1F, rank 15 (column (b)).

Structural rank is defined here by the generic matrix (Dasgupta 2023,
Introduction, Conj. 1.3; restated as Conj. 1.1 in Dasgupta–Kakde 2024,
arXiv:2408.08178). An earlier version of this file used a matching /
permutation formulation (`matchingStructuralRank`); that formulation is
NOT equivalent to the generic-matrix definition, and the Structural Rank
Conjecture stated with it is FALSE — proved in `DasguptaKakde.lean`
(`matchingStructuralRankConjecture_false`, wave 19). The old definitions
are kept below, renamed, as a record of the falsity.

## Contents

* `logAlgebraic` (ℒ): the ℚ-vector space of logarithms of algebraic numbers.
* `genericMatrix`, `genericRank`: the generic matrix `M_x = Σ Mᵢ xᵢ` and its
  rank over `ℚ(x₁,…,xᵣ)`; `StructuralRankConjecture` (SRC) in the
  decomposition-quantified form of Dasgupta–Kakde 2024, Conj. 1.1.
* `matchingStructuralRank`, `MatchingStructuralRankConjecture`: the OLD
  matching/permutation formulation — recorded as FALSE, see above.
* `WeakSchanuel`, `FullSchanuel`, `SmallValueConjecture`,
  `GeometricWeakSchanuel` — all OPEN as statements.
* Proved equivalences (statements only; proofs need Roy's papers):
  Roy 1995 Thm 1.5 (SRC ⟺ weak Schanuel), Roy 2001 (small-value ⟺ full
  Schanuel), the geometric form (Conj 5.7) ⟺ weak Schanuel, and the one-pair
  lemma (small-value property for `(y, α)` ⟺ `α * e^{-y}` a root of unity).

## Caveats carried over from the note (recorded, not re-verified)

* The matching formulation of structural rank (size of a largest set of
  nonzero entries with distinct rows and columns) is NOT equivalent to the
  generic-matrix definition: the note's own skew-symmetric example
  (`analysis-roy-matrix.md`, §1.1) refutes the equality, and the SRC stated
  with the matching formulation is proved false in `DasguptaKakde.lean`
  (`matchingStructuralRankConjecture_false`). The matching definitions are
  kept below, renamed, only as a record of the falsity.
* The small-value parameter window uses powers of `N` (`N^{t₀}`, `N^{s₀}`,
  `e^{-N^u}`) and the ceiling `u < ½(1 + t₀ + t₁)`, confirmed by Kirby
  Conj. 1.10 and Waldschmidt AWS Lecture 5, Conj. 5.5. An earlier draft of
  the note had products (`N·t₀`) and no factor `½`; those were wrong.
* The proof sketch for Roy 2001 (small-value ⟺ full SC) is reconstructed
  from Waldschmidt's and Kirby's summaries, not verified line-by-line
  against Roy 2001a (paywalled).
* The one-pair lemma mechanism: `(b) ⟹ (a)` is a transcendence criterion
  with multiplicities (Laurent–Roy) — the window `u > max{s₀, s₁ + t₁}` is
  exactly what makes the upper bound `e^{-N^u}` beat the Liouville lower
  bound, forcing vanishing, and a zero estimate then forces the subgroup,
  hence the root-of-unity conclusion. `(a) ⟹ (b)` is a Siegel-lemma
  interpolation construction in the torsion case.

## Status

The file compiles. Inventory: 4 sorries (`roy_1995_thm_1_5`,
`one_pair_small_value_iff_root_of_unity`,
`roy_2001_small_value_iff_schanuel`,
`geometric_weak_schanuel_iff_weak_schanuel`). Every `sorry` below carries a
`-- TODO (step 2):` comment naming what is missing. The proved content is
the Valiant-lemma build (`mvPolynomial_divByVar`,
`matrix_factorization_rectangular`, `valiant_matrix_induction`,
`polynomial_eq_det_of_linear_matrix`) and the definitions themselves.
-/

/-- ℒ: the ℚ-vector space of logarithms of algebraic numbers,
`{x ∈ ℂ : eˣ ∈ ℚ̄}`. -/
noncomputable def logAlgebraic : Submodule ℚ ℂ :=
  Submodule.span ℚ {x | ∃ α : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧ Complex.exp x = α}

/-- ℒ + ℚ, the coefficient space for the Structural Rank Conjecture. -/
noncomputable def logAlgebraicPlusRat : Submodule ℚ ℂ :=
  logAlgebraic ⊔ Submodule.span ℚ {(1 : ℂ)}

/-- The generic matrix of a decomposition `M = Σ k ∈ s, (Ms k) * b k`: the
matrix `Σ k, C (Ms k i j) * X k` of multivariate polynomials in the
indeterminates indexed by `s`. -/
noncomputable def genericMatrix {m n : ℕ} {ι : Type*} (s : Finset ι)
    (Ms : ι → Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) (MvPolynomial ↥s ℚ) :=
  fun i j => ∑ k : ↥s, MvPolynomial.C (Ms k i j) * MvPolynomial.X k

/-- The generic rank of a decomposition: the rank of the generic matrix over
the field of rational functions `ℚ(x_k : k ∈ s)`, realised here as
`FractionRing (MvPolynomial ↥s ℚ)` (the multivariate `RatFunc`). -/
noncomputable def genericRank {m n : ℕ} {ι : Type*} (s : Finset ι)
    (Ms : ι → Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Matrix.rank ((genericMatrix s Ms).map
    (algebraMap (MvPolynomial ↥s ℚ) (FractionRing (MvPolynomial ↥s ℚ))))

/-- Conjecture 1.3 (Structural Rank Conjecture, SRC; Dasgupta 2023).
The rank of any matrix over `ℒ + ℚ` is equal to its structural rank, where
structural rank is the rank of the generic matrix `M_x = Σᵢ Mᵢ xᵢ` over
`ℚ(x₁,…,xᵣ)`, for a decomposition `M = Σᵢ Mᵢ λᵢ` with the `λᵢ`
ℚ-linearly independent (Dasgupta 2023, Introduction, Conj. 1.3; restated
as Conj. 1.1 in Dasgupta–Kakde 2024, arXiv:2408.08178). Stated here in the
decomposition-quantified form of DK 2024 Conj. 1.1: the equality must hold
for every ℚ-independent decomposition, which bakes in the independence of
the generic rank from the chosen decomposition.

Why the generic rank does not depend on the decomposition: for any two
ℚ-independent decompositions `M = Σ_k M_k b_k = Σ_j N_j c_j`, the ℚ-spans
of the coefficient matrices agree. One inclusion: writing each `c_j` in a
ℚ-basis of `ℂ` extending the `b_k`, the components outside `span_ℚ{b_k}`
must cancel (the `b_k` are ℚ-independent), leaving each `M_k` as a
ℚ-combination of the `N_j`; the other inclusion is symmetric (in
coordinates: the coordinate vectors of the `c_j` in the `b`-basis are
ℚ-independent and lie in the span of the entry-coordinate vectors, and a
dual functional exhibits each `N_j` as a ℚ-combination of the `M_k`).
Hence the two generic matrices have the same set of ℚ-linear combinations,
and the generic rank equals the maximum rank over ℚ-specialisations (a
minor is a nonzero polynomial iff it is nonzero at some rational point,
over the infinite field ℚ), so both decompositions give the same generic
rank. Unused terms (`M_k = 0`) contribute nothing. This is a theorem, not
proved here. (Warning: the `λᵢ` need not lie in, or span, the ℚ-span of
the entries of `M` — e.g. `M = [λ₁ + λ₂]` with `M₁ = M₂ = [1]` — so the
independence does not go through the entry span.)

For the wave-19 counterexample `M = !![log 2, log 2; log 2, log 2]`, the
generic matrix for the decomposition with `s = {⋆}`, `M_⋆ = J` (all-ones)
is `x₁ • J`, of rank 1, matching `M.rank = 1`: the new SRC is NOT refuted
by that matrix. The matching formulation it refuted is recorded below as
`MatchingStructuralRankConjecture`, proved false in `DasguptaKakde.lean`. -/
-- OPEN: equivalent to weak Schanuel (Roy 1995, Thm 1.5 below); open.
def StructuralRankConjecture : Prop :=
  ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℂ),
    (∀ i j, M i j ∈ logAlgebraicPlusRat) →
    ∀ {ι : Type*} (s : Finset ι) (Ms : ι → Matrix (Fin m) (Fin n) ℚ)
      (b : ι → ℂ),
      (∀ k, b k ∈ logAlgebraicPlusRat) → LinearIndependent ℚ b →
      (∀ i j, M i j = ∑ k ∈ s, (Ms k i j : ℂ) * b k) →
      M.rank = genericRank s Ms

/-- Sanity check: for the wave-19 counterexample matrix
`M = !![log 2, log 2; log 2, log 2]`, the generic rank of the one-term
decomposition with the all-ones coefficient matrix is 1, matching `M.rank`. -/
theorem genericRank_counterexample :
    genericRank (Finset.univ : Finset (Fin 1)) (fun _ => !![1, 1; 1, 1]) = 1 := by
  have hc : (algebraMap (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)
      (FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)))
      (MvPolynomial.X ⟨0, Finset.mem_univ 0⟩) ≠ 0 := by
    have h := (IsFractionRing.injective
      (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)
      (FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ))).ne
      (MvPolynomial.X_ne_zero (R := ℚ) (σ := ↥(Finset.univ : Finset (Fin 1)))
        ⟨0, Finset.mem_univ 0⟩)
    rwa [map_zero] at h
  have hmat : ((genericMatrix (Finset.univ : Finset (Fin 1))
      (fun _ => !![1, 1; 1, 1])).map
      (algebraMap (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)
        (FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ))))
      = Matrix.vecMulVec (fun _ : Fin 2 => (1 : FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)))
        (fun _ : Fin 2 => (algebraMap (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)
          (FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)))
          (MvPolynomial.X ⟨0, Finset.mem_univ 0⟩)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [genericMatrix, Matrix.vecMulVec]
  rw [genericRank, hmat]
  apply le_antisymm
  · exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.rank, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
      Module.finrank_pos_iff]
    refine ⟨⟨0, ⟨(Matrix.vecMulVec (fun _ : Fin 2 => (1 : FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)))
        (fun _ : Fin 2 => (algebraMap (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)
          (FractionRing (MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℚ)))
          (MvPolynomial.X ⟨0, Finset.mem_univ 0⟩))).mulVecLin
        (Pi.single 0 1), ⟨Pi.single 0 1, rfl⟩⟩, ?_⟩⟩
    intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [Matrix.mulVecLin, Matrix.mulVec, Matrix.vecMulVec] at h0
    exact hc h0.symm

/-- The OLD matching formulation of structural rank: the largest `k` for
which there are injective maps `f : Fin k → Fin m` and `g : Fin k → Fin n`
such that all the entries `M (f i) (g i)` are nonzero. That is, the size of
a largest matching in the bipartite graph of nonzero entries of `M`. The
set of such `k` is bounded by `min m n`, so `sSup` is the maximum.

This is NOT the definition in Dasgupta 2023 / the note (the rank of the
generic matrix `M_x = Σ Mᵢ xᵢ` over `ℚ(x₁,…,xᵣ)`); the SRC stated with
this matching formulation is FALSE — proved in `DasguptaKakde.lean` as
`matchingStructuralRankConjecture_false`. Kept only as a record. -/
noncomputable def matchingStructuralRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℕ :=
  sSup {k : ℕ | ∃ f : Fin k → Fin m, ∃ g : Fin k → Fin n,
    Function.Injective f ∧ Function.Injective g ∧ ∀ i, M (f i) (g i) ≠ 0}

/-- The OLD matching formulation of the Structural Rank Conjecture: the rank
of any matrix over `ℒ + ℚ` is equal to its matching structural rank.
FALSE as stated — proved in `DasguptaKakde.lean`
(`matchingStructuralRankConjecture_false`): for
`M = !![log 2, log 2; log 2, log 2]` the matching rank is 2 while the true
rank is 1. Kept only as a record; the live SRC is `StructuralRankConjecture`
above, in the generic-matrix form. -/
-- FALSE: see `matchingStructuralRankConjecture_false` in `DasguptaKakde.lean`.
def MatchingStructuralRankConjecture : Prop :=
  ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℂ),
    (∀ i j, M i j ∈ logAlgebraicPlusRat) →
    M.rank = matchingStructuralRank M

/-- Weak Schanuel (the logarithm case of Schanuel's conjecture): if
`y₁,…,yₙ ∈ ℒ` are ℚ-linearly independent then they are algebraically
independent over ℚ, i.e. `trdeg_ℚ ℚ(y₁,…,yₙ) = n`. Stated here via
`AlgebraicIndependent`, which is the `trdeg = n` content. -/
-- OPEN: not known even for `n = 2` (log 2, log 3); not even known whether
-- `(log 2)(log 3)` is transcendental.
def WeakSchanuel : Prop :=
  ∀ (n : ℕ) (y : Fin n → ℂ),
    (∀ i, y i ∈ logAlgebraic) → LinearIndependent ℚ y →
    AlgebraicIndependent ℚ y

/-- Full Schanuel's conjecture: if `z₁,…,zₙ ∈ ℂ` are ℚ-linearly
independent then `trdeg_ℚ ℚ(z₁,…,zₙ, e^{z₁},…,e^{zₙ}) ≥ n`. Stated
here as: the field generated by the `zᵢ` and the `e^{zᵢ}` contains `n`
algebraically independent elements. -/
-- OPEN: open even for `n = 2`. The case `n = 1` is Hermite–Lindemann.
def FullSchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ),
    LinearIndependent ℚ z →
    ∃ t : Fin n → ℂ, AlgebraicIndependent ℚ t ∧
      ∀ i, t i ∈ Algebra.adjoin ℚ (Set.range z ∪ Set.range fun j => Complex.exp (z j))

/-- The derivation `D = ∂/∂X₀ + X₁ ∂/∂X₁` on `ℤ[X₀, X₁]`, from Roy's
small-value conjecture. Under `z ↦ (z, e^z)`, `d/dz P(z, e^z) = (DP)(z, e^z)`,
so `D^ℓ P` at a subgroup point is the `ℓ`-th derivative of the exponential
polynomial `P(z, e^z)` there. -/
noncomputable def royDeriv (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.pderiv 0 P + MvPolynomial.X 1 * MvPolynomial.pderiv 1 P

/-- The height of a polynomial: the maximum absolute value of its
coefficients (as a real number). -/
noncomputable def polyHeight (P : MvPolynomial (Fin 2) ℤ) : ℝ :=
  if h : P.support.Nonempty then
    P.support.sup' h fun s => |(P.coeff s : ℝ)|
  else 0

/-- Roy's small-value property for a `k`-tuple: for all sufficiently large
`N` there is a nonzero `P_N ∈ ℤ[X₀, X₁]` of partial degrees `≤ N^{t₀}`,
`≤ N^{t₁}` and height `≤ e^N` with `|(D^ℓ P_N)(Σ mⱼyⱼ, ∏ αⱼ^{mⱼ})| ≤ e^{-N^u}`
for all `ℓ ≤ N^{s₀}` and `max mⱼ ≤ N^{s₁}`. -/
def SmallValueProperty (k : ℕ) (y : Fin k → ℂ) (α : Fin k → ℂ)
    (s₀ s₁ t₀ t₁ u : ℝ) : Prop :=
  Filter.Eventually (fun N : ℕ =>
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (MvPolynomial.degreeOf 0 P : ℝ) ≤ (N : ℝ) ^ t₀ ∧
      (MvPolynomial.degreeOf 1 P : ℝ) ≤ (N : ℝ) ^ t₁ ∧
      polyHeight P ≤ Real.exp N ∧
      ∀ (ℓ : ℕ) (m : Fin k → ℕ),
        (ℓ : ℝ) ≤ (N : ℝ) ^ s₀ → (∀ j, (m j : ℝ) ≤ (N : ℝ) ^ s₁) →
        ‖MvPolynomial.eval₂ (Int.castRingHom ℂ)
          ![∑ j, (m j : ℂ) * y j, ∏ j, α j ^ m j] (royDeriv^[ℓ] P)‖
          ≤ Real.exp (-(N : ℝ) ^ u)) Filter.atTop

/-- Conjecture 5.5 (Roy 2001; Kirby Conj. 1.10): in the parameter window
`max{1, t₀, 2t₁} < min{s₀, 2s₁}` and `max{s₀, s₁ + t₁} < u < ½(1 + t₀ + t₁)`,
whenever `y₁,…,yₖ` are ℚ-linearly independent, the `αⱼ` nonzero, and the
small-value property above holds, then `trdeg_ℚ(y₁,…,yₖ, α₁,…,αₖ) ≥ k`
(stated here as: the field they generate contains `k` algebraically
independent elements). -/
-- OPEN: equivalent to full Schanuel (Roy 2001 below); proving it IS proving SC.
def SmallValueConjecture : Prop :=
  ∀ (k : ℕ) (y : Fin k → ℂ) (α : Fin k → ℂ),
    LinearIndependent ℚ y → (∀ j, α j ≠ 0) →
    ∀ (s₀ s₁ t₀ t₁ u : ℝ),
      max 1 (max t₀ (2 * t₁)) < min s₀ (2 * s₁) →
      max s₀ (s₁ + t₁) < u → u < (1 + t₀ + t₁) / 2 →
      SmallValueProperty k y α s₀ s₁ t₀ t₁ u →
      ∃ t : Fin k → ℂ, AlgebraicIndependent ℚ t ∧
        ∀ i, t i ∈ Algebra.adjoin ℚ (Set.range y ∪ Set.range α)

/-- The one-pair small-value property: the `k = 1` case of
`SmallValueProperty`, for a single pair `(y, α)`. -/
def OnePairSmallValue (y α : ℂ) (s₀ s₁ t₀ t₁ u : ℝ) : Prop :=
  SmallValueProperty 1 ![y] ![α] s₀ s₁ t₀ t₁ u

/-- The geometric form of weak Schanuel (Roy 1995; Waldschmidt AWS 2008,
Conj. 5.7): for any algebraic subvariety `V ⊆ ℂⁿ` defined over `ℚ̄`
(here: the common zero set of a set of polynomials with algebraic
coefficients), every point of `V ∩ ℒⁿ` lies on a (ℚ-)linear subspace
`E ⊆ V`. -/
-- OPEN: equivalent to weak Schanuel / SRC; this is the geometric form, not full SC.
def GeometricWeakSchanuel : Prop :=
  ∀ (n : ℕ) (V : Set (Fin n → ℂ)),
    (∃ S : Set (MvPolynomial (Fin n) ℂ),
      (∀ P ∈ S, ∀ s ∈ P.support, IsAlgebraic ℚ (P.coeff s)) ∧
      V = {x | ∀ P ∈ S, MvPolynomial.eval x P = 0}) →
    ∀ x ∈ V, (∀ i, x i ∈ logAlgebraic) →
      ∃ E : Submodule ℚ (Fin n → ℂ), x ∈ E ∧ ∀ y ∈ E, y ∈ V

/-- `divByVar` (piece (1) of the Valiant-lemma build): every multivariate
polynomial is its constant term plus a sum of `X k` times a polynomial of
total degree at most `deg P - 1`. Each monomial of `P` is assigned to the
least variable occurring in it, so no monomial is counted twice. -/
theorem mvPolynomial_divByVar {σ : Type*} [CommRing R] [Fintype σ] [LinearOrder σ]
    (P : MvPolynomial σ R) :
    ∃ R_ : σ → MvPolynomial σ R,
      P = MvPolynomial.C (P.coeff 0) +
          ∑ k, MvPolynomial.X k * R_ k ∧
        ∀ k, (R_ k).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine ⟨fun k => ∑ s ∈ P.support.filter
      (fun s => s ≠ 0 ∧ k ∈ s.support ∧ ∀ j < k, j ∉ s.support),
      MvPolynomial.monomial (s - Finsupp.single k 1) (P.coeff s), ?_, ?_⟩
  · -- Equality, by comparing coefficients.
    ext t
    have hsub : ∀ (k : σ) {s : σ →₀ ℕ}, k ∈ s.support → k ∈ t.support →
        s - Finsupp.single k 1 = t - Finsupp.single k 1 → s = t := by
      intro k s hs ht h
      have hs' : Finsupp.single k 1 ≤ s := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      have ht' : Finsupp.single k 1 ≤ t := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht)
      calc s = s - Finsupp.single k 1 + Finsupp.single k 1 :=
            (tsub_add_cancel_of_le hs').symm
        _ = t - Finsupp.single k 1 + Finsupp.single k 1 := by rw [h]
        _ = t := tsub_add_cancel_of_le ht'
    have hcoeff : ∀ k : σ, (MvPolynomial.X k *
        (∑ s ∈ P.support.filter
          (fun s : σ →₀ ℕ => s ≠ 0 ∧ k ∈ s.support ∧ ∀ j < k, j ∉ s.support),
          MvPolynomial.monomial (s - Finsupp.single k 1) (P.coeff s))).coeff t =
        if t ≠ 0 ∧ k ∈ t.support ∧ ∀ j < k, j ∉ t.support then P.coeff t else 0 := by
      intro k
      rw [MvPolynomial.coeff_X_mul']
      by_cases hkt : k ∈ t.support
      · rw [ite_eq_left hkt, MvPolynomial.coeff_sum]
        have hsum : (∑ s ∈ P.support.filter
            (fun s : σ →₀ ℕ => s ≠ 0 ∧ k ∈ s.support ∧ ∀ j < k, j ∉ s.support),
            (MvPolynomial.monomial (s - Finsupp.single k 1) (P.coeff s)).coeff
              (t - Finsupp.single k 1))
            = ∑ s ∈ P.support.filter
            (fun s : σ →₀ ℕ => s ≠ 0 ∧ k ∈ s.support ∧ ∀ j < k, j ∉ s.support),
            (if s = t then P.coeff s else 0) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [MvPolynomial.coeff_monomial]
          have hs' := (Finset.mem_filter.mp hs).2
          by_cases hst : s = t
          · subst hst; simp
          · have hne : s - Finsupp.single k 1 ≠ t - Finsupp.single k 1 :=
              fun he => hst (hsub k hs'.2.1 hkt he)
            rw [ite_eq_right hne, ite_eq_right hst]
        rw [hsum, Finset.sum_ite_eq']
        by_cases hc : P.coeff t = 0
        · simp [hc]
        · simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, ne_eq, hc,
          not_false_eq_true, true_and]
      · rw [ite_eq_right hkt]
        simp [hkt]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C, hcoeff]
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · rw [ite_eq_right (fun h => ht0 h.symm)]
      have hne : t.support.Nonempty := Finsupp.support_nonempty_iff.mpr ht0
      have hk0mem : t.support.min' hne ∈ t.support := Finset.min'_mem _ _
      have hk0min : ∀ j < t.support.min' hne, j ∉ t.support := by
        intro j hj hjmem
        exact absurd (Finset.min'_le _ _ hjmem) (not_le_of_gt hj)
      have hiff : ∀ k : σ, (t ≠ 0 ∧ k ∈ t.support ∧ ∀ j < k, j ∉ t.support) ↔
          k = t.support.min' hne := by
        intro k
        constructor
        · rintro ⟨-, hkmem, hkmin⟩
          by_contra hne'
          have hle : t.support.min' hne ≤ k := Finset.min'_le _ _ hkmem
          have hlt : t.support.min' hne < k := lt_of_le_of_ne hle (Ne.symm hne')
          exact hkmin _ hlt hk0mem
        · rintro rfl
          exact ⟨ht0, hk0mem, hk0min⟩
      have hsum2 : (∑ k, if t ≠ 0 ∧ k ∈ t.support ∧ ∀ j < k, j ∉ t.support
          then P.coeff t else 0)
          = ∑ k, if k = t.support.min' hne then P.coeff t else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [hiff k]
      rw [hsum2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), zero_add]
  · -- Degree bound.
    intro k
    apply MvPolynomial.totalDegree_finsetSum_le
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    have hsP := (Finset.mem_filter.mp hs).1
    have hsk : 1 ≤ s k :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs'.2.1)
    calc (MvPolynomial.monomial (s - Finsupp.single k 1) (P.coeff s)).totalDegree
        ≤ (s - Finsupp.single k 1).sum (fun _ e => e) :=
          MvPolynomial.totalDegree_monomial_le _ _
      _ = s.sum (fun _ e => e) - 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
            Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rw [Finset.sum_congr rfl (g := fun i => s i - Finsupp.single k 1 i)
            (fun i _ => Finsupp.tsub_apply s (Finsupp.single k 1) i)]
          simp only [Finsupp.single_apply]
          rw [Finset.sum_tsub_distrib]
          · have h1 : (∑ i, (if k = i then (1 : ℕ) else 0)) = 1 := by
              rw [Finset.sum_ite_eq]
              simp
            rw [h1]
          · intro i _
            by_cases hik : i = k
            · subst hik
              simpa using hsk
            · rw [ite_eq_right (fun h : k = i => hik h.symm)]
              exact Nat.zero_le _
      _ ≤ P.totalDegree - 1 :=
          Nat.sub_le_sub_right (MvPolynomial.le_totalDegree hsP) 1

/-- Lemma 4.14 (Dasgupta 2023 §4C; piece (2) of the Valiant-lemma build):
a square matrix `M` of polynomials of total degree `≤ d` factors as `M = A * B`
with `A` of size `m × (m + n * m)` whose entries have total degree `≤ 1`
(constants in the first `m` columns, single variables in the rest) and `B`
of size `(m + n * m) × m` whose entries have total degree `≤ d - 1`.
Each entry `M i j` is split by `mvPolynomial_divByVar` into its constant term
plus `∑ k, X k * R i j k`; the first `m` columns of `A` carry the constants,
the remaining `n * m` columns carry the variables, and `B` stacks the
identity over the remainders. -/
theorem matrix_factorization_rectangular
    {k : Type*} [CommRing k] {m n d : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k))
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    ∃ (A : Matrix (Fin m) (Fin (m + n * m)) (MvPolynomial (Fin n) k))
      (B : Matrix (Fin (m + n * m)) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, (A i j).totalDegree ≤ 1) ∧
      (∀ i j, (B i j).totalDegree ≤ d - 1) ∧
      A * B = M := by
  choose R hR hdeg using fun i j => mvPolynomial_divByVar (M i j)
  have hX : ∀ s : Fin n, (MvPolynomial.X s : MvPolynomial (Fin n) k).totalDegree ≤ 1 := by
    intro s
    have h := MvPolynomial.totalDegree_monomial_le (σ := Fin n) (R := k)
      (Finsupp.single s 1) (1 : k)
    rw [Finsupp.sum_single_index (by simp)] at h
    exact h
  have hC : ∀ (i l : Fin m), (MvPolynomial.C ((M i l).coeff 0) :
      MvPolynomial (Fin n) k).totalDegree ≤ 1 := by
    intro i l
    have h := MvPolynomial.totalDegree_C (σ := Fin n) (R := k) ((M i l).coeff 0)
    omega
  set A : Matrix (Fin m) (Fin (m + n * m)) (MvPolynomial (Fin n) k) :=
    fun i j => Fin.addCases (motive := fun _ => MvPolynomial (Fin n) k)
      (fun l => MvPolynomial.C ((M i l).coeff 0))
      (fun l => if (finProdFinEquiv.symm l).2 = i then
        MvPolynomial.X (finProdFinEquiv.symm l).1 else 0) j with hA
  set B : Matrix (Fin (m + n * m)) (Fin m) (MvPolynomial (Fin n) k) :=
    fun j i => Fin.addCases (motive := fun _ => MvPolynomial (Fin n) k)
      (fun l => if l = i then 1 else 0)
      (fun l => R (finProdFinEquiv.symm l).2 i (finProdFinEquiv.symm l).1) j with hB
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j
    rw [hA]
    induction j using Fin.addCases with
    | left l =>
      simp only [Fin.addCases_left]
      exact hC i l
    | right l =>
      simp only [Fin.addCases_right]
      by_cases h : (finProdFinEquiv.symm l).2 = i
      · rw [ite_eq_left h]
        exact hX _
      · rw [ite_eq_right h]
        simp [MvPolynomial.totalDegree_zero]
  · intro j i
    rw [hB]
    induction j using Fin.addCases with
    | left l =>
      simp only [Fin.addCases_left]
      by_cases h : l = i
      · rw [ite_eq_left h]
        simp [MvPolynomial.totalDegree_one]
      · rw [ite_eq_right h]
        simp [MvPolynomial.totalDegree_zero]
    | right l =>
      simp only [Fin.addCases_right]
      exact le_trans (hdeg _ _ _) (Nat.sub_le_sub_right (hM _ _) 1)
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [hA, hB, Fin.addCases_left, Fin.addCases_right]
    have h1 : (∑ l : Fin m, MvPolynomial.C ((M i l).coeff 0) *
          (if l = j then (1 : MvPolynomial (Fin n) k) else 0))
        = MvPolynomial.C ((M i j).coeff 0) := by
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, mul_one]
      · intro l _ hlj
        rw [ite_eq_right hlj, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have h2 : (∑ l : Fin (n * m), (if (finProdFinEquiv.symm l).2 = i then
            MvPolynomial.X (finProdFinEquiv.symm l).1 else 0) *
          R (finProdFinEquiv.symm l).2 j (finProdFinEquiv.symm l).1)
        = ∑ k : Fin n, MvPolynomial.X k * R i j k := by
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m =>
        (if p.2 = i then MvPolynomial.X p.1 else 0) * R p.2 j p.1)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro i' _ hii'
        rw [ite_eq_right hii', zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [h1, h2, ← hR i j]

/-- Strengthened induction T(d) (piece (3) of the Valiant-lemma build):
every square matrix of polynomials of total degree `≤ d` has the same
determinant as some square matrix of linear forms (total degree `≤ 1`).
The induction step factors `M = A * B` (piece (2)), then uses the
block-determinant identity `det (A * B) = det [[I, B], [-A, 0]]` to
replace `M` by the larger square matrix `[[I, B], [-A, 0]]`, whose
entries have degree `≤ d - 1`, and applies the induction hypothesis.
The block matrix is transported from `Fin s ⊕ Fin m` to `Fin (s + m)`
via `finSumFinEquiv`. -/
theorem valiant_matrix_induction {k : Type*} [CommRing k] {n : ℕ} :
    ∀ d : ℕ, ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, (M i j).totalDegree ≤ d) →
      ∃ (s : ℕ) (N : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) k)),
        (∀ i j, (N i j).totalDegree ≤ 1) ∧ N.det = M.det := by
  intro d
  induction d with
  | zero =>
    intro m M hM
    exact ⟨m, M, fun i j => le_trans (hM i j) (Nat.zero_le 1), rfl⟩
  | succ d ih =>
    intro m M hM
    by_cases hd : d + 1 ≤ 1
    · exact ⟨m, M, fun i j => le_trans (hM i j) hd, rfl⟩
    · have hd1 : 1 ≤ d := by omega
      obtain ⟨A, B, hA, hB, hAB⟩ := matrix_factorization_rectangular M hM
      have hB' : ∀ i j, (B i j).totalDegree ≤ d := fun i j => by
        have h := hB i j
        omega
      set F := Matrix.fromBlocks (1 : Matrix (Fin (m + n * m)) (Fin (m + n * m))
          (MvPolynomial (Fin n) k))
          B (-A) (0 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)) with hF
      set C := Matrix.reindex finSumFinEquiv finSumFinEquiv F with hC
      have hCdeg : ∀ i j, (C i j).totalDegree ≤ d := by
        intro i j
        induction i using Fin.addCases with
        | left a =>
          induction j using Fin.addCases with
          | left b =>
            simp only [hC, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, hF, Matrix.fromBlocks_apply₁₁]
            by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
          | right b =>
            simp only [hC, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
              hF, Matrix.fromBlocks_apply₁₂]
            exact hB' a b
        | right a =>
          induction j using Fin.addCases with
          | left b =>
            simp only [hC, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
              hF, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
              MvPolynomial.totalDegree_neg]
            exact le_trans (hA a b) hd1
          | right b =>
            simp only [hC, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_natAdd, hF, Matrix.fromBlocks_apply₂₂]
            simp
      have hCdet : C.det = M.det := by
        rw [hC, Matrix.det_reindex_self, hF]
        have hmul : Matrix.fromBlocks
              (1 : Matrix (Fin (m + n * m)) (Fin (m + n * m)) (MvPolynomial (Fin n) k)) B (-A)
              (0 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)) *
            Matrix.fromBlocks
              (1 : Matrix (Fin (m + n * m)) (Fin (m + n * m)) (MvPolynomial (Fin n) k)) (-B)
              (0 : Matrix (Fin m) (Fin (m + n * m)) (MvPolynomial (Fin n) k))
              (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)) =
            Matrix.fromBlocks
              (1 : Matrix (Fin (m + n * m)) (Fin (m + n * m)) (MvPolynomial (Fin n) k))
              (0 : Matrix (Fin (m + n * m)) (Fin m) (MvPolynomial (Fin n) k)) (-A) (A * B) := by
          rw [Matrix.fromBlocks_multiply]
          refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp
        have hdet := congrArg Matrix.det hmul
        rw [Matrix.det_mul] at hdet
        have hE : (Matrix.fromBlocks
              (1 : Matrix (Fin (m + n * m)) (Fin (m + n * m)) (MvPolynomial (Fin n) k)) (-B)
              (0 : Matrix (Fin m) (Fin (m + n * m)) (MvPolynomial (Fin n) k))
              (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k))).det = 1 := by
          rw [Matrix.det_fromBlocks_zero₂₁]
          simp
        have hFdet : (Matrix.fromBlocks
              (1 : Matrix (Fin (m + n * m)) (Fin (m + n * m)) (MvPolynomial (Fin n) k))
              (0 : Matrix (Fin (m + n * m)) (Fin m) (MvPolynomial (Fin n) k)) (-A) (A * B)).det
            = (A * B).det := by
          rw [Matrix.det_fromBlocks_zero₁₂]
          simp
        rw [hFdet, hE, mul_one] at hdet
        rw [hdet, hAB]
      obtain ⟨s', N, hN, hNdet⟩ := ih C hCdeg
      exact ⟨s', N, hN, by rw [hNdet, hCdet]⟩

/-- Lemma 4.13 (Roy; cf. Valiant 1979): every polynomial is the determinant
of a square matrix whose entries are linear forms (total degree `≤ 1`).
This is the engine of the hard direction of Roy 1995: a polynomial relation
among logarithms becomes a rank drop of a matrix of linear forms. -/
theorem polynomial_eq_det_of_linear_matrix
    {k : Type*} [CommRing k] {n : ℕ} (P : MvPolynomial (Fin n) k) :
    ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, MvPolynomial.totalDegree (N i j) ≤ 1) ∧ N.det = P := by
  obtain ⟨s, N, hN, hdet⟩ := valiant_matrix_induction (d := P.totalDegree)
    (!![P] : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin n) k)) (by
      intro i j
      fin_cases i
      fin_cases j
      simp)
  exact ⟨s, N, hN, by rw [hdet]; exact Matrix.det_fin_one_of P⟩

/-- Theorem 1.5 (Roy 1995, Acta Math. 175, 49–73; proof reproduced in
Dasgupta 2023, §4C, Thm 4.11, Lemmas 4.12–4.15): the Structural Rank
Conjecture is equivalent to weak Schanuel. -/
theorem roy_1995_thm_1_5 : StructuralRankConjecture ↔ WeakSchanuel := by
  -- TODO (step 2): needs Roy 1995. Easy direction (weak SC ⟹ SRC) is a
  -- determinant/minor argument, but it is NOT closed here; the missing steps are:
  -- (a) basis-form reduction: weak SC gives algebraic independence only for
  --     ℚ-independent families in ℒ, while SRC quantifies over decompositions
  --     with coefficients in ℒ + ℚ (rational parts allowed: e.g. λ₁ = ℓ+1,
  --     λ₂ = 2ℓ+1 are ℚ-independent but satisfy the relation
  --     λ₂ - 2λ₁ + 1 = 0, so they are NOT algebraically independent). The
  --     minor argument needs the decomposition in a form with at most one
  --     rational coefficient (a ℚ-basis of the entry span, with the ℒ-part
  --     ℚ-independent), or an equivalent homogeneity argument; this
  --     reduction is not proved here.
  -- (b) minor transfer: if the generic matrix has rank r, some r×r minor is
  --     a nonzero polynomial P, and P(λ) ≠ 0 by algebraic independence of
  --     the (reduced) coefficient family — this needs the MvPolynomial
  --     evaluation / submatrix-determinant API glue, and (a).
  -- (c) rank ≤ generic rank: every (r+1)×(r+1) minor of the generic matrix
  --     is the zero polynomial, hence vanishes at λ, so rank M ≤ r.
  -- Hard direction (SRC ⟹ weak SC) uses `polynomial_eq_det_of_linear_matrix`:
  -- a relation `P(c₁,…,cₙ) = 0` gives a singular matrix over `ℒ + ℚ`, and
  -- SRC forces the homogenised generic determinant to vanish. Out of scope.
  sorry

/-- The one-pair lemma (Waldschmidt Part 8, slide 46; Heidelberg slide 53):
for a single pair `(y, α)`, in Roy's parameter window, the small-value
property holds iff `α * e^{-y}` is a root of unity — i.e. iff `y` is, up to
a root of unity, a logarithm of `α`. -/
theorem one_pair_small_value_iff_root_of_unity
    (y α : ℂ) (hα : α ≠ 0) (s₀ s₁ t₀ t₁ u : ℝ)
    (hwin₁ : max 1 (max t₀ (2 * t₁)) < min s₀ (2 * s₁))
    (hwin₂ : max s₀ (s₁ + t₁) < u) (hwin₃ : u < (1 + t₀ + t₁) / 2) :
    OnePairSmallValue y α s₀ s₁ t₀ t₁ u ↔
      ∃ n : ℕ, 0 < n ∧ (α * Complex.exp (-y)) ^ n = 1 := by
  -- TODO (step 2): needs Roy 2001 / Laurent–Roy. (b) ⟹ (a): the window
  -- `u > max{s₀, s₁ + t₁}` makes `e^{-N^u}` beat the Liouville lower bound,
  -- so all values vanish, and a zero estimate (Philippon / Masser–Wüstholz
  -- type) forces a translate of a proper algebraic subgroup of `𝔾ₐ × 𝔾ₘ`,
  -- hence torsion. (a) ⟹ (b): Thue–Siegel / Siegel-lemma interpolation in
  -- the degenerate (torsion) case. Proof sketch reconstructed from
  -- Waldschmidt's and Kirby's summaries, not verified against Roy 2001a.
  sorry

/-- Roy 2001 (Acta Arith. 97, 183–194): the small-value conjecture is
equivalent to full Schanuel's conjecture. One parameter choice in the
window suffices to imply SC; conversely SC implies the conjecture for
every choice of parameters in the window (Waldschmidt Part 8, slide 48). -/
theorem roy_2001_small_value_iff_schanuel :
    SmallValueConjecture ↔ FullSchanuel := by
  -- TODO (step 2): needs Roy 2001. Roy ⟹ SC applies Philippon's criterion
  -- (multi-variable, with multiplicities) to the `k`-tuple; SC ⟹ Roy
  -- reduces to the one-pair lemma (`one_pair_small_value_iff_root_of_unity`),
  -- using Schanuel to guarantee no unexpected algebraic relation obstructs
  -- the Siegel-lemma construction.
  sorry

/-- The geometric form (Conj. 5.7) is equivalent to weak Schanuel
(Roy 1995, same paper as Thm 1.5). -/
theorem geometric_weak_schanuel_iff_weak_schanuel :
    GeometricWeakSchanuel ↔ WeakSchanuel := by
  -- TODO (step 2): needs Roy 1995. The geometric statement is the same
  -- content as SRC viewed geometrically: the only way logarithms land on
  -- a variety is via a linear subspace. The note cites it from Waldschmidt's
  -- AWS 2008 notes; the equivalence runs through `roy_1995_thm_1_5`.
  sorry
