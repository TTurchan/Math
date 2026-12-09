import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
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

DRAFT — not compiled, not imported by the project root. Do NOT build or load
this file until approval is given for processing the Mathlib snapshot
(see `~/workspace/lean-formalization/STATUS.md`). It is a text draft only:
no Lean process has touched it.

Source (taken as given; the primary literature was NOT re-read for this file):
`~/workspace/transcendence/analysis-roy-matrix.md` (2026-11-13), §§0–1, 4.
Backlog: `~/workspace/lean-formalization/BACKLOG.md` §1F, rank 15 (column (b)).

## Contents

* `logAlgebraic` (ℒ): the ℚ-vector space of logarithms of algebraic numbers.
* `structuralRank`: the matching/permutation formulation of structural rank.
* `StructuralRankConjecture` (SRC), `WeakSchanuel`, `FullSchanuel`,
  `SmallValueConjecture`, `GeometricWeakSchanuel` — all OPEN as statements.
* Proved equivalences (statements only; proofs need Roy's papers):
  Roy 1995 Thm 1.5 (SRC ⟺ weak Schanuel), Roy 2001 (small-value ⟺ full
  Schanuel), the geometric form (Conj 5.7) ⟺ weak Schanuel, and the one-pair
  lemma (small-value property for `(y, α)` ⟺ `α * e^{-y}` a root of unity).

## Caveats carried over from the note (recorded, not re-verified)

* The note defines structural rank as the rank of the generic matrix
  `M_x = Σ Mᵢ xᵢ` over `ℚ(x₁,…,xᵣ)`. Here it is defined instead by the
  equivalent matching formulation (size of a largest set of nonzero entries
  with distinct rows and columns); the equivalence of the two definitions is
  a step-2 TODO (it is the generic-rank / König argument, not attempted here).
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

Every `sorry` below carries a `-- TODO (step 2):` comment naming what is
missing. Nothing in this file is proved except the definitions themselves.
-/

/-- ℒ: the ℚ-vector space of logarithms of algebraic numbers,
`{x ∈ ℂ : eˣ ∈ ℚ̄}`. -/
noncomputable def logAlgebraic : Submodule ℚ ℂ :=
  Submodule.span ℚ {x | ∃ α : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧ Complex.exp x = α}

/-- ℒ + ℚ, the coefficient space for the Structural Rank Conjecture. -/
noncomputable def logAlgebraicPlusRat : Submodule ℚ ℂ :=
  logAlgebraic ⊔ Submodule.span ℚ {(1 : ℂ)}

/-- The structural rank of a matrix: the largest `k` for which there are
injective maps `f : Fin k → Fin m` and `g : Fin k → Fin n` such that all
the entries `M (f i) (g i)` are nonzero. That is, the size of a largest
matching in the bipartite graph of nonzero entries of `M`. The set of
such `k` is bounded by `min m n`, so `sSup` is the maximum.

This is the matching formulation of the note's definition (the rank of the
generic matrix `M_x = Σ Mᵢ xᵢ` over `ℚ(x₁,…,xᵣ)`); see the file header. -/
noncomputable def structuralRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℕ :=
  sSup {k : ℕ | ∃ f : Fin k → Fin m, ∃ g : Fin k → Fin n,
    Function.Injective f ∧ Function.Injective g ∧ ∀ i, M (f i) (g i) ≠ 0}

/-- Conjecture 1.3 (Structural Rank Conjecture, SRC; Dasgupta 2023).
The rank of any matrix over `ℒ + ℚ` is equal to its structural rank. -/
-- OPEN: equivalent to weak Schanuel (Roy 1995, Thm 1.5 below); open.
def StructuralRankConjecture : Prop :=
  ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℂ),
    (∀ i j, M i j ∈ logAlgebraicPlusRat) →
    M.rank = structuralRank M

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

/-- Lemma 4.13 (Roy; cf. Valiant 1979): every polynomial is the determinant
of a square matrix whose entries are linear forms (total degree `≤ 1`).
This is the engine of the hard direction of Roy 1995: a polynomial relation
among logarithms becomes a rank drop of a matrix of linear forms. -/
theorem polynomial_eq_det_of_linear_matrix
    {k : Type*} [CommRing k] {n : ℕ} (P : MvPolynomial (Fin n) k) :
    ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, MvPolynomial.totalDegree (N i j) ≤ 1) ∧ N.det = P := by
  -- TODO (step 2): needs the induction on degree in Dasgupta 2023 §4C
  -- (Lemma 4.14: factor a matrix of degree-`≤ d` polynomials as a product
  -- with entries of degree `≤ d - 1`; Lemma 4.15: the block-determinant
  -- identity `det (A * B) = det [[I, B], [-A, 0]]` used to square up).
  sorry

/-- Theorem 1.5 (Roy 1995, Acta Math. 175, 49–73; proof reproduced in
Dasgupta 2023, §4C, Thm 4.11, Lemmas 4.12–4.15): the Structural Rank
Conjecture is equivalent to weak Schanuel. -/
theorem roy_1995_thm_1_5 : StructuralRankConjecture ↔ WeakSchanuel := by
  -- TODO (step 2): needs Roy 1995. Easy direction (Lemma 4.12, weak SC ⟹ SRC)
  -- is a determinant argument: an `r × r` subdeterminant `P(x) ≠ 0` of the
  -- generic matrix stays nonzero at the `cᵢ` by algebraic independence.
  -- Hard direction (SRC ⟹ weak SC) uses `polynomial_eq_det_of_linear_matrix`:
  -- a relation `P(c₁,…,cₙ) = 0` gives a singular matrix over `ℒ + ℚ`, and
  -- SRC forces the homogenised generic determinant to vanish.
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
