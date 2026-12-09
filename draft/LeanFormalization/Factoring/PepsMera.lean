/-
  PEPS / MERA tensor networks for Shor — closed as a factoring route.
  Source: ~/workspace/factoring/analysis-factoring-peps-mera.md (rank 47).
  Status: DRAFT, step 1 (writing only; nothing compiled; bug-fixing is step 2).
  Mathlib is assumed available for the statements below (`import Mathlib`);
  a Mathlib fetch is running in the background and is assumed NOT to have
  succeeded here, so nothing in this file has been checked against Mathlib.
  Statements are taken from the note as given; primary sources
  (Orús–Latorre 2004, Schuch et al. 2008, Dumitrescu 2017) were not re-read.
  Caveats recorded in LEDGER.md.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

open scoped BigOperators

/-- Schmidt rank of a bipartite coefficient matrix: the rank of the matrix,
i.e. the finrank of the range of its `mulVecLin`. -/
noncomputable def schmidtRank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range A.mulVecLin)

/-- Operator Schmidt rank of a two-register operator `M`, as the rank of the
reshuffled matrix `S x (y, y') = M (x, y) (x, y')`: rows indexed by the
first-register basis, columns by the second-register operator basis. -/
noncomputable def opSchmidtRank {N : ℕ}
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : ℕ :=
  schmidtRank (Matrix.of (fun x : Fin N => fun q : Fin N × Fin N =>
    M (x, q.1) (x, q.2)))

/-- The Shor state coefficient matrix (up to the nonzero scalar `M ^ (-1/2)`):
row `x` is the standard basis vector `e_{a ^ x mod N}`. The Shor state before
the QFT is `|ψ⟩ = M ^ (-1/2) ∑_{x < M} |x⟩ |a ^ x mod N⟩`, `M = 2 ^ n`,
`r = ord_N (a)` the period. -/
noncomputable def shorCoeffMatrix (N M : ℕ) (a : ℕ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of (fun x y => if a ^ x.val % N = y.val then (1 : ℂ) else 0)

/-- Rank 47, Shor state (note §0, §7): the Shor state has Schmidt rank exactly
`r = ord_N (a)` across the top/bottom bipartition, so any network with a single
cut separating the registers needs bond dimension `≥ r ~ N`. The
number-theoretic input (the image of `x ↦ a ^ x mod N` has exactly `r` values)
is a hypothesis; the linear-algebra step is that the rows are distinct standard
basis vectors. First missing lemma: the image-cardinality fact for `a ^ x % N`
(the order of `a` in `(ZMod N)ˣ` and the cycling of powers).
Note: the hypothesis `0 < N` is load-bearing. Without it the statement is
FALSE: for `N = 0`, `M = 1`, `a = 2`, `r = 1` the image is `{2 ^ 0 % 0} = {1}`
(of card `1`), but the matrix is `1 × 0`, hence of rank `0 ≠ 1`. -/
theorem schmidt_rank_shor {N M r : ℕ} {a : ℕ} (hN : 0 < N)
    (himage : (Finset.univ.image (fun x : Fin M => a ^ x.val % N)).card = r) :
    schmidtRank (shorCoeffMatrix N M a) = r := by
  -- The row indexed by `x` is the standard basis vector `e_{a^x % N}`.
  set y : Fin M → Fin N := fun x => ⟨a ^ x.val % N, Nat.mod_lt _ hN⟩ with hy
  have hrow : ∀ x : Fin M,
      (shorCoeffMatrix N M a).row x = Pi.single (y x) 1 := by
    intro x
    funext z
    show (shorCoeffMatrix N M a) x z = (Pi.single (y x) (1 : ℂ) : Fin N → ℂ) z
    simp only [shorCoeffMatrix, Matrix.of_apply, Pi.single_apply]
    by_cases hz : a ^ x.val % N = z.val
    · have hzy : z = y x := Fin.ext hz.symm
      simp [hz, hzy]
    · have hzy : z ≠ y x := fun h => hz (Fin.ext_iff.mp h).symm
      simp [hz, hzy]
  -- Rank = finrank of the span of the rows.
  have hrank : schmidtRank (shorCoeffMatrix N M a)
      = (shorCoeffMatrix N M a).rank := rfl
  rw [hrank, Matrix.rank_eq_finrank_span_row]
  -- The rows span the same space as the standard basis vectors over the image.
  have hrange : Set.range (shorCoeffMatrix N M a).row
      = Set.range (fun z : {z : Fin N // z ∈ Finset.univ.image y} =>
          Pi.single (z : Fin N) 1) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨y x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩, ?_⟩
      rw [hrow]
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨x, _, hzx⟩ := Finset.mem_image.mp hz
      subst hzx
      exact ⟨x, by rw [hrow]⟩
  rw [hrange, finrank_span_eq_card]
  · rw [Fintype.card_coe]
    -- `(Finset.univ.image y).card = r`, via the injective map `Fin N → ℕ`.
    have h1 : (Finset.univ.image y).image (fun z : Fin N => z.val)
        = Finset.univ.image (fun x : Fin M => a ^ x.val % N) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨y x, ⟨x, rfl⟩, rfl⟩
    have h2 : ((Finset.univ.image y).image (fun z : Fin N => z.val)).card
        = (Finset.univ.image y).card :=
      Finset.card_image_of_injective _ (fun z₁ z₂ h => Fin.ext h)
    rw [h1, himage] at h2
    exact h2.symm
  · exact (Pi.linearIndependent_single_one (Fin N) ℂ).comp Subtype.val
      Subtype.val_injective

/-- The two-register multiply `M : |x⟩|y⟩ ↦ |x⟩|xy mod N⟩`, as a matrix
(rows are outputs, columns are inputs). -/
noncomputable def twoRegisterMul (N : ℕ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of (fun out inp =>
    if out.1 = inp.1 ∧ out.2.val = inp.1.val * inp.2.val % N then (1 : ℂ) else 0)

/-- Rank 47, two-register multiply (note §3a): the operator Schmidt rank of
the two-register multiply is exactly `N` (measured 15, 25, 57, 123, 253, 511,
1011 at `m = 4, …, 10`). Proof sketch (from the note): `M = ∑ x, |x⟩⟨x| ⊗ M_x`
with `M_x |1⟩ = |x⟩`, so the `M_x` are linearly independent (applying
`∑ c_x M_x = 0` to `|1⟩` gives `∑ c_x |x⟩ = 0`), giving rank `≥ N`; the
`N`-term decomposition gives rank `≤ N`. In reshuffled form: column `(x, 1)`
of `S` has its single `1` in row `x`, so the `N` columns `(x, 1)` form an
identity submatrix (rank `≥ N`), and `S` has only `N` rows (rank `≤ N`). -/
theorem op_schmidt_rank_two_register_mul {N : ℕ} (hN : 0 < N) :
    opSchmidtRank (twoRegisterMul N) = N := by
  have : NeZero N := ⟨by omega⟩
  set S : Matrix (Fin N) (Fin N × Fin N) ℂ :=
    Matrix.of (fun x : Fin N => fun q : Fin N × Fin N =>
      twoRegisterMul N (x, q.1) (x, q.2)) with hS
  have hSrank : schmidtRank S = Matrix.rank S := rfl
  have hle : opSchmidtRank (twoRegisterMul N) ≤ N := by
    have h1 : schmidtRank S ≤ N := by
      rw [hSrank]
      have h2 := Matrix.rank_le_card_height S
      rwa [Fintype.card_fin] at h2
    exact h1
  have hge : N ≤ opSchmidtRank (twoRegisterMul N) := by
    -- `x * 1 = x` in `ZMod`-style arithmetic: `x.val * (1 : Fin N).val % N = x.val`.
    have e : ∀ z : Fin N, z.val * (1 : Fin N).val % N = z.val := by
      intro z
      rcases N with _ | n
      · exact Fin.elim0 z
      · rcases n with _ | n
        · have hz0 : z.val = 0 := by have := z.isLt; omega
          rw [hz0]; simp
        · have h1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one n
          rw [h1, Nat.mul_one, Nat.mod_eq_of_lt z.isLt]
    -- The columns `(x, 1)` form an identity submatrix.
    have hsub : S.submatrix id (fun x : Fin N => (x, 1)) = 1 := by
      ext x y
      have hcond : (y.val = x.val * (1 : Fin N).val % N) ↔ x = y := by
        constructor
        · intro h
          exact (Fin.ext (h.trans (e x))).symm
        · intro h
          rw [e x, ← h]
      simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq, hS, Matrix.of_apply,
        twoRegisterMul, Matrix.of_apply, true_and, hcond]
    have hSge : N ≤ S.rank := by
      calc N = (1 : Matrix (Fin N) (Fin N) ℂ).rank := by
              rw [Matrix.rank_one]; simp
        _ = (S.submatrix id (fun x : Fin N => (x, 1))).rank := by rw [hsub]
        _ ≤ S.rank := Matrix.rank_submatrix_le S _ _
    have hSeq : S.rank = opSchmidtRank (twoRegisterMul N) := by
      rw [← hSrank]
      rfl
    rwa [hSeq] at hSge
  exact le_antisymm hle hge

/-- Linear-algebra core of the `M_x` independence argument: if a family of
operators takes a single vector to a linearly independent family, then the
operators themselves are linearly independent. -/
theorem linearIndependent_of_eval {ι : Type*} [Fintype ι]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : ι → V →ₗ[ℂ] W) (v : V)
    (h : LinearIndependent ℂ (fun i => T i v)) :
    LinearIndependent ℂ T := by
  rw [linearIndependent_iff] at h ⊢
  intro l hl
  apply h
  have h2 := congrArg (fun f : V →ₗ[ℂ] W => f v) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.zero_apply,
    LinearMap.sum_apply, LinearMap.smul_apply] at h2 ⊢
  exact h2

/-- Rank 47, tree/MERA merge (note §3a): a network whose single cut separates
the registers needs bond dimension `χ ≥ N`; a MERA cut crossing `O (log n)`
bonds needs `χ ^ (O (log n)) ≥ N`, i.e. `χ` superpolynomial. The
network-to-rank link is a hypothesis (`hBond`); the content is the rank
computation above. -/
theorem tree_merge_chi_ge {N χ : ℕ}
    (hRank : opSchmidtRank (twoRegisterMul N) = N)
    (hBond : opSchmidtRank (twoRegisterMul N) ≤ χ) :
    N ≤ χ := by
  rw [hRank] at hBond
  exact hBond

/-- Rank 47, natural-layout PEPS (note §3b): top register in the top half of a
`√(2n) × √(2n)` grid; the top|bottom cut has rank exactly `r` and crosses
`L ≈ √(2n)` edges, so `χ ≥ r ^ (1 / L) = 2 ^ (Ω (√n))`. At `n = 2048`:
`L = 64`, `χ ≥ 2 ^ 32 ≈ 4 × 10 ^ 9`. Stated over ℝ with the exponent as a real
power; `hchi` is the `χ ≥ r ^ (1 / L)` link from the note. -/
theorem peps_natural_layout_chi {r χ : ℝ}
    (hr : (2 : ℝ) ^ 2048 ≤ r) (hchi : r ^ ((1 : ℝ) / 64) ≤ χ) :
    (2 : ℝ) ^ 32 ≤ χ := by
  have h1 : ((2:ℝ)^2048) ^ ((1:ℝ)/64) = (2:ℝ)^32 := by
    rw [← Real.rpow_natCast (2:ℝ) 2048, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show ((2048 : ℕ) : ℝ) * (1/64) = ((32 : ℕ) : ℝ) by norm_num]
    exact Real.rpow_natCast (2:ℝ) 32
  calc (2:ℝ)^32 = ((2:ℝ)^2048)^((1:ℝ)/64) := h1.symm
    _ ≤ r ^ ((1:ℝ)/64) :=
        Real.rpow_le_rpow (by positivity) hr (by norm_num)
    _ ≤ χ := hchi

/-- Rank 47, storage cost (note §3b): merely storing the PEPS costs
`~ n χ ^ 4` numbers, i.e. `2 ^ 139` at `n = 2048`, `χ = 2 ^ 32`. -/
theorem peps_storage_cost :
    (2048 : ℝ) * ((2 : ℝ) ^ 32) ^ 4 = (2 : ℝ) ^ 139 := by
  have h1 : ((2:ℝ)^32)^4 = (2:ℝ)^128 := by rw [← pow_mul]
  have h2 : (2048:ℝ) = (2:ℝ)^11 := by norm_num
  rw [h1, h2, ← pow_add]

/-
  OPEN (not theorems — recorded here as statements, not proved):
  - Open Sub-Lemma G (note §2, §7): "Prove or refute: for every `t`-subset
    `S_T` with `t ≤ log₂ r`, `D_T (S_T) ≥ 2 ^ (c t)` for some absolute `c > 0`
    (or exhibit a subset with `D_T` polynomial in `t`)." Random subsets at
    `N = 77` suggest `c ≈ 1 / 2` (`t = 5`: min 7, median 15; `t = 7`: min 13,
    median 24; `r = 30`), but subset products of `{a ^ (2 ^ j)}` can collide
    via additive relations among `2 ^ j mod r` and the worst case is
    unanalysed. If G holds, PEPS is closed for the Shor state; if it fails,
    that is the one narrow opening, still facing the treewidth/MPO and
    contraction obstructions. `D_T` is not defined in the consolidated note,
    so no Lean statement is attempted here.
  - Min-over-layouts / min-over-trees bounds (note §7 item 2, §3d): a
    layout-independent PEPS lower bound and a min-over-trees MERA bound are
    unproved; measured evidence points against both (best of 10–25 random leaf
    orders: worst interval rank 55 at `N = 77`, 82 at `N = 143`, both `> r`).
    No candidate geometry (including hyperbolic / holographic) has been
    proposed. Not proved: `χ ≥ r` for *every* tree (some subsets have rank
    `≪ r` — min 3 at `N = 35`).
-/
