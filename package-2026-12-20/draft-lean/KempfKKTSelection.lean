import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Research.KempfFlagDichotomy

/-!
# KempfKKTSelection.lean

Discharges the KKT constraint-selection hypothesis left open in
`Research.KempfFlagDichotomy`: the existence of a `≤ 6L × 6L` integer
KKT system (Karush–Kuhn–Tucker optimality system for the closest point
in the state polytope) pinning the rescaled Kempf weights `w̃`, from
which `positive_assembly`'s gap hypothesis `hgap` was previously taken
as an assumption.

## What is proved here

* `exists_independent_representation`: constraint selection at the
  linear-algebra level. If `y ∈ ℝ^W` is a combination of integer
  constraint normals `a_e` (`e` ranging over a finite set of active
  face constraints), then some subfamily of at most `W` normals is
  linearly independent and still represents `y`. Proof: minimal-support
  representation; a dependence would let one eliminate a constraint.
  This is the Carathéodory / basic-solution step in the block-constant
  weight space. Nonnegativity of the multipliers is NOT needed for the
  gap bound and is not assumed.
* `exists_kkt_system`: from KKT data (block dimensions `d_i ∈ [1, n]`,
  weights `w̃`, active integer normals `a_e` with entries `|a_e,i| ≤ 2n`,
  stationarity `d_i w̃_i = Σ_e ν_e a_{e,i}`, active constraints
  `Σ_i a_{e,i} w̃_i = β_e` for integers `|β_e| ≤ 2n`), an explicit
  square integer saddle system `Kx = b` of size `N = W + |selected| ≤ 2W`,
  entries `≤ 2n` in absolute value, `det K ≠ 0`, whose Cramér solution
  extends `w̃`. Nonsingularity: `D` positive diagonal plus independent
  selected rows. Accounting: with `W = Σ_M L_M ≤ 3L` total blocks
  (`L` = max steps per mode), `N ≤ 6L`. Normalization rows
  `Σ_p d_p w̃_p = 0` are NOT extra equations: stationarity + selected
  active constraints + independence already pin `w̃`, so the source's
  `6L` count survives as stated.
* `positive_assembly_of_kkt`: `positive_assembly` with `hgap` derived
  (selection + `kkt_gap_bound` + the `c`-scaling already in the
  dichotomy file), and the `D ≤ 3n·max|x_i|²` input to `kkt_gap_bound`
  also derived from `D = Σ_i d_i w̃_i²`, `Σ_i d_i ≤ 3n`, and
  `kktSolution_abs_le`. Source-form variant
  `positive_assembly_of_kkt_source` with `log₂‖T‖_F + (3/2) log₂ n`.

## Source KKT reconciliation (transcribed 2026-12-13)

Source formula 6: `[[D, Aᵀ],[A, 0]] (w̃, -ν) = (0, b)`, size `≤ 6L`,
row norms `≤ 2n`, `w̃ = w*/c`. Sign convention: expanding the top
block row gives stationarity `D w̃ - Aᵀν = 0`, i.e.
`d_i w̃_i = Σ_e ν_e a_{e,i}` — exactly the formalized `hstat`, with
the same `ν`; the formalized saddle matrix `[[D, -Aᵀ],[A, 0]]` acting
on `(w̃, μ)` is the source system with `μ = ν` (the source's `-ν`
second component absorbs the sign). No discrepancy.
The bottom block row is `A w̃ = b` with `b` UNSPECIFIED in the source.
Compatibility: `b_e` must equal `Σ_i a_{e,i} w̃_i` on active
constraints. The natural value is `b_e = 1`: active face constraints
are `w_p + w_q + w_r = c` for support triples, and rescaling
`w̃ = w*/c` makes the RHS `1`, with `a_e` the face-triple incidence
vector (three `1`s, rest `0`). But this identification of `A` and `b`
is NOT confirmed by the screenshots, so it remains a reconstruction.
What is now proved regardless: `exists_kkt_system` works for ANY
integer RHS `β` with `|β_e| ≤ 2n` and any normals with
`|a_{e,i}| ≤ 2n`, so the entry bound `2n` and size `≤ 6L` survive
every plausible `b` (all-ones, `c`-scaled integers, block-dimension
entries in `A`). Only the identification of the KKT data itself
remains external.

## What remains hypothesized (external, not in Mathlib)

The link from Kempf/Ness theory to the KKT data: that the rescaled
weights satisfy stationarity `d_i w̃_i = Σ_e ν_e a_{e,i}` and active
constraints `Σ_i a_{e,i} w̃_i = β_e` for some integer normals/RHS
within the `2n` bounds (the `β_e = 1`, incidence-normal form is the
reconstructed special case); `θ = 1/n + c·w̃` on blocks with distinct
consecutive weights; `c·D = 1` for `D = Σ_i d_i w̃_i²`; plus
everything `positive_assembly` already hypothesized (Ness `hNess`,
Minkowski/telescoping/shift in `hS`, height and gap nonnegativity).
Before this file, `hgap` and the existence of the `≤ 6L` system were
hypotheses; now they are theorems from the KKT data above.
-/

namespace Research.KempfKKTSelection

open Finset
open scoped Matrix
open Research.KempfFlagDichotomy

section Selection

/-- Constraint selection (Carathéodory / basic-solution step). If
`y : Fin W → ℝ` is a combination of integer normals `a_e`, some
subfamily `t` of at most `W` normals is linearly independent and still
represents `y`. Proof: take a representation with minimal support;
any linear dependence among the support normals lets one eliminate a
constraint, contradicting minimality. Multiplier nonnegativity (the
KKT sign condition) is not needed and not assumed. -/
theorem exists_independent_representation {W : ℕ} {E : Type*} [Fintype E]
    (a : E → Fin W → ℤ) (y : Fin W → ℝ) (ν : E → ℝ)
    (hrep : ∀ i, y i = ∑ e, ν e * (a e i : ℝ)) :
    ∃ (t : Finset E) (μ : E → ℝ),
      t.card ≤ W ∧
      LinearIndependent ℝ (fun e : t => fun i => (a e i : ℝ)) ∧
      (∀ e ∉ t, μ e = 0) ∧
      ∀ i, y i = ∑ e, μ e * (a e i : ℝ) := by
  classical
  -- Representations supported on a finset.
  set P : Finset E → Prop := fun t => ∃ μ : E → ℝ, (∀ e ∉ t, μ e = 0) ∧
    ∀ i, y i = ∑ e, μ e * (a e i : ℝ) with hPdef
  have hPuniv : P Finset.univ :=
    ⟨ν, fun e he => absurd (Finset.mem_univ e) he, hrep⟩
  -- Choose a representation whose support has minimal cardinality.
  have hex : ∃ n, ∃ t : Finset E, P t ∧ t.card = n :=
    ⟨Finset.univ.card, Finset.univ, hPuniv, rfl⟩
  obtain ⟨t, htP, htcard⟩ := Nat.find_spec hex
  have htmin : ∀ t', P t' → t.card ≤ t'.card := by
    intro t' ht'
    rw [htcard]
    exact Nat.find_min' hex ⟨t', ht', rfl⟩
  obtain ⟨μ, hμsupp, hμrep⟩ := htP
  -- The support normals are linearly independent.
  have hindep : LinearIndependent ℝ (fun e : t => fun i => (a e i : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hsum x₀ hx₀
    by_contra hg0
    -- Extend the dependence coefficients by zero to all of `E`.
    set ĝ : E → ℝ := fun e => if h : e ∈ t then
      (if (⟨e, h⟩ : t) ∈ s then g ⟨e, h⟩ else 0) else 0 with hĝdef
    have hĝx₀ : ĝ x₀ = g x₀ := by simp [hĝdef, hx₀]
    have hĝsupp : ∀ e ∉ t, ĝ e = 0 := fun e he => by simp [hĝdef, he]
    -- The dependence, evaluated coordinatewise over `E`.
    have hdep : ∀ i, ∑ e, ĝ e * (a e i : ℝ) = 0 := by
      intro i
      have hi := congrFun hsum i
      rw [Finset.sum_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      -- `∑ e, ĝ e * a e i = ∑ x ∈ s, g x * a x i`
      have h1 : ∑ e, ĝ e * (a e i : ℝ) = ∑ e ∈ t, ĝ e * (a e i : ℝ) :=
        (Finset.sum_subset (Finset.subset_univ t)
          (fun e _ he => by rw [hĝsupp e he, zero_mul])).symm
      have h2 : ∑ e ∈ t, ĝ e * (a e i : ℝ)
          = ∑ x : t, ĝ x * (a x i : ℝ) := (Finset.sum_coe_sort t _).symm
      have h3 : ∑ x : t, ĝ x * (a x i : ℝ)
          = ∑ x ∈ s, g x * (a x i : ℝ) := by
        calc ∑ x : t, ĝ x * (a x i : ℝ)
            = ∑ x ∈ s, ĝ x * (a x i : ℝ) :=
              (Finset.sum_subset (Finset.subset_univ s)
                (fun x _ hx => by simp [hĝdef, hx])).symm
          _ = ∑ x ∈ s, g x * (a x i : ℝ) :=
              Finset.sum_congr rfl (fun x hx => by simp [hĝdef, hx])
      rw [h1, h2, h3]
      exact hi
    -- Eliminate `x₀` from the representation.
    set μ' : E → ℝ := fun e => μ e - (μ x₀ / g x₀) * ĝ e with hμ'def
    have hμ'x₀ : μ' x₀ = 0 := by
      rw [hμ'def]
      show μ x₀ - μ x₀ / g x₀ * ĝ x₀ = 0
      rw [hĝx₀, div_mul_cancel₀ _ hg0, sub_self]
    have hμ'supp : ∀ e ∉ t.erase x₀, μ' e = 0 := by
      intro e he
      rw [Finset.mem_erase, not_and_or, not_not] at he
      rcases he with rfl | he
      · exact hμ'x₀
      · rw [hμ'def]
        simp only [hμsupp e he, hĝsupp e he, mul_zero, sub_zero]
    have hμ'rep : ∀ i, y i = ∑ e, μ' e * (a e i : ℝ) := by
      intro i
      have : ∑ e, μ' e * (a e i : ℝ)
          = (∑ e, μ e * (a e i : ℝ))
            - (μ x₀ / g x₀) * ∑ e, ĝ e * (a e i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun e _ => by ring)
      rw [this, hdep i, mul_zero, sub_zero]
      exact hμrep i
    have hP' : P (t.erase x₀) := ⟨μ', hμ'supp, hμ'rep⟩
    have hcard : (t.erase x₀).card < t.card :=
      Finset.card_erase_lt_of_mem x₀.2
    exact absurd (htmin _ hP') (not_le.mpr hcard)
  refine ⟨t, μ, ?_, hindep, hμsupp, hμrep⟩
  have h := hindep.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    at h
  exact h

end Selection

section Transport

/-- Determinant commutes with the cast `ℤ → ℝ`. -/
theorem det_map_int_cast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℤ) :
    (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) K).symm

/-- Transport an integer system on an arbitrary finite index type to
`Fin N`, identifying the Cramér solution with a given real solution.
Uniqueness is from `det ≠ 0` (`mulVec_injective_of_det_ne_zero`). -/
theorem exists_fin_system {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (K₀ : Matrix ι ι ℤ) (b₀ : ι → ℤ) (x₀ : ι → ℝ)
    (hK : ∀ i j, |K₀ i j| ≤ 2 * n) (hb : ∀ i, |b₀ i| ≤ 2 * n)
    (hdet : K₀.det ≠ 0)
    (hsol : (K₀.map (Int.cast : ℤ → ℝ)) *ᵥ x₀ = fun i => (b₀ i : ℝ)) :
    ∃ (N : ℕ) (K : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℤ)
      (idx : ι → Fin N),
      N = Fintype.card ι ∧ (∀ i j, |K i j| ≤ 2 * n) ∧
      (∀ i, |b i| ≤ 2 * n) ∧ K.det ≠ 0 ∧
      (∀ i, kktSolution K b (idx i) = x₀ i) ∧ Function.Injective idx := by
  classical
  set e := Fintype.equivFin ι with hedef
  set K := Matrix.reindex e e K₀ with hKdef
  set b := b₀ ∘ e.symm with hbdef
  have hdetK : K.det ≠ 0 := by
    rw [hKdef, Matrix.det_reindex_self]
    exact hdet
  have hsol' : (K.map (Int.cast : ℤ → ℝ)) *ᵥ (x₀ ∘ e.symm)
      = fun i => (b i : ℝ) := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    have hterm : ∀ j, (K.map (Int.cast : ℤ → ℝ)) i j * (x₀ ∘ e.symm) j
        = (fun k => (K₀ (e.symm i) k : ℝ) * x₀ k) (e.symm j) := by
      intro j
      simp [hKdef, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_congr rfl (fun j _ => hterm j),
      Equiv.sum_comp e.symm (fun k => (K₀ (e.symm i) k : ℝ) * x₀ k)]
    have hi := congrFun hsol (e.symm i)
    rw [Matrix.mulVec_apply_eq_sum] at hi
    simp only [Matrix.map_apply] at hi
    rw [hbdef]
    exact hi
  have hdetmap : (K.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_int_cast]
    exact_mod_cast hdetK
  have hinj := Matrix.mulVec_injective_of_det_ne_zero hdetmap
  have huniq : kktSolution K b = x₀ ∘ e.symm :=
    hinj ((kktSolution_spec K b hdetK).trans hsol'.symm)
  refine ⟨Fintype.card ι, K, b, e, rfl, ?_, ?_, hdetK, ?_, e.injective⟩
  · intro i j
    simp only [hKdef, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hK _ _
  · intro i
    rw [hbdef]
    exact hb _
  · intro i
    rw [huniq]
    simp

end Transport

section SaddleSystem

/-- The KKT saddle system from KKT data. Hypotheses (external
Kempf/Ness input): block dimensions `d i ∈ [1, n]`, rescaled weights
`w`, active integer normals `a e` with entries `|a e i| ≤ 2n`,
stationarity `d i * w i = Σ_e ν e * a e i`, and active constraints
`Σ_i a e i * w i = β e` for integers `|β e| ≤ 2n`. Source form
(formula 6, transcribed 2026-12-13): `[[D, Aᵀ],[A, 0]] (w̃, -ν) =
(0, b)`, size `≤ 6L`, row norms `≤ 2n`; top row expands to the
stationarity above with the same `ν`, bottom row is `A w̃ = b` with
`b` unspecified in the source — hence the general integer RHS `β`
here (natural value `β ≡ 1` from rescaling active constraints
`w_p + w_q + w_r = c`, unconfirmed). Conclusion: a square integer
system of size `N ≤ 2W` (`W` = number of blocks; `N ≤ 6L` when
`W ≤ 3L`), entries `≤ 2n`, nonzero determinant, whose Cramér
solution extends `w`. The system is the saddle matrix
`[[D, -Aᵀ], [A, 0]]` for the selected independent constraints `A`
(source sign convention: multiplier component is `ν`, source writes
`-ν` against `+Aᵀ`); nonsingularity is positive diagonal `D` plus
independent rows. Normalization rows are not needed to pin `w`, so
no extra equations enter the count. -/
theorem exists_kkt_system {W n : ℕ} (hn : 1 ≤ n) {E : Type*} [Fintype E]
    (d : Fin W → ℕ) (hd1 : ∀ i, 1 ≤ d i) (hdn : ∀ i, d i ≤ n)
    (w : Fin W → ℝ) (a : E → Fin W → ℤ) (ha : ∀ e i, |a e i| ≤ 2 * (n : ℤ))
    (β : E → ℤ) (hβ : ∀ e, |β e| ≤ 2 * (n : ℤ))
    (ν : E → ℝ)
    (hstat : ∀ i, (d i : ℝ) * w i = ∑ e, ν e * (a e i : ℝ))
    (hactive : ∀ e, ∑ i, (a e i : ℝ) * w i = (β e : ℝ)) :
    ∃ (N : ℕ) (K : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℤ)
      (idx : Fin W → Fin N),
      N ≤ 2 * W ∧ (∀ i j, |K i j| ≤ 2 * n) ∧ (∀ i, |b i| ≤ 2 * n) ∧
      K.det ≠ 0 ∧ (∀ i, kktSolution K b (idx i) = w i) ∧
      Function.Injective idx := by
  classical
  obtain ⟨t, μ, htcard, htindep, hμsupp, hμrep⟩ :=
    exists_independent_representation a (fun i => (d i : ℝ) * w i) ν hstat
  -- Saddle matrix on `Fin W ⊕ t`: blocks `[[D, -Aᵀ], [A, 0]]`.
  set K₀ : Matrix (Fin W ⊕ t) (Fin W ⊕ t) ℤ :=
    Matrix.of (Sum.elim
      (fun i => Sum.elim (fun j => if i = j then (d i : ℤ) else 0)
        (fun e => -a (e : E) i))
      (fun e => Sum.elim (fun j => a (e : E) j) (fun _ => 0))) with hK₀def
  set b₀ : Fin W ⊕ t → ℤ := Sum.elim 0 (fun e => β e) with hb₀def
  set x₀ : Fin W ⊕ t → ℝ := Sum.elim w (fun e => μ e) with hx₀def
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  -- Row formulas for the real cast.
  have hrow_inl : ∀ (x : Fin W ⊕ t → ℝ) (i : Fin W),
      ((K₀.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl i)
        = (d i : ℝ) * x (Sum.inl i)
          - ∑ e : t, x (Sum.inr e) * (a e i : ℝ) := by
    intro x i
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
    have h1 : ∑ j : Fin W, (K₀.map (Int.cast : ℤ → ℝ)) (Sum.inl i) (Sum.inl j)
          * x (Sum.inl j)
        = (d i : ℝ) * x (Sum.inl i) := by
      have hterm : ∀ j : Fin W,
          (K₀.map (Int.cast : ℤ → ℝ)) (Sum.inl i) (Sum.inl j) * x (Sum.inl j)
            = if i = j then (d i : ℝ) * x (Sum.inl j) else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [hK₀def, Matrix.map_apply, Matrix.of_apply, Sum.elim_inl, ite_true,
            Int.cast_natCast]
        · simp only [hK₀def, Matrix.map_apply, Matrix.of_apply, Sum.elim_inl, ite_eq_right hij,
            Int.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j),
        Finset.sum_ite_eq Finset.univ i]
      simp
    have h2 : ∑ e : t, (K₀.map (Int.cast : ℤ → ℝ)) (Sum.inl i) (Sum.inr e)
          * x (Sum.inr e)
        = -∑ e : t, x (Sum.inr e) * (a e i : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [hK₀def, Matrix.map_apply, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Int.cast_neg]
      ring
    rw [h1, h2, sub_eq_add_neg]
  have hrow_inr : ∀ (x : Fin W ⊕ t → ℝ) (e : t),
      ((K₀.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr e)
        = ∑ j, (a e j : ℝ) * x (Sum.inl j) := by
    intro x e
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
    have h2 : ∑ e' : t, (K₀.map (Int.cast : ℤ → ℝ)) (Sum.inr e) (Sum.inr e')
          * x (Sum.inr e') = 0 :=
      Finset.sum_eq_zero (fun e' _ => by simp [hK₀def])
    rw [h2, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hK₀def, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  -- Entry and RHS bounds.
  have hK₀ : ∀ i j, |K₀ i j| ≤ 2 * n := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases hij : i = j
        · subst hij
          simp only [hK₀def, Matrix.of_apply, Sum.elim_inl, ite_true]
          rw [abs_of_nonneg (by positivity)]
          have hdi : (d i : ℤ) ≤ n := by exact_mod_cast hdn i
          omega
        · simp only [hK₀def, Matrix.of_apply, Sum.elim_inl, ite_eq_right hij, abs_zero]
          omega
      | inr e =>
        simp only [hK₀def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, abs_neg]
        have := ha e i
        omega
    | inr e =>
      cases j with
      | inl j =>
        simp only [hK₀def, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
        have := ha e j
        omega
      | inr e' =>
        simp only [hK₀def, Matrix.of_apply, Sum.elim_inr, abs_zero]
        omega
  have hb₀ : ∀ i, |b₀ i| ≤ 2 * n := by
    intro i
    cases i with
    | inl i => simp [hb₀def]
    | inr e =>
      simp only [hb₀def, Sum.elim_inr]
      exact hβ e
  -- `(w, μ)` solves the saddle system.
  have hμsum : ∀ i, ∑ e : t, μ e * (a e i : ℝ) = (d i : ℝ) * w i := by
    intro i
    calc ∑ e : t, μ e * (a e i : ℝ)
        = ∑ e ∈ t, μ e * (a e i : ℝ) :=
          Finset.sum_coe_sort t (fun e => μ e * (a e i : ℝ))
      _ = ∑ e, μ e * (a e i : ℝ) :=
          Finset.sum_subset (Finset.subset_univ t)
            (fun e _ he => by rw [hμsupp e he, zero_mul])
      _ = (d i : ℝ) * w i := (hμrep i).symm
  have hsol₀ : (K₀.map (Int.cast : ℤ → ℝ)) *ᵥ x₀
      = fun i => (b₀ i : ℝ) := by
    funext i
    cases i with
    | inl i =>
      rw [hrow_inl]
      simp only [hx₀def, Sum.elim_inl, Sum.elim_inr, hb₀def, Pi.zero_apply,
        Int.cast_zero]
      rw [hμsum i, sub_self]
    | inr e =>
      rw [hrow_inr]
      simp only [hx₀def, Sum.elim_inl, hb₀def, Sum.elim_inr]
      exact hactive e
  -- Kernel is trivial: positive diagonal plus independent rows.
  have hker : ∀ x : Fin W ⊕ t → ℝ,
      (K₀.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have heq_inl : ∀ i, (d i : ℝ) * x (Sum.inl i)
        = ∑ e : t, x (Sum.inr e) * (a e i : ℝ) := by
      intro i
      have hi := congrFun hx (Sum.inl i)
      rw [hrow_inl] at hi
      simp only [Pi.zero_apply] at hi
      linarith
    have heq_inr : ∀ e : t, ∑ j, (a e j : ℝ) * x (Sum.inl j) = 0 := by
      intro e
      have hi := congrFun hx (Sum.inr e)
      rw [hrow_inr] at hi
      simpa using hi
    have hu : ∀ i, x (Sum.inl i) = 0 := by
      have hsum0 : ∑ i, (d i : ℝ) * (x (Sum.inl i)) ^ 2 = 0 := by
        have hswap : ∑ i, (d i : ℝ) * (x (Sum.inl i)) ^ 2
            = ∑ e : t, x (Sum.inr e)
              * (∑ j, (a e j : ℝ) * x (Sum.inl j)) := by
          calc ∑ i, (d i : ℝ) * (x (Sum.inl i)) ^ 2
              = ∑ i, x (Sum.inl i)
                * ∑ e : t, x (Sum.inr e) * (a e i : ℝ) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [← heq_inl i]
                ring
            _ = ∑ i, ∑ e : t, x (Sum.inr e)
                * ((a e i : ℝ) * x (Sum.inl i)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun e _ => by ring)
            _ = ∑ e : t, ∑ i, x (Sum.inr e)
                * ((a e i : ℝ) * x (Sum.inl i)) := Finset.sum_comm
            _ = ∑ e : t, x (Sum.inr e)
                * ∑ j, (a e j : ℝ) * x (Sum.inl j) := by
                refine Finset.sum_congr rfl (fun e _ => ?_)
                rw [Finset.mul_sum]
        rw [hswap]
        exact Finset.sum_eq_zero (fun e _ => by rw [heq_inr e, mul_zero])
      intro i
      have hterm : (d i : ℝ) * (x (Sum.inl i)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))).mp
          hsum0 i (Finset.mem_univ i)
      have hdpos : (0 : ℝ) < d i := by
        have : (1 : ℝ) ≤ d i := by exact_mod_cast hd1 i
        linarith
      rcases mul_eq_zero.mp hterm with h | h
      · linarith
      · exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h
    have hm : ∀ e : t, x (Sum.inr e) = 0 := by
      have hcombo : ∑ e : t, x (Sum.inr e) • (fun i => (a e i : ℝ)) = 0 := by
        funext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← heq_inl i, hu i, mul_zero]
      intro e
      exact (linearIndependent_iff'.mp htindep) Finset.univ
        (fun e => x (Sum.inr e)) (by simpa using hcombo) e
        (Finset.mem_univ e)
    funext i
    cases i with
    | inl i => simpa using hu i
    | inr e => simpa using hm e
  have hdet₀ : K₀.det ≠ 0 := by
    intro hdet0
    have hdetmap : (K₀.map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [det_map_int_cast, hdet0, Int.cast_zero]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetmap
    exact hv0 (hker v hv)
  -- Transport to `Fin N`.
  obtain ⟨N, K, b, idx', hN, hK, hb, hdet, hsol, hidxinj⟩ :=
    exists_fin_system K₀ b₀ x₀ hK₀ hb₀ hdet₀ hsol₀
  refine ⟨N, K, b, idx' ∘ Sum.inl, ?_, hK, hb, hdet, ?_,
    hidxinj.comp Sum.inl_injective⟩
  · rw [hN, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  · intro i
    have h := hsol (Sum.inl i)
    simpa [hx₀def] using h

end SaddleSystem

section PositiveAssemblyOfKKT

/-- Positive assembly with the KKT gap hypothesis discharged.
`positive_assembly` took `hgap` (the `θ`-gap lower bound
`1/(3n((6L)!(2n)^{6L})³)`) as a hypothesis, backed by the unformalized
existence of a `≤ 6L` integer KKT system. Here `hgap` is derived:
`exists_kkt_system` builds the system from KKT data (stationarity,
active constraints), `kkt_gap_bound` bounds distinct rescaled weights,
the `D ≤ 3n·max|x_i|²` input is derived from `D = Σ_i d_i w_i²`,
`Σ_i d_i ≤ 3n`, and `kktSolution_abs_le`. Remaining external inputs:
the Arakelov/Ness/Minkowski package of `positive_assembly`; the KKT
data itself (stationarity and active constraints
`Σ_i a_{e,i} w_i = β_e` for the rescaled Kempf weights,
`|a_{e,i}|, |β_e| ≤ 2n`; source formula 6 transcribed 2026-12-13
leaves `b = β` unspecified, natural value `β ≡ 1` unconfirmed);
`θ = 1/n + c·w` on blocks with distinct consecutive weights;
`c·D = 1`; `W ≤ 3L` total blocks. Source-form variant:
`positive_assembly_of_kkt_source`. -/
theorem positive_assembly_of_kkt {n : ℕ} (hn : 1 ≤ n) {L : ℕ} {B : ℝ}
    (Lm : Fin 3 → ℕ) (θ H S dmode : Fin 3 → ℕ → ℝ) (s : ℝ)
    (hs : 3 * s = Real.logb 2 B + 3 / 2 * Real.logb 2 n)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (Lm M) = 0)
    (hθ : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1))
    (hd1mode : ∀ M, ∀ p < Lm M, 1 ≤ dmode M (p + 1))
    (hdnmode : ∀ M, ∀ p < Lm M, dmode M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (Lm M), θ M (p + 1) * dmode M (p + 1) = 1)
    (hS : ∀ M, ∀ p < Lm M, S M p ≤ (H M (p + 1) - H M p) +
      (dmode M (p + 1) / 2) * Real.logb 2 (dmode M (p + 1))
        + dmode M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (Lm M), θ M (p + 1) * S M p)
    (hHnn : ∀ M p, 0 ≤ H M p)
    (hgapnn : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1) - θ M p)
    {W : ℕ} (hW : W ≤ 3 * L) {E : Type*} [Fintype E]
    (d : Fin W → ℕ) (hd1 : ∀ i, 1 ≤ d i) (hdn : ∀ i, d i ≤ n)
    (hdsum : ∑ i, d i ≤ 3 * n)
    (w : Fin W → ℝ) (a : E → Fin W → ℤ) (ha : ∀ e i, |a e i| ≤ 2 * (n : ℤ))
    (β : E → ℤ) (hβ : ∀ e, |β e| ≤ 2 * (n : ℤ))
    (ν : E → ℝ)
    (hstat : ∀ i, (d i : ℝ) * w i = ∑ e, ν e * (a e i : ℝ))
    (hactive : ∀ e, ∑ i, (a e i : ℝ) * w i = (β e : ℝ))
    (c D : ℝ) (hc : 0 < c) (hcD : c * D = 1)
    (hD : D = ∑ i, (d i : ℝ) * (w i) ^ 2)
    (coord : Fin 3 → ℕ → Fin W)
    (hθeq : ∀ M p, 1 ≤ p → p ≤ Lm M →
      θ M p = 1 / (n : ℝ) + c * w (coord M p))
    (hwdistinct : ∀ M p, 1 ≤ p → p < Lm M →
      w (coord M (p + 1)) ≠ w (coord M p))
    (M : Fin 3) {p : ℕ} (hp1 : 1 ≤ p) (hpL : p < Lm M) :
    H M p ≤ (Real.logb 2 B + 3 * Real.logb 2 n) *
      (3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3) := by
  obtain ⟨N, K, b, idx, hN, hK, hb, hdet, hidxsol, -⟩ :=
    exists_kkt_system hn d hd1 hdn w a ha β hβ ν hstat hactive
  have hN6 : N ≤ 6 * L := by omega
  -- The `D ≤ 3n·max|x_i|²` input to `kkt_gap_bound`, derived.
  have hDbound : D ≤ 3 * (n : ℝ)
      * ((N.factorial : ℝ) * (2 * (n : ℝ)) ^ N) ^ 2 := by
    rw [hD]
    set M' : ℝ := (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N with hM'def
    have hM'nn : (0 : ℝ) ≤ M' := by positivity
    have hterm : ∀ i ∈ Finset.univ, (d i : ℝ) * (w i) ^ 2
        ≤ (d i : ℝ) * M' ^ 2 := by
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have habs : |w i| ≤ M' := by
        rw [← hidxsol i]
        exact kktSolution_abs_le K b hK hb hdet (idx i)
      have hsq := pow_le_pow_left₀ (abs_nonneg (w i)) habs 2
      rwa [sq_abs] at hsq
    have hdsumR : ∑ i, (d i : ℝ) ≤ 3 * (n : ℝ) := by
      have h : ((∑ i, d i : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
        exact_mod_cast hdsum
      push_cast at h
      exact h
    calc ∑ i, (d i : ℝ) * (w i) ^ 2
        ≤ ∑ i, (d i : ℝ) * M' ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ i, (d i : ℝ)) * M' ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ 3 * (n : ℝ) * M' ^ 2 :=
          mul_le_mul_of_nonneg_right hdsumR (by positivity)
  -- The gap bound, derived from selection + `kkt_gap_bound`.
  have hgap : ∀ M, ∀ p, 1 ≤ p → p < Lm M →
      1 / (3 * (n : ℝ) * (((6 * L).factorial : ℝ) * (2 * (n : ℝ)) ^ (6 * L)) ^ 3)
        ≤ θ M (p + 1) - θ M p := by
    intro M p hp1 hpL
    have hθgap : θ M (p + 1) - θ M p
        = c * w (coord M (p + 1)) - c * w (coord M p) := by
      rw [hθeq M (p + 1) (by omega) (by omega), hθeq M p hp1 (by omega)]
      ring
    have hij : kktSolution K b (idx (coord M (p + 1)))
        ≠ kktSolution K b (idx (coord M p)) := by
      rw [hidxsol, hidxsol]
      exact hwdistinct M p hp1 hpL
    have hbound := kkt_gap_bound hn hN6 K b hK hb hdet hc hDbound hcD hij
    rw [hidxsol, hidxsol] at hbound
    have hnn : 0 ≤ c * w (coord M (p + 1)) - c * w (coord M p) := by
      rw [← hθgap]
      exact hgapnn M p hpL
    rw [abs_of_nonneg hnn] at hbound
    rwa [hθgap]
  exact positive_assembly (by exact_mod_cast hn) Lm θ H S dmode s hs hH0 hHL
    hθ hd1mode hdnmode hnorm hS hNess hHnn hgapnn hgap M hp1 hpL

/-- Positive assembly with KKT gap discharged, source form: shift
`s` with `3s = log₂ F`, `F := ‖T‖_F` (formulas 1, 4, 6 transcribed
2026-12-13), concluding `H_p ≤ (log₂ F + (3/2) log₂ n) ·
3n((6L)!(2n)^{6L})³`. Same hypotheses as `positive_assembly_of_kkt`
with `hs` in source form; stronger given `F ≤ B n^{3/2}`. -/
theorem positive_assembly_of_kkt_source {n : ℕ} (hn : 1 ≤ n) {L : ℕ} {F : ℝ}
    (Lm : Fin 3 → ℕ) (θ H S dmode : Fin 3 → ℕ → ℝ) (s : ℝ)
    (hs : 3 * s = Real.logb 2 F)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (Lm M) = 0)
    (hθ : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1))
    (hd1mode : ∀ M, ∀ p < Lm M, 1 ≤ dmode M (p + 1))
    (hdnmode : ∀ M, ∀ p < Lm M, dmode M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (Lm M), θ M (p + 1) * dmode M (p + 1) = 1)
    (hS : ∀ M, ∀ p < Lm M, S M p ≤ (H M (p + 1) - H M p) +
      (dmode M (p + 1) / 2) * Real.logb 2 (dmode M (p + 1))
        + dmode M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (Lm M), θ M (p + 1) * S M p)
    (hHnn : ∀ M p, 0 ≤ H M p)
    (hgapnn : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1) - θ M p)
    {W : ℕ} (hW : W ≤ 3 * L) {E : Type*} [Fintype E]
    (d : Fin W → ℕ) (hd1 : ∀ i, 1 ≤ d i) (hdn : ∀ i, d i ≤ n)
    (hdsum : ∑ i, d i ≤ 3 * n)
    (w : Fin W → ℝ) (a : E → Fin W → ℤ) (ha : ∀ e i, |a e i| ≤ 2 * (n : ℤ))
    (β : E → ℤ) (hβ : ∀ e, |β e| ≤ 2 * (n : ℤ))
    (ν : E → ℝ)
    (hstat : ∀ i, (d i : ℝ) * w i = ∑ e, ν e * (a e i : ℝ))
    (hactive : ∀ e, ∑ i, (a e i : ℝ) * w i = (β e : ℝ))
    (c D : ℝ) (hc : 0 < c) (hcD : c * D = 1)
    (hD : D = ∑ i, (d i : ℝ) * (w i) ^ 2)
    (coord : Fin 3 → ℕ → Fin W)
    (hθeq : ∀ M p, 1 ≤ p → p ≤ Lm M →
      θ M p = 1 / (n : ℝ) + c * w (coord M p))
    (hwdistinct : ∀ M p, 1 ≤ p → p < Lm M →
      w (coord M (p + 1)) ≠ w (coord M p))
    (M : Fin 3) {p : ℕ} (hp1 : 1 ≤ p) (hpL : p < Lm M) :
    H M p ≤ (Real.logb 2 F + 3 / 2 * Real.logb 2 n) *
      (3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3) := by
  obtain ⟨N, K, b, idx, hN, hK, hb, hdet, hidxsol, -⟩ :=
    exists_kkt_system hn d hd1 hdn w a ha β hβ ν hstat hactive
  have hN6 : N ≤ 6 * L := by omega
  -- The `D ≤ 3n·max|x_i|²` input to `kkt_gap_bound`, derived.
  have hDbound : D ≤ 3 * (n : ℝ)
      * ((N.factorial : ℝ) * (2 * (n : ℝ)) ^ N) ^ 2 := by
    rw [hD]
    set M' : ℝ := (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N with hM'def
    have hM'nn : (0 : ℝ) ≤ M' := by positivity
    have hterm : ∀ i ∈ Finset.univ, (d i : ℝ) * (w i) ^ 2
        ≤ (d i : ℝ) * M' ^ 2 := by
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have habs : |w i| ≤ M' := by
        rw [← hidxsol i]
        exact kktSolution_abs_le K b hK hb hdet (idx i)
      have hsq := pow_le_pow_left₀ (abs_nonneg (w i)) habs 2
      rwa [sq_abs] at hsq
    have hdsumR : ∑ i, (d i : ℝ) ≤ 3 * (n : ℝ) := by
      have h : ((∑ i, d i : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
        exact_mod_cast hdsum
      push_cast at h
      exact h
    calc ∑ i, (d i : ℝ) * (w i) ^ 2
        ≤ ∑ i, (d i : ℝ) * M' ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ i, (d i : ℝ)) * M' ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ 3 * (n : ℝ) * M' ^ 2 :=
          mul_le_mul_of_nonneg_right hdsumR (by positivity)
  -- The gap bound, derived from selection + `kkt_gap_bound`.
  have hgap : ∀ M, ∀ p, 1 ≤ p → p < Lm M →
      1 / (3 * (n : ℝ) * (((6 * L).factorial : ℝ) * (2 * (n : ℝ)) ^ (6 * L)) ^ 3)
        ≤ θ M (p + 1) - θ M p := by
    intro M p hp1 hpL
    have hθgap : θ M (p + 1) - θ M p
        = c * w (coord M (p + 1)) - c * w (coord M p) := by
      rw [hθeq M (p + 1) (by omega) (by omega), hθeq M p hp1 (by omega)]
      ring
    have hij : kktSolution K b (idx (coord M (p + 1)))
        ≠ kktSolution K b (idx (coord M p)) := by
      rw [hidxsol, hidxsol]
      exact hwdistinct M p hp1 hpL
    have hbound := kkt_gap_bound hn hN6 K b hK hb hdet hc hDbound hcD hij
    rw [hidxsol, hidxsol] at hbound
    have hnn : 0 ≤ c * w (coord M (p + 1)) - c * w (coord M p) := by
      rw [← hθgap]
      exact hgapnn M p hpL
    rw [abs_of_nonneg hnn] at hbound
    rwa [hθgap]
  exact positive_assembly_source (by exact_mod_cast hn) Lm θ H S dmode s hs hH0 hHL
    hθ hd1mode hdnmode hnorm hS hNess hHnn hgapnn hgap M hp1 hpL


end PositiveAssemblyOfKKT

end Research.KempfKKTSelection
