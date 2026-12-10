import LeanFormalization.Lifting.FourierCube
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifting/DualPolynomial.lean

The dual polynomial (Sherstov's orthogonality principle / LP duality,
Lee–Zhang Lemma 1) for the Sherstov / Lee–Zhang approximate-degree
lifting core.

Citations:
* Sherstov, "The Pattern Matrix Method", ECCC TR07-100, Thm 3.3
  (Approximation/Orthogonality Principle: the best uniform error
  `ε*(f, Φ)` equals the modulus of orthogonality `γ*(f, Φ)`, by LP
  duality) and Cor 3.3.1 (dual polynomial): if `deg_ε(f) = d` then
  there is `ψ` with `ψ̂(S) = 0` for `|S| < d`, `∑_z |ψ(z)| = 1` and
  `∑_z ψ(z) f(z) > ε`.
* Lee–Zhang, arXiv:1003.1443, Lemma 1: `f : {-1,+1}^n → {-1,+1}`,
  `d = deg_ε(f)` implies there is `v` with (1) `⟨v, χ_T⟩ = 0` for
  `|T| < d`; (2) `‖v‖₁ = 1`; (3) `⟨v, f⟩ ≥ ε`.

Contents:
* `DualPoly`: the dual-polynomial property (inner-product form of
  orthogonality; `dualPoly_orth_iff_fourierCoeff` records the equivalence
  with the `ψ̂` form, since `⟨ψ, χ_S⟩ = 2^t * ψ̂(S)`).
* `dualPoly_implies_not_approxDegLE`: the easy direction of the
  orthogonality principle — a dual polynomial at degree `d` rules out
  `ε`-approximation at every degree `< d`.
* `approxDegLE_flip`: Sherstov (2.6) in the `{0,1}` / `±1` bookkeeping form:
  approximating `f` to error `ε` is the same as approximating
  `1 - 2f` to error `2ε` (up to the factor `2`).
* `dualPoly_exists_of_not_approxDegLE`: the hard direction, by strict
  separation (Hahn–Banach) of `f` from `W + B`, where `W` is the span of
  the low-degree characters and `B` is the `ε`-ball in the sup norm,
  followed by an explicit Riesz representation of the separating
  functional. See the comments at each step.

Conventions: functions are on the Boolean cube `Fin t → Bool`, valued
in `ℝ`. The ambient space for the separation argument is the plain
function space `(Fin t → Bool) → ℝ` with its sup (Pi) norm; the
separating functional is represented explicitly as an inner product
with `ψ z = ℓ (Pi.single z 1)`, so no abstract Riesz theorem is needed.
-/

namespace Lifting

open scoped Pointwise

/-! ### Linearity of `fourierCoeff` -/

theorem fourierCoeff_zero {t : ℕ} (S : Finset (Fin t)) :
    fourierCoeff (0 : (Fin t → Bool) → ℝ) S = 0 := by
  unfold fourierCoeff
  simp

theorem fourierCoeff_add {t : ℕ} (φ ψ : (Fin t → Bool) → ℝ) (S : Finset (Fin t)) :
    fourierCoeff (φ + ψ) S = fourierCoeff φ S + fourierCoeff ψ S := by
  unfold fourierCoeff
  have h : (∑ z, (φ + ψ) z * char S z)
      = (∑ z, φ z * char S z) + ∑ z, ψ z * char S z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [Pi.add_apply, add_mul]
  rw [h, mul_add]

theorem fourierCoeff_sub {t : ℕ} (φ ψ : (Fin t → Bool) → ℝ) (S : Finset (Fin t)) :
    fourierCoeff (φ - ψ) S = fourierCoeff φ S - fourierCoeff ψ S := by
  unfold fourierCoeff
  have h : (∑ z, (φ - ψ) z * char S z)
      = (∑ z, φ z * char S z) - ∑ z, ψ z * char S z := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [Pi.sub_apply, sub_mul]
  rw [h, mul_sub]

theorem fourierCoeff_smul {t : ℕ} (c : ℝ) (φ : (Fin t → Bool) → ℝ) (S : Finset (Fin t)) :
    fourierCoeff (c • φ) S = c * fourierCoeff φ S := by
  unfold fourierCoeff
  have h : (∑ z, (c • φ) z * char S z) = c * ∑ z, φ z * char S z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  ring

theorem fourierCoeff_const {t : ℕ} (c : ℝ) (S : Finset (Fin t)) :
    fourierCoeff (fun _ => c) S = if S = ∅ then c else 0 := by
  unfold fourierCoeff
  have hsum : (∑ z, (fun _ => c) z * char S z) = c * ∑ z, char S z := by
    rw [Finset.mul_sum]
  rw [hsum, sum_char]
  by_cases hS : S = ∅
  · rw [ite_eq_left hS, ite_eq_left hS, zpow_neg, zpow_natCast]
    calc ((2 : ℝ) ^ t)⁻¹ * (c * (2 : ℝ) ^ t)
        = c * (((2 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ t) := by ring
      _ = c := by rw [inv_mul_cancel₀ (by positivity), mul_one]
  · rw [ite_eq_right hS, ite_eq_right hS]
    simp

theorem fourierCoeff_char {t : ℕ} (S T : Finset (Fin t)) :
    fourierCoeff (char S) T = if S = T then 1 else 0 := by
  unfold fourierCoeff
  rw [char_orth S T]
  by_cases hST : S = T
  · rw [ite_eq_left hST, ite_eq_left hST, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (by positivity)]
  · rw [ite_eq_right hST, ite_eq_right hST, mul_zero]

/-! ### `degLE` is preserved by linear operations -/

theorem degLE_zero {t : ℕ} (d : ℕ) : degLE (0 : (Fin t → Bool) → ℝ) d := by
  intro S _
  exact fourierCoeff_zero S

theorem degLE_add {t : ℕ} {φ ψ : (Fin t → Bool) → ℝ} {d : ℕ}
    (hφ : degLE φ d) (hψ : degLE ψ d) : degLE (φ + ψ) d := by
  intro S hS
  rw [fourierCoeff_add, hφ S hS, hψ S hS, add_zero]

theorem degLE_sub {t : ℕ} {φ ψ : (Fin t → Bool) → ℝ} {d : ℕ}
    (hφ : degLE φ d) (hψ : degLE ψ d) : degLE (φ - ψ) d := by
  intro S hS
  rw [fourierCoeff_sub, hφ S hS, hψ S hS, sub_zero]

theorem degLE_smul {t : ℕ} {c : ℝ} {φ : (Fin t → Bool) → ℝ} {d : ℕ}
    (h : degLE φ d) : degLE (c • φ) d := by
  intro S hS
  rw [fourierCoeff_smul, h S hS, mul_zero]

theorem degLE_const {t : ℕ} (c : ℝ) (d : ℕ) : degLE (fun _ : Fin t → Bool => c) d := by
  intro S hS
  rw [fourierCoeff_const, ite_eq_right]
  intro hSeq
  rw [hSeq, Finset.card_empty] at hS
  exact absurd hS (Nat.not_lt_zero d)

/-! ### The dual polynomial -/

/-- The dual polynomial property (Sherstov Cor 3.3.1 / Lee–Zhang Lemma 1):
`ψ` is orthogonal to every character of degree `< d`, has `ℓ¹` norm `1`,
and correlates with `f` by more than `ε`. The orthogonality is stated
in inner-product form, `∑ z, ψ z * χ_S z = 0`; since
`⟨ψ, χ_S⟩ = 2 ^ t * ψ̂(S)` (see `fourierCoeff_eq_div`), this is
equivalent to `ψ̂(S) = 0` (see `dualPoly_orth_iff_fourierCoeff`). -/
def DualPoly {t : ℕ} (ε : ℝ) (f : (Fin t → Bool) → ℝ) (d : ℕ)
    (ψ : (Fin t → Bool) → ℝ) : Prop :=
  (∀ S : Finset (Fin t), S.card < d → ∑ z, ψ z * char S z = 0) ∧
  (∑ z, |ψ z| = 1) ∧
  (∑ z, ψ z * f z > ε)

/-- Inner-product orthogonality is the same as vanishing Fourier
coefficient: `⟨ψ, χ_S⟩ = 2 ^ t * ψ̂(S)`. -/
theorem dualPoly_orth_iff_fourierCoeff {t : ℕ} {ψ : (Fin t → Bool) → ℝ}
    (S : Finset (Fin t)) :
    (∑ z, ψ z * char S z = 0) ↔ fourierCoeff ψ S = 0 := by
  unfold fourierCoeff
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    have hne : (2 : ℝ) ^ (-(t : ℤ)) ≠ 0 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp h).resolve_left hne

/-! ### Easy direction: a dual polynomial rules out approximation -/

/-- The key computation: a dual polynomial is orthogonal to every
low-degree approximant, because `⟨ψ, φ⟩ = ∑_S φ̂(S) ⟨ψ, χ_S⟩` and
each term vanishes — either `|S| ≤ d' < d` (dual orthogonality) or
`|S| > d'` (the degree bound on `φ`). -/
theorem inner_psi_phi_eq_zero {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ} {d d' : ℕ}
    {ψ φ : (Fin t → Bool) → ℝ} (hdual : DualPoly ε f d ψ)
    (hd : d' < d) (hdeg : degLE φ d') :
    ∑ z, ψ z * φ z = 0 := by
  obtain ⟨horth, _, _⟩ := hdual
  calc ∑ z, ψ z * φ z
      = ∑ z, ψ z * (∑ S : Finset (Fin t), fourierCoeff φ S * char S z) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [fourier_inversion φ z]
    _ = ∑ z, ∑ S : Finset (Fin t), ψ z * (fourierCoeff φ S * char S z) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
    _ = ∑ S : Finset (Fin t), ∑ z, ψ z * (fourierCoeff φ S * char S z) :=
        Finset.sum_comm
    _ = ∑ S : Finset (Fin t), fourierCoeff φ S * (∑ z, ψ z * char S z) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro S _
        by_cases hSc : S.card ≤ d'
        · rw [horth S (lt_of_le_of_lt hSc hd), mul_zero]
        · rw [hdeg S (not_le.mp hSc), zero_mul]

/-- Easy direction of the orthogonality principle: if `ψ` is a dual
polynomial for `f` at degree `d`, then `f` is not `ε`-approximable at
any degree `d' < d`. The contradiction is strict: `⟨ψ, f⟩ > ε` while
`⟨ψ, φ⟩ = 0` forces `|⟨ψ, f⟩| ≤ ε`. -/
theorem dualPoly_implies_not_approxDegLE {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ}
    {d : ℕ} {ψ : (Fin t → Bool) → ℝ} (hdual : DualPoly ε f d ψ) :
    ∀ d' : ℕ, d' < d → ¬ ApproxDegLE ε f d' := by
  intro d' hd happ
  obtain ⟨φ, hdeg, happrox⟩ := happ
  have h0 : ∑ z, ψ z * φ z = 0 := inner_psi_phi_eq_zero hdual hd hdeg
  obtain ⟨_, hnorm, hcorr⟩ := hdual
  have hbound : |∑ z, ψ z * f z| ≤ ε := by
    have h1 : |∑ z, ψ z * f z| = |∑ z, ψ z * (f z - φ z)| := by
      congr 1
      have hsum : (∑ z, ψ z * f z)
          = (∑ z, ψ z * (f z - φ z)) + (∑ z, ψ z * φ z) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        ring
      rw [hsum, h0, add_zero]
    rw [h1]
    calc |∑ z, ψ z * (f z - φ z)|
        ≤ ∑ z, |ψ z * (f z - φ z)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z, |ψ z| * |f z - φ z| := by
          apply Finset.sum_congr rfl
          intro z _
          rw [abs_mul]
      _ ≤ ∑ z, |ψ z| * ε := by
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left (happrox z) (abs_nonneg _)
      _ = ε := by
          rw [← Finset.sum_mul, hnorm, one_mul]
  have h2 : ∑ z, ψ z * f z ≤ |∑ z, ψ z * f z| := le_abs_self _
  linarith

/-! ### Bridge lemma: `{0,1}`-valued vs `±1`-valued approximate degree -/

/-- Sherstov (2.6) in bookkeeping form: if `φ` `ε`-approximates `f`
with degree `≤ d`, then `1 - 2φ` `2ε`-approximates `1 - 2f` with the
same degree. The degree is preserved because the constant function `1`
has Fourier support only at `S = ∅` (see `fourierCoeff_const` /
`degLE_const`). Hence `deg_ε(f*) = deg_{ε/2}(f)` for `f* = 1 - 2f`,
up to the factor `2` recorded here. -/
theorem approxDegLE_flip {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ} {d : ℕ}
    (h : ApproxDegLE ε f d) :
    ApproxDegLE (2 * ε) (fun z => 1 - 2 * f z) d := by
  obtain ⟨φ, hdeg, happrox⟩ := h
  have hdeg' : degLE ((fun _ : Fin t → Bool => (1 : ℝ)) - ((2 : ℝ) • φ)) d :=
    degLE_sub (degLE_const 1 d) (degLE_smul hdeg)
  have happ' : ∀ z, |(fun z => 1 - 2 * f z) z
      - ((fun _ : Fin t → Bool => (1 : ℝ)) - ((2 : ℝ) • φ)) z| ≤ 2 * ε := by
    intro z
    have hsub : (fun z => 1 - 2 * f z) z
        - ((fun _ : Fin t → Bool => (1 : ℝ)) - ((2 : ℝ) • φ)) z
        = 2 * (φ z - f z) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos (by norm_num),
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (happrox z) (by norm_num)
  exact ⟨(fun _ : Fin t → Bool => (1 : ℝ)) - ((2 : ℝ) • φ), hdeg', happ'⟩

/-! ### Hard direction: a dual polynomial from non-approximability -/

/-- The span of the characters of degree `< d`, as a submodule of the
function space `(Fin t → Bool) → ℝ` (with its sup norm). -/
def charSpan {t : ℕ} (d : ℕ) : Submodule ℝ ((Fin t → Bool) → ℝ) :=
  Submodule.span ℝ {χ | ∃ S : Finset (Fin t), S.card < d ∧ χ = char S}

/-- The `ε`-ball in the sup norm: functions bounded pointwise by `ε`. -/
def ballSet {t : ℕ} (ε : ℝ) : Set ((Fin t → Bool) → ℝ) :=
  {g | ∀ z, |g z| ≤ ε}

/-- A function of degree `≤ d` lies in the span of the characters of
degree `< d + 1` (Fourier inversion). -/
theorem mem_charSpan_of_degLE {t : ℕ} {φ : (Fin t → Bool) → ℝ} {d : ℕ}
    (h : degLE φ d) : φ ∈ charSpan (d + 1) := by
  have hinv : φ = ∑ S : Finset (Fin t), fourierCoeff φ S • char S := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact fourier_inversion φ z
  have hsub : (∑ S ∈ Finset.univ.filter (fun S => S.card < d + 1),
        fourierCoeff φ S • char S)
      = ∑ S : Finset (Fin t), fourierCoeff φ S • char S := by
    apply Finset.sum_subset (Finset.filter_subset _ Finset.univ)
    intro S _ hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [h S (Nat.lt_of_succ_le (not_lt.mp hS)), zero_smul]
  rw [hinv, ← hsub]
  apply Submodule.sum_mem
  intro S hS
  rw [Finset.mem_filter] at hS
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS.2, rfl⟩)

/-- Conversely, every element of the span of the characters of degree
`< d + 1` has degree `≤ d`. -/
theorem degLE_of_mem_charSpan {t : ℕ} {φ : (Fin t → Bool) → ℝ} {d : ℕ}
    (h : φ ∈ charSpan (d + 1)) : degLE φ d := by
  refine Submodule.span_induction (p := fun g _ => degLE g d) ?_ ?_ ?_ ?_ h
  · rintro x ⟨S, hS, rfl⟩
    intro T hT
    rw [fourierCoeff_char, ite_eq_right]
    intro hST
    rw [← hST] at hT
    exact Nat.lt_irrefl d (lt_of_lt_of_le hT (Nat.lt_succ_iff.mp hS))
  · exact degLE_zero d
  · intro x y _ _ hx hy
    exact degLE_add hx hy
  · intro a x _ hx
    exact degLE_smul hx

/-- `ε`-approximability at degree `d` is membership of `f` in
`W + B`, where `W` is the span of the characters of degree `< d + 1`
and `B` is the `ε`-ball in the sup norm. -/
theorem approxDegLE_iff_mem_add {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ} {d : ℕ} :
    ApproxDegLE ε f d ↔
      f ∈ (charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) + ballSet (t := t) ε := by
  constructor
  · rintro ⟨φ, hdeg, happrox⟩
    have hφ : φ ∈ (charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) :=
      mem_charSpan_of_degLE hdeg
    have hb : f - φ ∈ ballSet ε := by
      intro z
      exact happrox z
    refine Set.mem_add.mpr ⟨φ, hφ, f - φ, hb, ?_⟩
    simp
  · intro hf
    rw [Set.mem_add] at hf
    obtain ⟨w, hw, b, hb, hwb⟩ := hf
    refine ⟨w, degLE_of_mem_charSpan hw, fun z => ?_⟩
    have h1 : f z = w z + b z := by
      rw [← hwb]
      rfl
    have h2 : f z - w z = b z := by
      rw [h1, add_sub_cancel_left]
    rw [h2]
    exact hb z

theorem ballSet_closed {t : ℕ} (ε : ℝ) : IsClosed (ballSet (t := t) ε) := by
  have h : ballSet (t := t) ε
      = ⋂ z : Fin t → Bool, (fun g : (Fin t → Bool) → ℝ => g z) ⁻¹' Set.Icc (-ε) ε := by
    ext g
    simp only [ballSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Icc, abs_le]
  rw [h]
  exact isClosed_iInter fun z => isClosed_Icc.preimage (continuous_apply z)

theorem ballSet_convex {t : ℕ} (ε : ℝ) : Convex ℝ (ballSet (t := t) ε) := by
  intro x hx y hy a b ha hb hab z
  have h1 : (a • x + b • y) z = a * x z + b * y z := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  calc |a * x z + b * y z| ≤ |a * x z| + |b * y z| := abs_add_le _ _
    _ = a * |x z| + b * |y z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ε + b * ε := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hx z) ha
        · exact mul_le_mul_of_nonneg_left (hy z) hb
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- Pointwise boundedness by `ε ≥ 0` bounds the sup norm. -/
theorem norm_le_of_mem_ballSet {t : ℕ} {ε : ℝ} {g : (Fin t → Bool) → ℝ}
    (hg : g ∈ ballSet ε) (hε : 0 ≤ ε) : ‖g‖ ≤ ε := by
  rw [Pi.norm_def]
  have hle : ∀ b : Fin t → Bool, ‖g b‖₊ ≤ (⟨ε, hε⟩ : NNReal) := by
    intro b
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnNorm, Real.norm_eq_abs]
    exact hg b
  rw [show ε = ((⟨ε, hε⟩ : NNReal) : ℝ) from rfl]
  apply NNReal.coe_le_coe.mp
  exact Finset.sup_le (fun b _ => hle b)

theorem ballSet_isCompact {t : ℕ} (ε : ℝ) : IsCompact (ballSet (t := t) ε) := by
  by_cases hε : ε < 0
  · have hempty : ballSet (t := t) ε = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro g hg
      have h1 := hg (fun _ => false)
      have h2 : (0 : ℝ) ≤ |g (fun _ => false)| := abs_nonneg _
      linarith
    rw [hempty]
    exact isCompact_empty
  · have hε' : 0 ≤ ε := not_lt.mp hε
    apply Metric.isCompact_of_isClosed_isBounded (ballSet_closed (t := t) ε)
    rw [isBounded_iff_forall_norm_le]
    exact ⟨ε, fun g hg => norm_le_of_mem_ballSet hg hε'⟩

/-- `W + B` is closed: `W` is a finite-dimensional subspace (hence
closed) and `B` is compact, so a sequence in `W + B` has a subsequence
whose `B`-part converges, forcing the `W`-part to converge too. -/
theorem isClosed_add_charSpan_ballSet {t : ℕ} (d : ℕ) (ε : ℝ) :
    IsClosed ((charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) + ballSet (t := t) ε) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  choose w hw b hb hub using fun n => Set.mem_add.mp (hu n)
  obtain ⟨blim, hblim, φ, hφ, hlim⟩ := (ballSet_isCompact (t := t) ε).tendsto_subseq hb
  have hwlim : Filter.Tendsto (w ∘ φ) Filter.atTop (nhds (x - blim)) := by
    have hsub : Filter.Tendsto (fun n => u (φ n) - b (φ n)) Filter.atTop
        (nhds (x - blim)) :=
      (hx.comp hφ.tendsto_atTop).sub hlim
    have hweq : ∀ n, w (φ n) = u (φ n) - b (φ n) := fun n =>
      eq_sub_of_add_eq (hub (φ n))
    exact Filter.Tendsto.congr (fun n => (hweq n).symm) hsub
  have hxW : x - blim ∈ charSpan (d + 1) :=
    (Submodule.isClosed_of_finiteDimensional (charSpan (d + 1) (t := t))).mem_of_tendsto hwlim
      (Filter.Eventually.of_forall fun n => hw (φ n))
  refine Set.mem_add.mpr ⟨x - blim, hxW, blim, hblim, ?_⟩
  simp

/-- Hard direction of the orthogonality principle (Sherstov Thm 3.3 /
Lee–Zhang Lemma 1): if `f` is not `ε`-approximable at degree `d`
(with `ε ≥ 0`), then there is a dual polynomial at degree `d + 1`.

Convention: `DualPoly ε f (d + 1) ψ` is orthogonal to characters of
degree `< d + 1`, i.e. `≤ d`, matching non-approximability at degree
`d` (the `d' = d` case of the easy direction would need `d' < d + 1`).

The hypothesis `0 ≤ ε` is needed. For `ε < 0`, `¬ ApproxDegLE ε f d`
holds vacuously, but when `d ≥ 2 ^ t` the characters span the whole
space, so no `ψ` with `‖ψ‖₁ = 1` can be orthogonal to all of them and
the statement would be false.

Proof: separate `f` from the closed convex set `W + B` by strict
Hahn–Banach separation; the separating functional vanishes on `W`
(else it is unbounded on the line through a point of `W`) and is
represented explicitly as an inner product with
`ψ z = ℓ (Pi.single z 1)`; the maximiser
`b* z = ε` if `ψ z ≥ 0` else `-ε` over `B` gives
`ε ‖ψ‖₁ < u < ⟨ψ, f⟩`, and normalising `ψ` to `‖ψ‖₁ = 1` yields the
dual polynomial. -/
theorem dualPoly_exists_of_not_approxDegLE {t : ℕ} {ε : ℝ} {f : (Fin t → Bool) → ℝ}
    {d : ℕ} (hε : 0 ≤ ε) (h : ¬ ApproxDegLE ε f d) :
    ∃ ψ, DualPoly ε f (d + 1) ψ := by
  have hmem : f ∉ (charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) + ballSet (t := t) ε := by
    intro hf
    exact h (approxDegLE_iff_mem_add.mpr hf)
  obtain ⟨ℓ, u, hsep, hlt⟩ := geometric_hahn_banach_closed_point
    ((Submodule.convex (charSpan (d + 1) (t := t))).add (ballSet_convex (t := t) ε))
    (isClosed_add_charSpan_ballSet d ε) hmem
  have h0ball : (0 : (Fin t → Bool) → ℝ) ∈ ballSet ε := by
    intro z
    simp only [Pi.zero_apply, abs_zero]
    exact hε
  -- The separating functional vanishes on `W`.
  have hℓW : ∀ w ∈ charSpan (d + 1), ℓ w = 0 := by
    intro w hw
    by_contra hne
    have h0 : ∀ c : ℝ, c * ℓ w < u := by
      intro c
      have hmem' : c • w ∈ (charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) + ballSet (t := t) ε :=
        Set.mem_add.mpr ⟨c • w, Submodule.smul_mem (charSpan (d + 1) (t := t)) _ hw, 0, h0ball, by simp⟩
      have hle := hsep _ hmem'
      rwa [map_smul, smul_eq_mul] at hle
    have hbig := h0 ((|u| + 1) / ℓ w)
    rw [div_mul_cancel₀ _ hne] at hbig
    have habs := le_abs_self u
    linarith
  -- Explicit Riesz representation: `ψ z = ℓ (Pi.single z 1)`.
  set ψ : (Fin t → Bool) → ℝ := fun z => ℓ (Pi.single z (1 : ℝ)) with hψdef
  have hψ : ∀ z, ψ z = ℓ (Pi.single z (1 : ℝ)) := fun z => rfl
  have hrep : ∀ g : (Fin t → Bool) → ℝ, ℓ g = ∑ z, ψ z * g z := by
    intro g
    have hdecomp : g = ∑ z, g z • (Pi.single z (1 : ℝ) : (Fin t → Bool) → ℝ) := by
      funext w
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_smul, smul_eq_mul, hψ z]
    exact mul_comm _ _
  -- `ψ` is orthogonal to the low-degree characters.
  have hψorth : ∀ S : Finset (Fin t), S.card < d + 1 → ∑ z, ψ z * char S z = 0 := by
    intro S hS
    rw [← hrep (char S)]
    exact hℓW (char S) (Submodule.subset_span ⟨S, hS, rfl⟩)
  -- `ψ` has positive `ℓ¹` norm (else `ℓ = 0`, contradicting separation).
  have hψpos : 0 < ∑ z, |ψ z| := by
    have hnn : 0 ≤ ∑ z, |ψ z| := Finset.sum_nonneg (fun z _ => abs_nonneg _)
    by_contra hcon
    have hzero : ∑ z, |ψ z| = 0 := le_antisymm (not_lt.mp hcon) hnn
    have hψz : ∀ z, ψ z = 0 := by
      intro z
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => abs_nonneg (ψ z))).mp hzero z (Finset.mem_univ z)
      exact abs_eq_zero.mp hz
    have hℓf : ℓ f = 0 := by
      rw [hrep f]
      apply Finset.sum_eq_zero
      intro z _
      rw [hψz z, zero_mul]
    have h0mem : (0 : (Fin t → Bool) → ℝ)
        ∈ (charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) + ballSet (t := t) ε :=
      Set.mem_add.mpr ⟨0, Submodule.zero_mem (charSpan (d + 1) (t := t)), 0, h0ball, add_zero 0⟩
    have h0lt := hsep 0 h0mem
    rw [map_zero] at h0lt
    linarith
  -- The maximiser over `B`: `b* z = ε` if `ψ z ≥ 0` else `-ε`.
  set bstar : (Fin t → Bool) → ℝ := fun z => if 0 ≤ ψ z then ε else -ε with hbstardef
  have hbstar_mem : bstar ∈ ballSet ε := by
    intro z
    show |if 0 ≤ ψ z then ε else -ε| ≤ ε
    by_cases hz : 0 ≤ ψ z
    · rw [ite_eq_left hz]
      exact le_of_eq (abs_of_nonneg hε)
    · rw [ite_eq_right hz]
      exact le_of_eq (by rw [abs_neg, abs_of_nonneg hε])
  have hbstar_inner : ∑ z, ψ z * bstar z = ε * ∑ z, |ψ z| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    show ψ z * (if 0 ≤ ψ z then ε else -ε) = ε * |ψ z|
    by_cases hz : 0 ≤ ψ z
    · rw [ite_eq_left hz, abs_of_nonneg hz]
      exact mul_comm _ _
    · rw [ite_eq_right hz, abs_of_neg (lt_of_not_ge hz)]
      ring
  have hkey : ε * ∑ z, |ψ z| < u := by
    have hmem' : bstar ∈ (charSpan (d + 1) (t := t) : Set ((Fin t → Bool) → ℝ)) + ballSet (t := t) ε :=
      Set.mem_add.mpr ⟨0, Submodule.zero_mem (charSpan (d + 1) (t := t)), bstar, hbstar_mem, zero_add _⟩
    have hle := hsep bstar hmem'
    rw [hrep bstar, hbstar_inner] at hle
    exact hle
  -- Normalise `ψ` to `ℓ¹` norm `1`.
  refine ⟨(∑ z, |ψ z|)⁻¹ • ψ, ?_, ?_, ?_⟩
  · intro S hS
    have h1 : ∀ z, ((∑ z, |ψ z|)⁻¹ • ψ) z * char S z
        = (∑ z, |ψ z|)⁻¹ * (ψ z * char S z) := by
      intro z
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.mul_sum,
      hψorth S hS, mul_zero]
  · have h1 : ∀ z, |((∑ z, |ψ z|)⁻¹ • ψ) z| = (∑ z, |ψ z|)⁻¹ * |ψ z| := by
      intro z
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hψpos)]
    rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.mul_sum,
      inv_mul_cancel₀ (ne_of_gt hψpos)]
  · have h1 : ∀ z, ((∑ z, |ψ z|)⁻¹ • ψ) z * f z
        = (∑ z, |ψ z|)⁻¹ * (ψ z * f z) := by
      intro z
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.mul_sum]
    have h2 : (∑ z, ψ z * f z) = ℓ f := (hrep f).symm
    rw [h2]
    have h3 : (∑ z, |ψ z|)⁻¹ * (ε * ∑ z, |ψ z|) = ε := by
      calc (∑ z, |ψ z|)⁻¹ * (ε * ∑ z, |ψ z|)
          = ε * ((∑ z, |ψ z|)⁻¹ * ∑ z, |ψ z|) := by ring
        _ = ε * 1 := by rw [inv_mul_cancel₀ (ne_of_gt hψpos)]
        _ = ε := mul_one ε
    rw [← h3]
    exact mul_lt_mul_of_pos_left (lt_trans hkey hlt) (inv_pos.mpr hψpos)

end Lifting
