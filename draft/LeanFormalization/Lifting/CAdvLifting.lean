import LeanFormalization.Lifting.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting/CAdvLifting.lean

Abstract assembly of Theorem 15 of Anshu–Ben-David–Kundu (CCC 2021,
arXiv:2012.03415, §4): if `G` is a constant-sized versatile gadget, then
`QCC^r (f ∘ G) = Ω̃(CAdv(f) / r²)` — unconditional, and at `r = 1` this is
`QCC¹ (f ∘ G) = Ω̃(CAdv(f))`.

**Honest scope — read before citing this file.** What is proved here is the
ABSTRACT assembly of that theorem, not the theorem itself. The proof in the
paper defines a weight assignment `q'(z, i)` from the protocol's information
terms and shows two information-theoretic bounds:

  (a) `(1/r) Σᵢ q'(z, i) = (1/r) · HQIC ≤ QIC ≤ QCC(Π)`, and
  (b) feasibility `Σ_{i : zᵢ ≠ wᵢ} min{q'(z,i), q'(w,i)} = Ω̃(1/r)`.

This file proves that IF a weight assignment satisfies the two bounds
(hypotheses `(hsum)` and `(hfeas)` of `cadv_lifting_assembly`), THEN the
lifting bound `cadv f ≤ (r² / c) * C` follows, by normalizing `q'` into a
feasible weight scheme for `CAdv`. The bounds themselves are statements
about quantum information cost (QIC / HQIC) and are NOT proved here; they
are the missing QIC machinery, documented in the cluster's gap note
(`PROGRESS.md`: "QIC chain rules / HQIC sandwich (Anshu L4)"). The `Ω̃` in
the paper hides polylog(`r`) factors; this Lean version uses explicit
constants `c` and `C` instead.

Definitions follow the paper's §2.2.2 exactly: for a (possibly partial)
Boolean function `f`, `CAdv(f)` is the minimum over weight schemes
`q(x, i) ≥ 0` of `max_x Σᵢ q(x, i)`, subject to feasibility: for all `x, y`
with `f(x) ≠ f(y)` (for relations: `f(x) ∩ f(y) = ∅`),
`Σ_{i : xᵢ ≠ yᵢ} min{q(x,i), q(y,i)} ≥ 1`.

The paper states Theorem 15 for relations. What is formalized here is the
TOTAL-function case `f : QueryInput n → Bool`; the relation case would
need a set-valued `f` and is not attempted.

No `sorry`, `admit`, or `axiom` anywhere in this file.
-/

namespace Lifting

/-- A CAdv weight scheme: one non-negative real weight per input `x` and
index `i` (paper §2.2.2). -/
abbrev CAdvWeight (n : ℕ) : Type := QueryInput n → Fin n → ℝ

/-- Feasibility of a CAdv weight scheme for a total Boolean function `f`
(paper §2.2.2): all weights are non-negative, and for every pair of inputs
with different outputs the distinguishing indices carry total `min`-weight
at least `1`. -/
def CAdvFeasible {n : ℕ} (f : QueryInput n → Bool) (q : CAdvWeight n) : Prop :=
  (∀ x i, 0 ≤ q x i) ∧
    ∀ x y, f x ≠ f y →
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), min (q x i) (q y i)

/-- The cost of a weight scheme: the maximum over inputs of the total weight
`Σᵢ q(x, i)` (paper §2.2.2). -/
noncomputable def cadvCost {n : ℕ} (q : CAdvWeight n) : ℝ :=
  (Finset.univ.image (fun x => ∑ i, q x i)).max' (Finset.univ_nonempty.image _)

/-- Every input's total weight is at most the cost. -/
theorem cadvCost_ge {n : ℕ} (q : CAdvWeight n) (x : QueryInput n) :
    ∑ i, q x i ≤ cadvCost q := by
  unfold cadvCost
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩

/-- The cost of a non-negative weight scheme is non-negative. -/
theorem cadvCost_nonneg {n : ℕ} (q : CAdvWeight n) (hq : ∀ x i, 0 ≤ q x i) :
    0 ≤ cadvCost q :=
  le_trans (Finset.sum_nonneg (fun i _ => hq (fun _ => false) i)) (cadvCost_ge q _)

/-- The classical adversary bound `CAdv(f)` (paper §2.2.2): the infimum of
the costs of all feasible weight schemes. -/
noncomputable def cadv {n : ℕ} (f : QueryInput n → Bool) : ℝ :=
  sInf {c | ∃ q, CAdvFeasible f q ∧ cadvCost q = c}

/-- `CAdv(f)` is at most the cost of any feasible weight scheme. -/
theorem cadv_le_of_feasible {n : ℕ} {f : QueryInput n → Bool} {q : CAdvWeight n}
    (hq : CAdvFeasible f q) : cadv f ≤ cadvCost q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨q', hq', rfl⟩
    exact cadvCost_nonneg q' hq'.1
  · exact ⟨q, hq, rfl⟩

/-- Abstract assembly of Anshu–Ben-David–Kundu Theorem 15 (arXiv:2012.03415,
§4). Given a protocol-derived weight assignment `q'` whose total weight is
bounded by `r * C` (the `(1/r) · HQIC ≤ QCC` bound (a), in the form
`Σᵢ q'(z, i) ≤ r * C`) and whose distinguishing `min`-weight is at least
`c / r` (the feasibility bound (b), in the form `(c/r) ≤ Σ min q'`), the
normalized scheme `q(z, i) := q'(z, i) * (r / c)` is feasible for `CAdv`,
and its cost is at most `(r² / c) * C`, hence `cadv f ≤ (r² / c) * C`.
The `Ω̃` of the paper is the explicit constants `c`, `C` here. -/
theorem cadv_lifting_assembly {n : ℕ} (f : QueryInput n → Bool) {r : ℕ} (hr : 1 ≤ r)
    {c C : ℝ} (hc : 0 < c) (q' : CAdvWeight n)
    (h0 : ∀ z i, 0 ≤ q' z i)
    (hsum : ∀ z, ∑ i, q' z i ≤ (r : ℝ) * C)
    (hfeas : ∀ z w, f z ≠ f w →
      (c / r) ≤ ∑ i ∈ Finset.univ.filter (fun i => z i ≠ w i),
        min (q' z i) (q' w i)) :
    cadv f ≤ ((r : ℝ) ^ 2 / c) * C := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have hcne : c ≠ 0 := ne_of_gt hc
  set s : ℝ := (r : ℝ) / c with hs
  have hs_nn : 0 ≤ s := div_nonneg (le_of_lt hrpos) (le_of_lt hc)
  have hone : (c / (r : ℝ)) * s = 1 := by
    rw [hs, div_mul_div_comm, mul_comm (r : ℝ) c, div_self (mul_ne_zero hcne hrne)]
  set q : CAdvWeight n := fun z i => q' z i * s with hq_def
  -- Normalizing `q'` by the factor `r / c` yields a feasible scheme.
  have hq_feas : CAdvFeasible f q := by
    refine ⟨?_, ?_⟩
    · intro z i
      exact mul_nonneg (h0 z i) hs_nn
    · intro z w hzw
      have hsum_eq :
          ∑ i ∈ Finset.univ.filter (fun i => z i ≠ w i), min (q z i) (q w i)
            = (∑ i ∈ Finset.univ.filter (fun i => z i ≠ w i),
                min (q' z i) (q' w i)) * s := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [hq_def]
        exact (min_mul_of_nonneg _ _ hs_nn).symm
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_right (hfeas z w hzw) hs_nn
      rw [hone] at hmul
      exact hmul
  -- The normalized scheme costs at most `(r² / c) * C`.
  have hq_cost : cadvCost q ≤ ((r : ℝ) ^ 2 / c) * C := by
    apply Finset.max'_le
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    have hsum_x : ∑ i, q x i = (∑ i, q' x i) * s := by
      simp only [hq_def]
      exact (Finset.sum_mul _ _ _).symm
    rw [hsum_x]
    have hle := mul_le_mul_of_nonneg_right (hsum x) hs_nn
    have heq : ((r : ℝ) * C) * s = ((r : ℝ) ^ 2 / c) * C := by
      rw [hs]
      field_simp
    rw [← heq]
    exact hle
  exact le_trans (cadv_le_of_feasible hq_feas) hq_cost

/-- The `r = 1` specialization of the assembly: at one round, a weight
assignment with total weight at most `C` and distinguishing `min`-weight at
least `c` gives `cadv f ≤ (1 / c) * C` — the abstract form of
`QCC¹ (f ∘ G) = Ω̃(CAdv(f))` in Theorem 15. -/
theorem cadv_lifting_r1 {n : ℕ} (f : QueryInput n → Bool)
    {c C : ℝ} (hc : 0 < c) (q' : CAdvWeight n)
    (h0 : ∀ z i, 0 ≤ q' z i)
    (hsum : ∀ z, ∑ i, q' z i ≤ C)
    (hfeas : ∀ z w, f z ≠ f w →
      c ≤ ∑ i ∈ Finset.univ.filter (fun i => z i ≠ w i), min (q' z i) (q' w i)) :
    cadv f ≤ (1 / c) * C := by
  have hsum1 : ∀ z, ∑ i, q' z i ≤ ((1 : ℕ) : ℝ) * C := by
    intro z
    simpa using hsum z
  have hfeas1 : ∀ z w, f z ≠ f w →
      (c / ((1 : ℕ) : ℝ)) ≤ ∑ i ∈ Finset.univ.filter (fun i => z i ≠ w i),
        min (q' z i) (q' w i) := by
    intro z w hzw
    simpa using hfeas z w hzw
  have h := cadv_lifting_assembly f (r := 1) (by norm_num) hc q' h0 hsum1 hfeas1
  simpa using h

end Lifting
