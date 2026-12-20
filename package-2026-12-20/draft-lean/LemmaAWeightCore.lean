import Mathlib.Tactic

/-!
# LemmaAWeightCore.lean

Algebraic cores for the weight-inequality / Farkas approach to Lemma A
(add-one matching for `T_coupled`), see
`~/workspace/quantum-lifting/lemma-a-weight-proof.md`.

Scope, honestly: these are the abstract implications used in the weight
argument.  They do **not** construct the matching coefficients for
`T_coupled`, and they do not prove Lemma A.  The missing input is exactly
a coefficient family whose coverage satisfies the sign condition in
`coverage_bound` with a positive defect, or an equivalent Farkas
certificate as in `farkas_low_neg`.
-/

namespace Research.LemmaAWeightCore

open Finset

/-- If each low coordinate is at most the corresponding mode threshold
and the thresholds sum to at most zero, then the low triple is at most
zero.  This is the reduction from Lemma A to a threshold-sum bound. -/
theorem low_triple_nonpos_of_thresholds
    {x y z p q r : ℝ} (hx : x ≤ p) (hy : y ≤ q) (hz : z ≤ r)
    (hpqr : p + q + r ≤ 0) :
    x + y + z ≤ 0 := by
  linarith

/-- Coverage bound for one mode.

Let `w` be zero-sum weights on a finite coordinate set, `c` the coverage
of those coordinates by nonnegative entry coefficients, and `p` a
threshold.  The sign condition `(c i - 1) * (w i - p) ≤ 0` encodes:
low coordinates (`w i ≤ p`) have coverage at least `1`, alpha coordinates
(`w i ≥ p`) have coverage at most `1`, and Block-2 coordinates have
coverage exactly `1`.  Then the covered weight sum is at most
`(∑ c - card) * p`. -/
theorem coverage_bound {ι : Type*} [Fintype ι]
    (c w : ι → ℝ) (p : ℝ)
    (hw : ∑ i, w i = 0)
    (hsign : ∀ i, (c i - 1) * (w i - p) ≤ 0) :
    ∑ i, c i * w i ≤ (∑ i, c i - Fintype.card ι) * p := by
  have hsum : ∑ i, (c i - 1) * (w i - p) ≤ 0 :=
    Finset.sum_nonpos fun i _ => hsign i
  have hexpand :
      ∑ i, (c i - 1) * (w i - p)
        = ∑ i, c i * w i - (∑ i, c i - Fintype.card ι) * p := by
    have hterm : ∀ i : ι, (c i - 1) * (w i - p)
        = c i * w i - w i - (c i * p - p) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← Finset.sum_mul]
    ring
  linarith

/-- Three-mode threshold conclusion from a coverage certificate.

If the total covered weight `∑ q e * S e` is positive (as it is when
`q ≥ 0`, some `q e > 0`, and every entry sum `S e > 0`), and coverage
gives the bound `∑ q e * S e ≤ -D * (p + q + r)` with `D > 0`, then the
threshold sum is negative.  Combined with
`low_triple_nonpos_of_thresholds`, every low triple is then negative. -/
theorem threshold_sum_neg_of_coverage
    {covered D p q r : ℝ} (hD : 0 < D) (hcov : 0 < covered)
    (hbound : covered ≤ -D * (p + q + r)) :
    p + q + r < 0 := by
  by_contra h
  push Not at h
  have : -D * (p + q + r) ≤ 0 := by
    have := mul_nonneg hD.le h
    linarith
  linarith

/-- A nonnegative combination of strictly positive entry sums, with at
least one positive coefficient, is strictly positive. -/
theorem covered_pos {ι : Type*} [Fintype ι]
    (q S : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hS : ∀ i, 0 < S i)
    (hne : ∃ i, 0 < q i) :
    0 < ∑ i, q i * S i := by
  obtain ⟨i, hi⟩ := hne
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hq j) (hS j).le
  · exact ⟨i, Finset.mem_univ i, mul_pos hi (hS i)⟩

/-- Farkas form of Lemma A: if nonnegative entry coefficients have
covered weight exactly `-low` (the identity supplied by a uniform
matching plus zero-sum weights), and every optimal entry sum is
positive, then the added low entry sum is negative. -/
theorem farkas_low_neg {ι : Type*} [Fintype ι]
    (q S : ι → ℝ) (low : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hS : ∀ i, 0 < S i)
    (hne : ∃ i, 0 < q i)
    (hidentity : ∑ i, q i * S i = -low) :
    low < 0 := by
  have hpos := covered_pos q S hq hS hne
  linarith

/-- Block-2 dyadic defect consequence, abstract form.

The explicit dyadic coefficients on Block-2 entries have coverage `1`
on every Block-2 coordinate except excess `ε = 2⁻ᵐ` on the triple
`(b₀¹, b_m², b_m³)`.  Hence their covered sum is
`Btotal + ε * triple`.  If that covered sum is positive while
`Btotal < 0` (as follows from a Block-1 uniform matching plus zero-sum
weights), then the defect triple is positive. -/
theorem defect_triple_pos
    {covered Btotal ε triple : ℝ} (hε : 0 < ε)
    (hcovered : 0 < covered) (hB : Btotal < 0)
    (hidentity : covered = Btotal + ε * triple) :
    0 < triple := by
  by_contra h
  push Not at h
  have : ε * triple ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le h
  linarith

/-- Quantitative gap form: if an alpha coordinate exceeds a low
coordinate by at least `K` times the margin, and the margin is
positive, then the low coordinate is below the alpha coordinate.
This records the shape of the quantitative ordering certificates
observed computationally; the gap constant itself is not proved here. -/
theorem low_lt_alpha_of_gap
    {low alpha K margin : ℝ} (hK : 0 < K) (hmargin : 0 < margin)
    (hgap : K * margin ≤ alpha - low) :
    low < alpha := by
  have : 0 < K * margin := mul_pos hK hmargin
  linarith

end Research.LemmaAWeightCore
