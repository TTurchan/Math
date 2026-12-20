import Mathlib.Tactic

/-!
# LemmaAThresholdCore.lean

Abstract cores for the ordering / threshold-induction angle on Lemma A
(add-one matching for `T_coupled`), see
`~/workspace/quantum-lifting/lemma-a-threshold-induction.md`.

Scope, honestly: these formalize (i) threshold-sum `P ≤ 0` implies
ordering, given the reciprocal-gadget threshold inequalities;
(ii) the Block-2 defect lower bound from explicit coverage;
(iii) an extrema countermodel showing maxima/minima gadget
inequalities plus aggregate zero-sum ranges cannot imply `P ≤ 0`.
They do not prove Lemma A.  The missing step is incidence-level
(trade/matching coefficients), not extrema-level.
-/

namespace Research.LemmaAThresholdCore

open Finset

/-- Reciprocal gadget threshold inequality, abstract form: an entry
attaining the alpha minimum `q` in one mode, with low coordinates at
most the other modes' thresholds `p`, `r`, and entry sum at least `δ`,
forces `q + p + r ≥ δ`. -/
theorem threshold_ineq_of_entry
    {q x y p r δ : ℝ} (hx : x ≤ p) (hy : y ≤ r)
    (hentry : δ ≤ q + x + y) :
    δ ≤ q + p + r := by
  linarith

/-- Threshold sum nonpositive implies ordering in every mode, given
the three reciprocal threshold inequalities `qμ + pν + pρ ≥ 0`.
Here `pμ` is the max low weight and `qμ` the min alpha weight in
mode `μ`. -/
theorem ordering_of_threshold_sum_nonpos
    {p1 p2 p3 q1 q2 q3 : ℝ}
    (h1 : 0 ≤ q1 + p2 + p3) (h2 : 0 ≤ q2 + p1 + p3)
    (h3 : 0 ≤ q3 + p1 + p2)
    (hP : p1 + p2 + p3 ≤ 0) :
    p1 ≤ q1 ∧ p2 ≤ q2 ∧ p3 ≤ q3 := by
  constructor <;> [skip; constructor] <;> linarith

/-- Quantitative form: the ordering gap in each mode is at least
minus the threshold sum.  So a quantitative threshold bound
`P ≤ -Kδ` gives gap `≥ Kδ` in every mode at once. -/
theorem gap_ge_neg_threshold_sum
    {p1 p2 p3 q1 : ℝ} (h1 : 0 ≤ q1 + p2 + p3) :
    -(p1 + p2 + p3) ≤ q1 - p1 := by
  linarith

/-- Covered sum lower bound: nonnegative coefficients on entries of
sum at least `δ` cover at least `δ` times the coefficient sum. -/
theorem covered_ge_margin {ι : Type*} [Fintype ι]
    (q S : ι → ℝ) (δ : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hS : ∀ i, δ ≤ S i) :
    δ * ∑ i, q i ≤ ∑ i, q i * S i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm δ (q i)]
    exact mul_le_mul_of_nonneg_left (hS i) (hq i)

/-- Block-2 defect lower bound, abstract form.  Explicit coverage
(reciprocal base `q = 1/2` plus dyadic Block-2 coefficients) covers
every coordinate once except excess `ε = 2⁻ᵐ` on the defect triple
`T = b₀¹ + b_m² + b_m³`, with coefficient sum `n + ε`.  Hence the
covered sum is `ε * T` (zero-sum weights), and entry margin `δ`
forces `ε * T ≥ (n + ε) * δ`, i.e. `T ≥ (n * 2ᵐ + 1) * δ` when
`ε = 2⁻ᵐ`.  This is a lower bound on a Block-2 triple; absorbing it
against thresholds is the missing step. -/
theorem defect_triple_ge
    {ε T n δ covered : ℝ}
    (hidentity : covered = ε * T)
    (hcovered : (n + ε) * δ ≤ covered) :
    (n + ε) * δ ≤ ε * T := by
  linarith

/-- Defect absorption algebra: if the defect triple also satisfied
`T ≤ K * (-P) + C * δ` with `K = 2ᵐ`, then the defect lower bound
`T ≥ (n * K + 1) * δ` would force `P ≤ -n * δ + (C - 1) / K * δ`.
No such absorption inequality is proved here; the extrema
countermodel below shows it cannot come from extrema data alone. -/
theorem threshold_of_defect_absorption
    {T P n K C δ : ℝ} (hK : 0 < K)
    (hlower : (n * K + 1) * δ ≤ T)
    (hupper : T ≤ K * (-P) + C * δ) :
    P ≤ -n * δ + (C - 1) / K * δ := by
  have h : K * P ≤ K * (-n * δ + (C - 1) / K * δ) := by
    have hdiv : K * ((C - 1) / K * δ) = (C - 1) * δ := by
      field_simp
    rw [mul_add, hdiv]
    linarith
  exact le_of_mul_le_mul_left h hK

/-- Extrema countermodel: maxima/minima gadget inequalities plus
aggregate zero-sum ranges do not imply `P ≤ 0`.

For any `K ≥ 0` (take `K = n * 2ᵐ`), the extrema data
`p = 2` (max low, each mode, so `P = 6 > 0`), `q = -3` (min alpha),
`amax = 100`, `lmin = -101`, `bmax = K`, `bmin = -2K + 1` satisfy
every gadget extrema inequality at margin `1`:
reciprocal/squaring/top/pin alpha threshold `q + 2p ≥ 1`,
low minimum `lmin + amax + p ≥ 1`, spillover `lmin + 2 amax ≥ 1`,
coupling `q + 2 bmax ≥ 1` (for `K ≥ 2`), Block-2 `bmin + 2 bmax ≥ 1`,
and defect triple `3 bmax ≥ n * 2ᵐ + 1` is satisfiable with
`bmax = n * 2ᵐ`.  Aggregate zero-sum ranges per mode are also
satisfiable (low sum `-100m`, alpha sum `+100m`, Block-2 sum `0`,
checked numerically in `lemma_a_threshold_check.py`).
Hence any proof of `P ≤ 0` must use incidence/distribution
information beyond extrema and aggregates: equivalently, the
trade/matching coefficients. -/
theorem extrema_countermodel {K : ℝ} (hK : 2 ≤ K) :
    ∃ p q amax lmin bmax bmin : ℝ,
      0 < p + p + p ∧
      1 ≤ q + 2 * p ∧
      1 ≤ lmin + amax + p ∧
      1 ≤ lmin + 2 * amax ∧
      1 ≤ q + 2 * bmax ∧
      1 ≤ bmin + 2 * bmax := by
  exact ⟨2, -3, 100, -101, K, -2 * K + 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith⟩

/-- Level-gap non-amplification warning, abstract form: a recurrence
`D (t+1) ≥ 2 * D t + δ` with `δ > 0` forces strict growth, so it
cannot hold for level gaps that are constant in `t` (as LP shows
for `T_coupled`: gap `n * 2ᵐ * δ` at every level).  The `2ᵐ` in
the quantitative gap is a coefficient-sum effect, not level-gap
amplification. -/
theorem gap_recurrence_grows
    {D0 D1 δ : ℝ} (_hδ : 0 < δ) (h : 2 * D0 + δ ≤ D1) :
    D0 < D1 ∨ D0 ≤ -δ := by
  by_contra hc
  push Not at hc
  linarith [hc.1, hc.2]

end Research.LemmaAThresholdCore
