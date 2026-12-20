import Mathlib.Tactic

/-!
# LemmaATradeCore.lean

Reduction and descending-induction cores for the Lemma A signed-trade
construction for `T_coupled`; see
`~/workspace/quantum-lifting/lemma-a-trade-recursion.md`,
`lemma-a-combinatorial.md`, and `lemma-a-pin-flow-construction.md`.

Scope, honestly.  This module formalizes the abstract arithmetic that
the trade proof uses:

* category counting `q_e = q_spill + 2⁻ᵐ` from the slot-count equations
  and the forced coupling mass;
* the Block-2 dyadic recurrence and the forced coupling values, from
  the marginal equations stated as hypotheses;
* the reciprocal base matching `q = 1/2`, abstractly, from the
  hypothesis that every Block-1 coordinate-mode pair is incident to
  exactly two reciprocal edges;
* the trade-to-matching arithmetic: marginals and nonnegativity of
  `q = q_rec + 2⁻ᵐ T` from the trade marginal/sign hypotheses, and the
  converse extraction of `T` from a minimal matching;
* one-level defect propagation formulas, the constant-defect
  descending step (defect doubling, alpha cancellation, pin supplies),
  and the descending induction `cₖ = w · 2ᵏ`;
* pin-interior incident-mass equations for the proportions
  `(1/5, 2/5, 2/5, 2/5)`;
* reciprocal-bound arithmetic, including the category scale bound
  `|c₀| ≤ 2ᵐ / 3`;
* the pin-flow invariant box for the map `Phi` in the independent
  squaring-kind-0 construction.

What is **not** proved here, and remains external input: the actual
graded edge list of `T_coupled` and its incidence counts (slot counts,
two reciprocal edges per coordinate-mode, Block-2 marginal equations);
the twelve initial symmetrization categories and their tables; the pin
boundary tables; and the finite exact rational certificates for
`t ≤ 7` and `m ≤ 4`.  Those enter below only as explicit hypotheses.
This module therefore does not by itself prove Lemma A; it proves the
reduction and induction arithmetic conditional on that input.
-/

namespace Research.LemmaATradeCore

open Finset

/-! ## Category counting -/

/-- Category counting for a uniform scaled matching.

`g, s, z, c, t` are the scaled masses of graded Block-1, spillover,
Block-2, coupling, and the added low entry.  Counting alpha slots and
low (eta/aux) slots gives `g + 2s + c = 6m` and `2g + s + 3t = 12m`.
With the forced coupling mass `c = 3 · 2⁻⁽ᵐ⁺¹⁾` (proved below from
the Block-2 marginal equations), the added entry mass is
`t = s + 2⁻ᵐ`. -/
theorem category_counting {m : ℕ} {g s c t : ℝ}
    (halpha : g + 2 * s + c = 6 * m)
    (hlow : 2 * g + s + 3 * t = 12 * m)
    (hc : c = 3 * (1 / 2 : ℝ) ^ (m + 1)) :
    t = s + (1 / 2 : ℝ) ^ m := by
  have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) * (1 / 2 : ℝ) ^ m := by
    rw [pow_succ]; ring
  rw [hc, hpow] at halpha
  linarith

/-- The added low entry has mass at least `2⁻ᵐ`, with equality iff
spillover mass is zero.  This is the minimality statement for Lemma A
matchings. -/
theorem low_mass_ge_and_eq_iff {m : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (h : t = s + (1 / 2 : ℝ) ^ m) :
    (1 / 2 : ℝ) ^ m ≤ t ∧ (t = (1 / 2 : ℝ) ^ m ↔ s = 0) := by
  constructor
  · linarith
  · constructor <;> intro h' <;> linarith

/-! ## Block-2 dyadic forcing -/

/-- The Block-2 recurrence `w₀ = 0`, `wₜ₊₁ = (1 + wₜ) / 2` has the
explicit solution `wₜ = 1 - 2⁻ᵗ`.  In the construction
`wₜ = q_{t+1,t,t}`. -/
theorem block2_w_explicit (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hw : ∀ t, w (t + 1) = (1 + w t) / 2) :
    ∀ t, w t = 1 - (1 / 2 : ℝ) ^ t := by
  intro t
  induction t with
  | zero => simp [hw0]
  | succ t ih =>
      rw [hw t, ih, pow_succ]
      ring

/-- From `yₜ + wₜ = 1`, `xₜ + wₜ = 1` and `wₜ = 1 - 2⁻ᵗ`, the other
Block-2 values are forced: `xₜ = yₜ = 2⁻ᵗ`. -/
theorem block2_xy_forced {t : ℕ} {x y w : ℝ}
    (hy : y + w = 1) (hx : x + w = 1) (hw : w = 1 - (1 / 2 : ℝ) ^ t) :
    x = (1 / 2 : ℝ) ^ t ∧ y = (1 / 2 : ℝ) ^ t := by
  constructor <;> linarith

/-- Geometric sum `∑_{t=1}^{m} 2⁻ᵗ = 1 - 2⁻ᵐ`, used to force
`z₀ = q_{000} = 2⁻ᵐ` from the mode-`B` marginal at `b₀`. -/
theorem geom_half_sum (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ t = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hmem : m + 1 ∉ Finset.Icc 1 m := by
          simp
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        rw [ih, pow_succ]
        ring

/-- The three coupling values are forced equal: pairwise sums
`c₁ + c₃ = c₁ + c₂ = c₂ + c₃ = d` give `c₁ = c₂ = c₃ = d / 2`.
With `d = 2⁻ᵐ` each coupling edge has mass `2⁻⁽ᵐ⁺¹⁾`, so `α₀`
receives exactly that much in each mode from coupling. -/
theorem coupling_forced {c1 c2 c3 d : ℝ}
    (h13 : c1 + c3 = d) (h12 : c1 + c2 = d) (h23 : c2 + c3 = d) :
    c1 = d / 2 ∧ c2 = d / 2 ∧ c3 = d / 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Reciprocal base matching, abstractly -/

/-- Constant-weight marginal: if every coordinate-mode pair is
incident to exactly two edges of a finite edge set, then putting
weight `1/2` on every edge gives marginal `1` everywhere.  Applied to
the reciprocal graded edges (12 per level; the incidence count is the
external input), this is the base matching `q_rec`. -/
theorem reciprocal_base_marginal {Edge Coord : Type*} [Fintype Edge]
    (incident : Edge → Coord → Prop) [DecidableRel incident]
    (hcount : ∀ x : Coord, (Finset.univ.filter (fun f => incident f x)).card = 2)
    (x : Coord) :
    ∑ _f ∈ Finset.univ.filter (fun f => incident f x), (1 / 2 : ℝ) = 1 := by
  rw [Finset.sum_const, hcount x]
  norm_num

/-! ## Trade ↔ matching arithmetic -/

/-- Nonnegativity on reciprocal edges: `q = 1/2 + 2⁻ᵐ T ≥ 0` follows
from the trade bound `T ≥ -2ᵐ⁻¹` (for `m ≥ 1`). -/
theorem reciprocal_q_nonneg {m : ℕ} (hm : 1 ≤ m) {T : ℝ}
    (hT : -(2 : ℝ) ^ (m - 1) ≤ T) :
    0 ≤ 1 / 2 + (1 / 2 : ℝ) ^ m * T := by
  have hpow : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) = 1 / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    calc (1 / 2 : ℝ) ^ k * (1 / 2) * (2 : ℝ) ^ k
        = ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * (1 / 2) := by ring
      _ = 1 / 2 := by rw [h1]; ring
  have hmul : (1 / 2 : ℝ) ^ m * (-(2 : ℝ) ^ (m - 1))
      ≤ (1 / 2 : ℝ) ^ m * T :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  rw [mul_neg, hpow] at hmul
  linarith

/-- Converse extraction: from a minimal matching value
`q = 1/2 + 2⁻ᵐ T` with `q ≥ 0` on a reciprocal edge, the trade
coefficient satisfies `T ≥ -2ᵐ⁻¹`.  Together with
`reciprocal_q_nonneg` this is the sign-bound equivalence in the
trade formulation. -/
theorem trade_bound_of_q_nonneg {m : ℕ} (hm : 1 ≤ m) {T : ℝ}
    (hq : 0 ≤ 1 / 2 + (1 / 2 : ℝ) ^ m * T) :
    -(2 : ℝ) ^ (m - 1) ≤ T := by
  have hpow : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul := mul_le_mul_of_nonneg_left hq h2m.le
  rw [mul_add, ← mul_assoc, hpow, one_mul] at hmul
  have hsplit : (2 : ℝ) ^ m * (1 / 2) = (2 : ℝ) ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  rw [hsplit] at hmul
  simp only [mul_zero] at hmul
  linarith

/-- Marginal arithmetic of the assembled minimal matching, pointwise.
At an added-entry coordinate, reciprocal base marginal `1`, trade
marginal `-1` scaled by `2⁻ᵐ`, and added-entry mass `2⁻ᵐ` total `1`.
At `α₀`, base `1`, trade marginal `-1/2` scaled by `2⁻ᵐ`, and
coupling mass `2⁻⁽ᵐ⁺¹⁾` total `1`.  Elsewhere the total is `1`. -/
theorem trade_marginals {m : ℕ} :
    (1 + (1 / 2 : ℝ) ^ m * (-1) + (1 / 2 : ℝ) ^ m = 1) ∧
    (1 + (1 / 2 : ℝ) ^ m * (-1 / 2) + (1 / 2 : ℝ) ^ (m + 1) = 1) := by
  constructor
  · ring
  · rw [pow_succ]; ring

/-- Scaled-to-unscaled matching: if scaled marginals are `1` and
`q = n p` with `n > 0`, then unscaled marginals are `1 / n`, i.e. the
matching is uniform. -/
theorem uniform_marginal_of_scaled {n q : ℝ} (_hn : n ≠ 0) (hq : q = 1) :
    q / n = 1 / n := by rw [hq]

/-! ## One-level defect propagation -/

/-- Forced reciprocal coefficients reproduce the E-defects.
With mode triples indexed cyclically, `p1[a] = Dx[a+1] - q0[a+2]` and
`p0[a] = Dy[a+1] - q1[a+2]` give E-marginals
`E^x_r = p1[r-1] + q0[r+1] = Dx[r]` and `E^y_r = Dy[r]`, here written
out for the three modes.  This is the forcing step of §2 of the trade
note; the marginal formulas themselves are the external incidence
input. -/
theorem forced_p_reproduces_defects
    (Dx0 Dx1 Dx2 Dy0 Dy1 Dy2 q00 q01 q02 q10 q11 q12 : ℝ) :
    let p10 := Dx1 - q02
    let p11 := Dx2 - q00
    let p12 := Dx0 - q01
    let p00 := Dy1 - q12
    let p01 := Dy2 - q10
    let p02 := Dy0 - q11
    (p12 + q01 = Dx0) ∧ (p10 + q02 = Dx1) ∧ (p11 + q00 = Dx2) ∧
    (p02 + q11 = Dy0) ∧ (p00 + q12 = Dy1) ∧ (p01 + q10 = Dy2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Initial symmetrization arithmetic: if both kind sums of the defect
at level `t` equal `3w/2` and the sqA coefficients at level `t-1` are
`-w/2` per alpha mode, then the next defect is the constant `w`:
kind sum plus sqA coefficient is `3w/2 - w/2 = w`.  The category
tables supplying the kind sums are external. -/
theorem initial_symmetrization {Sx Sy w : ℝ}
    (hSx : Sx = 3 * w / 2) (hSy : Sy = 3 * w / 2) :
    Sy + (-w / 2) = w ∧ Sx + (-w / 2) = w := by
  constructor <;> linarith

/-- Constant-defect descending step.  Suppose at some level the defect
is the constant `c ≤ 0` in every mode and kind, the gauge is
`q0 = 0`, `q1 = δ` (constant), so `p0 = c - δ`, `p1 = c`.  Then:

* reciprocal alpha marginals are `c` in both kinds, cancelled by sqA
  coefficient `-c ≥ 0` per alpha mode;
* the next defect is `2c` (kind sum `3c` plus sqA coefficient `-c`):
  the defect doubles;
* pin aux supplies are `U^e = |c| + δ` and `U^o = |c| - δ` per mode
  (from `U^e = -c + δ`, `U^o = -c - δ` with `c ≤ 0`). -/
theorem descending_step {c δ : ℝ} (hc : c ≤ 0) :
    (c - δ) + δ = c ∧ c + 0 = c ∧ 0 ≤ -c ∧
    3 * c + (-c) = 2 * c ∧
    -c + δ = |c| + δ ∧ -c - δ = |c| - δ := by
  refine ⟨by ring, by ring, by linarith, by ring, ?_, ?_⟩
  · rw [abs_of_nonpos hc]
  · rw [abs_of_nonpos hc]

/-- Descending induction: a defect sequence doubling at each step,
starting from the symmetrized value `w`, satisfies `cₖ = w · 2ᵏ`
after `k` descending steps.  With `k = t - 1 - l` this is
`c_l = w · 2^(t-1-l)`. -/
theorem descending_defect (w : ℝ) (c : ℕ → ℝ) (hc0 : c 0 = w)
    (hc : ∀ k, c (k + 1) = 2 * c k) :
    ∀ k, c k = w * (2 : ℝ) ^ k := by
  intro k
  induction k with
  | zero => simp [hc0]
  | succ k ih => rw [hc k, ih, pow_succ]; ring

/-- Pin supplies stay nonnegative for the three gauge ratios used in
the construction, `ρ ∈ {-3/10, -7/10, 1/10}` with `δ = ρ |c|`:
`U^e = |c| (1 + ρ) ≥ 0` and `U^o = |c| (1 - ρ) ≥ 0`. -/
theorem pin_supplies_nonneg {c ρ : ℝ}
    (hρ : ρ = -3 / 10 ∨ ρ = -7 / 10 ∨ ρ = 1 / 10) :
    0 ≤ |c| + ρ * |c| ∧ 0 ≤ |c| - ρ * |c| := by
  rcases hρ with rfl | rfl | rfl <;>
    constructor <;> nlinarith [abs_nonneg c]

/-! ## Pin interior -/

/-- Pin-interior incident masses.  At an interior level with
`base = scale · 2^(t-l)`, pin masses per level are
`pin0 even = base/5`, `pin0 odd = 2 base/5`, `pin1 even = 2 base/5`,
`pin1 odd = 2 base/5`, split equally over three alpha modes; the
previous level has base `2 · base`.  Then the even aux coordinate is
incident to total mass `11 base / 5` (`11 base / 15` per mode) and
the odd aux coordinate to `9 base / 5` (`3 base / 5` per mode).
With `|c_l| = 2 base / 3` these are exactly the required supplies
`1.1 |c_l|` and `0.9 |c_l|` (gauge ratio `ρ = 1/10`). -/
theorem pin_interior_masses {base c : ℝ} (hc : |c| = 2 * base / 3) :
    (2 * (2 * base / 5) + base / 5 + 2 * (2 * base / 5) + 2 * base / 5
      = 11 * base / 5) ∧
    (base / 5 + 2 * base / 5 + 2 * base / 5 + 2 * (2 * base / 5) = 9 * base / 5) ∧
    11 * base / 15 = (11 / 10) * |c| ∧
    3 * base / 5 = (9 / 10) * |c| := by
  refine ⟨by ring, by ring, by rw [hc]; ring, by rw [hc]; ring⟩

/-- The interior proportions are nonnegative when `base ≥ 0`, as
required for pin (non-reciprocal) coefficients. -/
theorem pin_interior_nonneg {base : ℝ} (hbase : 0 ≤ base) :
    0 ≤ base / 5 ∧ 0 ≤ 2 * base / 5 := by
  constructor <;> linarith

/-! ## Reciprocal-bound arithmetic -/

/-- Category scale bound: if `|c₀| = K · 2^(t-1)` with `K ≤ 8/3` and
`t + 2 ≤ m` (sq/pin/top at `t ≤ m - 2`; top `K = 8/3` is extremal),
then `|c₀| ≤ 2ᵐ / 3`.  Note this corrects a factor of two in the
trade note's displayed bound `2ᵐ⁻¹ / 3`, which holds for sq/rec but
not for the top category; `2ᵐ / 3 < 2ᵐ⁻¹` still gives the reciprocal
bound with room to spare.
Stated with the two factors separated so each category's `(K, t)`
pair can be checked against it. -/
theorem category_scale_bound {m t : ℕ} {K c0 : ℝ}
    (hK : K ≤ 8 / 3) (_hK0 : 0 ≤ K) (ht : t + 2 ≤ m)
    (hc0 : |c0| = K * (2 : ℝ) ^ (t - 1)) (ht1 : 1 ≤ t) :
    |c0| ≤ (2 : ℝ) ^ m / 3 := by
  have hpow : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (m - 3) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by positivity
  have h1 : K * (2 : ℝ) ^ (t - 1) ≤ (8 / 3) * (2 : ℝ) ^ (m - 3) :=
    mul_le_mul hK hpow hpos (by norm_num)
  have h2 : (8 / 3 : ℝ) * (2 : ℝ) ^ (m - 3) = (2 : ℝ) ^ m / 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    show (8 / 3 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 3) / 3
    rw [pow_succ, pow_succ, pow_succ]
    ring
  rw [hc0]
  linarith

/-- Reciprocal-category scale bound: `K ≤ 2/3` at `t ≤ m - 1` gives
`|c₀| ≤ 2ᵐ⁻¹ / 3`, since the smaller `K` compensates the extra level. -/
theorem category_scale_bound_rec {m t : ℕ} {K c0 : ℝ}
    (hK : K ≤ 2 / 3) (_hK0 : 0 ≤ K) (ht : t + 1 ≤ m)
    (hc0 : |c0| = K * (2 : ℝ) ^ (t - 1)) (ht1 : 1 ≤ t) :
    |c0| ≤ (2 : ℝ) ^ (m - 1) / 3 := by
  have hpow : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (m - 2) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by positivity
  have h1 : K * (2 : ℝ) ^ (t - 1) ≤ (2 / 3) * (2 : ℝ) ^ (m - 2) :=
    mul_le_mul hK hpow hpos (by norm_num)
  have h2 : (2 / 3 : ℝ) * (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ (m - 1) / 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    show (2 / 3 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) / 3
    rw [pow_succ]
    ring
  rw [hc0]
  linarith

/-- Descending reciprocal coefficients obey the trade bound: if every
descending coefficient is at least `-|c₀|` and `|c₀| ≤ 2ᵐ / 3`
(the top category, `K = 8/3`, `t = m - 2`, is the extremal case),
then each is at least `-2ᵐ⁻¹`, with room to spare since
`2ᵐ / 3 < 2ᵐ⁻¹`. -/
theorem reciprocal_bound_of_c0 {m : ℕ} (hm : 1 ≤ m) {c0 T : ℝ}
    (hc0 : |c0| ≤ (2 : ℝ) ^ m / 3) (hT : -|c0| ≤ T) :
    -(2 : ℝ) ^ (m - 1) ≤ T := by
  have hsplit : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
  rw [hsplit] at hc0
  linarith

/-- The coefficient lower bound `≥ -|c₀|` at a descending level:
`p1 = c` with `|c| ≤ |c₀|`; `p0 = c - δ` either with `δ ≤ 0`
(levels `0, 1` gauge) and `|c| ≤ |c₀|`, or with `δ = |c| / 10` and
`|c| ≤ |c₀| / 4` (levels `≥ 2`); and `q1 = δ` with `|δ| ≤ |c₀|`.
Each case gives coefficient `≥ -|c₀|`. -/
theorem descending_coeff_ge {c c0 δ : ℝ} (hc : c ≤ 0)
    (hc0 : |c| ≤ |c0|) :
    -|c0| ≤ c ∧
    (δ ≤ 0 → -|c0| ≤ c - δ) ∧
    (δ = |c| / 10 → |c| ≤ |c0| / 4 → -|c0| ≤ c - δ) ∧
    (|δ| ≤ |c0| → -|c0| ≤ δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonpos hc] at hc0; linarith [abs_nonneg c0]
  · intro hδ
    rw [abs_of_nonpos hc] at hc0; linarith [abs_nonneg c0]
  · intro hδ hsmall
    rw [abs_of_nonpos hc] at hc0 hδ hsmall
    linarith [abs_nonneg c0]
  · intro hδ
    exact neg_le_of_abs_le hδ

/-! ## Pin-flow invariant box (squaring kind 0) -/

/-- The pin-flow recursion map
`Phi β = ((1/2 - β₁)/2, (1 - β₂)/2, (1/2 - β₀)/2)` maps the box
`[0, 1/16] × [3/8, 1/2] × [1/8, 1/4]` into itself, and also maps the
top point `(0, 1/2, 0)` into the box.  Hence the greedy top-down pin
flow `β_{l-1} = Phi β_l` stays in the box and every pin coefficient
`b_l = Λ_l β_l` with `Λ_l ≥ 0` is nonnegative.  The flow equations
themselves are external incidence input. -/
theorem pin_flow_phi_box {b0 b1 b2 : ℝ}
    (h0 : 0 ≤ b0 ∧ b0 ≤ 1 / 16)
    (h1 : 3 / 8 ≤ b1 ∧ b1 ≤ 1 / 2)
    (h2 : 1 / 8 ≤ b2 ∧ b2 ≤ 1 / 4) :
    (0 ≤ (1 / 2 - b1) / 2 ∧ (1 / 2 - b1) / 2 ≤ 1 / 16) ∧
    (3 / 8 ≤ (1 - b2) / 2 ∧ (1 - b2) / 2 ≤ 1 / 2) ∧
    (1 / 8 ≤ (1 / 2 - b0) / 2 ∧ (1 / 2 - b0) / 2 ≤ 1 / 4) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

theorem pin_flow_phi_top :
    (0 ≤ (1 / 2 - (1 / 2 : ℝ)) / 2 ∧ (1 / 2 - (1 / 2 : ℝ)) / 2 ≤ 1 / 16) ∧
    (3 / 8 ≤ (1 - (0 : ℝ)) / 2 ∧ (1 - (0 : ℝ)) / 2 ≤ 1 / 2) ∧
    (1 / 8 ≤ (1 / 2 - (0 : ℝ)) / 2 ∧ (1 / 2 - (0 : ℝ)) / 2 ≤ 1 / 4) := by
  norm_num

/-- Nonnegativity of pin-flow coefficients from the box: if
`Λ ≥ 0` and `β` is in the invariant box, then `Λ βᵢ ≥ 0` for each
mode. -/
theorem pin_flow_coeff_nonneg {Λ b0 b1 b2 : ℝ} (hΛ : 0 ≤ Λ)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) :
    0 ≤ Λ * b0 ∧ 0 ≤ Λ * b1 ∧ 0 ≤ Λ * b2 :=
  ⟨mul_nonneg hΛ h0, mul_nonneg hΛ h1, mul_nonneg hΛ h2⟩

end Research.LemmaATradeCore
