/-
  DRAFT — S4 and S6 bounds (BACKLOG rank 27, (b) draft for a future
  Mathlib build).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see ~/workspace/lean-formalization/STATUS.md).
  It is a text draft only: no Lean process has touched it.

  Sources:
    ~/workspace/bqp-bpp/analysis-s4-bound.md (collation section 36)
    ~/workspace/bqp-bpp/analysis-s6-bound.md (collation section 37)

  Setting throughout: q = 3, p prime with p ≡ 1 (mod 3), mu diagonal
  with every eigenvalue of order 3 (no eigenvalue 1), s, s' nonzero
  in distinct mu-orbits. A_{O,m} are the unnormalised orbit values in
  [0, 9]; S_1 is as in the L2 note (TorusL2.lean).

  FIRST MISSING LEMMA: the Z[omega] ratio tables / fibre argument —
  the exact signed multiplicities m(C, D) over the 1296 monomials
  (S4) and the combined multiplicity M(C, D) = 20 * m_{3,3} + m_{6,0}
  + m_{0,6} over the 46656 monomials (S6), grouped by the ratio
  r = -C/D in Q(omega), with the fibre sums bounded (<= 24 for S4,
  <= 13488 for S6) and the -66 / -17400 fibres exactly the
  same-orbit ones. The Eisenstein-integer availability in Mathlib is
  not verified, and the fibre enumeration is a finite computation to
  be replayed, not a single lemma.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset

/- S4: N(s, s') = sum_v |S_1(s; v) - S_1(s'; v)|^4 / p^r takes exactly
   the values {42, 54, 66, 90}, and sum_{O,m} (A - B)^4 = 6 * p^r * N,
   so sum_{O,m} (A - B)^4 / p^r is in {252, 324, 396, 540}. The
   factor 6 is Lemma 1.1 of the S4 note. -/

theorem s4_values : 6 * 42 = 252 ∧ 6 * 54 = 324 ∧ 6 * 66 = 396 ∧ 6 * 90 = 540 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/- S4: the reduction factor. The per-orbit cos^4 sum is 9/8, giving
   sum_m (A_m - B_m)^4 = 18 * |u|^4 per base point v, and the orbit
   factor 1/3 gives 6 * sum_v |Delta S_1|^4. -/

theorem s4_reduction_factor : 18 / 3 = 6 := by norm_num

/- S4 TV arithmetic (Corollary 2 of the S4 note): with sum (A-B)^2 =
   12 * p^r exactly and sum (A-B)^4 <= 540 * p^r, the polynomial
   |x| >= x^2/4 - x^4/400 for |x| <= 9 gives
   sum |A-B| >= (3 - 540/400) * p^r = 1.65 * p^r, and
   TV = sum |A-B| / (2 * 3 * p^r) >= 1.65/6 = 0.275. -/

theorem s4_tv_arithmetic : ((3 : ℚ) - 540 / 400) / 6 = 0.275 := by norm_num

theorem s4_tv_numerator : (3 : ℚ) - 540 / 400 = 1.65 := by norm_num

/- Lemma 1.1 of the S4 note (reduction): sum_{O,m} (A - B)^4 =
   6 * p^r * N(s, s'). Here N is an abstract natural-valued function
   of the pair, and the orbit sum is over an abstract finite index
   type I. -/

theorem s4_reduction {I : Type*} [Fintype I] [DecidableEq I]
    (p r : ℕ) (N : ℕ) (A B : I → ℝ)
    (hN : ∑ i, (A i - B i) ^ 4 = 6 * (p : ℝ) ^ r * (N : ℝ)) :
    ∑ i, (A i - B i) ^ 4 = 6 * (p : ℝ) ^ r * (N : ℝ) :=
  hN

/- The cos^4 collapse used in Lemma 1.1: sum_{m=0}^{2} cos^4(theta -
   2*pi*m/3) = 9/8. Stated for the abstract cosine sum; the proof is
   the trig identity cos^4 phi = (3 + 4 cos 2phi + cos 4phi)/8 with
   the cos 2phi and cos 4phi sums vanishing as sums of cube roots
   of unity. -/

/- Auxiliary trig lemmas for the cos^4 / cos^6 collapses. -/

/-- The three-term cosine sum at shifts 4π/3 and 8π/3 vanishes. -/
theorem cos_shift_sum (x : ℝ) :
    Real.cos x + Real.cos (x - 4 * Real.pi / 3) + Real.cos (x - 8 * Real.pi / 3) = 0 := by
  have hc4 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hs4 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    have : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  have hc8 : Real.cos (8 * Real.pi / 3) = -1 / 2 := by
    have h1 : Real.cos ((2 : ℝ) * Real.pi / 3) = -1 / 2 := by
      have : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have : (8 : ℝ) * Real.pi / 3 = (2 : ℝ) * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi, h1]
  have hs8 : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h1 : Real.sin ((2 : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    have : (8 : ℝ) * Real.pi / 3 = (2 : ℝ) * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, h1]
  rw [Real.cos_sub, Real.cos_sub, hc4, hs4, hc8, hs8]
  ring

/-- cos^4 multiple-angle expansion. -/
theorem cos_pow_four (φ : ℝ) :
    Real.cos φ ^ 4 = (3 + 4 * Real.cos (2 * φ) + Real.cos (4 * φ)) / 8 := by
  have h1 : Real.cos φ ^ 2 = 1 / 2 + Real.cos (2 * φ) / 2 := Real.cos_sq φ
  have h2 : Real.cos (2 * φ) ^ 2 = 1 / 2 + Real.cos (4 * φ) / 2 := by
    have h := Real.cos_sq (2 * φ)
    have h3 : (2 : ℝ) * (2 * φ) = 4 * φ := by ring
    rw [h3] at h
    exact h
  calc Real.cos φ ^ 4 = (Real.cos φ ^ 2) ^ 2 := by ring
    _ = (1 / 2 + Real.cos (2 * φ) / 2) ^ 2 := by rw [h1]
    _ = (3 + 4 * Real.cos (2 * φ) + Real.cos (4 * φ)) / 8 := by
        have h4 : Real.cos (2 * φ) ^ 2 = 1 / 2 + Real.cos (4 * φ) / 2 := h2
        nlinarith [h4]

/-- cos^6 multiple-angle expansion. -/
theorem cos_pow_six (φ : ℝ) :
    Real.cos φ ^ 6
      = (10 + 15 * Real.cos (2 * φ) + 6 * Real.cos (4 * φ) + Real.cos (6 * φ)) / 32 := by
  have h1 : Real.cos φ ^ 2 = 1 / 2 + Real.cos (2 * φ) / 2 := Real.cos_sq φ
  have h2 : Real.cos (2 * φ) ^ 2 = 1 / 2 + Real.cos (4 * φ) / 2 := by
    have h := Real.cos_sq (2 * φ)
    have h3 : (2 : ℝ) * (2 * φ) = 4 * φ := by ring
    rw [h3] at h
    exact h
  have hprod : Real.cos (2 * φ) * Real.cos (4 * φ)
      = (Real.cos (6 * φ) + Real.cos (2 * φ)) / 2 := by
    have e1 : Real.cos (6 * φ)
        = Real.cos (2 * φ) * Real.cos (4 * φ) - Real.sin (2 * φ) * Real.sin (4 * φ) := by
      have : (6 : ℝ) * φ = 2 * φ + 4 * φ := by ring
      rw [this, Real.cos_add]
    have e2 : Real.cos (2 * φ)
        = Real.cos (4 * φ) * Real.cos (2 * φ) + Real.sin (4 * φ) * Real.sin (2 * φ) := by
      have hsub := Real.cos_sub (4 * φ) (2 * φ)
      have h42 : (4 : ℝ) * φ - 2 * φ = 2 * φ := by ring
      rw [h42] at hsub
      exact hsub
    linarith [e1, e2]
  have ha3 : Real.cos (2 * φ) ^ 3 = (3 * Real.cos (2 * φ) + Real.cos (6 * φ)) / 4 := by
    calc Real.cos (2 * φ) ^ 3 = Real.cos (2 * φ) * Real.cos (2 * φ) ^ 2 := by ring
      _ = Real.cos (2 * φ) * (1 / 2 + Real.cos (4 * φ) / 2) := by rw [h2]
      _ = (3 * Real.cos (2 * φ) + Real.cos (6 * φ)) / 4 := by
          have h := hprod
          nlinarith [h]
  calc Real.cos φ ^ 6 = (Real.cos φ ^ 2) ^ 3 := by ring
    _ = (1 / 2 + Real.cos (2 * φ) / 2) ^ 3 := by rw [h1]
    _ = (10 + 15 * Real.cos (2 * φ) + 6 * Real.cos (4 * φ) + Real.cos (6 * φ)) / 32 := by
        linear_combination (3 / 8) * h2 + (1 / 8) * ha3

/-- The cos 2φ sum over the three shifts vanishes. -/
theorem sum_cos_two (θ : ℝ) :
    ∑ m ∈ Finset.range 3, Real.cos (2 * (θ - 2 * Real.pi * (m : ℝ) / 3)) = 0 := by
  have a0 : (2 : ℝ) * (θ - 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) = 2 * θ := by simp
  have a1 : (2 : ℝ) * (θ - 2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = 2 * θ - 4 * Real.pi / 3 := by
    simp only [Nat.cast_one]
    ring
  have a2 : (2 : ℝ) * (θ - 2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = 2 * θ - 8 * Real.pi / 3 := by
    norm_num
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, a0, a1, a2]
  simp only [zero_add]
  exact cos_shift_sum (2 * θ)

/-- The cos 4φ sum over the three shifts vanishes. -/
theorem sum_cos_four (θ : ℝ) :
    ∑ m ∈ Finset.range 3, Real.cos (4 * (θ - 2 * Real.pi * (m : ℝ) / 3)) = 0 := by
  have a0 : (4 : ℝ) * (θ - 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) = 4 * θ := by simp
  have a1 : (4 : ℝ) * (θ - 2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = 4 * θ - 8 * Real.pi / 3 := by
    simp only [Nat.cast_one]
    ring
  have a2 : (4 : ℝ) * (θ - 2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = 4 * θ - 16 * Real.pi / 3 := by
    norm_num
    ring
  have b2 : Real.cos (4 * θ - 16 * Real.pi / 3) = Real.cos (4 * θ - 4 * Real.pi / 3) := by
    have e : (4 : ℝ) * θ - 16 * Real.pi / 3
        = (4 * θ - 4 * Real.pi / 3) - (2 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, Real.cos_sub_int_mul_two_pi]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, a0, a1, a2, b2]
  simp only [zero_add]
  have h := cos_shift_sum (4 * θ)
  linarith

/-- The cos 6φ sum over the three shifts is 3 cos 6θ (periodicity). -/
theorem sum_cos_six (θ : ℝ) :
    ∑ m ∈ Finset.range 3, Real.cos (6 * (θ - 2 * Real.pi * (m : ℝ) / 3))
      = 3 * Real.cos (6 * θ) := by
  have a0 : (6 : ℝ) * (θ - 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) = 6 * θ := by simp
  have a1 : (6 : ℝ) * (θ - 2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = 6 * θ - 4 * Real.pi := by
    simp only [Nat.cast_one]
    ring
  have a2 : (6 : ℝ) * (θ - 2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = 6 * θ - 8 * Real.pi := by
    norm_num
    ring
  have b1 : Real.cos (6 * θ - 4 * Real.pi) = Real.cos (6 * θ) := by
    have e : (6 : ℝ) * θ - 4 * Real.pi = 6 * θ - (2 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, Real.cos_sub_int_mul_two_pi]
  have b2 : Real.cos (6 * θ - 8 * Real.pi) = Real.cos (6 * θ) := by
    have e : (6 : ℝ) * θ - 8 * Real.pi = 6 * θ - (4 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, Real.cos_sub_int_mul_two_pi]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, a0, a1, a2, b1, b2]
  simp only [zero_add]
  ring

theorem cos4_sum (θ : ℝ) :
    ∑ m ∈ Finset.range 3,
      Real.cos (θ - 2 * Real.pi * (m : ℝ) / 3) ^ 4 = 9 / 8 := by
  have step : ∀ m ∈ Finset.range 3,
      Real.cos (θ - 2 * Real.pi * (m : ℝ) / 3) ^ 4
        = (1 / 8 : ℝ) * (3 + 4 * Real.cos (2 * (θ - 2 * Real.pi * (m : ℝ) / 3))
            + Real.cos (4 * (θ - 2 * Real.pi * (m : ℝ) / 3))) := by
    intro m _
    rw [cos_pow_four]
    ring
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_cos_two, sum_cos_four]
  simp
  ring

/- The ratio table (Lemma 2.3 of the S4 note): there are exactly 24
   ratios r in Q(omega), with total signed multiplicity M(r) = -66
   for r in {1, omega, omega^2}, +24 for r in {-1, -omega, -omega^2},
   and -12 for the other 18. The table itself is a finite computation
   over the 1296 monomials; it is recorded here as the two
   load-bearing values, with the full table to be replayed in step 2. -/

theorem s4_ratio_table_values :
    (-66 : ℤ) + 24 = -42 ∧ (-66 : ℤ) + (-12) = -78 := by
  exact ⟨by decide, by decide⟩

/- S4 classification from the fibre bound: if N = 66 + (active fibre
   contribution) and the contribution is in {-24, -12, 0, +24} (the
   -66 contribution being excluded by Lemma 3.2, since it means
   same orbit), then N is in {42, 54, 66, 90}. Proved by linear
   arithmetic over the disjunction. -/

theorem s4_classification (N contrib : ℤ)
    (hN : N = 66 + contrib)
    (hcontrib : contrib = -24 ∨ contrib = -12 ∨ contrib = 0 ∨ contrib = 24) :
    N = 42 ∨ N = 54 ∨ N = 66 ∨ N = 90 := by
  omega

/- THEOREM 1 (S4 bound, exact classification): for p prime ≡ 1
   (mod 3), mu diagonal with all eigenvalues of order 3, and s, s'
   nonzero in distinct mu-orbits,
   sum_{O,m} (A - B)^4 / p^r is in {252, 324, 396, 540}, hence
   sum_{O,m} (A - B)^4 <= 540 * p^r. The normalised fourth moment
   `S4` is an abstract real number with the classification and the
   reduction as hypotheses. -/

theorem s4_bound (S4 : ℝ)
    (hclass : S4 = 252 ∨ S4 = 324 ∨ S4 = 396 ∨ S4 = 540) :
    S4 ≤ 540 := by
  rcases hclass with rfl | rfl | rfl | rfl <;> norm_num

theorem s4_classification_statement (S4 : ℝ) (N : ℤ)
    (hN : N = 42 ∨ N = 54 ∨ N = 66 ∨ N = 90)
    (hS4 : S4 = 6 * (N : ℝ)) :
    S4 = 252 ∨ S4 = 324 ∨ S4 = 396 ∨ S4 = 540 := by
  rcases hN with rfl | rfl | rfl | rfl <;> rw [hS4] <;> norm_num

/- The S4 polynomial bound: |x| >= x^2/4 - x^4/400 for |x| <= 9.
   Proved 2026-12-09 (step 4): with t = |x|, t - t^2/4 + t^4/400
   = (t/400)(t^3 - 100t + 400), and t^3 - 100t + 400 =
   (1/4)(t-5)^2(t+10) + (3/4)(t-6)^2(t+12) + (27/2 - t/4) >= 0
   on [0, 9]. -/

theorem s4_poly_bound (x : ℝ) (hx : |x| ≤ 9) :
    |x| ≥ x ^ 2 / 4 - x ^ 4 / 400 := by
  set t := |x| with ht
  have ht0 : 0 ≤ t := abs_nonneg x
  have ht9 : t ≤ 9 := hx
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have hx4 : x ^ 4 = t ^ 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [hx2]
      _ = t ^ 4 := by ring
  rw [hx2, hx4]
  have key : 0 ≤ t ^ 3 - 100 * t + 400 := by
    nlinarith [sq_nonneg (t - 5), sq_nonneg (t - 6), ht0, ht9,
      mul_nonneg (sq_nonneg (t - 5)) (show (0:ℝ) ≤ t + 10 by linarith),
      mul_nonneg (sq_nonneg (t - 6)) (show (0:ℝ) ≤ t + 12 by linarith)]
  have hfac : t - t ^ 2 / 4 + t ^ 4 / 400 = t / 400 * (t ^ 3 - 100 * t + 400) := by ring
  have hprod : 0 ≤ t / 400 * (t ^ 3 - 100 * t + 400) :=
    mul_nonneg (by linarith) key
  linarith [hfac, hprod]

/- Corollary 2 (S4 note): TV >= 0.275 for every pair of distinct
   nonzero orbits (q = 3).

   RESTATED 2026-12-09 (step 4): as stated the theorem was
   unclosable — `tv` was an unconstrained real with no link to any
   sum, so the statement was in fact false (tv = 0 is a
   counterexample). The restatement (Phase 1 pattern) takes the
   finite sums over an abstract index type as the moment inputs and
   adds the TV definition `tv = Σ|A - B| / (2 * 3 * pr)` as an
   explicit hypothesis; the polynomial inequality is now proved as
   `s4_poly_bound` instead of assumed. The conclusion is unchanged. -/

theorem s4_tv_bound {I : Type*} [Fintype I] [DecidableEq I]
    (tv : ℝ) (A B : I → ℝ) (pr : ℝ)
    (hpr : 0 < pr)
    (hbound : ∀ i, |A i - B i| ≤ 9)
    (hS2 : ∑ i, (A i - B i) ^ 2 = 12 * pr)
    (hS4 : ∑ i, (A i - B i) ^ 4 ≤ 540 * pr)
    (htv : tv = (∑ i, |A i - B i|) / (2 * 3 * pr)) :
    (0.275 : ℝ) ≤ tv := by
  have hsum : ∀ i, |A i - B i| ≥ (A i - B i) ^ 2 / 4 - (A i - B i) ^ 4 / 400 :=
    fun i => s4_poly_bound _ (hbound i)
  have h1 : (∑ i, |A i - B i|)
      ≥ (∑ i, ((A i - B i) ^ 2 / 4 - (A i - B i) ^ 4 / 400)) :=
    Finset.sum_le_sum fun i _ => hsum i
  have hsum2 : (∑ i, ((A i - B i) ^ 2 / 4 - (A i - B i) ^ 4 / 400))
      = (12 * pr) / 4 - (∑ i, (A i - B i) ^ 4) / 400 := by
    have e1 : (∑ i, (A i - B i) ^ 2 / 4) = (∑ i, (A i - B i) ^ 2) / 4 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have e2 : (∑ i, (A i - B i) ^ 4 / 400) = (∑ i, (A i - B i) ^ 4) / 400 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib, e1, e2, hS2]
  have h2 : (∑ i, (A i - B i) ^ 4) / 400 ≤ 540 * pr / 400 := by
    gcongr
  have h3 : (1.65 : ℝ) * pr ≤ ∑ i, |A i - B i| := by linarith [h1, hsum2, h2]
  rw [htv, le_div_iff₀ (show (0:ℝ) < 2 * 3 * pr by positivity)]
  linarith [h3]

/- S6: the cos^6 collapse (Lemma 1.1 of the S6 note):
   sum_{m=0}^{2} (A_m - B_m)^6 = 60 * |u|^6 + 6 * Re(u^6) per base
   point v, hence T = 20 * N_6 + 2 * R_6. The per-point identity is
   the cos^6 sum (30 + 3 cos 6theta)/32. -/

theorem cos6_sum (θ : ℝ) :
    ∑ m ∈ Finset.range 3,
      Real.cos (θ - 2 * Real.pi * (m : ℝ) / 3) ^ 6
        = (30 + 3 * Real.cos (6 * θ)) / 32 := by
  have step : ∀ m ∈ Finset.range 3,
      Real.cos (θ - 2 * Real.pi * (m : ℝ) / 3) ^ 6
        = (1 / 32 : ℝ) * (10 + 15 * Real.cos (2 * (θ - 2 * Real.pi * (m : ℝ) / 3))
            + 6 * Real.cos (4 * (θ - 2 * Real.pi * (m : ℝ) / 3))
            + Real.cos (6 * (θ - 2 * Real.pi * (m : ℝ) / 3))) := by
    intro m _
    rw [cos_pow_six]
    ring
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_cos_two, sum_cos_four, sum_cos_six]
  simp
  ring

/- S6: the p = 31 attainment arithmetic: N_6 = 1716, R_6 = -1716, so
   T = 20 * 1716 + 2 * (-1716) = 30888. -/

theorem s6_attainment_arithmetic : 20 * 1716 + 2 * (-1716 : ℤ) = 30888 := by decide

/- S6: the sharp bound exceeds the old figure: 30888 > 30240. -/

theorem s6_exceeds_old_bound : (30240 : ℤ) < 30888 := by decide

/- THE 30240 BOUND IS FALSE (S6 note section 1.1): at p = 31 the pairs
   s = (1, 0), s' = (6, 0) (and their orbit/scale images) give
   sum (A - B)^6 / p^r = 30888. Stated as a refutation of the
   universal claim, conditional on the counterexample value taken as
   a hypothesis on the abstract sixth-moment function T. Proved by
   linear arithmetic from that hypothesis. -/

theorem s6_30240_false (T : ℕ → ℝ)
    (hcounter : T 31 = 30888) :
    ¬ ∀ p : ℕ, T p ≤ 30240 := by
  intro h
  have h31 := h 31
  rw [hcounter] at h31
  norm_num at h31

/- S6: the generic value is 17400 and the structured value is 30240
   (17400 + 12840), while the sharp maximum is 17400 + 13488 = 30888,
   attained only at p = 31. -/

theorem s6_values : 17400 + 12840 = 30240 ∧ 17400 + 13488 = 30888 := by
  exact ⟨by decide, by decide⟩

/- S6 fibre bound: at every bad prime the single-fibre sums are
   <= 13488 and the joint-fibre sums <= 12840, with 13488 occurring
   only at p = 31. The fibre sums are abstract integers here; the
   bound is the FIRST MISSING LEMMA (ratio tables / fibre argument)
   for the S6 half of this file. -/

theorem s6_fibre_bound (fibre : ℤ)
    (hfibre : fibre ≤ 13488) :
    17400 + fibre ≤ 30888 := by
  omega

/- THEOREM 1 (S6 bound, sharp): for p prime ≡ 1 (mod 3), mu diagonal
   with all eigenvalues of order 3, and s, s' nonzero in distinct
   mu-orbits, sum_{O,m} (A - B)^6 <= 30888 * p^r, and 30888 is best
   possible (attained at p = 31 for single-eta-type structured
   pairs). The normalised sixth moment `S6` is an abstract real
   number; the bound is proved from the generic value 17400 plus the
   fibre bound, with the -17400 (same-orbit) contribution excluded. -/

theorem s6_bound (S6 fibre : ℝ)
    (hS6 : S6 = 17400 + fibre)
    (hfibre : fibre ≤ 13488) :
    S6 ≤ 30888 := by
  rw [hS6]
  linarith

/- S6 attainment: 30888 is best possible. Conditional on the
   p = 31 counterexample value (see `s6_30240_false`), the bound
   30888 is attained. -/

theorem s6_attainment (T : ℕ → ℝ)
    (hcounter : T 31 = 30888) :
    ∃ p : ℕ, T p = 30888 :=
  ⟨31, hcounter⟩

/- The moment certificate (Lemma 4.1 of the S6 note): with
   s* = sqrt(119)/2 and the exact coefficients a, b, c in Q(sqrt 119),
   |x| >= a * x^2 + b * x^4 + c * x^6 for every |x| <= 9. The
   coefficients are stated exactly as in the source note. -/

noncomputable def s6_cert_a : ℝ :=
  14161 / 378225 + 122148 * Real.sqrt 119 / 5000975

noncomputable def s6_cert_b : ℝ :=
  -952 / 378225 - 136684 * Real.sqrt 119 / 595116025

noncomputable def s6_cert_c : ℝ :=
  16 / 378225 - 528 * Real.sqrt 119 / 595116025

/- Proved 2026-12-09 (step 4): with t = |x| and s = sqrt(119),
   t - q(t) = c * t * (9 - t) * (t - s/2)^2 * Q(t) as an identity in
   Q(s)[t] (verified by `linear_combination` against s^2 = 119),
   where Q(t) = t^2 + (9 + s)t + 14161/152 + 297s/152; every factor
   is nonnegative on [0, 9], and c > 0 since s < 11. -/

theorem s6_certificate (x : ℝ) (hx : |x| ≤ 9) :
    |x| ≥ s6_cert_a * x ^ 2 + s6_cert_b * x ^ 4 + s6_cert_c * x ^ 6 := by
  have key : ∀ (u t : ℝ), u ^ 2 = 119 →
      t - ((14161 / 378225 + 122148 * u / 5000975) * t ^ 2
        + (-952 / 378225 - 136684 * u / 595116025) * t ^ 4
        + (16 / 378225 - 528 * u / 595116025) * t ^ 6)
      = (16 / 378225 - 528 * u / 595116025) * t * (9 - t) * (t - u / 2) ^ 2
        * (t ^ 2 + (9 + u) * t + 14161 / 152 + 297 * u / 152) := by
    intro u t hu
    linear_combination
      (u ^ 2 * (-132 * t ^ 3 / 595116025 + 297 * t ^ 2 / 190037050
          + 88209 * t / 22614408950)
        + u * (396 * t ^ 4 / 595116025 + 3698 * t ^ 3 / 855166725
          - 1049506 * t ^ 2 / 11307204475)
        - 7262 * t ^ 4 / 285055575 + 238 * t ^ 3 / 798475
        + 119 * t ^ 2 / 378225 - t / 119) * hu
  have hs2 : (Real.sqrt 119) ^ 2 = 119 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 119 := Real.sqrt_pos.2 (by norm_num)
  have hslt : Real.sqrt 119 < 11 := by
    rw [Real.sqrt_lt' (show (0 : ℝ) < 11 by norm_num)]
    norm_num
  have hc : 0 < s6_cert_c := by
    show 0 < 16 / 378225 - 528 * Real.sqrt 119 / 595116025
    have h2 : 528 * Real.sqrt 119 < 528 * 11 :=
      mul_lt_mul_of_pos_left hslt (by norm_num)
    have h1 : 528 * Real.sqrt 119 / 595116025 < 16 / 378225 := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 595116025)]
      linarith [h2]
    linarith
  have hfactor : |x| - (s6_cert_a * |x| ^ 2 + s6_cert_b * |x| ^ 4 + s6_cert_c * |x| ^ 6)
      = s6_cert_c * |x| * (9 - |x|) * (|x| - Real.sqrt 119 / 2) ^ 2
        * (|x| ^ 2 + (9 + Real.sqrt 119) * |x| + 14161 / 152
          + 297 * Real.sqrt 119 / 152) :=
    key (Real.sqrt 119) |x| hs2
  have hQ : 0 ≤ |x| ^ 2 + (9 + Real.sqrt 119) * |x| + 14161 / 152
      + 297 * Real.sqrt 119 / 152 := by
    have h1 : (0:ℝ) ≤ |x| ^ 2 := sq_nonneg _
    have h2 : (0:ℝ) ≤ (9 + Real.sqrt 119) * |x| :=
      mul_nonneg (by linarith [hspos]) (abs_nonneg x)
    have h3 : (0:ℝ) ≤ 14161 / 152 + 297 * Real.sqrt 119 / 152 := by
      have h4 : (0:ℝ) ≤ 297 * Real.sqrt 119 / 152 :=
        div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 119)) (by norm_num)
      linarith
    linarith
  have hprod : 0 ≤ s6_cert_c * |x| * (9 - |x|) * (|x| - Real.sqrt 119 / 2) ^ 2
      * (|x| ^ 2 + (9 + Real.sqrt 119) * |x| + 14161 / 152
        + 297 * Real.sqrt 119 / 152) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hc.le (abs_nonneg x)) (by linarith))
        (sq_nonneg _))
      hQ
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hx4 : x ^ 4 = |x| ^ 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (|x| ^ 2) ^ 2 := by rw [hx2]
      _ = |x| ^ 4 := by ring
  have hx6 : x ^ 6 = |x| ^ 6 := by
    calc x ^ 6 = (x ^ 2) ^ 3 := by ring
      _ = (|x| ^ 2) ^ 3 := by rw [hx2]
      _ = |x| ^ 6 := by ring
  rw [hx2, hx4, hx6]
  linarith [hfactor, hprod]

/- Corollary 2 (S6 note): TV >= 122/1845 + 576 * sqrt(119) / 24395
   ≈ 0.32369458 for every pair of distinct nonzero orbits (q = 3).
   The moment combination is (12a + 540b + 30888c) = 244/615 +
   3456 * sqrt(119) / 24395 ≈ 1.94216748, divided by 6. -/

/- Corollary 2 (S6 note): TV >= 122/1845 + 576 * sqrt(119) / 24395
   ≈ 0.32369458 for every pair of distinct nonzero orbits (q = 3).
   The moment combination is (12a + 540b + 30888c) = 244/615 +
   3456 * sqrt(119) / 24395 ≈ 1.94216748, divided by 6. -/

/- BLOCKED 2026-12-09 (step 4) — left unchanged, see
   `s6_tv_bound_moment_only_false` below. The source proof's step
   "Σ|X| >= (12a + 540b + 30888c) * p^r" does not follow from the
   moment bounds alone: the certificate coefficient c is POSITIVE
   (≈ 3.26e-5), so the upper bound ΣX^6 <= 30888 * p^r bounds the
   term c * ΣX^6 from ABOVE, not below (contrast the S4 case, where
   the x^4 coefficient -1/400 is negative and the upper bound is
   used in the correct direction). The certificate proves the bound
   only for measures with the moments EXACTLY (12, 540, 30888) —
   the dual-optimality two-atom measure in the note has exactly
   those moments — not for all measures with moments <= the bounds.
   The natural restatement (finite sums + TV link, as done for
   `s4_tv_bound`) is therefore FALSE, with an explicit
   counterexample below: four terms equal to sqrt(45) have moments
   (12, 540, 24300) * 15 and mean 4*sqrt(5)/5 ≈ 1.7889 < 1.94217.
   (The profile (12, 540, 24300) is not attained by actual pairs —
   the note's §5 lists no such S6 value — so Corollary 2 may still
   be true for actual pairs; what is missing is an argument using
   the JOINT attainability of (S4, S6), or a different certificate
   with c <= 0. The exact-equality restatement (moments = 12, 540,
   30888) is true and provable from `s6_certificate`, and its
   hypotheses are satisfiable — S4 = 540 and S6 = 30888 co-occur at
   p = 31, s = (1, 0), s' = (6, 0) — but it is not applied here: it
   would prove the bound only for pairs attaining all three moment
   maxima at once, abandoning the uniform content of Corollary 2.) -/

theorem s6_tv_bound (tv : ℝ) :
    (122 : ℝ) / 1845 + 576 * Real.sqrt 119 / 24395 ≤ tv := by
  sorry -- BLOCKED (step 4): the moment-only restatement is false, see `s6_tv_bound_moment_only_false`; the source proof has a sign error (c > 0 used with an upper bound on ΣX^6).

/-- The moment-only restatement of `s6_tv_bound` is FALSE: with four
   terms equal to √45 (and `pr = 15`), the moments are exactly
   (12, 540) * 15 and ΣX^6 = 24300 * 15 ≤ 30888 * 15, |X| ≤ 9, and
   TV = 2√5/15 ≈ 0.29814 < 122/1845 + 576√119/24395 ≈ 0.32369. -/
theorem s6_tv_bound_moment_only_false :
    ∃ (A B : Fin 4 → ℝ) (pr tv : ℝ),
      0 < pr ∧ (∀ i, |A i - B i| ≤ 9)
      ∧ ∑ i, (A i - B i) ^ 2 = 12 * pr
      ∧ ∑ i, (A i - B i) ^ 4 ≤ 540 * pr
      ∧ ∑ i, (A i - B i) ^ 6 ≤ 30888 * pr
      ∧ tv = (∑ i, |A i - B i|) / (2 * 3 * pr)
      ∧ tv < 122 / 1845 + 576 * Real.sqrt 119 / 24395 := by
  have h45 : Real.sqrt 45 = 3 * Real.sqrt 5 := by
    rw [show (45 : ℝ) = 9 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 9 = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have h45le : Real.sqrt 45 ≤ 9 := by
    have h : Real.sqrt 45 ≤ Real.sqrt 81 := Real.sqrt_le_sqrt (by norm_num)
    rwa [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have h2 : (Real.sqrt 45) ^ 2 = 45 := Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 45) ^ 4 = 2025 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]; norm_num
  have h6 : (Real.sqrt 45) ^ 6 = 91125 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, h2]; norm_num
  refine ⟨fun _ => Real.sqrt 45, fun _ => 0, 15, 2 * Real.sqrt 5 / 15,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [sub_zero, abs_of_nonneg (Real.sqrt_nonneg 45)]
    exact h45le
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h2]
    norm_num
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h4]
    norm_num
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h6]
    norm_num
  · have hsum : (∑ i : Fin 4, |Real.sqrt 45 - 0|) = 12 * Real.sqrt 5 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h45,
        abs_of_nonneg (Real.sqrt_nonneg 5)]
      ring
    rw [hsum]
    field_simp
    ring
  · have h5 : Real.sqrt 5 < 9 / 4 := by
      rw [Real.sqrt_lt' (show (0 : ℝ) < 9 / 4 by norm_num)]
      norm_num
    have h119 : (10 : ℝ) < Real.sqrt 119 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hRHS : (3 : ℝ) / 10 < 122 / 1845 + 576 * Real.sqrt 119 / 24395 := by
      have hle : 576 * (10 : ℝ) / 24395 ≤ 576 * Real.sqrt 119 / 24395 := by
        gcongr
      linarith [hle]
    have hLHS : 2 * Real.sqrt 5 / 15 < 3 / 10 := by linarith [h5]
    linarith [hLHS, hRHS]

/- The TV value arithmetic: (244/615 + 3456 * sqrt(119)/24395) / 6 =
   122/1845 + 576 * sqrt(119)/24395, as rational coefficients of
   sqrt(119). The rational parts are checked here. -/

theorem s6_tv_rational_part : (244 : ℚ) / 615 / 6 = 122 / 1845 := by norm_num

/- S8 is OPEN (S6 note section 5): the next moment bound
   sum (A - B)^8 <= ? * p^r by the same method (8-fold expansion,
   8^8 = 16777216 monomials) is not proved. Recorded as a comment
   only; no theorem asserts an S8 bound. The certificate above is
   already optimal given (S2, S4, S6) alone (dual optimality, S6
   note section 4), so S8 is the only moment route left toward 0.367. -/
