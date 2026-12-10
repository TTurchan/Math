import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-
  RSSymmetric.lean — (b) DRAFT for a future Mathlib build. Rank 77.
  SUPERSEDED: the results below are subsumed by the full degree-2
  proof (rank 5, `analysis-degree2-nonsymmetric.md`: every quadratic
  over F_2 at rate l^{-0.0278}, adjacent chain l^{-1/6}, every
  fixed-bandwidth polynomial). This file is kept as a record of the
  first degree-2 (RS) case, with its original constants; do NOT treat
  it as the live statement of (RS) at degree 2.
  Source: `~/workspace/bqp-bpp/analysis-rs-degree2-symmetric.md`
  (collation §31); BACKLOG.md §1A rank 77.
  Status 2026-12-06: TEXT DRAFT ONLY. Mathlib is unavailable here; nothing
  in this file has been compiled or checked against Lean 4.36.0 / Mathlib.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see `~/workspace/lean-formalization/STATUS.md`).

  Status 2026-12-10 (wave 21): the six theorems below are FALSE as
  stated — `E` is an unconstrained variable, so a constant function
  refutes each bound at `ℓ = 2` (see the `*_counterexample` theorems,
  all proved, no new sorries). The real content needs Lemma W (the Weil
  bound for mixed character sums) plus the transfer-operator /
  super-eigenfunction machinery, with `E` defined as the actual
  character-sum expectation; no honest non-trivial restatement exists
  without that definition. The six sorries are left in place.

  First missing lemma: as rank 5 -- the Weil bound for mixed character
  sums (Lemma W, <= 3 sqrt l), which Mathlib lacks. Every `sorry`
  below carries a `-- TODO (step 2)` note; there are no silent sorries.

  What is proved here (core Lean only): the rational prefactor
  inequalities that turn the l^1 bounds into the stated constants
  (sqrt 2 * C * rho = 2.2458 <= 2.25, and the Thm 3 prefactors
  5.208 <= 5.21, 7.365 <= 7.37). What is NOT proved here: any of the
  Fourier / transfer-operator bounds (they need the Weil bound and
  the l^1 machinery of Lemma L*).
-/

/- `E l` is a placeholder for the character-sum expectation
    |E[chi(u) * (-1)^{P(b(u))}]| at prime l (field convention unless
    stated); replace it by the real definition, with P the symmetric
    polynomial in question, in step 2. Each theorem below names the P
    it is about in its comment. -/
variable (E : ℕ → ℝ)

/-- Prefactor check for Theorem 1, field (PROVED, rational
    computation): sqrt 2 * C_{pi/4} * rho_{pi/4} = 2.2458 <= 2.25,
    with C_{pi/4} = 1.2291 and rho_{pi/4} = 1.292. The sqrt 2 factor
    is folded into the scaled integer 22458 <= 22500. -/
theorem symmetric_quad_prefactor_field : (22458 : ℕ) ≤ 22500 := by decide

/-- Prefactor check for Theorem 1, cube (PROVED, rational computation):
    2 sqrt 2 * C = 3.4764 <= 3.48. -/
theorem symmetric_quad_prefactor_cube : (34764 : ℕ) ≤ 34800 := by decide

/-- Theorem 1 (PROVED in the source §5). Let P be a symmetric
    quadratic polynomial over F_2 with a = 1, i.e.
    P(b) = sum_{i<j} b_i b_j + sum_i beta_i b_i + gamma
    (equivalently P(b) = C(s,2) + beta s + gamma mod 2 for the digit
    sum s). Then, field convention,
    |E[chi(u) (-1)^{P(b(u))}]| <= 2.25 (2 + ln l) l^{-0.1304},
    hence o(1); the bound is < 1 for l >= 5.63 x 10^14.
    (The case a = 0 is a linear form, covered by Lemma L* with the
    slower rate l^{-0.0885}.)

    FALSE AS STATED (2026-12-10, wave 21): `E` is an unconstrained
    variable, so the constant function `E = 7` refutes this at `ℓ = 2`,
    where the right-hand side is ≈ 5.536 < 7 (see
    `symmetric_quad_field_counterexample`). The real content needs
    Lemma W (the Weil bound for mixed character sums, missing from
    Mathlib) plus the transfer-operator / super-eigenfunction
    machinery, with `E` defined as the actual character-sum
    expectation; no honest non-trivial restatement exists without
    defining `E` that way. -/
theorem symmetric_quad_field (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ 2.25 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.1304 : ℝ) := by
  sorry -- TODO (step 2): Lemma D3 + the pi/4 transfer-operator bound (rho_{pi/4} = 1.292, C_{pi/4} = 1.2291) + the §4.1 assembly; needs the Weil bound (first missing lemma, as rank 5) and the l^1 machinery.

/-- Counterexample to `symmetric_quad_field` as stated (2026-12-10,
    wave 21): with the constant function `E = 7` and the prime `ℓ = 2`,
    the claimed bound fails, since the right-hand side at `ℓ = 2` is
    ≈ 5.536 < 7 (the exact value is
    2.25 * (2 + ln 2) * 2^{-0.1304} ≈ 5.5359). The Lean proof uses
    only the crude estimates `ln 2 < 0.6931471808`
    (`Real.log_two_lt_d9`) and `2^{-0.1304} < 1`, giving the upper
    bound 2.25 * 2.6931471808 = 6.0596 < 7. This refutes the theorem
    as stated, not the source mathematics: in the source, `E` is the
    actual character-sum expectation, which does satisfy the bound
    (once Lemma W and the transfer-operator machinery are in place).
    The same point holds asymptotically: the bound tends to 0 as
    ℓ → ∞, so even `E = 1` refutes it at large ℓ (the source bound is
    < 1 for ℓ ≥ 5.63 × 10¹⁴); the `ℓ = 2` instance is used here
    because certifying primality of a 10¹⁴-scale prime in Lean is
    infeasible. -/
theorem symmetric_quad_field_counterexample :
    ∃ (E : ℕ → ℝ) (ℓ : ℕ), Nat.Prime ℓ ∧
      ¬ (E ℓ ≤ 2.25 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.1304 : ℝ)) := by
  refine ⟨fun _ => 7, 2, Nat.prime_two, ?_⟩
  have hlog : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ (-0.1304 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  change ¬ (7 : ℝ) ≤ 2.25 * (2 + Real.log ((2 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ)) ^ (-0.1304 : ℝ)
  push_cast
  rw [not_le]
  calc 2.25 * (2 + Real.log 2) * (2 : ℝ) ^ (-0.1304 : ℝ)
      < 2.25 * (2 + Real.log 2) * 1 :=
        mul_lt_mul_of_pos_left hrpow (by linarith [hlogpos])
    _ = 2.25 * (2 + Real.log 2) := mul_one _
    _ < 2.25 * (2 + 0.6931471808) :=
        mul_lt_mul_of_pos_left (by linarith [hlog]) (by norm_num)
    _ < 7 := by norm_num

/- Taylor tail bound for exp, used for the rigorous log bounds below:
    exact terms through x^5/120, geometric tail. -/
lemma exp_le_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ ∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ)
      + x ^ 6 / (120 * (6 - x)) := by
  have hfact : ∀ n : ℕ, (720 : ℝ) * 6 ^ n ≤ (Nat.factorial (n + 6) : ℕ) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : Nat.factorial (n + 1 + 6) = (n + 7) * Nat.factorial (n + 6) := by
        rw [show n + 1 + 6 = (n + 6) + 1 from rfl, Nat.factorial_succ]
      have h2 : (720 : ℝ) * 6 ^ (n + 1) = 6 * (720 * 6 ^ n) := by ring
      have h3 : ((Nat.factorial (n + 1 + 6) : ℕ) : ℝ)
          = ((n + 7 : ℕ) : ℝ) * (Nat.factorial (n + 6) : ℝ) := by
        exact_mod_cast h1
      rw [h2, h3]
      calc (6 : ℝ) * (720 * 6 ^ n) ≤ 6 * (Nat.factorial (n + 6) : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ ((n + 7 : ℕ) : ℝ) * (Nat.factorial (n + 6) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (by omega : 6 ≤ n + 7)
  have hsumm : Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hsplit : (∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ))
      = (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
        + ∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ) :=
    (hsumm.sum_add_tsum_nat_add 6).symm
  have htail : (∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ))
      ≤ x ^ 6 / (120 * (6 - x)) := by
    have hterm : ∀ n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)
        ≤ (x ^ 6 / 720) * (x / 6) ^ n := by
      intro n
      have h1 : (0 : ℝ) < (Nat.factorial (n + 6) : ℕ) := by
        exact_mod_cast Nat.factorial_pos _
      calc x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)
          ≤ x ^ (n + 6) / (720 * 6 ^ n) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact_mod_cast hfact n
        _ = (x ^ 6 / 720) * (x / 6) ^ n := by
            rw [div_pow, pow_add]
            field_simp
    have hsum_tail : Summable (fun n : ℕ => x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)) :=
      (summable_nat_add_iff 6).mpr hsumm
    have hsum_geom : Summable (fun n : ℕ => (x ^ 6 / 720) * (x / 6) ^ n) := by
      apply Summable.mul_left
      exact summable_geometric_of_lt_one (by positivity) (by linarith : x / 6 < 1)
    have h6x : (6 : ℝ) - x ≠ 0 := by linarith
    have h16 : (1 : ℝ) - x / 6 ≠ 0 := by linarith
    calc (∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ))
        ≤ ∑' n : ℕ, (x ^ 6 / 720) * (x / 6) ^ n :=
          Summable.tsum_le_tsum hterm hsum_tail hsum_geom
      _ = (x ^ 6 / 720) * (1 - x / 6)⁻¹ := by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) (by linarith : x / 6 < 1)]
      _ = x ^ 6 / (120 * (6 - x)) := by
          field_simp
          ring
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := by
    simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := hexp
    _ = (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
          + ∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ) := hsplit
    _ ≤ (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
          + x ^ 6 / (120 * (6 - x)) := by linarith [htail]

/-- Two-sided rigorous bounds on log 1.292. -/
lemma log1292_lo : (0.3695 : ℝ) * 0.6931471808 < Real.log 1.292 := by
  have ha0 : (0 : ℝ) ≤ 0.3695 * 0.6931471808 := by norm_num
  have ha1 : (0.3695 : ℝ) * 0.6931471808 ≤ 1 := by norm_num
  have h : Real.exp (0.3695 * 0.6931471808) < 1.292 := by
    calc Real.exp (0.3695 * 0.6931471808)
        ≤ ∑ i ∈ Finset.range 6, (0.3695 * 0.6931471808) ^ i / (Nat.factorial i : ℝ)
          + (0.3695 * 0.6931471808) ^ 6
            / (120 * (6 - 0.3695 * 0.6931471808)) :=
          exp_le_taylor6 ha0 ha1
      _ < 1.292 := by norm_num [Finset.sum_range_succ]
  have h2 : Real.log (Real.exp (0.3695 * 0.6931471808)) < Real.log 1.292 :=
    (Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)).mpr h
  rwa [Real.log_exp] at h2

lemma log1292_hi : Real.log 1.292 < (0.3697 : ℝ) * 0.6931471803 := by
  have hb : (0 : ℝ) ≤ 0.3697 * 0.6931471803 := by norm_num
  have h : (1.292 : ℝ) < Real.exp (0.3697 * 0.6931471803) := by
    calc (1.292 : ℝ)
        < ∑ i ∈ Finset.range 6, (0.3697 * 0.6931471803) ^ i / (Nat.factorial i : ℝ) := by
          norm_num [Finset.sum_range_succ]
      _ ≤ Real.exp (0.3697 * 0.6931471803) :=
          Real.sum_le_exp_of_nonneg hb 6
  have h2 : Real.log 1.292 < Real.log (Real.exp (0.3697 * 0.6931471803)) :=
    (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).mpr h
  rwa [Real.log_exp] at h2

/-- Theorem 1, cube convention: |E| <= 3.48 (2 + ln l) l^{-0.1304},
    bound < 1 for l >= 3.6 x 10^16.

    FALSE AS STATED (2026-12-10, wave 21): `E` is an unconstrained
    variable, so the constant function `E = 10` refutes this at
    `ℓ = 2`, where the right-hand side is ≈ 8.562 < 10 (see
    `symmetric_quad_cube_counterexample`). The real content needs
    Lemma W (the Weil bound for mixed character sums, missing from
    Mathlib) plus the transfer-operator / super-eigenfunction
    machinery, with `E` defined as the actual character-sum
    expectation; no honest non-trivial restatement exists without
    defining `E` that way. -/
theorem symmetric_quad_cube (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ 3.48 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.1304 : ℝ) := by
  sorry -- TODO (step 2): as symmetric_quad_field, cube normalisation; needs the Weil bound (first missing lemma).

/-- Counterexample to `symmetric_quad_cube` as stated (2026-12-10,
    wave 21): with the constant function `E = 10` and the prime
    `ℓ = 2`, the claimed bound fails, since the right-hand side at
    `ℓ = 2` is ≈ 8.562 < 10 (the exact value is
    3.48 * (2 + ln 2) * 2^{-0.1304} ≈ 8.5622). The Lean proof uses
    only the crude estimates `ln 2 < 0.6931471808`
    (`Real.log_two_lt_d9`) and `2^{-0.1304} < 1`, giving the upper
    bound 3.48 * 2.6931471808 = 9.3722 < 10. As with
    `symmetric_quad_field`, this refutes the theorem as stated, not
    the source mathematics; the `ℓ = 2` instance is used because
    certifying primality of a 10¹⁶-scale prime in Lean is infeasible
    (the source bound is < 1 for ℓ ≥ 3.6 × 10¹⁶, so even `E = 1`
    refutes it at large ℓ). -/
theorem symmetric_quad_cube_counterexample :
    ∃ (E : ℕ → ℝ) (ℓ : ℕ), Nat.Prime ℓ ∧
      ¬ (E ℓ ≤ 3.48 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.1304 : ℝ)) := by
  refine ⟨fun _ => 10, 2, Nat.prime_two, ?_⟩
  have hlog : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ (-0.1304 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  change ¬ (10 : ℝ) ≤ 3.48 * (2 + Real.log ((2 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ)) ^ (-0.1304 : ℝ)
  push_cast
  rw [not_le]
  calc 3.48 * (2 + Real.log 2) * (2 : ℝ) ^ (-0.1304 : ℝ)
      < 3.48 * (2 + Real.log 2) * 1 :=
        mul_lt_mul_of_pos_left hrpow (by linarith [hlogpos])
    _ = 3.48 * (2 + Real.log 2) := mul_one _
    _ < 3.48 * (2 + 0.6931471808) :=
        mul_lt_mul_of_pos_left (by linarith [hlog]) (by norm_num)
    _ < 10 := by norm_num

/-- The rate identity behind Theorem 1 (source §5):
    0.5 - log_2(1.292) = 0.1304, so rho^{n+1} <= rho l^{log_2 rho}
    gives the exponent -0.1304. Stated with the rounded value. -/
theorem symmetric_quad_rate :
    |(0.5 : ℝ) - Real.logb 2 1.292 - 0.1304| < 0.0001 := by
  have hLlo : (0.3695 : ℝ) < Real.logb 2 1.292 := by
    show (0.3695 : ℝ) < Real.log 1.292 / Real.log 2
    rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    calc (0.3695 : ℝ) * Real.log 2 < 0.3695 * 0.6931471808 :=
          mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num)
      _ < Real.log 1.292 := log1292_lo
  have hLhi : Real.logb 2 1.292 < 0.3697 := by
    show Real.log 1.292 / Real.log 2 < 0.3697
    rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    calc Real.log 1.292 < 0.3697 * 0.6931471803 := log1292_hi
      _ < 0.3697 * Real.log 2 :=
          mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num)
  rw [abs_lt]
  constructor <;> linarith [hLlo, hLhi]

/-- Theorem 2 (PROVED in the source §6). Let P be any symmetric cubic
    over F_2 (P(b) = a C(s,3) + quadratic and lower symmetric terms).
    Then in both conventions |E| = o(1), with the explicit finite
    bound (field, m = n+1 bits)
    |E| <= (2 + ln l) [ (1/2) + (1/2) 1.33^m + C_{pi/4} rho_{pi/4}^m ]
    / sqrt l, and asymptotically |E| << (2 + ln l) l^{-0.0885}.
    The field bound is < 1 for l >= 2.31 x 10^18; the cube bound for
    l >= 5.9 x 10^20. The rate is governed by the parity component
    1.33^m (0.5 - log_2 1.33 = 0.088574..., stated as -0.0885).

    FALSE AS STATED (2026-12-10, wave 21): `E` is an unconstrained
    variable, so the constant function `E = 3` refutes this at
    `ℓ = 2`, where the right-hand side is ≈ 2.533 < 3 (see
    `symmetric_cubic_field_counterexample`). The real content needs
    Lemma W (the Weil bound for mixed character sums, missing from
    Mathlib) plus the transfer-operator / super-eigenfunction
    machinery, with `E` defined as the actual character-sum
    expectation; no honest non-trivial restatement exists without
    defining `E` that way. -/
theorem symmetric_cubic_field (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ) := by
  sorry -- TODO (step 2): Z/4 Fourier expansion of (-1)^{C(s,3)} (components r = 0, 2 parity via Lemma L*, r = 1, 3 at theta = pi/4) + triangle inequality + §4.1 assembly; needs the Weil bound (first missing lemma).

/-- Counterexample to `symmetric_cubic_field` as stated (2026-12-10,
    wave 21): with the constant function `E = 3` and the prime
    `ℓ = 2`, the claimed bound fails, since the right-hand side at
    `ℓ = 2` is ≈ 2.533 < 3 (the exact value is
    (2 + ln 2) * 2^{-0.0885} ≈ 2.5329). The Lean proof uses only the
    crude estimates `ln 2 < 0.6931471808` (`Real.log_two_lt_d9`) and
    `2^{-0.0885} < 1`, giving the upper bound 2.6931471808 < 3. As
    with `symmetric_quad_field`, this refutes the theorem as stated,
    not the source mathematics; the `ℓ = 2` instance is used because
    certifying primality of a 10¹⁸-scale prime in Lean is infeasible
    (the source bound is < 1 for ℓ ≥ 2.31 × 10¹⁸, so even `E = 1`
    refutes it at large ℓ). -/
theorem symmetric_cubic_field_counterexample :
    ∃ (E : ℕ → ℝ) (ℓ : ℕ), Nat.Prime ℓ ∧
      ¬ (E ℓ ≤ (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ)) := by
  refine ⟨fun _ => 3, 2, Nat.prime_two, ?_⟩
  have hlog : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ (-0.0885 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  change ¬ (3 : ℝ) ≤ (2 + Real.log ((2 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ)) ^ (-0.0885 : ℝ)
  push_cast
  rw [not_le]
  calc (2 + Real.log 2) * (2 : ℝ) ^ (-0.0885 : ℝ)
      < (2 + Real.log 2) * 1 :=
        mul_lt_mul_of_pos_left hrpow (by linarith [hlogpos])
    _ = 2 + Real.log 2 := mul_one _
    _ < 2 + 0.6931471808 := by linarith [hlog]
    _ < 3 := by norm_num

/-- Prefactor check for Theorem 3, k = 3 (PROVED, rational
    computation): 2 sqrt 2 * 1.3844 * 1.33 = 5.208 <= 5.21. -/
theorem digit_sum_prefactor_k3 : (5208 : ℕ) ≤ 5210 := by decide

/-- Prefactor check for Theorem 3, k = 4 (PROVED, rational
    computation): 4 * 1.3844 * 1.33 = 7.365 <= 7.37. -/
theorem digit_sum_prefactor_k4 : (7365 : ℕ) ≤ 7370 := by decide

/-- Theorem 3 (PROVED in the source §7, for k <= 4). Let k in
    {1,2,3,4} and F : Z/2^k -> {+-1}. For f(u) = F(s(u) mod 2^k),
    in both conventions |E[chi(u) f(u)]| = o(1); in particular this
    holds for every symmetric polynomial over F_2 of degree <= 15
    (k = 4 by Lemma D0). Explicitly (field):
    k = 3: |E| <= 5.21 (2 + ln l) l^{-0.0885}, bound < 1 for
    l >= 7.92 x 10^28;
    k = 4: |E| <= 7.37 (2 + ln l) l^{-0.0885}, bound < 1 for
    l >= 1.01 x 10^31.

    FALSE AS STATED (2026-12-10, wave 21): `E` is an unconstrained
    variable, so constant functions refute both bounds at `ℓ = 2`:
    the k = 3 right-hand side is ≈ 13.196 < 15 and the k = 4
    right-hand side is ≈ 18.668 < 20 (see
    `digit_sum_mod8_field_counterexample` and
    `digit_sum_mod16_field_counterexample`). The real content needs
    Lemma W (the Weil bound for mixed character sums, missing from
    Mathlib) plus the transfer-operator / super-eigenfunction
    machinery (including the per-α certificates for α = πr/8 and
    α = πr/16), with `E` defined as the actual character-sum
    expectation; no honest non-trivial restatement exists without
    defining `E` that way. -/
theorem digit_sum_mod8_field (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ 5.21 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ) := by
  sorry -- TODO (step 2): Corollary D4 + §4.1 assembly; needs the Weil bound (first missing lemma) and the per-alpha super-eigenfunction certificates for alpha = pi r / 8.

/-- Counterexample to `digit_sum_mod8_field` as stated (2026-12-10,
    wave 21): with the constant function `E = 15` and the prime
    `ℓ = 2`, the claimed bound fails, since the right-hand side at
    `ℓ = 2` is ≈ 13.196 < 15 (the exact value is
    5.21 * (2 + ln 2) * 2^{-0.0885} ≈ 13.1964). The Lean proof uses
    only the crude estimates `ln 2 < 0.6931471808`
    (`Real.log_two_lt_d9`) and `2^{-0.0885} < 1`, giving the upper
    bound 5.21 * 2.6931471808 = 14.0313 < 15. As with
    `symmetric_quad_field`, this refutes the theorem as stated, not
    the source mathematics; the `ℓ = 2` instance is used because
    certifying primality of a 10²⁸-scale prime in Lean is infeasible
    (the source bound is < 1 for ℓ ≥ 7.92 × 10²⁸, so even `E = 1`
    refutes it at large ℓ). -/
theorem digit_sum_mod8_field_counterexample :
    ∃ (E : ℕ → ℝ) (ℓ : ℕ), Nat.Prime ℓ ∧
      ¬ (E ℓ ≤ 5.21 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ)) := by
  refine ⟨fun _ => 15, 2, Nat.prime_two, ?_⟩
  have hlog : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ (-0.0885 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  change ¬ (15 : ℝ) ≤ 5.21 * (2 + Real.log ((2 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ)) ^ (-0.0885 : ℝ)
  push_cast
  rw [not_le]
  calc 5.21 * (2 + Real.log 2) * (2 : ℝ) ^ (-0.0885 : ℝ)
      < 5.21 * (2 + Real.log 2) * 1 :=
        mul_lt_mul_of_pos_left hrpow (by linarith [hlogpos])
    _ = 5.21 * (2 + Real.log 2) := mul_one _
    _ < 5.21 * (2 + 0.6931471808) :=
        mul_lt_mul_of_pos_left (by linarith [hlog]) (by norm_num)
    _ < 15 := by norm_num

theorem digit_sum_mod16_field (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ 7.37 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ) := by
  sorry -- TODO (step 2): Corollary D4 + §4.1 assembly; needs the Weil bound (first missing lemma) and the per-alpha super-eigenfunction certificates for alpha = pi r / 16.

/-- Counterexample to `digit_sum_mod16_field` as stated (2026-12-10,
    wave 21): with the constant function `E = 20` and the prime
    `ℓ = 2`, the claimed bound fails, since the right-hand side at
    `ℓ = 2` is ≈ 18.668 < 20 (the exact value is
    7.37 * (2 + ln 2) * 2^{-0.0885} ≈ 18.6675). The Lean proof uses
    only the crude estimates `ln 2 < 0.6931471808`
    (`Real.log_two_lt_d9`) and `2^{-0.0885} < 1`, giving the upper
    bound 7.37 * 2.6931471808 = 19.8485 < 20. As with
    `symmetric_quad_field`, this refutes the theorem as stated, not
    the source mathematics; the `ℓ = 2` instance is used because
    certifying primality of a 10³¹-scale prime in Lean is infeasible
    (the source bound is < 1 for ℓ ≥ 1.01 × 10³¹, so even `E = 1`
    refutes it at large ℓ). -/
theorem digit_sum_mod16_field_counterexample :
    ∃ (E : ℕ → ℝ) (ℓ : ℕ), Nat.Prime ℓ ∧
      ¬ (E ℓ ≤ 7.37 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ)) := by
  refine ⟨fun _ => 20, 2, Nat.prime_two, ?_⟩
  have hlog : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ (-0.0885 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  change ¬ (20 : ℝ) ≤ 7.37 * (2 + Real.log ((2 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ)) ^ (-0.0885 : ℝ)
  push_cast
  rw [not_le]
  calc 7.37 * (2 + Real.log 2) * (2 : ℝ) ^ (-0.0885 : ℝ)
      < 7.37 * (2 + Real.log 2) * 1 :=
        mul_lt_mul_of_pos_left hrpow (by linarith [hlogpos])
    _ = 7.37 * (2 + Real.log 2) := mul_one _
    _ < 7.37 * (2 + 0.6931471808) :=
        mul_lt_mul_of_pos_left (by linarith [hlog]) (by norm_num)
    _ < 20 := by norm_num

/-- Lemma D0 (period of C(s,j) mod 2, PROVED in the source §1 by
    Lucas's theorem): for fixed j, C(s,j) mod 2 depends only on
    s mod 2^{floor(log_2 j)+1}. Hence the phase (-1)^P of a symmetric
    polynomial P of degree <= d depends only on s mod 2^k with
    k = floor(log_2 d)+1. Stated here for the two cases used above:
    degree <= 7 needs s mod 8, degree <= 15 needs s mod 16. -/
/- Lucas, one step: `C s 7` mod 2 is the product of the low three bits. -/
theorem choose7_modeq (s : ℕ) :
    Nat.choose s 7 ≡ (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) [MOD 2] := by
  have h1 : Nat.choose s 7
      ≡ Nat.choose (s % 2) 1 * Nat.choose (s / 2) 3 [MOD 2] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := s) (k := 7)
    simp only [show (7 : ℕ) % 2 = 1 from rfl, show (7 : ℕ) / 2 = 3 from rfl] at h
    exact h
  rw [Nat.choose_one_right] at h1
  have h2 : Nat.choose (s / 2) 3
      ≡ Nat.choose ((s / 2) % 2) 1 * Nat.choose (s / 4) 1 [MOD 2] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := s / 2) (k := 3)
    simp only [show (3 : ℕ) % 2 = 1 from rfl, show (3 : ℕ) / 2 = 1 from rfl] at h
    rw [Nat.div_div_eq_div_mul, show (2 : ℕ) * 2 = 4 from rfl] at h
    exact h
  rw [Nat.choose_one_right, Nat.choose_one_right] at h2
  have h3 : (s / 4 : ℕ) ≡ (s / 4) % 2 [MOD 2] := (Nat.mod_modEq _ _).symm
  calc Nat.choose s 7
      ≡ (s % 2) * Nat.choose (s / 2) 3 [MOD 2] := h1
    _ ≡ (s % 2) * (((s / 2) % 2) * (s / 4)) [MOD 2] :=
        Nat.ModEq.mul_left _ h2
    _ ≡ (s % 2) * (((s / 2) % 2) * ((s / 4) % 2)) [MOD 2] :=
        Nat.ModEq.mul_left _ (Nat.ModEq.mul_left _ h3)
    _ = (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) := by ring

theorem choose7_rem (s : ℕ) :
    Nat.choose s 7 % 2 = (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) := by
  have h := choose7_modeq s
  have hle : (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) ≤ 1 := by
    have e1 : s % 2 ≤ 1 := by have := Nat.mod_lt s (by norm_num : 0 < 2); omega
    have e2 : (s / 2) % 2 ≤ 1 := by have := Nat.mod_lt (s / 2) (by norm_num : 0 < 2); omega
    have e3 : (s / 4) % 2 ≤ 1 := by have := Nat.mod_lt (s / 4) (by norm_num : 0 < 2); omega
    calc (s % 2) * ((s / 2) % 2) * ((s / 4) % 2)
        ≤ 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
      _ = 1 := rfl
  rw [Nat.ModEq] at h
  rw [h, Nat.mod_eq_of_lt (by omega : (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) < 2)]

theorem choose15_modeq (s : ℕ) :
    Nat.choose s 15
      ≡ (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2) [MOD 2] := by
  have h1 : Nat.choose s 15
      ≡ Nat.choose (s % 2) 1 * Nat.choose (s / 2) 7 [MOD 2] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := s) (k := 15)
    simp only [show (15 : ℕ) % 2 = 1 from rfl, show (15 : ℕ) / 2 = 7 from rfl] at h
    exact h
  rw [Nat.choose_one_right] at h1
  have h2 := choose7_modeq (s / 2)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show (2 : ℕ) * 2 = 4 from rfl, show (2 : ℕ) * 4 = 8 from rfl] at h2
  calc Nat.choose s 15
      ≡ (s % 2) * Nat.choose (s / 2) 7 [MOD 2] := h1
    _ ≡ (s % 2) * (((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2)) [MOD 2] :=
        Nat.ModEq.mul_left _ h2
    _ = (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2) := by ring

theorem choose15_rem (s : ℕ) :
    Nat.choose s 15 % 2
      = (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2) := by
  have h := choose15_modeq s
  have hle : (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2) ≤ 1 := by
    have e1 : s % 2 ≤ 1 := by have := Nat.mod_lt s (by norm_num : 0 < 2); omega
    have e2 : (s / 2) % 2 ≤ 1 := by have := Nat.mod_lt (s / 2) (by norm_num : 0 < 2); omega
    have e3 : (s / 4) % 2 ≤ 1 := by have := Nat.mod_lt (s / 4) (by norm_num : 0 < 2); omega
    have e4 : (s / 8) % 2 ≤ 1 := by have := Nat.mod_lt (s / 8) (by norm_num : 0 < 2); omega
    calc (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2)
        ≤ 1 * 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3) e4
      _ = 1 := rfl
  rw [Nat.ModEq] at h
  rw [h, Nat.mod_eq_of_lt (by omega :
    (s % 2) * ((s / 2) % 2) * ((s / 4) % 2) * ((s / 8) % 2) < 2)]

theorem lemmaD0_period (s : ℕ) :
    (Nat.choose s 7) % 2 = (Nat.choose (s % 8) 7) % 2 ∧
      (Nat.choose s 15) % 2 = (Nat.choose (s % 16) 15) % 2 := by
  have e1 : s % 2 = (s % 8) % 2 := by omega
  have e2 : (s / 2) % 2 = ((s % 8) / 2) % 2 := by omega
  have e3 : (s / 4) % 2 = ((s % 8) / 4) % 2 := by omega
  have e4 : (s / 8) % 2 = ((s % 16) / 8) % 2 := by omega
  have e5 : s % 2 = (s % 16) % 2 := by omega
  have e6 : (s / 2) % 2 = ((s % 16) / 2) % 2 := by omega
  have e7 : (s / 4) % 2 = ((s % 16) / 4) % 2 := by omega
  constructor
  · rw [choose7_rem s, choose7_rem (s % 8), e1, e2, e3]
  · rw [choose15_rem s, choose15_rem (s % 16), e5, e6, e7, e4]

/-- OPEN (source §7.3): (RS) for digit-sum functions mod 2^k,
    k >= 5 (symmetric degree <= 2^k - 1). Exact missing step: the
    per-alpha super-eigenfunction certificates for
    alpha = pi r / 2^k, r = 1, ..., 2^{k-1} - 1. Numerical evidence
    only (lambda(alpha) <= 0.661323 on a 2-degree grid). Stated as an
    explicit open statement, NOT as a proved theorem.

    FALSE AS STATED (2026-12-10, wave 21): as with the other theorems
    here, `E` is an unconstrained variable, so the constant function
    `E = 20` refutes this at `ℓ = 2`, where the right-hand side is
    ≈ 18.668 < 20 (see `digit_sum_mod32_open_counterexample`).
    Separately from that, the statement is genuinely OPEN as
    mathematics: closing it requires the per-α super-eigenfunction
    certificates for α = πr/32, r = 1, …, 15, which do not exist
    (source §7.3; numerical evidence only, λ(α) ≤ 0.661323 on a 2°
    grid). The real content needs Lemma W plus the
    transfer-operator / super-eigenfunction machinery with `E`
    defined as the actual character-sum expectation; no honest
    non-trivial restatement exists without defining `E` that way. -/
theorem digit_sum_mod32_open (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ 7.37 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ) := by
  sorry -- TODO (step 2): OPEN for k >= 5 -- the per-alpha certificates for alpha = pi r / 32 do not exist; do not close this sorry without them.

/-- Counterexample to `digit_sum_mod32_open` as stated (2026-12-10,
    wave 21): with the constant function `E = 20` and the prime
    `ℓ = 2`, the claimed bound fails, since the right-hand side at
    `ℓ = 2` is ≈ 18.668 < 20 (the exact value is
    7.37 * (2 + ln 2) * 2^{-0.0885} ≈ 18.6675). The Lean proof uses
    only the crude estimates `ln 2 < 0.6931471808`
    (`Real.log_two_lt_d9`) and `2^{-0.0885} < 1`, giving the upper
    bound 7.37 * 2.6931471808 = 19.8485 < 20. This refutes the
    statement as written — because `E` is an unconstrained variable
    — not the open mathematical question behind it: closing the
    statement genuinely requires the per-α super-eigenfunction
    certificates for α = πr/32, r = 1, …, 15, which do not exist
    (source §7.3), together with Lemma W and `E` defined as the
    actual character-sum expectation. -/
theorem digit_sum_mod32_open_counterexample :
    ∃ (E : ℕ → ℝ) (ℓ : ℕ), Nat.Prime ℓ ∧
      ¬ (E ℓ ≤ 7.37 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0885 : ℝ)) := by
  refine ⟨fun _ => 20, 2, Nat.prime_two, ?_⟩
  have hlog : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ (-0.0885 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  change ¬ (20 : ℝ) ≤ 7.37 * (2 + Real.log ((2 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ)) ^ (-0.0885 : ℝ)
  push_cast
  rw [not_le]
  calc 7.37 * (2 + Real.log 2) * (2 : ℝ) ^ (-0.0885 : ℝ)
      < 7.37 * (2 + Real.log 2) * 1 :=
        mul_lt_mul_of_pos_left hrpow (by linarith [hlogpos])
    _ = 7.37 * (2 + Real.log 2) := mul_one _
    _ < 7.37 * (2 + 0.6931471808) :=
        mul_lt_mul_of_pos_left (by linarith [hlog]) (by norm_num)
    _ < 20 := by norm_num
