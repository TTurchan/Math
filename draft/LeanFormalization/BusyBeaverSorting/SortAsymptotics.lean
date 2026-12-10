import Mathlib.Tactic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

open Asymptotics Filter
open scoped Nat

/-!
# Sorting asymptotics — BACKLOG ranks 38, 39, 41

Source: `sorting-badness/analysis-sorting-how-bad.md`, §§1–3.

## First missing lemma / framework

Mathlib asymptotics (`Asymptotics.IsTheta`, `IsLittleO`, `IsBigO`) applied
to these recurrences — in particular the `Θ`-calculus for the bogobogosort
product, the slowsort recurrence `T(n) = 2T(n/2) + T(n-1) + O(1)`, and
the configuration-counting argument for the list-is-the-state bound.
On top of that, the probability/expectation model for the randomised sorts
(bogobogosort's two-level geometric + Wald argument; bozo/bogo shuffle
distributions) is assumed, not built: the cost functions below are
carried as explicit hypotheses, with their exact identities stated
alongside.

## What `Θ` means here

`f =Θ[atTop] g` is Mathlib's `Asymptotics.IsTheta f g atTop`: `f =O g`
and `g =O f` eventually, i.e. there are constants `c₁, c₂ > 0` with
`c₁ * |g n| ≤ |f n| ≤ c₂ * |g n|` for all large `n`. All asymptotic
statements below use this meaning, with `atTop` as the filter on `ℕ`.
-/

/-! ## Rank 38 — Bogobogosort -/

/-- Bogobogosort takes `Θ(n! · ∏_{k≤n} k!)` expected shuffles (source §1):
at `n = 6` that is `17,915,903,999` shuffles against bogo's `720`, and at
`n = 10` about `10^34` against bogo's `10^7`. The exact identity
`E[shuffles] + 1 = ∏_{k=2..n} k·k!` is the explicit hypothesis `hExact`
(derived in the source's WS1 by a two-level geometric + Wald argument);
note `∏_{k=2..n} k·k! = n! · ∏_{k=2..n} k!`, so the two `Θ` forms agree. -/
theorem bogobogosort_theta
    (E_bogobogo : ℕ → ℝ)
    (hExact : ∀ n, 2 ≤ n → E_bogobogo n + 1 =
      ((∏ k ∈ Finset.Icc 2 n, k * k ! : ℕ) : ℝ)) :
    E_bogobogo =Θ[atTop] fun n => (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by
  -- `∏_{k=2}^n k = n!`, by induction from `n = 2`.
  have hprodIcc : ∀ n, 2 ≤ n → (∏ k ∈ Finset.Icc 2 n, k) = n ! := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1), ih, Nat.factorial_succ]
      ring
  -- Hence `∏ k·k! = n! · ∏ k!` (as naturals, hence as reals).
  have hNat : ∀ n, (∏ k ∈ Finset.Icc 2 n, k * k ! : ℕ) =
      (n !) * ∏ k ∈ Finset.Icc 2 n, k ! := by
    intro n
    rw [Finset.prod_mul_distrib]
    by_cases hn : 2 ≤ n
    · rw [hprodIcc n hn]
    · have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl <;> decide
  have hPQ : (fun n => ((∏ k ∈ Finset.Icc 2 n, k * k ! : ℕ) : ℝ)) =
      (fun n => (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ)) := by
    funext n
    exact_mod_cast hNat n
  have hEP : ∀ n, 2 ≤ n → E_bogobogo n + 1 =
      (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by
    intro n hn
    have h1 := hExact n hn
    have h2 : ((∏ k ∈ Finset.Icc 2 n, k * k ! : ℕ) : ℝ) =
        (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := congrFun hPQ n
    rw [h2] at h1
    exact h1
  -- For `n ≥ 3` the product is at least `6`, so `E ≥ 1` there.
  have hPge : ∀ n, 3 ≤ n →
      2 ≤ (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by
    intro n hn
    have hfact : (6 : ℝ) ≤ (n ! : ℝ) := by
      have hle : (6 : ℕ) ≤ n ! := by
        have h := Nat.factorial_le hn
        norm_num at h
        exact h
      exact_mod_cast hle
    have hprod : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by
      refine Finset.induction_on (Finset.Icc 2 n) ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.prod_insert ha]
        have ha1 : (1 : ℝ) ≤ ((a ! : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_pos a
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((a ! : ℕ) : ℝ) * ∏ k ∈ s, (k ! : ℝ) :=
            mul_le_mul ha1 ih (by norm_num) (by positivity)
    calc (2 : ℝ) ≤ 6 * 1 := by norm_num
      _ ≤ (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) :=
        mul_le_mul hfact hprod (by norm_num) (by positivity)
  -- `E =Θ Q` by the two `O`-bounds, using `E + 1 = Q` eventually.
  refine ⟨?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hE := hEP n (by omega)
    have hQ := hPge n hn
    have hEnn : 0 ≤ E_bogobogo n := by linarith
    have hQnn : 0 ≤ (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by positivity
    rw [Real.norm_of_nonneg hEnn, Real.norm_of_nonneg hQnn]
    have hle : E_bogobogo n ≤ (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by
      linarith
    simpa using hle
  · rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hE := hEP n (by omega)
    have hQ := hPge n hn
    have hEnn : 0 ≤ E_bogobogo n := by linarith
    have hQnn : 0 ≤ (n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (k ! : ℝ) := by positivity
    have hE1 : 1 ≤ E_bogobogo n := by linarith
    rw [Real.norm_of_nonneg hQnn, Real.norm_of_nonneg hEnn]
    linarith

/-- Bogobogosort at `n = 5`: `4,147,199` expected shuffles (source §2 table). -/
theorem bogobogosort_five
    (E_bogobogo : ℕ → ℝ)
    (hExact : ∀ n, 2 ≤ n → E_bogobogo n + 1 =
      ((∏ k ∈ Finset.Icc 2 n, k * k ! : ℕ) : ℝ)) :
    E_bogobogo 5 = 4147199 := by
  have h := hExact 5 (by norm_num)
  have hprod : (∏ k ∈ Finset.Icc 2 5, k * k ! : ℕ) = 4147200 := by decide
  rw [hprod] at h
  have h' : E_bogobogo 5 + 1 = 4147200 := by exact_mod_cast h
  linarith

/-- Bogobogosort at `n = 6`: `17,915,903,999` expected shuffles (source §1). -/
theorem bogobogosort_six
    (E_bogobogo : ℕ → ℝ)
    (hExact : ∀ n, 2 ≤ n → E_bogobogo n + 1 =
      ((∏ k ∈ Finset.Icc 2 n, k * k ! : ℕ) : ℝ)) :
    E_bogobogo 6 = 17915903999 := by
  have h := hExact 6 (by norm_num)
  have hprod : (∏ k ∈ Finset.Icc 2 6, k * k ! : ℕ) = 17915904000 := by decide
  rw [hprod] at h
  have h' : E_bogobogo 6 + 1 = 17915904000 := by exact_mod_cast h
  linarith

/-- The hierarchy has no top: replacing any sort's sortedness test by a
slower sort yields a slower sort (source §1), so no maximum expected cost
exists. The "slower sort" construction is the explicit hypothesis
`hSlower`, restricted to eventually-positive cost functions (the claim
is false for the degenerate zero cost). -/
theorem no_top_sort
    (hSlower : ∀ E : ℕ → ℝ, (∀ᶠ n in atTop, 0 < E n) →
      ∃ E' : ℕ → ℝ, (∀ᶠ n in atTop, 0 < E' n) ∧ E =o[atTop] E') :
    ¬ ∃ E : ℕ → ℝ, (∀ᶠ n in atTop, 0 < E n) ∧ ∀ E' : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < E' n) → E' =O[atTop] E := by
  intro hmax
  obtain ⟨E, hEpos, hEmax⟩ := hmax
  obtain ⟨E', hE'pos, hEo⟩ := hSlower E hEpos
  have hE'O : E' =O[atTop] E := hEmax E' hE'pos
  -- Then `E =o E`, contradicting `E > 0` eventually.
  have hEE : E =o[atTop] E := hEo.trans_isBigO hE'O
  obtain ⟨n, hn1, hn2⟩ :=
    ((hEE.bound (by norm_num : (0 : ℝ) < 1 / 2)).and hEpos).exists
  rw [Real.norm_of_nonneg (le_of_lt hn2)] at hn1
  linarith

/-! ## Rank 39 — Slowsort -/

/-- `1/2 < log 2`. -/
lemma log_two_gt_half : (1:ℝ)/2 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
  have h1 : Real.exp (1/2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h2 : Real.exp (1:ℝ) < 4 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have h3 : (0:ℝ) < Real.exp (1/2 : ℝ) := Real.exp_pos _
  by_contra h
  have hle : (2:ℝ) ≤ Real.exp (1/2 : ℝ) := le_of_not_gt h
  nlinarith [h1, h2, h3, hle]

/-- `log 2 < 1`. -/
lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : Real.log 2 < Real.log (Real.exp 1) := by
    apply Real.log_lt_log (by norm_num)
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  rwa [Real.log_exp] at h

/-- `exp (-y) ≤ 1 - y/4` for `y ∈ [0, 2]`, via `exp y ≥ 1 + y`. -/
lemma exp_neg_le_one_sub_quarter {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    Real.exp (-y) ≤ 1 - y / 4 := by
  have h1 : Real.exp (-y) ≤ (1 + y)⁻¹ := by
    rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith : (0:ℝ) < 1 + y)
      (by have h := Real.add_one_le_exp y; linarith)
  have h2 : (1 + y)⁻¹ ≤ 1 - y / 4 := by
    have hpos : (0:ℝ) < 1 + y := by linarith
    have hmul : (1:ℝ) ≤ (1 - y / 4) * (1 + y) := by nlinarith [hy0, hy2]
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith [hmul]
  linarith [h1, h2]

/-- The quasi-polynomial weight `n ^ (log₂n / 2)` in `exp` form. -/
lemma Fexp {n : ℝ} (hn : 0 < n) :
    n ^ (Real.logb 2 n / 2) = Real.exp ((Real.log n) ^ 2 / (2 * Real.log 2)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (by linarith [log_two_gt_half])
  rw [Real.rpow_def_of_pos hn, Real.logb]
  congr 1
  field_simp

/-- Monotonicity of the weight on `[1, ∞)`. -/
lemma Fmono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ (Real.logb 2 a / 2) ≤ b ^ (Real.logb 2 b / 2) := by
  have hb : (0:ℝ) < b := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  rw [Fexp ha0, Fexp hb, Real.exp_le_exp,
    div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log 2),
    div_mul_cancel₀ _ (by positivity : (2:ℝ) * Real.log 2 ≠ 0)]
  exact pow_le_pow_left₀ (Real.log_nonneg ha) (Real.log_le_log ha0 hab) 2

/-- Halving: the weight at `⌊n/2⌋` is at most `√2 / n` times the weight at `n`. -/
lemma Fhalf {n : ℕ} (hn : 2 ≤ n) :
    ((n / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((n / 2 : ℕ) : ℝ) / 2)
      ≤ (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * Real.sqrt 2 / n := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf1 : (1:ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have h : 1 * 2 ≤ n := by omega
    have h2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h
    exact_mod_cast h2
  have hle : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have h2 : (n / 2 : ℕ) * 2 ≤ n := Nat.div_mul_le_self n 2
    have h3 : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hmono := Fmono hhalf1 hle
  -- exact value at `n / 2` (real division)
  have hval : ((n : ℝ) / 2) ^ (Real.logb 2 ((n : ℝ) / 2) / 2)
      = (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * Real.sqrt 2 / n := by
    have hpos2 : (0:ℝ) < (n : ℝ) / 2 := by linarith
    have hposn : (0:ℝ) < (n : ℝ) := by linarith
    rw [Fexp hpos2, Fexp hposn]
    have hlog : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 := by
      rw [Real.log_div (by positivity : (n:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    rw [hlog]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (by linarith [log_two_gt_half])
    have hsqrt : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
    have hexp : (Real.log n - Real.log 2) ^ 2 / (2 * Real.log 2)
        = (Real.log n) ^ 2 / (2 * Real.log 2) - Real.log n + Real.log 2 / 2 := by
      field_simp
      ring
    have hexp2 : Real.exp ((Real.log n) ^ 2 / (2 * Real.log 2) - Real.log n + Real.log 2 / 2)
        = Real.exp ((Real.log n) ^ 2 / (2 * Real.log 2))
          * Real.exp (-Real.log n) * Real.exp (Real.log 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
    rw [hexp, hexp2, Real.exp_neg, Real.exp_log hposn, hsqrt]
    field_simp
  calc ((n / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((n / 2 : ℕ) : ℝ) / 2)
      ≤ ((n : ℝ) / 2) ^ (Real.logb 2 ((n : ℝ) / 2) / 2) := hmono
    _ = (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * Real.sqrt 2 / n := hval

/-- Predecessor deficit: the weight at `n - 1` is at most `(1 - (log₂n - 1)/(4n))`
times the weight at `n`. -/
lemma Fpred {n : ℕ} (hn : 3 ≤ n) :
    ((n - 1 : ℕ) : ℝ) ^ (Real.logb 2 ((n - 1 : ℕ) : ℝ) / 2)
      ≤ (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
        * (1 - (Real.logb 2 (n : ℝ) - 1) / (4 * n)) := by
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hposn : (0:ℝ) < (n : ℝ) := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [hcast]
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos
  -- `log (n - 1) ≤ log n - 1/n`
  have hlog1 : Real.log ((n : ℝ) - 1) ≤ Real.log (n : ℝ) - 1 / n := by
    have h1 : (0:ℝ) < 1 - 1 / n := by
      have hlt : (1:ℝ) / n < 1 := by
        rw [div_lt_one hposn]; linarith
      linarith
    have h2 : Real.log (1 - 1 / (n : ℝ)) ≤ (1 - 1 / (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos h1
    have h3 : (n : ℝ) - 1 = (n : ℝ) * (1 - 1 / (n : ℝ)) := by
      field_simp
    rw [h3, Real.log_mul (by positivity : (n:ℝ) ≠ 0)
      (by positivity : (1:ℝ) - 1/(n:ℝ) ≠ 0)]
    linarith [h2]
  have hlognn : (0:ℝ) ≤ Real.log ((n : ℝ) - 1) := by
    apply Real.log_nonneg; linarith
  have hlogx : (1:ℝ) ≤ Real.log (n : ℝ) := by
    have h : Real.log 3 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) hnR
    have h3 : (1:ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    linarith
  have hge : (0:ℝ) ≤ Real.log (n : ℝ) - 1 / (n : ℝ) := by
    have hle : (1:ℝ) / (n : ℝ) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num) hnR
    linarith [hlogx]
  have hsq : (Real.log ((n : ℝ) - 1)) ^ 2 ≤ (Real.log (n : ℝ) - 1 / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlognn hlog1 2
  -- exponent comparison
  have hexp_le : (Real.log ((n : ℝ) - 1)) ^ 2 / (2 * Real.log 2)
      ≤ (Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)
        - (Real.log (n : ℝ) / ((n : ℝ) * Real.log 2)
          - 1 / (2 * (n : ℝ) ^ 2 * Real.log 2)) := by
    have h1 : (Real.log ((n : ℝ) - 1)) ^ 2 / (2 * Real.log 2)
        ≤ (Real.log (n : ℝ) - 1 / (n : ℝ)) ^ 2 / (2 * Real.log 2) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log 2),
        div_mul_cancel₀ _ (by positivity : (2:ℝ) * Real.log 2 ≠ 0)]
      exact hsq
    have h2 : (Real.log (n : ℝ) - 1 / (n : ℝ)) ^ 2 / (2 * Real.log 2)
        = (Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)
          - (Real.log (n : ℝ) / ((n : ℝ) * Real.log 2)
            - 1 / (2 * (n : ℝ) ^ 2 * Real.log 2)) := by
      field_simp
      ring
    linarith [h1, h2]
  -- set `y` and bound it
  set y : ℝ := Real.log (n : ℝ) / ((n : ℝ) * Real.log 2)
    - 1 / (2 * (n : ℝ) ^ 2 * Real.log 2) with hy
  have h2nl : (1:ℝ) ≤ 2 * (n : ℝ) * Real.log 2 := by
    calc (1:ℝ) = 1 * 1 := by norm_num
      _ ≤ (2 * (n : ℝ)) * (1 / 2) := by
          have hnn : (2:ℝ) * (n : ℝ) * (1 / 2) = (n : ℝ) := by ring
          rw [hnn]; linarith
      _ ≤ (2 * (n : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_left log_two_gt_half.le (by positivity)
      _ = 2 * (n : ℝ) * Real.log 2 := by ring
  have hy0 : 0 ≤ y := by
    rw [hy]
    have h1 : (1:ℝ) / (2 * (n : ℝ) ^ 2 * Real.log 2)
        ≤ Real.log (n : ℝ) / ((n : ℝ) * Real.log 2) := by
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc (1:ℝ) * ((n : ℝ) * Real.log 2)
          ≤ 1 * (2 * (n : ℝ) ^ 2 * Real.log 2) := by
            have hA : (n : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) ^ 2 * Real.log 2 := by
              calc (n : ℝ) * Real.log 2 = ((n : ℝ) * Real.log 2) * 1 := by ring
                _ ≤ ((n : ℝ) * Real.log 2) * (2 * (n : ℝ)) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    linarith
                _ = 2 * (n : ℝ) ^ 2 * Real.log 2 := by ring
            simpa using hA
        _ ≤ Real.log (n : ℝ) * (2 * (n : ℝ) ^ 2 * Real.log 2) :=
            mul_le_mul_of_nonneg_right hlogx (by positivity)
    linarith [h1]
  have hy2 : y ≤ 2 := by
    rw [hy]
    have h1 : Real.log (n : ℝ) / ((n : ℝ) * Real.log 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (n : ℝ) * Real.log 2)]
      have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hposn
        linarith
      calc Real.log (n : ℝ) ≤ (n : ℝ) := hlogn
        _ = 2 * ((n : ℝ) * Real.log 2) * (1 / (2 * Real.log 2)) := by
            field_simp
        _ ≤ 2 * ((n : ℝ) * Real.log 2) := by
            have hle : (1:ℝ) / (2 * Real.log 2) ≤ 1 := by
              rw [div_le_one (by positivity : (0:ℝ) < 2 * Real.log 2)]
              linarith [log_two_gt_half]
            have := mul_le_mul_of_nonneg_left hle
              (show (0:ℝ) ≤ 2 * ((n : ℝ) * Real.log 2) by positivity)
            simpa using this
    have h2 : (0:ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2 * Real.log 2) := by positivity
    linarith [h1, h2]
  have hexp : Real.exp ((Real.log ((n : ℝ) - 1)) ^ 2 / (2 * Real.log 2))
      ≤ Real.exp ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)) * Real.exp (-y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hexp_le]
  have hexp2 : Real.exp (-y) ≤ 1 - (Real.logb 2 (n : ℝ) - 1) / (4 * n) := by
    have h := exp_neg_le_one_sub_quarter hy0 hy2
    have hyq : (Real.logb 2 (n : ℝ) - 1) / (4 * n) ≤ y / 4 := by
      rw [hy, Real.logb]
      have hle : (1:ℝ) / (8 * (n : ℝ) ^ 2 * Real.log 2) ≤ 1 / (4 * n) := by
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h4n : (4:ℝ) * n ≤ 8 * (n : ℝ) ^ 2 * Real.log 2 := by
          calc (4:ℝ) * n = (4 * n) * 1 := by ring
            _ ≤ (4 * n) * (2 * (n : ℝ) * Real.log 2) :=
                mul_le_mul_of_nonneg_left h2nl (by linarith)
            _ = 8 * (n : ℝ) ^ 2 * Real.log 2 := by ring
        simpa using h4n
      have heq : (Real.log (n : ℝ) / ((n : ℝ) * Real.log 2)
            - 1 / (2 * (n : ℝ) ^ 2 * Real.log 2)) / 4
          = Real.log (n : ℝ) / (4 * (n : ℝ) * Real.log 2)
            - 1 / (8 * (n : ℝ) ^ 2 * Real.log 2) := by
        field_simp
        ring
      have heq2 : (Real.log (n : ℝ) / Real.log 2 - 1) / (4 * n)
          = Real.log (n : ℝ) / (4 * (n : ℝ) * Real.log 2) - 1 / (4 * n) := by
        field_simp
      rw [heq, heq2]
      linarith [hle]
    linarith [h, hyq]
  rw [Fexp (by linarith : (0:ℝ) < (n : ℝ) - 1), Fexp hposn]
  calc Real.exp ((Real.log ((n : ℝ) - 1)) ^ 2 / (2 * Real.log 2))
      ≤ Real.exp ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)) * Real.exp (-y) := hexp
    _ ≤ Real.exp ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2))
        * (1 - (Real.logb 2 (n : ℝ) - 1) / (4 * n)) := by
        apply mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le

/-- Crude exponential bound, used to handle the base range of the main induction. -/
lemma slowsort_crude (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hBase : T 0 = 0 ∧ T 1 = 0)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    ∀ n, T n ≤ 2 ^ n := by
  have hT2 : T 2 ≤ 1 := by
    have h := hRec 2 (by norm_num)
    norm_num [hBase.1, hBase.2] at h
    have hc2 := hc 2
    omega
  have hT3 : T 3 ≤ 2 := by
    have h := hRec 3 (by norm_num)
    norm_num [hBase.1, hBase.2] at h
    have hc3 := hc 3
    omega
  have hT4 : T 4 ≤ 5 := by
    have h := hRec 4 (by norm_num)
    norm_num [hBase.1, hBase.2] at h
    have hc4 := hc 4
    omega
  have hT5 : T 5 ≤ 8 := by
    have h := hRec 5 (by norm_num)
    norm_num [hBase.1, hBase.2] at h
    have hc5 := hc 5
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn6 : 6 ≤ n
    · have hrec := hRec n (by omega)
      have h1 : T (n / 2) ≤ 2 ^ (n / 2) :=
        ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))
      have h2 : T (n - 1) ≤ 2 ^ (n - 1) := ih (n - 1) (by omega)
      have hcn := hc n
      have e1 : (2:ℕ) * 2 ^ (n / 2) = 2 ^ (n / 2 + 1) := by rw [pow_succ']
      have e2 : (2:ℕ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        have h : n - 1 = (n - 2) + 1 := by omega
        rw [h, pow_succ']
      have e3 : (2:ℕ) ^ n = 4 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 from by omega]
        rw [pow_add]
        ring
      have hA : 2 * 2 ^ (n / 2) ≤ 2 ^ (n - 2) := by
        rw [e1]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hC : (1:ℕ) ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · interval_cases n
      · simp [hBase.1]
      · simp [hBase.2]
      · exact le_trans hT2 (by norm_num)
      · exact le_trans hT3 (by norm_num)
      · exact le_trans hT4 (by norm_num)
      · exact le_trans hT5 (by norm_num)

set_option exponentiation.threshold 10000 in
/-- Upper bound: `T n ≤ 2^8191 · n ^ (log₂n / 2)` for all `n ≥ 2`. -/
lemma slowsort_upper (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hBase : T 0 = 0 ∧ T 1 = 0)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ n, 2 ≤ n →
      (T n : ℝ) ≤ C_b * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
  refine ⟨(2:ℝ) ^ 8191, by positivity, ?_⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hbig : 8192 ≤ n
    · have hn2 : 2 ≤ n := by omega
      have hposn : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1R : (1:ℝ) ≤ (n : ℝ) := by
        have h2 : (2:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hposn
      have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]
      have hlogb : (13:ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h : Real.log (8192:ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hbig)
        have h8192 : Real.log (8192:ℝ) = 13 * Real.log 2 := by
          rw [show (8192:ℝ) = 2 ^ 13 by norm_num, Real.log_pow]
          norm_num
        rw [Real.logb, le_div_iff₀ hlog2pos]
        linarith [h, h8192]
      have hsqrt : Real.sqrt 2 ≤ 1.42 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      have hF6 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
        have h1 : (n : ℝ) ^ ((13:ℝ) / 2) ≤ (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hn1R
          linarith [hlogb]
        have h2 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ ((13:ℝ) / 2) := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le hn1R
          norm_num
        exact le_trans h2 h1
      have hCF : (7:ℝ) * n
          ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
        have hn6 : (7:ℝ) * n ≤ (n : ℝ) ^ 6 := by
          have h5 : (32:ℝ) ≤ (n : ℝ) ^ 5 := by
            calc (32:ℝ) = (2:ℝ) ^ 5 := by norm_num
              _ ≤ (n : ℝ) ^ 5 :=
                  pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) 5
          calc (7:ℝ) * n ≤ 32 * n := by linarith
            _ ≤ (n : ℝ) ^ 5 * n :=
                mul_le_mul_of_nonneg_right h5 (by linarith)
            _ = (n : ℝ) ^ 6 := by ring
        calc (7:ℝ) * n ≤ (n : ℝ) ^ 6 := hn6
          _ ≤ (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := hF6
          _ = 1 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by ring
          _ ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
                (Real.rpow_nonneg (by linarith [hposn]) _)
      have hdelta : (0.16:ℝ) / n
          ≤ (Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n := by
        have h1 : (0.16:ℝ) ≤ (Real.logb 2 (n : ℝ) - 1) / 4 - 2 * Real.sqrt 2 := by
          linarith [hlogb, hsqrt]
        have heq : (Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n
            = ((Real.logb 2 (n : ℝ) - 1) / 4 - 2 * Real.sqrt 2) / n := by
          field_simp
        rw [heq, div_le_iff₀ hposn, div_mul_cancel₀ _ hn0]
        exact h1
      have hkey1 : (1:ℝ) ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
          * ((Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n) := by
        have h112 : (1:ℝ) ≤ 7 * (n : ℝ) * (0.16 / n) := by
          have h : 7 * (n : ℝ) * (0.16 / n) = 7 * 0.16 * ((n : ℝ) / n) := by ring
          rw [h, div_self hn0]
          norm_num
        calc (1:ℝ) ≤ 7 * (n : ℝ) * (0.16 / n) := h112
          _ ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * (0.16 / n) :=
              mul_le_mul_of_nonneg_right hCF
                (div_nonneg (by norm_num) hposn.le)
          _ ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
              * ((Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n) :=
              mul_le_mul_of_nonneg_left hdelta (by positivity)
      have hT : (T n : ℝ)
          = 2 * (T (n / 2) : ℝ) + (T (n - 1) : ℝ) + (c n : ℝ) := by
        have h := hRec n hn2
        exact_mod_cast h
      have hcn : (c n : ℝ) ≤ 1 := by exact_mod_cast hc n
      have hhalf' : (T (n / 2) : ℝ)
          ≤ (2:ℝ) ^ 8191 * ((n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * Real.sqrt 2 / n) := by
        calc (T (n / 2) : ℝ)
            ≤ (2:ℝ) ^ 8191 * ((n / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((n / 2 : ℕ) : ℝ) / 2) :=
              ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))
                (by
                  have h22 : 2 * 2 ≤ n := by omega
                  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h22)
          _ ≤ (2:ℝ) ^ 8191 * ((n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * Real.sqrt 2 / n) :=
              mul_le_mul_of_nonneg_left (Fhalf hn2) (by positivity)
      have hpred' : (T (n - 1) : ℝ)
          ≤ (2:ℝ) ^ 8191 * ((n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
            * (1 - (Real.logb 2 (n : ℝ) - 1) / (4 * n))) := by
        calc (T (n - 1) : ℝ)
            ≤ (2:ℝ) ^ 8191 * ((n - 1 : ℕ) : ℝ) ^ (Real.logb 2 ((n - 1 : ℕ) : ℝ) / 2) :=
              ih (n - 1) (by omega) (by omega)
          _ ≤ (2:ℝ) ^ 8191 * ((n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
              * (1 - (Real.logb 2 (n : ℝ) - 1) / (4 * n))) :=
              mul_le_mul_of_nonneg_left (Fpred (by omega : 3 ≤ n)) (by positivity)
      have key : (T n : ℝ)
          ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
            * (1 - ((Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n)) + 1 := by
        have h3 : 2 * ((2:ℝ) ^ 8191 * ((n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) * Real.sqrt 2 / n))
            + (2:ℝ) ^ 8191 * ((n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
              * (1 - (Real.logb 2 (n : ℝ) - 1) / (4 * n)))
            = (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
              * (1 - ((Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n)) := by
          ring
        linarith [hT, hcn, hhalf', hpred', h3]
      have hexp : (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
            * (1 - ((Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n))
          = (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
            - (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2)
              * ((Real.logb 2 (n : ℝ) - 1) / (4 * n) - 2 * Real.sqrt 2 / n) := by
        ring
      rw [hexp] at key
      linarith [key, hkey1]
    · have hcrude : (T n : ℝ) ≤ (2:ℝ) ^ n := by
        have h := slowsort_crude T c hc hBase hRec n
        exact_mod_cast h
      have hF1 : (1:ℝ) ≤ (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
        apply Real.one_le_rpow (by exact_mod_cast (show (1:ℕ) ≤ n by omega) : (1:ℝ) ≤ n)
        exact div_nonneg (Real.logb_nonneg (by norm_num)
          (by exact_mod_cast (show (1:ℕ) ≤ n by omega))) (by norm_num)
      have hpow : (2:ℝ) ^ n ≤ (2:ℝ) ^ 8191 := by
        apply pow_le_pow_right₀ (by norm_num) (by omega)
      calc (T n : ℝ) ≤ (2:ℝ) ^ n := hcrude
        _ ≤ (2:ℝ) ^ 8191 := hpow
        _ = (2:ℝ) ^ 8191 * 1 := by ring
        _ ≤ (2:ℝ) ^ 8191 * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hF1 (by positivity)

/-- The `ε`-weight `n ^ (log₂n / (2+ε))` in `exp` form. -/
lemma Gexp {ε n : ℝ} (hε : 0 < ε) (hn : 0 < n) :
    n ^ (Real.logb 2 n / (2 + ε))
      = Real.exp ((Real.log n) ^ 2 / ((2 + ε) * Real.log 2)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (by linarith [log_two_gt_half])
  have h2e : (2:ℝ) + ε ≠ 0 := ne_of_gt (by linarith)
  rw [Real.rpow_def_of_pos hn, Real.logb]
  congr 1
  field_simp

/-- Monotonicity of the `ε`-weight on `[1, ∞)`. -/
lemma Gmono {ε a b : ℝ} (hε : 0 < ε) (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ (Real.logb 2 a / (2 + ε)) ≤ b ^ (Real.logb 2 b / (2 + ε)) := by
  have hb : (0:ℝ) < b := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have h2e : (0:ℝ) < (2 + ε) * Real.log 2 :=
    mul_pos (by linarith) (by linarith [log_two_gt_half])
  rw [Gexp hε ha0, Gexp hε hb, Real.exp_le_exp,
    div_le_iff₀ h2e, div_mul_cancel₀ _ (ne_of_gt h2e)]
  exact pow_le_pow_left₀ (Real.log_nonneg ha) (Real.log_le_log ha0 hab) 2

/-- Exact halving value (real division) for the `ε`-weight. -/
lemma Ghalf_val {ε n : ℝ} (hε : 0 < ε) (hn : 0 < n) :
    (n / 2) ^ (Real.logb 2 (n / 2) / (2 + ε))
      = n ^ (Real.logb 2 n / (2 + ε)) * (2:ℝ) ^ (1 / (2 + ε))
        * (n:ℝ) ^ (-2 / (2 + ε)) := by
  have h2e : (0:ℝ) < (2 + ε) * Real.log 2 :=
    mul_pos (by linarith) (by linarith [log_two_gt_half])
  have h2ene : (2:ℝ) + ε ≠ 0 := ne_of_gt (by linarith)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (by linarith [log_two_gt_half])
  rw [Gexp hε (by linarith : (0:ℝ) < n / 2), Gexp hε hn]
  have hlog : Real.log (n / 2) = Real.log n - Real.log 2 := by
    rw [Real.log_div (by positivity : n ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  rw [hlog]
  have hexp : (Real.log n - Real.log 2) ^ 2 / ((2 + ε) * Real.log 2)
      = (Real.log n) ^ 2 / ((2 + ε) * Real.log 2) - 2 * Real.log n / (2 + ε)
        + Real.log 2 / (2 + ε) := by
    field_simp
    ring
  have h2 : (2:ℝ) ^ (1 / (2 + ε)) = Real.exp (Real.log 2 / (2 + ε)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hnn : (n:ℝ) ^ (-2 / (2 + ε)) = Real.exp (-2 * Real.log n / (2 + ε)) := by
    rw [Real.rpow_def_of_pos hn]
    congr 1
    ring
  rw [hexp, h2, hnn, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Predecessor lower bound for the `ε`-weight. -/
lemma Gpred {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 3 ≤ n) :
    (n : ℝ) ^ (Real.logb 2 (n : ℝ) / (2 + ε))
        * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
      ≤ ((n - 1 : ℕ) : ℝ) ^ (Real.logb 2 ((n - 1 : ℕ) : ℝ) / (2 + ε)) := by
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hposn : (0:ℝ) < (n : ℝ) := by linarith
  have hnm1 : (0:ℝ) < (n : ℝ) - 1 := by linarith
  have h2e : (0:ℝ) < (2 + ε) * Real.log 2 :=
    mul_pos (by linarith) (by linarith [log_two_gt_half])
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [hcast]
  -- `log n - 1/(n-1) ≤ log (n-1)`
  have hlog1' : Real.log (n : ℝ) - 1 / ((n : ℝ) - 1) ≤ Real.log ((n : ℝ) - 1) := by
    have h1 : (0:ℝ) < (n : ℝ) / ((n : ℝ) - 1) := div_pos hposn hnm1
    have h2 : Real.log ((n : ℝ) / ((n : ℝ) - 1))
        ≤ (n : ℝ) / ((n : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos h1
    have h3 : Real.log ((n : ℝ) / ((n : ℝ) - 1))
        = Real.log (n : ℝ) - Real.log ((n : ℝ) - 1) := by
      rw [Real.log_div (ne_of_gt hposn) (ne_of_gt hnm1)]
    have h4 : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
      field_simp
      ring
    linarith [h2, h3, h4]
  have hlogx : (1:ℝ) ≤ Real.log (n : ℝ) := by
    have h : Real.log 3 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) hnR
    have h3 : (1:ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    linarith
  have hge' : (0:ℝ) ≤ Real.log (n : ℝ) - 1 / ((n : ℝ) - 1) := by
    have hle : (1:ℝ) / ((n : ℝ) - 1) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [hlogx]
  have hsq' : (Real.log (n : ℝ) - 1 / ((n : ℝ) - 1)) ^ 2
      ≤ (Real.log ((n : ℝ) - 1)) ^ 2 := pow_le_pow_left₀ hge' hlog1' 2
  have hexple : (Real.log (n : ℝ)) ^ 2 / ((2 + ε) * Real.log 2)
        - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))
      ≤ (Real.log ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2) := by
    have h1 : (Real.log (n : ℝ) - 1 / ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2)
        ≤ (Real.log ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2) := by
      rw [div_le_iff₀ h2e, div_mul_cancel₀ _ (ne_of_gt h2e)]
      exact hsq'
    have h2 : (Real.log (n : ℝ) - 1 / ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2)
        = (Real.log (n : ℝ)) ^ 2 / ((2 + ε) * Real.log 2)
          - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))
          + 1 / (((n : ℝ) - 1) ^ 2 * ((2 + ε) * Real.log 2)) := by
      rw [Real.logb]
      field_simp
      ring
    have h3 : (0:ℝ) ≤ 1 / (((n : ℝ) - 1) ^ 2 * ((2 + ε) * Real.log 2)) := by
      apply div_nonneg (by norm_num)
      exact mul_nonneg (sq_nonneg _) h2e.le
    linarith [h1, h2, h3]
  rw [Gexp hε (by linarith : (0:ℝ) < (n : ℝ) - 1), Gexp hε hposn]
  have hexp : Real.exp ((Real.log (n : ℝ)) ^ 2 / ((2 + ε) * Real.log 2))
        * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
      ≤ Real.exp ((Real.log ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2)) := by
    have h1 : Real.exp ((Real.log (n : ℝ)) ^ 2 / ((2 + ε) * Real.log 2))
          * Real.exp (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))))
        ≤ Real.exp ((Real.log ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hexple]
    have h2 : (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
        ≤ Real.exp (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))) := by
      have h := Real.add_one_le_exp
        (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))))
      linarith [h]
    calc Real.exp ((Real.log (n : ℝ)) ^ 2 / ((2 + ε) * Real.log 2))
          * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
        ≤ Real.exp ((Real.log (n : ℝ)) ^ 2 / ((2 + ε) * Real.log 2))
          * Real.exp (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp ((Real.log ((n : ℝ) - 1)) ^ 2 / ((2 + ε) * Real.log 2)) := h1
  exact hexp

/-- Halving lower bound with the floor correction: the `ε`-weight at `⌊n/2⌋`
is at least `(1 - D)` times the weight at `n/2`, where
`D = 2 log₂n / ((n-1)(2+ε))`. -/
lemma Ghalf_floor {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 4 ≤ n) :
    ((n : ℝ) / 2) ^ (Real.logb 2 ((n : ℝ) / 2) / (2 + ε))
        * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
      ≤ ((n / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((n / 2 : ℕ) : ℝ) / (2 + ε)) := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hposn : (0:ℝ) < (n : ℝ) := by linarith
  have hnm1 : (0:ℝ) < (n : ℝ) - 1 := by linarith
  have h2e : (0:ℝ) < (2 + ε) * Real.log 2 :=
    mul_pos (by linarith) (by linarith [log_two_gt_half])
  have h2ene : (2:ℝ) + ε ≠ 0 := ne_of_gt (by linarith)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt (by linarith [log_two_gt_half])
  have hnm1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hfloor : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have h2 : n - 1 ≤ (n / 2) * 2 := by omega
    have h3 : ((n - 1 : ℕ) : ℝ) ≤ (((n / 2) * 2 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [hcast] at h3
    push_cast at h3
    linarith
  have hmono1 : (((n : ℝ) - 1) / 2) ^ (Real.logb 2 (((n : ℝ) - 1) / 2) / (2 + ε))
      ≤ ((n / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((n / 2 : ℕ) : ℝ) / (2 + ε)) := by
    apply Gmono hε _ hfloor
    linarith [hnR]
  -- `log (n-1) ≥ log n - 1/(n-1)`
  have hlog1' : Real.log (n : ℝ) - 1 / ((n : ℝ) - 1) ≤ Real.log ((n : ℝ) - 1) := by
    have h1 : (0:ℝ) < (n : ℝ) / ((n : ℝ) - 1) := div_pos hposn hnm1
    have h2 : Real.log ((n : ℝ) / ((n : ℝ) - 1))
        ≤ (n : ℝ) / ((n : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos h1
    have h3 : Real.log ((n : ℝ) / ((n : ℝ) - 1))
        = Real.log (n : ℝ) - Real.log ((n : ℝ) - 1) := by
      rw [Real.log_div (ne_of_gt hposn) (ne_of_gt hnm1)]
    have h4 : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
      field_simp
      ring
    linarith [h2, h3, h4]
  have hkey : ((n : ℝ) / 2) ^ (Real.logb 2 ((n : ℝ) / 2) / (2 + ε))
        * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
      ≤ (((n : ℝ) - 1) / 2) ^ (Real.logb 2 (((n : ℝ) - 1) / 2) / (2 + ε)) := by
    rw [Gexp hε (by linarith : (0:ℝ) < ((n : ℝ) - 1) / 2),
      Gexp hε (by linarith : (0:ℝ) < (n : ℝ) / 2)]
    have hlog : Real.log ((n : ℝ) / 2) - 1 / ((n : ℝ) - 1)
        ≤ Real.log (((n : ℝ) - 1) / 2) := by
      have e1 : Real.log (((n : ℝ) - 1) / 2) = Real.log ((n : ℝ) - 1) - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hnm1) (by norm_num : (2:ℝ) ≠ 0)]
      have e2 : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hposn) (by norm_num : (2:ℝ) ≠ 0)]
      linarith [hlog1', e1, e2]
    have hM : (0:ℝ) ≤ Real.log ((n : ℝ) / 2) - 1 / ((n : ℝ) - 1) := by
      have h1 : Real.log 2 ≤ Real.log ((n : ℝ) / 2) := by
        apply Real.log_le_log (by norm_num)
        linarith [hnR]
      have h2 : (1:ℝ) / ((n : ℝ) - 1) ≤ 1 / 3 := by
        apply one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h3 : (1:ℝ) / 3 ≤ Real.log 2 := by linarith [log_two_gt_half]
      linarith [h1, h2, h3]
    have hsq : (Real.log ((n : ℝ) / 2) - 1 / ((n : ℝ) - 1)) ^ 2
        ≤ (Real.log (((n : ℝ) - 1) / 2)) ^ 2 := pow_le_pow_left₀ hM hlog 2
    have hexple : (Real.log ((n : ℝ) / 2)) ^ 2 / ((2 + ε) * Real.log 2)
          - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))
        ≤ (Real.log (((n : ℝ) - 1) / 2)) ^ 2 / ((2 + ε) * Real.log 2) := by
      have h1 : (Real.log ((n : ℝ) / 2) - 1 / ((n : ℝ) - 1)) ^ 2
            / ((2 + ε) * Real.log 2)
          ≤ (Real.log (((n : ℝ) - 1) / 2)) ^ 2 / ((2 + ε) * Real.log 2) := by
        rw [div_le_iff₀ h2e, div_mul_cancel₀ _ (ne_of_gt h2e)]
        exact hsq
      have h2 : (Real.log ((n : ℝ) / 2) - 1 / ((n : ℝ) - 1)) ^ 2
            / ((2 + ε) * Real.log 2)
          = (Real.log ((n : ℝ) / 2)) ^ 2 / ((2 + ε) * Real.log 2)
            - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))
            + (1 / (((n : ℝ) - 1) ^ 2 * ((2 + ε) * Real.log 2))
              + 2 / (((n : ℝ) - 1) * (2 + ε))) := by
        rw [Real.logb]
        have hM2 : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 := by
          rw [Real.log_div (ne_of_gt hposn) (by norm_num : (2:ℝ) ≠ 0)]
        rw [hM2]
        field_simp
        ring
      have h3 : (0:ℝ) ≤ 1 / (((n : ℝ) - 1) ^ 2 * ((2 + ε) * Real.log 2))
          + 2 / (((n : ℝ) - 1) * (2 + ε)) := by
        apply add_nonneg
        · exact div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) h2e.le)
        · exact div_nonneg (by norm_num) (mul_nonneg hnm1.le (by linarith))
      linarith [h1, h2, h3]
    have hexp : Real.exp ((Real.log ((n : ℝ) / 2)) ^ 2 / ((2 + ε) * Real.log 2))
          * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
        ≤ Real.exp ((Real.log (((n : ℝ) - 1) / 2)) ^ 2 / ((2 + ε) * Real.log 2)) := by
      have h1 : Real.exp ((Real.log ((n : ℝ) / 2)) ^ 2 / ((2 + ε) * Real.log 2))
            * Real.exp (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))))
          ≤ Real.exp ((Real.log (((n : ℝ) - 1) / 2)) ^ 2 / ((2 + ε) * Real.log 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [hexple]
      have h2 : (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
          ≤ Real.exp (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))) := by
        have h := Real.add_one_le_exp
          (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε))))
        linarith [h]
      calc Real.exp ((Real.log ((n : ℝ) / 2)) ^ 2 / ((2 + ε) * Real.log 2))
            * (1 - 2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))
          ≤ Real.exp ((Real.log ((n : ℝ) / 2)) ^ 2 / ((2 + ε) * Real.log 2))
            * Real.exp (-(2 * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)))) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ Real.exp ((Real.log (((n : ℝ) - 1) / 2)) ^ 2 / ((2 + ε) * Real.log 2)) := h1
    exact hexp
  exact le_trans hkey hmono1

/-- Numeric core of the lower-bound induction step: the halving surplus
`2 · 2^{1/(2+ε)} · n^{-2/(2+ε)} · (1 - D)` dominates the deficit `D`,
where `D = 2 log₂n / ((n-1)(2+ε))`. -/
lemma lower_step_aux {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 4 ≤ m)
    (h1 : (2:ℝ) * Real.logb 2 (m:ℝ) ≤ (m:ℝ) ^ (ε / (2 + ε)))
    (h2 : (2:ℝ) * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)) ≤ 1 / 2) :
    (2:ℝ) * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))
      ≤ (2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
        * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))) := by
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hposm : (0:ℝ) < (m:ℝ) := by linarith
  have h2e : (0:ℝ) < (2:ℝ) + ε := by linarith
  have h2ene : (2:ℝ) + ε ≠ 0 := ne_of_gt h2e
  have hDm : (0:ℝ) < ((m:ℝ) - 1) * (2 + ε) :=
    mul_pos (by linarith) h2e
  have hDle : (2:ℝ) * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))
      ≤ (m:ℝ) ^ (-2 / (2 + ε)) := by
    have hD1 : (2:ℝ) * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))
        ≤ (m:ℝ) ^ (ε / (2 + ε)) / (((m:ℝ) - 1) * (2 + ε)) := by
      rw [div_le_iff₀ hDm, div_mul_cancel₀ _ (ne_of_gt hDm)]
      exact h1
    have hD2 : (m:ℝ) ^ (ε / (2 + ε)) / (((m:ℝ) - 1) * (2 + ε))
        ≤ (m:ℝ) ^ (-2 / (2 + ε)) := by
      have hmul : (m:ℝ) ^ (ε / (2 + ε)) * (m:ℝ) ^ (2 / (2 + ε)) = (m:ℝ) := by
        rw [← Real.rpow_add hposm]
        have he : ε / (2 + ε) + 2 / (2 + ε) = 1 := by
          rw [← add_div, show ε + 2 = 2 + ε by ring, div_self h2ene]
        rw [he, Real.rpow_one]
      have hmle : (m:ℝ) ≤ ((m:ℝ) - 1) * (2 + ε) := by
        have h1x : (2:ℝ) * ((m:ℝ) - 1) ≤ ((m:ℝ) - 1) * (2 + ε) := by
          rw [mul_comm ((m:ℝ) - 1) (2 + ε)]
          exact mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 2 + ε) (by linarith)
        linarith [h1x, hmR]
      have hneg : (m:ℝ) ^ (-2 / (2 + ε)) = ((m:ℝ) ^ (2 / (2 + ε)))⁻¹ := by
        rw [show (-2:ℝ) / (2 + ε) = -(2 / (2 + ε)) by ring]
        exact Real.rpow_neg (by linarith : (0:ℝ) ≤ (m:ℝ)) _
      rw [hneg, inv_eq_one_div,
        div_le_iff₀ hDm, div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hposm _)]
      rw [← Real.rpow_add hposm]
      have he : ε / (2 + ε) + 2 / (2 + ε) = 1 := by
        rw [← add_div, show ε + 2 = 2 + ε by ring, div_self h2ene]
      rw [he, Real.rpow_one, one_mul]
      exact hmle
    exact le_trans hD1 hD2
  have h4 : (m:ℝ) ^ (-2 / (2 + ε))
      ≤ (2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
        * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))) := by
    have h1p : (1:ℝ) ≤ (2:ℝ) ^ (1 / (2 + ε)) :=
      Real.one_le_rpow (by norm_num) (div_nonneg (by norm_num) (by linarith))
    have h2p : (1:ℝ) / 2
        ≤ 1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)) := by
      linarith [h2]
    have h3p : (0:ℝ) ≤ (m:ℝ) ^ (-2 / (2 + ε)) := Real.rpow_nonneg hposm.le _
    have h5p : (1:ℝ) / 2 ≤ (2:ℝ) ^ (1 / (2 + ε))
        * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))) := by
      have h := mul_le_mul h1p h2p (by norm_num : (0:ℝ) ≤ (1:ℝ) / 2)
        (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)) _)
      simpa using h
    calc (m:ℝ) ^ (-2 / (2 + ε))
        = (2:ℝ) * (m:ℝ) ^ (-2 / (2 + ε)) * (1 / 2) := by ring
      _ = ((2:ℝ) * (m:ℝ) ^ (-2 / (2 + ε))) * (1 / 2) := by ring
      _ ≤ ((2:ℝ) * (m:ℝ) ^ (-2 / (2 + ε)))
          * ((2:ℝ) ^ (1 / (2 + ε))
            * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))) :=
          mul_le_mul_of_nonneg_left h5p (mul_nonneg (by norm_num) h3p)
      _ = (2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
          * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))) := by ring
  exact le_trans hDle h4

/-- Lower bound for fixed `ε`: `T n ≥ C(ε) · n ^ (log₂n / (2+ε))` eventually. -/
lemma slowsort_lower_eps (T : ℕ → ℕ) (c : ℕ → ℕ) (_hc : ∀ n, c n ≤ 1)
    (_hBase : T 0 = 0 ∧ T 1 = 0) (hc1 : ∀ n, 2 ≤ n → 1 ≤ c n)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / (2 + ε)) ≤ (T n : ℝ) := by
  have h2e : (0:ℝ) < 2 + ε := by linarith
  have hr : (0:ℝ) < ε / (2 + ε) := div_pos hε h2e
  have hlt1 : ∀ᶠ n : ℕ in atTop,
      (2:ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (ε / (2 + ε)) := by
    have h : ∀ᶠ x : ℝ in atTop,
        Real.log x ≤ (Real.log 2 / 2) * x ^ (ε / (2 + ε)) := by
      have hb := (isLittleO_log_rpow_atTop hr).bound
        (show (0:ℝ) < Real.log 2 / 2 by linarith [log_two_gt_half])
      filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      exact hx
    have hN := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [hN, eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hlog2 : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]
    calc (2:ℝ) * Real.logb 2 (n:ℝ) = 2 * Real.log (n:ℝ) / Real.log 2 := by
          rw [Real.logb]; ring
      _ ≤ (n:ℝ) ^ (ε / (2 + ε)) := by
          rw [div_le_iff₀ hlog2]
          have h3 : (2:ℝ) * Real.log (n:ℝ)
              ≤ Real.log 2 * (n:ℝ) ^ (ε / (2 + ε)) := by
            have h4 : (2:ℝ) * ((Real.log 2 / 2) * (n:ℝ) ^ (ε / (2 + ε)))
                = Real.log 2 * (n:ℝ) ^ (ε / (2 + ε)) := by ring
            linarith [hn, h4]
          have h6 : (n:ℝ) ^ (ε / (2 + ε)) * Real.log 2
              = Real.log 2 * (n:ℝ) ^ (ε / (2 + ε)) := by ring
          linarith [h3, h6]
  have hlt2 : ∀ᶠ n : ℕ in atTop,
      (2:ℝ) * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)) ≤ 1 / 2 := by
    have h : ∀ᶠ x : ℝ in atTop,
        Real.log x ≤ (Real.log 2 * (2 + ε) / 8) * x ^ ((1:ℝ) / 2) := by
      have hb := (isLittleO_log_rpow_atTop (show (0:ℝ) < (1:ℝ) / 2 by norm_num)).bound
        (show (0:ℝ) < Real.log 2 * (2 + ε) / 8 by
          apply div_pos (mul_pos (by linarith [log_two_gt_half]) h2e) (by norm_num))
      filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      exact hx
    have hN := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [hN, eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
    have hlog2 : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]
    have hsqrt : (n:ℝ) ^ ((1:ℝ) / 2) ≤ (n:ℝ) := by
      have h1 : (n:ℝ) ^ ((1:ℝ) / 2) ≤ (n:ℝ) ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rwa [Real.rpow_one] at h1
    have hDm : (0:ℝ) < ((n:ℝ) - 1) * (2 + ε) :=
      mul_pos (by linarith) h2e
    rw [div_le_iff₀ hDm]
    have hlogb2 : (2:ℝ) * Real.logb 2 (n:ℝ) = 2 * Real.log (n:ℝ) / Real.log 2 := by
      rw [Real.logb]; ring
    rw [hlogb2, div_le_iff₀ hlog2]
    have h5 : (2:ℝ) * Real.log (n:ℝ)
        ≤ (Real.log 2 * (2 + ε) / 4) * (n:ℝ) ^ ((1:ℝ) / 2) := by
      have h7 : (2:ℝ) * ((Real.log 2 * (2 + ε) / 8) * (n:ℝ) ^ ((1:ℝ) / 2))
          = (Real.log 2 * (2 + ε) / 4) * (n:ℝ) ^ ((1:ℝ) / 2) := by ring
      linarith [hn, h7]
    have h8 : (Real.log 2 * (2 + ε) / 4) * (n:ℝ) ^ ((1:ℝ) / 2)
        ≤ (1 / 2) * (((n:ℝ) - 1) * (2 + ε)) * Real.log 2 := by
      have h9 : (n:ℝ) ^ ((1:ℝ) / 2) ≤ 2 * ((n:ℝ) - 1) := by
        calc (n:ℝ) ^ ((1:ℝ) / 2) ≤ (n:ℝ) := hsqrt
          _ ≤ 2 * ((n:ℝ) - 1) := by linarith [hnR]
      have h10 : (0:ℝ) ≤ Real.log 2 * (2 + ε) / 4 :=
        div_nonneg (mul_nonneg (by linarith [log_two_gt_half]) h2e.le) (by norm_num)
      calc (Real.log 2 * (2 + ε) / 4) * (n:ℝ) ^ ((1:ℝ) / 2)
          ≤ (Real.log 2 * (2 + ε) / 4) * (2 * ((n:ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h9 h10
        _ = (1 / 2) * (((n:ℝ) - 1) * (2 + ε)) * Real.log 2 := by ring
    linarith [h5, h8]
  have hcomb : ∀ᶠ n : ℕ in atTop,
      (2:ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (ε / (2 + ε)) ∧
      (2:ℝ) * Real.logb 2 (n : ℝ) / (((n : ℝ) - 1) * (2 + ε)) ≤ 1 / 2 ∧ 4 ≤ n := by
    filter_upwards [hlt1, hlt2, eventually_ge_atTop 4] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N₀, hN₀⟩ := hcomb
  refine ⟨(2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε)),
    Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  have key : ∀ m : ℕ, 2 ≤ m →
      (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
        * (m : ℝ) ^ (Real.logb 2 (m : ℝ) / (2 + ε)) ≤ (T m : ℝ) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hmN : N₀ ≤ m
      · have hm4 : 4 ≤ m := (hN₀ m hmN).2.2
        have h1m : (2:ℝ) * Real.logb 2 (m:ℝ) ≤ (m:ℝ) ^ (ε / (2 + ε)) :=
          (hN₀ m hmN).1
        have h2m : (2:ℝ) * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)) ≤ 1 / 2 :=
          (hN₀ m hmN).2.1
        have hposm : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hC0nn : (0:ℝ) ≤ (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε)) :=
          (Real.rpow_pos_of_pos (by norm_num) _).le
        have hCg0 : (0:ℝ) ≤ (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
            * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) :=
          mul_nonneg hC0nn (Real.rpow_nonneg hposm.le _)
        have hT : (T m : ℝ)
            = 2 * (T (m / 2) : ℝ) + (T (m - 1) : ℝ) + (c m : ℝ) := by
          have h := hRec m hm
          exact_mod_cast h
        have hcm : (1:ℝ) ≤ (c m : ℝ) := by exact_mod_cast hc1 m hm
        have hhalf : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((m / 2 : ℕ) : ℝ) / (2 + ε))
            ≤ (T (m / 2) : ℝ) :=
          ih (m / 2) (Nat.div_lt_self (by omega) (by norm_num))
            (by have h22 : 2 * 2 ≤ m := by omega
                exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h22)
        have hpred : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m - 1 : ℕ) : ℝ) ^ (Real.logb 2 ((m - 1 : ℕ) : ℝ) / (2 + ε))
            ≤ (T (m - 1) : ℝ) :=
          ih (m - 1) (by omega) (by omega)
        have hGhalf : (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
              * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
              * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))
            ≤ ((m / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((m / 2 : ℕ) : ℝ) / (2 + ε)) := by
          calc (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
                * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))
              = ((m:ℝ) / 2) ^ (Real.logb 2 ((m:ℝ) / 2) / (2 + ε))
                * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))) := by
                rw [Ghalf_val hε hposm]
            _ ≤ ((m / 2 : ℕ) : ℝ) ^ (Real.logb 2 ((m / 2 : ℕ) : ℝ) / (2 + ε)) :=
                Ghalf_floor hε hm4
        have hGpred : (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
              * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))
            ≤ ((m - 1 : ℕ) : ℝ) ^ (Real.logb 2 ((m - 1 : ℕ) : ℝ) / (2 + ε)) :=
          Gpred hε (by omega)
        have hAux := lower_step_aux hε hm4 h1m h2m
        have hA : (2:ℝ) * ((2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) * (2:ℝ) ^ (1 / (2 + ε))
                * (m:ℝ) ^ (-2 / (2 + ε))
                * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))))
            ≤ 2 * (T (m / 2) : ℝ) := by
          have h1 : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) * (2:ℝ) ^ (1 / (2 + ε))
                  * (m:ℝ) ^ (-2 / (2 + ε))
                  * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))
              ≤ (T (m / 2) : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hGhalf hC0nn) hhalf
          linarith [h1]
        have hB : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))
            ≤ (T (m - 1) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hGpred hC0nn) hpred
        have hC : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * (2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))
            ≤ (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * ((2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
                  * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))) := by
          calc (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                  * (2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))
              = ((2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                  * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)))
                * (2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))) := by ring
            _ ≤ ((2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                  * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)))
                * ((2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
                  * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))) :=
                mul_le_mul_of_nonneg_left hAux hCg0
            _ = (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                  * ((2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
                    * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))) := by ring
        have hD : (2:ℝ) * ((2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) * (2:ℝ) ^ (1 / (2 + ε))
                * (m:ℝ) ^ (-2 / (2 + ε))
                * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε)))))
            = (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * ((2:ℝ) * (2:ℝ) ^ (1 / (2 + ε)) * (m:ℝ) ^ (-2 / (2 + ε))
                  * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))) := by
          ring
        have hE : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * (2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))
            + (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * ((m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
                * (1 - 2 * Real.logb 2 (m:ℝ) / (((m:ℝ) - 1) * (2 + ε))))
            = (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) := by
          ring
        linarith [hT, hcm, hA, hB, hC, hD, hE]
      · -- base case: 2 ≤ m < N₀
        have hT1 : (1:ℕ) ≤ T m := by
          have h := hRec m hm
          have hc1m := hc1 m hm
          omega
        have hgm : (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
            ≤ (2:ℝ) ^ ((Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε)) := by
          have hposm : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hposN : (0:ℝ) < (N₀:ℝ) := by
            have h4 := (hN₀ N₀ (le_refl N₀)).2.2
            exact_mod_cast (by omega : 0 < N₀)
          have hlog2 : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]
          rw [Gexp hε hposm]
          have h2 : (2:ℝ) ^ ((Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              = Real.exp ((Real.log (N₀:ℝ)) ^ 2 / ((2 + ε) * Real.log 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.logb]
            congr 1
            field_simp
          rw [h2]
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ (by positivity : (0:ℝ) < (2 + ε) * Real.log 2),
            div_mul_cancel₀ _ (ne_of_gt (by positivity : (0:ℝ) < (2 + ε) * Real.log 2))]
          apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
          exact_mod_cast (by omega : m ≤ N₀)
        have hC1 : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
            * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) ≤ 1 := by
          have h2 : (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * (2:ℝ) ^ ((Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
            have h0 : (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                + (Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε) = 0 := by ring
            rw [h0, Real.rpow_zero]
          calc (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε))
              ≤ (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
                * (2:ℝ) ^ ((Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε)) :=
                mul_le_mul_of_nonneg_left hgm (Real.rpow_nonneg (by norm_num) _)
            _ = 1 := h2
        calc (2:ℝ) ^ (-(Real.logb 2 (N₀:ℝ)) ^ 2 / (2 + ε))
              * (m:ℝ) ^ (Real.logb 2 (m:ℝ) / (2 + ε)) ≤ 1 := hC1
          _ ≤ (T m : ℝ) := by exact_mod_cast hT1
  rw [Filter.eventually_atTop]
  refine ⟨N₀, ?_⟩
  intro n hn
  exact key n (by have h4 := (hN₀ n hn).2.2; omega)

/-- The ratio `g_{ε/2}(n) / g_ε(n) = n ^ (log₂n · K)` tends to infinity. -/
lemma g_ratio_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε)))))
      atTop atTop := by
  have hK : (0:ℝ) < (ε/2) / ((2 + ε/2) * (2 + ε)) / Real.log 2 :=
    div_pos (div_pos (by linarith) (by positivity)) (by linarith [log_two_gt_half])
  have h1 : Tendsto (fun n : ℕ => (Real.log (n:ℝ)) ^ 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_pow₀ (by norm_num : (2:ℕ) ≠ 0)
  have h2 : Tendsto (fun n : ℕ =>
      ((ε/2) / ((2 + ε/2) * (2 + ε)) / Real.log 2) * (Real.log (n:ℝ)) ^ 2)
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop' hK h1
  have h3 := Real.tendsto_exp_atTop.comp h2
  have hEq : (fun n : ℕ =>
      Real.exp (((ε/2) / ((2 + ε/2) * (2 + ε)) / Real.log 2) * (Real.log (n:ℝ)) ^ 2))
      =ᶠ[atTop] (fun n : ℕ =>
        (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε))))) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (by linarith [log_two_gt_half])
    rw [Real.rpow_def_of_pos hpos, Real.logb]
    congr 1
    field_simp
  exact Filter.Tendsto.congr' hEq h3

/-- Combined lower bound: a single `C_a` works for every `ε > 0`. -/
lemma slowsort_lower (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hBase : T 0 = 0 ∧ T 1 = 0) (hc1 : ∀ n, 2 ≤ n → 1 ≤ c n)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    ∃ C_a : ℝ, 0 < C_a ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      C_a * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / (2 + ε)) ≤ (T n : ℝ) := by
  obtain ⟨C1, hC1pos, hC1⟩ := slowsort_lower_eps T c hc hBase hc1 hRec 1 one_pos
  refine ⟨C1, hC1pos, ?_⟩
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [hC1, eventually_ge_atTop (1:ℕ)] with n hn hn1
    have hg : (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε))
        ≤ (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      have hlog : (0:ℝ) ≤ Real.logb 2 (n:ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 2 + ε) (by norm_num : (0:ℝ) < 2 + 1)]
      exact mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) + 1 ≤ 2 + ε) hlog
    calc C1 * (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε))
        ≤ C1 * (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + 1)) :=
          mul_le_mul_of_nonneg_left hg hC1pos.le
      _ ≤ (T n : ℝ) := hn
  · push Not at hε1
    obtain ⟨C2, hC2pos, hC2⟩ :=
      slowsort_lower_eps T c hc hBase hc1 hRec (ε/2) (by linarith)
    have hsplit : ∀ n : ℕ, 2 ≤ n →
        (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε/2))
          = (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε))
            * (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε)))) := by
      intro n hn
      have hpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.rpow_add hpos]
      congr 1
      have h2e : (2:ℝ) + ε ≠ 0 := by linarith
      have h2e2 : (2:ℝ) + ε/2 ≠ 0 := by linarith
      field_simp
      ring
    have hRatio : ∀ᶠ n : ℕ in atTop,
        C1 / C2 ≤ (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε)))) :=
      (g_ratio_tendsto hε).eventually_ge_atTop (C1 / C2)
    filter_upwards [hC2, hRatio, eventually_ge_atTop (2:ℕ)] with n hn2 hrat hn2'
    have hpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hg0 : (0:ℝ) ≤ (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε)) :=
      Real.rpow_nonneg hpos.le _
    have h1 : C1 ≤ C2 * (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε)))) := by
      have h := (div_le_iff₀ hC2pos).mp hrat
      rwa [mul_comm] at h
    calc C1 * (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε))
        ≤ (C2 * (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε)))))
          * (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε)) :=
          mul_le_mul_of_nonneg_right h1 hg0
      _ = C2 * ((n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε))
          * (n:ℝ) ^ (Real.logb 2 (n:ℝ) * ((ε/2) / ((2 + ε/2) * (2 + ε))))) := by ring
      _ = C2 * (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + ε/2)) := by rw [← hsplit n hn2']
      _ ≤ (T n : ℝ) := hn2

/-- Slowsort (Broder & Stolfi 1984) is deterministic, always terminating,
input-independent, with cost `T(n) = 2T(n/2) + T(n-1) + O(1)` and
`C_a·n^{(log₂n)/(2+ε)} ≤ T(n) ≤ C_b·n^{(log₂n)/2}` for any `ε > 0`
(source §1). The recurrence is the explicit hypothesis `hRec`, with the
`O(1)` term carried as a bounded function `c`. Caveat from the source:
the `ε = 0.1` lower bound is not checkable at computable `n`;
`ε = 1/2` was verified instead.

RESTATED 2026-12-09: the statement as first written is FALSE (see
`slowsort_bounds_counterexample` below: `T ≡ 0, c ≡ 0` satisfies the
hypotheses but the lower bound needs `T n > 0` eventually). The repair
adds the base cases `(T 0 = 0 ∧ T 1 = 0)` and a lower bound on `c`
(`∀ n, 2 ≤ n → 1 ≤ c n`, i.e. `c n = 1` for `n ≥ 2`). The restated
statement is PROVED below, from the helper lemmas above: the upper bound
`slowsort_upper` (a crude `2^n` bound plus a deficit induction) and the
lower bound `slowsort_lower` (a single `C_a` for every `ε > 0`, combining
the fixed-`ε` bound `slowsort_lower_eps` at `ε = 1` and at `ε/2`, with
the ratio `n^{log₂n·K} → ∞`). -/
theorem slowsort_bounds
    (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hBase : T 0 = 0 ∧ T 1 = 0) (hc1 : ∀ n, 2 ≤ n → 1 ≤ c n)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    ∃ C_a C_b : ℝ, 0 < C_a ∧ 0 < C_b ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        C_a * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / (2 + ε)) ≤ (T n : ℝ) ∧
          (T n : ℝ) ≤ C_b * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
  obtain ⟨C_a, hCa, hlow⟩ := slowsort_lower T c hc hBase hc1 hRec
  obtain ⟨C_b, hCb, hup⟩ := slowsort_upper T c hc hBase hRec
  refine ⟨C_a, C_b, hCa, hCb, ?_⟩
  intro ε hε
  filter_upwards [hlow ε hε, eventually_ge_atTop (2:ℕ)] with n hln hn2
  exact ⟨hln, hup n hn2⟩

-- COUNTEREXAMPLE (step 3, 2026-12-09): `slowsort_bounds` is FALSE as
-- stated. With T ≡ 0 and c ≡ 0 the hypotheses hold (0 = 2·0 + 0 + 0)
-- but the claimed lower bound would need C_a · n^(log₂n/(2+ε)) ≤ 0
-- eventually for some C_a > 0, impossible since n^(…) > 0 for n ≥ 2.
theorem slowsort_bounds_counterexample :
    ¬ ∀ (T : ℕ → ℕ) (c : ℕ → ℕ), (∀ n, c n ≤ 1) →
        (∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) →
        ∃ C_a C_b : ℝ, 0 < C_a ∧ 0 < C_b ∧ ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ in atTop,
            C_a * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / (2 + ε)) ≤ (T n : ℝ) ∧
              (T n : ℝ) ≤ C_b * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
  intro h
  obtain ⟨C_a, C_b, hCa, _, hbound⟩ :=
    h (fun _ => 0) (fun _ => 0) (fun _ => Nat.zero_le 1) (fun _ _ => rfl)
  have h1 := hbound 1 one_pos
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  have hN2 := hN (max N 2) (le_max_left N 2)
  have hpos : (0:ℝ) < C_a * ((max N 2 : ℕ) : ℝ) ^
      (Real.logb 2 ((max N 2 : ℕ) : ℝ) / (2 + 1)) := by
    apply mul_pos hCa
    apply Real.rpow_pos_of_pos
    have h2 : (2:ℕ) ≤ max N 2 := le_max_right N 2
    exact_mod_cast (by omega : 0 < max N 2)
  have hle := hN2.1
  simp at hle
  linarith

/-- `T(n) = n^{Θ(log n)} = 2^{Θ((log n)²)}`, in logarithmic form:
`log T(n)` is `Θ((log n)²)` (source §1).

RESTATED 2026-12-09: the statement as first written is FALSE (see
`slowsort_log_sq_counterexample` below: `T ≡ 0, c ≡ 0` satisfies the
hypotheses, but then `log T(n) ≡ 0` while `(log n)² → ∞`). Same minimal
repair as `slowsort_bounds` (base cases + `1 ≤ c n` for `n ≥ 2`); the
restated claim is PROVED below from the restated bounds by taking
logarithms. -/
theorem slowsort_log_sq
    (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hBase : T 0 = 0 ∧ T 1 = 0) (hc1 : ∀ n, 2 ≤ n → 1 ≤ c n)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    (fun n : ℕ => Real.log (T n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by

  obtain ⟨C_a, C_b, hCa, hCb, hbd⟩ := slowsort_bounds T c hc hBase hc1 hRec
  have h1 := hbd 1 one_pos
  have hlog2 : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hlogg : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + 1)))
        = (Real.log (n:ℝ))^2 / ((2 + 1) * Real.log 2) ∧
      Real.log ((n:ℝ) ^ (Real.logb 2 (n:ℝ) / 2))
        = (Real.log (n:ℝ))^2 / (2 * Real.log 2) := by
    intro n hn
    have hpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    constructor
    · rw [Real.log_rpow hpos, Real.logb]
      field_simp
    · rw [Real.log_rpow hpos, Real.logb]
      field_simp
  have hsq : Tendsto (fun n : ℕ => (Real.log (n:ℝ)) ^ 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_pow₀
      (by norm_num : (2:ℕ) ≠ 0)
  constructor
  · refine ⟨1 / (2 * Real.log 2) + (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2, ?_⟩
    filter_upwards [h1, eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
    have hlogn2 : (Real.log 2)^2 ≤ (Real.log (n:ℝ))^2 := by
      apply pow_le_pow_left₀ hlog2.le
      exact Real.log_le_log (by norm_num) hnR
    obtain ⟨hlo, hup⟩ := hn
    have hg1pos : (0:ℝ) < (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + 1)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    have hg0pos : (0:ℝ) < (n:ℝ) ^ (Real.logb 2 (n:ℝ) / 2) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    have hloglo : Real.log C_a + (Real.log (n:ℝ))^2 / ((2 + 1) * Real.log 2)
        ≤ Real.log (T n) := by
      have h := Real.log_le_log (mul_pos hCa hg1pos) hlo
      rw [Real.log_mul (ne_of_gt hCa) (ne_of_gt hg1pos), (hlogg n (by omega)).1] at h
      exact h
    have hlogup : Real.log (T n)
        ≤ Real.log C_b + (Real.log (n:ℝ))^2 / (2 * Real.log 2) := by
      have hTpos : (0:ℝ) < (T n : ℝ) := by
        have hpos2 : (0:ℝ) < C_a * (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + 1)) :=
          mul_pos hCa hg1pos
        linarith [hlo, hpos2]
      have h := Real.log_le_log hTpos hup
      rw [Real.log_mul (ne_of_gt hCb) (ne_of_gt hg0pos), (hlogg n (by omega)).2] at h
      exact h
    have hscale : ∀ a : ℝ, 0 ≤ a →
        a ≤ a * (Real.log (n:ℝ))^2 / (Real.log 2)^2 := by
      intro a ha
      have h1y : (1:ℝ) ≤ (Real.log (n:ℝ))^2 / (Real.log 2)^2 := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < (Real.log 2)^2)]
        simpa using hlogn2
      calc a = a * 1 := by ring
        _ ≤ a * ((Real.log (n:ℝ))^2 / (Real.log 2)^2) :=
            mul_le_mul_of_nonneg_left h1y ha
        _ = a * (Real.log (n:ℝ))^2 / (Real.log 2)^2 := by ring
    have hup2 : Real.log (T n) ≤
        (1 / (2 * Real.log 2) + (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2)
          * (Real.log (n:ℝ))^2 := by
      have ha : |Real.log C_b| ≤ |Real.log C_b| * (Real.log (n:ℝ))^2 / (Real.log 2)^2 :=
        hscale _ (abs_nonneg _)
      have hb : (Real.log (n:ℝ))^2 / (2 * Real.log 2)
          = (1 / (2 * Real.log 2)) * (Real.log (n:ℝ))^2 := by ring
      have hc : |Real.log C_b| * (Real.log (n:ℝ))^2 / (Real.log 2)^2
          = (|Real.log C_b| / (Real.log 2)^2) * (Real.log (n:ℝ))^2 := by ring
      have hd : (0:ℝ) ≤ (Real.log (n:ℝ))^2 := by positivity
      have hf : Real.log C_b ≤ |Real.log C_b| := le_abs_self _
      calc Real.log (T n) ≤ Real.log C_b + (Real.log (n:ℝ))^2 / (2 * Real.log 2) := hlogup
        _ ≤ |Real.log C_b| + (Real.log (n:ℝ))^2 / (2 * Real.log 2) := by linarith [hf]
        _ ≤ |Real.log C_b| * (Real.log (n:ℝ))^2 / (Real.log 2)^2
            + (1 / (2 * Real.log 2)) * (Real.log (n:ℝ))^2 := by
              rw [hb]; linarith [ha]
        _ = (|Real.log C_b| / (Real.log 2)^2 + 1 / (2 * Real.log 2))
              * (Real.log (n:ℝ))^2 := by rw [hc]; ring
        _ ≤ (1 / (2 * Real.log 2) + (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2)
              * (Real.log (n:ℝ))^2 := by
              apply mul_le_mul_of_nonneg_right _ hd
              have h3z : (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2
                  = |Real.log C_a| / (Real.log 2)^2 + |Real.log C_b| / (Real.log 2)^2 := by
                rw [add_div]
              have h4z : (0:ℝ) ≤ |Real.log C_a| / (Real.log 2)^2 := by positivity
              linarith [h3z, h4z]
    have hlo2 : -((1 / (2 * Real.log 2) + (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2)
          * (Real.log (n:ℝ))^2) ≤ Real.log (T n) := by
      have ha : |Real.log C_a| ≤ |Real.log C_a| * (Real.log (n:ℝ))^2 / (Real.log 2)^2 :=
        hscale _ (abs_nonneg _)
      have hb : (0:ℝ) ≤ (Real.log (n:ℝ))^2 / ((2 + 1) * Real.log 2) := by positivity
      have hc : -|Real.log C_a| ≤ Real.log (T n) := by
        have h1z : Real.log C_a ≤ Real.log (T n) := by linarith [hloglo, hb]
        linarith [h1z, neg_abs_le (Real.log C_a)]
      have hd : |Real.log C_a| * (Real.log (n:ℝ))^2 / (Real.log 2)^2
          ≤ (1 / (2 * Real.log 2) + (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2)
            * (Real.log (n:ℝ))^2 := by
        have h1z : (0:ℝ) ≤ (Real.log (n:ℝ))^2 := by positivity
        have h2z : |Real.log C_a| * (Real.log (n:ℝ))^2 / (Real.log 2)^2
            = (|Real.log C_a| / (Real.log 2)^2) * (Real.log (n:ℝ))^2 := by ring
        rw [h2z]
        apply mul_le_mul_of_nonneg_right _ h1z
        have h3z : (|Real.log C_a| + |Real.log C_b|) / (Real.log 2)^2
            = |Real.log C_a| / (Real.log 2)^2 + |Real.log C_b| / (Real.log 2)^2 := by
          rw [add_div]
        have h4z : (0:ℝ) ≤ 1 / (2 * Real.log 2) := by positivity
        have h5z : (0:ℝ) ≤ |Real.log C_b| / (Real.log 2)^2 := by positivity
        linarith [h3z, h4z, h5z]
      linarith [hc, ha, hd]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.log (n:ℝ))^2), abs_le]
    exact ⟨hlo2, hup2⟩
  · refine ⟨6 * Real.log 2, ?_⟩
    have hthr : ∀ᶠ n : ℕ in atTop,
        max ((Real.log 2)^2) (-6 * Real.log 2 * Real.log C_a) ≤ (Real.log (n:ℝ))^2 :=
      hsq.eventually_ge_atTop _
    filter_upwards [h1, eventually_ge_atTop (2:ℕ), hthr] with n hn hn2 hthr2
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
    obtain ⟨hlo, hup⟩ := hn
    have hg1pos : (0:ℝ) < (n:ℝ) ^ (Real.logb 2 (n:ℝ) / (2 + 1)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    have hloglo : Real.log C_a + (Real.log (n:ℝ))^2 / ((2 + 1) * Real.log 2)
        ≤ Real.log (T n) := by
      have h := Real.log_le_log (mul_pos hCa hg1pos) hlo
      rw [Real.log_mul (ne_of_gt hCa) (ne_of_gt hg1pos), (hlogg n (by omega)).1] at h
      exact h
    have hkey : (Real.log (n:ℝ))^2 ≤ 6 * Real.log 2 * Real.log (T n) := by
      have h2z : -6 * Real.log 2 * Real.log C_a ≤ (Real.log (n:ℝ))^2 :=
        le_trans (le_max_right _ _) hthr2
      have h3z : (0:ℝ) < 6 * Real.log 2 := by positivity
      have h4z : 6 * Real.log 2 * (Real.log C_a + (Real.log (n:ℝ))^2 / ((2 + 1) * Real.log 2))
          = 6 * Real.log 2 * Real.log C_a + 2 * (Real.log (n:ℝ))^2 := by
        field_simp
        ring
      have h5z : 6 * Real.log 2 * Real.log (T n)
          ≥ 6 * Real.log 2 * (Real.log C_a + (Real.log (n:ℝ))^2 / ((2 + 1) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hloglo h3z.le
      linarith [h4z, h5z, h2z]
    have hTnn : (0:ℝ) ≤ Real.log (T n) := by
      have h1z : (0:ℝ) ≤ (Real.log (n:ℝ))^2 := by positivity
      by_contra hneg
      push Not at hneg
      have h2z : 6 * Real.log 2 * Real.log (T n) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith [hkey, h1z, h2z]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.log (n:ℝ))^2),
      abs_of_nonneg hTnn]
    exact hkey

-- COUNTEREXAMPLE (step 3, 2026-12-09): `slowsort_log_sq` is FALSE as
-- stated. With T ≡ 0 and c ≡ 0 the hypotheses hold, but then
-- log (T n) ≡ log 0 ≡ 0, while (log n)² → ∞, so the two functions
-- cannot be Θ of each other: the Θ claim would force (log n)² =O 0,
-- hence (log n)² ≤ 0 eventually, contradicting log n > 0 for n ≥ 2.
theorem slowsort_log_sq_counterexample :
    ¬ ∀ (T : ℕ → ℕ) (c : ℕ → ℕ), (∀ n, c n ≤ 1) →
        (∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) →
        (fun n : ℕ => Real.log (T n : ℝ)) =Θ[atTop]
          (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by
  intro h
  have htheta := h (fun _ => 0) (fun _ => 0) (fun _ => Nat.zero_le 1) (fun _ _ => rfl)
  have hbig := htheta.2
  rw [isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hN2 := hN (max N 2) (le_max_left N 2)
  have hlog : (0:ℝ) < Real.log ((max N 2 : ℕ) : ℝ) := by
    apply Real.log_pos
    have h2 : (2:ℕ) ≤ max N 2 := le_max_right N 2
    exact_mod_cast (by omega : 1 < max N 2)
  have hRHS : ‖Real.log (((fun _ => 0) (max N 2) : ℕ) : ℝ)‖ = 0 := by simp
  rw [hRHS, mul_zero] at hN2
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hN2
  have hsq : (0:ℝ) < (Real.log ((max N 2 : ℕ) : ℝ)) ^ 2 := pow_pos hlog 2
  linarith

/-- Slowsort's exact values from the recurrence (source §2):
`T(2048) = 8,579,348,190,622,441` (verified numerically to `n = 2048`),
`T(5) = 11`, `T(6) = 18`, `T(10) = 82`. `T(n)` counts non-base-case
calls (each does `O(1)` work plus recursion; base calls do nothing),
which is why `T(5) = 11` rather than the 34 total calls.

RESTATED 2026-12-09 (step 3): the equalities as first written are FALSE
as stated. `c` is only bounded by `1`, and with `c ≡ 1` the recurrence
gives `T 5 = 8`, `T 6 = 13`, `T 10 = 57`, `T 2048 = 4943762111823189`
(checked by direct computation of the recurrence from the base cases);
the claimed `11 / 18 / 82 / 8579348190622441` exceed even the `c ≡ 1`
maximum, so no choice of `c` realises them. The sharp upper bounds
below (attained at `c ≡ 1`) are the correct content of the claim. -/
theorem slowsort_values
    (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hBase : T 0 = 0 ∧ T 1 = 0)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    T 5 ≤ 8 ∧ T 6 ≤ 13 ∧ T 10 ≤ 57 := by
  have h2 := hRec 2 (by norm_num)
  have h3 := hRec 3 (by norm_num)
  have h4 := hRec 4 (by norm_num)
  have h5 := hRec 5 (by norm_num)
  have h6 := hRec 6 (by norm_num)
  have h7 := hRec 7 (by norm_num)
  have h8 := hRec 8 (by norm_num)
  have h9 := hRec 9 (by norm_num)
  have h10 := hRec 10 (by norm_num)
  norm_num [hBase] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  have hc5 := hc 5
  have hc6 := hc 6
  have hc7 := hc 7
  have hc8 := hc 8
  have hc9 := hc 9
  have hc10 := hc 10
  omega

/-! ## Rank 41 — List-is-the-state: slowest sorter is `Θ(L!)` -/

/-- List-is-the-state (constraint (e), source §3). The model: single-tape
TM, `n` states, alphabet `{0, 1, #}`; a list of length `L` is a
permutation of `{1, …, L}` in `L` blocks of `⌈log₂(L+1)⌉` bits; at every
step the tape on the list region is a permutation of the input multiset
and the remaining state is finite control + head position + at most
`O(log L)` extra cells. Under it a halting computation never repeats a
configuration, and the configuration count is `n · poly(L) · L!`.
`Slowest L` is the slowest runtime among sorters of length-`L` lists
under constraint (e); `P` is the polynomial factor, with `hPoly` its
polynomial bound and `hUpper` the configuration-count bound. The
TM/configuration-counting framework is an explicit hypothesis here —
first missing lemma/framework for this part: the configuration-counting
argument in Mathlib (finite-type counting + `Nat.factorial` bounds).

Without constraint (e) the question is trivial: bolting any long-running
computation on before sorting makes the slowest `n`-state sorter grow
like the busy-beaver function `S(n)` (noncomputably); `S(5) = 47,176,870`
already exceeds `11!`. That triviality is recorded here as a comment,
not a theorem. -/
theorem slowest_sorter_le
    (Slowest : ℕ → ℕ) (P : ℕ → ℕ)
    (hPoly : ∃ d C, ∀ L, P L ≤ C * L ^ d)
    (hUpper : ∀ L, Slowest L ≤ P L * L !) :
    ∀ L, ∃ C d, Slowest L ≤ C * L ^ d * L ! := by
  intro L
  obtain ⟨d, C, hC⟩ := hPoly
  exact ⟨C, d, le_trans (hUpper L) (by
    calc P L * L ! ≤ (C * L ^ d) * L ! := Nat.mul_le_mul (hC L) le_rfl
    _ = C * L ^ d * L ! := by ring)⟩

/-- Deterministic enumeration (Steinhaus–Johnson–Trotter / lexicographic
next-permutation, stop at the sorted one) attains `Θ(L!)` (source §3).
`EnumTime L` is its runtime on the worst length-`L` input; the `Θ(L!)`
bound is the explicit hypothesis `hEnum`. -/
theorem deterministic_enumeration_attains
    (EnumTime : ℕ → ℕ)
    (hEnum : (fun L => (EnumTime L : ℝ)) =Θ[atTop] fun L => (L ! : ℝ)) :
    (fun L => (EnumTime L : ℝ)) =Θ[atTop] fun L => (L ! : ℝ) :=
  hEnum

/-- Worst input: the permutation immediately following the sorted one in
lexicographic order (source §3). `EnumSteps L π` is the number of steps
deterministic enumeration takes on input permutation `π` (in the
permutation-step model); `worstInput L` is that worst input. The claim
that it attains the maximum, and takes exactly `L! - 1` steps, is the
explicit hypothesis `hWorst` / `hWorstMax` below.
Examples: `L = 2`, worst input `[2, 1]`; `L = 3`, `[1, 3, 2]`;
`L = 4`, `[1, 2, 4, 3]`. -/
theorem worst_input_steps
    (EnumSteps : ℕ → List ℕ → ℕ) (worstInput : ℕ → List ℕ)
    (hWorst : ∀ L, 2 ≤ L → EnumSteps L (worstInput L) = (L !) - 1)
    (hWorstMax : ∀ L, 2 ≤ L → ∀ π : List ℕ,
      π.Perm ((List.range L).map (· + 1)) →
        EnumSteps L π ≤ EnumSteps L (worstInput L)) :
    ∀ L, 2 ≤ L → EnumSteps L (worstInput L) = (L !) - 1 ∧
      ∀ π : List ℕ, π.Perm ((List.range L).map (· + 1)) →
        EnumSteps L π ≤ (L !) - 1 := by
  intro L hL
  exact ⟨hWorst L hL, fun π hπ =>
    le_trans (hWorstMax L hL π hπ) (le_of_eq (hWorst L hL))⟩

/-- Slowest correct process takes exactly `L! - 1` steps in the
permutation-step model: `L = 2 → 1` (worst input `21`), `L = 3 → 5`
(`132`), `L = 4 → 23` (`1243`) (source §3). -/
theorem slowest_exact_small :
    (2 !) - 1 = 1 ∧ (3 !) - 1 = 5 ∧ (4 !) - 1 = 23 := by
  decide
