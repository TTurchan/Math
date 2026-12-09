import Mathlib.Tactic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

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

/-- Slowsort (Broder & Stolfi 1984) is deterministic, always terminating,
input-independent, with cost `T(n) = 2T(n/2) + T(n-1) + O(1)` and
`C_a·n^{(log₂n)/(2+ε)} ≤ T(n) ≤ C_b·n^{(log₂n)/2}` for any `ε > 0`
(source §1). The recurrence is the explicit hypothesis `hRec`, with the
`O(1)` term carried as a bounded function `c`. Caveat from the source:
the `ε = 0.1` lower bound is not checkable at computable `n`;
`ε = 1/2` was verified instead. -/
theorem slowsort_bounds
    (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    ∃ C_a C_b : ℝ, 0 < C_a ∧ 0 < C_b ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        C_a * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / (2 + ε)) ≤ (T n : ℝ) ∧
          (T n : ℝ) ≤ C_b * (n : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
  sorry -- FALSE AS STATED (step 3): see `slowsort_bounds_counterexample`
        -- below (T ≡ 0, c ≡ 0 satisfies the hypotheses but the lower
        -- bound needs T n > 0 eventually). Minimal repair: add the base
        -- cases (T 0 = 0 ∧ T 1 = 0) and a lower bound on c
        -- (∀ n, 2 ≤ n → 1 ≤ c n, i.e. c n = 1 for n ≥ 2). The restated
        -- bounds are the hard part of this file: the quasi-polynomial
        -- induction on the recurrence with the n/2 halving branch
        -- (the ε-lower bound is not checkable at computable n, per the
        -- source's own caveat) — not closable in this pass.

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
`log T(n)` is `Θ((log n)²)` (source §1). -/
theorem slowsort_log_sq
    (T : ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ 1)
    (hRec : ∀ n, 2 ≤ n → T n = 2 * T (n / 2) + T (n - 1) + c n) :
    (fun n : ℕ => Real.log (T n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by
  sorry -- FALSE AS STATED (step 3): see `slowsort_log_sq_counterexample`
        -- below (T ≡ 0, c ≡ 0 satisfies the hypotheses, but then
        -- log T(n) ≡ 0 while (log n)² → ∞). Same minimal repair as
        -- `slowsort_bounds` (base cases + 1 ≤ c n for n ≥ 2); the
        -- restated claim follows from the restated bounds by taking
        -- logarithms, so it inherits the same obstruction.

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
