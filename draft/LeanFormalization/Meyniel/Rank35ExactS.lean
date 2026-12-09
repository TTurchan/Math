/-
  Rank 35 core-Lean shadow — the exact integer s in the Scott–Sudakov
  architecture (WS1 §2.2 correction).
  BACKLOG.md §1C, Rank 35 (a) core shadow.
  Source: meyniel/analysis-meyniel-expander.md §2.2 (with §2.3).

  Core Lean 4.36.0, no imports. No `ring` / `linarith` / `nlinarith`,
  no `Nat.log`, no ordered-ring lemmas for ℚ.

  The source note: WS2 defined s as the real root of
  s(3 + log₂(s/b)) + 1 = L and reported its floor. But the proof only
  needs the integer stage count j*(s) = ⌈1 + log₂(s/b)⌉, and the exact
  maximum is
    s_exact = max { s ∈ ℤ : s * (j*(s) + 1) ≤ L − 1 }
            = max_j min (⌊b * 2^(j−1)⌋, ⌊(L−1)/(j+1)⌋).
  Exact values (β = 1): s_exact = 16 at L = 100, 49 at L = 400,
  111 at L = 1000, 833 at L = 10000. The two headline values are
  s_exact = 833 (not the slack root 791.8) at L = 10⁴, β = 1, and
  s_exact = 111 (not 103.1) at L = 1000, β = 1.

  What is proved here: the exact integer checks behind those two
  values — the worked example 833 * 12 = 9996 ≤ 9999 while
  834 * 12 = 10008 > 9999, and the L = 1000 analogue — plus the
  comparisons against the (floored) slack roots, all by `decide`.

  What is NOT proved here: the asymptotic bound
  s ≤ √L + (3/2) log₂ log₂ n + o(1) and the claim that √log n is a
  fixed point of the architecture. Those are real analysis (real
  logarithms, o(1), asymptotics) and need Mathlib analysis; they are
  deliberately NOT stated as theorems below, because stating them
  would require inventing real-analysis scaffolding that core Lean
  cannot discharge. See the comment at the end of this file.
-/

-- Data: the exact-integer table from §2.2 (L, β as a Nat code, s_exact, j*).
-- β is recorded as a pair (numerator, denominator) scaled by 10, so that
-- β = 1 is (10, 10) and β = 0.1 is (1, 10); this is data, not arithmetic.
-- The two headline rows are s_exact 833 (L = 10000, β = 1, j* = 11)
-- and s_exact 111 (L = 1000, β = 1, j* = 8).
def sExactTable : List (Nat × Nat × Nat × Nat) :=
  -- (L, β_num, β_den, s_exact) with j* recorded separately below.
  [(100, 10, 10, 16), (400, 10, 10, 49), (1000, 10, 10, 111),
   (10000, 10, 10, 833), (1000, 1, 10, 83), (1000, 20, 10, 111)]

def sExact_L10000_beta1 : Nat := 833
def sExact_L1000_beta1 : Nat := 111
def sExact_L100_beta1 : Nat := 16
def sExact_L400_beta1 : Nat := 49
-- The slack roots reported by WS2 (791.8 at L = 10⁴, 103.1 at L = 1000)
-- are real numbers, not integers; their floors are recorded as data.
def sSlackFloor_L10000 : Nat := 791
def sSlackFloor_L1000 : Nat := 103

-- The worked example from §2.2 (L = 10⁴, β = 1, j* = 11):
-- s = 833 has 833 * 12 = 9996 ≤ 9999; s = 834 has 834 * 12 = 10008 > 9999.
-- Hence 833 is the largest s with s * (j* + 1) ≤ L − 1 at j* = 11.
theorem sExact_L10000_check : sExact_L10000_beta1 * 12 = 9996 := by decide
theorem sExact_L10000_le : sExact_L10000_beta1 * 12 ≤ 9999 := by decide
theorem sExact_L10000_next_fails : (sExact_L10000_beta1 + 1) * 12 = 10008 ∧
    10008 > 9999 := by decide
-- The stage-cap leg at j = 11: b * 2^(j−1) = 2^10 = 1024, slack 191.
theorem sExact_L10000_stage_cap : (2 : Nat) ^ 10 = 1024 ∧
    1024 - sExact_L10000_beta1 = 191 := by decide
-- The budget leg at j = 11: ⌊(L−1)/(j+1)⌋ = 9999/12 = 833, slack 3.
theorem sExact_L10000_budget_leg : 9999 / 12 = 833 ∧
    9999 - sExact_L10000_beta1 * 12 = 3 := by decide

-- The L = 1000 analogue (β = 1, j* = 8): 111 * 9 = 999 ≤ 999,
-- while 112 * 9 = 1008 > 999.
theorem sExact_L1000_check : sExact_L1000_beta1 * 9 = 999 := by decide
theorem sExact_L1000_le : sExact_L1000_beta1 * 9 ≤ 999 := by decide
theorem sExact_L1000_next_fails : (sExact_L1000_beta1 + 1) * 9 = 1008 ∧
    1008 > 999 := by decide
-- The budget leg at j = 8: ⌊(L−1)/(j+1)⌋ = 999/9 = 111 exactly.
theorem sExact_L1000_budget_leg : 999 / 9 = 111 := by decide

-- Comparisons against the (floored) WS2 slack roots: the exact integer
-- s is strictly larger than the slack root's floor in both headline cases.
theorem sExact_exceeds_slack_L10000 : sExact_L10000_beta1 > sSlackFloor_L10000 := by decide
theorem sExact_exceeds_slack_L1000 : sExact_L1000_beta1 > sSlackFloor_L1000 := by decide
theorem sExact_gap_L10000 : sExact_L10000_beta1 - sSlackFloor_L10000 = 42 := by decide
theorem sExact_gap_L1000 : sExact_L1000_beta1 - sSlackFloor_L1000 = 8 := by decide

-- The remaining table rows are larger than their slack roots too
-- (slack roots 14.4, 46.7, 81.8, 109.6; floors 14, 46, 81, 109).
theorem sExact_exceeds_slack_L100 : sExact_L100_beta1 > 14 := by decide
theorem sExact_exceeds_slack_L400 : sExact_L400_beta1 > 46 := by decide

-- The asymptotic bound is NOT stated as a theorem here, deliberately.
-- Source statement (analysis-meyniel-expander.md §2.2 / analysis-meyniel.md §2):
-- inside the Scott–Sudakov architecture,
--   s ≤ √L + (3/2) log₂ log₂ n + o(1),
-- so s = √L − 3 log₂ log₂ n is optimal up to O(log log n) and √log n
-- is a fixed point of that architecture. Formalizing that needs real
-- logarithms, real square roots, and o(1)/asymptotic machinery —
-- Mathlib analysis, not core Lean. No fake real-analysis statement
-- is introduced; the exact-integer shadow above is the whole (a) core.
-- TODO (step 2, Mathlib queue): state and prove the asymptotic bound
-- once Mathlib is available; the integer checks above are the
-- finite shadow that must agree with it.
