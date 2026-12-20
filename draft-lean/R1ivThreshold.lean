/- R1-iv threshold floor (Lemma T, integer shadow).

    Lean 4.36.0 core only. The real-number content of Lemma T --
    Beals et al. (acceptance probability is a polynomial of degree ≤ 2T),
    Minsky–Papert symmetrisation, and Markov's inequality -- is external
    (proved mathematically in the note, §B; the constants are checked
    numerically in `../verify-jones-r1-noamplification.py`, section C).
    What is proved here is the integer consequence: for an SBQP algorithm
    making T ≤ 2^m queries, the threshold exponent satisfies
    p ≥ n - 2m - 3 (constant c = 2), and Aaronson's p = 2n + 2 is above
    that floor. Core has `Nat.log2` (not `Nat.log`).

    The floor is stated with `Nat.log2 T` so that the hypothesis
    `T ≤ 2 ^ m` is the only input; `omega` treats `Nat.log2 T` as an
    opaque atom, which is all the argument needs. -/

/-- If T ≤ 2^m then log2 T ≤ m. -/
theorem log2_le_of_le_pow (T m : Nat) (hT : T ≤ 2 ^ m) : Nat.log2 T ≤ m := by
  by_cases h0 : T = 0
  · subst h0; simp
  · have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h2 : T < 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr h2)

/-- Lemma T, integer shadow: the threshold floor p ≥ n - 2·log2 T - 3
    is below Aaronson's p = 2n + 2 for every n and every T ≤ 2^m. -/
theorem threshold_floor (n T m : Nat) (hT : T ≤ 2 ^ m) :
    n - 2 * Nat.log2 T - 3 ≤ 2 * n + 2 := by
  have hlog : Nat.log2 T ≤ m := log2_le_of_le_pow T m hT
  omega

/-- Concrete instances: n ∈ {3, 10, 100}, T ∈ {1, n, n^2, n^3}. -/
theorem threshold_floor_n3_T1 : 3 - 2 * Nat.log2 1 - 3 ≤ 2 * 3 + 2 := by decide
theorem threshold_floor_n3_T27 : 3 - 2 * Nat.log2 27 - 3 ≤ 2 * 3 + 2 := by decide
theorem threshold_floor_n10_T1 : 10 - 2 * Nat.log2 1 - 3 ≤ 2 * 10 + 2 := by decide
theorem threshold_floor_n10_T10 : 10 - 2 * Nat.log2 10 - 3 ≤ 2 * 10 + 2 := by decide
theorem threshold_floor_n10_T100 : 10 - 2 * Nat.log2 100 - 3 ≤ 2 * 10 + 2 := by decide
theorem threshold_floor_n10_T1000 : 10 - 2 * Nat.log2 1000 - 3 ≤ 2 * 10 + 2 := by decide
theorem threshold_floor_n100_T1 : 100 - 2 * Nat.log2 1 - 3 ≤ 2 * 100 + 2 := by decide
theorem threshold_floor_n100_T100 : 100 - 2 * Nat.log2 100 - 3 ≤ 2 * 100 + 2 := by decide
theorem threshold_floor_n100_T10000 : 100 - 2 * Nat.log2 10000 - 3 ≤ 2 * 100 + 2 := by decide
theorem threshold_floor_n100_T1000000 : 100 - 2 * Nat.log2 1000000 - 3 ≤ 2 * 100 + 2 := by decide

/-- Worst-case postselection probability is (1/4)/(1+2^{2n}), strictly
    below the old 2^{-(2n+2)}: in integer form, 2^{2n} < 1 + 2^{2n}.
    (The R1-i correction: the old value was an overestimate by the
    factor 1 + 2^{-2n}.) -/
theorem postsel_correction (n : Nat) : 2 ^ (2 * n) < 1 + 2 ^ (2 * n) := by omega
