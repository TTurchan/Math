/- R1-iv constants: the integer / rational arithmetic behind the F5 table
    and the Khovanov bidegree count.

    Lean 4.36.0 core only (no Mathlib, no imports). Every statement here is
    proved by `decide` or `omega`; nothing is assumed, and there is no `sorry`
    anywhere in this directory.

    Real-number statements (2^c, log2 phi, R-values) enter only through
    their proved rational shadows. For example `1414 ^ 2 < 2 * 1000 ^ 2`
    is the exact integer fact behind `2 ^ (1/2) > 1.414`, and the shadow
    inequalities `414 * n > 2272` are the integer form of the F5 oracle
    condition `(2^c - 1) * n > 2.272` with that lower bound substituted.
    The passage from the shadow back to the real inequality is checked
    numerically in `../verify-jones-r1-noamplification.py` (section A). -/

/-- Bidegree count (Khovanov, R1 §C): (m+1)(2m+3) = 2m^2+5m+3.
    Carried from R1; it is the count behind the Khovanov epsilon
    0.4/(2m^2+5m+3), whose 1/poly factor is unremovable. -/
theorem bidegree_identity (m : Nat) :
    (m + 1) * (2 * m + 3) = 2 * m ^ 2 + 5 * m + 3 := by
  simp [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc,
    Nat.mul_left_comm]
  omega

/-- Rational lower bounds for 2^c: `a ^ k < 2 * b ^ k` is the exact integer
    fact behind `2 ^ (1/k) > a / b`. -/
theorem two_pow_half_gt : 1414 ^ 2 < 2 * 1000 ^ 2 := by decide
theorem two_pow_quarter_gt : 1189 ^ 4 < 2 * 1000 ^ 4 := by decide
theorem two_pow_tenth_gt : 10717 ^ 10 < 2 * 10000 ^ 10 := by decide
theorem two_pow_twentieth_gt : 10352 ^ 20 < 2 * 10000 ^ 20 := by decide
theorem two_pow_hundredth_gt : 100695 ^ 100 < 2 * 100000 ^ 100 := by decide

/-- F5 table, c = 1/2, D = 2: n0 = 6 is minimal for 414 * n > 2272
    (the integer form of (2^(1/2) - 1) * n > 2.272 with 2^(1/2) > 1.414). -/
theorem shadow_half (n : Nat) (hn : 6 ≤ n) : 2272 < 414 * n := by omega
theorem shadow_half_min (n : Nat) (hn : n ≤ 5) : 414 * n ≤ 2272 := by omega

/-- F5 table, c = 1/4, D = 4: n0 = 13 minimal for 189 * n > 2272. -/
theorem shadow_quarter (n : Nat) (hn : 13 ≤ n) : 2272 < 189 * n := by omega
theorem shadow_quarter_min (n : Nat) (hn : n ≤ 12) : 189 * n ≤ 2272 := by omega

/-- F5 table, c = 1/10, D = 10: n0 = 32 minimal for 717 * n > 22720. -/
theorem shadow_tenth (n : Nat) (hn : 32 ≤ n) : 22720 < 717 * n := by omega
theorem shadow_tenth_min (n : Nat) (hn : n ≤ 31) : 717 * n ≤ 22720 := by omega

/-- F5 table, c = 1/20, D = 20: n0 = 65 minimal for 352 * n > 22720. -/
theorem shadow_twentieth (n : Nat) (hn : 65 ≤ n) : 22720 < 352 * n := by omega
theorem shadow_twentieth_min (n : Nat) (hn : n ≤ 64) : 352 * n ≤ 22720 := by omega

/-- F5 table, c = 1/100, D = 100: n0 = 327 minimal for 695 * n > 227200. -/
theorem shadow_hundredth (n : Nat) (hn : 327 ≤ n) : 227200 < 695 * n := by omega
theorem shadow_hundredth_min (n : Nat) (hn : n ≤ 326) : 695 * n ≤ 227200 := by omega
