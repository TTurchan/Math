/- R1-iv monotonicity: composition / disjoint union and tensor powers
    move R the wrong way (or not at all).

    Lean 4.36.0 core only. R-values are carried in millionths
    (R = 0.953850 is 953850 / 10^6); the bracket identities that give
    R(L1 ⊔ L2) = R(L1) * R(L2) and R(○) = 1 are external
    (Kuperberg §3.5, WS-A §3.4), verified numerically in
    `../verify-jones-r1-noamplification.py` (section B). What is proved
    here is the integer arithmetic that turns those identities into
    "composition shrinks R" and "tensor powers decrease R". -/

/-- Composition shrinks R: if 0 ≤ B ≤ M then A * B ≤ A * M.
    In millionths, M = 10^6 and B / M = R2 ≤ 1, so R1 * R2 ≤ R1. -/
theorem comp_shrink (A B M : Nat) (h : B ≤ M) : A * B ≤ A * M :=
  Nat.mul_le_mul_left A h

/-- Concrete composition product (millionths):
    R(trefoil) * R(Hopf) = 0.953850 * 0.381966 = 0.3643382691. -/
theorem comp_product : 953850 * 381966 = 364338269100 := by decide

theorem comp_product_lt_trefoil : 953850 * 381966 < 953850 * 1000000 := by decide
theorem comp_product_lt_hopf : 953850 * 381966 < 381966 * 1000000 := by decide

/-- Tensor powers decrease R: for 0 < a < M, a^(k+1) < a^k * M.
    (k-fold disjoint union sends R to R^k; the scale collapses.) -/
theorem tensor_power_decrease (a M k : Nat) (ha : 0 < a) (h : a < M) :
    a ^ (k + 1) < a ^ k * M := by
  rw [Nat.pow_succ]
  apply Nat.mul_lt_mul_of_pos_left h
  have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
  omega

/-- Concrete tensor-power instances for R(trefoil) = 0.953850. -/
theorem tensor_power_trefoil_1 : 953850 ^ 2 < 953850 ^ 1 * 1000000 := by decide
theorem tensor_power_trefoil_2 : 953850 ^ 3 < 953850 ^ 2 * 1000000 := by decide
theorem tensor_power_trefoil_3 : 953850 ^ 4 < 953850 ^ 3 * 1000000 := by decide
theorem tensor_power_trefoil_4 : 953850 ^ 5 < 953850 ^ 4 * 1000000 := by decide

/-- Unknot padding is R-neutral: R * R(○) = R with R(○) = 1 (millionths).
    The substance (the bracket of a disjoint unknot contributes exactly
    the compensating factor) is Kuperberg §3.5, external. -/
theorem unknot_neutral : 953850 * 1 = 953850 := by decide
