-- AITotals.lean
--
-- Rank 23 -- Mechanised abstract interpretation certifies exact symbolic
-- totals. Source: busy-beaver/analysis-busy-beaver-phase2-mechanised-ai.md.
-- Core Lean 4.36.0, NO imports, NO Mathlib.
-- Shadow only: the exact Nat identities for the eight certified programs
-- (B_n, C-leg, single bounce, alpha leg, beta leg, g(3t+2) leg, level-2,
-- level-3). The "tool certifies" claim and the P8/P9 class-boundary claims
-- are meta-claims about ai_counter.py's language, not part of this shadow;
-- the pattern correspondence (counter programs vs the TM, verified at
-- t <= 3 and x <= 12 by bounded simulation) is NOT proved here.

-- Core-Lean helpers (`pow_two` is Mathlib-only). `omega` treats `t ^ 2`
-- and `(t + 1) ^ 2` as unrelated atoms, so squares are expanded by hand.
theorem pow_two_nat (a : Nat) : a ^ 2 = a * a := by
  have h : a ^ 2 = a ^ 1 * a := Nat.pow_succ a 1
  rw [Nat.pow_one] at h
  exact h

theorem succ_sq (t : Nat) : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by
  rw [pow_two_nat, pow_two_nat, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

theorem two_mul_le_pow (n : Nat) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have h1 : 2 * (m + 1) ≤ 2 ^ (m + 1) := ih (by omega)
      calc 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
      _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
      _ = 2 ^ (m + 1 + 1) := by
        show 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 1) * 2
        omega

-- Binary counter B_n: total T(n) = 4 * 2^n - n - 3 (note section 2).
-- Nat subtraction is truncated; the formula is the true total for n >= 1.
def bTotal (n : Nat) : Nat := 4 * 2 ^ n - n - 3

-- B_n at n = 1..8: 4, 11, 26, 57, 120, 247, 502, 1013 (note section 2).
theorem bTotal_values :
    bTotal 1 = 4 ∧ bTotal 2 = 11 ∧ bTotal 3 = 26 ∧ bTotal 4 = 57 ∧
    bTotal 5 = 120 ∧ bTotal 6 = 247 ∧ bTotal 7 = 502 ∧ bTotal 8 = 1013 := by
  decide

-- Firing counts: N_inc = 2^n - 1 increments, N_ovf = 1 overflow.
def bIncFirings (n : Nat) : Nat := 2 ^ n - 1

theorem bTotal_firings (n : Nat) (hn : 1 ≤ n) :
    bTotal n = 4 * bIncFirings n - 2 * n + (n + 1) := by
  -- The identity is false from `1 ≤ 2 ^ n` alone (e.g. p = 1, n = 10
  -- is a counterexample for the abstracted form); it needs
  -- `2 * n ≤ 2 ^ n` so neither truncated subtraction truncates.
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have h2 : 2 * n ≤ 2 ^ n := two_mul_le_pow n hn
  show 4 * 2 ^ n - n - 3 = 4 * (2 ^ n - 1) - 2 * n + (n + 1)
  generalize hp : 2 ^ n = p
  omega

-- Per-increment amortised identity, Nat shadow: (2t+2) + 2 = 4 + 2t,
-- i.e. cost 2t+2 plus Delta Phi = 2(1-t) telescopes to p_inc = 4
-- (note section 4.1: (2t+2) + 2(1-t) = 4 over the integers).
theorem bIncrement_identity (t : Nat) : (2 * t + 2) + 2 = 4 + 2 * t := by omega

-- C-leg total 2m+8, single bounce total 2L+8 (note section 2).
def cLegTotal (m : Nat) : Nat := 2 * m + 8

def bounceTotal (L : Nat) : Nat := 2 * L + 8

theorem cLeg_values : cLegTotal 0 = 8 ∧ cLegTotal 5 = 18 ∧ cLegTotal 10 = 28 := by
  decide

theorem bounce_values : bounceTotal 0 = 8 ∧ bounceTotal 3 = 14 ∧ bounceTotal 5 = 18 := by
  decide

-- Alpha leg total 5t^2+9t+7, beta leg total 5t^2+15t+13 (note section 2).
def alphaLegTotal (t : Nat) : Nat := 5 * t ^ 2 + 9 * t + 7

def betaLegTotal (t : Nat) : Nat := 5 * t ^ 2 + 15 * t + 13

theorem alphaLeg_values :
    alphaLegTotal 0 = 7 ∧ alphaLegTotal 1 = 21 ∧ alphaLegTotal 2 = 45 ∧
    alphaLegTotal 3 = 79 := by decide

theorem betaLeg_values :
    betaLegTotal 0 = 13 ∧ betaLegTotal 1 = 33 ∧ betaLegTotal 2 = 63 ∧
    betaLegTotal 3 = 103 := by decide

-- g(3t+2) -> HALT leg: 6t+12 (single-shot program).
def haltLegTotal (t : Nat) : Nat := 6 * t + 12

theorem haltLeg_values : haltLegTotal 0 = 12 ∧ haltLegTotal 4094 = 24576 := by
  decide

-- Alpha bounces cost 10k-2 for k = 1..t; beta bounces 10k+4 for k = 1..t
-- (note section 2, corrected decomposition). The sums, proved by
-- induction on t, plus the exits 6t+7 and 6t+13, give the leg totals.
def alphaBounceSum : Nat → Nat
  | 0 => 0
  | t + 1 => alphaBounceSum t + (10 * (t + 1) - 2)

def betaBounceSum : Nat → Nat
  | 0 => 0
  | t + 1 => betaBounceSum t + (10 * (t + 1) + 4)

theorem alphaBounceSum_eq (t : Nat) : alphaBounceSum t = 5 * t ^ 2 + 3 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show alphaBounceSum t + (10 * (t + 1) - 2) = 5 * (t + 1) ^ 2 + 3 * (t + 1)
    rw [ih, succ_sq]
    omega

theorem betaBounceSum_eq (t : Nat) : betaBounceSum t = 5 * t ^ 2 + 9 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show betaBounceSum t + (10 * (t + 1) + 4) = 5 * (t + 1) ^ 2 + 9 * (t + 1)
    rw [ih, succ_sq]
    omega

-- Alpha leg = bounces + exit (6t+7); beta leg = bounces + exit (6t+13).
theorem alphaLeg_decomposition (t : Nat) :
    alphaBounceSum t + (6 * t + 7) = alphaLegTotal t := by
  rw [alphaBounceSum_eq]
  show 5 * t ^ 2 + 3 * t + (6 * t + 7) = 5 * t ^ 2 + 9 * t + 7
  omega

theorem betaLeg_decomposition (t : Nat) :
    betaBounceSum t + (6 * t + 13) = betaLegTotal t := by
  rw [betaBounceSum_eq]
  show 5 * t ^ 2 + 9 * t + (6 * t + 13) = 5 * t ^ 2 + 15 * t + 13
  omega

-- g-map costs composed from the leg totals (also in BB5Champion.lean,
-- restated here as the phase2 section 3 composition).
theorem gCost0_from_legs (t : Nat) :
    alphaLegTotal t + cLegTotal (5 * t) = 5 * t ^ 2 + 19 * t + 15 := by
  show (5 * t ^ 2 + 9 * t + 7) + (2 * (5 * t) + 8) = 5 * t ^ 2 + 19 * t + 15
  omega

theorem gCost1_from_legs (t : Nat) :
    betaLegTotal t + cLegTotal (5 * t + 3) = 5 * t ^ 2 + 25 * t + 27 := by
  show (5 * t ^ 2 + 15 * t + 13) + (2 * (5 * t + 3) + 8)
    = 5 * t ^ 2 + 25 * t + 27
  omega

-- Level-2 total 2^m * T1(n); level-3 (novel) total 2^(p+m) * T1(n),
-- where T1(n) = bTotal n (note section 2).
def level2Total (m n : Nat) : Nat := 2 ^ m * bTotal n

def level3Total (p m n : Nat) : Nat := 2 ^ (p + m) * bTotal n

theorem level3_eq_level2 (p m n : Nat) :
    level3Total p m n = 2 ^ p * level2Total m n := by
  show 2 ^ (p + m) * bTotal n = 2 ^ p * (2 ^ m * bTotal n)
  rw [Nat.pow_add, Nat.mul_assoc]

theorem level3_examples :
    level3Total 1 1 2 = 44 ∧ level3Total 2 1 1 = 32 := by decide

-- The naive interval bound for B_n, loose by a factor ~n/2 (note
-- section 2): (2^n-1)(2n+2)+(n+1). Its values at n = 1..8.
def bNaiveBound (n : Nat) : Nat := (2 ^ n - 1) * (2 * n + 2) + (n + 1)

theorem bNaiveBound_values :
    bNaiveBound 1 = 6 ∧ bNaiveBound 2 = 21 ∧ bNaiveBound 3 = 60 ∧
    bNaiveBound 4 = 155 ∧ bNaiveBound 5 = 378 ∧ bNaiveBound 6 = 889 ∧
    bNaiveBound 7 = 2040 ∧ bNaiveBound 8 = 4599 := by decide
