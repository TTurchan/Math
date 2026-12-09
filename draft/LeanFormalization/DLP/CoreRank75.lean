/- Haar-tilt within-orbit TV (BACKLOG rank 75).

    Lean 4.36.0 core only (no Mathlib, no imports). Source:
    `bqp-bpp/analysis-torus-haar-tilt-tv.md` (Thms 1, 3, 4, Cor 2).

    The real-valued statements (Haar measure on U(q), Weingarten moments,
    expectations of TV) cannot be stated in core Lean. What is formalized
    here are their exact rational shadows in millionths:

    * delta0(q) = (q-1)/(q(q+1)) as the sandwich
      lo * (q*(q+1)) < (q-1) * 10^6 < hi * (q*(q+1)).
    * delta1(q) = (q-1)*sqrt(q)/(sqrt(12)*(q+1)^(3/2)) via its square,
      delta1(q)^2 = q*(q-1)^2 / (12*(q+1)^3), as the sandwich
      D * lo^2 < N * 10^8 < D * hi^2 with N = q*(q-1)^2,
      D = 12*(q+1)^3. Squaring removes every square root.
    * The exact second-moment identity (Thm 1),
      E||.||_2^2 = 2(q-1)/((q+1)*p^r), and the overlap sum (Lemma 2),
      sum_O (1 - |<.,.>|^2) = (q-1)*p^r/q^2, as cross-multiplied
      rational identities at the note's checked (q, p, r).
    * The uniform bound delta(q) >= 0.154 at the checked q, and the
      per-b good-tilt bound delta(q)/2 >= 0.077 (Thm 4) at q = 4,
      where delta is smallest.

    The uniform bound delta(q) >= 0.154 for ALL q >= 2 needs the real
    functions delta0, delta1 and monotonicity of delta1 in q; that step
    is real analysis, not available in core Lean. The q >= 4 half is
    proved here as `delta1_ge_154` (polynomial inequality in q, via the
    (q+1)^3 / (q-1)^2 expansion and the atom relations r^2 >= 3r,
    r^3 >= 3r^2 at q = r + 1, r >= 3); the q = 2, 3 half is proved
    here via delta0. -/

/-- delta0(2) = 1/6: 0.166666 < delta0(2) < 0.166667. -/
theorem delta0_q2 : 166666 * (2 * 3) < 1 * 1000000 ∧ 1 * 1000000 < 166667 * (2 * 3) := by decide

/-- delta0(3) = 1/6: 0.166666 < delta0(3) < 0.166667. -/
theorem delta0_q3 : 166666 * (3 * 4) < 2 * 1000000 ∧ 2 * 1000000 < 166667 * (3 * 4) := by decide

/-- delta0(4) = 3/20 = 0.15 exactly. -/
theorem delta0_q4 : 3 * 1000000 = 150000 * (4 * 5) := by decide

/-- delta0(5) = 4/30: 0.133333 < delta0(5) < 0.133334. -/
theorem delta0_q5 : 133333 * (5 * 6) < 4 * 1000000 ∧ 4 * 1000000 < 133334 * (5 * 6) := by decide

/-- delta0(7) = 6/56: 0.107142 < delta0(7) < 0.107143. -/
theorem delta0_q7 : 107142 * (7 * 8) < 6 * 1000000 ∧ 6 * 1000000 < 107143 * (7 * 8) := by decide

/-- delta0(11) = 10/132: 0.075757 < delta0(11) < 0.075758. -/
theorem delta0_q11 : 75757 * (11 * 12) < 10 * 1000000 ∧ 10 * 1000000 < 75758 * (11 * 12) := by decide

/-- delta0(13) = 12/182: 0.065934 < delta0(13) < 0.065935. -/
theorem delta0_q13 : 65934 * (13 * 14) < 12 * 1000000 ∧ 12 * 1000000 < 65935 * (13 * 14) := by decide

/-- delta1(2)^2 = 2/324: 0.0785 < delta1(2) < 0.0786. -/
theorem delta1_sq_q2 : 324 * 785 ^ 2 < 2 * 100000000 ∧ 2 * 100000000 < 324 * 786 ^ 2 := by decide

/-- delta1(3)^2 = 12/768 = 1/64 exactly, so delta1(3) = 0.125 exactly. -/
theorem delta1_sq_q3 : 768 * 125 ^ 2 = 12 * 1000000 := by decide

/-- delta1(4)^2 = 36/1500: 0.1549 < delta1(4) < 0.1550.
    This is the minimum of delta(q) over q. -/
theorem delta1_sq_q4 : 1500 * 1549 ^ 2 < 36 * 100000000 ∧ 36 * 100000000 < 1500 * 1550 ^ 2 := by decide

/-- delta1(5)^2 = 80/2592: 0.1756 < delta1(5) < 0.1757. -/
theorem delta1_sq_q5 : 2592 * 1756 ^ 2 < 80 * 100000000 ∧ 80 * 100000000 < 2592 * 1757 ^ 2 := by decide

/-- delta1(7)^2 = 252/6144: 0.2025 < delta1(7) < 0.2026. -/
theorem delta1_sq_q7 : 6144 * 2025 ^ 2 < 252 * 100000000 ∧ 252 * 100000000 < 6144 * 2026 ^ 2 := by decide

/-- delta1(11)^2 = 1100/20736: 0.2303 < delta1(11) < 0.2304. -/
theorem delta1_sq_q11 : 20736 * 2303 ^ 2 < 1100 * 100000000 ∧ 1100 * 100000000 < 20736 * 2304 ^ 2 := by decide

/-- delta1(13)^2 = 1872/32928: 0.2384 < delta1(13) < 0.2385. -/
theorem delta1_sq_q13 : 32928 * 2384 ^ 2 < 1872 * 100000000 ∧ 1872 * 100000000 < 32928 * 2385 ^ 2 := by decide

/-- Uniform bound at q = 2 via delta0: delta(2) = 1/6 > 0.154. -/
theorem delta_uniform_q2 : 154 * 6 < 1000 := by decide

/-- Uniform bound at q = 3 via delta0: delta(3) = 1/6 > 0.154. -/
theorem delta_uniform_q3 : 154 * 12 < 2000 := by decide

/-- Uniform bound at q = 4 via delta1: delta1(4)^2 > 0.154^2. -/
theorem delta_uniform_q4 : 23716 * 1500 < 36 * 1000000 := by decide

/-- Uniform bound at q = 5 via delta1: delta1(5)^2 > 0.154^2. -/
theorem delta_uniform_q5 : 23716 * 2592 < 80 * 1000000 := by decide

/-- Uniform bound at q = 7 via delta1: delta1(7)^2 > 0.154^2. -/
theorem delta_uniform_q7 : 23716 * 6144 < 252 * 1000000 := by decide

/-- Uniform bound at q = 11 via delta1: delta1(11)^2 > 0.154^2. -/
theorem delta_uniform_q11 : 23716 * 20736 < 1100 * 1000000 := by decide

/-- Uniform bound at q = 13 via delta1: delta1(13)^2 > 0.154^2. -/
theorem delta_uniform_q13 : 23716 * 32928 < 1872 * 1000000 := by decide

/-- The q >= 4 half of the uniform bound, in squared form:
    delta1(q)^2 > 0.154^2 for every q >= 4 (delta1 is strictly
    increasing in q, delta1(4) > 0.154, delta1 -> 1/sqrt(12)). -/
theorem delta1_ge_154 (q : Nat) (hq : 4 ≤ q) :
    23716 * (12 * (q + 1) ^ 3) < q * (q - 1) ^ 2 * 1000000 := by
  -- Write q = r + 1 with r >= 3, so q - 1 = r exactly (no truncated
  -- subtraction left) and the goal is a polynomial inequality in r.
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  subst hr
  have hr3 : 3 ≤ r := by omega
  have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
  rw [hsub]
  -- omega treats r^2 and r^3 as opaque atoms; supply the relations
  -- between them (r^2 >= 3r and r^3 >= 3r^2, from r >= 3).
  have h2 : 3 * r ≤ r ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hr3 (Nat.le_refl r)
  have heq : r ^ 2 * r = r ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h3 : 3 * r ^ 2 ≤ r ^ 3 := by
    have hle : r ^ 2 * 3 ≤ r ^ 2 * r := Nat.mul_le_mul_left _ hr3
    rw [Nat.mul_comm (r ^ 2) 3, heq] at hle
    exact hle
  -- Expand the cube and the right-hand side as identities in r^2 / r^3;
  -- the goal is then linear in those atoms. In expanded form the slack
  -- is 900912 * r - 2276736 >= 426000 > 0, using h2, h3 and r >= 3.
  have hcube : (r + 1 + 1) ^ 3 = r ^ 3 + 6 * r ^ 2 + 12 * r + 8 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  have hrhs : (r + 1) * r ^ 2 = r ^ 3 + r ^ 2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r (r ^ 2), heq]
  rw [hcube, hrhs]
  omega

/-- Thm 4 at q = 4 (the worst case): delta(4)/2 lies in
    (0.0774, 0.0775), hence P(TV >= delta/2) >= delta/2 >= 0.077. -/
theorem delta_half_q4 : 6000 * 774 ^ 2 < 36 * 100000000 ∧ 36 * 100000000 < 6000 * 775 ^ 2 := by decide

/-- The same bound in one line: (delta1(4)/2)^2 > 0.077^2. -/
theorem delta_half_ge_077 : 5929 * 6000 < 36 * 1000000 := by decide

/-- Thm 1, exact second-moment identity at (q, p, r) = (3, 7, 1):
    E||.||_2^2 = 2*2/(4*7) = 1/7. -/
theorem second_moment_q3_p7 : 1 * ((3 + 1) * 7 ^ 1) = 2 * (3 - 1) * 7 := by decide

/-- Thm 1 at (3, 13, 1): E||.||_2^2 = 1/13. -/
theorem second_moment_q3_p13 : 1 * ((3 + 1) * 13 ^ 1) = 2 * (3 - 1) * 13 := by decide

/-- Thm 1 at (5, 11, 1): E||.||_2^2 = 8/(6*11) = 4/33. -/
theorem second_moment_q5_p11 : 4 * ((5 + 1) * 11 ^ 1) = 2 * (5 - 1) * 33 := by decide

/-- Thm 1 at (5, 31, 1): E||.||_2^2 = 8/(6*31) = 4/93. -/
theorem second_moment_q5_p31 : 4 * ((5 + 1) * 31 ^ 1) = 2 * (5 - 1) * 93 := by decide

/-- Thm 1 at (7, 29, 1): E||.||_2^2 = 12/(8*29) = 3/58. -/
theorem second_moment_q7_p29 : 3 * ((7 + 1) * 29 ^ 1) = 2 * (7 - 1) * 58 := by decide

/-- Thm 1 at (11, 23, 1): E||.||_2^2 = 20/(12*23) = 5/69. -/
theorem second_moment_q11_p23 : 5 * ((11 + 1) * 23 ^ 1) = 2 * (11 - 1) * 69 := by decide

/-- Thm 1 at (13, 53, 1): E||.||_2^2 = 24/(14*53) = 12/371. -/
theorem second_moment_q13_p53 : 12 * ((13 + 1) * 53 ^ 1) = 2 * (13 - 1) * 371 := by decide

/-- Thm 1 at (3, 7, 3): E||.||_2^2 = 4/(4*343) = 1/343. -/
theorem second_moment_q3_p7_r3 : 1 * ((3 + 1) * 7 ^ 3) = 2 * (3 - 1) * 343 := by decide

/-- Lemma 2, overlap sum at (q, p, r) = (3, 7, 1):
    sum_O (1 - |<.,.>|^2) = (q-1)*p^r/q^2 = 14/9. -/
theorem overlap_sum_q3_p7 : 14 * (3 * 3) = (3 - 1) * 7 ^ 1 * 9 := by decide

/-- Lemma 2 at (3, 13, 1): overlap sum = 26/9. -/
theorem overlap_sum_q3_p13 : 26 * (3 * 3) = (3 - 1) * 13 ^ 1 * 9 := by decide

/-- Lemma 2 at (5, 11, 1): overlap sum = 44/25. -/
theorem overlap_sum_q5_p11 : 44 * (5 * 5) = (5 - 1) * 11 ^ 1 * 25 := by decide

/-- Lemma 2 at (5, 31, 1): overlap sum = 124/25. -/
theorem overlap_sum_q5_p31 : 124 * (5 * 5) = (5 - 1) * 31 ^ 1 * 25 := by decide

/-- Lemma 2 at (7, 29, 1): overlap sum = 174/49. -/
theorem overlap_sum_q7_p29 : 174 * (7 * 7) = (7 - 1) * 29 ^ 1 * 49 := by decide

/-- Lemma 2 at (11, 23, 1): overlap sum = 230/121. -/
theorem overlap_sum_q11_p23 : 230 * (11 * 11) = (11 - 1) * 23 ^ 1 * 121 := by decide

/-- Lemma 2 at (13, 53, 1): overlap sum = 636/169. -/
theorem overlap_sum_q13_p53 : 636 * (13 * 13) = (13 - 1) * 53 ^ 1 * 169 := by decide

/-- Fourth-moment bound (Thm 3, step (iii)) at (q, p, r) = (3, 7, 1):
    E[Y] <= 24(q-1)/(q*p^(3r)) = 48/1029 = 16/343. -/
theorem fourth_moment_bound_q3_p7 : 16 * (3 * 7 ^ 3) = 48 * 343 := by decide

/-- Fourth-moment bound at (5, 11, 1): 24*4/(5*11^3) = 96/6655. -/
theorem fourth_moment_bound_q5_p11 : 96 * (5 * 11 ^ 3) = 24 * (5 - 1) * 6655 := by decide
