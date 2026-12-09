/-
  Rank 71 core-Lean shadow — triangles in ER(q) exactly C(q+1,3);
  girth(ER(q)) = 3 for every q ≥ 2.
  BACKLOG.md §1C, Rank 71 (a) core shadow.
  Source: meyniel/analysis-meyniel-polarity.md §7.

  Core Lean 4.36.0, no imports. No `ring` / `linarith` / `nlinarith`,
  no `Nat.log`, no ordered-ring lemmas for ℚ.

  The source note states, for every prime power q, that the number of
  triangles in ER(q) is exactly C(q+1,3) = q(q−1)(q+1)/6, that no
  triangle contains an absolute point, and hence that girth(ER(q)) = 3
  for every q ≥ 2. The measured values are 1, 4, 10, 20, 56, 84, 120
  for q = 2, 3, 4, 5, 7, 8, 9.

  What is proved here: the seven concrete identities in the form
  q * (q − 1) * (q + 1) = 6 * <value>, in Nat arithmetic (multiplication
  form, avoiding division). What is NOT proved here: the general
  identity (needs the ER(q) graph, polarity, and the counting argument
  of §7) and the girth claim (needs a girth definition). Both are
  stated below as theorems with `sorry` + TODO over placeholder axioms.
-/

-- Data: the measured triangle counts (q, #triangles).
def triangleCountsMeasured : List (Nat × Nat) :=
  [(2, 1), (3, 4), (4, 10), (5, 20), (7, 56), (8, 84), (9, 120)]

-- The seven concrete identities, each by `decide`.
-- (Nat subtraction is truncated, but here q ≥ 2 so q − 1 is exact.)

theorem triangles_q2 : 2 * (2 - 1) * (2 + 1) = 6 * 1 := by decide
theorem triangles_q3 : 3 * (3 - 1) * (3 + 1) = 6 * 4 := by decide
theorem triangles_q4 : 4 * (4 - 1) * (4 + 1) = 6 * 10 := by decide
theorem triangles_q5 : 5 * (5 - 1) * (5 + 1) = 6 * 20 := by decide
theorem triangles_q7 : 7 * (7 - 1) * (7 + 1) = 6 * 56 := by decide
theorem triangles_q8 : 8 * (8 - 1) * (8 + 1) = 6 * 84 := by decide
theorem triangles_q9 : 9 * (9 - 1) * (9 + 1) = 6 * 120 := by decide

-- The same seven identities as one statement over the data table.
theorem triangles_measured_all :
    ∀ p ∈ triangleCountsMeasured,
      p.1 * (p.1 - 1) * (p.1 + 1) = 6 * p.2 := by decide

-- Small arithmetic among the measured values.
theorem triangles_increasing_2_9 : 1 < 4 ∧ 4 < 10 ∧ 10 < 20 ∧ 20 < 56 ∧
    56 < 84 ∧ 84 < 120 := by decide

-- The general triangle count and the girth claim, as stated in §7.
-- ER(q) (vertices, adjacency, absolute points) and girth are NOT
-- defined in core Lean (no finite-field geometry, no graph theory),
-- so they appear below as placeholder axioms. The `sorry`s mark the
-- unformalized counting argument of §7 (unique extension of a
-- non-absolute adjacent pair; q(q+1) edges incident with absolute
-- points; E_nonabs = q(q+1)(q−1)/2).

axiom triangleCountER : Nat → Nat
axiom girthER : Nat → Nat

-- Step-2 note: `Nat.choose` is Mathlib-only. The pure-combinatorics
-- half of `triangles_general` — C(q+1,3) * 6 = q(q−1)(q+1) — is
-- proved here for a local Pascal binomial `binom`, defined by the
-- Pascal recurrence (the standard definition of the binomial
-- coefficient). Linking it to ER(q) triangles is the geometric half,
-- still open in `triangles_ER_general` below.
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show binom n 0 + binom n 1 = n + 1
    rw [binom_zero_right, ih]
    omega

theorem binom_two_mul (n : Nat) (hn : 1 ≤ n) : binom n 2 * 2 = n * (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have ih' := ih (by omega)
      have h1 := binom_one (m + 1)
      show (binom (m + 1) 1 + binom (m + 1) 2) * 2 = (m + 1 + 1) * (m + 1 + 1 - 1)
      rw [h1]
      have hm : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hm]
      have h2 : (m + 1 + binom (m + 1) 2) * 2
          = 2 * (m + 1) + binom (m + 1) 2 * 2 := by omega
      rw [h2, ih']
      have hm2 : (m + 1) - 1 = m := by omega
      rw [hm2]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

theorem binom_three_mul_aux (m : Nat) :
    binom (m + 2) 3 * 6 = (m + 2) * (m + 2 - 1) * (m + 2 - 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h2 := binom_two_mul (m + 2) (by omega)
    show (binom (m + 2) 2 + binom (m + 2) 3) * 6
        = (m + 2 + 1) * (m + 2 + 1 - 1) * (m + 2 + 1 - 2)
    have hr1 : m + 2 + 1 - 1 = m + 2 := by omega
    have hr2 : m + 2 + 1 - 2 = m + 1 := by omega
    rw [hr1, hr2]
    have h3 : (binom (m + 2) 2 + binom (m + 2) 3) * 6
        = binom (m + 2) 2 * 6 + binom (m + 2) 3 * 6 := by omega
    rw [h3, ih]
    have h4 : binom (m + 2) 2 * 6 = 3 * ((m + 2) * (m + 2 - 1)) := by omega
    rw [h4]
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 2 - 2 = m := by omega
    rw [e1, e2]
    -- Goal (X := (m+2)*(m+1)): 3 * X + X * m = (m+2+1) * (m+2) * (m+1).
    -- Factor the right side instead of expanding to monomials (omega
    -- cannot see that (m*m)*m, (2*m)*m and (m*2)*m are the same atom).
    have key : (m + 2 + 1) * ((m + 2) * (m + 1))
        = (m + 2) * (m + 1) * m + 3 * ((m + 2) * (m + 1)) := by
      rw [show m + 2 + 1 = m + 1 + 2 from by omega, Nat.add_mul,
        Nat.mul_comm (m + 1) ((m + 2) * (m + 1)),
        Nat.mul_add ((m + 2) * (m + 1)) m 1, Nat.mul_one]
      omega
    rw [Nat.mul_assoc (m + 2 + 1) (m + 2) (m + 1), key]
    omega

theorem binom_three_mul (n : Nat) (hn : 2 ≤ n) :
    binom n 3 * 6 = n * (n - 1) * (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact binom_three_mul_aux m

theorem triangles_general (q : Nat) (hq : 2 ≤ q) :
    binom (q + 1) 3 * 6 = q * (q - 1) * (q + 1) := by
  have h := binom_three_mul (q + 1) (by omega)
  have hq1 : q + 1 - 1 = q := by omega
  have hq2 : q + 1 - 2 = q - 1 := by omega
  rw [hq1, hq2] at h
  have hcomm : (q + 1) * q * (q - 1) = q * (q - 1) * (q + 1) := by
    rw [Nat.mul_comm (q + 1) q, Nat.mul_assoc, Nat.mul_comm (q + 1) (q - 1),
      Nat.mul_assoc]
  rw [hcomm] at h
  exact h
theorem triangles_ER_general (q : Nat) (hq : 2 ≤ q) :
    triangleCountER q * 6 = q * (q - 1) * (q + 1) := by
  sorry -- TODO (step 2): needs the ER(q) graph and the §7 counting
        -- argument (unique extension; no triangle contains an absolute
        -- point). Mathlib-scale; not a core-Lean shadow.
theorem girth_ER (q : Nat) (hq : 2 ≤ q) : girthER q = 3 := by
  sorry -- TODO (step 2): needs the ER(q) graph, a girth definition,
        -- the triangle count above (girth ≤ 3) and C₄-freeness /
        -- no 2-cycles (girth ≥ 3). The coordinate points (1,0,0),
        -- (0,1,0), (0,0,1) are pairwise orthogonal in every
        -- characteristic, giving the triangle directly.
