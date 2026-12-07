/-
  lean-lrep/Fib.lean

  The Fibonacci dimensions of the fusion-tree basis used in the
  (L-rep) small-instance test (see analysis-jones-r1-lrep-small.md,
  appendix A).

  The Fibonacci (Jones) braid representation of B_m at t = e^{2 pi i / 5}
  acts on the space of fusion trees: basis states are tuples
  (a_1, ..., a_{m-1}) in {0, 1} with no two consecutive 0s and with
  a_1 = a_{m-1} = 1.  The number of such states is Fib(m - 1).

  We formalise the counting.  `endCounts k` is the pair
  (number of binary strings of length k with no two consecutive 0s,
   following a 1, and ending in 1 ;
   same, ending in 0).
  Appending a 1 to any string gives a string ending in 1, and
  appending a 0 to a string ending in 1 gives a string ending in 0,
  so the pair satisfies the Fibonacci recurrence, and
  `endCounts k = (fib (k+1), fib k)` for k >= 1.  The dimension of
  the representation of B_m is the number of such strings of length
  m - 1 with first entry fixed to 1 and last entry 1, i.e.
  `(endCounts (m-2)).1 = fib (m-1)`.

  Core Lean 4.36.0 only.  No Mathlib, no sorry.
-/

/-- The Fibonacci sequence, Fib 0 = 0, Fib 1 = 1. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Pair count: number of binary strings of length `k` with no two
    consecutive zeros, following a 1, ending in 1 (first component)
    and ending in 0 (second component). -/
def endCounts : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (1, 1)
  | k + 2 => ((endCounts (k + 1)).1 + (endCounts (k + 1)).2,
              (endCounts (k + 1)).1)

/-- The pair count is the Fibonacci pair. -/
theorem endCounts_eq : ∀ k, endCounts (k + 1) = (fib (k + 2), fib (k + 1)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    -- endCounts (k+2) = (endCounts (k+1).1 + endCounts (k+1).2,
    --                    endCounts (k+1).1)
    --                = (fib (k+2) + fib (k+1), fib (k+2))
    --                = (fib (k+3), fib (k+2))
    have h : endCounts (k + 2)
        = ((endCounts (k + 1)).1 + (endCounts (k + 1)).2,
           (endCounts (k + 1)).1) := rfl
    rw [h, ih]
    have hfib : fib (k + 3) = fib (k + 1) + fib (k + 2) := rfl
    show (fib (k + 2) + fib (k + 1), fib (k + 2)) = (fib (k + 3), fib (k + 2))
    rw [hfib, Nat.add_comm]

/-- Dimension of the fusion-tree basis for B_m: the number of binary
    strings of length m - 1 with no two consecutive 0s, first entry 1
    and last entry 1, is `fib (m - 1)`.  Stated for the values used in
    the test (m = 4, 6, 8, 10, 12) as the count of length-(m-2)
    strings following a 1 and ending in 1. -/
theorem dim_B4 : (endCounts 2).1 = 2 := rfl
theorem dim_B6 : (endCounts 4).1 = 5 := rfl
theorem dim_B8 : (endCounts 6).1 = 13 := rfl
theorem dim_B10 : (endCounts 8).1 = 34 := rfl
theorem dim_B12 : (endCounts 10).1 = 89 := rfl

/-- The same dimensions as Fibonacci numbers. -/
theorem dim_B4_fib : fib 3 = 2 := rfl
theorem dim_B6_fib : fib 5 = 5 := rfl
theorem dim_B8_fib : fib 7 = 13 := rfl
theorem dim_B10_fib : fib 9 = 34 := rfl
theorem dim_B12_fib : fib 11 = 89 := rfl

/-- Fibonacci numbers are positive from Fib 1 on. -/
theorem fib_pos : ∀ n, 0 < fib (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have h : fib (n + 2) = fib n + fib (n + 1) := rfl
    rw [h]
    omega

/-- The representation is nontrivial: the dimension is positive. -/
theorem dim_pos : ∀ m, 2 ≤ m → 0 < fib (m - 1) := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m =>
      have h : fib (m + 1 + 1 - 1) = fib (m + 1) := rfl
      rw [h]
      exact fib_pos m
