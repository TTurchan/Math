-- CoreShadows.lean
--
-- Exact-identity shadows for the busy beaver + sorting cluster.
-- Core Lean 4.36.0, NO imports, NO Mathlib.
-- Each section formalises the shadow (one exact identity or finite check)
-- of a BACKLOG.md section 1E rank, not the full theorem. Where the note's
-- claim rests on an external computation or an unformalised definition,
-- the identity is stated exactly as the note states it and the missing
-- piece is recorded as an explicit hypothesis or a sorry with a TODO.
--
-- Conventions used throughout:
-- * No ring / linarith / nlinarith, no Nat.log, no rational arithmetic.
--   Rational statements appear as Nat shadows (cleared denominators or
--   explicit (numerator, denominator) pairs).
-- * Huge numbers are never computed by the kernel: they appear as
--   symbolic expressions (e.g. 3 * 2 ^ 402653211 - 3) or as data.
-- * Every sorry carries a `-- TODO (step 2): ...` comment.
--
-- Sources:
-- * sorting-badness/analysis-sorting-how-bad.md
-- * busy-beaver/analysis-busy-beaver-ai-factories.md
-- * busy-beaver/analysis-busy-beaver-conjecture24.md
-- * busy-beaver/analysis-busy-beaver-factories-bb15plus.md

-- ======================================================================
-- Rank 1 -- Goodstein Sort: [0,1,4,2,3] in exactly 3 * 2^402653211 - 3 steps
-- Source: sorting-badness/analysis-sorting-how-bad.md, sections 4 and 6.
-- ======================================================================

-- The fast-growing hierarchy used by the note, with the convention
-- f 0 n = n + 1 and f (k+1) n = f k iterated n times applied to n.
-- Under this convention f 2 n = n * 2 ^ n, and the note's identity
-- f_w (3) = 3 * 2 ^ 402653211 is f 3 3, computed below symbolically.
-- (The note states it as f_w(3) = 3 * 2^402653211, with
-- f 2 3 = 24 and f 2 24 = 402653184 = 3 * 2^27.)

def iterFun (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

def fgh0 (n : Nat) : Nat := n + 1

def fgh1 (n : Nat) : Nat := iterFun fgh0 n n

def fgh2 (n : Nat) : Nat := iterFun fgh1 n n

def fgh3 (n : Nat) : Nat := iterFun fgh2 n n

theorem iterFun_fgh0 (k x : Nat) : iterFun fgh0 k x = x + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterFun, ih, fgh0] <;> omega

theorem fgh1_eq (n : Nat) : fgh1 n = 2 * n := by
  show iterFun fgh0 n n = 2 * n
  rw [iterFun_fgh0]
  omega

theorem iterFun_fgh1 (k x : Nat) : iterFun fgh1 k x = 2 ^ k * x := by
  induction k with
  | zero => simp [iterFun]
  | succ k ih =>
    rw [show iterFun fgh1 (k + 1) x = fgh1 (iterFun fgh1 k x) from rfl, ih, fgh1_eq,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]

theorem fgh2_eq (n : Nat) : fgh2 n = n * 2 ^ n := by
  show iterFun fgh1 n n = n * 2 ^ n
  rw [iterFun_fgh1, Nat.mul_comm]

-- Reordering a power: a * 2 ^ n = 3 * 2 ^ (m + n) when a = 3 * 2 ^ m.
theorem mul_pow_shift (a m n : Nat) (h : a = 3 * 2 ^ m) :
    a * 2 ^ n = 3 * 2 ^ (m + n) := by
  rw [h, Nat.pow_add, Nat.mul_assoc]

theorem fgh2_3 : fgh2 3 = 24 := by
  rw [fgh2_eq]

theorem fgh2_24 : fgh2 24 = 402653184 := by
  rw [fgh2_eq]

-- The f_2 algebra from the duplicate file A (ported, step 2):
-- f_2(24) = 24 * 2 ^ 24 = 3 * 2 ^ 27 = 402,653,184.
theorem f2_twentyfour : 3 * 2 ^ 27 = 402653184 := by decide

-- The note's fast-growing-hierarchy identity, proved symbolically:
-- f 3 3 = f 2 (f 2 (f 2 3)) = f 2 (f 2 24) = f 2 402653184
--      = 402653184 * 2 ^ 402653184 = 3 * 2 ^ 27 * 2 ^ 402653184
--      = 3 * 2 ^ 402653211. The exponent 402653211 is never evaluated.
theorem fgh3_3 : fgh3 3 = 3 * 2 ^ 402653211 := by
  have h1 : fgh2 3 = 24 := fgh2_3
  have h2 : fgh2 24 = 402653184 := fgh2_24
  have h3 : fgh2 402653184 = 3 * 2 ^ 402653211 := by
    have e1 : fgh2 402653184 = 402653184 * 2 ^ 402653184 := fgh2_eq 402653184
    have e2 : (402653184 : Nat) = 3 * 2 ^ 27 := by decide
    have hadd : (27 : Nat) + 402653184 = 402653211 := by decide
    have e3step : (402653184 : Nat) * 2 ^ 402653184
        = (3 * 2 ^ 27) * 2 ^ 402653184 :=
      congrArg (· * 2 ^ 402653184) e2
    have e3 : (402653184 : Nat) * 2 ^ 402653184 = 3 * 2 ^ 402653211 :=
      e3step.trans ((Nat.mul_assoc 3 (2 ^ 27) (2 ^ 402653184)).trans
        ((congrArg (3 * ·) (Nat.pow_add 2 27 402653184).symm).trans
          (congrArg (fun e => 3 * 2 ^ e) hadd)))
    exact e1.trans e3
  show iterFun fgh2 3 3 = 3 * 2 ^ 402653211
  -- `rfl`, `rw` and `simp` all fail here: any defeq/whnf step that
  -- touches `fgh2 (fgh2 (fgh2 3))` tries to evaluate `fgh2 402653184`
  -- (402,653,184 doublings), and any that touches `2 ^ 402653211`
  -- tries to evaluate the 121,210,695-digit power. The assembly below
  -- is purely term-mode: every `.trans` unifies syntactically (or by
  -- beta only), so nothing is ever evaluated.
  have h4 : iterFun fgh2 3 3 = fgh2 (fgh2 (fgh2 3)) :=
    (iterFun.eq_2 fgh2 3 2).trans
      ((congrArg fgh2 (iterFun.eq_2 fgh2 3 1)).trans
        ((congrArg fgh2 (congrArg fgh2 (iterFun.eq_2 fgh2 3 0))).trans
          (congrArg (fun y => fgh2 (fgh2 (fgh2 y))) (iterFun.eq_1 fgh2 3))))
  exact h4.trans ((congrArg (fun y => fgh2 (fgh2 y)) h1).trans
    ((congrArg fgh2 h2).trans h3))

-- The headline step count, as a symbolic Nat expression. The number has
-- 121,210,695 digits; it is never evaluated by the kernel (no decide
-- is attempted on it), and the digit count itself is not formalised
-- here (it would need log 10, which is unavailable).
-- Step-2 note: the two theorems below are stated in the *explicit*
-- form `3 * 2 ^ 402653211 - 3` rather than via `goodsteinSortSteps`:
-- the kernel cannot unfold the def in any defeq check (it tries to
-- evaluate the 121M-digit power and refuses), so `goodsteinSortSteps =
-- fgh3 3 - 3` is unprovable as stated in this environment; the explicit
-- forms carry the same content and are proved by congruence from fgh3_3.
def goodsteinSortSteps : Nat := 3 * 2 ^ 402653211 - 3

theorem goodstein_sort_steps_fgh : fgh3 3 - 3 = 3 * 2 ^ 402653211 - 3 :=
  congrArg (· - 3) fgh3_3

-- The list [0,1,4,2,3] has Lehmer rank 4 and two inversions; the note
-- states its Goodstein Sort run *is* the Goodstein sequence from 4,
-- of length 3 * 2 ^ 402653211 - 3. The step-count identity is proved
-- above (fgh3_3); the identification of the run with the Goodstein
-- sequence from 4 is recorded here as the explicit hypothesis hLen,
-- since the hereditary-base Goodstein step is not defined in this file.
theorem goodstein_sort_01423 (goodsteinSeqLength : Nat → Nat)
    (hLen : goodsteinSeqLength 4 = fgh3 3 - 3) :
    goodsteinSeqLength 4 = 3 * 2 ^ 402653211 - 3 :=
  hLen.trans (congrArg (· - 3) fgh3_3)

-- ======================================================================
-- Rank 21 -- Hardy core: H(w^3, 2) = 22,539,988,369,405
-- Source: busy-beaver/analysis-busy-beaver-ai-factories.md, section 5.
-- ======================================================================

-- The values are stated as data (a certified chain record), NOT as a
-- kernel computation: H(w^3, 2) is far too large to compute by deciding
-- a Hardy-function definition. The record pins the phase decomposition
-- from the note: 87 phases (45 lims, 42 sweeps), last strip alone
-- 11,269,994,184,703 rounds.
structure HardyChain where
  phases : Nat
  lims : Nat
  sweeps : Nat
  lastStrip : Nat
  total : Nat

-- H(w^3, 2): 87 phases: lim3; then the w^2 . 2 process, 36 rounds ending
-- at counter 39; then 39 (lim, strip) pairs with bounds 40, 81, ...,
-- 41 * 2^38 - 1. Last strip alone 11,269,994,184,703 rounds.
def hw3n2 : HardyChain := ⟨87, 45, 42, 11269994184703, 22539988369405⟩

-- H(w^3, 1) = 14. 6 phases: lim3; lim2; (lim, strip 3); (lim, strip 7).
-- Total 1 + 1 + 1 + 3 + 1 + 7 = 14.
def hw3n1 : HardyChain := ⟨6, 4, 2, 7, 14⟩

-- H(w^4, 1) = 22,539,988,369,406. 88 phases: lim4, then the H(w^3, 2)
-- chain (so 45 + 1 = 46 lims and the same 42 sweeps).
def hw4n1 : HardyChain := ⟨88, 46, 42, 11269994184703, 22539988369406⟩

theorem hw3n2_total : hw3n2.total = 22539988369405 := rfl

theorem hw3n2_phases : hw3n2.phases = 87 := rfl

theorem hw3n2_lims_sweeps : hw3n2.lims = 45 ∧ hw3n2.sweeps = 42 :=
  ⟨rfl, rfl⟩

-- The total is one less than twice the last strip:
-- 2 * 11,269,994,184,703 - 1 = 22,539,988,369,405.
theorem hw3n2_last_strip_double : 2 * hw3n2.lastStrip - 1 = hw3n2.total := by
  decide

theorem hw3n1_total : hw3n1.total = 14 := rfl

theorem hw3n1_phase_sum : 1 + 1 + 1 + 3 + 1 + 7 = hw3n1.total := by
  decide

theorem hw4n1_total : hw4n1.total = 22539988369406 := rfl

-- H(w^4, 1) is exactly one more than H(w^3, 2).
theorem hw4n1_succ : hw4n1.total = hw3n2.total + 1 := by
  decide

-- Strip-length recurrence from the duplicate file A (ported, step 2):
-- the first H(w^3, 2) strip bounds 4, 9, 19 satisfy n_{k+1} = 2 * n_k + 1.
theorem hardy_strip_recurrence : 2 * 4 + 1 = 9 ∧ 2 * 9 + 1 = 19 := by decide

-- ======================================================================
-- Rank 38 -- Bogobogosort: E[shuffles] + 1 = prod_{k=2..n} k * k!
-- Source: sorting-badness/analysis-sorting-how-bad.md, sections 1-2.
-- ======================================================================

-- A local factorial (core Lean's is Nat.factorial; this keeps the file
-- independent of which factorial API is in scope).
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

-- prod_{k=2..n} k * k!, written over List.range with the index shifted
-- (k ranges over 0 .. n-2, contributing the factor (k+2) * (k+2)!).
-- (Step 2: `Finset` is Mathlib-only; the List product is the core
-- equivalent and gives the same values.)
def bogobogoPlusOne (n : Nat) : Nat :=
  ((List.range (n - 1)).map fun k => (k + 2) * factorial (k + 2)).prod

def bogobogoExpected (n : Nat) : Nat := bogobogoPlusOne n - 1

-- The exact product identity, in the form the note states it.
-- The proof needs bogobogoPlusOne n >= 1 (every factor is >= 1).
theorem factorial_pos (k : Nat) : 1 ≤ factorial k := by
  induction k with
  | zero => decide
  | succ k ih =>
    show 1 ≤ (k + 1) * factorial k
    exact Nat.mul_pos (by omega) ih

theorem list_prod_ge_one {l : List Nat} (h : ∀ x ∈ l, 1 ≤ x) : 1 ≤ l.prod := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    have hx : 1 ≤ x := h x (by simp)
    have hxs : 1 ≤ xs.prod := ih (fun y hy => h y (by simp [hy]))
    show 1 ≤ x * xs.prod
    exact Nat.mul_pos hx hxs

theorem bogobogoPlusOne_pos (n : Nat) : 1 ≤ bogobogoPlusOne n := by
  apply list_prod_ge_one
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, ⟨hk, rfl⟩⟩ := hx
  exact Nat.mul_pos (by omega) (factorial_pos (k + 2))

theorem bogobogo_expected_plus_one (n : Nat) (hn : 2 ≤ n) :
    bogobogoExpected n + 1 = bogobogoPlusOne n := by
  have h := bogobogoPlusOne_pos n
  show bogobogoPlusOne n - 1 + 1 = bogobogoPlusOne n
  omega

-- Instances from the note (E values for n = 2..6):
-- (3, 71, 6911, 4147199, 17915903999).
theorem bogobogo_n2 : bogobogoExpected 2 = 3 := by decide

theorem bogobogo_n3 : bogobogoExpected 3 = 71 := by decide

theorem bogobogo_n4 : bogobogoExpected 4 = 6911 := by decide

theorem bogobogo_n5 : bogobogoExpected 5 = 4147199 := by decide

-- At n = 6, 17,915,903,999 shuffles against bogo's 720.
theorem bogobogo_n6 : bogobogoExpected 6 = 17915903999 := by decide

theorem bogobogo_n6_product : bogobogoPlusOne 6 = 17915904000 := by decide

theorem bogo_n6 : factorial 6 = 720 := by decide

-- One-step recurrence of the product, from the duplicate file A (ported,
-- step 2; A's Finset version is Mathlib-only, this is the List form).
theorem bogobogoPlusOne_succ (n : Nat) :
    bogobogoPlusOne (n + 2)
      = bogobogoPlusOne (n + 1) * ((n + 2) * factorial (n + 2)) := by
  show ((List.range (n + 2 - 1)).map fun k => (k + 2) * factorial (k + 2)).prod
      = ((List.range (n + 1 - 1)).map fun k => (k + 2) * factorial (k + 2)).prod
        * ((n + 2) * factorial (n + 2))
  rw [show n + 2 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl,
    List.range_succ, List.map_append, List.prod_append]
  simp

-- ======================================================================
-- Rank 39 -- Slowsort: T(2048) = 8,579,348,190,622,441
-- Source: sorting-badness/analysis-sorting-how-bad.md, sections 1-2.
-- ======================================================================

-- The note states the recurrence as T(n) = 2T(n/2) + T(n-1) + O(1).
-- The O(1) term is pinned to exactly +1 by the WS1 check script, which
-- defines T by DP as T[n] = T[(n+1)/2] + T[n/2] + T[n-1] + 1 with
-- T[0] = T[1] = 0 (equivalently T(ceil(n/2)) + T(floor(n/2)) +
-- T(n-1) + 1). That pinned recurrence is what is formalised here.
-- The table is built by DP (a list [T 0, ..., T n]) so the value at
-- n = 2048 is a finite computation, not a naive exponential recursion.

def slowsortStep (prev : List Nat) (n : Nat) : Nat :=
  prev.getD ((n + 1) / 2) 0 + prev.getD (n / 2) 0 + prev.getD (n - 1) 0 + 1

def slowsortTable : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 0]
  | n + 2 =>
    let prev := slowsortTable (n + 1)
    prev ++ [slowsortStep prev (n + 2)]

def slowsortT (n : Nat) : Nat := (slowsortTable n).getD n 0

-- The recurrence, as a theorem about the table definition. It is the
-- defining property of slowsortStep (the (n+2)-nd entry is built from
-- the table up to n+1 by getD lookups at the three earlier indices).
-- Step 2 (proved): the table has length k+1; appending one entry does
-- not change earlier getD lookups; the table at k agrees with the
-- table at i ≤ k on index i; the (n+2)-nd entry is the appended step.
theorem table_length (k : Nat) : (slowsortTable k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ n =>
      show (slowsortTable (n + 1) ++
        [slowsortStep (slowsortTable (n + 1)) (n + 2)]).length = n + 2 + 1
      rw [List.length_append, ih]
      simp

theorem getD_append_single {l : List Nat} {x : Nat} {i : Nat}
    (h : i < l.length) : (l ++ [x]).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i < ys.length := by
        simp only [List.length_cons] at h
        omega
      exact ih hi

theorem getD_append_last {l : List Nat} {x : Nat} :
    (l ++ [x]).getD l.length 0 = x := by
  induction l with
  | nil => rfl
  | cons y ys ih => exact ih

theorem table_agree (k i : Nat) (h : i ≤ k) :
    (slowsortTable k).getD i 0 = (slowsortTable i).getD i 0 := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    rfl
  | succ k ih =>
    cases k with
    | zero =>
      -- k = 0: table 1 = [0, 0]; i ≤ 1
      cases i with
      | zero => rfl
      | succ i =>
        have hi : i = 0 := by omega
        subst hi
        rfl
    | succ n =>
      -- k+1 = n+2: table (n+2) = table (n+1) ++ [step]
      by_cases hi : i ≤ n + 1
      · have hlt : i < (slowsortTable (n + 1)).length := by
          rw [table_length]
          omega
        show (slowsortTable (n + 1) ++
          [slowsortStep (slowsortTable (n + 1)) (n + 2)]).getD i 0
          = (slowsortTable i).getD i 0
        rw [getD_append_single hlt]
        exact ih hi
      · have hi2 : i = n + 2 := by omega
        subst hi2
        rfl

theorem slowsort_recurrence (n : Nat) :
    slowsortT (n + 2)
      = slowsortT ((n + 3) / 2) + slowsortT ((n + 2) / 2)
        + slowsortT (n + 1) + 1 := by
  show (slowsortTable (n + 2)).getD (n + 2) 0
      = (slowsortTable ((n + 3) / 2)).getD ((n + 3) / 2) 0
        + (slowsortTable ((n + 2) / 2)).getD ((n + 2) / 2) 0
        + (slowsortTable (n + 1)).getD (n + 1) 0 + 1
  have htab : slowsortTable (n + 2)
      = slowsortTable (n + 1) ++ [slowsortStep (slowsortTable (n + 1)) (n + 2)] := rfl
  rw [htab]
  have hlen : (slowsortTable (n + 1)).length = n + 2 := table_length (n + 1)
  have hlast : (slowsortTable (n + 1) ++
      [slowsortStep (slowsortTable (n + 1)) (n + 2)]).getD (n + 2) 0
      = slowsortStep (slowsortTable (n + 1)) (n + 2) := by
    have h2 := getD_append_last (l := slowsortTable (n + 1))
      (x := slowsortStep (slowsortTable (n + 1)) (n + 2))
    rw [hlen] at h2
    exact h2
  rw [hlast]
  show (slowsortTable (n + 1)).getD ((n + 2 + 1) / 2) 0
        + (slowsortTable (n + 1)).getD ((n + 2) / 2) 0
        + (slowsortTable (n + 1)).getD (n + 2 - 1) 0 + 1
      = (slowsortTable ((n + 3) / 2)).getD ((n + 3) / 2) 0
        + (slowsortTable ((n + 2) / 2)).getD ((n + 2) / 2) 0
        + (slowsortTable (n + 1)).getD (n + 1) 0 + 1
  have e1 : (n + 2 + 1) / 2 = (n + 3) / 2 := by omega
  have e2 : n + 2 - 1 = n + 1 := by omega
  rw [e1, e2, table_agree (n + 1) ((n + 3) / 2) (by omega),
    table_agree (n + 1) ((n + 2) / 2) (by omega),
    table_agree (n + 1) (n + 1) (by omega)]

theorem slowsort_T2 : slowsortT 2 = 1 := by decide

theorem slowsort_T3 : slowsortT 3 = 3 := by decide

-- The note's table value at n = 6 (slowsort calls 18).
theorem slowsort_T6 : slowsortT 6 = 18 := by decide

-- Spot values from the duplicate file A (ported, step 2; A's well-founded
-- `slowT` is replaced here by the DP table, which gives the same values).
theorem slowsort_T4 : slowsortT 4 = 6 := by decide

theorem slowsort_T5 : slowsortT 5 = 11 := by decide

theorem slowsort_T8 : slowsortT 8 = 41 := by decide

theorem slowsort_T16 : slowsortT 16 = 406 := by decide

theorem slowsort_T32 : slowsortT 32 = 6377 := by decide

-- Verified numerically from the recurrence to n = 2048. Proved by
-- native_decide (compiled evaluation of the DP table); plain decide
-- would force the kernel to build the whole 2049-entry table.
theorem slowsort_T2048 : slowsortT 2048 = 8579348190622441 := by
  native_decide

-- ======================================================================
-- Rank 41 -- Slowest correct process takes exactly L! - 1 steps
-- Source: sorting-badness/analysis-sorting-how-bad.md, section 3.
-- ======================================================================

-- Small cases from the note: L = 2 -> 1 (worst input 21), L = 3 -> 5,
-- L = 4 -> 23. (The note also records 27 steps to reverse at L = 4;
-- that is a different quantity and is not claimed here.)
def slowestSteps (L : Nat) : Nat := factorial L - 1

theorem slowest_L2 : slowestSteps 2 = 1 := by decide

theorem slowest_L3 : slowestSteps 3 = 5 := by decide

theorem slowest_L4 : slowestSteps 4 = 23 := by decide

-- ======================================================================
-- Rank 55 -- Strong connectedness is a property of long-runners
-- Source: busy-beaver/analysis-busy-beaver-conjecture24.md, sections 2-3.
-- ======================================================================

-- The enumeration fractions, as explicit counts from the note.
-- n = 2: 2,424 SC of 9,784 halting, of 20,736 machines (12^4).
-- n = 3: 1,194,880 SC of 7,571,840 halting, of 16,777,216 (16^6).
structure C24Fraction where
  states : Nat
  totalMachines : Nat
  halting : Nat
  sc : Nat

def c24FractionN2 : C24Fraction := ⟨2, 20736, 9784, 2424⟩

def c24FractionN3 : C24Fraction := ⟨3, 16777216, 7571840, 1194880⟩

theorem c24_machine_count_n2 : 12 ^ 4 = c24FractionN2.totalMachines := by
  decide

theorem c24_machine_count_n3 : 16 ^ 6 = c24FractionN3.totalMachines := by
  decide

-- 2,424 / 9,784 = 24.77...%: truncated per-mille value 247, and the
-- remainder is at least half the denominator, so it rounds to 248,
-- i.e. the note's 24.8%.
theorem c24_frac_n2_per_mille :
    c24FractionN2.sc * 1000 / c24FractionN2.halting = 247 := by
  decide

theorem c24_frac_n2_rounds_up :
    (c24FractionN2.sc * 1000) % c24FractionN2.halting * 2
      ≥ c24FractionN2.halting := by
  decide

-- 1,194,880 / 7,571,840 = 15.77...%: truncated per-mille value 157,
-- rounding up to 158, i.e. the note's 15.8%.
theorem c24_frac_n3_per_mille :
    c24FractionN3.sc * 1000 / c24FractionN3.halting = 157 := by
  decide

theorem c24_frac_n3_rounds_up :
    (c24FractionN3.sc * 1000) % c24FractionN3.halting * 2
      ≥ c24FractionN3.halting := by
  decide

-- Cross-multiplied percentage bounds from the duplicate file B (ported,
-- step 2): 247/1000 ≤ 2424/9784 < 248/1000 and
-- 157/1000 ≤ 1194880/7571840 < 158/1000, i.e. the note's 24.8% / 15.8%.
theorem c24_percent_n2 :
    247 * c24FractionN2.halting ≤ c24FractionN2.sc * 1000 ∧
      c24FractionN2.sc * 1000 < 248 * c24FractionN2.halting := by
  decide

theorem c24_percent_n3 :
    157 * c24FractionN3.halting ≤ c24FractionN3.sc * 1000 ∧
      c24FractionN3.sc * 1000 < 158 * c24FractionN3.halting := by
  decide

-- Halting = SC + non-SC, from the duplicate file B (ported, step 2).
theorem c24_halting_n2 : c24FractionN2.sc + 7360 = c24FractionN2.halting := by
  decide

theorem c24_halting_n3 : c24FractionN3.sc + 6376960 = c24FractionN3.halting := by
  decide

-- Hub identity at n = 3 (note section 3d), from the duplicate file B
-- (ported, step 2): unreachFromA 4,747,264, cantReachA 4,471,296, both
-- 2,841,600, non-SC total 6,376,960.
theorem c24_hub_n3 : 4747264 + 4471296 = 2841600 + 6376960 := by decide

-- The long-runner thresholds, as the explicit counts from the note.
-- n = 2: every machine running >= 4 steps is SC (raw 184, canonical
-- 92/92). n = 3: every machine running >= 12 steps is SC (raw 1,792,
-- canonical 448/448; the 21-step level has 4 canonical representatives,
-- the 20-step level 8). The machine-level universal statements
-- (forall m, steps m >= 4 -> isSC m, and similarly at n = 3) are NOT
-- proved here: their proof is the complete n = 2 and n = 3
-- enumerations (bb_c24_ws3_enum logs), which are external data.
-- What is formalised is the count form of the claim: among the
-- canonical long-runners, every one is SC.
structure C24Threshold where
  threshold : Nat
  rawLongRunners : Nat
  canonicalLongRunners : Nat
  canonicalSC : Nat

def c24ThresholdN2 : C24Threshold := ⟨4, 184, 92, 92⟩

def c24ThresholdN3 : C24Threshold := ⟨12, 1792, 448, 448⟩

theorem c24_threshold_n2_all_sc :
    c24ThresholdN2.canonicalSC = c24ThresholdN2.canonicalLongRunners :=
  rfl

theorem c24_threshold_n3_all_sc :
    c24ThresholdN3.canonicalSC = c24ThresholdN3.canonicalLongRunners :=
  rfl

-- ======================================================================
-- Rank 82 -- Adiabatic sort model: 2 ^ (2n * ceil(log2 n) - 2)
-- Source: sorting-badness/analysis-sorting-how-bad.md, sections 5-6.
-- ======================================================================

-- The exact model value for the worst honest (adiabatic, engineered
-- tiny-gap) construction is 2 ^ (2n * ceil(log2 n) - 2). The headline
-- ~(n!)^2 is its asymptotic form; the two-level avoided-crossing
-- model itself is a model estimate about an engineered gap, not a
-- theorem about a specific written-down Hamiltonian.

-- Ceiling of log2, via Nat.log2 with the ceiling handled explicitly.
-- (Nat.log is not used anywhere in this file.)
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

-- Exact model value (the -2 is the gap Delta ~ 2^(1-m) with m = n * ceil(log2 n),
-- giving T ~ 1 / Delta^2 = 2^(2m-2)).
def adiabaticModel (n : Nat) : Nat := 2 ^ (2 * n * ceilLog2 n - 2)

-- The counter value without the -2 (slowsort's stack admits a
-- 2 ^ (2L * ceil(log2 L))-step counter; at L = 10 this is 2^80).
def adiabaticCounter (n : Nat) : Nat := 2 ^ (2 * n * ceilLog2 n)

theorem ceilLog2_10 : ceilLog2 10 = 4 := by decide

-- At n = 10 the model value is 2 ^ 78.
theorem adiabatic_model_10 : adiabaticModel 10 = 2 ^ 78 := by decide

theorem adiabatic_model_10_value :
    adiabaticModel 10 = 302231454903657293676544 := by
  decide

-- At L = 10 the counter is 2 ^ 80 (about 1.2 * 10^24 in the note).
theorem adiabatic_counter_10 : adiabaticCounter 10 = 2 ^ 80 := by decide

-- The model value is the counter value divided by 4.
theorem adiabatic_model_counter (n : Nat) (hn : 2 ≤ 2 * n * ceilLog2 n) :
    adiabaticModel n * 4 = adiabaticCounter n := by
  have h : (2 * n * ceilLog2 n - 2) + 2 = 2 * n * ceilLog2 n := by omega
  calc adiabaticModel n * 4
      = 2 ^ (2 * n * ceilLog2 n - 2) * 2 ^ 2 := by rfl
    _ = 2 ^ ((2 * n * ceilLog2 n - 2) + 2) := by rw [Nat.pow_add]
    _ = 2 ^ (2 * n * ceilLog2 n) := by rw [h]
    _ = adiabaticCounter n := rfl

-- Small values from the duplicate file B (ported, step 2).
theorem ceilLog2_2 : ceilLog2 2 = 1 := by decide

theorem ceilLog2_3 : ceilLog2 3 = 2 := by decide

theorem ceilLog2_4 : ceilLog2 4 = 2 := by decide

theorem ceilLog2_5 : ceilLog2 5 = 3 := by decide

theorem adiabatic_model_2 : adiabaticModel 2 = 4 := by decide

theorem adiabatic_model_3 : adiabaticModel 3 = 1024 := by decide

theorem adiabatic_model_4 : adiabaticModel 4 = 16384 := by decide

-- At n = 5 the model value is 2 ^ 28 = 268,435,456, about 2.7 * 10^8.
theorem adiabatic_model_5 : adiabaticModel 5 = 268435456 := by decide

-- At n = 5 the model exceeds (5!)^2 = 14,400 by a factor of about 1.9 * 10^4.
theorem adiabatic_model_5_exceeds_factorial_sq :
    factorial 5 ^ 2 < adiabaticModel 5 := by decide

-- ======================================================================
-- Rank 83 -- Bozo sort exact values: n = 3: 9/2, n = 4: 99/4
-- Source: sorting-badness/analysis-sorting-how-bad.md, sections 1-2.
-- ======================================================================

-- Expected swaps, as (numerator, denominator) pairs. The values come
-- from rational Markov-chain arithmetic in the note (averaged over all
-- starting permutations); the note gives no defining recurrence to
-- formalise, so the pairs are tabulated as data. The asymptotic
-- E[swaps] = n! + 2(n-2)! + o((n-2)!) is not formalised (no asymptotics
-- available without Mathlib).
def bozoExpected : Nat → Nat × Nat
  | 3 => (9, 2)
  | 4 => (99, 4)
  | _ => (0, 1)

theorem bozo_n3 : bozoExpected 3 = (9, 2) := rfl

theorem bozo_n4 : bozoExpected 4 = (99, 4) := rfl

-- Nat shadows of the rational values: 2 * E 3 = 9 and 4 * E 4 = 99.
theorem bozo_n3_cross :
    2 * (bozoExpected 3).1 = 9 * (bozoExpected 3).2 := by
  decide

theorem bozo_n4_cross :
    4 * (bozoExpected 4).1 = 99 * (bozoExpected 4).2 := by
  decide

-- ======================================================================
-- Rank 84 -- Worm Sort totals under the exact rule
-- Source: sorting-badness/analysis-sorting-how-bad.md, section 4.
-- ======================================================================

-- The exact rule (Beklemishev; the factories note's worker rule, which
-- replaces the suffix by m copies in total, is WRONG and fails
-- Beklemishev's worked example): at stage m (from 1), if the last
-- element is 0 delete it; else take the longest suffix all of whose
-- elements are >= the last element, decrement the last element, and
-- append m copies of the suffix (m+1 in total).

-- Length of the longest suffix of the reversed list whose elements are
-- all >= last (i.e. the longest suffix of the original list, read from
-- the end, all of whose elements are >= last).
def countSuffixGe (last : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => if last ≤ a then 1 + countSuffixGe last rest else 0

def wormStep (w : List Nat) (m : Nat) : List Nat :=
  match w.getLast? with
  | none => []
  | some 0 => w.dropLast
  | some last =>
    let sLen := countSuffixGe last w.reverse
    let suffix := w.drop (w.length - sLen)
    -- `prefix` is a reserved keyword in Lean 4; the step-1 code also
    -- wrote `List.replicate m suffix'` where a `List Nat` was needed
    -- (that is a list of lists) — the rule appends m copies of the
    -- suffix after the one copy in `suffix'`, so flatten them.
    let pref := w.take (w.length - sLen)
    let suffix' := suffix.dropLast ++ [last - 1]
    pref ++ suffix' ++ (List.replicate m suffix').flatten

-- Steps taken until the worm is empty, starting at stage m, with fuel.
def wormRun : Nat → List Nat → Nat → Nat
  | 0, _, _ => 0
  | _, [], _ => 0
  | fuel + 1, w, m => 1 + wormRun fuel (wormStep w m) (m + 1)

-- The worm after a given number of steps, starting at stage m.
def wormAfter : Nat → List Nat → Nat → List Nat
  | 0, w, _ => w
  | fuel + 1, w, m => wormAfter fuel (wormStep w m) (m + 1)

-- Small-worm totals under the exact rule: (1,) = 3, (2,) = 51.
-- (Also (1,1) = 19, from the same section of the note.)
theorem worm_one : wormRun 100 [1] 1 = 3 := by decide

theorem worm_two : wormRun 100 [2] 1 = 51 := by decide

theorem worm_one_one : wormRun 100 [1, 1] 1 = 19 := by decide

-- (3,) runs past the length cap at step 29 (length 3,174 at that step).
-- Stated as the exact length after 29 steps; the value was checked
-- against the note by an independent simulation of the exact rule.
theorem worm_three_step29 : (wormAfter 29 [3] 1).length = 3174 := by
  -- Kernel `decide` is far too slow here (lists grow to length 3,174);
  -- `native_decide` evaluates the 29 steps by compiled code instead.
  native_decide

-- The length after 28 steps is 2,623 (below the check script's 3,000 cap);
-- the 29th step is the one that runs past the cap. From the duplicate
-- file B (ported, step 2; B's version of this was a sorry).
theorem worm_three_step28 : (wormAfter 28 [3] 1).length = 2623 := by
  native_decide

-- ======================================================================
-- Rank 102 -- Hardy values: H(w^2, 2) = 13, H(w^2, 3) = 36
-- Source: busy-beaver/analysis-busy-beaver-factories-bb15plus.md, section 3.
-- ======================================================================

-- Ordinals below w^w in Cantor normal form: a decreasing list of
-- exponents, so [] = 0, [0] = 1, [1] = w, [1, 1] = w * 2, [2] = w^2.
-- The Hardy function here counts STEPS of the Hardy process (as in the
-- note's tool): H(0, n) = 0; a successor step costs 1 and increments
-- the counter; a limit step costs 1, increments the counter, and
-- replaces a limit ordinal lam by lam[n] (fundamental sequence at the
-- current counter n: the last exponent e >= 1 is replaced by n copies
-- of e - 1). So H(w, n) = n + 1, H(w * 2, n) = 3n + 3, and
-- H(w^2, n) = (n + 2) * 2 ^ n - n - 1.
-- Fuel bounds the recursion; all values below need far less than 10000.
def hardy : Nat → List Nat → Nat → Nat
  | 0, _, _ => 0
  | _, [], _ => 0
  | fuel + 1, α, n =>
    match α.getLast? with
    | none => 0
    | some 0 => 1 + hardy fuel α.dropLast (n + 1)
    | some (e + 1) => 1 + hardy fuel (α.dropLast ++ List.replicate n e) (n + 1)

-- The note's table: H(w^2, n) = 1, 4, 13, 36, 91, 218 for n = 0..5.
theorem hardy_w2_n0 : hardy 10000 [2] 0 = 1 := by decide

theorem hardy_w2_n1 : hardy 10000 [2] 1 = 4 := by decide

-- H(w^2, 2) = 13, against the bar H(w * 2, 2) = 9.
theorem hardy_w2_n2 : hardy 10000 [2] 2 = 13 := by decide

-- H(w^2, 3) = 36, against the bar H(w * 2, 3) = 12.
theorem hardy_w2_n3 : hardy 10000 [2] 3 = 36 := by decide

theorem hardy_w2_n4 : hardy 10000 [2] 4 = 91 := by decide

-- Kernel `decide` exceeds `maxRecDepth` from n = 5 up (218 steps);
-- `native_decide` evaluates by compiled code instead.
theorem hardy_w2_n5 : hardy 10000 [2] 5 = 218 := by native_decide

-- The bar values themselves.
theorem hardy_w2_bar_n2 : hardy 10000 [1, 1] 2 = 9 := by decide

theorem hardy_w2_bar_n3 : hardy 10000 [1, 1] 3 = 12 := by decide

-- The closed form H(w^2, n) = (n + 2) * 2 ^ n - n - 1, verified by the
-- note for n = 0..8; the n = 6, 7, 8 instances extend the table above.
theorem hardy_w2_closed_n6 : hardy 10000 [2] 6 = (6 + 2) * 2 ^ 6 - 6 - 1 := by
  native_decide

theorem hardy_w2_closed_n7 : hardy 10000 [2] 7 = (7 + 2) * 2 ^ 7 - 7 - 1 := by
  native_decide

theorem hardy_w2_closed_n8 : hardy 10000 [2] 8 = (8 + 2) * 2 ^ 8 - 8 - 1 := by
  native_decide

-- Extra check from the same note: H(w * 2 + 3, 2) = 21.
theorem hardy_w2p3_n2 : hardy 10000 [1, 1, 0, 0, 0] 2 = 21 := by decide

-- Cross-check with the Rank 21 data: H(w^3, 1) = 14, as computed by
-- the Hardy function (the note certifies it in 6 phases).
theorem hardy_w3_n1 : hardy 10000 [3] 1 = hw3n1.total := by decide

-- ======================================================================
-- Rank 103 -- Borrow-path sub-count 6 + 4 + 4 = 14
-- Source: busy-beaver/analysis-busy-beaver-factories-bb15plus.md, section 5.
-- ======================================================================

-- The pinned obstruction to fitting full Goodstein in 15 states is the
-- subtract-1 borrow path: borrow+expand 6 + copy shuttle 4 +
-- descend/ascend markers 4 = 14 states alone. The 21-26 total for full
-- Goodstein is a state-budget ESTIMATE, not a proved lower bound, and
-- the note states no theorem that no 15-state machine exists; so only
-- the sub-count is formalised here, as plain arithmetic.
def borrowExpand : Nat := 6

def copyShuttle : Nat := 4

def descendAscend : Nat := 4

theorem borrow_path_total : borrowExpand + copyShuttle + descendAscend = 14 := by
  decide

-- Partial sums, from the duplicate file B (ported, step 2).
theorem borrow_path_parts : 6 + 4 = 10 ∧ 10 + 4 = 14 := by decide
