import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Basic

/-
  Tick-tock stability boundary (BACKLOG rank 60, WS6 §c.4).

  Status: MATHLIB DRAFT. Written 2026-12-06 as a writing step only.
  NOT compiled: no Lean process has touched this file (compilation is a
  later step, by instruction), and Mathlib is unavailable here. Every
  lemma name, tactic call, and `sorry` below is therefore UNVERIFIED
  against Mathlib v4.36.0; the first build must `#check` the names
  flagged TODO and expect small fixes there, not in the argument.

  Source (statement kept exactly as the note states it):
  `llm-inference-pipelining/analysis-llm-pipelining-ws6-training-collectives.md`
  §c.4: "For one scalar mode with curvature λ, the delayed recurrence
  is w_{n+1} = w_n − ηλ·w_{n−1}, characteristic r² − r + ηλ = 0.
  Stable (|r| < 1) iff ηλ < 1. Synchronous SGD is stable iff ηλ < 2.
  Tick-tock therefore halves the maximum stable step size."
  The note's simulation self-test (ηλ = 0.99 converges, 1.01 diverges,
  1.5 diverges while sync converges) is a simulation check, recorded in
  a comment only — it is not a theorem and is not formalized here.

  EXCLUDED, by instruction: the seeded quadratic simulation sweep
  (d = 16, eigenvalues log-spaced in [1, κ], target 1% of initial excess
  loss; tick-tock wins 43/45 swept cells at ηλ_max = 0.5, best wall-time
  ratio 0.48 at aggregation share 0.5; diverges in all 45 cells at
  ηλ_max = 1.5 while sync converges in all 45). A seeded simulation
  measurement is not a theorem and is not formalizable as stated.
  The kink variant (tick-tock diverges at κ = 10, c = 0.5 while sync
  converges in 5 steps) is likewise a simulation measurement, excluded.
  Adam / momentum under delay, variable delays, and non-convex loss are
  out of scope in the note and are not stated here.

  Notation: c := ηλ (a single real number, the product of step size and
  curvature). Hypotheses are explicit on every theorem: c > 0 for the
  delayed-recurrence theorems (curvature λ > 0, step size η > 0 in the
  note's setting). The stable direction was originally stated with
  0 ≤ c, but that form is FALSE at c = 0 (the sequence is then
  constantly b from n = 1 on); see `ticktock_stable_false_at_zero`.
  The boundary theorems are stated for all real initial values a, b.

  Proof idea for the boundary (the note's characteristic-polynomial
  argument): the roots of r² − r + c = 0 are (1 ± √(1−4c))/2 when
  c ≤ 1/4 (real, both in (0, 1) for 0 < c ≤ 1/4) and
  (1 ± i√(4c−1))/2 when c > 1/4 (complex conjugate, |r|² = c, so
  |r| < 1 iff c < 1). Hence the delayed recurrence is stable iff
  c < 1, against c < 2 for synchronous SGD. Every `sorry` below carries
  a `-- TODO (step 2):` comment saying what is missing.
-/

-- The 1-step-delayed (tick-tock) recurrence: w 0 = a, w 1 = b, and
-- w (n+2) = w (n+1) − c * w n. This is the note's
-- w_{n+1} = w_n − ηλ·w_{n−1} with the index shifted by one.
def tickTockSeq (c a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n + 2 => tickTockSeq c a b (n + 1) - c * tickTockSeq c a b n

-- Synchronous SGD on one scalar mode: w (n+1) = (1 − c) * w n.
def syncSeq (c a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => (1 - c) * syncSeq c a n

-- Synchronous SGD, closed form: w n = (1 − c)^n * w 0.
-- TODO (first build): verify the `simp [syncSeq]` unfolding of the
-- equation lemmas and the `ring` step against Mathlib v4.36.0.
theorem syncSeq_explicit (c a : ℝ) (n : ℕ) :
    syncSeq c a n = (1 - c) ^ n * a := by
  induction n with
  | zero => simp [syncSeq]
  | succ n ih =>
    simp [syncSeq, ih]
    ring

-- Characteristic roots, real case (c ≤ 1/4): their product is c.
-- This is (1 − s²)/4 with s² = 1 − 4c, i.e. (4c)/4 = c.
theorem ticktock_roots_product {c : ℝ} (hc : 0 ≤ 1 - 4 * c) :
    ((1 + Real.sqrt (1 - 4 * c)) / 2)
      * ((1 - Real.sqrt (1 - 4 * c)) / 2) = c := by
  have hsq : Real.sqrt (1 - 4 * c) ^ 2 = 1 - 4 * c := Real.sq_sqrt hc
  have hfactor : ((1 + Real.sqrt (1 - 4 * c)) / 2)
        * ((1 - Real.sqrt (1 - 4 * c)) / 2)
      = (1 - Real.sqrt (1 - 4 * c) ^ 2) / 4 := by
    ring
  rw [hfactor, hsq]
  ring

-- Characteristic roots, real case: for 0 < c ≤ 1/4 both roots lie in
-- the open unit interval (0, 1), so the real-root regime is stable.
theorem ticktock_roots_in_unit_interval {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ 1 / 4) :
    0 < (1 - Real.sqrt (1 - 4 * c)) / 2
      ∧ (1 + Real.sqrt (1 - 4 * c)) / 2 < 1 := by
  -- (Step 2, proved: `Complex.abs` does not exist in Mathlib v4.36.0;
  -- the `Real.sqrt` names check out as `Real.sqrt_lt'`.)
  have h1 : 0 ≤ 1 - 4 * c := by linarith
  have h2 : 1 - 4 * c < 1 := by linarith
  have hs : Real.sqrt (1 - 4 * c) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    simpa using h2
  have hs0 : 0 ≤ Real.sqrt (1 - 4 * c) := Real.sqrt_nonneg _
  constructor <;> linarith

-- Characteristic roots, complex case (c > 1/4): the roots are
-- (1 ± i√(4c−1))/2, and the squared modulus of each is c, since
-- (1 + (4c−1))/4 = c. Hence |r| < 1 iff c < 1 in this regime.
theorem ticktock_complex_modulus_sq {c : ℝ} (hc : 1 / 4 < c) :
    ‖((1 + Complex.I * Real.sqrt (4 * c - 1)) / 2 : ℂ)‖ ^ 2
      = c := by
  -- (Step 2, proved and restated: `Complex.abs` does not exist in
  -- Mathlib v4.36.0 — the norm `‖·‖` is the modulus now. The proof
  -- expands `Complex.normSq` of (1 + i·s)/2 with s = √(4c−1).)
  have hs : Real.sqrt (4 * c - 1) ^ 2 = 4 * c - 1 := Real.sq_sqrt (by linarith)
  rw [← Complex.normSq_eq_norm_sq]
  have h1 : ((1 + Complex.I * Real.sqrt (4 * c - 1)) / 2 : ℂ)
      = ((1 : ℝ) + Real.sqrt (4 * c - 1) * Complex.I) / 2 := by
    push_cast
    ring
  rw [h1, Complex.normSq_div, Complex.normSq_add_mul_I]
  have h2 : Complex.normSq (2 : ℂ) = 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
    norm_num
  rw [h2]
  have h3 : (1 : ℝ) ^ 2 + Real.sqrt (4 * c - 1) ^ 2 = 4 * c := by
    rw [hs]; ring
  rw [h3]
  field_simp

-- Main boundary, delayed recurrence (WS6 §c.4): stable iff ηλ < 1.
-- Stable direction: for 0 < c < 1 every trajectory tends to 0.
-- (Step 3, proved and restated: the 0 ≤ c form is false at c = 0, see
-- `ticktock_stable_false_at_zero`. The proof splits at c = 1/4: real
-- roots with the closed form (u, v) below 1/4, the double root 1/2
-- with the closed form w n = 2⁻ⁿ(a + 2n(b − a/2)) at 1/4, and the
-- Lyapunov energy Q(x, y) = x² − x·y + c·y² above 1/4.)

/-- Energy identity: the quadratic form Q(x, y) = x² - x·y + c·y² is
  multiplied by exactly c at each step of the recurrence. -/
theorem tickTockSeq_energy (c a b : ℝ) (n : ℕ) :
    (tickTockSeq c a b (n + 1)) ^ 2 - tickTockSeq c a b (n + 1) * tickTockSeq c a b n
      + c * (tickTockSeq c a b n) ^ 2
      = c ^ n * (b ^ 2 - a * b + c * a ^ 2) := by
  induction n with
  | zero =>
    show b ^ 2 - b * a + c * a ^ 2 = c ^ 0 * (b ^ 2 - a * b + c * a ^ 2)
    ring
  | succ n ih =>
    have hrec : tickTockSeq c a b (n + 2)
        = tickTockSeq c a b (n + 1) - c * tickTockSeq c a b n := rfl
    rw [hrec]
    have hstep : (tickTockSeq c a b (n + 1) - c * tickTockSeq c a b n) ^ 2
        - (tickTockSeq c a b (n + 1) - c * tickTockSeq c a b n) * tickTockSeq c a b (n + 1)
        + c * (tickTockSeq c a b (n + 1)) ^ 2
        = c * ((tickTockSeq c a b (n + 1)) ^ 2 - tickTockSeq c a b (n + 1) * tickTockSeq c a b n
          + c * (tickTockSeq c a b n) ^ 2) := by ring
    rw [hstep, ih]
    ring

/-- At c = 0 the recurrence is w(n+2) = w(n+1), so the sequence is
  constantly b from n = 1 on. -/
theorem tickTockSeq_zero_eq (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    tickTockSeq 0 a b n = b := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have hrec : tickTockSeq 0 a b (n + 2)
          = tickTockSeq 0 a b (n + 1) - 0 * tickTockSeq 0 a b n := rfl
      rw [hrec]
      have h1 := ih (by omega : 1 ≤ n + 1)
      simp [h1]

/-- Counterexample (step 3): `ticktock_stable` as originally stated
  (0 ≤ c) is FALSE. At c = 0 the sequence is constantly 1 from n = 1
  on (with a = 0, b = 1), so it does not tend to 0. The note's setting
  has c = ηλ with η, λ > 0, i.e. c > 0 strictly; the theorem below is
  restated with 0 < c. -/
theorem ticktock_stable_false_at_zero :
    ¬ ∀ a b : ℝ,
      Filter.Tendsto (tickTockSeq 0 a b) Filter.atTop (nhds 0) := by
  intro h
  have h1 := h 0 1
  have hnorm : Filter.Tendsto (fun n => ‖tickTockSeq 0 0 1 n‖) Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).mp h1
  have hev := hnorm.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  have hval : tickTockSeq 0 0 1 N = 1 := tickTockSeq_zero_eq 0 1 N hN.2
  rw [hval] at hN
  norm_num at hN

/-- Helper: n·(2/3)^n ≤ 1 for all n (the sequence rises to 8/9 at
  n = 2, 3 and then falls). -/
theorem nat_mul_two_thirds_pow_le_one (n : ℕ) :
    (n : ℝ) * (2 / 3 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      cases n with
      | zero => norm_num
      | succ n =>
        -- goal P (n+3) from ih : P (n+2), with n+2 ≥ 2
        have hstep : (((n + 3 : ℕ)) : ℝ) * (2 / 3 : ℝ) ^ (n + 3)
            ≤ ((n + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (n + 2) := by
          rw [pow_succ, mul_comm ((2 / 3 : ℝ) ^ (n + 2)) (2 / 3 : ℝ), ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) (n + 2))
          push_cast
          have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        exact le_trans hstep ih

/-- Helper: n·(1/2)^n ≤ (3/4)^n, hence n·(1/2)^n → 0. -/
theorem nat_mul_half_pow_le (n : ℕ) :
    (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n := by
  have h1 := nat_mul_two_thirds_pow_le_one n
  have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ n
      = ((n : ℝ) * (2 / 3 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [h2]
  exact mul_le_of_le_one_left (pow_nonneg (by norm_num) n) h1

theorem tendsto_nat_mul_half_pow :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun n => by positivity) nat_mul_half_pow_le
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (𝕜 := ℝ) (r := (3 / 4 : ℝ))
    (by norm_num) (by norm_num)

theorem ticktock_stable {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ a b : ℝ,
      Filter.Tendsto (tickTockSeq c a b) Filter.atTop (nhds 0) := by
  intro a b
  rcases lt_trichotomy c (1 / 4) with hlt | heq | hgt
  · -- Regime 0 < c < 1/4: real roots r± = (1 ± √(1-4c))/2 in (0, 1).
    set s : ℝ := Real.sqrt (1 - 4 * c) with hs_def
    set rp : ℝ := (1 + s) / 2 with hrp_def
    set rm : ℝ := (1 - s) / 2 with hrm_def
    have hs0 : 0 ≤ s := by rw [hs_def]; exact Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 - 4 * c := by
      rw [hs_def]; exact Real.sq_sqrt (by linarith)
    have hspos : 0 < s := by
      rw [hs_def]; exact Real.sqrt_pos.mpr (by linarith)
    have hslt : s < 1 := by
      rw [hs_def, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
      simp only [one_pow]
      linarith
    have hrp0 : 0 < rp := by rw [hrp_def]; linarith
    have hrp1 : rp < 1 := by rw [hrp_def]; linarith
    have hrm0 : 0 < rm := by rw [hrm_def]; linarith
    have hrm1 : rm < 1 := by rw [hrm_def]; linarith
    have hsum : rp + rm = 1 := by rw [hrp_def, hrm_def]; ring
    have hprod : rp * rm = c := by
      rw [hrp_def, hrm_def]
      have h : ((1 + s) / 2) * ((1 - s) / 2) = (1 - s ^ 2) / 4 := by ring
      rw [h, hs2]; ring
    have hdiff : 0 < rp - rm := by rw [hrp_def, hrm_def]; linarith
    have hne : rp - rm ≠ 0 := hdiff.ne'
    have hsum0 : rp + rm - 1 = 0 := by linarith
    have hprod0 : rp * rm - c = 0 := by linarith
    have hprod0' : rm * rp - c = 0 := by rw [mul_comm]; linarith
    have hrm_le_rp : rm ≤ rp := by rw [hrm_def, hrp_def]; linarith
    -- u(n+1) = rp * u(n) for u n = w(n+1) - rm * w n
    have hu : ∀ n : ℕ, tickTockSeq c a b (n + 2) - rm * tickTockSeq c a b (n + 1)
        = rp * (tickTockSeq c a b (n + 1) - rm * tickTockSeq c a b n) := by
      intro n
      have hrec : tickTockSeq c a b (n + 2)
          = tickTockSeq c a b (n + 1) - c * tickTockSeq c a b n := rfl
      rw [hrec]
      linear_combination (-(tickTockSeq c a b (n + 1))) * hsum0
        + (tickTockSeq c a b n) * hprod0
    have hv : ∀ n : ℕ, tickTockSeq c a b (n + 2) - rp * tickTockSeq c a b (n + 1)
        = rm * (tickTockSeq c a b (n + 1) - rp * tickTockSeq c a b n) := by
      intro n
      have hrec : tickTockSeq c a b (n + 2)
          = tickTockSeq c a b (n + 1) - c * tickTockSeq c a b n := rfl
      rw [hrec]
      linear_combination (-(tickTockSeq c a b (n + 1))) * hsum0
        + (tickTockSeq c a b n) * hprod0'
    have hu_pow : ∀ n : ℕ, tickTockSeq c a b (n + 1) - rm * tickTockSeq c a b n
        = rp ^ n * (b - rm * a) := by
      intro n
      induction n with
      | zero => simp [tickTockSeq]
      | succ n ih =>
        show tickTockSeq c a b (n + 2) - rm * tickTockSeq c a b (n + 1)
          = rp ^ (n + 1) * (b - rm * a)
        rw [hu n, ih, pow_succ']
        ring
    have hv_pow : ∀ n : ℕ, tickTockSeq c a b (n + 1) - rp * tickTockSeq c a b n
        = rm ^ n * (b - rp * a) := by
      intro n
      induction n with
      | zero => simp [tickTockSeq]
      | succ n ih =>
        show tickTockSeq c a b (n + 2) - rp * tickTockSeq c a b (n + 1)
          = rm ^ (n + 1) * (b - rp * a)
        rw [hv n, ih, pow_succ']
        ring
    have hw : ∀ n : ℕ, tickTockSeq c a b n
        = (rp ^ n * (b - rm * a) - rm ^ n * (b - rp * a)) / (rp - rm) := by
      intro n
      have hdiff2 : (tickTockSeq c a b (n + 1) - rm * tickTockSeq c a b n)
          - (tickTockSeq c a b (n + 1) - rp * tickTockSeq c a b n)
          = (rp - rm) * tickTockSeq c a b n := by ring
      rw [hu_pow n, hv_pow n] at hdiff2
      rw [eq_div_iff hdiff.ne']
      rw [mul_comm]
      exact hdiff2.symm
    have hbound : ∀ n : ℕ, ‖tickTockSeq c a b n‖
        ≤ ((|b - rm * a| + |b - rp * a|) / (rp - rm)) * rp ^ n := by
      intro n
      rw [hw n, Real.norm_eq_abs, abs_div, abs_of_pos hdiff]
      have h1 : |rp ^ n * (b - rm * a) - rm ^ n * (b - rp * a)|
          ≤ rp ^ n * (|b - rm * a| + |b - rp * a|) := by
        calc |rp ^ n * (b - rm * a) - rm ^ n * (b - rp * a)|
            ≤ |rp ^ n * (b - rm * a)| + |rm ^ n * (b - rp * a)| := abs_sub _ _
          _ = rp ^ n * |b - rm * a| + rm ^ n * |b - rp * a| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hrp0.le n),
                abs_of_nonneg (pow_nonneg hrm0.le n)]
          _ ≤ rp ^ n * |b - rm * a| + rp ^ n * |b - rp * a| := by
              have hle : rm ^ n ≤ rp ^ n := pow_le_pow_left₀ hrm0.le hrm_le_rp n
              have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg (b - rp * a))
              linarith
          _ = rp ^ n * (|b - rm * a| + |b - rp * a|) := by ring
      rw [div_le_iff₀ hdiff]
      have h2 : ((|b - rm * a| + |b - rp * a|) / (rp - rm)) * rp ^ n * (rp - rm)
          = rp ^ n * (|b - rm * a| + |b - rp * a|) := by
        field_simp
      rw [h2]
      exact h1
    apply squeeze_zero_norm hbound
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (𝕜 := ℝ) (r := rp) hrp0.le hrp1
    have h2 := h.const_mul ((|b - rm * a| + |b - rp * a|) / (rp - rm))
    simpa using h2
  · -- Regime c = 1/4: double root 1/2, closed form w n = 2⁻ⁿ(a + 2n(b - a/2)).
    subst heq
    have hform : ∀ n : ℕ, tickTockSeq (1 / 4) a b n
        = (1 / 2 : ℝ) ^ n * a + (n : ℝ) * (1 / 2 : ℝ) ^ n * (2 * b - a) := by
      have hpair : ∀ n : ℕ, tickTockSeq (1 / 4) a b n
          = (1 / 2 : ℝ) ^ n * a + (n : ℝ) * (1 / 2 : ℝ) ^ n * (2 * b - a)
          ∧ tickTockSeq (1 / 4) a b (n + 1)
          = (1 / 2 : ℝ) ^ (n + 1) * a + ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) * (2 * b - a) := by
        intro n
        induction n with
        | zero =>
          constructor <;> simp [tickTockSeq] <;> ring
        | succ n ih =>
          refine ⟨?_, ?_⟩
          · push_cast
            exact ih.2
          · have hrec : tickTockSeq (1 / 4) a b (n + 1 + 1)
              = tickTockSeq (1 / 4) a b (n + 1) - (1 / 4) * tickTockSeq (1 / 4) a b n := rfl
            rw [hrec, ih.1, ih.2]
            push_cast
            simp only [pow_succ]
            ring
      exact fun n => (hpair n).1
    have hbound : ∀ n : ℕ, ‖tickTockSeq (1 / 4) a b n‖
        ≤ (1 / 2 : ℝ) ^ n * |a| + (3 / 4 : ℝ) ^ n * |2 * b - a| := by
      intro n
      rw [hform n, Real.norm_eq_abs]
      calc |(1 / 2 : ℝ) ^ n * a + (n : ℝ) * (1 / 2 : ℝ) ^ n * (2 * b - a)|
          ≤ |(1 / 2 : ℝ) ^ n * a| + |(n : ℝ) * (1 / 2 : ℝ) ^ n * (2 * b - a)| :=
            abs_add_le _ _
        _ = (1 / 2 : ℝ) ^ n * |a| + ((n : ℝ) * (1 / 2 : ℝ) ^ n) * |2 * b - a| := by
            simp only [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        _ ≤ (1 / 2 : ℝ) ^ n * |a| + (3 / 4 : ℝ) ^ n * |2 * b - a| := by
            have hb := nat_mul_half_pow_le n
            have hmul := mul_le_mul_of_nonneg_right hb (abs_nonneg (2 * b - a))
            linarith
    apply squeeze_zero_norm hbound
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (𝕜 := ℝ) (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const |a|
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (𝕜 := ℝ) (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)).mul_const |2 * b - a|
    simpa using h1.add h2
  · -- Regime 1/4 < c < 1: Lyapunov energy Q(x, y) = x² - x·y + c·y²,
    -- with Q(w(n+1), w n) = cⁿ·Q(b, a) and Q(x, y) ≥ (c - 1/4)·y².
    have hgt14 : (1 : ℝ) / 4 < c := hgt
    have hE0nn : 0 ≤ b ^ 2 - a * b + c * a ^ 2 := by
      nlinarith [sq_nonneg (b - a / 2),
        mul_nonneg (sub_nonneg.mpr hgt14.le) (sq_nonneg a)]
    have hQ : ∀ x y : ℝ, (c - 1 / 4) * y ^ 2 ≤ x ^ 2 - x * y + c * y ^ 2 := by
      intro x y
      nlinarith [sq_nonneg (x - y / 2)]
    have hsqrt_pow : ∀ n : ℕ, Real.sqrt (c ^ n) = Real.sqrt c ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg hc0.le n), ih, pow_succ]
    have hbound : ∀ n : ℕ, ‖tickTockSeq c a b n‖
        ≤ Real.sqrt ((b ^ 2 - a * b + c * a ^ 2) / (c - 1 / 4)) * (Real.sqrt c) ^ n := by
      intro n
      have hpos : (0 : ℝ) < c - 1 / 4 := by linarith
      have h2 := hQ (tickTockSeq c a b (n + 1)) (tickTockSeq c a b n)
      rw [tickTockSeq_energy] at h2
      have h1 : (tickTockSeq c a b n) ^ 2
          ≤ (c ^ n * (b ^ 2 - a * b + c * a ^ 2)) / (c - 1 / 4) := by
        rw [le_div_iff₀ hpos]
        rw [mul_comm]
        exact h2
      have h3 : ‖tickTockSeq c a b n‖
          = Real.sqrt ((tickTockSeq c a b n) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
      rw [h3]
      calc Real.sqrt ((tickTockSeq c a b n) ^ 2)
          ≤ Real.sqrt ((c ^ n * (b ^ 2 - a * b + c * a ^ 2)) / (c - 1 / 4)) :=
            Real.sqrt_le_sqrt h1
        _ = Real.sqrt ((b ^ 2 - a * b + c * a ^ 2) / (c - 1 / 4)) * (Real.sqrt c) ^ n := by
            rw [show (c ^ n * (b ^ 2 - a * b + c * a ^ 2)) / (c - 1 / 4)
              = c ^ n * ((b ^ 2 - a * b + c * a ^ 2) / (c - 1 / 4)) by ring]
            rw [Real.sqrt_mul (pow_nonneg hc0.le n), hsqrt_pow]
            ring
    apply squeeze_zero_norm hbound
    have hsqrtc : Real.sqrt c < 1 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
      simpa using hc1
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := Real.sqrt c)
      (by rw [abs_of_nonneg (Real.sqrt_nonneg c)]; exact hsqrtc)
    have h2 := h.const_mul (Real.sqrt ((b ^ 2 - a * b + c * a ^ 2) / (c - 1 / 4)))
    simpa using h2

-- Main boundary, delayed recurrence: sharpness. At c ≥ 1 some
-- trajectory does not tend to 0 (at c = 1 the roots lie on the unit
-- circle; at c > 1 one root has modulus √c > 1, so generic trajectories
-- grow geometrically).
theorem ticktock_unstable {c : ℝ} (hc : 1 ≤ c) :
    ∃ a b : ℝ,
      ¬ Filter.Tendsto (tickTockSeq c a b) Filter.atTop (nhds 0) := by
  -- (Step 3, proved: with a = 0, b = 1 the energy is cⁿ ≥ 1 by
  -- `tickTockSeq_energy`, but it would tend to 0 if the trajectory did.)
  refine ⟨0, 1, fun h => ?_⟩
  have hE : ∀ n : ℕ, (tickTockSeq c 0 1 (n + 1)) ^ 2
      - tickTockSeq c 0 1 (n + 1) * tickTockSeq c 0 1 n
      + c * (tickTockSeq c 0 1 n) ^ 2 = c ^ n := by
    intro n
    have h := tickTockSeq_energy c 0 1 n
    simpa using h
  have hshift : Filter.Tendsto (fun n => tickTockSeq c 0 1 (n + 1)) Filter.atTop (nhds 0) :=
    h.comp (Filter.tendsto_add_atTop_nat 1)
  have hE0 : Filter.Tendsto (fun n => (tickTockSeq c 0 1 (n + 1)) ^ 2
      - tickTockSeq c 0 1 (n + 1) * tickTockSeq c 0 1 n
      + c * (tickTockSeq c 0 1 n) ^ 2) Filter.atTop (nhds 0) := by
    have h1 := (hshift.pow 2).sub (hshift.mul h)
    have h2 := (tendsto_const_nhds (x := c)).mul (h.pow 2)
    have h3 := h1.add h2
    simpa using h3
  rw [show (fun n => (tickTockSeq c 0 1 (n + 1)) ^ 2
      - tickTockSeq c 0 1 (n + 1) * tickTockSeq c 0 1 n
      + c * (tickTockSeq c 0 1 n) ^ 2) = (fun n => c ^ n) from funext hE] at hE0
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ c ^ n := fun n => one_le_pow₀ hc
  have hev := hE0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := hev.exists
  linarith [hge N, hN]

-- Synchronous SGD (WS6 §c.4): stable iff ηλ < 2. Stable direction,
-- via `syncSeq_explicit`: (1 − c)^n → 0 when |1 − c| < 1.
theorem sync_stable {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∀ a : ℝ,
      Filter.Tendsto (syncSeq c a) Filter.atTop (nhds 0) := by
  -- (Step 2, proved: `tendsto_pow_atTop_nhds_zero_of_abs_lt_one`
  -- is the correct name.)
  intro a
  have habs : |1 - c| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := 1 - c) habs
  have h2 := h.mul_const a
  rw [zero_mul] at h2
  have heq : (fun n => syncSeq c a n) = (fun n => (1 - c) ^ n * a) := by
    funext n; exact syncSeq_explicit c a n
  show Filter.Tendsto (fun n => syncSeq c a n) Filter.atTop (nhds 0)
  rw [heq]; exact h2

-- Synchronous SGD: sharpness. At c ≥ 2 (with c > 0) the factor
-- |1 − c| ≥ 1, so (1 − c)^n does not tend to 0 for a ≠ 0.
theorem sync_unstable {c : ℝ} (hc0 : 0 < c) (hc : 2 ≤ c) :
    ∃ a : ℝ,
      ¬ Filter.Tendsto (syncSeq c a) Filter.atTop (nhds 0) := by
  -- (Step 2, proved: with a = 1 the terms have norm |1 − c|^n ≥ 1,
  -- so they cannot tend to 0.)
  refine ⟨1, fun h => ?_⟩
  have hnorm : Filter.Tendsto (fun n => ‖syncSeq c 1 n‖) Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).mp h
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖syncSeq c 1 n‖ := by
    intro n
    rw [syncSeq_explicit, mul_one, Real.norm_eq_abs, abs_pow]
    have h1 : (1 : ℝ) ≤ |1 - c| := by
      rw [abs_of_nonpos (by linarith : 1 - c ≤ 0)]; linarith
    exact one_le_pow₀ h1
  have hev := hnorm.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := hev.exists
  linarith [hge N, hN]

-- The halving, assembled (WS6 §c.4): the delayed boundary 1 and the
-- synchronous boundary 2, with 1 = 2 / 2 — tick-tock exactly halves
-- the maximum stable step size.
theorem ticktock_vs_sync_boundary :
    (∀ c : ℝ, 0 < c → c < 1 → ∀ a b : ℝ,
      Filter.Tendsto (tickTockSeq c a b) Filter.atTop (nhds 0))
    ∧ (∀ c : ℝ, 0 < c → c < 2 → ∀ a : ℝ,
      Filter.Tendsto (syncSeq c a) Filter.atTop (nhds 0))
    ∧ (1 : ℝ) = 2 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · exact fun c hc0 hc1 => ticktock_stable hc0 hc1
  · exact fun c hc0 hc2 => sync_stable hc0 hc2
