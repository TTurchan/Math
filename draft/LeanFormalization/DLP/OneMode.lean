import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-
  OneMode.lean — (b) DRAFT for a future Mathlib build. Rank 76.
  Sources: `~/workspace/bqp-bpp/analysis-one-mode-ansatz.md`
  (collation §§32–35) and `~/workspace/bqp-bpp/analysis-barabanov.md`;
  BACKLOG.md §1A rank 76.
  Status 2026-12-06: TEXT DRAFT ONLY. Mathlib is unavailable here; nothing
  in this file has been compiled or checked against Lean 4.36.0 / Mathlib.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see `~/workspace/lean-formalization/STATUS.md`).

  First missing lemma: the switched super-eigenfunction inequality plus
  the Lipschitz-bridge certificate (real analysis / trigonometry; no
  core-Lean shadow without R and trig). Every `sorry` below carries a
  `-- TODO (step 2)` note; there are no silent sorries.

  What is proved here (core Lean only): the integer cross-multiplied
  form of the key margin inequality (9.4 >= 8 + 2/3, i.e. 141 >= 130),
  the value b_3 = 0.05/9, and the Barabanov constant identities
  2 * 0.678 = 1.356 and (1 + 0.06)/(1 - 0.06) = 53/47. What is NOT
  proved here: any of the real-analytic inequalities (they need R,
  cos, log, and the Lipschitz bridges).

  Status 2026-12-10 (step 4): the key inequality (**) itself
  (one_mode_key_inequality) is now PROVED (crude 0.47 φ² lower bound
  vs (1/30 + 0.4) φ² upper bound). Two statements were found FALSE as
  stated, each with a machine-checked counterexample theorem in-file:
  one_mode_super_eigenfunction (α is arbitrary, but the source proves
  it only for α ∈ (π/q) ℤ_q; counterexample q = 3, α = π/4, y = 1)
  and theorem3_q_uniform_rate (E is an arbitrary function; counterexample
  E ≡ 100, q = ℓ = 2). The super-eigenfunction has been RESTATED with
  the hypothesis α ∈ (π/q) ℤ and PROVED (reduction to φ plus (**)).
  theorem3_q_uniform_rate is BLOCKED: no honest minimal repair is
  provable here (see its comment) — the decay is the whole content and
  needs the real character-sum definition of E plus
  barabanov_companion_q_uniform. The three `True` placeholders are left
  as sorries per the step-3/4 hard rule (closing them with `trivial`
  would claim the intended theorems proved); their real content still
  needs the F_q Fourier framework and the W1/W2/C notation. Remaining
  sorries: the three `True` placeholders, theorem3_q_uniform_rate, and
  the two Barabanov grid+Lipschitz certificates.
-/

/-- The phase-shifted transfer operator (fq file §2):
    (T_alpha f)(y) = 1/2 [ |cos(pi y/2 - alpha)| f(y/2)
    + |sin(pi y/2 - alpha)| f((y+1)/2) ]. -/
noncomputable def transferOp (α : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / 2) * (|Real.cos (Real.pi * y / 2 - α)| * f (y / 2) +
    |Real.sin (Real.pi * y / 2 - α)| * f ((y + 1) / 2))

/-- The one-mode test function h_q(y) = 1 - b cos(2 pi q y),
    b = 0.05 / q^2. -/
noncomputable def oneModeH (q : ℕ) (y : ℝ) : ℝ :=
  1 - (0.05 / (q : ℝ) ^ 2) * Real.cos (2 * Real.pi * q * y)

/-- The one-mode rate constant mu_q = (1/sqrt 2) / (1 + b),
    b = 0.05 / q^2. -/
noncomputable def oneModeMu (q : ℕ) : ℝ :=
  (1 / Real.sqrt 2) / (1 + 0.05 / (q : ℝ) ^ 2)

/-- The one-mode rate r_q = log_2 (1 + 0.05/q^2) = 1/2 - log_2 rho_q,
    rho_q = 2 mu_q. -/
noncomputable def oneModeRate (q : ℕ) : ℝ :=
  Real.logb 2 (1 + 0.05 / (q : ℝ) ^ 2)

/-- The margin inequality of the key estimate (§2), in integer
    cross-multiplied form (PROVED by kernel computation):
    0.47/kappa = 9.4 with kappa = 0.05, against 8 + 2/3 = 26/3
    (the worst case q = 3); 47/5 >= 26/3 iff 47 * 3 >= 26 * 5,
    i.e. 141 >= 130. -/
theorem one_mode_margin : 47 * 3 ≥ 26 * 5 := by decide

/-- The value b at q = 3 (PROVED, rational computation):
    b_3 = 0.05 / 3^2 = 0.05/9. -/
theorem one_mode_b3 : (5 : ℚ) / 100 / 9 = 5 / 900 := by norm_num

/-- Lemma (reduction, PROVED in the source §1): with
    theta = pi y/2 - alpha, theta - pi/4 = phi + k pi/2,
    phi in [-pi/4, pi/4], one has W1 + W2 = sqrt 2 cos phi,
    |W1 - W2| = sqrt 2 |sin phi|, C = sigma sin(2 q phi), and
    C (W1 - W2) = (-1)^m sqrt 2 sin phi sin(2 q phi). -/
theorem one_mode_reduction (q : ℕ) (hq : q ≥ 3 ∧ q % 2 = 1) (y α : ℝ) :
    True := by
  sorry -- TODO (step 2): one-variable trigonometric reduction; needs Real.cos / Real.sin identities and the (i)-(iii) computation. Recorded as a placeholder: the statement itself needs the W1, W2, C notation defined.

/-- The key inequality (**) itself, as a standalone statement. -/
theorem one_mode_key_inequality (q : ℕ) (hq : q ≥ 3) (φ : ℝ)
    (hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 4) :
    1 - Real.cos φ ≥ (0.05 / (q : ℝ) ^ 2) *
        |Real.sin φ * Real.sin (2 * q * φ)| +
      (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2)) *
        (Real.sin (2 * q * φ)) ^ 2 := by
  -- CLOSED (step 4): crude but sufficient bounds. LHS ≥ 0.47 φ² via
  -- 1 - cos φ = 2 sin²(φ/2) and sin t ≥ t - t³/6; RHS ≤ (1/30 + 0.4) φ²
  -- via |sin x| ≤ |x| and sin² ≤ (·)², with 1/30 + 0.4 < 0.47.
  have hQ : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hφ0 : 0 ≤ φ := hφ.1
  have hφ1 : φ ≤ Real.pi / 4 := hφ.2
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hb : (0 : ℝ) ≤ 0.05 / (q : ℝ) ^ 2 := by positivity
  have hφ2 : φ ^ 2 ≤ 0.63 := by
    have h1 : φ ≤ 3.15 / 4 := by linarith
    have h2 : φ ^ 2 ≤ (3.15 / 4) * φ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right h1 hφ0
    have h3 : (3.15 / 4) * φ ≤ (3.15 / 4) * (3.15 / 4) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith [h2, h3]
  have hsin_lb : φ / 2 - (φ / 2) ^ 3 / 6 ≤ Real.sin (φ / 2) :=
    Real.sin_ge_sub_cube (by linarith)
  have hsin_nn : 0 ≤ φ / 2 - (φ / 2) ^ 3 / 6 := by
    nlinarith [hφ2, hφ0, sq_nonneg φ]
  have hsq : (φ / 2 - (φ / 2) ^ 3 / 6) ^ 2 ≤ (Real.sin (φ / 2)) ^ 2 :=
    pow_le_pow_left₀ hsin_nn hsin_lb 2
  have hcos : 1 - Real.cos φ = 2 * (Real.sin (φ / 2)) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    linarith
  have hLHS : (0.47 : ℝ) * φ ^ 2 ≤ 1 - Real.cos φ := by
    rw [hcos]
    nlinarith [hsq, hφ2, sq_nonneg φ, sq_nonneg (φ ^ 2), sq_nonneg (φ ^ 3)]
  have hsin1 : |Real.sin φ| ≤ φ := by
    have h := Real.abs_sin_le_abs (x := φ)
    rwa [abs_of_nonneg hφ0] at h
  have hsin2 : |Real.sin (2 * (q : ℝ) * φ)| ≤ 2 * (q : ℝ) * φ := by
    have h := Real.abs_sin_le_abs (x := 2 * (q : ℝ) * φ)
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) * φ)] at h
  have hprod : |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|
      ≤ 2 * (q : ℝ) * φ ^ 2 := by
    rw [abs_mul]
    calc |Real.sin φ| * |Real.sin (2 * (q : ℝ) * φ)|
        ≤ φ * (2 * (q : ℝ) * φ) :=
          mul_le_mul hsin1 hsin2 (abs_nonneg _) hφ0
      _ = 2 * (q : ℝ) * φ ^ 2 := by ring
  have ht1 : (0.05 / (q : ℝ) ^ 2) * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|
      ≤ (1 / 30 : ℝ) * φ ^ 2 := by
    calc (0.05 / (q : ℝ) ^ 2) * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|
        ≤ (0.05 / (q : ℝ) ^ 2) * (2 * (q : ℝ) * φ ^ 2) :=
          mul_le_mul_of_nonneg_left hprod hb
      _ = (0.1 / (q : ℝ)) * φ ^ 2 := by field_simp; ring
      _ ≤ (1 / 30 : ℝ) * φ ^ 2 := by
          have hq1 : (0.1 : ℝ) / (q : ℝ) ≤ 1 / 30 := by
            rw [div_le_iff₀ hQpos]
            have h30 : (1 / 30 : ℝ) * (q : ℝ) ≥ (1 / 30) * 3 :=
              mul_le_mul_of_nonneg_left hQ (by norm_num)
            linarith
          exact mul_le_mul_of_nonneg_right hq1 (sq_nonneg φ)
  have hsin_sq : (Real.sin (2 * (q : ℝ) * φ)) ^ 2 ≤ (2 * (q : ℝ) * φ) ^ 2 :=
    Real.sin_sq_le_sq
  have hcoef : 2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2)
      ≤ 2 * (0.05 / (q : ℝ) ^ 2) := by
    apply div_le_self _ _
    · positivity
    · linarith [hb]
  have ht2 : (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2)) *
        (Real.sin (2 * (q : ℝ) * φ)) ^ 2 ≤ (0.4 : ℝ) * φ ^ 2 := by
    calc (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2)) *
          (Real.sin (2 * (q : ℝ) * φ)) ^ 2
        ≤ (2 * (0.05 / (q : ℝ) ^ 2)) * ((2 * (q : ℝ) * φ) ^ 2) :=
          mul_le_mul hcoef hsin_sq (sq_nonneg _) (by positivity)
      _ = 0.4 * φ ^ 2 := by field_simp; ring
  linarith [hLHS, ht1, ht2, sq_nonneg φ]

/-- Helper: `|cos x| + |sin x|` is unchanged when `x` is shifted by a
    natural multiple of `π/2` (the shift swaps `|cos|` and `|sin|`). -/
lemma abs_cos_sin_add_nat_mul_pi_div_two (x : ℝ) (n : ℕ) :
    |Real.cos (x + (n : ℝ) * (Real.pi / 2))| + |Real.sin (x + (n : ℝ) * (Real.pi / 2))|
      = |Real.cos x| + |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    have heq : x + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)
        = (x + (n : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by rw [hcast]; ring
    rw [heq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg]
    linarith [ih]

/-- Helper: same, for shifting down by a natural multiple of `π/2`. -/
lemma abs_cos_sin_sub_nat_mul_pi_div_two (x : ℝ) (n : ℕ) :
    |Real.cos (x - (n : ℝ) * (Real.pi / 2))| + |Real.sin (x - (n : ℝ) * (Real.pi / 2))|
      = |Real.cos x| + |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    have heq : x - ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)
        = (x - (n : ℝ) * (Real.pi / 2)) - Real.pi / 2 := by rw [hcast]; ring
    rw [heq, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, abs_neg]
    linarith [ih]

/-- Helper: `|cos x| + |sin x|` is unchanged when `x` is shifted by an
    integer multiple of `π/2`. -/
lemma abs_cos_sin_add_int_mul_pi_div_two (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * (Real.pi / 2))| + |Real.sin (x + (k : ℝ) * (Real.pi / 2))|
      = |Real.cos x| + |Real.sin x| := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact abs_cos_sin_add_nat_mul_pi_div_two x n
  · have hcast : (((-↑n : ℤ)) : ℝ) = -(n : ℝ) := by simp
    rw [hcast]
    have heq : x + (-(n : ℝ)) * (Real.pi / 2) = x - (n : ℝ) * (Real.pi / 2) := by ring
    rw [heq]
    exact abs_cos_sin_sub_nat_mul_pi_div_two x n

/-- Helper: `||cos x| - |sin x||` is unchanged when `x` is shifted by a
    natural multiple of `π/2`. -/
lemma abs_sub_abs_cos_sin_add_nat_mul_pi_div_two (x : ℝ) (n : ℕ) :
    abs (|Real.cos (x + (n : ℝ) * (Real.pi / 2))| - |Real.sin (x + (n : ℝ) * (Real.pi / 2))|)
      = abs (|Real.cos x| - |Real.sin x|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    have heq : x + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)
        = (x + (n : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by rw [hcast]; ring
    rw [heq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg, abs_sub_comm]
    exact ih

/-- Helper: same, for shifting down by a natural multiple of `π/2`. -/
lemma abs_sub_abs_cos_sin_sub_nat_mul_pi_div_two (x : ℝ) (n : ℕ) :
    abs (|Real.cos (x - (n : ℝ) * (Real.pi / 2))| - |Real.sin (x - (n : ℝ) * (Real.pi / 2))|)
      = abs (|Real.cos x| - |Real.sin x|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    have heq : x - ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)
        = (x - (n : ℝ) * (Real.pi / 2)) - Real.pi / 2 := by rw [hcast]; ring
    rw [heq, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, abs_neg, abs_sub_comm]
    exact ih

/-- Helper: `||cos x| - |sin x||` is unchanged when `x` is shifted by an
    integer multiple of `π/2`. -/
lemma abs_sub_abs_cos_sin_add_int_mul_pi_div_two (x : ℝ) (k : ℤ) :
    abs (|Real.cos (x + (k : ℝ) * (Real.pi / 2))| - |Real.sin (x + (k : ℝ) * (Real.pi / 2))|)
      = abs (|Real.cos x| - |Real.sin x|) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact abs_sub_abs_cos_sin_add_nat_mul_pi_div_two x n
  · have hcast : (((-↑n : ℤ)) : ℝ) = -(n : ℝ) := by simp
    rw [hcast]
    have heq : x + (-(n : ℝ)) * (Real.pi / 2) = x - (n : ℝ) * (Real.pi / 2) := by ring
    rw [heq]
    exact abs_sub_abs_cos_sin_sub_nat_mul_pi_div_two x n

/-- Helper: `|cos x|` is unchanged when `x` is shifted by an integer
    multiple of `π`. -/
lemma abs_cos_add_int_mul_pi (x : ℝ) (n : ℤ) :
    |Real.cos (x + (n : ℝ) * Real.pi)| = |Real.cos x| := by
  rw [Real.cos_add_int_mul_pi, abs_mul]
  have h1 : |(-1 : ℝ) ^ n| = 1 := by
    rw [abs_zpow]
    simp
  rw [h1, one_mul]

/-- Theorem (PROVED in the source §2, RESTATED step 4): with b = 0.05/q^2
    and mu = (1/sqrt 2)/(1 + b), T_alpha h_q <= mu * h_q pointwise for
    every alpha in (pi/q) Z_q. The original statement (alpha arbitrary)
    is FALSE; see `one_mode_super_eigenfunction_false` below. The proof
    is the §1 reduction (theta = pi y/2 - alpha, theta - pi/4 = phi + k pi/2)
    plus the key inequality (**) `one_mode_key_inequality`. -/
theorem one_mode_super_eigenfunction (q : ℕ) (hq : q ≥ 3 ∧ q % 2 = 1)
    (α : ℝ) (hα : ∃ c : ℤ, α = Real.pi * (c : ℝ) / (q : ℝ)) (y : ℝ) :
    transferOp α (oneModeH q) y ≤ oneModeMu q * oneModeH q y := by
  obtain ⟨c, hc⟩ := hα
  obtain ⟨m, hm⟩ : Odd q := Nat.odd_iff.mpr hq.2
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hb : (0 : ℝ) ≤ 0.05 / (q : ℝ) ^ 2 := by positivity
  have hb1 : (0 : ℝ) < 1 + 0.05 / (q : ℝ) ^ 2 := by linarith
  have hmq : ((q : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  -- Step 0: write θ - π/4 = φ + k·(π/2) with |φ| ≤ π/4.
  obtain ⟨k, φ, hφeq, hφabs⟩ : ∃ k : ℤ, ∃ φ : ℝ,
      Real.pi * y / 2 - α - Real.pi / 4 = φ + (k : ℝ) * (Real.pi / 2) ∧
        |φ| ≤ Real.pi / 4 := by
    set t : ℝ := (Real.pi * y / 2 - α - Real.pi / 4) / (Real.pi / 2) with ht
    refine ⟨⌊t + 1 / 2⌋, Real.pi * y / 2 - α - Real.pi / 4
        - (⌊t + 1 / 2⌋ : ℝ) * (Real.pi / 2), by ring, ?_⟩
    have h1 : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have h2 : t + 1 / 2 < (⌊t + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hφeq : Real.pi * y / 2 - α - Real.pi / 4 - (⌊t + 1 / 2⌋ : ℝ) * (Real.pi / 2)
        = (t - (⌊t + 1 / 2⌋ : ℝ)) * (Real.pi / 2) := by
      rw [ht, sub_mul, div_mul_cancel₀ _ (show Real.pi / 2 ≠ 0 by positivity)]
    rw [hφeq, abs_mul, abs_of_pos (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])]
    have h3 : |t - (⌊t + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |t - (⌊t + 1 / 2⌋ : ℝ)| * (Real.pi / 2) ≤ (1 / 2) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_right h3 (by linarith [Real.pi_pos])
      _ = Real.pi / 4 := by ring
  have hθ : Real.pi * y / 2 - α = Real.pi / 4 + φ + (k : ℝ) * (Real.pi / 2) := by
    linarith
  have hφlo : -(Real.pi / 4) ≤ φ := by
    have h := abs_le.mp hφabs
    linarith
  have hφhi : φ ≤ Real.pi / 4 := by
    have h := abs_le.mp hφabs
    linarith
  have hcos_nn : (0 : ℝ) ≤ Real.cos (Real.pi / 4 + φ) := by
    apply Real.cos_nonneg_of_mem_Icc
    rw [Set.mem_Icc]
    constructor <;> linarith [Real.pi_pos, hφlo, hφhi]
  have hsin_nn : (0 : ℝ) ≤ Real.sin (Real.pi / 4 + φ) := by
    apply Real.sin_nonneg_of_mem_Icc
    rw [Set.mem_Icc]
    constructor <;> linarith [Real.pi_pos, hφlo, hφhi]
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsimp : ∀ x : ℝ, Real.sqrt 2 * (x * (Real.sqrt 2 / 2)) = x := by
    intro x
    calc Real.sqrt 2 * (x * (Real.sqrt 2 / 2)) = x * (Real.sqrt 2 * Real.sqrt 2 / 2) := by ring
      _ = x := by rw [hsqrt2]; norm_num
  -- (i) W₁ + W₂ = √2 cos φ.
  have hsum : |Real.cos (Real.pi * y / 2 - α)| + |Real.sin (Real.pi * y / 2 - α)|
      = Real.sqrt 2 * Real.cos φ := by
    rw [hθ, abs_cos_sin_add_int_mul_pi_div_two, abs_of_nonneg hcos_nn,
      abs_of_nonneg hsin_nn]
    have h := Real.cos_sub (Real.pi / 4 + φ) (Real.pi / 4)
    rw [show Real.pi / 4 + φ - Real.pi / 4 = φ by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    rw [h, mul_add, hsimp, hsimp]
  -- (i′) ||W₁| - |W₂|| = √2 |sin φ|.
  have hdiff : abs (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|)
      = Real.sqrt 2 * |Real.sin φ| := by
    rw [hθ, abs_sub_abs_cos_sin_add_int_mul_pi_div_two, abs_of_nonneg hcos_nn,
      abs_of_nonneg hsin_nn, abs_sub_comm]
    have h2 := Real.sin_sub (Real.pi / 4 + φ) (Real.pi / 4)
    rw [show Real.pi / 4 + φ - Real.pi / 4 = φ by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h2
    have h3 : Real.sin (Real.pi / 4 + φ) - Real.cos (Real.pi / 4 + φ)
        = Real.sqrt 2 * Real.sin φ := by
      rw [h2, mul_sub, hsimp, hsimp]
    have h4 : abs (Real.sin (Real.pi / 4 + φ) - Real.cos (Real.pi / 4 + φ))
        = Real.sqrt 2 * |Real.sin φ| := by
      rw [h3, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2)]
    rw [h4]
  -- (ii) |cos (π q y)| = |sin (2 q φ)|.
  have hC : |Real.cos (Real.pi * (q : ℝ) * y)| = |Real.sin (2 * (q : ℝ) * φ)| := by
    have hα2 : 2 * (q : ℝ) * α = 2 * Real.pi * (c : ℝ) := by
      have h1 : (q : ℝ) * (Real.pi * (c : ℝ) / (q : ℝ)) = Real.pi * (c : ℝ) := by
        rw [← mul_div_assoc, mul_comm ((q : ℝ)) (Real.pi * (c : ℝ)), mul_div_assoc,
          div_self hqne, mul_one]
      calc 2 * (q : ℝ) * α = 2 * ((q : ℝ) * (Real.pi * (c : ℝ) / (q : ℝ))) := by
            rw [hc]; ring
        _ = 2 * (Real.pi * (c : ℝ)) := by rw [h1]
        _ = 2 * Real.pi * (c : ℝ) := by ring
    have hpy : Real.pi * (q : ℝ) * y
        = 2 * (q : ℝ) * (Real.pi * y / 2 - α) + (c : ℝ) * (2 * Real.pi) := by
      linear_combination hα2
    have h2qθ : 2 * (q : ℝ) * (Real.pi * y / 2 - α)
        = (Real.pi / 2 + 2 * (q : ℝ) * φ) + ((m : ℝ) + (q : ℝ) * (k : ℝ)) * Real.pi := by
      rw [hθ]
      linear_combination (Real.pi / 2) * hmq
    have hcast : ((m : ℝ) + (q : ℝ) * (k : ℝ))
        = (((m : ℤ) + (q : ℤ) * k : ℤ) : ℝ) := by simp
    rw [hpy, Real.cos_add_int_mul_two_pi, h2qθ, hcast, abs_cos_add_int_mul_pi,
      show Real.pi / 2 + 2 * (q : ℝ) * φ = 2 * (q : ℝ) * φ + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, abs_neg]
  -- The test function at y/2 and (y+1)/2.
  have hh_half : oneModeH q (y / 2)
      = 1 - (0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y) := by
    show 1 - (0.05 / (q : ℝ) ^ 2) * Real.cos (2 * Real.pi * (q : ℝ) * (y / 2))
        = 1 - (0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
    rw [show 2 * Real.pi * (q : ℝ) * (y / 2) = Real.pi * (q : ℝ) * y by ring]
  have hh_one : oneModeH q ((y + 1) / 2)
      = 1 + (0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y) := by
    show 1 - (0.05 / (q : ℝ) ^ 2) * Real.cos (2 * Real.pi * (q : ℝ) * ((y + 1) / 2))
        = 1 + (0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
    have hcos : Real.cos (2 * Real.pi * (q : ℝ) * ((y + 1) / 2))
        = -Real.cos (Real.pi * (q : ℝ) * y) := by
      have e1 : 2 * Real.pi * (q : ℝ) * ((y + 1) / 2)
          = (Real.pi * (q : ℝ) * y + Real.pi) + (((m : ℤ) : ℝ)) * (2 * Real.pi) := by
        rw [hmq]
        push_cast
        ring
      rw [e1, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    rw [hcos]
    ring
  -- h(y) in terms of sin²(2qφ).
  have hh_y : oneModeH q y = 1 + 0.05 / (q : ℝ) ^ 2
      - 2 * (0.05 / (q : ℝ) ^ 2) * (Real.sin (2 * (q : ℝ) * φ)) ^ 2 := by
    show 1 - (0.05 / (q : ℝ) ^ 2) * Real.cos (2 * Real.pi * (q : ℝ) * y)
        = 1 + 0.05 / (q : ℝ) ^ 2
          - 2 * (0.05 / (q : ℝ) ^ 2) * (Real.sin (2 * (q : ℝ) * φ)) ^ 2
    have hcos2 : Real.cos (2 * Real.pi * (q : ℝ) * y)
        = 2 * (Real.cos (Real.pi * (q : ℝ) * y)) ^ 2 - 1 := by
      rw [show 2 * Real.pi * (q : ℝ) * y = 2 * (Real.pi * (q : ℝ) * y) by ring,
        Real.cos_two_mul]
    rw [hcos2]
    have hC2 : (Real.cos (Real.pi * (q : ℝ) * y)) ^ 2
        = (Real.sin (2 * (q : ℝ) * φ)) ^ 2 := by
      rw [← sq_abs (Real.cos (Real.pi * (q : ℝ) * y)), hC, sq_abs]
    rw [hC2]
    ring
  -- The key inequality (**) at φ (applied to -φ when φ < 0).
  have hkey : 1 - Real.cos φ ≥ (0.05 / (q : ℝ) ^ 2)
        * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|
      + (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2))
        * (Real.sin (2 * (q : ℝ) * φ)) ^ 2 := by
    rcases le_total 0 φ with hφ0 | hφ0
    · exact one_mode_key_inequality q hq.1 φ ⟨hφ0, hφhi⟩
    · have h := one_mode_key_inequality q hq.1 (-φ)
        ⟨by linarith, by linarith [hφlo]⟩
      rw [Real.cos_neg, show 2 * (q : ℝ) * (-φ) = -(2 * (q : ℝ) * φ) by ring,
        Real.sin_neg, Real.sin_neg, neg_mul_neg, neg_sq] at h
      exact h
  -- Expand the operator.
  have hLHS : transferOp α (oneModeH q) y
      = (1 / 2) * ((|Real.cos (Real.pi * y / 2 - α)| + |Real.sin (Real.pi * y / 2 - α)|)
          - (0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
            * (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|)) := by
    show (1 / 2) * (|Real.cos (Real.pi * y / 2 - α)| * oneModeH q (y / 2)
        + |Real.sin (Real.pi * y / 2 - α)| * oneModeH q ((y + 1) / 2)) = _
    rw [hh_half, hh_one]
    ring
  -- The cross term is bounded by its absolute value.
  have hprod : |(0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
        * (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|)|
      = (0.05 / (q : ℝ) ^ 2) * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)| * Real.sqrt 2 := by
    rw [abs_mul, abs_mul, hC, hdiff, abs_mul, abs_of_nonneg hb]
    ring
  have hle : -(0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
        * (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|)
      ≤ (0.05 / (q : ℝ) ^ 2) * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)| * Real.sqrt 2 := by
    have h := neg_le_abs ((0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
        * (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|))
    rw [hprod] at h
    have e : -(0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
          * (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|)
        = -((0.05 / (q : ℝ) ^ 2) * Real.cos (Real.pi * (q : ℝ) * y)
          * (|Real.cos (Real.pi * y / 2 - α)| - |Real.sin (Real.pi * y / 2 - α)|)) := by ring
    rw [e]; exact h
  have hbound : transferOp α (oneModeH q) y
      ≤ (1 / Real.sqrt 2) * (Real.cos φ + (0.05 / (q : ℝ) ^ 2)
          * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|) := by
    have hsqrt : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), div_mul_eq_mul_div, one_mul,
        div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))),
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hLHS, hsum, hsqrt]
    linarith [hle]
  have hfin : (1 / Real.sqrt 2) * (Real.cos φ + (0.05 / (q : ℝ) ^ 2)
        * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|)
      ≤ oneModeMu q * oneModeH q y := by
    have hstep : Real.cos φ + (0.05 / (q : ℝ) ^ 2)
          * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|
        ≤ 1 - (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2))
          * (Real.sin (2 * (q : ℝ) * φ)) ^ 2 := by linarith [hkey]
    have hmul : (1 / Real.sqrt 2) * (Real.cos φ + (0.05 / (q : ℝ) ^ 2)
          * |Real.sin φ * Real.sin (2 * (q : ℝ) * φ)|)
        ≤ (1 / Real.sqrt 2) * (1 - (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2))
          * (Real.sin (2 * (q : ℝ) * φ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    have hmu_eq : (1 / Real.sqrt 2) * (1 - (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2))
          * (Real.sin (2 * (q : ℝ) * φ)) ^ 2)
        = oneModeMu q * oneModeH q y := by
      rw [hh_y]
      show (1 / Real.sqrt 2) * (1 - (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2))
          * (Real.sin (2 * (q : ℝ) * φ)) ^ 2)
        = ((1 / Real.sqrt 2) / (1 + 0.05 / (q : ℝ) ^ 2))
          * (1 + 0.05 / (q : ℝ) ^ 2 - 2 * (0.05 / (q : ℝ) ^ 2) * (Real.sin (2 * (q : ℝ) * φ)) ^ 2)
      have h1b : (1 : ℝ) + 0.05 / (q : ℝ) ^ 2 ≠ 0 := ne_of_gt hb1
      have hsqrt_ne : Real.sqrt 2 ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      field_simp [h1b, hsqrt_ne]
    exact hmul.trans_eq hmu_eq
  exact hbound.trans hfin

/-- Counterexample to `one_mode_super_eigenfunction` as stated
    (machine-checked, step 4): at q = 3, α = π/4, y = 1 one has
    (T_α h_3)(1) = √2/2 while μ_3 h_3(1) = (1/√2)(1-b)/(1+b)
    with b = 0.05/9 > 0, so (T_α h_3)(1) > μ_3 h_3(1). -/
theorem one_mode_super_eigenfunction_false :
    ¬ ∀ (q : ℕ), q ≥ 3 ∧ q % 2 = 1 → ∀ (α y : ℝ),
      transferOp α (oneModeH q) y ≤ oneModeMu q * oneModeH q y := by
  intro h
  have h3 := h 3 ⟨by norm_num, by norm_num⟩ (Real.pi / 4) 1
  have hcos3 : Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_nat_mul_pi]
    norm_num
  have hcos6 : Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) * (1 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) * (1 : ℝ) = ((6 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_nat_mul_pi]
    norm_num
  have hh_half : oneModeH 3 (1 / 2 : ℝ) = 1 + 0.05 / 9 := by
    simp only [oneModeH]
    rw [hcos3]
    norm_num
  have hh_one : oneModeH 3 (1 : ℝ) = 1 - 0.05 / 9 := by
    simp only [oneModeH]
    rw [show (2 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) * (1 : ℝ)
        = 2 * Real.pi * ((3 : ℕ) : ℝ) * (1 : ℝ) by ring]
    rw [hcos6]
    norm_num
  have hLHS : transferOp (Real.pi / 4) (oneModeH 3) 1 = Real.sqrt 2 / 2 := by
    simp only [transferOp]
    rw [show Real.pi * (1 : ℝ) / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four,
      abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity),
      show (1 : ℝ) / 2 = 1 / 2 by norm_num, hh_half,
      show ((1 : ℝ) + 1) / 2 = (1 : ℝ) by norm_num, hh_one]
    ring
  have hRHS : oneModeMu 3 * oneModeH 3 1
      = (1 / Real.sqrt 2) / (1 + 0.05 / 9) * (1 - 0.05 / 9) := by
    simp only [oneModeMu, oneModeH]
    rw [show (2 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) * (1 : ℝ)
        = 2 * Real.pi * ((3 : ℕ) : ℝ) * (1 : ℝ) by ring]
    rw [hcos6]
    norm_num
  rw [hLHS, hRHS] at h3
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : ((1 : ℝ) - 0.05 / 9) / ((1 : ℝ) + 0.05 / 9) < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 + 0.05 / 9)]
    norm_num
  have h4 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), div_mul_eq_mul_div, one_mul,
      div_eq_iff (ne_of_gt hsqrt), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (1 / Real.sqrt 2) / (1 + 0.05 / 9) * (1 - 0.05 / 9)
      < Real.sqrt 2 / 2 := by
    have h3' : (1 / Real.sqrt 2) / (1 + 0.05 / 9) * (1 - 0.05 / 9)
        = (1 / Real.sqrt 2) * ((1 - 0.05 / 9) / (1 + 0.05 / 9)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [h3']
    calc (1 / Real.sqrt 2) * ((1 - 0.05 / 9) / (1 + 0.05 / 9))
        < (1 / Real.sqrt 2) * 1 :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 1 / Real.sqrt 2 := mul_one _
      _ = Real.sqrt 2 / 2 := h4
  linarith [h3, h2]

/-- Companion lemma (source §3): for every odd q >= 3, the l^1 norm
    bound ||g_hat_S||_1 <= (2 mu_q)^{m+1} for every m, S, and
    (c_j) in F_q^{m+1}, with C_q = 1 exactly (h_q(0) = min h_q).
    The norm is a placeholder here: it needs the Fourier set-up of
    `analysis-rs-fq-companion.md` §2 (pairing recursion, Lemma B5'). -/
theorem one_mode_companion_lemma (q : ℕ) (hq : q ≥ 3 ∧ q % 2 = 1)
    (m : ℕ) : True := by
  sorry -- TODO (step 2): pairing recursion + Lemma B5' applied to one_mode_super_eigenfunction; needs the F_q Fourier framework (first missing lemma for the assembly half).

/- Taylor tail bound for exp, used for the rigorous log bounds below:
    exact terms through x^5/120, geometric tail. -/
lemma exp_le_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ ∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ)
      + x ^ 6 / (120 * (6 - x)) := by
  have hfact : ∀ n : ℕ, (720 : ℝ) * 6 ^ n ≤ (Nat.factorial (n + 6) : ℕ) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : Nat.factorial (n + 1 + 6) = (n + 7) * Nat.factorial (n + 6) := by
        rw [show n + 1 + 6 = (n + 6) + 1 from rfl, Nat.factorial_succ]
      have h2 : (720 : ℝ) * 6 ^ (n + 1) = 6 * (720 * 6 ^ n) := by ring
      have h3 : ((Nat.factorial (n + 1 + 6) : ℕ) : ℝ)
          = ((n + 7 : ℕ) : ℝ) * (Nat.factorial (n + 6) : ℝ) := by
        exact_mod_cast h1
      rw [h2, h3]
      calc (6 : ℝ) * (720 * 6 ^ n) ≤ 6 * (Nat.factorial (n + 6) : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ ((n + 7 : ℕ) : ℝ) * (Nat.factorial (n + 6) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (by omega : 6 ≤ n + 7)
  have hsumm : Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hsplit : (∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ))
      = (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
        + ∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ) :=
    (hsumm.sum_add_tsum_nat_add 6).symm
  have htail : (∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ))
      ≤ x ^ 6 / (120 * (6 - x)) := by
    have hterm : ∀ n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)
        ≤ (x ^ 6 / 720) * (x / 6) ^ n := by
      intro n
      have h1 : (0 : ℝ) < (Nat.factorial (n + 6) : ℕ) := by
        exact_mod_cast Nat.factorial_pos _
      calc x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)
          ≤ x ^ (n + 6) / (720 * 6 ^ n) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact_mod_cast hfact n
        _ = (x ^ 6 / 720) * (x / 6) ^ n := by
            rw [div_pow, pow_add]
            field_simp
    have hsum_tail : Summable (fun n : ℕ => x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)) :=
      (summable_nat_add_iff 6).mpr hsumm
    have hsum_geom : Summable (fun n : ℕ => (x ^ 6 / 720) * (x / 6) ^ n) := by
      apply Summable.mul_left
      exact summable_geometric_of_lt_one (by positivity) (by linarith : x / 6 < 1)
    have h6x : (6 : ℝ) - x ≠ 0 := by linarith
    have h16 : (1 : ℝ) - x / 6 ≠ 0 := by linarith
    calc (∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ))
        ≤ ∑' n : ℕ, (x ^ 6 / 720) * (x / 6) ^ n :=
          Summable.tsum_le_tsum hterm hsum_tail hsum_geom
      _ = (x ^ 6 / 720) * (1 - x / 6)⁻¹ := by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) (by linarith : x / 6 < 1)]
      _ = x ^ 6 / (120 * (6 - x)) := by
          field_simp
          ring
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := by
    simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := hexp
    _ = (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
          + ∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ) := hsplit
    _ ≤ (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
          + x ^ 6 / (120 * (6 - x)) := by linarith [htail]

/-- Two-sided rigorous bounds on log (1 + 0.05/9) = log (181/180). -/
lemma log181_lo : (0.007992 : ℝ) * 0.6931471808
    < Real.log (1 + 0.05 / (3 : ℝ) ^ 2) := by
  have ha0 : (0 : ℝ) ≤ 0.007992 * 0.6931471808 := by norm_num
  have ha1 : (0.007992 : ℝ) * 0.6931471808 ≤ 1 := by norm_num
  have h : Real.exp (0.007992 * 0.6931471808) < 1 + 0.05 / (3 : ℝ) ^ 2 := by
    calc Real.exp (0.007992 * 0.6931471808)
        ≤ ∑ i ∈ Finset.range 6, (0.007992 * 0.6931471808) ^ i / (Nat.factorial i : ℝ)
          + (0.007992 * 0.6931471808) ^ 6
            / (120 * (6 - 0.007992 * 0.6931471808)) :=
          exp_le_taylor6 ha0 ha1
      _ < 1 + 0.05 / (3 : ℝ) ^ 2 := by norm_num [Finset.sum_range_succ]
  have h2 : Real.log (Real.exp (0.007992 * 0.6931471808))
      < Real.log (1 + 0.05 / (3 : ℝ) ^ 2) :=
    (Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)).mpr h
  rwa [Real.log_exp] at h2

lemma log181_hi : Real.log (1 + 0.05 / (3 : ℝ) ^ 2)
    < (0.007994 : ℝ) * 0.6931471803 := by
  have hb : (0 : ℝ) ≤ 0.007994 * 0.6931471803 := by norm_num
  have h : (1 + 0.05 / (3 : ℝ) ^ 2) < Real.exp (0.007994 * 0.6931471803) := by
    calc (1 + 0.05 / (3 : ℝ) ^ 2)
        < ∑ i ∈ Finset.range 6, (0.007994 * 0.6931471803) ^ i / (Nat.factorial i : ℝ) := by
          norm_num [Finset.sum_range_succ]
      _ ≤ Real.exp (0.007994 * 0.6931471803) :=
          Real.sum_le_exp_of_nonneg hb 6
  have h2 : Real.log (1 + 0.05 / (3 : ℝ) ^ 2)
      < Real.log (Real.exp (0.007994 * 0.6931471803)) :=
    (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).mpr h
  rwa [Real.log_exp] at h2

/-- The rate at q = 3 (source §0 table): r_3 = log_2(1 + 0.05/9)
    = 0.007993 (rounded; the table value). -/
theorem one_mode_rate_q3 :
    |oneModeRate 3 - 0.007993| < 0.000001 := by
  have hrate : |Real.logb 2 (1 + 0.05 / (3 : ℝ) ^ 2) - 0.007993| < 0.000001 := by
    have hLlo : (0.007992 : ℝ) < Real.logb 2 (1 + 0.05 / (3 : ℝ) ^ 2) := by
      show (0.007992 : ℝ) < Real.log (1 + 0.05 / (3 : ℝ) ^ 2) / Real.log 2
      rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      calc (0.007992 : ℝ) * Real.log 2 < 0.007992 * 0.6931471808 :=
            mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num)
        _ < Real.log (1 + 0.05 / (3 : ℝ) ^ 2) := log181_lo
    have hLhi : Real.logb 2 (1 + 0.05 / (3 : ℝ) ^ 2) < 0.007994 := by
      show Real.log (1 + 0.05 / (3 : ℝ) ^ 2) / Real.log 2 < 0.007994
      rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      calc Real.log (1 + 0.05 / (3 : ℝ) ^ 2) < 0.007994 * 0.6931471803 := log181_hi
        _ < 0.007994 * Real.log 2 :=
            mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num)
    rw [abs_lt]
    constructor <;> linarith [hLlo, hLhi]
  have hconv : oneModeRate 3 = Real.logb 2 (1 + 0.05 / (3 : ℝ) ^ 2) := by
    simp [oneModeRate]
  rw [hconv]
  exact hrate

/-- The q = 3 constants (source §0 table): b = 0.005556,
    mu_3 = 0.703200, rho_3 = 2 mu_3 = 1.406400, r_3 = 0.007993.
    Recorded as rounded values; the exact identities are the
    definitions oneModeMu / oneModeRate above. -/
theorem one_mode_table_q3 :
    |oneModeMu 3 - 0.703200| < 0.000001 ∧
      |oneModeRate 3 - 0.007993| < 0.000001 := by
  have hmu : |(1 / Real.sqrt 2) / (1 + 0.05 / (3 : ℝ) ^ 2) - 0.703200|
      < 0.000001 := by
    have h1 : (1.4142135 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h2 : Real.sqrt 2 < 1.4142136 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h3 : (1 : ℝ) / 1.4142136 < 1 / Real.sqrt 2 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) h2
    have h4 : (1 : ℝ) / Real.sqrt 2 < 1 / 1.4142135 :=
      one_div_lt_one_div_of_lt (by norm_num) h1
    have hmu_lo : (0.703199 : ℝ) < (1 / Real.sqrt 2) / (1 + 0.05 / (3 : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 0.05 / (3 : ℝ) ^ 2)]
      have h5 : (0.703199 : ℝ) * (1 + 0.05 / (3 : ℝ) ^ 2) < 1 / 1.4142136 := by norm_num
      linarith [h3, h5]
    have hmu_hi : (1 / Real.sqrt 2) / (1 + 0.05 / (3 : ℝ) ^ 2) < 0.703201 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 + 0.05 / (3 : ℝ) ^ 2)]
      have h6 : (1 : ℝ) / 1.4142135 < 0.703201 * (1 + 0.05 / (3 : ℝ) ^ 2) := by norm_num
      linarith [h4, h6]
    rw [abs_lt]
    constructor <;> linarith [hmu_lo, hmu_hi]
  have hconv : oneModeMu 3 = (1 / Real.sqrt 2) / (1 + 0.05 / (3 : ℝ) ^ 2) := by
    simp [oneModeMu]
  rw [hconv]
  exact ⟨hmu, one_mode_rate_q3⟩

/-- The Barabanov family (source §1): 32 translates
    h^{(s)}(y) = 1 - a cos(2 pi (y - s)), a = 0.06,
    s in {0, 1/32, ..., 31/32}. -/
noncomputable def barabanovH (s : ℕ) (y : ℝ) : ℝ :=
  1 - 0.06 * Real.cos (2 * Real.pi * (y - (s : ℝ) / 32))

/-- Barabanov rate identity (PROVED, rational computation):
    rho = 2 mu = 2 * 0.678 = 1.356. -/
theorem barabanov_rho : (2 : ℚ) * (678 / 1000) = 1356 / 1000 := by norm_num

/-- Barabanov constant identity (PROVED, rational computation):
    C = (1 + a)/(1 - a) = 1.06/0.94 = 53/47 = 1.1277 (rounded). -/
theorem barabanov_C : (106 : ℚ) / 94 = 53 / 47 := by norm_num

/-- Theorem (switched super-eigenfunction, PROVED in the source §1):
    with mu = 0.678, for every i in {0, ..., 31} and every
    alpha in [0, pi) there is a j = sigma(i, alpha) in {0, ..., 31}
    such that T_alpha h^{(i)} <= mu * h^{(j)} pointwise on [0,1].
    The switch sigma is the argmin rule of the source. -/
theorem barabanov_switched (i : ℕ) (hi : i < 32) (α : ℝ)
    (hα : 0 ≤ α ∧ α < Real.pi) :
    ∃ j : ℕ, j < 32 ∧ ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      transferOp α (barabanovH i) y ≤ 0.678 * barabanovH j y := by
  sorry -- TODO (step 2): the switched super-eigenfunction inequality + Lipschitz-bridge certificate (first missing lemma): grid evaluation (y-grid 16384, alpha-grid 1024) plus exact Lipschitz bounds Lip_y <= 2.1091, Lip_alpha <= 1.06. Certified min g = 0.004607 > 0.

/-- The certified minimum (source §1, §5): with the argmin switch,
    g_{i,alpha}(y) = mu h^{(sigma(i,alpha))}(y) - (T_alpha h^{(i)})(y)
    has certified min 0.004607 > 0 (grid min 0.006298, bridges
    6.4e-5 in y and 1.63e-3 in alpha). -/
theorem barabanov_certified_min (i : ℕ) (hi : i < 32) (α : ℝ)
    (hα : 0 ≤ α ∧ α < Real.pi) (y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    ∃ j : ℕ, j < 32 ∧
      0.004607 ≤ 0.678 * barabanovH j y - transferOp α (barabanovH i) y := by
  sorry -- TODO (step 2): grid + Lipschitz-bridge certificate; needs the same real-analysis / trig apparatus as barabanov_switched (first missing lemma).

/-- Theorem (companion lemma, q-uniform, PROVED in the source §2):
    for every prime q, every m, every S and every (c_j) in F_q^{m+1},
    ||g_hat_S||_1 <= C (2 mu)^{m+1} with C = (1+a)/(1-a) = 1.1277
    and 2 mu = rho = 1.356. Placeholder: the norm needs the Fourier
    framework of the fq file §2. -/
theorem barabanov_companion_q_uniform (q : ℕ) (hq : Nat.Prime q)
    (m : ℕ) : True := by
  sorry -- TODO (step 2): pairing recursion with the switch (induction over the bits, using barabanov_switched at each step); needs the F_q Fourier framework.

/- Corollary (Theorem 3, q-uniform rate, PROVED in the source §2):
    for every prime q and every F_q-linear form L, in both
    conventions, |E[chi(u) omega^{L(b(u))}]| <= D (2 + ln l) l^{-r}
    with D = C rho = 1.5291 and r = 1/2 - log_2 rho = 0.0606, the
    same constants for every q. `E l` is a placeholder for the
    character-sum expectation at prime l; replace it by the real
    definition in step 2. -/
variable (E : ℕ → ℝ)

theorem theorem3_q_uniform_rate (q : ℕ) (hq : Nat.Prime q) (ℓ : ℕ)
    (hℓ : Nat.Prime ℓ) :
    E ℓ ≤ 1.5291 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0606 : ℝ) := by
  -- FALSE as stated (step 4): `E` is an arbitrary function with no
  -- hypotheses, so the bound cannot hold for all `E`.
  -- See theorem3_q_uniform_rate_false below. BLOCKED (step 4): no honest
  -- minimal repair is provable in this file. The decay ℓ^{-0.0606} is
  -- the whole content of the statement; it follows only from the real
  -- character-sum definition of `E` (`analysis-rs-degree1.md` §5, not
  -- formalised here) plus `barabanov_companion_q_uniform` (a `True`
  -- placeholder above). Every hypothesis bounding `E` strongly enough to
  -- imply the conclusion is the conclusion itself (circular); the natural
  -- a priori bound `|E| ≤ 1` provably does not imply it (the right side
  -- tends to 0 as ℓ → ∞, so `E ≡ 1` refutes it for large ℓ). Leave the
  -- sorry; the repair needs the Fourier framework, not a new hypothesis.
  sorry

/-- Counterexample to `theorem3_q_uniform_rate` as stated
    (machine-checked, step 4): with `F ≡ 100`, q = ℓ = 2, the right
    side is < 100 (log 2 < 0.693147181 and 2^(-0.0606) ≤ 1, so the
    right side is < 1.5291 * 2.693147181 < 100). -/
theorem theorem3_q_uniform_rate_false :
    ¬ ∀ (F : ℕ → ℝ) (q ℓ : ℕ), Nat.Prime q → Nat.Prime ℓ →
      F ℓ ≤ 1.5291 * (2 + Real.log ℓ) * (ℓ : ℝ) ^ (-0.0606 : ℝ) := by
  intro h
  have h2 := h (fun _ => 100) 2 2 Nat.prime_two Nat.prime_two
  simp only [Nat.cast_ofNat] at h2
  have hrpow : (2 : ℝ) ^ (-0.0606 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hbound : 1.5291 * (2 + Real.log 2) * (2 : ℝ) ^ (-0.0606 : ℝ) < 100 := by
    have h1 : (2 : ℝ) + Real.log 2 ≤ 2 + 0.693147181 := by
      linarith [Real.log_two_lt_d9]
    have h2' : (1.5291 : ℝ) * (2 + Real.log 2) ≤ 1.5291 * (2 + 0.693147181) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : (1.5291 : ℝ) * (2 + Real.log 2) * (2 : ℝ) ^ (-0.0606 : ℝ)
        ≤ 1.5291 * (2 + 0.693147181) * 1 :=
      mul_le_mul h2' hrpow (by positivity) (by norm_num)
    calc (1.5291 : ℝ) * (2 + Real.log 2) * (2 : ℝ) ^ (-0.0606 : ℝ)
        ≤ 1.5291 * (2 + 0.693147181) * 1 := h3
      _ < 100 := by norm_num
  linarith [h2, hbound]
