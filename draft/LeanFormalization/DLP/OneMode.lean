import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- Theorem (PROVED in the source §2): with b = 0.05/q^2 and
    mu = (1/sqrt 2)/(1 + b), T_alpha h_q <= mu * h_q pointwise for
    every alpha in (pi/q) Z_q. The proof is the three-line estimate
    (**) : 1 - cos phi >= b |sin phi sin(2 q phi)|
    + [2b/(1+b)] sin^2(2 q phi), via 1 - cos phi >= 0.47 phi^2 and
    |sin x| <= |x|. -/
theorem one_mode_super_eigenfunction (q : ℕ) (hq : q ≥ 3 ∧ q % 2 = 1)
    (α : ℝ) (y : ℝ) :
    transferOp α (oneModeH q) y ≤ oneModeMu q * oneModeH q y := by
  sorry -- TODO (step 2): the (**) estimate; needs real analysis (1 - cos phi >= 0.47 phi^2 on [0, pi/4], |sin x| <= |x|) and the margin inequality one_mode_margin above.

/-- The key inequality (**) itself, as a standalone statement. -/
theorem one_mode_key_inequality (q : ℕ) (hq : q ≥ 3) (φ : ℝ)
    (hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 4) :
    1 - Real.cos φ ≥ (0.05 / (q : ℝ) ^ 2) *
        |Real.sin φ * Real.sin (2 * q * φ)| +
      (2 * (0.05 / (q : ℝ) ^ 2) / (1 + 0.05 / (q : ℝ) ^ 2)) *
        (Real.sin (2 * q * φ)) ^ 2 := by
  sorry -- TODO (step 2): needs (1 - cos phi)/phi^2 decreasing on [0, pi/4] with minimum 0.4748... at phi = pi/4, plus |sin x| <= |x|.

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
  sorry -- TODO (step 2): assembly of barabanov_companion_q_uniform via analysis-rs-degree1.md §5; needs the character-sum expectation defined and the rho/rho-rate identities (barabanov_rho, barabanov_C above) in real form.
