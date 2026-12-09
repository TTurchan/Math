/-
  DRAFT — 4-twirl axis-s simultaneous goodness (BACKLOG rank 19, (b)
  draft for a future Mathlib build).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see ~/workspace/lean-formalization/STATUS.md).
  It is a text draft only: no Lean process has touched it.

  Sources:
    ~/workspace/bqp-bpp/analysis-4twirl-axis.md (collation sections 45)
    ~/workspace/bqp-bpp/analysis-axis-s1-neq-1.md (collation section 48)

  Supporting drafts, BY REFERENCE ONLY (do not restate their proofs):
    LeanFormalization/Thm11.lean — Theorem 11, the Paley-Zygmund
      failure: with the proved (rho, eta), max g < 0 for the PZ
      function g. That is a theorem about the PZ inequality, not about
      the moments; it is unaffected by Theorem S3 below.
    LeanFormalization/Cantelli.lean — Lemma S2 / Cantelli, finite form:
      the sharp second-moment lower tail LB2(u) =
      (1 - u)^2 / (rho + (1 - u)^2), which replaces Paley-Zygmund in
      the proof of Theorem S3 below.

  FIRST MISSING LEMMA: the equidistribution Lemma E (axis leading
  coefficients) together with the Weingarten 4-twirl on U(3): the exact
  S_b, S_c, S_d var/cov constants and hence the limits
  (rho, eta) = (0.138986, 0.083625) for axis s = (1, 0, ..., 0).
  Mathlib has no Haar measure / Weingarten calculus on U(3) yet.
  Everything in this file takes those constants (and the Cantelli
  bound from Cantelli.lean) as hypotheses.

  NOTE on the two "Theorem S3"s in the source notes: WS1's Theorem S3
  is the axis simultaneous-goodness statement below; WS2's "Theorem S3"
  is the mean bound E[TV_b] >= sqrt(10)/12 below. They are different
  theorems and are kept separate here.
-/
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

open Finset Filter

/- The Cantelli lower-tail function LB2 from Cantelli.lean (Lemma S2):
   LB2(u) = (1 - u)^2 / (rho + (1 - u)^2). Restated here only as a
   definition so the g-function below can be written down; the bound
   itself is proved in LeanFormalization/Cantelli.lean. -/

noncomputable def lb2 (ρ u : ℝ) : ℝ := (1 - u) ^ 2 / (ρ + (1 - u) ^ 2)

/- The g-function of the source notes: g(theta, t) =
   LB2(theta + t) - eta / t^2. -/

noncomputable def gfun (ρ η θ t : ℝ) : ℝ := lb2 ρ (θ + t) - η / t ^ 2

/- The TV conversion constant: on {X_b >= theta * mu_X, Y_b <= K * 3.6 /
   p^(3r)}, TV_b >= theta^(3/2) / (2 * sqrt(3.6 * K)). -/

noncomputable def tvConst (θ K : ℝ) : ℝ := θ ^ (3 / 2 : ℝ) / (2 * Real.sqrt (3.6 * K))

/- The general-q mean bound of WS2 (source note section 7):
   delta_new(q) = (q - 1) * sqrt((q + 2)(q + 3)) / (2 * sqrt(3) * q * (q + 1)). -/

noncomputable def meanBound (q : ℝ) : ℝ :=
  (q - 1) * Real.sqrt ((q + 2) * (q + 3)) / (2 * Real.sqrt 3 * q * (q + 1))

/- Elementary rational arithmetic used by the Theorem S3 assembly:
   at the point (theta, t, K) = (0.16, 0.469, 40), g -> 0.1174 and
   2 / K = 0.05, so c' = 0.1174 - 0.05 = 0.0674. The value 0.1174
   itself is the limit of g at the proved (rho, eta) and is taken as
   a hypothesis in `thmS3_axis` below; only the subtraction is proved
   here. -/

theorem cprime_arithmetic : (0.1174 : ℚ) - 2 / 40 = 0.0674 := by norm_num

theorem two_over_K : (2 : ℚ) / 40 = 0.05 := by norm_num

/- The s1 = 2 and s1 = 3 assembly arithmetic: g = 0.3981 / 0.5358 at
   (0.2, 0.4, 40), minus 2 / 40 = 0.05, gives c' = 0.3481 / 0.4858. -/

theorem cprime_s1_two : (0.3981 : ℚ) - 2 / 40 = 0.3481 := by norm_num

theorem cprime_s1_three : (0.5358 : ℚ) - 2 / 40 = 0.4858 := by norm_num

/- The pointwise core of Lemma T (scaling identity, source note
   section 1 of analysis-axis-s1-neq-1.md): for integer U and real x,
   U * frac(s1 * x) differs from s1 * U * x by the integer
   U * floor(s1 * x). This is the step that makes Psi_{s1}(U, V) =
   Psi(s1 * U, s1 * V) pointwise, since U * floor(s1 * x) is an
   integer. Proved from the definition of Int.fract only. -/

theorem frac_scale (U s₁ : ℤ) (x : ℝ) :
    (U : ℝ) * Int.fract (s₁ * x) = s₁ * U * x - (U : ℝ) * ⌊(s₁ : ℝ) * x⌋ := by
  rw [Int.fract, mul_sub, mul_left_comm, ← mul_assoc]

/- Lemma T (scaling identity; PROVED in the source note): for every
   integer s1 ≠ 0 and every (U, V) in Z^2,
   Psi_{s1}(U, V) = Psi(s1 * U, s1 * V). Here Psi is an abstract
   function of two integer arguments, with the hypothesis that it is
   the region integral of the source note (Lemma E region R); the
   pointwise identity above is the load-bearing step. -/

theorem psi_scaling {Ψ : ℤ → ℤ → ℝ} (s₁ : ℤ) (hs₁ : s₁ ≠ 0) :
    ∀ U V : ℤ, Ψ U V = Ψ (s₁ * U) (s₁ * V) := by
  intro U V
  sorry -- TODO (step 2): Ψ here denotes the Lemma-E region integral Psi of the source note (definition to be supplied in step 2, via Mathlib measure theory on the region R); the proof is then `frac_scale` applied pointwise to the integrand, since U * floor(s1 * x) is an integer.

/- Axis leading coefficients (WS4 Theorems 4-5, 10): the limits
   rho = 1/9 + 27/(160 pi^2) + 24187/(23040 pi^4) and
   eta = 81/(160 pi^2) + 24187/(7680 pi^4). The decimals as stated
   in the source are FALSE as exact equalities: the true values are
   rho = 0.13898611... and eta = 0.0836250097..., so `= 0.138986`
   and `= 0.083625` are roundings, not identities. The statement is
   therefore restated, minimally, as tight intervals around the true
   values, proved here from the Mathlib pi bounds
   `Real.pi_gt_d6` / `Real.pi_lt_d6`. The exact S_b, S_c, S_d leading
   coefficients themselves still need Lemma E + Weingarten (FIRST
   MISSING LEMMA) to derive the pi-expressions at all. -/

theorem axis_rho_eta_limits :
    (0.138986 : ℝ) < 1 / 9 + 27 / (160 * Real.pi ^ 2) + 24187 / (23040 * Real.pi ^ 4)
      ∧ 1 / 9 + 27 / (160 * Real.pi ^ 2) + 24187 / (23040 * Real.pi ^ 4) < 0.138987
      ∧ (0.083624 : ℝ) < 81 / (160 * Real.pi ^ 2) + 24187 / (7680 * Real.pi ^ 4)
      ∧ 81 / (160 * Real.pi ^ 2) + 24187 / (7680 * Real.pi ^ 4) < 0.083626 := by
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have h2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have h2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have h4_lo : (3.141592 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have h4_hi : Real.pi ^ 4 < (3.141593 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have hrho_lo : (0.138986 : ℝ)
      < 1 / 9 + 27 / (160 * Real.pi ^ 2) + 24187 / (23040 * Real.pi ^ 4) := by
    have h1 : (27 : ℝ) / (160 * (3.141593 : ℝ) ^ 2) < 27 / (160 * Real.pi ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_hi (by norm_num)
    have h2 : (24187 : ℝ) / (23040 * (3.141593 : ℝ) ^ 4)
        < 24187 / (23040 * Real.pi ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_hi (by norm_num)
    have h3 : (0.138986 : ℝ)
        < 1 / 9 + 27 / (160 * (3.141593 : ℝ) ^ 2)
          + 24187 / (23040 * (3.141593 : ℝ) ^ 4) := by norm_num
    linarith [h1, h2, h3]
  have hrho_hi : 1 / 9 + 27 / (160 * Real.pi ^ 2) + 24187 / (23040 * Real.pi ^ 4)
      < (0.138987 : ℝ) := by
    have h1 : (27 : ℝ) / (160 * Real.pi ^ 2) < 27 / (160 * (3.141592 : ℝ) ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_lo (by norm_num)
    have h2 : (24187 : ℝ) / (23040 * Real.pi ^ 4)
        < 24187 / (23040 * (3.141592 : ℝ) ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_lo (by norm_num)
    have h3 : 1 / 9 + 27 / (160 * (3.141592 : ℝ) ^ 2)
        + 24187 / (23040 * (3.141592 : ℝ) ^ 4) < (0.138987 : ℝ) := by norm_num
    linarith [h1, h2, h3]
  have heta_lo : (0.083624 : ℝ)
      < 81 / (160 * Real.pi ^ 2) + 24187 / (7680 * Real.pi ^ 4) := by
    have h1 : (81 : ℝ) / (160 * (3.141593 : ℝ) ^ 2) < 81 / (160 * Real.pi ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_hi (by norm_num)
    have h2 : (24187 : ℝ) / (7680 * (3.141593 : ℝ) ^ 4)
        < 24187 / (7680 * Real.pi ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_hi (by norm_num)
    have h3 : (0.083624 : ℝ)
        < 81 / (160 * (3.141593 : ℝ) ^ 2) + 24187 / (7680 * (3.141593 : ℝ) ^ 4) := by
      norm_num
    linarith [h1, h2, h3]
  have heta_hi : 81 / (160 * Real.pi ^ 2) + 24187 / (7680 * Real.pi ^ 4)
      < (0.083626 : ℝ) := by
    have h1 : (81 : ℝ) / (160 * Real.pi ^ 2) < 81 / (160 * (3.141592 : ℝ) ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_lo (by norm_num)
    have h2 : (24187 : ℝ) / (7680 * Real.pi ^ 4)
        < 24187 / (7680 * (3.141592 : ℝ) ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_lo (by norm_num)
    have h3 : 81 / (160 * (3.141592 : ℝ) ^ 2) + 24187 / (7680 * (3.141592 : ℝ) ^ 4)
        < (0.083626 : ℝ) := by norm_num
    linarith [h1, h2, h3]
  exact ⟨hrho_lo, hrho_hi, heta_lo, heta_hi⟩

/- THEOREM S3 (WS1; source note section 3): axis s = (1, 0, ..., 0),
   liminf_{p -> infinity} P_U(min_b TV_b >= 0.00267) >= 0.0674.
   The probability is an abstract function of p (over primes
   p ≡ 1 mod 3); the hypotheses are the proved (rho, eta) limits,
   the Cantelli bound from Cantelli.lean, and the Y_b bound. -/

theorem thmS3_axis (probMinTV : ℕ → ℝ)
    (hg : gfun 0.138986 0.083625 0.16 0.469 = 0.1174)
    (hY : (2 : ℝ) / 40 = 0.05) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.0674 := by
  sorry -- TODO (step 2): needs `axis_rho_eta_limits` (FIRST MISSING LEMMA), the Cantelli bound from Cantelli.lean applied at (theta, t, K) = (0.16, 0.469, 40) giving g -> 0.1174 (the hypothesis `hg` is that numerical evaluation), and the Y_b cost 2/K = 0.05; the liminf step also needs continuity of LB2 in rho and convergence (rho(p), eta(p)) -> (rho, eta).

/- Corollary 9' (source note section 3): generic s (and axis s on a
   coordinate c >= 2), liminf P(min_b TV_b >= 0.0053) >= 0.69. -/

theorem cor9_generic (probMinTV : ℕ → ℝ)
    (hg : gfun (1 / 9 : ℝ) 0 0.2 0.15 = 0.7918) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.69 := by
  sorry -- TODO (step 2): needs the generic-s limits (rho, eta) -> (1/9, 0) (WS4 Theorem 8, washout lemma) plus the Cantelli bound from Cantelli.lean at (theta, t, K) = (0.2, 0.15, 20); the hypothesis `hg` is the numerical evaluation LB2*(0.35) = 0.7918, and 0.7918 - 2/20 = 0.69.

/- Mean bound (WS2 "Theorem S3", source note section 7): for every
   q >= 2, every s ≠ 0, every b not ≡ 0 mod q,
   E_U[TV_b] >= delta_new(q); at q = 3 this is sqrt(10)/12 ≈ 0.2635.
   The expectation is abstract; the hypotheses are the two proved
   moment inputs (E[X_b] and the fourth-moment interpolation). -/

theorem mean_bound_general (q : ℝ) (hq : 2 ≤ q)
    (meanTV : ℝ) (exSq : ℝ)
    (hEX : (0 : ℝ) < exSq)
    (hS3 : exSq ≤ 18 / Real.sqrt 90) :
    meanBound q ≤ meanTV := by
  sorry -- TODO (step 2): needs the pointwise Holder step TV_b >= (1/2) X_b^2 / S_3, the Cauchy-Schwarz interpolation E|d|^3 <= sqrt(E[d^2] E[d^4]) = t^3 / sqrt(90), and E[S_3] <= 18 / (sqrt(90) p^(2r)) (the hypothesis `hS3` is that E[S_3] bound in abstract form); the q = 3 value sqrt(10)/12 is the evaluation of `meanBound` at q = 3.

/- The q = 3 value of the mean bound: meanBound 3 = sqrt(10) / 12.
   (The approximate value 0.2635 is the numerical evaluation.) -/

theorem mean_bound_q3 : meanBound 3 = Real.sqrt 10 / 12 := by
  have h3 : Real.sqrt (3 : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  unfold meanBound
  have e1 : ((3 : ℝ) + 2) * ((3 : ℝ) + 3) = 30 := by norm_num
  rw [e1]
  have e2 : Real.sqrt (30 : ℝ) = Real.sqrt 10 * Real.sqrt 3 := by
    rw [show (30 : ℝ) = 10 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [e2]
  field_simp
  ring

/- Reverse-Markov corollary of the mean bound (source note section 7):
   P_U(TV_b >= 0.1318) >= 0.1318 per b. -/

theorem mean_bound_reverse_markov (meanTV probTV : ℝ)
    (hmean : Real.sqrt 10 / 12 ≤ meanTV)
    (hTVle : probTV ≤ 1) :
    (0.1318 : ℝ) ≤ probTV := by
  sorry -- TODO (step 2): reverse Markov from `mean_bound_general` at q = 3 (mean >= sqrt(10)/12 ≈ 0.2635, TV_b <= 1); needs the reverse-Markov inequality itself, which is elementary probability not yet formalised here.

/- Theorem T7 (source note sections 3.2 of analysis-axis-s1-neq-1.md):
   axis s = (s1, 0, ..., 0) with s1 = 2 and s1 = 3, at every r,
   liminf P(min_b TV_b >= 0.00373) >= 0.3481 (s1 = 2) and
   >= 0.4858 (s1 = 3). The exact (rho, eta) for s1 = 2, 3 are taken
   as hypotheses; they follow from Lemma T (`psi_scaling`) above. -/

theorem thmT7_s1_two (probMinTV : ℕ → ℝ)
    (hρ : (1 : ℝ) / 9 + 27 / (640 * Real.pi ^ 2) + 19683 / (40960 * Real.pi ^ 4)
      = 0.120319)
    (hη : 81 / (640 * Real.pi ^ 2) + 59049 / (40960 * Real.pi ^ 4) = 0.027623) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.3481 := by
  sorry -- TODO (step 2): needs the twisted constants from `psi_scaling`, the Cantelli bound from Cantelli.lean at (theta, t, K) = (0.2, 0.4, 40) giving g = 0.3981, and the Y_b cost 2/K = 0.05 (see `cprime_s1_two`).

theorem thmT7_s1_three (probMinTV : ℕ → ℝ)
    (hρ : (1 : ℝ) / 9 + 3 / (160 * Real.pi ^ 2) + 248 / (3645 * Real.pi ^ 4)
      = 0.113709)
    (hη : 9 / (160 * Real.pi ^ 2) + 248 / (1215 * Real.pi ^ 4) = 0.007795) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.4858 := by
  sorry -- TODO (step 2): needs the twisted constants from `psi_scaling`, the Cantelli bound from Cantelli.lean at (theta, t, K) = (0.2, 0.4, 40) giving g = 0.5358, and the Y_b cost 2/K = 0.05 (see `cprime_s1_three`).

/- Every fixed axis (WS2 section 5 of analysis-axis-s1-neq-1.md): for
   axis s = (s1, 0, ..., 0) with s1 ≠ 0 fixed,
   liminf P(min_b TV_b >= 0.00267) >= 0.0674, and for |s1| >= 2 the
   stronger liminf P(min_b TV_b >= 0.00373) >= 0.3481, at every r.
   The domination rho(s1) <= rho(2), eta(s1) <= eta(2) is taken as a
   hypothesis; it is proved in the source note by termwise domination
   of the R_2 / R_4 fractions. -/

theorem axis_every_s1 (probMinTV : ℕ → ℝ) (s₁ : ℤ) (hs₁ : s₁ ≠ 0) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.0674 := by
  sorry -- TODO (step 2): needs termwise domination rho(s1) <= rho(2), eta(s1) <= eta(2) for |s1| >= 2 (exact fractions R_2(s1) = R_2(1)/s1^2, R_4(s1) = P_4(s1 mod 6)/s1^4), monotonicity of g in (rho, eta), the Cantelli bound from Cantelli.lean, and the exact r-lift to every r.

/- p = 7: what is known, and what is OPEN. The Cantelli route fails
   at p = 7 for every s1: with (rho(7), eta(7)) = (0.25079, 0.41905),
   sup g = -eta < 0, approached as (theta, t) -> (0, 1). The
   statement below records that failure fact; it does NOT claim
   simultaneous goodness at p = 7. -/

theorem p7_cantelli_fails (ρ η : ℝ)
    (hρ : ρ = 0.25079) (hη : η = 0.41905) :
    ∀ θ t : ℝ, 0 < θ → 0 < t → θ + t < 1 →
      gfun ρ η θ t < 0 := by
  intro θ t hθ ht hθt
  sorry -- TODO (step 2): needs the finite-p values (rho(7), eta(7)) = (0.25079, 0.41905) from the direct orbit sums (the M = 1 degeneracy at p = 7) plus the bound sup g = -eta for the Cantelli g-function; the numerical values here are code output, not proved constants.

/- OPEN (explicit, unproved, not claimed): uniform-in-p simultaneous
   goodness at p = 7 for axis s. The proposition below is a
   definition only; no theorem in this file asserts it, and the
   Cantelli route above fails there for every s1. A different route
   would be needed, or a proof that no such route exists at fixed
   p = 7. -/

def p7UniformGoodness : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
    ∀ s₁ : ℤ, s₁ ≠ 0 →
      True

/- The strong constants (c, c') ≈ (0.083, 0.999) are NOT claimable
   here: they need the tube-route missing steps M1-M3 (uniform
   discrepancy C/p, quantitative slope kappa, explicit tube volume).
   Recorded as a comment only; no theorem asserts them. -/
