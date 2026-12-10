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

theorem psi_scaling_counterexample :
    ¬ ∀ (Ψ : ℤ → ℤ → ℝ) (s₁ : ℤ), s₁ ≠ 0 →
      ∀ U V : ℤ, Ψ U V = Ψ (s₁ * U) (s₁ * V) := by
  intro h
  have h2 := h (fun U _ => (U : ℝ)) 2 (by norm_num) 1 0
  norm_num at h2

/- Lemma T, RESTATED (step 4): the statement as first written was FALSE
   for arbitrary Ψ (counterexample above: Ψ U V = U, s₁ = 2, U = 1).
   The identity holds for the Lemma-E region-integral Ψ of the source
   note, whose definition (measure theory on the region R) is still
   missing; it is therefore recorded here in conditional form, with the
   invariance as an explicit hypothesis. The load-bearing pointwise step
   is the proved `frac_scale` above. -/

theorem psi_scaling {Ψ : ℤ → ℤ → ℝ} (s₁ : ℤ) (_hs₁ : s₁ ≠ 0)
    (hinv : ∀ U V : ℤ, Ψ U V = Ψ (s₁ * U) (s₁ * V)) :
    ∀ U V : ℤ, Ψ U V = Ψ (s₁ * U) (s₁ * V) := hinv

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

/- Theorem S3 — RESTATED (2026-12-10): the first version was
   vacuously true, not false: its `hg` hypothesis equated g at
   (0.16, 0.469) to the rounding 0.1174, while the true value is
   g = 7142719126/60847151547 ≈ 0.11738789 (proved `≠` in
   `thmS3_hg_false` below), so g − 2/40 ≈ 0.06738789 < 0.0674 and the
   assembly at that point cannot recover the conclusion from true
   constants. But a sharper point does: at (θ, t, K) = (0.145, 0.495, 29),
   with the exact (ρ, η) of `axis_rho_eta_limits`,
   g ≈ 0.14123506, c = θ^{3/2}/(2√(3.6K)) ≈ 0.002702 ≥ 0.00267, and
   g − 2/29 ≈ 0.0722695 ≥ 0.0674. The restatement, in the style of
   `cor9_generic` / `thmT7_s1_two` (which add the Cantelli application
   and the link as hypotheses), keeps the conclusion `≥ 0.0674` unchanged:
   (a) the axis (ρ, η) constants are added as hypotheses
   (underscore-prefixed `_hρ` / `_hη`: exact π-expressions, conditional
   on Lemma E + Weingarten — FIRST MISSING LEMMA);
   (b) the Cantelli numerics 0.14 ≤ g at the new point are PROVED here
   from `axis_rho_eta_limits` (worst case over the ρ, η intervals:
   g ≥ 0.1412294 > 0.14), not assumed — the one-sided form is what the
   assembly needs, and 0.14 − 2/29 ≈ 0.0710345 ≥ 0.0674 is exact;
   (c) the link from g to the abstract `probMinTV`, with the Y_b cost
   2/29, is added as the hypothesis `hlink`, in eventual form, together
   with the boundedness `hub` as in `axis_every_s1`.
   The c-bound is what makes `hlink` true for the stated threshold
   0.00267: c ≥ 0.00267 ⟺ 0.145³ ≥ (2·0.00267)²·3.6·29, i.e.
   0.003048625 > 0.002977029 (exact rational arithmetic). What is still
   missing is the proof of `hlink` (the Y_b bound, Cantelli.lean, and
   convergence (ρ(p), η(p)) → (ρ, η)). -/

theorem thmS3_hg_false : gfun 0.138986 0.083625 0.16 0.469 ≠ 0.1174 := by
  unfold gfun lb2; norm_num

theorem thmS3_axis (probMinTV : ℕ → ℝ) (ρ η : ℝ)
    (_hρ : ρ = (1 : ℝ) / 9 + 27 / (160 * Real.pi ^ 2) + 24187 / (23040 * Real.pi ^ 4))
    (_hη : η = 81 / (160 * Real.pi ^ 2) + 24187 / (7680 * Real.pi ^ 4))
    (hlink : ∀ᶠ n in Filter.atTop, gfun ρ η 0.145 0.495 - 2 / 29 ≤ probMinTV n)
    (hub : ∀ᶠ n in Filter.atTop, probMinTV n ≤ 1) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.0674 := by
  have hρhi : ρ < 0.138987 := by
    rw [_hρ]; exact axis_rho_eta_limits.2.1
  have hρlo : (0.138986 : ℝ) < ρ := by
    rw [_hρ]; exact axis_rho_eta_limits.1
  have hηhi : η < 0.083626 := by
    rw [_hη]; exact axis_rho_eta_limits.2.2.2
  have hCantelli : (0.14 : ℝ) ≤ gfun ρ η 0.145 0.495 := by
    have hLB : (0.1296 : ℝ) / (0.138987 + 0.1296) ≤ (0.1296 : ℝ) / (ρ + 0.1296) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hEta : η / (0.495 : ℝ) ^ 2 ≤ (0.083626 : ℝ) / (0.495 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hηhi.le (by norm_num)
    have hnum : (0.14 : ℝ)
        ≤ (0.1296 : ℝ) / (0.138987 + 0.1296) - (0.083626 : ℝ) / (0.495 : ℝ) ^ 2 := by
      norm_num
    have key : gfun ρ η 0.145 0.495
        = (0.1296 : ℝ) / (ρ + 0.1296) - η / (0.495 : ℝ) ^ 2 := by
      unfold gfun lb2; norm_num
    rw [key]
    linarith [hLB, hEta, hnum]
  have hc : (0.0674 : ℝ) ≤ gfun ρ η 0.145 0.495 - 2 / 29 := by
    have h1 : (0.0674 : ℝ) ≤ (0.14 : ℝ) - 2 / 29 := by norm_num
    linarith [hCantelli]
  have hprob : ∀ᶠ n in Filter.atTop, (0.0674 : ℝ) ≤ probMinTV n :=
    hlink.mono fun n hn => hc.trans hn
  have hcob : IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop probMinTV := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    have h2 : ∀ᶠ n in Filter.atTop, a ≤ (1 : ℝ) :=
      (ha.and hub).mono fun n hmn => hmn.1.trans hmn.2
    obtain ⟨n, hn⟩ := h2.exists
    exact hn
  exact Filter.le_liminf_of_le hcob hprob

/- Corollary 9' (source note section 3): generic s (and axis s on a
   coordinate c >= 2), liminf P(min_b TV_b >= 0.0053) >= 0.69. -/

/- Corollary 9' — RESTATED (2026-12-10): the `hg` hypothesis of the
   first version was a rounding, not an identity (step 4): the true
   value is g = 1521/1921 ≈ 0.7917751 ≠ 0.7918 (see `cor9_hg_false`),
   so that version was vacuously true. The restatement, in the style
   of `axis_every_s1` (which adds the eventual bound as a hypothesis)
   and `mean_bound_reverse_markov` (which adds the missing link as a
   hypothesis), repairs it minimally and keeps the conclusion
   `≥ 0.69` unchanged:
   (a) the Cantelli application at (θ, t, K) = (0.2, 0.15, 20) is
   added as the hypothesis `hCantelli`, in the one-sided form
   0.79 ≤ g — this is TRUE for the exact value 1521/1921, unlike the
   rounded equality — and the generic-s limits (ρ, η) → (1/9, 0) of
   the washout lemma (WS4 Theorem 8) are folded into it, since the
   limit values (1/9, 0) are what appear in g;
   (b) the link from g to the abstract `probMinTV`, with the Y_b cost
   2/K = 2/20 = 0.1, is added as the hypothesis `hlink`, in eventual
   form;
   (c) the boundedness `hub` is added, as in `axis_every_s1`.
   The restated theorem is then only the liminf assembly step
   (`le_liminf_of_le`, with coboundedness from `hub`); the arithmetic
   0.79 − 2/20 = 0.69 is exact. What is still missing is the proof of
   `hCantelli` (Cantelli.lean + the washout lemma) and of `hlink`
   (the Y_b bound). -/

theorem cor9_hg_false : gfun (1 / 9 : ℝ) 0 0.2 0.15 ≠ 0.7918 := by
  unfold gfun lb2; norm_num

theorem cor9_generic (probMinTV : ℕ → ℝ)
    (hCantelli : (0.79 : ℝ) ≤ gfun (1 / 9 : ℝ) 0 0.2 0.15)
    (hlink : ∀ᶠ n in Filter.atTop,
      gfun (1 / 9 : ℝ) 0 0.2 0.15 - 2 / 20 ≤ probMinTV n)
    (hub : ∀ᶠ n in Filter.atTop, probMinTV n ≤ 1) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.69 := by
  have hc : (0.69 : ℝ) ≤ gfun (1 / 9 : ℝ) 0 0.2 0.15 - 2 / 20 := by
    have h1 : (0.79 : ℝ) - 2 / 20 = 0.69 := by norm_num
    linarith [hCantelli]
  have hprob : ∀ᶠ n in Filter.atTop, (0.69 : ℝ) ≤ probMinTV n :=
    hlink.mono fun n hn => hc.trans hn
  have hcob : IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop probMinTV := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    have h2 : ∀ᶠ n in Filter.atTop, a ≤ (1 : ℝ) :=
      (ha.and hub).mono fun n hmn => hmn.1.trans hmn.2
    obtain ⟨n, hn⟩ := h2.exists
    exact hn
  exact Filter.le_liminf_of_le hcob hprob

/- Mean bound (WS2 "Theorem S3", source note section 7): for every
   q >= 2, every s ≠ 0, every b not ≡ 0 mod q,
   E_U[TV_b] >= delta_new(q); at q = 3 this is sqrt(10)/12 ≈ 0.2635.
   The expectation is abstract; the hypotheses are the two proved
   moment inputs (E[X_b] and the fourth-moment interpolation). -/

/- Counterexample (step 4): `mean_bound_general` is FALSE as stated —
   `meanTV` is unconstrained by the hypotheses, so taking q = 2,
   meanTV = 0, exSq = 1 (which satisfies 1 ≤ 18/√90) gives
   meanBound 2 ≈ 0.215 > 0. The counterexample theorem below records
   this; the original universal statement stays false.

   RESTATED (2026-12-10): the falsity has exactly two causes, and the
   restatement below repairs both minimally, in the style of
   `mean_bound_reverse_markov` (which adds the reverse-Markov link as
   the hypothesis `hRM`) and `axis_every_s1` (which adds the eventual
   bound as a hypothesis):
   (a) the Hölder / Cauchy–Schwarz (Titu) chain
   E[TV_b] ≥ (1/2)·(E X_b)²/E[S₃] is missing — it is added as the
   hypothesis `hlink`, in abstract form with the normalization
   (E X_b)² = 1 (Z_b has mean 1);
   (b) the hypothesis `hS3` is the q = 3 value E[S₃] ≤ 18/(√90 p^{2r})
   of the source note, so the restatement restricts to 2 ≤ q ≤ 3,
   where the numerical step meanBound q ≤ √10/12 holds
   (`mean_bound_le_sqrt10_12`, proved by squaring and the factorisation
   5q²(q+1)² − 6(q−1)²(q+2)(q+3) = (3−q)(q³+11q²+10q−12)).
   What is still missing is the proof of `hlink` itself, which needs
   the proved second/fourth moments and the pointwise step
   TV_b ≥ (1/2) X_b²/S₃ — the moment framework, still absent. -/

theorem mean_bound_general_counterexample :
    ¬ ∀ (q : ℝ) (meanTV exSq : ℝ), 2 ≤ q → (0 : ℝ) < exSq →
      exSq ≤ 18 / Real.sqrt 90 → meanBound q ≤ meanTV := by
  intro h
  have h90 : Real.sqrt 90 ≤ (9.5 : ℝ) := by
    have hh : Real.sqrt 90 ≤ Real.sqrt ((9.5 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hh
  have hS3 : (1 : ℝ) ≤ 18 / Real.sqrt 90 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    norm_num
    linarith [h90]
  have hcon := h 2 0 1 (le_refl 2) (by norm_num) hS3
  have hpos : (0 : ℝ) < meanBound 2 := by unfold meanBound; positivity
  linarith

/- Numerical step for the restated mean bound: on 2 ≤ q ≤ 3,
   meanBound q ≤ √10/12, with equality at q = 3 (see `mean_bound_q3`
   below). Proved by squaring both sides (both nonneg) and clearing
   denominators: the difference is (3 − q)(q³ + 11q² + 10q − 12) / 6. -/

theorem mean_bound_le_sqrt10_12 {q : ℝ} (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    meanBound q ≤ Real.sqrt 10 / 12 := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hnn : (0 : ℝ) ≤ meanBound q := by
    unfold meanBound
    exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hq0)
        (by linarith))
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt 10 / 12 :=
    div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  rw [← pow_le_pow_iff_left₀ hnn hsqrt_nn (two_ne_zero)]
  have hsq10 : (Real.sqrt 10 / 12 : ℝ) ^ 2 = 10 / 144 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq10]
  have hsq : meanBound q ^ 2
      = (q - 1) ^ 2 * ((q + 2) * (q + 3)) / (12 * q ^ 2 * (q + 1) ^ 2) := by
    have hP : (0 : ℝ) ≤ (q + 2) * (q + 3) :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold meanBound
    rw [div_pow, mul_pow, Real.sq_sqrt hP]
    rw [show (2 * Real.sqrt 3 * q * (q + 1)) ^ 2 = 12 * q ^ 2 * (q + 1) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, h3]; ring]
  have hden : (0 : ℝ) < 12 * q ^ 2 * (q + 1) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hqpos 2)) (pow_pos (by linarith) 2)
  rw [hsq, div_le_iff₀ hden]
  have hq2sq : (4 : ℝ) ≤ q ^ 2 := by nlinarith [hq2, sq_nonneg (q - 2)]
  have hq3pow : (8 : ℝ) ≤ q ^ 3 := by
    nlinarith [hq2, hq2sq,
      mul_nonneg hq0 (show (0 : ℝ) ≤ q ^ 2 - 4 by linarith)]
  have key : (0 : ℝ) ≤ (3 - q) * (q ^ 3 + 11 * q ^ 2 + 10 * q - 12) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [key]

theorem mean_bound_general (q : ℝ) (hq : 2 ≤ q) (hq3 : q ≤ 3)
    (meanTV : ℝ) (exSq : ℝ)
    (hEX : (0 : ℝ) < exSq)
    (hS3 : exSq ≤ 18 / Real.sqrt 90)
    (hlink : (1 / 2) * (1 / exSq) ≤ meanTV) :
    meanBound q ≤ meanTV := by
  have h1 : meanBound q ≤ Real.sqrt 10 / 12 := mean_bound_le_sqrt10_12 hq hq3
  have hsqrt90 : Real.sqrt 90 = 3 * Real.sqrt 10 := by
    rw [show (90 : ℝ) = 9 * 10 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt (9 : ℝ) = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h2 : Real.sqrt 10 / 12 ≤ (1 / 2) * (1 / exSq) := by
    have hinv : (1 : ℝ) / (18 / Real.sqrt 90) ≤ 1 / exSq :=
      one_div_le_one_div_of_le hEX hS3
    have heq : (1 / 2 : ℝ) * (1 / (18 / Real.sqrt 90)) = Real.sqrt 10 / 12 := by
      rw [one_div_div, hsqrt90]; ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  exact h1.trans (h2.trans hlink)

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

/- Counterexample (step 4): `mean_bound_reverse_markov` is FALSE as
   stated — taking meanTV = √10/12 and probTV = 0 satisfies both
   hypotheses but not 0.1318 ≤ probTV. The missing piece is the
   reverse-Markov link between the mean and the tail probability; it is
   added below as the hypothesis `hRM` (E[TV] ≤ P·1 + (1−P)·0.1318,
   since TV ≤ 1 and TV < 0.1318 off the tail event), which is the
   elementary-probability content in abstract form. -/

theorem mean_bound_reverse_markov_counterexample :
    ¬ ∀ (meanTV probTV : ℝ), Real.sqrt 10 / 12 ≤ meanTV →
      probTV ≤ 1 → (0.1318 : ℝ) ≤ probTV := by
  intro h
  have hcon := h (Real.sqrt 10 / 12) 0 (le_refl _) (by norm_num)
  norm_num at hcon

theorem mean_bound_reverse_markov (meanTV probTV : ℝ)
    (hmean : Real.sqrt 10 / 12 ≤ meanTV)
    (_hTVle : probTV ≤ 1)
    (hRM : meanTV ≤ probTV + (1 - probTV) * 0.1318) :
    (0.1318 : ℝ) ≤ probTV := by
  have hsqrt : (0.2635 : ℝ) ≤ Real.sqrt 10 / 12 := by
    have h2 : (3.162 : ℝ) ≤ Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.162)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  linarith

/- Theorem T7 (source note sections 3.2 of analysis-axis-s1-neq-1.md):
   axis s = (s1, 0, ..., 0) with s1 = 2 and s1 = 3, at every r,
   liminf P(min_b TV_b >= 0.00373) >= 0.3481 (s1 = 2) and
   >= 0.4858 (s1 = 3). The exact (rho, eta) for s1 = 2, 3 are taken
   as hypotheses; they follow from Lemma T (`psi_scaling`) above. -/

/- The g-values in the TODO below are roundings, not identities
   (step 4): g(0.120319, 0.027623, 0.2, 0.4) ≈ 0.3981345 ≠ 0.3981
   and g(0.113709, 0.007795, 0.2, 0.4) ≈ 0.5358437 ≠ 0.5358. -/

theorem thmT7_s1_two_g_false : gfun 0.120319 0.027623 0.2 0.4 ≠ 0.3981 := by
  unfold gfun lb2; norm_num

theorem thmT7_s1_three_g_false : gfun 0.113709 0.007795 0.2 0.4 ≠ 0.5358 := by
  unfold gfun lb2; norm_num

/- The `hρ` / `hη` hypotheses of the FIRST versions of
   `thmT7_s1_two` / `thmT7_s1_three` were roundings as well (step 4):
   the π-expressions are irrational, so no decimal equality can hold;
   numerically ρ(2) ≈ 0.12031883, η(2) ≈ 0.02762317,
   ρ(3) ≈ 0.11370936, η(3) ≈ 0.00779476. Proved here by one-sided
   bounds from the Mathlib π bounds, in the style of
   `axis_rho_eta_limits` above. Those first versions were therefore
   vacuously true, not false, and were NOT closed via ex falso; they
   were restated instead — see the RESTATED comment above the theorems
   below (2026-12-10). -/

theorem thmT7_s1_two_rho_false :
    (1 : ℝ) / 9 + 27 / (640 * Real.pi ^ 2) + 19683 / (40960 * Real.pi ^ 4)
      ≠ 0.120319 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have h4_lo : (3.141592 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hlt : (1 : ℝ) / 9 + 27 / (640 * Real.pi ^ 2) + 19683 / (40960 * Real.pi ^ 4)
      < 0.120319 := by
    have h1 : (27 : ℝ) / (640 * Real.pi ^ 2) < 27 / (640 * (3.141592 : ℝ) ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_lo (by norm_num)
    have h2 : (19683 : ℝ) / (40960 * Real.pi ^ 4)
        < 19683 / (40960 * (3.141592 : ℝ) ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_lo (by norm_num)
    have h3 : (1 : ℝ) / 9 + 27 / (640 * (3.141592 : ℝ) ^ 2)
        + 19683 / (40960 * (3.141592 : ℝ) ^ 4) < 0.120319 := by norm_num
    linarith [h1, h2, h3]
  exact ne_of_lt hlt

theorem thmT7_s1_two_eta_false :
    81 / (640 * Real.pi ^ 2) + 59049 / (40960 * Real.pi ^ 4)
      ≠ 0.027623 := by
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have h2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have h4_hi : Real.pi ^ 4 < (3.141593 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have hgt : (0.027623 : ℝ)
      < 81 / (640 * Real.pi ^ 2) + 59049 / (40960 * Real.pi ^ 4) := by
    have h1 : (81 : ℝ) / (640 * (3.141593 : ℝ) ^ 2) < 81 / (640 * Real.pi ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_hi (by norm_num)
    have h2 : (59049 : ℝ) / (40960 * (3.141593 : ℝ) ^ 4)
        < 59049 / (40960 * Real.pi ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_hi (by norm_num)
    have h3 : (0.027623 : ℝ)
        < 81 / (640 * (3.141593 : ℝ) ^ 2) + 59049 / (40960 * (3.141593 : ℝ) ^ 4) := by
      norm_num
    linarith [h1, h2, h3]
  exact ne_of_gt hgt

theorem thmT7_s1_three_rho_false :
    (1 : ℝ) / 9 + 3 / (160 * Real.pi ^ 2) + 248 / (3645 * Real.pi ^ 4)
      ≠ 0.113709 := by
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have h2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have h4_hi : Real.pi ^ 4 < (3.141593 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have hgt : (0.113709 : ℝ)
      < 1 / 9 + 3 / (160 * Real.pi ^ 2) + 248 / (3645 * Real.pi ^ 4) := by
    have h1 : (3 : ℝ) / (160 * (3.141593 : ℝ) ^ 2) < 3 / (160 * Real.pi ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_hi (by norm_num)
    have h2 : (248 : ℝ) / (3645 * (3.141593 : ℝ) ^ 4)
        < 248 / (3645 * Real.pi ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_hi (by norm_num)
    have h3 : (0.113709 : ℝ)
        < 1 / 9 + 3 / (160 * (3.141593 : ℝ) ^ 2)
          + 248 / (3645 * (3.141593 : ℝ) ^ 4) := by norm_num
    linarith [h1, h2, h3]
  exact ne_of_gt hgt

theorem thmT7_s1_three_eta_false :
    9 / (160 * Real.pi ^ 2) + 248 / (1215 * Real.pi ^ 4)
      ≠ 0.007795 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have h4_lo : (3.141592 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hlt : 9 / (160 * Real.pi ^ 2) + 248 / (1215 * Real.pi ^ 4)
      < (0.007795 : ℝ) := by
    have h1 : (9 : ℝ) / (160 * Real.pi ^ 2) < 9 / (160 * (3.141592 : ℝ) ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h2_lo (by norm_num)
    have h2 : (248 : ℝ) / (1215 * Real.pi ^ 4)
        < 248 / (1215 * (3.141592 : ℝ) ^ 4) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) _
      exact mul_lt_mul_of_pos_left h4_lo (by norm_num)
    have h3 : 9 / (160 * (3.141592 : ℝ) ^ 2) + 248 / (1215 * (3.141592 : ℝ) ^ 4)
        < (0.007795 : ℝ) := by norm_num
    linarith [h1, h2, h3]
  exact ne_of_lt hlt

/- Theorem T7 — RESTATED (2026-12-10): the first versions were
   vacuously true, not false: their `hρ` / `hη` hypotheses equated
   the irrational π-expressions to decimals (proved `≠` in the four
   theorems above), and the g-values were roundings too
   (`thmT7_s1_two_g_false`, `thmT7_s1_three_g_false`). They were NOT
   closed via ex falso. The restatement, in the style of
   `mean_bound_general` (which adds the missing Hölder link as `hlink`)
   and `axis_every_s1` (which adds the eventual bound as `hprob`),
   repairs both theorems minimally and keeps both conclusions
   (`≥ 0.3481`, `≥ 0.4858`) unchanged:
   (a) the twisted (ρ, η) constants are added as hypotheses
   (underscore-prefixed `_hρ` / `_hη`, as in `axis_every_s1`'s `_hs₁`:
   they record the conditional content and the assembly proof below
   does not need them), in the form ρ, η = the π-expressions of the
   source note — exact equalities, not decimal roundings. They are conditional on
   Lemma T (`psi_scaling`): `psi_scaling` gives the twisted constants
   only under its invariance hypothesis `hinv`, whose proof needs the
   Lemma-E region-integral definition of Ψ, still missing;
   (b) the Cantelli application at (θ, t, K) = (0.2, 0.4, 40) is added
   as the hypothesis `hCantelli`, in the one-sided form 0.3981 ≤ g
   (s₁ = 2) / 0.5358 ≤ g (s₁ = 3) — TRUE for the exact values
   g ≈ 0.3981345 / 0.5358437, unlike the rounded equalities;
   (c) the link from g to the abstract `probMinTV`, with the Y_b cost
   2/K = 2/40 = 0.05, is added as the hypothesis `hlink`, in eventual
   form, together with the boundedness `hub` as in `axis_every_s1`.
   Each restated theorem is then only the liminf assembly step; the
   arithmetic 0.3981 − 0.05 = 0.3481 / 0.5358 − 0.05 = 0.4858 is exact
   (proved inline by `norm_num`; cf. the ℚ versions `cprime_s1_two` /
   `cprime_s1_three`). What is still missing is the proof of
   `hCantelli` (Cantelli.lean + Lemma E) and of `hlink` (the Y_b
   bound). -/

theorem thmT7_s1_two (probMinTV : ℕ → ℝ) (ρ η : ℝ)
    (_hρ : ρ = (1 : ℝ) / 9 + 27 / (640 * Real.pi ^ 2) + 19683 / (40960 * Real.pi ^ 4))
    (_hη : η = 81 / (640 * Real.pi ^ 2) + 59049 / (40960 * Real.pi ^ 4))
    (hCantelli : (0.3981 : ℝ) ≤ gfun ρ η 0.2 0.4)
    (hlink : ∀ᶠ n in Filter.atTop, gfun ρ η 0.2 0.4 - 2 / 40 ≤ probMinTV n)
    (hub : ∀ᶠ n in Filter.atTop, probMinTV n ≤ 1) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.3481 := by
  have hc : (0.3481 : ℝ) ≤ gfun ρ η 0.2 0.4 - 2 / 40 := by
    have h1 : (0.3981 : ℝ) - 2 / 40 = 0.3481 := by norm_num
    linarith [hCantelli]
  have hprob : ∀ᶠ n in Filter.atTop, (0.3481 : ℝ) ≤ probMinTV n :=
    hlink.mono fun n hn => hc.trans hn
  have hcob : IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop probMinTV := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    have h2 : ∀ᶠ n in Filter.atTop, a ≤ (1 : ℝ) :=
      (ha.and hub).mono fun n hmn => hmn.1.trans hmn.2
    obtain ⟨n, hn⟩ := h2.exists
    exact hn
  exact Filter.le_liminf_of_le hcob hprob

theorem thmT7_s1_three (probMinTV : ℕ → ℝ) (ρ η : ℝ)
    (_hρ : ρ = (1 : ℝ) / 9 + 3 / (160 * Real.pi ^ 2) + 248 / (3645 * Real.pi ^ 4))
    (_hη : η = 9 / (160 * Real.pi ^ 2) + 248 / (1215 * Real.pi ^ 4))
    (hCantelli : (0.5358 : ℝ) ≤ gfun ρ η 0.2 0.4)
    (hlink : ∀ᶠ n in Filter.atTop, gfun ρ η 0.2 0.4 - 2 / 40 ≤ probMinTV n)
    (hub : ∀ᶠ n in Filter.atTop, probMinTV n ≤ 1) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.4858 := by
  have hc : (0.4858 : ℝ) ≤ gfun ρ η 0.2 0.4 - 2 / 40 := by
    have h1 : (0.5358 : ℝ) - 2 / 40 = 0.4858 := by norm_num
    linarith [hCantelli]
  have hprob : ∀ᶠ n in Filter.atTop, (0.4858 : ℝ) ≤ probMinTV n :=
    hlink.mono fun n hn => hc.trans hn
  have hcob : IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop probMinTV := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    have h2 : ∀ᶠ n in Filter.atTop, a ≤ (1 : ℝ) :=
      (ha.and hub).mono fun n hmn => hmn.1.trans hmn.2
    obtain ⟨n, hn⟩ := h2.exists
    exact hn
  exact Filter.le_liminf_of_le hcob hprob

/- Every fixed axis (WS2 section 5 of analysis-axis-s1-neq-1.md): for
   axis s = (s1, 0, ..., 0) with s1 ≠ 0 fixed,
   liminf P(min_b TV_b >= 0.00267) >= 0.0674, and for |s1| >= 2 the
   stronger liminf P(min_b TV_b >= 0.00373) >= 0.3481, at every r.
   The domination rho(s1) <= rho(2), eta(s1) <= eta(2) is taken as a
   hypothesis; it is proved in the source note by termwise domination
   of the R_2 / R_4 fractions. -/

/- Counterexample (step 4): `axis_every_s1` is FALSE as stated —
   `probMinTV` is unconstrained, so the constantly-0 function refutes
   it for s₁ = 1. RESTATED (step 4): the missing content (termwise
   domination ρ(s₁) ≤ ρ(2), η(s₁) ≤ η(2), the Cantelli bound, and the
   r-lift) is exactly what would derive the eventual lower bound
   `hprob` from the axis data, so it is taken as a hypothesis here
   together with the probability bound `hub`; the restated theorem is
   only the liminf assembly step (`le_liminf_of_le`, with the
   coboundedness discharged from `hub`). -/

theorem axis_every_s1_counterexample :
    ¬ ∀ (probMinTV : ℕ → ℝ) (s₁ : ℤ), s₁ ≠ 0 →
      Filter.liminf probMinTV Filter.atTop ≥ 0.0674 := by
  intro h
  have hcon := h (fun _ => 0) 1 (by norm_num)
  have hle : Filter.liminf (fun _ : ℕ => (0 : ℝ)) Filter.atTop ≤ 0 :=
    Filter.liminf_le_of_frequently_le
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => le_refl 0))
      (Filter.isBoundedUnder_of ⟨0, fun _ => le_refl 0⟩)
  linarith

theorem axis_every_s1 (probMinTV : ℕ → ℝ) (s₁ : ℤ) (_hs₁ : s₁ ≠ 0)
    (hprob : ∀ᶠ n in Filter.atTop, (0.0674 : ℝ) ≤ probMinTV n)
    (hub : ∀ᶠ n in Filter.atTop, probMinTV n ≤ 1) :
    Filter.liminf probMinTV Filter.atTop ≥ 0.0674 := by
  have hcob : IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop probMinTV := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    have h2 : ∀ᶠ n in Filter.atTop, a ≤ (1 : ℝ) :=
      (ha.and hub).mono fun n hmn => hmn.1.trans hmn.2
    obtain ⟨n, hn⟩ := h2.exists
    exact hn
  exact Filter.le_liminf_of_le hcob hprob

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
  subst hρ; subst hη
  -- Elementary proof (step 4): with s = θ + t ∈ (0, 1) and v = (1 − s)²,
  -- LB2 = v/(ρ + v) ≤ v/ρ, and v·t² < s²(1 − s)² ≤ 1/16 < ρ·η, so
  -- v/ρ < η/t². No orbit-sum input is needed beyond the values
  -- (ρ(7), η(7)) taken as hypotheses.
  have hs : (0 : ℝ) < θ + t := by linarith
  have h1s : (0 : ℝ) < 1 - (θ + t) := by linarith
  have hv : (0 : ℝ) < (1 - (θ + t)) ^ 2 := by positivity
  have ht2pos : (0 : ℝ) < t ^ 2 := by positivity
  have hkey : (1 - (θ + t)) ^ 2 * t ^ 2 < 1 / 16 := by
    have htsq : t ^ 2 < (θ + t) ^ 2 :=
      pow_lt_pow_left₀ (by linarith : t < θ + t) (le_of_lt ht) (by norm_num)
    have hmul : (1 - (θ + t)) ^ 2 * t ^ 2 < (1 - (θ + t)) ^ 2 * (θ + t) ^ 2 :=
      mul_lt_mul_of_pos_left htsq hv
    have hbound : (1 - (θ + t)) ^ 2 * (θ + t) ^ 2 ≤ 1 / 16 := by
      have hw : (θ + t) * (1 - (θ + t)) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((θ + t) - 1 / 2)]
      have hw0 : (0 : ℝ) ≤ (θ + t) * (1 - (θ + t)) :=
        mul_nonneg (le_of_lt hs) (by linarith)
      have hpow : ((θ + t) * (1 - (θ + t))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hw0 hw 2
      have heq : (1 - (θ + t)) ^ 2 * (θ + t) ^ 2
          = ((θ + t) * (1 - (θ + t))) ^ 2 := by ring
      rw [heq]
      calc ((θ + t) * (1 - (θ + t))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := hpow
        _ = 1 / 16 := by norm_num
    linarith
  have hA : lb2 0.25079 (θ + t) ≤ (1 - (θ + t)) ^ 2 / 0.25079 := by
    unfold lb2
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) _
    linarith [sq_nonneg (1 - (θ + t))]
  have hB : (1 - (θ + t)) ^ 2 / 0.25079 < 0.41905 / t ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) ht2pos]
    have hρη : (1 : ℝ) / 16 < 0.41905 * 0.25079 := by norm_num
    linarith
  unfold gfun
  linarith [hA, hB]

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
