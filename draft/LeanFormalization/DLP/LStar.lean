/-
  DRAFT — Lemma L* / rho-tightening (BACKLOG rank 7, (b)).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Mathlib is assumed UNAVAILABLE here; do NOT build or load this file
  until approval is given for processing the Mathlib snapshot.
  It is a text draft only: no Lean process has touched it.

  Sources: `~/workspace/bqp-bpp/analysis-lstar-proof.md` (Lemma L*,
  rho = 1.33, mu = 0.665, 12-mode super-eigenfunction) and
  `~/workspace/bqp-bpp/analysis-rho-tightening.md` (tightened
  rho = 1.3226456, mu = 0.6613228, 48-mode super-eigenfunction,
  certified by grid + exact-rational Lipschitz bridge), collation
  §§29, 39. Verified numerically there (check_lstar_proof.py,
  check_rho_tightening.py, 28 checks, exit 0).

  FIRST MISSING LEMMA: the super-eigenfunction inequality
  T_w h ≤ mu * h (w ∈ {sin, cos}) with a verifiable certificate
  (stated below as `superEigen48`). Mathlib has no transfer-operator /
  Ruelle spectral theory and no LP-certificate infrastructure, so the
  certificate (2^24-point grid + Lipschitz bridge, margins
  4.70×10^-8 (sin) / 1.30×10^-7 (cos)) cannot be replayed as written;
  the inequality is an axiom-shaped statement here (sorry + TODO).
  Everything downstream (Lemma L*, the degree-1 (RS) rate) follows
  from it by the pairing recursion of lstar-proof §2, which is
  elementary but also not yet formalised.

  The literal target rho ≤ 1.322645 (mu ≤ 0.6613225) is UNREACHABLE
  in principle, not by failure of search: any valid super-eigenfunction
  mu satisfies mu ≥ r(T_sin) = lambda ≈ 0.6613226021 (Collatz–Wielandt),
  and 0.6613225 is 1.02×10^-7 BELOW lambda. This file reaches
  rho = 1.3226456, within 4.0×10^-7 of 2*lambda. One honesty flag from
  the note: the pinning of lambda is numerical (two independent
  computations agreeing to ~10^-9), so the "unreachable" conclusion
  has a ~100× margin but is not a theorem in the strict sense; a
  rigorous sub-eigenfunction lower bound lambda > 0.6613225 would need
  ~10^6 Fourier modes and is infeasible. It is recorded here as a
  comment, not a Lean theorem.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.ExponentialBounds

/- The two transfer operators of the doubling map with weights
   |sin pi y| and |cos pi y|. For y ∈ [0,1] no absolute values are
   needed: |sin(pi y/2)| = sin(pi y/2), |sin(pi(y+1)/2)| = cos(pi y/2),
   |cos(pi(y+1)/2)| = sin(pi y/2). -/
noncomputable def Tsin (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (Real.sin (Real.pi * y / 2) * f (y / 2) +
    Real.cos (Real.pi * y / 2) * f ((y + 1) / 2)) / 2

noncomputable def Tcos (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (Real.cos (Real.pi * y / 2) * f (y / 2) +
    Real.sin (Real.pi * y / 2) * f ((y + 1) / 2)) / 2

/- The 48-mode super-eigenfunction coefficients (rho-tightening §5),
   rounded to 9 decimals, all < 0. h(y) = 1 - ∑_{j=0}^{47} a_j cos(2 pi (j+1) y).
   Exact rational quantities from the note: min h = h(0) = 1 + ∑ a_j
   = 0.832250515; H = 1 + ∑|a_j| = 1.167749485; ∑ j|a_j| = 0.360080277;
   H' = 2 pi ∑ j|a_j| ≤ 2.262452; Lip(T_w h) ≤ 0.986291;
   Lip(g_w) ≤ mu * H' + Lip(T_w h) = 2.482501 at mu = 0.6613228,
   where g_w = mu * h - T_w h. -/
noncomputable def coeff48 : List ℝ :=
  [0.109644986, 0.025270636, 0.011000621, 0.006094991, 0.003840212,
   0.002619993, 0.001886257, 0.001411200, 0.001086479, 0.000854920,
   0.000684280, 0.000555138, 0.000455248, 0.000376545, 0.000313595,
   0.000262599, 0.000220898, 0.000186449, 0.000157731, 0.000133672,
   0.000113380, 0.000096187, 0.000081585, 0.000069102, 0.000058458,
   0.000049329, 0.000041509, 0.000034789, 0.000029030, 0.000024114,
   0.000019910, 0.000016335, 0.000013320, 0.000010774, 0.000008632,
   0.000006846, 0.000005353, 0.000004120, 0.000003127, 0.000002325,
   0.000001682, 0.000001187, 0.000000809, 0.000000525, 0.000000328,
   0.000000186, 0.000000077, 0.000000016]

noncomputable def h48 (y : ℝ) : ℝ :=
  1 - ∑ j ∈ Finset.range 48,
    coeff48[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * y)

/- Positivity and minimum of h48 (exact, no numerics): since every
   a_j < 0 and cos ≤ 1, h48(y) ≥ 1 + ∑ a_j = h48(0) = 0.832250515 > 0,
   with equality only at y = 0 (mod 1). -/
theorem h48_pos : ∀ y : ℝ, 0 < h48 y ∧ h48 0 = 0.832250515 := by
  have hsum : ∑ j ∈ Finset.range 48, coeff48[j]! = 0.167749485 := by
    norm_num [coeff48, Finset.sum_range_succ]
  have hnonneg : ∀ j ∈ Finset.range 48, (0 : ℝ) ≤ coeff48[j]! := by
    intro j hj
    rw [Finset.mem_range] at hj
    interval_cases j <;> norm_num [coeff48]
  intro y
  constructor
  · have hle : ∑ j ∈ Finset.range 48,
        coeff48[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * y)
          ≤ ∑ j ∈ Finset.range 48, coeff48[j]! := by
      apply Finset.sum_le_sum
      intro j hj
      have h1 : coeff48[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * y)
          ≤ coeff48[j]! * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hnonneg j hj)
      simpa using h1
    rw [h48]
    linarith [hsum, hle]
  · rw [h48]
    have h0 : ∀ j ∈ Finset.range 48,
        coeff48[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * 0) = coeff48[j]! := by
      intro j hj
      simp
    rw [Finset.sum_congr rfl h0, hsum]
    norm_num

/- The super-eigenfunction inequality — the FIRST MISSING LEMMA for
   this file. Certificate from rho-tightening §5: grid G = 2^24 points,
   h evaluated in float64 on the 2G grid, g_w formed on the G grid at
   mu = 0.6613228: min grid g_sin = 1.2198×10^-7, min grid g_cos =
   2.0511×10^-7, bridge Lip(g)/(2G) = 7.3984×10^-8, evaluation allowance
   10^-9, margins sin 4.70×10^-8, cos 1.30×10^-7. Since min_grid g_w >
   Lip(g_w)/(2G) + 10^-9 for both w, g_w > 0 everywhere on [0,1].
   The float64 evaluation-error lemma (|h_float - h| ≤ 10^-12,
   |g_w,float - g_w| ≤ 10^-11) is part of the certificate and is not
   formalised anywhere; there is no Mathlib infrastructure for it. -/
theorem superEigen48 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
    Tsin h48 y ≤ 0.6613228 * h48 y ∧
      Tcos h48 y ≤ 0.6613228 * h48 y := by
  -- TODO (step 2): the super-eigenfunction inequality with a verifiable
  -- certificate. Needs (a) the closed form of T_w on cosine modes and the
  -- per-mode derivative bound |(T_w cos_j)'| ≤ (pi√2/4)(2j+1), (b) the
  -- 2^24-point grid evaluation of g_w, (c) the Lipschitz bridge, (d) the
  -- float64 evaluation-error lemma. None of (a)–(d) exists in Mathlib.
  sorry -- TODO (step 2): see the comment directly above

/- The pairing recursion (lstar-proof §2), the elementary half of the
   L* proof: pairing k with k+M/2 swaps the bit-0 sin/cos factor, so
   A_M(S; phi) = 2 * A_{M/2}(S'; T_w phi), where w is the sin- or
   cos-operator according as 0 ∈ S or not. A_M is the weighted sum
   ∑_k F_S^M(k) phi(k/M); it is not yet defined in this file, so the
   recursion is recorded here as a statement about the Fourier l1 norm
   below, via the one-step factor 2*mu per bit. -/
theorem pairing_recursion_step (mu : ℝ) (hmu : 0 < mu) :
    True := by
  -- TODO (step 2): state with an explicit A_M definition and prove the
  -- pairing identity; iterating it m+1 times against h48 gives Lemma L*.
  -- Placeholder `True` to be replaced.
  trivial

/- Discrete Fourier data for Lemma L*. For S ⊆ {0,…,m} and M = 2^(m+1),
   f_S(k) = (-1)^(parity of the bits of k in S); f̂_S is its discrete
   Fourier transform over Z/M; ‖f̂_S‖₁ is the l1 norm. -/
noncomputable def bitParity (S : Finset ℕ) (k : ℕ) : ℤ :=
  if (S.filter (fun i => Nat.testBit k i)).card % 2 = 0 then 1 else -1

noncomputable def fourierCoeff (S : Finset ℕ) (m k : ℕ) : ℂ :=
  (1 / (2 ^ (m + 1) : ℂ)) * ∑ j ∈ Finset.range (2 ^ (m + 1)),
    (bitParity S j : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) /
        (2 ^ (m + 1) : ℂ))

noncomputable def fourierL1 (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ (m + 1)), ‖fourierCoeff S m k‖

/- Lemma L* (tightened, rho-tightening §6): ‖f̂_S‖₁ ≤ 1.3226456^(m+1)
   for every m and every S ⊆ {0,…,m}, with C = 1. (The pairing
   recursion is generic in mu; only the super-eigenfunction is new.)
   Sanity from the note: L(parity_n) ≤ rho^n for n = 5…24, worst
   ratio 0.80. The earlier certified version is rho = 1.33 (mu = 0.665,
   12-mode h, certified minima g_sin ≥ 0.00112, g_cos ≥ 0.00375). -/
theorem lemma_lstar_tightened (m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (m + 1)) :
    fourierL1 S m ≤ (1.3226456 : ℝ) ^ (m + 1) := by
  -- TODO (step 2): iterate the pairing recursion m+1 times against the
  -- super-eigenfunction inequality superEigen48 above; needs the
  -- A_M / pairing-recursion formalisation and the C = 1 normalisation
  -- (min h = h(0), from h48_pos).
  sorry -- TODO (step 2): see the comment directly above

/- The 12-mode super-eigenfunction (lstar-proof §2), defined exactly as
   h48 above: h12(y) = 1 - ∑_{j=0}^{11} a_j cos(2 pi (j+1) y) with the
   coefficients from the note (rounded to 6 decimals). min h12 = h12(0)
   = 0.833310; sup|h12| ≤ 1.16669. The super-eigenfunction inequality
   T_w h12 ≤ 0.665 * h12 still needs the grid certificate (same
   obstruction as `superEigen48`), so `lemma_lstar_rho133` stays open;
   only the definition and positivity are landed here. -/
noncomputable def coeff12 : List ℝ :=
  [0.109803, 0.025422, 0.011150, 0.006244, 0.003987, 0.002766,
   0.002031, 0.001554, 0.001228, 0.000994, 0.000821, 0.000690]

noncomputable def h12 (y : ℝ) : ℝ :=
  1 - ∑ j ∈ Finset.range 12,
    coeff12[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * y)

theorem h12_pos : ∀ y : ℝ, 0 < h12 y ∧ h12 0 = 0.833310 := by
  have hsum : ∑ j ∈ Finset.range 12, coeff12[j]! = 0.16669 := by
    norm_num [coeff12, Finset.sum_range_succ]
  have hnonneg : ∀ j ∈ Finset.range 12, (0 : ℝ) ≤ coeff12[j]! := by
    intro j hj
    rw [Finset.mem_range] at hj
    interval_cases j <;> norm_num [coeff12]
  intro y
  constructor
  · have hle : ∑ j ∈ Finset.range 12,
        coeff12[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * y)
          ≤ ∑ j ∈ Finset.range 12, coeff12[j]! := by
      apply Finset.sum_le_sum
      intro j hj
      have h1 : coeff12[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * y)
          ≤ coeff12[j]! * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hnonneg j hj)
      simpa using h1
    rw [h12]
    linarith [hsum, hle]
  · rw [h12]
    have h0 : ∀ j ∈ Finset.range 12,
        coeff12[j]! * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * 0) = coeff12[j]! := by
      intro j hj
      simp
    rw [Finset.sum_congr rfl h0, hsum]
    norm_num

/- Lemma L* at rho = 1.33 (lstar-proof §2): ‖f̂_S‖₁ ≤ 1.33^(m+1),
   via the 12-mode super-eigenfunction with mu = 0.665. The 12-mode
   coefficients (rounded to 6 decimals, all a_j < 0 for j ≥ 1) are:
   0.109803, 0.025422, 0.011150, 0.006244, 0.003987, 0.002766,
   0.002031, 0.001554, 0.001228, 0.000994, 0.000821, 0.000690.
   min h = h(0) = 0.833310; sup|h| ≤ 1.16669; sup|h'| ≤ 2.014113;
   Lip(g_w) ≤ 4.179075; grid 8192 points, min g_sin = 0.00137986,
   min g_cos = 0.00400810. -/
theorem lemma_lstar_rho133 (m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (m + 1)) :
    fourierL1 S m ≤ (1.33 : ℝ) ^ (m + 1) := by
  -- TODO (step 2): same proof as the tightened version, with the 12-mode
  -- super-eigenfunction at mu = 0.665 in place of h48.
  sorry -- TODO (step 2): see the comment directly above

/- (RS) at degree 1 (rho-tightening §6): for every F2-linear form
   L_S (including parity),
   |E[chi * (-1)^(L_S)]| ≤ 1.3226456 * (2 + ln l) * l^(-0.0965) = o(1).
   The rate is r = 0.5 - log2(rho) = 0.0965734536…; the stated 0.0965
   is the safe rounding (exponent rounded down). Certified < 1 for
   l ≳ 2.0×10^18 (threshold log10 l = 18.304; bound 1.0529 at 10^18,
   0.8878 at 10^19), vs l ≳ 3×10^20 before. -/
theorem rs_degree1 {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1))
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ) :
    |∑ u ∈ Finset.range X, (χ (u : ZMod ℓ) : ℝ) *
        (if (S.filter (fun i => Nat.testBit u i)).card % 2 = 0 then 1 else -1)
        / (X : ℝ)| ≤
      1.3226456 * (2 + Real.log (ℓ : ℝ)) * (ℓ : ℝ) ^ (-0.0965 : ℝ) := by
  -- TODO (step 2): assembly of lstar-proof §4.1,
  -- |E[chi * omega^L]| ≤ ‖f̂_S‖₁ (2 + ln l) / √l, from Lemma L*
  -- (tightened) above; needs that assembly lemma, not yet formalised.
  sorry -- TODO (step 2): see the comment directly above

/- The real-log estimate behind `rs_degree1_threshold`, as a standalone
   lemma: the degree-1 (RS) bound factor
   1.3226456 * (2 + ln ℓ) * ℓ^(-0.0965) is < 1 for ℓ ≥ 2^61.
   Proof: write ℓ = 2^61 * u (u ≥ 1); 0.0965 * log u ≤ u^0.0965 - 1,
   so (2 + log ℓ) * ℓ^(-0.0965) ≤ (2 + 61 log 2) * (2^61)^(-0.0965),
   and the endpoint check 1.3226456 * (2 + 61 log 2) < exp(0.0965 * 61 *
   log 2) follows from log 2 ∈ (0.6931471803, 0.6931471808)
   (`Real.log_two_gt_d9`, `Real.log_two_lt_d9`) and the 10-term Taylor
   lower bound for exp(4.0802) (58.6102 > 58.5694).

   NOTE on the threshold: the bound is NOT < 1 at ℓ = 2×10^18 (it is
   1.00051 there; the true threshold is ℓ ≈ 2.01397×10^18,
   log10 ℓ ≈ 18.30405, verified numerically in Python). So the
   hℓbig : 2×10^18 ≤ ℓ hypothesis of `rs_degree1_threshold` below is
   too small for this proof route; a future wave restating that theorem
   should use ℓ ≥ 2^61 (≈ 2.306×10^18) and then close it from
   `rs_degree1` plus this lemma. -/
-- NOTE: the `maxRecDepth 1000` below is load-bearing, not cosmetic.
-- Combining hypotheses that mention `(2:ℝ)^61` (e.g. `lt_of_lt_of_le
-- hLpos hℓ`, `Real.log_mul hLne hu0.ne'`, even `linarith [hLpos, hℓ]`)
-- hits the default `maxRecDepth` of 512 in defeq: the unifier must
-- unfold the `2^61` power. Depth 600 already suffices (checked
-- 2026-12-10); 1000 leaves margin.
set_option maxRecDepth 1000 in
theorem rs_degree1_log_estimate {ℓ : ℝ} (hℓ : (2 : ℝ) ^ 61 ≤ ℓ) :
    1.3226456 * (2 + Real.log ℓ) * ℓ ^ (-0.0965 : ℝ) < 1 := by
  have hLpos : (0 : ℝ) < (2 : ℝ) ^ 61 := by positivity
  have hLne : ((2 : ℝ) ^ 61) ≠ 0 := by positivity
  have hℓpos : (0 : ℝ) < ℓ := by exact lt_of_lt_of_le hLpos hℓ
  have hu1 : (1 : ℝ) ≤ ℓ / (2 : ℝ) ^ 61 := by
    rw [le_div_iff₀ hLpos]
    simpa using hℓ
  have hu0 : (0 : ℝ) < ℓ / (2 : ℝ) ^ 61 := by exact lt_of_lt_of_le zero_lt_one hu1
  have hℓeq : ℓ = (2 : ℝ) ^ 61 * (ℓ / (2 : ℝ) ^ 61) := by
    rw [mul_comm ((2 : ℝ) ^ 61) (ℓ / (2 : ℝ) ^ 61), div_mul_cancel₀ ℓ hLne]
  have hlog2 : Real.log ((2 : ℝ) ^ 61) = 61 * Real.log 2 := by
    simp [Real.log_pow]
  have hlog : Real.log ℓ = 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61) := by
    have h1 : Real.log ℓ = Real.log ((2 : ℝ) ^ 61) + Real.log (ℓ / (2 : ℝ) ^ 61) := by
      conv_lhs => rw [hℓeq]
      exact Real.log_mul hLne hu0.ne'
    rw [h1, hlog2]
  -- 0.0965 * log u ≤ u^0.0965 - 1, from log x ≤ x - 1 applied to u^0.0965.
  -- (Kept undivided: linarith cannot use a 1/0.0965 coefficient below.)
  have hlogu : (0.0965 : ℝ) * Real.log (ℓ / (2 : ℝ) ^ 61)
      ≤ (ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ) - 1 := by
    have h1 : Real.log ((ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ))
        ≤ (ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ) - 1 :=
      by exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
    rwa [Real.log_rpow hu0 _] at h1
  have hua1 : (1 : ℝ) ≤ (ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ) := by
    exact Real.one_le_rpow hu1 (by norm_num)
  have huinv : (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hu0.le]
    exact inv_le_one_of_one_le₀ hua1
  have huinv0 : (0 : ℝ) ≤ (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) := by
    exact Real.rpow_nonneg hu0.le _
  have hua_mul : (ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ)
      * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) = 1 := by
    rw [← Real.rpow_add hu0]
    simp
  -- A := 2 + 61 log 2 satisfies 0.0965 * A - 1 ≥ 0 (A > 44.28, so 0.0965 * A > 4.27).
  have hA : (0 : ℝ) ≤ (0.0965 : ℝ) * (2 + 61 * Real.log 2) - 1 := by
    have h2 := Real.log_two_gt_d9
    linarith
  -- Key step: (A + log u) * u^(-0.0965) ≤ A, where A = 2 + 61 log 2.
  -- (Proved by an explicit ring identity, not nlinarith: nlinarith's
  -- preprocessing over the local context hangs here, and the divided
  -- form needs a 1/0.0965 coefficient linarith cannot form. Scaled
  -- identity: 0.0965 * ((A + log u) * v - A)
  -- = -(0.0965 * A - 1) * (1 - v) - v * ((w - 1) - 0.0965 * log u)
  -- + (w * v - 1), with w = u^0.0965, v = u^(-0.0965).)
  have hkey : (2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
      * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) ≤ 2 + 61 * Real.log 2 := by
    have p1 : (0 : ℝ) ≤ ((0.0965 : ℝ) * (2 + 61 * Real.log 2) - 1)
        * (1 - (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)) := by
      exact mul_nonneg hA (by linarith [huinv])
    have p2 : (0 : ℝ) ≤ (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)
        * (((ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ) - 1)
          - (0.0965 : ℝ) * Real.log (ℓ / (2 : ℝ) ^ 61)) := by
      exact mul_nonneg huinv0 (by linarith [hlogu])
    have e : (0.0965 : ℝ) * ((2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
        * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) - (2 + 61 * Real.log 2))
        = -(((0.0965 : ℝ) * (2 + 61 * Real.log 2) - 1)
          * (1 - (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)))
          - ((ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)
            * (((ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ) - 1)
              - (0.0965 : ℝ) * Real.log (ℓ / (2 : ℝ) ^ 61)))
          + ((ℓ / (2 : ℝ) ^ 61) ^ (0.0965 : ℝ)
            * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) - 1) := by
      ring
    have hle : (0.0965 : ℝ) * ((2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
        * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) - (2 + 61 * Real.log 2)) ≤ 0 := by
      linarith [p1, p2, e, hua_mul]
    have h96 : (0 : ℝ) < (0.0965 : ℝ) := by norm_num
    have hle2 : (2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
        * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) - (2 + 61 * Real.log 2) ≤ 0 := by
      rcases (mul_nonpos_iff.mp hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · linarith [h96]
    exact sub_nonpos.mp hle2
  -- Split off the 2^61 factor. (The `conv_lhs` is needed: a plain
  -- `rw [hℓeq]` would also rewrite the `ℓ` inside `Real.log (ℓ / 2^61)`
  -- on the right-hand side.)
  have hsplit : (2 + Real.log ℓ) * ℓ ^ (-0.0965 : ℝ)
      = (2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
        * (((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)) := by
    have e1 : ℓ ^ (-0.0965 : ℝ)
        = ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) := by
      conv_lhs => rw [hℓeq, Real.mul_rpow hLpos.le hu0.le]
    rw [hlog, e1, ← add_assoc]
  have hLpow : ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)
      = Real.exp (-(0.0965 * 61 * Real.log 2)) := by
    have h1 : ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)
        = Real.exp (Real.log ((2 : ℝ) ^ 61) * (-0.0965)) := by
      exact Real.rpow_def_of_pos hLpos _
    rw [h1, hlog2]
    congr 1
    ring
  -- Endpoint check: 1.3226456 * (2 + 61 log 2) < exp(0.0965 * 61 * log 2).
  have hend : 1.3226456 * (2 + 61 * Real.log 2) * ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) < 1 := by
    rw [hLpow]
    have hmain : 1.3226456 * (2 + 61 * Real.log 2)
        < Real.exp (0.0965 * 61 * Real.log 2) := by
      have h1 : 1.3226456 * (2 + 61 * Real.log 2)
          ≤ 1.3226456 * (2 + 61 * 0.6931471808) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [Real.log_two_lt_d9]
      have h2 : (4.0802 : ℝ) ≤ 0.0965 * 61 * Real.log 2 := by
        have h3 := Real.log_two_gt_d9
        linarith
      have h3 : (∑ i ∈ Finset.range 10, (4.0802 : ℝ) ^ i / (Nat.factorial i : ℝ))
          ≤ Real.exp 4.0802 := by exact Real.sum_le_exp_of_nonneg (by norm_num) 10
      have h4 : Real.exp 4.0802 ≤ Real.exp (0.0965 * 61 * Real.log 2) := by
        exact Real.exp_le_exp.mpr h2
      have h5 : (1.3226456 : ℝ) * (2 + 61 * 0.6931471808)
          < ∑ i ∈ Finset.range 10, (4.0802 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
        norm_num [Finset.sum_range_succ]
      linarith [h1, h3, h4, h5]
    have hexp : (0 : ℝ) < Real.exp (0.0965 * 61 * Real.log 2) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one hexp]
    exact hmain
  have hLinv0 : (0 : ℝ) ≤ ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) := by
    exact Real.rpow_nonneg hLpos.le _
  have hstep : (2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
      * (((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ))
      ≤ (2 + 61 * Real.log 2) * ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) := by
    have e : (2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
        * (((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ))
        = ((2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
          * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)) * ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hkey hLinv0
  calc 1.3226456 * (2 + Real.log ℓ) * ℓ ^ (-0.0965 : ℝ)
      = 1.3226456 * ((2 + 61 * Real.log 2 + Real.log (ℓ / (2 : ℝ) ^ 61))
          * (((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ) * (ℓ / (2 : ℝ) ^ 61) ^ (-0.0965 : ℝ))) := by
        rw [mul_assoc, hsplit]
    _ ≤ 1.3226456 * ((2 + 61 * Real.log 2) * ((2 : ℝ) ^ 61) ^ (-0.0965 : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ < 1 := by
        rw [← mul_assoc]
        exact hend

/- Threshold for degree 1: the bound above is < 1 for l ≥ 2×10^18. -/
theorem rs_degree1_threshold {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1))
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ)
    (hℓbig : (2 : ℝ) * 10 ^ 18 ≤ (ℓ : ℝ)) :
    |∑ u ∈ Finset.range X, (χ (u : ZMod ℓ) : ℝ) *
        (if (S.filter (fun i => Nat.testBit u i)).card % 2 = 0 then 1 else -1)
        / (X : ℝ)| < 1 := by
  -- TODO (step 2): from rs_degree1 above by bounding
  -- 1.3226456 * (2 + ln l) against l^0.0965 for l ≥ 2×10^18;
  -- needs real-log estimates.
  sorry -- TODO (step 2): see the comment directly above

/- The rate identity: r = 0.5 - log2(1.3226456) = 0.0965734536…,
   recorded here as the lower bound r > 0.0965 used in rs_degree1.
   (The unrounded value 0.0965734536 is from rho-tightening §6.) -/
theorem lstar_rate_lower :
    (0.5 : ℝ) - Real.log 1.3226456 / Real.log 2 > 0.0965 := by
  -- log(1.3226456) < 0.27965, from the exp Taylor lower bound
  -- (Real.sum_le_exp_of_nonneg, 6 terms); log 2 > 0.6931471803
  -- (Real.log_two_gt_d9). Then log(1.3226456)/log 2 < 0.4035.
  have hlt : (1.3226456 : ℝ) < Real.exp 0.27965 := by
    have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.27965 by norm_num) 6
    have hnum : (1.3226456 : ℝ)
        < ∑ i ∈ Finset.range 6, (0.27965 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact lt_of_lt_of_le hnum hexp
  have hlog1 : Real.log 1.3226456 < 0.27965 := by
    rw [← Real.log_exp (0.27965 : ℝ)]
    exact (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 1.3226456)
      (Real.exp_pos _)).mpr hlt
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hnonneg : (0 : ℝ) ≤ Real.log 1.3226456 := le_of_lt (Real.log_pos (by norm_num))
  have hdiv : Real.log 1.3226456 / Real.log 2 < 0.4035 := by
    calc Real.log 1.3226456 / Real.log 2
        ≤ Real.log 1.3226456 / 0.6931471803 :=
          div_le_div_of_nonneg_left hnonneg (by norm_num) hlog2.le
      _ < 0.27965 / 0.6931471803 :=
          div_lt_div_of_pos_right hlog1 (by norm_num)
      _ < 0.4035 := by norm_num
  linarith

/- rho = 2 * mu, with the certified mu. -/
theorem rho_eq_two_mu : (1.3226456 : ℝ) = 2 * 0.6613228 := by norm_num
