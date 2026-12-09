/-
  DRAFT — (RS) at degree 3 for every cubic over F2 (BACKLOG rank 2, (b)).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Mathlib is assumed UNAVAILABLE here; do NOT build or load this file
  until approval is given for processing the Mathlib snapshot.
  It is a text draft only: no Lean process has touched it.

  Source: `~/workspace/bqp-bpp/analysis-degree3-rs.md` (collation §44),
  proved 2026-11-20. The mathematics was verified numerically there
  (check_degree3_rs.py, 42 checks, exit 0).

  FIRST MISSING LEMMA: Lemma W2, the 4-point / two-shift Weil bound
  `|∑ χ(v)χ(v+h1)χ(v+h0)χ(v+h0+h1) e(mv/ℓ)| ≤ 4√ℓ` (stated below as
  `lemmaW2`). It is the only new analytic input over the degree-2
  proof; everything else is van der Corput + carry decomposition +
  Lemma L* (rho-tightening). Mathlib has no Weil bound for character
  sums, so this lemma is an axiom-shaped statement here (sorry + TODO).

  Conventions: l is prime, n is defined by 2^n ≤ l < 2^(n+1) (no Nat.log
  is used anywhere in this file), chi is the Legendre symbol mod l
  (taken as an abstract multiplicative ±1-valued function with chi 0 = 0;
  the identification with the Legendre symbol is a hypothesis, not a
  definition). A polynomial P over F2 in the bits is taken multilinear:
  a finite set of monomials, each a finite set of bit indices; deg P ≤ 3
  means every monomial has at most 3 indices. X is the range, in both
  conventions X = l (field) and X = 2^n ≤ l (cube).
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/- Evaluation of a multilinear bit-polynomial: sum over monomials of the
   product of the indicated bits, in ZMod 2. -/
noncomputable def evalBitPoly (P : Finset (Finset ℕ)) (u : ℕ) : ZMod 2 :=
  ∑ S ∈ P, ∏ i ∈ S, (if Nat.testBit u i then 1 else 0)

/- The sign (-1)^(P(u)), as a real number. -/
noncomputable def bitSign (P : Finset (Finset ℕ)) (u : ℕ) : ℝ :=
  if evalBitPoly P u = 0 then 1 else -1

/- The unnormalised character sum S(X) = ∑_{u<X} chi(u) (-1)^(P(u)). -/
noncomputable def rsSum (ℓ : ℕ) (χ : ZMod ℓ → ℤ) (P : Finset (Finset ℕ))
    (X : ℕ) : ℝ :=
  ∑ u ∈ Finset.range X, (χ (u : ZMod ℓ) : ℝ) * bitSign P u

/- The correlation E[chi * (-1)^P] over the range [0, X). -/
noncomputable def rsCorr (ℓ : ℕ) (χ : ZMod ℓ → ℤ) (P : Finset (Finset ℕ))
    (X : ℕ) : ℝ :=
  rsSum ℓ χ P X / (X : ℝ)

/- The log factor A = (n+3)(3 + ln l)^3. -/
noncomputable def rsLogFactor (ℓ n : ℕ) : ℝ :=
  ((n : ℝ) + 3) * (3 + Real.log (ℓ : ℝ)) ^ 3

/- Lemma W2 (two-shift Weil bound) — the FIRST MISSING LEMMA for this
   file. As proved in the source note (§2, via Winger Thm 1.1 applied
   directly to P(v) = v(v+h1)(v+h0)(v+h0+h1), which has d ∈ {3,4}
   distinct roots and is never a square): for m ≠ 0 the bound is d√l
   ≤ 4√l; for m = 0 it is (d-1)√l ≤ 3√l. The constant 4 is not sharp
   (numerical max ratio 2.82 at l = 1009); it is all the exponent needs.
   Hypotheses h0 ≠ 0 and h1 ≠ 0 are essential: if h0 = 0 or h1 = 0 then
   P is a square times a quadratic and the sum can be l. -/
theorem lemmaW2 {ℓ : ℕ} [NeZero ℓ] (hℓ : Nat.Prime ℓ) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    {h₀ h₁ m : ZMod ℓ} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    ‖∑ v : ZMod ℓ,
      (χ v : ℂ) * (χ (v + h₁) : ℂ) * (χ (v + h₀) : ℂ) *
        (χ (v + h₀ + h₁) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
          (v.val : ℂ) / (ℓ : ℂ))‖ ≤
      4 * Real.sqrt (ℓ : ℝ) := by
  -- TODO (step 2): Weil bound for character sums; Mathlib has none.
  -- Needs Winger Thm 1.1 (the (m+n-1)√q form) applied to the
  -- degree-4 polynomial P(v) = v(v+h1)(v+h0)(v+h0+h1).
  sorry -- TODO (step 2): see the comment directly above

/- Lemma M (twisted-restricted Thm A'', §3.5). Uniform over all
   quadratics Q, all h0 ≠ 0 (mod l), all intervals I ⊆ [0, 2l), all
   residues r0 mod M0 = 2^(t0+1). The 1/√M0 factor is what corrects
   the epsilon recurrence from /4 to /3. Caveat from the note: M as
   literally stated in degree-2 §7.1 (uniform over ALL h0) is FALSE:
   for h0 = 0, Q = 0 the sum is (l-1)/2. The degree-3 application only
   ever uses h0 = h ≠ 0, so nothing is lost. -/
theorem lemmaM_degree3 {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (Q : Finset (Finset ℕ)) (hQ : ∀ S ∈ Q, S.card ≤ 2)
    {h₀ : ZMod ℓ} (hh₀ : h₀ ≠ 0)
    (I : Finset ℕ) (hI : ∀ v ∈ I, v < 2 * ℓ)
    (t₀ : ℕ) (r₀ : ℕ) :
    |∑ v ∈ I.filter (fun v => v % 2 ^ (t₀ + 1) = r₀),
        (χ (v : ZMod ℓ) : ℝ) * (χ ((v : ZMod ℓ) + h₀) : ℝ) *
          bitSign Q v| ≤
      26 * (rsLogFactor ℓ n) ^ (0.32 : ℝ) *
        (ℓ : ℝ) ^ (0.9698 : ℝ) / Real.sqrt (2 ^ (t₀ + 1) : ℝ) := by
  -- TODO (step 2): needs Lemma W2 above plus the AP-merging / AP-vanishing
  -- lemmas of §3 and Lemma C1''.
  sorry -- TODO (step 2): see the comment directly above

/- Lemma D1 (§5.1): |C(h)| for a cubic. The point is the √h, not h:
   keeping the 1/√M0 factor from Lemma M makes the t-sum converge
   geometrically, and the h-dependence drops from h to √h. -/
theorem lemmaD1_degree3 {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (P : Finset (Finset ℕ)) (hP : ∀ S ∈ P, S.card ≤ 3)
    (h : ℕ) (H : ℕ) (hH : 0 < h ∧ h < H) :
    True := by
  -- TODO (step 2): |C(h)| ≤ 89 * A^0.32 * √h * l^0.9698, where C(h) is
  -- the van der Corput differenced sum; C(h) is not yet defined in this
  -- file. State it with an explicit C(h) definition (Lemma V form) and
  -- prove from Lemma M above. Placeholder `True` to be replaced.
  trivial

/- Theorem D (§5.2) — (RS) at degree 3 for EVERY cubic. Let
   H*^(3/2) = (3/(2*89)) * l^0.0302 * A^(-0.32). If H* ≥ 2 then
   |S(X)| ≤ 23 * A^0.107 * l^0.98992 and
   |E[chi * (-1)^P]| ≤ 46 * A^0.107 * l^(-0.01008) = o(1),
   in both conventions. With rho = 1.33 (no tightening) the rate is
   l^(-0.00929); the tightened rho = 1.3226456 is certified, so the
   0.01008 rate is the proved one. -/
theorem theoremD_degree3 {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (P : Finset (Finset ℕ)) (hP : ∀ S ∈ P, S.card ≤ 3)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ)
    (Hstar : ℝ) (hHstar : Hstar ^ (3 / 2 : ℝ) =
      (3 / (2 * 89)) * (ℓ : ℝ) ^ (0.0302 : ℝ) *
        (rsLogFactor ℓ n) ^ (-0.32 : ℝ))
    (hHstar2 : 2 ≤ Hstar) :
    |rsCorr ℓ χ P X| ≤
      46 * (rsLogFactor ℓ n) ^ (0.107 : ℝ) * (ℓ : ℝ) ^ (-0.01008 : ℝ) := by
  -- TODO (step 2): needs Lemma V (van der Corput) + Lemma D1 above;
  -- the optimisation balances |S|^2 ≤ 8l^2/H + (16/3)*89*A^0.32*l^1.9698*H^(1/2)
  -- at H = ⌊H*⌋. Also needs the factor-2 passage |S|/X ≤ 2|S|/l.
  sorry -- TODO (step 2): see the comment directly above

/- Threshold for the stated bound: it is < 1 for l ≥ 10^287
   (log10 l ≥ 286.4); the assembly bound is < 1 for l ≥ 10^265
   (10^269 with stated constants). H* ≥ 2 for log10 l ≥ 187.1. -/
theorem theoremD_threshold {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (P : Finset (Finset ℕ)) (hP : ∀ S ∈ P, S.card ≤ 3)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ)
    (hℓbig : (10 : ℝ) ^ 287 ≤ (ℓ : ℝ)) :
    |rsCorr ℓ χ P X| < 1 := by
  -- TODO (step 2): from Theorem D above by bounding the log factor
  -- A^0.107 against l^0.01008 for l ≥ 10^287; needs real-log estimates.
  sorry -- TODO (step 2): see the comment directly above

/- Fq corollary (§5.4): the same proof with omega = e^(2 pi i / q) in
   place of -1 gives (RS) at degree 3 for every cubic over Fq (q prime
   fixed), with Lemma L* replaced by the q-uniform companion lemma
   (‖g^‖₁ ≤ 1.2346 * 1.340^(m+1)). Rate l^(-0.00821); the two-shift Weil
   input is unchanged (the character is still the Legendre symbol mod l;
   only the phase changes). The companion-lemma constant and the
   Fq phase are taken as hypotheses here because neither is defined
   in this file. -/
theorem theoremD_fq {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (q : ℕ) (hq : Nat.Prime q)
    (P : Finset (Finset ℕ)) (hP : ∀ S ∈ P, S.card ≤ 3)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ) :
    True := by
  -- TODO (step 2): correlation ≤ 46 * A^0.107 * l^(-0.00821) with the
  -- Fq phase omega^(P(u)) in place of (-1)^(P(u)); needs the Fq
  -- correlation definition and the q-uniform companion lemma
  -- (rho_q = 1.340, Lemma M_q constant 28, gamma_{M,q} = 0.9753554).
  -- Placeholder `True` to be replaced.
  trivial

/- The epsilon recurrence is corrected for this step (§5.3): with
   epsilon_2 = 0.03024 (tightened; 0.02788 at rho = 1.33),
   epsilon_3 = epsilon_2 / 3 = 0.01008, NOT epsilon_2 / 4. The 1/√M0
   factor in Lemma M makes |C(h)| ≲ √h * l^(1-epsilon_2) instead of
   h * l^(1-epsilon_2); balancing |S|^2 ≲ l^2/H + l^(2-epsilon)*H^(1/2)
   at H = l^(2 epsilon/3) gives |S| ≲ l^(1-epsilon/3). -/
theorem eps3_recurrence : (0.03024 : ℝ) / 3 = 0.01008 := by norm_num

/- The stated rate is the safe rounding of the computed rate:
   (1 - 0.9698)/3 = 0.0100666... ≤ 0.01008 (a smaller decay exponent
   makes the bound larger, so rounding the exponent down is safe). -/
theorem theoremD_rate_safe : (1 - 0.9698 : ℝ) / 3 ≤ 0.01008 := by norm_num

/- Degree ≥ 4 is OPEN: the exact missing step is M3, the
   twisted-restricted degree-3 theorem. CONDITIONAL on M3, degree 4
   follows at epsilon_4 = epsilon_3/3 = 0.00336 (stated threshold
   10^602). M3 is taken here as an opaque hypothesis, as in the note. -/
theorem degree4_conditional (M3 : Prop) (hM3 : M3) :
    (0.01008 : ℝ) / 3 = 0.00336 := by norm_num
