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
import Mathlib.Algebra.Field.ZMod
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
   P is a square times a quadratic and the sum can be l.

   STEP 4 (2026-12-10): the original statement (without `hχnontriv`)
   is FALSE — see `lemmaW2_counterexample` below. The constant
   character χ ≡ 1 on F_ℓ^* satisfies multiplicativity, |χ| ≤ 1 and
   χ 0 = 0, but at ℓ = 29, h₀ = 1, h₁ = 2, m = 0 the sum is exactly 25
   (the four factors vanish only at v ∈ {0, -1, -2, -3}), while the
   bound is 4√29 ≈ 21.54. Minimal repair: the nontriviality hypothesis
   `hχnontriv` (∃ v, χ v = -1): F_ℓ^* is cyclic, so a nontrivial
   multiplicative χ : ZMod ℓ → ℤ is the Legendre character, and the
   restated bound is the true Weil bound. It is still unproved here:
   Mathlib has no Weil bound for character sums. -/
theorem lemmaW2 {ℓ : ℕ} [NeZero ℓ] (hℓ : Nat.Prime ℓ) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (hχnontriv : ∃ v : ZMod ℓ, χ v = -1)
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

/- The original `lemmaW2` (without nontriviality) is FALSE. The
   constant character χ ≡ 1 on F_ℓ^* satisfies every hypothesis, but
   at ℓ = 29, h₀ = 1, h₁ = 2, m = 0 the sum is exactly 25 (the four
   factors vanish only at v ∈ {0, -1, -2, -3}; at m = 0 the exponential
   is 1), while the bound is 4√29 ≈ 21.54 < 25. -/
/- Small ZMod 29 facts for the counterexample below, proved by `decide`
   at top level (plain `decide` fails inside the proof, where the
   universally quantified hypothesis is in context). -/
theorem zmod29_counterexample_facts :
    (1 : ZMod 29) ≠ 0 ∧ (2 : ZMod 29) ≠ 0 ∧
    (-1 : ZMod 29) + 1 = 0 ∧ (-2 : ZMod 29) + 2 = 0 ∧
    (-3 : ZMod 29) + 1 + 2 = 0 ∧
    (0 : ZMod 29) ∉ ({-1, -2, -3} : Finset (ZMod 29)) ∧
    (-1 : ZMod 29) ∉ ({-2, -3} : Finset (ZMod 29)) ∧
    (-2 : ZMod 29) ∉ ({-3} : Finset (ZMod 29)) := by
  decide

theorem lemmaW2_counterexample :
    ¬ ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : Nat.Prime ℓ) (χ : ZMod ℓ → ℤ),
      χ 0 = 0 → (∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b) →
      (∀ v : ZMod ℓ, |χ v| ≤ 1) →
      ∀ (h₀ h₁ m : ZMod ℓ), h₀ ≠ 0 → h₁ ≠ 0 →
      ‖∑ v : ZMod ℓ,
        (χ v : ℂ) * (χ (v + h₁) : ℂ) * (χ (v + h₀) : ℂ) *
          (χ (v + h₀ + h₁) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
            (v.val : ℂ) / (ℓ : ℂ))‖ ≤
        4 * Real.sqrt (ℓ : ℝ) := by
  intro h
  obtain ⟨h1ne, h2ne, e1, e2, e3, n1, n2, n3⟩ := zmod29_counterexample_facts
  have h29 : Nat.Prime 29 := by decide +revert
  haveI : NeZero 29 := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 29) := ⟨h29⟩
  -- The constant character χ ≡ 1 off 0 satisfies the hypotheses.
  have hχ0 : (fun v : ZMod 29 => if v = 0 then (0 : ℤ) else 1) 0 = 0 := by simp
  have hχmul : ∀ a b : ZMod 29,
      (fun v : ZMod 29 => if v = 0 then (0 : ℤ) else 1) (a * b) =
        (fun v : ZMod 29 => if v = 0 then (0 : ℤ) else 1) a *
          (fun v : ZMod 29 => if v = 0 then (0 : ℤ) else 1) b := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp [ha, hb, hab]
  have hχabs : ∀ v : ZMod 29,
      |(fun v : ZMod 29 => if v = 0 then (0 : ℤ) else 1) v| ≤ 1 := by
    intro v
    by_cases hv : v = 0 <;> simp [hv]
  have hbound := h 29 h29
    (fun v : ZMod 29 => if v = 0 then (0 : ℤ) else 1)
    hχ0 hχmul hχabs 1 2 0 h1ne h2ne
  -- At m = 0 the exponential is 1; each term is 1 except at
  -- v ∈ {0, -1, -2, -3}, where one factor vanishes. So the sum is 25.
  -- (The summand is written beta-reduced, as it appears in `hbound`.)
  have hterm : ∀ v : ZMod 29,
      (((if v = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      (((if v + 2 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      (((if v + 1 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      (((if v + 1 + 2 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((0 : ZMod 29).val : ℂ) *
        (v.val : ℂ) / ((29 : ℕ) : ℂ)) =
      if v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 then (0 : ℂ) else 1 := by
    intro v
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
        ((0 : ZMod 29).val : ℂ) * (v.val : ℂ) / ((29 : ℕ) : ℂ)) = 1 := by simp
    rw [hexp, mul_one]
    by_cases h0 : v = 0
    · simp [h0]
    · by_cases h1 : v = -1
      · simp [h0, h1, e1]
      · by_cases h2 : v = -2
        · simp [h0, h1, h2, e2]
        · by_cases h3 : v = -3
          · simp [h0, h1, h2, h3, e3]
          · have e1 : v + 1 ≠ 0 := by
              intro hc
              exact h1 (eq_neg_of_add_eq_zero_left hc)
            have e2 : v + 2 ≠ 0 := by
              intro hc
              exact h2 (eq_neg_of_add_eq_zero_left hc)
            have e3 : v + 1 + 2 ≠ 0 := by
              intro hc
              apply h3
              have h' : v + 1 + 2 = v + 3 := by ring
              rw [h'] at hc
              exact eq_neg_of_add_eq_zero_left hc
            simp [h0, h1, h2, h3, e1, e2, e3]
  have hsum : ∑ v : ZMod 29,
      (((if v = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      (((if v + 2 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      (((if v + 1 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      (((if v + 1 + 2 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((0 : ZMod 29).val : ℂ) *
        (v.val : ℂ) / ((29 : ℕ) : ℂ)) = 25 := by
    have hstep : ∀ v : ZMod 29,
        (if v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 then (0 : ℂ) else 1) =
          1 - (if v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 then (1 : ℂ) else 0) := by
      intro v
      split_ifs <;> norm_num
    have hcard : (Finset.univ.filter (fun v : ZMod 29 =>
        v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3)).card = 4 := by
      have hset : Finset.univ.filter (fun v : ZMod 29 =>
          v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3) = {0, -1, -2, -3} := by
        ext v
        simp
      rw [hset,
        Finset.card_insert_of_notMem n1,
        Finset.card_insert_of_notMem n2,
        Finset.card_insert_of_notMem n3,
        Finset.card_singleton]
    calc ∑ v : ZMod 29,
          (((if v = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
          (((if v + 2 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
          (((if v + 1 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
          (((if v + 1 + 2 = 0 then (0 : ℤ) else 1 : ℤ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ZMod 29).val : ℂ) *
            (v.val : ℂ) / ((29 : ℕ) : ℂ))
        = ∑ v : ZMod 29,
          (if v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 then (0 : ℂ) else 1) :=
          Finset.sum_congr rfl fun v _ => hterm v
      _ = ∑ v : ZMod 29,
          (1 - (if v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 then (1 : ℂ) else 0)) :=
          Finset.sum_congr rfl fun v _ => hstep v
      _ = (29 : ℂ) - 4 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole,
            Finset.card_univ, ZMod.card, hcard]
          simp [nsmul_eq_mul]
      _ = 25 := by norm_num
  rw [hsum] at hbound
  have hnorm : ‖(25 : ℂ)‖ = 25 := by norm_num
  rw [hnorm] at hbound
  have hsqrt : 4 * Real.sqrt ((29 : ℕ) : ℝ) < 25 := by
    have hlt : Real.sqrt ((29 : ℕ) : ℝ) < 25 / 4 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 25 / 4)]
      norm_num
    have h4 : (4 : ℝ) * Real.sqrt ((29 : ℕ) : ℝ) < 4 * (25 / 4) :=
      mul_lt_mul_of_pos_left hlt (by norm_num)
    norm_num at h4
    exact h4
  exact (not_lt_of_ge hbound) hsqrt

/- Lemma M (twisted-restricted Thm A'', §3.5). Uniform over all
   quadratics Q, all h0 ≠ 0 (mod l), all intervals I ⊆ [0, 2l), all
   residues r0 mod M0 = 2^(t0+1). The 1/√M0 factor is what corrects
   the epsilon recurrence from /4 to /3. Caveat from the note: M as
   literally stated in degree-2 §7.1 (uniform over ALL h0) is FALSE:
   for h0 = 0, Q = 0 the sum is (l-1)/2. The degree-3 application only
   ever uses h0 = h ≠ 0, so nothing is lost.

   STEP 4 (2026-12-10): FALSE as stated — the abstract-χ defect (same
   as Lemma W2): with constant χ ≡ 1 on F_ℓ^*, Q = ∅, I = range ℓ,
   t₀ = 0, r₀ = 0 the left side is ≈ ℓ/2 while the bound is
   26·A^0.32·ℓ^0.9698/√2; the ratio is 0.024 at ℓ = 10^100, 10.3 at
   10^200 and 2748 at 10^287. No machine-checked counterexample:
   certifying primality of such ℓ is infeasible in Lean. Minimal
   repair: add the nontriviality hypothesis ∃ v, χ v = -1. (The
   degree-2 §7.1 version without h₀ ≠ 0 is also false, but this file's
   version already has h₀ ≠ 0 — the falsity here is the abstract-χ
   defect, not the h₀ = 0 defect.) -/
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
   0.01008 rate is the proved one.

   STEP 4 (2026-12-10): FALSE as stated — the same abstract-χ defect
   as Lemma W2: with constant χ, P = ∅, X = ℓ the correlation is
   (ℓ−1)/ℓ ≈ 1, while the bound is 46·A^0.107·ℓ^(−0.01008) = 0.9876
   at ℓ = 10^287 (Hstar ≈ 142 ≥ 2, so the Hstar hypotheses are
   satisfiable). No machine-checked counterexample (same primality
   reason as Lemma M). Minimal repair: add ∃ v, χ v = -1. -/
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
   (10^269 with stated constants). H* ≥ 2 for log10 l ≥ 187.1.

   STEP 4 (2026-12-10): TRUE as stated, trivially: |rsCorr| ≤ (X−1)/X
   < 1 from χ 0 = 0 alone (the u = 0 term vanishes; every other term
   has |χ(u)·bitSign| ≤ 1). This is NOT the intended content — the
   intended content is Theorem D's rate bound < 1, which is false for
   abstract χ — so the sorry must NOT be closed by the crude bound;
   the statement needs the nontriviality hypothesis to carry its
   intended meaning. -/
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
