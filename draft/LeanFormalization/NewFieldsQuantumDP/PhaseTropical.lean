import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Notation

/-
  Phase-tropical algebra (BACKLOG rank 16).

  Source: `new-fields/analysis-phase-tropical.md`.
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): Mathlib complex-number
  identities and matrix/determinant machinery for the explicit
  counterexamples below (the `2×2` systems of Theorems 7.6/7.7 are
  stated here as explicit complex identities). The field-axiom audit
  (Theorem 1.2) is stated theorem by theorem; the case analysis on
  magnitudes is routine but needs `Complex.abs` comparison lemmas,
  so the proofs are deferred with TODOs.

  Headline: `(ℂ, ⊕, ⊙)` with `⊕` by dominant magnitude and additive
  interference on ties satisfies every field axiom except
  associativity of `⊕` (Thm 1.2, counterexample `a = 1, b = i,
  c = -1`) — and that one failure destroys linear algebra
  completely: matrix multiplication is not associative (Thm 5.2),
  the determinant is not multiplicative and not even well-defined
  for `n ≥ 3` (Thm 6.3, explicit 3×3 matrix giving `14 - 2i` vs
  `24 + 8i` under different enumerations), and an invertible 2×2
  matrix can have a linear system with no solution (Thm 7.6) or
  with two solutions (Thm 7.7). The valuation tropicalizes exactly
  except on ties, where the defect is exactly `log |1 + e^{iθ}| ≤ log 2`.
-/

namespace PhaseTropical

open Classical

/-- Definition 1.1 of the source note (naive phase-tropical sum):
keep the dominant term; on a magnitude tie, add. In particular
`0 ⊕ a = a` and `a ⊕ a = 2a`. `⊙` is ordinary complex
multiplication. -/
noncomputable def ptAdd (a b : ℂ) : ℂ :=
  if ‖a‖ > ‖b‖ then a
  else if ‖b‖ > ‖a‖ then b
  else a + b

infixl:65 " ⊕ₜ " => ptAdd

theorem norm_eq_sqrt_normSq (z : ℂ) : ‖z‖ = Real.sqrt (Complex.normSq z) := by
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Theorem 1.2(a): `⊕` is commutative. -/
theorem ptAdd_comm (a b : ℂ) : a ⊕ₜ b = b ⊕ₜ a := by
  unfold ptAdd
  by_cases h1 : ‖a‖ > ‖b‖
  · by_cases h2 : ‖b‖ > ‖a‖
    · exact absurd (lt_trans h2 h1) (lt_irrefl _)
    · simp only [h1, h2, if_true, if_false]
  · by_cases h2 : ‖b‖ > ‖a‖
    · simp only [h1, h2, if_true, if_false]
    · simp only [h1, h2, if_true, if_false, add_comm]
/-- Theorem 1.2(b): `0` is the identity for `⊕`. -/
theorem ptAdd_zero (a : ℂ) : (0 : ℂ) ⊕ₜ a = a ∧ a ⊕ₜ (0 : ℂ) = a := by
  constructor
  · unfold ptAdd
    by_cases ha : a = 0
    · subst ha; simp
    · have hpos : (0:ℝ) < ‖a‖ := norm_pos_iff.mpr ha
      have h1 : ¬ ‖(0:ℂ)‖ > ‖a‖ := by rw [norm_zero]; exact not_lt_of_gt hpos
      have h2 : ‖a‖ > ‖(0:ℂ)‖ := by rw [norm_zero]; exact hpos
      rw [ite_eq_right h1, ite_eq_left h2]
  · unfold ptAdd
    by_cases ha : a = 0
    · subst ha; simp
    · have hpos : (0:ℝ) < ‖a‖ := norm_pos_iff.mpr ha
      have h2 : ‖a‖ > ‖(0:ℂ)‖ := by rw [norm_zero]; exact hpos
      rw [ite_eq_left h2]
/-- Theorem 1.2(c): every `a` has the additive inverse `-a` under `⊕`. -/
theorem ptAdd_neg (a : ℂ) : a ⊕ₜ (-a) = 0 := by
  unfold ptAdd
  simp [norm_neg, add_neg_cancel]
/-- Theorem 1.2(e): `⊙` distributes over `⊕` exactly, in all cases
including the tie-cancellation case `a + b = 0` (Remark 1.4: the
surprising part of the audit — scaling preserves the magnitude
comparison on which `⊕` is built). -/
theorem ptAdd_distrib (lam a b : ℂ) :
    lam * (a ⊕ₜ b) = (lam * a) ⊕ₜ (lam * b) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [ptAdd]
  · have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hiff : ∀ x y : ℂ, ‖lam * x‖ > ‖lam * y‖ ↔ ‖x‖ > ‖y‖ := by
      intro x y
      rw [norm_mul, norm_mul]
      constructor
      · intro h
        by_contra hcon
        push Not at hcon
        rcases lt_or_eq_of_le hcon with hlt | heq
        · exact absurd (mul_lt_mul_of_pos_left hlt hpos) (not_lt_of_gt h)
        · rw [heq] at h
          exact lt_irrefl _ h
      · intro h
        exact mul_lt_mul_of_pos_left h hpos
    simp only [ptAdd, hiff]
    split_ifs <;> simp [mul_add]
/-- Theorem 1.2(f): `⊕` is NOT associative. Counterexample
`a = 1, b = i, c = -1`: `(1 ⊕ i) ⊕ (-1) = 1 + i` but
`1 ⊕ (i ⊕ (-1)) = i - 1`. -/
theorem ptAdd_not_assoc :
    ((1 : ℂ) ⊕ₜ Complex.I) ⊕ₜ (-1) ≠ (1 : ℂ) ⊕ₜ (Complex.I ⊕ₜ (-1)) := by
  have hsqrt : (1:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1I : ‖(1:ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_normSq]
    norm_num [Complex.normSq_apply]
  have hI1 : ‖Complex.I - (1:ℂ)‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_normSq]
    norm_num [Complex.normSq_apply]
  have e1 : (1:ℂ) ⊕ₜ Complex.I = 1 + Complex.I := by
    unfold ptAdd
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
  have e2 : Complex.I ⊕ₜ (-1:ℂ) = Complex.I - 1 := by
    unfold ptAdd
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    ring
  have e3 : (1 + Complex.I) ⊕ₜ (-1:ℂ) = 1 + Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [h1I, norm_neg, norm_one]; exact hsqrt)]
  have e4 : (1:ℂ) ⊕ₜ (Complex.I - 1) = Complex.I - 1 := by
    unfold ptAdd
    rw [ite_eq_right (by rw [hI1, norm_one]; exact not_lt_of_gt hsqrt),
        ite_eq_left (by rw [hI1, norm_one]; exact hsqrt)]
  rw [e1, e2, e3, e4]
  intro h
  have hcon : (1:ℂ) = -1 := by linear_combination h
  norm_num at hcon
/-- Theorem 1.2(g): `⊕` is NOT idempotent: `a ⊕ a = 2a ≠ a` for `a ≠ 0`. -/
theorem ptAdd_not_idempotent {a : ℂ} (ha : a ≠ 0) : a ⊕ₜ a = 2 * a ∧ 2 * a ≠ a := by
  constructor
  · unfold ptAdd
    simp [two_mul]
  · intro h
    apply ha
    have h2 : (2:ℂ) * a - a = 0 := sub_eq_zero.mpr h
    have h3 : (2:ℂ) * a - a = a := by ring
    rw [h3] at h2
    exact h2
/-- Corollary 1.3 (sharp summary): of the nine field axioms, exactly
one fails — associativity of `⊕`. Recorded here as the conjunction
of the audit above. -/
theorem field_axiom_audit :
    (∀ a b : ℂ, a ⊕ₜ b = b ⊕ₜ a) ∧
    (∀ a : ℂ, (0 : ℂ) ⊕ₜ a = a) ∧
    (∀ a : ℂ, a ⊕ₜ (-a) = 0) ∧
    (∀ lam a b : ℂ, lam * (a ⊕ₜ b) = (lam * a) ⊕ₜ (lam * b)) ∧
    ((1 : ℂ) ⊕ₜ Complex.I) ⊕ₜ (-1) ≠ (1 : ℂ) ⊕ₜ (Complex.I ⊕ₜ (-1)) :=
  ⟨ptAdd_comm, fun a => (ptAdd_zero a).1, ptAdd_neg, ptAdd_distrib,
    ptAdd_not_assoc⟩

/-- Definition 2.1 / Theorem 2.2: the total-order repair
`a ⊕≺ b = max≺ {a, b}` (magnitude-first, ties by increasing
argument) is associative, commutative and idempotent with `0` as
identity — a commutative idempotent monoid. It loses additive
inverses and (Theorem 2.3) distributivity except for
`λ ∈ ℝ≥0`. -/
noncomputable def ptAddMax (a b : ℂ) : ℂ :=
  if ‖a‖ > ‖b‖ then a
  else if ‖b‖ > ‖a‖ then b
  else if Complex.arg a ≥ Complex.arg b then a
  else b

infixl:65 " ⊕ₘ " => ptAddMax

theorem ptAddMax_distrib_back (r : ℝ) (hr : 0 ≤ r) :
    ∀ a b : ℂ, (r : ℂ) * (a ⊕ₘ b) = ((r : ℂ) * a) ⊕ₘ ((r : ℂ) * b) := by
  intro a b
  rcases eq_or_ne r 0 with hr0 | hr0
  · subst hr0
    simp [ptAddMax]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hnorm : ∀ x : ℂ, ‖(r : ℂ) * x‖ = r * ‖x‖ := by
      intro x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    have harg : ∀ x : ℂ, Complex.arg ((r : ℂ) * x) = Complex.arg x :=
      fun x => Complex.arg_real_mul x hrpos
    unfold ptAddMax
    by_cases h1 : ‖a‖ > ‖b‖
    · have h1' : ‖(r : ℂ) * a‖ > ‖(r : ℂ) * b‖ := by
        rw [hnorm, hnorm]
        exact mul_lt_mul_of_pos_left h1 hrpos
      rw [ite_eq_left h1, ite_eq_left h1']
    · by_cases h2 : ‖b‖ > ‖a‖
      · have h2' : ‖(r : ℂ) * b‖ > ‖(r : ℂ) * a‖ := by
          rw [hnorm, hnorm]
          exact mul_lt_mul_of_pos_left h2 hrpos
        rw [ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (by rw [hnorm, hnorm]; exact not_lt_of_gt (mul_lt_mul_of_pos_left h2 hrpos)),
            ite_eq_left h2']
      · have hEq : ‖a‖ = ‖b‖ := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
        have hnorm' : ‖(r : ℂ) * a‖ = ‖(r : ℂ) * b‖ := by rw [hnorm, hnorm, hEq]
        by_cases h3 : Complex.arg a ≥ Complex.arg b
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
              ite_eq_right (by rw [hnorm']; exact lt_irrefl _),
              ite_eq_right (by rw [hnorm']; exact lt_irrefl _),
              ite_eq_left (by rw [harg, harg]; exact h3)]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right (by rw [hnorm']; exact lt_irrefl _),
              ite_eq_right (by rw [hnorm']; exact lt_irrefl _),
              ite_eq_right (by rw [harg, harg]; exact h3)]

theorem ptAddMax_distrib_fwd (lam : ℂ)
    (h : ∀ a b : ℂ, lam * (a ⊕ₘ b) = (lam * a) ⊕ₘ (lam * b)) :
    ∃ r : ℝ, 0 ≤ r ∧ lam = r := by
  by_contra hcon
  push Not at hcon
  have hlam0 : lam ≠ 0 := by
    intro h0
    exact hcon 0 le_rfl (by simp [h0])
  have hφ0 : Complex.arg lam ≠ 0 := by
    intro hφ0
    apply hcon ‖lam‖ (norm_nonneg _)
    rw [← Complex.norm_mul_cos_add_sin_mul_I lam, hφ0]
    simp
  have hφmem : Complex.arg lam ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc lam
  have hφne : Complex.arg lam ≠ 0 := hφ0
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  rcases lt_or_gt_of_ne hφne with hφneg | hφpos
  · -- arg lam < 0: a = exp (-φ/2 i), b = exp ((-Real.pi - φ/2) i)
    have ha0 : Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    have hb0 : Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    have hna : ‖Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have hnb : ‖Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have harga : Complex.arg (Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        -Complex.arg lam / 2 := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      refine ⟨by linarith [hφmem.1, hφmem.2], by linarith [hφmem.1, hφmem.2]⟩
    have hargb : Complex.arg (Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        -Real.pi - Complex.arg lam / 2 := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      refine ⟨by linarith [hφmem.1, hφmem.2], by linarith [hφmem.1, hφmem.2]⟩
    have hab : Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ⊕ₘ
        Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) := by
      unfold ptAddMax
      rw [ite_eq_right (by rw [hna, hnb]; exact lt_irrefl _),
          ite_eq_right (by rw [hna, hnb]; exact lt_irrefl _),
          ite_eq_left (by rw [harga, hargb]; linarith)]
    have hargla : Complex.arg (lam * Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.arg lam / 2 := by
      have hmem : Complex.arg lam +
          Complex.arg (Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) ∈
          Set.Ioc (-Real.pi) Real.pi := by
        rw [harga]
        constructor <;> linarith [hφmem.1, hφmem.2]
      rw [Complex.arg_mul hlam0 ha0 hmem, harga]
      ring
    have harglb : Complex.arg (lam * Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        Real.pi + Complex.arg lam / 2 := by
      rw [Complex.arg_mul_of_le_neg_pi (by rw [hargb]; linarith [hφmem.1, hφmem.2]), hargb]
      ring
    have hflip : (lam * Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) ⊕ₘ
        (lam * Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        lam * Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) := by
      unfold ptAddMax
      have hn : ‖lam * Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)‖ =
          ‖lam * Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_mul, hna, hnb, mul_one]
      rw [ite_eq_right (by rw [hn]; exact lt_irrefl _),
          ite_eq_right (by rw [hn]; exact lt_irrefl _),
          ite_eq_right (by rw [hargla, harglb]; linarith)]
    have hdist := h (Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I))
    rw [hab, hflip] at hdist
    have hne : lam * Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ≠
        lam * Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) := by
      intro hcon2
      have hab2 : Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ hlam0 hcon2
      have harg2 : Complex.arg (Complex.exp (((-Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
          Complex.arg (Complex.exp (((-Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [hab2]
      rw [harga, hargb] at harg2
      linarith
    exact hne hdist
  · -- arg lam > 0: a = exp ((Real.pi - φ/2) i), b = 1
    have ha0 : Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    have hna : ‖Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have harga : Complex.arg (Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        Real.pi - Complex.arg lam / 2 := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      refine ⟨by linarith [hφmem.1, hφmem.2], by linarith [hφmem.1, hφmem.2]⟩
    have hargb : Complex.arg (1 : ℂ) = 0 := by simp
    have hab : Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ⊕ₘ (1 : ℂ) =
        Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) := by
      unfold ptAddMax
      rw [ite_eq_right (by rw [hna, norm_one]; exact lt_irrefl _),
          ite_eq_right (by rw [hna, norm_one]; exact lt_irrefl _),
          ite_eq_left (by rw [harga, hargb]; linarith [hφmem.2])]
    have hargla : Complex.arg (lam * Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.arg lam / 2 - Real.pi := by
      rw [Complex.arg_mul_of_pi_lt (by rw [harga]; linarith [hφmem.1, hφmem.2]), harga]
      ring
    have harglb : Complex.arg (lam * (1 : ℂ)) = Complex.arg lam := by
      rw [mul_one]
    have hflip : (lam * Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) ⊕ₘ
        (lam * (1 : ℂ)) = lam * (1 : ℂ) := by
      unfold ptAddMax
      have hn : ‖lam * Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)‖ =
          ‖lam * (1 : ℂ)‖ := by
        rw [norm_mul, norm_mul, hna, norm_one, mul_one]
      rw [ite_eq_right (by rw [hn]; exact lt_irrefl _),
          ite_eq_right (by rw [hn]; exact lt_irrefl _),
          ite_eq_right (by rw [hargla, harglb]; linarith [hφmem.1])]
    have hdist := h (Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) (1 : ℂ)
    rw [hab, hflip] at hdist
    have hne : lam * Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) ≠
        lam * (1 : ℂ) := by
      intro hcon2
      have hab2 : Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I) = (1 : ℂ) :=
        mul_left_cancel₀ hlam0 hcon2
      have harg2 : Complex.arg (Complex.exp (((Real.pi - Complex.arg lam / 2 : ℝ) : ℂ) * Complex.I)) =
          Complex.arg (1 : ℂ) := by rw [hab2]
      rw [harga, hargb] at harg2
      linarith [hφmem.2]
    exact hne hdist

/-- Theorem 2.3 (distributivity classification for the standard
order): `⊙` distributes over `⊕≺` for all `a, b` iff
`λ ∈ ℝ≥0`. -/
theorem ptAddMax_distrib_iff (lam : ℂ) :
    (∀ a b : ℂ, lam * (a ⊕ₘ b) = (lam * a) ⊕ₘ (lam * b)) ↔
      ∃ r : ℝ, 0 ≤ r ∧ lam = r := by
  constructor
  · exact ptAddMax_distrib_fwd lam
  · rintro ⟨r, hr, rfl⟩
    exact ptAddMax_distrib_back r hr
/-- Definition 3.1 / Theorem 3.3: the valuation `v(z) = log |z|`
tropicalizes exactly except on ties, where the defect is exactly
`log |1 + e^{iθ}| ≤ log 2`. -/
noncomputable def ptVal (z : ℂ) : ℝ := Real.log ‖z‖

/-- Theorem 3.2 (restated): multiplication is exact, `v(a ⊙ b) = v(a) + v(b)`,
for `a, b ≠ 0`. As originally stated (without the nonzero hypotheses) the
identity is FALSE: with `a = 0`, `b = 2` the left side is `v(0) = log 0 = 0`
while the right side is `v(0) + v(2) = log 2 ≠ 0` (see `ptVal_mul_false`).
The source note's `v(0) = -∞` is not a real number, so the honest
real-valued statement needs the nonzero hypotheses. -/
theorem ptVal_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ptVal (a * b) = ptVal a + ptVal b := by
  unfold ptVal
  rw [norm_mul, Real.log_mul (norm_pos_iff.mpr ha).ne' (norm_pos_iff.mpr hb).ne']
theorem ptVal_mul_false : ¬ ∀ a b : ℂ, ptVal (a * b) = ptVal a + ptVal b := by
  intro h
  have h0 := h 0 2
  have e : ptVal ((0:ℂ) * 2) = 0 := by simp [ptVal]
  have e2 : ptVal (0:ℂ) + ptVal (2:ℂ) = Real.log 2 := by
    simp [ptVal]
  rw [e, e2] at h0
  exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' h0.symm

/-- Theorem 3.3, tie defect: on the equal-magnitude locus
`|a| = |b| = r > 0` with `b / a = e^{iθ}`,
`v(a ⊕ b) = v(a) + log |1 + e^{iθ}|`, and the defect
`log |1 + e^{iθ}| = log (2 |cos (θ/2)|) ∈ (-∞, log 2]`.
The hypothesis `a + b ≠ 0` is needed: as originally stated the middle
equality is FALSE at `b = -a`, where `a ⊕ b = 0` so the left side is
`v(0) = 0` while the right side is `v(a) + log |1 + (-1)| = v(a) ≠ 0`. -/
theorem ptVal_tie_defect {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ = ‖b‖) (hab : a + b ≠ 0) :
    ∃ θ : ℝ, b / a = Complex.exp (θ * Complex.I) ∧
      ptVal (a ⊕ₜ b) = ptVal a + Real.log ‖1 + Complex.exp (θ * Complex.I)‖ ∧
      Real.log ‖1 + Complex.exp (θ * Complex.I)‖ ≤ Real.log 2 := by
  have hba : b / a = Complex.exp (Complex.arg (b / a) * Complex.I) := by
    have hnorm : ‖b / a‖ = 1 := by
      rw [norm_div, ← h]
      exact div_self (norm_pos_iff.mpr ha).ne'
    have key := Complex.norm_mul_exp_arg_mul_I (b / a)
    rw [hnorm] at key
    simp only [Complex.ofReal_one, one_mul] at key
    exact key.symm
  refine ⟨Complex.arg (b / a), hba, ?_, ?_⟩
  · have htie : a ⊕ₜ b = a + b := by
      unfold ptAdd
      rw [ite_eq_right (by rw [h]; exact lt_irrefl _),
          ite_eq_right (by rw [h]; exact lt_irrefl _)]
    have hfac : a + b = a * (1 + b / a) := by
      field_simp
    have hne : (1:ℂ) + Complex.exp (Complex.arg (b / a) * Complex.I) ≠ 0 := by
      rw [← hba]
      have h2 : (1:ℂ) + b / a = (a + b) / a := by field_simp
      rw [h2]
      exact div_ne_zero hab ha
    rw [htie, hfac,
      show (1:ℂ) + b / a = 1 + Complex.exp (Complex.arg (b / a) * Complex.I) from by congr 1]
    unfold ptVal
    rw [norm_mul, Real.log_mul (norm_pos_iff.mpr ha).ne' (norm_pos_iff.mpr hne).ne']
  · have hle : ‖(1:ℂ) + Complex.exp (Complex.arg (b / a) * Complex.I)‖ ≤ 2 := by
      have h1 := norm_add_le (1:ℂ) (Complex.exp (Complex.arg (b / a) * Complex.I))
      rw [norm_one, Complex.norm_exp_ofReal_mul_I] at h1
      linarith
    have hpos : (0:ℝ) < ‖(1:ℂ) + Complex.exp (Complex.arg (b / a) * Complex.I)‖ := by
      have hne : (1:ℂ) + Complex.exp (Complex.arg (b / a) * Complex.I) ≠ 0 := by
        rw [← hba]
        have h2 : (1:ℂ) + b / a = (a + b) / a := by field_simp
        rw [h2]
        exact div_ne_zero hab ha
      exact norm_pos_iff.mpr hne
    exact Real.log_le_log hpos hle
/-- Definition 5.1 / Theorem 5.2: matrix multiplication (left-folded
iterated `⊕`) is not associative. With
`A = [[1,1],[0,0]]`, `B = [[1,0],[i,-1]]`, `C = [[1,0],[1,0]]`,
`(AB)C ≠ A(BC)`: the `(1,1)` entries are `1 + i` and `i - 1`. -/
noncomputable def ptMatMul2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (A i 0 * B 0 j) ⊕ₜ (A i 1 * B 1 j)

theorem ptMatMul_not_assoc :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; Complex.I, -1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 0]
    ptMatMul2 (ptMatMul2 A B) C ≠ ptMatMul2 A (ptMatMul2 B C) := by
  have hsqrt : (1:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1I : ‖(1:ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_normSq]
    norm_num [Complex.normSq_apply]
  have hI1 : ‖Complex.I - (1:ℂ)‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_normSq]
    norm_num [Complex.normSq_apply]
  have hAB : ptMatMul2 !![1, 1; 0, 0] !![1, 0; Complex.I, -1] =
      !![1 + Complex.I, -1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, ptAdd, h1I, hsqrt] <;> norm_num
  have hBC : ptMatMul2 !![1, 0; Complex.I, -1] !![1, 0; 1, 0] =
      !![1, 0; Complex.I - 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, ptAdd, hI1, hsqrt, sub_eq_add_neg] <;> norm_num
  have hABC1 : ptMatMul2 !![1 + Complex.I, -1; 0, 0] !![1, 0; 1, 0] =
      !![1 + Complex.I, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, ptAdd, h1I, hsqrt] <;> norm_num
  have hABC2 : ptMatMul2 !![1, 1; 0, 0] !![1, 0; Complex.I - 1, 0] =
      !![Complex.I - 1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, ptAdd, hI1, hsqrt] <;> norm_num
  show ptMatMul2 (ptMatMul2 !![1, 1; 0, 0] !![1, 0; Complex.I, -1])
      !![1, 0; 1, 0] ≠
    ptMatMul2 !![1, 1; 0, 0]
      (ptMatMul2 !![1, 0; Complex.I, -1] !![1, 0; 1, 0])
  rw [hAB, hBC, hABC1, hABC2]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_fin_one] at h00
  have hcon : (1:ℂ) = -1 := by linear_combination h00
  norm_num at hcon
/-- Definition 6.1 / Theorem 6.2(d): the `2×2` determinant is not
multiplicative. With `A = [[1,1],[0,1]]`, `B = [[1,0],[1,1]]`,
`det A = det B = 1` but `det (AB) = 2`. -/
noncomputable def ptDet2 (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A 0 0 * A 1 1) ⊕ₜ (-(A 0 1 * A 1 0))

theorem ptDet2_not_multiplicative :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
    ptDet2 (ptMatMul2 A B) ≠ ptDet2 A * ptDet2 B := by
  have hAB : ptMatMul2 !![1, 1; 0, 1] !![1, 0; 1, 1] = !![2, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, ptAdd] <;> norm_num
  have hA : ptDet2 !![1, 1; 0, 1] = 1 := by
    unfold ptDet2 ptAdd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hB : ptDet2 !![1, 0; 1, 1] = 1 := by
    unfold ptDet2 ptAdd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hABdet : ptDet2 !![2, 1; 1, 1] = 2 := by
    unfold ptDet2 ptAdd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  show ptDet2 (ptMatMul2 !![1, 1; 0, 1] !![1, 0; 1, 1]) ≠
    ptDet2 !![1, 1; 0, 1] * ptDet2 !![1, 0; 1, 1]
  rw [hAB, hA, hB, hABdet]
  norm_num
theorem ptAdd_neg_self (x : ℂ) : (-x) ⊕ₜ x = 0 := by
  rw [ptAdd_comm]
  exact ptAdd_neg x
theorem ptAdd_div_diag {p q D : ℂ} (hD : D ≠ 0)
    (hdet : D = p ⊕ₜ (-q)) : (p / D) ⊕ₜ (-q / D) = 1 := by
  by_cases h1 : ‖p‖ > ‖q‖
  · have hp0 : p ≠ 0 := by
      intro hp0
      rw [hp0, norm_zero] at h1
      exact not_lt_of_ge (norm_nonneg q) h1
    have hDp : D = p := by
      rw [hdet]
      unfold ptAdd
      rw [ite_eq_left (by rw [norm_neg]; exact h1)]
    have hnorm : ‖-q / D‖ < ‖p / D‖ := by
      rw [hDp, norm_div, norm_div, norm_neg, div_self (norm_pos_iff.mpr hp0).ne']
      rw [div_lt_one (norm_pos_iff.mpr hp0)]
      exact h1
    unfold ptAdd
    rw [ite_eq_left hnorm, hDp, div_self hp0]
  · by_cases h2 : ‖q‖ > ‖p‖
    · have hq0 : q ≠ 0 := by
        intro hq0
        rw [hq0, norm_zero] at h2
        exact not_lt_of_ge (norm_nonneg p) h2
      have hDq : D = -q := by
        rw [hdet]
        unfold ptAdd
        rw [ite_eq_right (by rw [norm_neg]; exact h1),
            ite_eq_left (by rw [norm_neg]; exact h2)]
      have hnorm : ‖p / D‖ < ‖-q / D‖ := by
        rw [hDq, norm_div, norm_div, norm_neg, div_self (norm_pos_iff.mpr hq0).ne']
        rw [div_lt_one (norm_pos_iff.mpr hq0)]
        exact h2
      unfold ptAdd
      rw [ite_eq_right (not_lt_of_ge hnorm.le), ite_eq_left hnorm, hDq,
        div_self (neg_ne_zero.mpr hq0)]
    · have hEq : ‖p‖ = ‖q‖ := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
      have hDp : D = p - q := by
        rw [hdet]
        unfold ptAdd
        rw [ite_eq_right (by rw [norm_neg, hEq]; exact lt_irrefl _),
            ite_eq_right (by rw [norm_neg, hEq]; exact lt_irrefl _)]
        ring
      have hnorm : ‖p / D‖ = ‖-q / D‖ := by
        rw [norm_div, norm_div, norm_neg, hEq]
      unfold ptAdd
      rw [ite_eq_right (by rw [hnorm]; exact lt_irrefl _),
          ite_eq_right (by rw [hnorm]; exact lt_irrefl _)]
      rw [← add_div, ← sub_eq_add_neg, ← hDp, div_self hD]
theorem ptDet2_eq_zero {a b c d : ℂ} :
    (a * d) ⊕ₜ (-(b * c)) = 0 ↔ a * d = b * c := by
  constructor
  · intro h
    by_cases h1 : ‖a * d‖ > ‖b * c‖
    · have hdet : (a * d) ⊕ₜ (-(b * c)) = a * d := by
        unfold ptAdd
        rw [ite_eq_left (by rw [norm_neg]; exact h1)]
      rw [hdet] at h
      have hq : b * c = 0 := by
        by_contra hcon
        have hpos : (0:ℝ) < ‖b * c‖ := norm_pos_iff.mpr hcon
        rw [h, norm_zero] at h1
        exact not_lt_of_ge hpos.le h1
      rw [h, hq]
    · by_cases h2 : ‖b * c‖ > ‖a * d‖
      · have hdet : (a * d) ⊕ₜ (-(b * c)) = -(b * c) := by
          unfold ptAdd
          rw [ite_eq_right (by rw [norm_neg]; exact h1),
              ite_eq_left (by rw [norm_neg]; exact h2)]
        rw [hdet] at h
        have hp : a * d = 0 := by
          by_contra hcon
          have hpos : (0:ℝ) < ‖a * d‖ := norm_pos_iff.mpr hcon
          have hq0 : b * c = 0 := neg_eq_zero.mp h
          rw [hq0, norm_zero] at h2
          exact not_lt_of_ge hpos.le h2
        rw [hp, neg_eq_zero.mp h]
      · have hEq : ‖a * d‖ = ‖b * c‖ := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
        have hdet : (a * d) ⊕ₜ (-(b * c)) = a * d - b * c := by
          unfold ptAdd
          rw [ite_eq_right (by rw [norm_neg, hEq]; exact lt_irrefl _),
              ite_eq_right (by rw [norm_neg, hEq]; exact lt_irrefl _)]
          ring
        rw [hdet] at h
        exact sub_eq_zero.mp h
  · intro h
    have hEq : ‖a * d‖ = ‖b * c‖ := by rw [h]
    unfold ptAdd
    rw [ite_eq_right (by rw [norm_neg, hEq]; exact lt_irrefl _),
        ite_eq_right (by rw [norm_neg, hEq]; exact lt_irrefl _),
        ← h, add_neg_cancel]
theorem ptDet2_invertible_back_aux {a b c d : ℂ}
    (hdet : (a * d) ⊕ₜ (-(b * c)) ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      ptMatMul2 !![a, b; c, d] B = 1 ∧ ptMatMul2 B !![a, b; c, d] = 1 := by
  set D := (a * d) ⊕ₜ (-(b * c)) with hD
  refine ⟨!![d / D, -b / D; -c / D, a / D], ?_, ?_⟩
  · have hdet' : D = (a * d) ⊕ₜ (-(b * c)) := rfl
    have e00 : (a * (d / D)) ⊕ₜ (b * (-c / D)) = 1 := by
      rw [← mul_div_assoc, neg_div, mul_neg, ← mul_div_assoc, ← neg_div]
      exact ptAdd_div_diag hdet hdet'
    have e01 : (a * (-b / D)) ⊕ₜ (b * (a / D)) = 0 := by
      rw [neg_div, mul_neg, ← mul_div_assoc, ← mul_div_assoc, mul_comm b a]
      exact ptAdd_neg_self ((a * b) / D)
    have e10 : (c * (d / D)) ⊕ₜ (d * (-c / D)) = 0 := by
      rw [← mul_div_assoc, neg_div, mul_neg, ← mul_div_assoc, mul_comm d c]
      exact ptAdd_neg ((c * d) / D)
    have e11 : (c * (-b / D)) ⊕ₜ (d * (a / D)) = 1 := by
      rw [neg_div, mul_neg, ← mul_div_assoc, ← mul_div_assoc, mul_comm c b, mul_comm d a]
      rw [ptAdd_comm, ← neg_div]
      exact ptAdd_div_diag hdet hdet'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, e00, e01, e10, e11]
  · have hdet' : D = (d * a) ⊕ₜ (-(c * b)) := by
      rw [mul_comm d a, mul_comm c b]
    have hdet'' : D = (a * d) ⊕ₜ (-(c * b)) := by
      rw [mul_comm c b]
    have hdet3 : D = (a * d) ⊕ₜ (-(b * c)) := rfl
    have e00 : ((d / D) * a) ⊕ₜ ((-b / D) * c) = 1 := by
      rw [div_mul_eq_mul_div, neg_div, neg_mul, div_mul_eq_mul_div, mul_comm b c,
        ← neg_div]
      exact ptAdd_div_diag hdet hdet'
    have e01 : ((d / D) * b) ⊕ₜ ((-b / D) * d) = 0 := by
      rw [div_mul_eq_mul_div, neg_div, neg_mul, div_mul_eq_mul_div, mul_comm b d]
      exact ptAdd_neg ((d * b) / D)
    have e10 : ((-c / D) * a) ⊕ₜ ((a / D) * c) = 0 := by
      rw [neg_div, neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm c a]
      exact ptAdd_neg_self ((a * c) / D)
    have e11 : ((-c / D) * b) ⊕ₜ ((a / D) * d) = 1 := by
      rw [neg_div, neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm c b]
      rw [ptAdd_comm, ← neg_div]
      exact ptAdd_div_diag hdet hdet3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ptMatMul2, e00, e01, e10, e11]
theorem ptDet2_invertible_back (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ptDet2 A ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, ptMatMul2 A B = 1 ∧ ptMatMul2 B A = 1 := by
  obtain ⟨B, h1, h2⟩ := ptDet2_invertible_back_aux (a := A 0 0) (b := A 0 1)
    (c := A 1 0) (d := A 1 1) hdet
  have hA : !![A 0 0, A 0 1; A 1 0, A 1 1] = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA] at h1 h2
  exact ⟨B, h1, h2⟩
theorem ptDet2_invertible_fwd {a b c d : ℂ}
    (hAB : ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      ptMatMul2 !![a, b; c, d] B = 1 ∧ ptMatMul2 B !![a, b; c, d] = 1) :
    (a * d) ⊕ₜ (-(b * c)) ≠ 0 := by
  obtain ⟨B, hAB1, -⟩ := hAB
  have e11 : (a * B 0 0) ⊕ₜ (b * B 1 0) = 1 := by
    have hh := congrFun (congrFun hAB1 0) 0
    simp [ptMatMul2] at hh
    exact hh
  have e21 : (c * B 0 0) ⊕ₜ (d * B 1 0) = 0 := by
    have hh := congrFun (congrFun hAB1 1) 0
    simp [ptMatMul2] at hh
    exact hh
  have e12 : (a * B 0 1) ⊕ₜ (b * B 1 1) = 0 := by
    have hh := congrFun (congrFun hAB1 0) 1
    simp [ptMatMul2] at hh
    exact hh
  have e22 : (c * B 0 1) ⊕ₜ (d * B 1 1) = 1 := by
    have hh := congrFun (congrFun hAB1 1) 1
    simp [ptMatMul2] at hh
    exact hh
  intro hdet0
  have hpq : a * d = b * c := ptDet2_eq_zero.mp hdet0
  by_cases hp : a * d = 0
  · have hq : b * c = 0 := by rw [← hpq, hp]
    rcases mul_eq_zero.mp hp with ha0 | hd0 <;> rcases mul_eq_zero.mp hq with hb0 | hc0
    · rw [ha0, hb0] at e11
      simp [ptAdd_zero] at e11
    · rw [ha0] at e11
      rw [hc0] at e21
      simp only [zero_mul, (ptAdd_zero _).1] at e11 e21
      by_cases hB : B 1 0 = 0
      · rw [hB, mul_zero] at e11
        simp at e11
      · have hd0' : d = 0 := by
          have hdd : d * B 1 0 = 0 := e21
          exact (mul_eq_zero.mp hdd).resolve_right hB
        rw [hc0, hd0'] at e22
        simp [ptAdd_zero] at e22
    · rw [hb0] at e12
      rw [hd0] at e22
      simp only [zero_mul, (ptAdd_zero _).2] at e12 e22
      by_cases hB : B 0 1 = 0
      · rw [hB, mul_zero] at e22
        simp at e22
      · have ha0' : a = 0 := by
          have haa : a * B 0 1 = 0 := e12
          exact (mul_eq_zero.mp haa).resolve_right hB
        rw [ha0', hb0] at e11
        simp [ptAdd_zero] at e11
    · rw [hd0, hc0] at e22
      simp [ptAdd_zero] at e22
  · have hne : a * d ≠ 0 := hp
    have ha0 : a ≠ 0 := by
      intro hcon; apply hne; rw [hcon, zero_mul]
    have hb0 : b ≠ 0 := by
      intro hcon; apply hne; rw [hpq, hcon, zero_mul]
    have hc0 : c ≠ 0 := by
      intro hcon; apply hne; rw [hpq, hcon, mul_zero]
    have hcb : (c * b) / a = d := by
      rw [div_eq_iff ha0, mul_comm c b, mul_comm d a]
      exact hpq.symm
    have key : (c / a) * ((a * B 0 0) ⊕ₜ (b * B 1 0)) = (c * B 0 0) ⊕ₜ (d * B 1 0) := by
      rw [ptAdd_distrib]
      have s1 : (c / a) * (a * B 0 0) = c * B 0 0 := by
        field_simp
      have s2 : (c / a) * (b * B 1 0) = d * B 1 0 := by
        rw [div_mul_eq_mul_div, ← mul_assoc, ← div_mul_eq_mul_div, hcb]
      rw [s1, s2]
    rw [e11, e21, mul_one] at key
    rcases div_eq_zero_iff.mp key with hc | ha
    · exact hc0 hc
    · exact absurd ha ha0

/-- Theorem 6.2(e): the `2×2` invertibility criterion — `A` is
invertible (there exists `B` with `AB = BA = I` under the
left-folded product) iff `det A ≠ 0`. -/
theorem ptDet2_invertible_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      ptMatMul2 A B = 1 ∧ ptMatMul2 B A = 1) ↔ ptDet2 A ≠ 0 := by
  constructor
  · intro h
    have hA : !![A 0 0, A 0 1; A 1 0, A 1 1] = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← hA] at h
    exact ptDet2_invertible_fwd h
  · intro hdet
    exact ptDet2_invertible_back A hdet
/-- Theorem 6.3: no enumeration-independent determinant for `n ≥ 3`.
For the explicit matrix below, the lexicographic enumeration of
`S₃` gives `det A = 14 - 2i`, while the enumeration
`((0,1,2),(2,1,0),(0,2,1),(1,0,2),(1,2,0),(2,0,1))` gives
`det A = 24 + 8i`. The six signed terms in lexicographic order are
`4+8i`, `12+4i`, `2+4i`, `-4`, `14-2i`, `8-4i`. -/
noncomputable def ptDet3Lex (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  let t1 := A 0 0 * A 1 1 * A 2 2
  let t2 := -(A 0 0 * A 1 2 * A 2 1)
  let t3 := -(A 0 1 * A 1 0 * A 2 2)
  let t4 := A 0 1 * A 1 2 * A 2 0
  let t5 := A 0 2 * A 1 0 * A 2 1
  let t6 := -(A 0 2 * A 1 1 * A 2 0)
  (((((t1 ⊕ₜ t2) ⊕ₜ t3) ⊕ₜ t4) ⊕ₜ t5) ⊕ₜ t6)

noncomputable def ptDet3Alt (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  let t1 := A 0 0 * A 1 1 * A 2 2
  let t2 := -(A 0 2 * A 1 1 * A 2 0)
  let t3 := -(A 0 0 * A 1 2 * A 2 1)
  let t4 := A 0 1 * A 1 2 * A 2 0
  let t5 := A 0 2 * A 1 0 * A 2 1
  let t6 := -(A 0 1 * A 1 0 * A 2 2)
  (((((t1 ⊕ₜ t2) ⊕ₜ t3) ⊕ₜ t4) ⊕ₜ t5) ⊕ₜ t6)

theorem ptDet3_enumeration_dependent :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      !![2, 1, 2 + 2 * Complex.I;
         -2 + Complex.I, 2 - Complex.I, 2 + 2 * Complex.I;
         -1 + Complex.I, -2 + Complex.I, 2 * Complex.I]
    ptDet3Lex A = 14 - 2 * Complex.I ∧ ptDet3Alt A = 24 + 8 * Complex.I := by
  have n80_160 : Real.sqrt 80 < Real.sqrt 160 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have n160_200 : Real.sqrt 160 < Real.sqrt 200 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have n80_200 : Real.sqrt 80 < Real.sqrt 200 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have n200_640 : Real.sqrt 200 < Real.sqrt 640 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have n4_160 : (4:ℝ) < Real.sqrt 160 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have n20_160 : Real.sqrt 20 < Real.sqrt 160 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have n4_640 : (4:ℝ) < Real.sqrt 640 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have n200_640' : Real.sqrt 200 < Real.sqrt 640 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have n20_640 : Real.sqrt 20 < Real.sqrt 640 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have v1 : (2:ℂ) * (2 - Complex.I) * (2 * Complex.I) = 4 + 8 * Complex.I := by
    simp [Complex.ext_iff]; norm_num
  have v2 : -((2:ℂ) * (2 + 2 * Complex.I) * (-2 + Complex.I)) = 12 + 4 * Complex.I := by
    simp [Complex.ext_iff]; norm_num
  have v3 : -((1:ℂ) * (-2 + Complex.I) * (2 * Complex.I)) = 2 + 4 * Complex.I := by
    simp [Complex.ext_iff]; norm_num
  have v4 : (1:ℂ) * (2 + 2 * Complex.I) * (-1 + Complex.I) = -4 := by
    simp [Complex.ext_iff]; norm_num
  have v5 : (2 + 2 * Complex.I) * (-2 + Complex.I) * (-2 + Complex.I) = 14 - 2 * Complex.I := by
    simp [Complex.ext_iff]; norm_num
  have v6 : -((2 + 2 * Complex.I) * (2 - Complex.I) * (-1 + Complex.I)) = 8 - 4 * Complex.I := by
    simp [Complex.ext_iff]; norm_num
  have m1 : ‖(4:ℂ) + 8 * Complex.I‖ = Real.sqrt 80 := by
    rw [norm_eq_sqrt_normSq]; norm_num [Complex.normSq_apply]
  have m2 : ‖(12:ℂ) + 4 * Complex.I‖ = Real.sqrt 160 := by
    rw [norm_eq_sqrt_normSq]; norm_num [Complex.normSq_apply]
  have m3 : ‖(2:ℂ) + 4 * Complex.I‖ = Real.sqrt 20 := by
    rw [norm_eq_sqrt_normSq]; norm_num [Complex.normSq_apply]
  have m5 : ‖(14:ℂ) - 2 * Complex.I‖ = Real.sqrt 200 := by
    rw [norm_eq_sqrt_normSq]; norm_num [Complex.normSq_apply]
  have m6 : ‖(8:ℂ) - 4 * Complex.I‖ = Real.sqrt 80 := by
    rw [norm_eq_sqrt_normSq]; norm_num [Complex.normSq_apply]
  have m24 : ‖(24:ℂ) + 8 * Complex.I‖ = Real.sqrt 640 := by
    rw [norm_eq_sqrt_normSq]; norm_num [Complex.normSq_apply]
  have f1 : ((4:ℂ) + 8 * Complex.I) ⊕ₜ ((12:ℂ) + 4 * Complex.I) = 12 + 4 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_right (by rw [m1, m2]; exact not_lt_of_gt n80_160),
        ite_eq_left (by rw [m1, m2]; exact n80_160)]
  have f2 : ((12:ℂ) + 4 * Complex.I) ⊕ₜ ((2:ℂ) + 4 * Complex.I) = 12 + 4 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [m2, m3]; exact n20_160)]
  have f3 : ((12:ℂ) + 4 * Complex.I) ⊕ₜ (-4:ℂ) = 12 + 4 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [m2]; norm_num; exact n4_160)]
  have f4 : ((12:ℂ) + 4 * Complex.I) ⊕ₜ ((14:ℂ) - 2 * Complex.I) = 14 - 2 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_right (by rw [m2, m5]; exact not_lt_of_gt n160_200),
        ite_eq_left (by rw [m2, m5]; exact n160_200)]
  have f5 : ((14:ℂ) - 2 * Complex.I) ⊕ₜ ((8:ℂ) - 4 * Complex.I) = 14 - 2 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [m5, m6]; exact n80_200)]
  have g1 : ((4:ℂ) + 8 * Complex.I) ⊕ₜ ((8:ℂ) - 4 * Complex.I) = 12 + 4 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_right (by rw [m1, m6]; exact lt_irrefl _),
        ite_eq_right (by rw [m1, m6]; exact lt_irrefl _)]
    ring
  have g2 : ((12:ℂ) + 4 * Complex.I) ⊕ₜ ((12:ℂ) + 4 * Complex.I) = 24 + 8 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_right (by rw [m2]; exact lt_irrefl _),
        ite_eq_right (by rw [m2]; exact lt_irrefl _)]
    ring
  have g3 : ((24:ℂ) + 8 * Complex.I) ⊕ₜ (-4:ℂ) = 24 + 8 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [m24]; norm_num; exact n4_640)]
  have g4 : ((24:ℂ) + 8 * Complex.I) ⊕ₜ ((14:ℂ) - 2 * Complex.I) = 24 + 8 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [m24, m5]; exact n200_640')]
  have g5 : ((24:ℂ) + 8 * Complex.I) ⊕ₜ ((2:ℂ) + 4 * Complex.I) = 24 + 8 * Complex.I := by
    unfold ptAdd
    rw [ite_eq_left (by rw [m24, m3]; exact n20_640)]
  refine ⟨?_, ?_⟩
  · show ptDet3Lex !![2, 1, 2 + 2 * Complex.I;
         -2 + Complex.I, 2 - Complex.I, 2 + 2 * Complex.I;
         -1 + Complex.I, -2 + Complex.I, 2 * Complex.I] = 14 - 2 * Complex.I
    unfold ptDet3Lex
    dsimp only
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.tail_cons]
    rw [v1, v2, v3, v4, v5, v6, f1, f2, f3, f4, f5]
  · show ptDet3Alt !![2, 1, 2 + 2 * Complex.I;
         -2 + Complex.I, 2 - Complex.I, 2 + 2 * Complex.I;
         -1 + Complex.I, -2 + Complex.I, 2 * Complex.I] = 24 + 8 * Complex.I
    unfold ptDet3Alt
    dsimp only
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.tail_cons]
    rw [v1, v6, v2, v4, v5, v3, g1, g2, g3, g4, g5]
/-- Theorem 7.5 (Cramer's rule fails): for `A = [[1,2],[3,4]]`,
`b = (1,1)`, `det A = -6 ≠ 0`, Cramer gives `x = -2/3`,
`y = 1/2`, but `A(x,y) = (1,0) ≠ b` (the second entry is
`(-2) ⊕ 2 = 0`, a tie). -/
theorem cramer_fails :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 4]
    ptDet2 A = -6 ∧
    ((-2 / 3 : ℂ) ⊕ₜ (2 * (1 / 2 : ℂ)) = 1) ∧
    ((3 * (-2 / 3 : ℂ)) ⊕ₜ (4 * (1 / 2 : ℂ)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · show ptDet2 !![1, 2; 3, 4] = -6
    unfold ptDet2 ptAdd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one]
    norm_num
  · show (-2 / 3 : ℂ) ⊕ₜ (2 * (1 / 2 : ℂ)) = 1
    norm_num
    unfold ptAdd
    rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
  · show (3 * (-2 / 3 : ℂ)) ⊕ₜ (4 * (1 / 2 : ℂ)) = 0
    norm_num
    unfold ptAdd
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    ring
theorem ptAdd_eq_one {a b : ℂ} (h : a ⊕ₜ b = 1) :
    (a = 1 ∧ ‖b‖ ≤ ‖a‖) ∨ (b = 1 ∧ ‖a‖ ≤ ‖b‖) ∨ (a + b = 1 ∧ ‖a‖ = ‖b‖) := by
  unfold ptAdd at h
  by_cases h1 : ‖a‖ > ‖b‖
  · rw [ite_eq_left h1] at h
    exact Or.inl ⟨h, le_of_lt h1⟩
  · by_cases h2 : ‖b‖ > ‖a‖
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      exact Or.inr (Or.inl ⟨h, le_of_lt h2⟩)
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact Or.inr (Or.inr ⟨h, le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)⟩)

/-- Theorem 7.6 (an invertible matrix with an unsolvable system).
With `A = [[1,2],[3,4]]`, `b = (1,1)` as in Theorem 7.5, `A` is
invertible (`det A = -6 ≠ 0`, Theorem 6.2(e)), yet the system
`Ax = b` — i.e. `x ⊕ 2y = 1` and `3x ⊕ 4y = 1` — has NO solution.
Stated here as the explicit complex identity: no `x, y` satisfy
both rows. -/
theorem thm76_no_solution :
    ∀ x y : ℂ, ¬ (x ⊕ₜ (2 * y) = 1 ∧ (3 * x) ⊕ₜ (4 * y) = 1) := by
  intro x y ⟨h1, h2⟩
  have n2 : ∀ z : ℂ, ‖(2:ℂ) * z‖ = 2 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  have n3 : ∀ z : ℂ, ‖(3:ℂ) * z‖ = 3 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  have n4 : ∀ z : ℂ, ‖(4:ℂ) * z‖ = 4 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  have nn : ∀ z : ℂ, 0 ≤ ‖z‖ := fun z => norm_nonneg z
  rcases ptAdd_eq_one h1 with ⟨hx1, hn1⟩ | ⟨hy1, hn1⟩ | ⟨hsum1, hnorm1⟩ <;>
    rcases ptAdd_eq_one h2 with ⟨hx2, hn2⟩ | ⟨hy2, hn2⟩ | ⟨hsum2, hnorm2⟩
  · -- A + A': x = 1, 3x = 1
    have : (1:ℂ) = 1 / 3 := by
      have h3x : (3:ℂ) * x = 1 := hx2
      rw [hx1] at h3x
      linear_combination (1 / 3 : ℂ) * h3x
    norm_num at this
  · -- A + B': x = 1, 4y = 1; norms: 3‖x‖ ≤ 4‖y‖
    rw [hx1, n3, n4] at hn2
    have hyv : y = 1 / 4 := by
      have h4y : (4:ℂ) * y = 1 := hy2
      linear_combination (1 / 4 : ℂ) * h4y
    rw [hyv] at hn2
    norm_num at hn2
  · -- A + C': x = 1, 3x + 4y = 1; norms: 3‖x‖ = 4‖y‖
    have hyv : y = -1 / 2 := by
      rw [hx1] at hsum2
      linear_combination (1 / 4 : ℂ) * hsum2
    rw [hx1, hyv, n3, n4] at hnorm2
    norm_num at hnorm2
  · -- B + A': 2y = 1, 3x = 1; norms: 4‖y‖ ≤ 3‖x‖
    have hxv : x = 1 / 3 := by
      have h3x : (3:ℂ) * x = 1 := hx2
      linear_combination (1 / 3 : ℂ) * h3x
    have hyv : y = 1 / 2 := by
      have h2y : (2:ℂ) * y = 1 := hy1
      linear_combination (1 / 2 : ℂ) * h2y
    rw [hxv, hyv, n3, n4] at hn2
    norm_num at hn2
  · -- B + B': 2y = 1, 4y = 1
    have hyv : y = 1 / 2 := by
      have h2y : (2:ℂ) * y = 1 := hy1
      linear_combination (1 / 2 : ℂ) * h2y
    have hyv2 : y = 1 / 4 := by
      have h4y : (4:ℂ) * y = 1 := hy2
      linear_combination (1 / 4 : ℂ) * h4y
    rw [hyv] at hyv2
    norm_num at hyv2
  · -- B + C': 2y = 1, 3x + 4y = 1; norms: 3‖x‖ = 4‖y‖
    have hyv : y = 1 / 2 := by
      have h2y : (2:ℂ) * y = 1 := hy1
      linear_combination (1 / 2 : ℂ) * h2y
    have hxv : x = -1 / 3 := by
      rw [hyv] at hsum2
      linear_combination (1 / 3 : ℂ) * hsum2
    rw [hxv, hyv, n3, n4] at hnorm2
    norm_num at hnorm2
  · -- C + A': x + 2y = 1, 3x = 1; norms: ‖x‖ = ‖2y‖
    have hxv : x = 1 / 3 := by
      have h3x : (3:ℂ) * x = 1 := hx2
      linear_combination (1 / 3 : ℂ) * h3x
    have hyv : y = 1 / 3 := by
      rw [hxv] at hsum1
      linear_combination (1 / 2 : ℂ) * hsum1
    rw [hxv, hyv, n2] at hnorm1
    norm_num at hnorm1
  · -- C + B': x + 2y = 1, 4y = 1; norms: 3‖x‖ = 4‖y‖
    have hyv : y = 1 / 4 := by
      have h4y : (4:ℂ) * y = 1 := hy2
      linear_combination (1 / 4 : ℂ) * h4y
    have hxv : x = 1 / 2 := by
      rw [hyv] at hsum1
      linear_combination hsum1
    rw [hxv, hyv, n3, n4] at hn2
    norm_num at hn2
  · -- C + C': x + 2y = 1, 3x + 4y = 1; norms: ‖x‖ = ‖2y‖
    have hxv : x = -1 := by linear_combination (-2 : ℂ) * hsum1 + hsum2
    have hyv : y = 1 := by linear_combination (3 / 2 : ℂ) * hsum1 - (1 / 2 : ℂ) * hsum2
    rw [hxv, hyv, n2] at hnorm1
    norm_num at hnorm1
/-- Theorem 7.7 (an invertible matrix with two solutions). With
`A = [[1,1],[1,-1]]`, `b = (1,1)`, `det A = -2 ≠ 0` (so `A` is
invertible, with inverse `(1/2)[[1,1],[1,-1]]`), the system
`Ax = b` has at least two distinct solutions: `(1, 0)` and
`(1, 1/2)`. Stated here as explicit complex identities. -/
theorem thm77_two_solutions :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    ptDet2 A = -2 ∧
    ((1 : ℂ) ⊕ₜ (1 * 0) = 1 ∧ (1 : ℂ) ⊕ₜ (-(1 * 0)) = 1) ∧
    ((1 : ℂ) ⊕ₜ (1 * (1 / 2 : ℂ)) = 1 ∧
      (1 : ℂ) ⊕ₜ (-(1 * (1 / 2 : ℂ))) = 1) ∧
    ((1 : ℂ), (0 : ℂ)) ≠ ((1 : ℂ), (1 / 2 : ℂ)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show ptDet2 !![1, 1; 1, -1] = -2
    unfold ptDet2 ptAdd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one]
    norm_num
  · show (1 : ℂ) ⊕ₜ (1 * 0) = 1
    norm_num
    unfold ptAdd
    rw [ite_eq_left (by norm_num)]
  · show (1 : ℂ) ⊕ₜ (-(1 * 0)) = 1
    norm_num
    unfold ptAdd
    rw [ite_eq_left (by norm_num)]
  · show (1 : ℂ) ⊕ₜ (1 * (1 / 2 : ℂ)) = 1
    norm_num
    unfold ptAdd
    rw [ite_eq_left (by norm_num)]
  · show (1 : ℂ) ⊕ₜ (-(1 * (1 / 2 : ℂ))) = 1
    norm_num
    unfold ptAdd
    rw [ite_eq_left (by norm_num)]
  · norm_num
/-- Corollary 7.8: for `2×2` systems, `det A ≠ 0` (equivalently `A`
invertible, equivalently `rank A = 2`) implies neither existence
nor uniqueness of solutions. Rank does not control solvability
here, in either direction. -/
theorem rank_does_not_control_solvability :
    (∀ x y : ℂ, ¬ (x ⊕ₜ (2 * y) = 1 ∧ (3 * x) ⊕ₜ (4 * y) = 1)) ∧
    (∃ x₁ y₁ x₂ y₂ : ℂ, (x₁, y₁) ≠ (x₂, y₂) ∧
      (x₁ ⊕ₜ (1 * y₁) = 1 ∧ x₁ ⊕ₜ (-(1 * y₁)) = 1) ∧
      (x₂ ⊕ₜ (1 * y₂) = 1 ∧ x₂ ⊕ₜ (-(1 * y₂)) = 1)) :=
  ⟨thm76_no_solution, 1, 0, 1, 1 / 2, by norm_num,
    (thm77_two_solutions).2.1, (thm77_two_solutions).2.2.1⟩

/- Theorem 4.7: the phase hyperfield `Φ = S¹ ∪ {0} ≅ ℂ* / ℝ>0`
is a hyperfield (the quotient hyperfield `ℂ / ℝ>0`). The disk
repair (Thm 4.3, associative but not reversible, Prop. 4.4) and
the arc repair (not associative, Prop. 4.6) are recorded in the
source note; whether any hyperfield structure on all of `ℂ`
exists is open (Q1). This draft does not formalize hyperfields
(no hyperfield framework exists in Mathlib); the statement is
left as a comment. -/

end PhaseTropical
