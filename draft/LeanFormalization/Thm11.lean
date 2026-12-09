/-
  DRAFT — Theorem 11 (Paley–Zygmund failure), ROADMAP rank 1.
  Status 2026-11-22: NOT compiled, NOT imported by the project root.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see ~/workspace/lean-formalization/STATUS.md).
  It is a text draft only: no Lean process has touched it.

  The mathematics in it was verified numerically in this run:
    ρ ≈ 0.138986, η ≈ 0.083625, K = η(1+ρ) ≈ 0.09525,
    and even from π² < 10 alone, K > 0.09349 > 1/16.
  What is NOT yet verified: the Lean tactic calls below (in particular
  the reciprocal/division steps and the `nlinarith` hints) against
  Mathlib v4.36.0. First build must `#check` the lemma names and
  compile this file; expect small fixes there, not in the argument.

  Proof idea (simpler than the note's calculus route, and checked here):
  g(θ,t) = (1-θ-t)²/(1+ρ) − η/t². Since 0 < 1-θ-t < 1-t, it suffices to
  show G(t) = (1-t)²/(1+ρ) − η/t² < 0. Clearing denominators,
  G(t) = (t²(1-t)² − K) / ((1+ρ)t²) with K = η(1+ρ), and
  t²(1-t)² ≤ (1/4)² = 1/16 < K, since t(1-t) ≤ 1/4. No derivative needed.
-/
import Mathlib

open Real

/-- Theorem 11: with the proved (ρ, η), the Paley–Zygmund quantity is
    strictly negative on the open domain, so PZ cannot close axis s. -/
theorem thm11 {ρ η : ℝ}
    (hρ : ρ = 1 / 9 + 27 / (160 * π ^ 2) + 24187 / (23040 * π ^ 4))
    (hη : η = 81 / (160 * π ^ 2) + 24187 / (7680 * π ^ 4)) :
    ∀ θ t : ℝ, 0 < θ → 0 < t → θ + t < 1 →
      (1 - θ - t) ^ 2 / (1 + ρ) - η / t ^ 2 < 0 := by
  -- π² < 10 from π < 3.1416.
  have hpi_lt : π < 3.1416 := Real.pi_lt_31416
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi2 : π ^ 2 < 10 := by
    have h : (0 : ℝ) < (3.1416 - π) * (π + 3.1416) :=
      mul_pos (sub_pos.mpr hpi_lt) (by linarith)
    nlinarith
  have hpi4 : π ^ 4 < 100 := by
    have h : (0 : ℝ) < (10 - π ^ 2) * (10 + π ^ 2) :=
      mul_pos (sub_pos.mpr hpi2) (by nlinarith [sq_nonneg π])
    nlinarith
  -- Reciprocals: 1/π² > 1/10 and 1/π⁴ > 1/100.
  -- TODO (first build): verify these two `one_div_lt_one_div_of_lt` calls.
  have hinv2 : (1 : ℝ) / 10 < 1 / π ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) hpi2
  have hinv4 : (1 : ℝ) / 100 < 1 / π ^ 4 :=
    one_div_lt_one_div_of_lt (by positivity) hpi4
  -- Lower bounds on ρ and η, using only π² < 10.
  have hρ_lo : (1 : ℝ) / 9 + 27 / 1600 + 24187 / 2304000 < ρ := by
    rw [hρ]
    have e1 : (27 : ℝ) / 1600 < 27 / (160 * π ^ 2) := by
      have h : (27 : ℝ) / (160 * 10) < 27 / (160 * π ^ 2) := by
        gcongr
        · norm_num
        · positivity
        · exact hpi2
      norm_num at h ⊢
      exact h
    have e2 : (24187 : ℝ) / 2304000 < 24187 / (23040 * π ^ 4) := by
      have h : (24187 : ℝ) / (23040 * 100) < 24187 / (23040 * π ^ 4) := by
        gcongr
        · norm_num
        · positivity
        · exact hpi4
      norm_num at h ⊢
      exact h
    linarith
  have hη_lo : (81 : ℝ) / 1600 + 24187 / 768000 < η := by
    rw [hη]
    have e1 : (81 : ℝ) / 1600 < 81 / (160 * π ^ 2) := by
      have h : (81 : ℝ) / (160 * 10) < 81 / (160 * π ^ 2) := by
        gcongr
        · norm_num
        · positivity
        · exact hpi2
      norm_num at h ⊢
      exact h
    have e2 : (24187 : ℝ) / 768000 < 24187 / (7680 * π ^ 4) := by
      have h : (24187 : ℝ) / (7680 * 100) < 24187 / (7680 * π ^ 4) := by
        gcongr
        · norm_num
        · positivity
        · exact hpi4
      norm_num at h ⊢
      exact h
    linarith
  have hρ_pos : 0 < ρ := by linarith
  have hη_pos : 0 < η := by linarith
  -- The key estimate: K = η(1+ρ) > 1/16.
  -- Numerically K ≈ 0.09525; the π² < 10 lower bounds give K > 0.09349.
  have hK : (1 : ℝ) / 16 < η * (1 + ρ) := by
    have hρ1 : (1 : ℝ) + (1 / 9 + 27 / 1600 + 24187 / 2304000) < 1 + ρ := by
      linarith
    have h1 : (81 / 1600 + 24187 / 768000 : ℝ) * (1 + (1 / 9 + 27 / 1600 + 24187 / 2304000)) < η * (1 + ρ) :=
      mul_lt_mul hη_lo hρ1 (by norm_num) (le_of_lt hη_pos)
    have h2 : (1 : ℝ) / 16 < (81 / 1600 + 24187 / 768000) * (1 + (1 / 9 + 27 / 1600 + 24187 / 2304000)) := by
      norm_num
    linarith
  -- Main inequality.
  intro θ t hθ ht hθt
  have hden : 0 < (1 + ρ) * t ^ 2 := by positivity
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hρ_ne : (1 : ℝ) + ρ ≠ 0 := ne_of_gt (by linarith)
  have hfrac : (1 - θ - t) ^ 2 / (1 + ρ) - η / t ^ 2
      = ((1 - θ - t) ^ 2 * t ^ 2 - η * (1 + ρ)) / ((1 + ρ) * t ^ 2) := by
    field_simp
    ring
  rw [hfrac]
  apply div_neg_of_neg_of_pos _ hden
  -- (1-θ-t)²t² ≤ (1-t)²t² ≤ 1/16 < K, so the numerator is negative.
  have hle1 : (1 - θ - t) ^ 2 * t ^ 2 ≤ (1 - t) ^ 2 * t ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    have hpos : (0 : ℝ) < 2 * (1 - t) - θ := by linarith
    have hprod : (0 : ℝ) < θ * (2 * (1 - t) - θ) := mul_pos hθ hpos
    nlinarith
  have hle2 : (1 - t) ^ 2 * t ^ 2 ≤ 1 / 16 := by
    have h3 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h4 : (0 : ℝ) ≤ t * (1 - t) := by nlinarith [ht, hθt]
    have h5 : (0 : ℝ) ≤ (1 / 4 - t * (1 - t)) * (1 / 4 + t * (1 - t)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith
