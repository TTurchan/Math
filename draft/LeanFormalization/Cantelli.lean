/-
  DRAFT — Lemma S2 / Cantelli, finite form (ROADMAP rank 2).
  Status 2026-11-22: FULL DRAFT PROOF, NOT compiled, NOT imported by
  the project root. Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see
  ~/workspace/lean-formalization/STATUS.md). It is a text draft only:
  no Lean process has touched it.

  The mathematics was checked in this run: the bound and the key
  algebra identity (ρ + a²)/(λ + a)² = ρ/(ρ + λ²) with a = ρ/λ were
  verified on 200 random finite distributions (all cases pass).
  What is NOT yet verified: the Lean tactic calls and lemma names
  below against Mathlib v4.36.0. First build must `#check` the names
  flagged TODO below and compile this file; expect small fixes there,
  not in the argument.

  TODO (first build): verify `pow_le_pow_left₀`,
  `Finset.sum_le_sum_of_subset_of_nonneg`,
  `Finset.sum_filter_add_sum_filter_not`, `Finset.filter_congr`,
  `le_div_iff₀`, `div_eq_div_iff` against Mathlib v4.36.0.
  The `field_simp` + `ring` step in `h2` and the `rw [mul_comm]`
  step in `hP` are the most likely to need adjustment.

  Proof idea (ROADMAP §2, shifted-variable route): with Y = 1 − Z,
  λ = 1 − θ, a = ρ/λ, E[Y] = 0 and E[Y²] = ρ from the hypotheses,
  so E[(Y + a)²] = ρ + a². On {Y ≥ λ}, (Y + a)² ≥ (λ + a)², hence
  P(Y ≥ λ) ≤ (ρ + a²)/(λ + a)² = ρ/(ρ + λ²). Since {Z < θ} ⊆
  {Y ≥ λ} and the two filters partition the index set,
  P(Z ≥ θ) = 1 − P(Z < θ) ≥ λ²/(ρ + λ²). The hypothesis Z ≥ 0 is
  not used; it is kept to match the ROADMAP statement.
-/
import Mathlib

/-- Lemma S2 (Cantelli, finite form): with weights `w` summing to 1,
    `Z` of mean 1 and second moment `1 + ρ`, the weighted tail
    `P(Z ≥ θ)` is at least `(1 - θ)² / (ρ + (1 - θ)²)`. -/
theorem cantelli_finset {ι : Type*} [Fintype ι] (w Z : ι → ℝ) (ρ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hZ : ∀ i, 0 ≤ Z i) (hE : ∑ i, w i * Z i = 1)
    (hE2 : ∑ i, w i * Z i ^ 2 = 1 + ρ) (hρ : 0 ≤ ρ) :
    ∀ θ : ℝ, θ ∈ Set.Ioo 0 1 →
      (1 - θ) ^ 2 / (ρ + (1 - θ) ^ 2)
        ≤ ∑ i ∈ Finset.univ.filter (fun i => θ ≤ Z i), w i := by
  intro θ hθ
  rw [Set.mem_Ioo] at hθ
  obtain ⟨hθ0, hθ1⟩ := hθ
  set λ : ℝ := 1 - θ with hλdef
  have hλ : 0 < λ := by
    rw [hλdef]
    linarith
  have hλ_ne : λ ≠ 0 := ne_of_gt hλ
  have hpos3 : 0 < ρ + λ ^ 2 := by
    have h : 0 < λ ^ 2 := pow_pos hλ 2
    linarith
  have hρλ_ne : ρ + λ ^ 2 ≠ 0 := ne_of_gt hpos3
  -- Moments of Y = 1 - Z.
  have hEY : ∑ i, w i * (1 - Z i) = 0 := by
    calc ∑ i, w i * (1 - Z i)
        = ∑ i, w i - ∑ i, w i * Z i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 1 - 1 := by rw [hw1, hE]
      _ = 0 := sub_self 1
  have hEY2 : ∑ i, w i * (1 - Z i) ^ 2 = ρ := by
    have h2 : ∑ i, 2 * (w i * Z i) = 2 := by
      calc ∑ i, 2 * (w i * Z i) = 2 * ∑ i, w i * Z i := by
            rw [Finset.mul_sum]
        _ = 2 * 1 := by rw [hE]
        _ = 2 := by norm_num
    calc ∑ i, w i * (1 - Z i) ^ 2
        = ∑ i, (w i - 2 * (w i * Z i) + w i * Z i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (∑ i, w i - ∑ i, 2 * (w i * Z i)) + ∑ i, w i * Z i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (1 - 2) + (1 + ρ) := by rw [hw1, h2, hE2]
      _ = ρ := by ring
  -- The shift a = ρ/λ.
  set a : ℝ := ρ / λ with ha_def
  have ha : 0 ≤ a := by
    rw [ha_def]
    exact div_nonneg hρ hλ.le
  have hla_pos : 0 < λ + ρ / λ :=
    add_pos_of_pos_of_nonneg hλ (div_nonneg hρ hλ.le)
  have hEYa : ∑ i, w i * (1 - Z i + a) ^ 2 = ρ + a ^ 2 := by
    have h2 : ∑ i, 2 * a * (w i * (1 - Z i)) = 0 := by
      calc ∑ i, 2 * a * (w i * (1 - Z i))
          = 2 * a * ∑ i, w i * (1 - Z i) := by rw [Finset.mul_sum]
        _ = 2 * a * 0 := by rw [hEY]
        _ = 0 := by ring
    have h3 : ∑ i, a ^ 2 * w i = a ^ 2 := by
      calc ∑ i, a ^ 2 * w i = a ^ 2 * ∑ i, w i := by rw [Finset.mul_sum]
        _ = a ^ 2 * 1 := by rw [hw1]
        _ = a ^ 2 := by ring
    calc ∑ i, w i * (1 - Z i + a) ^ 2
        = ∑ i, (w i * (1 - Z i) ^ 2 + 2 * a * (w i * (1 - Z i))
            + a ^ 2 * w i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (∑ i, w i * (1 - Z i) ^ 2
            + ∑ i, 2 * a * (w i * (1 - Z i))) + ∑ i, a ^ 2 * w i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (ρ + 0) + a ^ 2 := by rw [hEY2, h2, h3]
      _ = ρ + a ^ 2 := by ring
  -- Cantelli step: P(Y ≥ λ) ≤ (ρ + a²)/(λ + a)².
  have hpoint : ∀ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i),
      (λ + a) ^ 2 * w i ≤ w i * (1 - Z i + a) ^ 2 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 : λ + a ≤ 1 - Z i + a := by linarith
    have hλa : 0 ≤ λ + a := add_nonneg hλ.le ha
    have h3 : (λ + a) ^ 2 ≤ (1 - Z i + a) ^ 2 :=
      pow_le_pow_left₀ hλa h1 2
    calc (λ + a) ^ 2 * w i ≤ (1 - Z i + a) ^ 2 * w i :=
          mul_le_mul_of_nonneg_right h3 (hw i)
      _ = w i * (1 - Z i + a) ^ 2 := by ring
  have htail : (λ + a) ^ 2
      * ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i), w i
      ≤ ρ + a ^ 2 := by
    calc (λ + a) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i), w i
        = ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i), (λ + a) ^ 2 * w i := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i),
            w i * (1 - Z i + a) ^ 2 :=
          Finset.sum_le_sum hpoint
      _ ≤ ∑ i, w i * (1 - Z i + a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
      _ = ρ + a ^ 2 := hEYa
  have hP : ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i), w i
      ≤ ρ / (ρ + λ ^ 2) := by
    have hpos2 : 0 < (λ + a) ^ 2 :=
      pow_pos (add_pos_of_pos_of_nonneg hλ ha) 2
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i), w i
        ≤ (ρ + a ^ 2) / (λ + a) ^ 2 := by
      rw [le_div_iff₀ hpos2, mul_comm]
      exact htail
    have h2 : (ρ + a ^ 2) / (λ + a) ^ 2 = ρ / (ρ + λ ^ 2) := by
      rw [ha_def, div_eq_div_iff (pow_pos hla_pos 2) hpos3]
      field_simp [hλ_ne]
      ring
    rw [h2] at h1
    exact h1
  -- Complement: {Z < θ} ⊆ {Y ≥ λ}, and the two filters partition univ.
  have hsub : Finset.univ.filter (fun i => Z i < θ)
      ⊆ Finset.univ.filter (fun i => λ ≤ 1 - Z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hλdef]
    linarith
  have hC_le : ∑ i ∈ Finset.univ.filter (fun i => Z i < θ), w i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => λ ≤ 1 - Z i), w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
  have hle : ∑ i ∈ Finset.univ.filter (fun i => Z i < θ), w i
      ≤ ρ / (ρ + λ ^ 2) :=
    le_trans hC_le hP
  have hpart : (∑ i ∈ Finset.univ.filter (fun i => Z i < θ), w i)
      + (∑ i ∈ Finset.univ.filter (fun i => θ ≤ Z i), w i) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => Z i < θ) w
    rw [hw1] at h
    have hcong : Finset.univ.filter (fun i => ¬ Z i < θ)
        = Finset.univ.filter (fun i => θ ≤ Z i) := by
      apply Finset.filter_congr
      intro i _
      simp only [not_lt]
    rw [hcong] at h
    exact h
  -- Assembly: P(Z ≥ θ) = 1 - P(Z < θ) ≥ 1 - ρ/(ρ + λ²) = λ²/(ρ + λ²).
  have hfinal : λ ^ 2 / (ρ + λ ^ 2)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => θ ≤ Z i), w i := by
    have heq : λ ^ 2 / (ρ + λ ^ 2) = 1 - ρ / (ρ + λ ^ 2) := by
      have hsum : ρ / (ρ + λ ^ 2) + λ ^ 2 / (ρ + λ ^ 2) = 1 := by
        rw [← add_div, div_self hρλ_ne]
      linarith
    rw [heq]
    have hT : ∑ i ∈ Finset.univ.filter (fun i => θ ≤ Z i), w i
        = 1 - ∑ i ∈ Finset.univ.filter (fun i => Z i < θ), w i := by
      linarith [hpart]
    rw [hT]
    linarith [hle]
  exact hfinal
