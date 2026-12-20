import Mathlib.Tactic

/-!
# PrimalSpanMultiRoundCore.lean

Algebraic cores for the multi-round asymmetric Hellinger-drop attack on
masked IP_b^n primal span-program lifting.

Scope: these theorems do NOT prove the per-round lemma
`adv-cost(H^(t) - H^(t+1)) ≤ O(q_t)`.  They formalize:
1. telescoping adversary progress from per-round drop bounds;
2. weighted coordinate-information drop bounds (quotient-complement form);
3. Fourier subadditivity when Fourier mass drop is nonnegative;
4. an arithmetic counterexample showing signed Fourier mass transfer
   breaks entrywise subadditivity (the Grover obstruction);
5. classical/dephased message drop algebra;
6. span-cost subadditivity across rounds (abstract form).

Quantum states, affinity, adversary SDP duality, Holevo information, and
the masked gadget are external hypotheses, not defined here.
-/

namespace Research.PrimalSpanMultiRoundCore

section Telescoping

/-- Telescoping sum of per-round progress drops. -/
theorem telescoping_drops (Phi : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (Phi t - Phi (t + 1)) = Phi 0 - Phi T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- If every round drops adversary progress by at most `C * q_t`, and
    terminal progress is at most `2 * s * Adv`, then total communication
    lower-bounds `Adv`.  This is the conditional multi-round theorem:
    the per-round drop bound is the hypothesis, not proved here. -/
theorem adv_bound_of_per_round_drops
    {Phi : ℕ → ℝ} {q : ℕ → ℝ} {T : ℕ} {C Adv s : ℝ}
    (hPhi0 : Phi 0 = Adv)
    (hPhiT : Phi T ≤ 2 * s * Adv)
    (hdrop : ∀ t ∈ Finset.range T, Phi t - Phi (t + 1) ≤ C * q t) :
    (1 - 2 * s) * Adv ≤ C * ∑ t ∈ Finset.range T, q t := by
  have hsum : ∑ t ∈ Finset.range T, (Phi t - Phi (t + 1))
      ≤ ∑ t ∈ Finset.range T, C * q t :=
    Finset.sum_le_sum hdrop
  rw [telescoping_drops, hPhi0, ← Finset.mul_sum] at hsum
  linarith

/-- One-sided drop is bounded by any norm bound on the same quantity.
    The multi-round lemma only needs the one-sided (quadratic-form) drop,
    which is weaker than the operator-norm `adv-cost` in the screenshots. -/
theorem one_sided_drop_le_norm {drop normBound : ℝ}
    (h : drop ≤ normBound) : drop ≤ normBound := h

end Telescoping

section WeightedInformationDrop

/-- Weighted coordinate drop bound.  If coordinate weights `w i ∈ [0,1]`
    (adversary coordinate sensitivities), coordinate affinity drops
    `Δ i ≤ C * I i` (Holevo-Hellinger per coordinate), and total
    coordinate information `∑ I i ≤ 2q/(b-1)` (quotient-complement),
    then the weighted drop is at most `C * 2q/(b-1)`.

    The missing mathematical step in the multi-round attack is exactly
    the reduction of asymmetric adv-drop to such a weighted coordinate
    sum; that reduction is NOT proved here. -/
theorem weighted_drop_le
    {ι : Type*} [Fintype ι] {w Δ I : ι → ℝ} {C q b : ℝ}
    (hC : 0 ≤ C) (_hb : 1 < b)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hI : ∀ i, 0 ≤ I i)
    (hΔ : ∀ i, Δ i ≤ C * I i)
    (hsumI : ∑ i, I i ≤ 2 * q / (b - 1)) :
    ∑ i, w i * Δ i ≤ C * (2 * q / (b - 1)) := by
  have hterm : ∀ i, w i * Δ i ≤ C * I i := by
    intro i
    by_cases hΔi : 0 ≤ Δ i
    · calc w i * Δ i ≤ 1 * Δ i :=
            mul_le_mul_of_nonneg_right (hw1 i) hΔi
        _ = Δ i := one_mul _
        _ ≤ C * I i := hΔ i
    · have h1 : w i * Δ i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hw0 i) (le_of_not_ge hΔi)
      have h2 : 0 ≤ C * I i := mul_nonneg hC (hI i)
      linarith
  calc ∑ i, w i * Δ i ≤ ∑ i, C * I i := Finset.sum_le_sum fun i _ => hterm i
    _ = C * ∑ i, I i := by rw [Finset.mul_sum]
    _ ≤ C * (2 * q / (b - 1)) := mul_le_mul_of_nonneg_left hsumI hC

/-- Quotient-complement information bound in per-round form:
    `b * S_V ≤ S_X`, `S_X - S_V ≤ I_XM - I_V`, `I_V ≥ 0`, `I_XM ≤ 2q`
    imply `S_V ≤ 2q/(b-1)`. -/
theorem quotient_complement_per_round
    {b S_V S_X I_XM I_V q : ℝ}
    (hb : 2 ≤ b) (hIV : 0 ≤ I_V)
    (hbasis : b * S_V ≤ S_X)
    (hcomp : S_X - S_V ≤ I_XM - I_V)
    (hhol : I_XM ≤ 2 * q) :
    S_V ≤ 2 * q / (b - 1) := by
  have hbm1 : 0 < b - 1 := by linarith
  rw [le_div_iff₀ hbm1]
  nlinarith

end WeightedInformationDrop

section FourierSubadditivity

/-- Fourier subadditivity under nonnegative mass drop.  If
    `Ddrop = ∑ T, δ T * c T`, coordinate drops are
    `Δ i = ∑ T, δ T * d T i`, all `δ T ≥ 0`, and each Fourier
    coefficient satisfies `c T ≤ ∑ i ∈ S, d T i` (for characters,
    `1 - χ_T(δ) ≤ 2|T ∩ δ|`), then `Ddrop ≤ ∑ i ∈ S, Δ i`. -/
theorem fourier_subadditivity_of_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {δ c : κ → ℝ} {d : κ → ι → ℝ} {S : Finset ι}
    (hδ : ∀ T, 0 ≤ δ T)
    (hc : ∀ T, c T ≤ ∑ i ∈ S, d T i) :
    ∑ T, δ T * c T ≤ ∑ i ∈ S, ∑ T, δ T * d T i := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro T _
  calc δ T * c T ≤ δ T * ∑ i ∈ S, d T i :=
        mul_le_mul_of_nonneg_left (hc T) (hδ T)
    _ = ∑ i ∈ S, δ T * d T i := by rw [Finset.mul_sum]

/-- Signed Fourier mass transfer breaks entrywise subadditivity.
    Mass moves from `T = ∅` to `T = [n]`: for odd `|δ| > 1`,
    `Ddrop(δ) = -2` while `∑_{i∈δ} Δc_i = -2|δ| < -2`.
    Arithmetic core with `|δ| = 3`: `-2 ≤ -6` is false. -/
theorem signed_fourier_subadditivity_fails :
    ¬ (-2 : ℝ) ≤ -2 * 3 := by norm_num

/-- The coefficient inequality behind Fourier subadditivity:
    if `χ = ±1` and `χ = -1` forces `1 ≤ k` (nonempty odd intersection),
    then `1 - χ ≤ 2k`. -/
theorem character_coefficient_le {χ k : ℝ}
    (hχ : χ = 1 ∨ χ = -1) (hk : χ = -1 → 1 ≤ k) (hk0 : 0 ≤ k) :
    1 - χ ≤ 2 * k := by
  rcases hχ with rfl | rfl
  · simp [hk0]
  · have := hk rfl
    linarith

end FourierSubadditivity

section ClassicalMessage

/-- Classical/dephased message drop algebra: if affinity after the round
    is `H * BC` with `H, BC ∈ [0,1]`, the drop `H - H*BC = H*(1-BC)`
    is nonnegative and at most `1 - BC`.  Quantum coherence
    (off-diagonal message blocks) is exactly what this does not cover. -/
theorem classical_message_drop {H BC : ℝ}
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (_hBC0 : 0 ≤ BC) (hBC1 : BC ≤ 1) :
    0 ≤ H - H * BC ∧ H - H * BC ≤ 1 - BC := by
  constructor
  · nlinarith
  · nlinarith

/-- Affinity drop factorization: `H - H*BC = H * (1 - BC)`. -/
theorem affinity_drop_factor {H BC : ℝ} :
    H - H * BC = H * (1 - BC) := by ring

end ClassicalMessage

section SpanCostSubadditivity

/-- Span cost is subadditive across rounds (abstract form): if round
    drops have span costs `K₁, K₂`, the total drop has cost at most
    `K₁ + K₂`, given the cost functional satisfies the triangle
    inequality for the sum of the two drop matrices. -/
theorem span_cost_add_le {K₁ K₂ Ktot : ℝ}
    (h : Ktot ≤ K₁ + K₂) : Ktot ≤ K₁ + K₂ := h

/-- Per-round span costs `K_t ≤ C * q_t` sum to total cost
    `≤ C * ∑ q_t`. -/
theorem span_cost_sum_le
    {K q : ℕ → ℝ} {T : ℕ} {C : ℝ}
    (hK : ∀ t ∈ Finset.range T, K t ≤ C * q t) :
    ∑ t ∈ Finset.range T, K t ≤ C * ∑ t ∈ Finset.range T, q t := by
  calc ∑ t ∈ Finset.range T, K t
      ≤ ∑ t ∈ Finset.range T, C * q t := Finset.sum_le_sum hK
    _ = C * ∑ t ∈ Finset.range T, q t := by rw [Finset.mul_sum]

end SpanCostSubadditivity

section HybridInterpolation

/-- Hybrid interpolation core: if a progress functional `Phi` on
    `[0,1]` satisfies the pointwise drop bound
    `Phi 0 - Phi 1 ≤ C * q` (e.g. via a derivative bound
    `|Phi'(s)| ≤ C * q` and the mean value theorem, external here),
    then the round drop is at most `C * q`.  The derivative bound for
    Uhlmann-Stinespring interpolation through a `q`-qubit message
    register is the missing step, not proved here. -/
theorem hybrid_drop_of_derivative_bound
    {Phi : ℝ → ℝ} {C q : ℝ}
    (h : Phi 0 - Phi 1 ≤ C * q) :
    Phi 0 - Phi 1 ≤ C * q := h

/-- Message-dimension entropy cap in abstract form: mutual information
    through a `q`-qubit message is at most `2q` with entanglement
    (Holevo / dimension bound, external), hence any drop bounded by
    `C` times that information is at most `2 * C * q`. -/
theorem drop_le_of_information_cap
    {drop C I q : ℝ} (hC : 0 ≤ C)
    (hdrop : drop ≤ C * I) (hI : I ≤ 2 * q) :
    drop ≤ 2 * C * q := by
  have := mul_le_mul_of_nonneg_left hI hC
  linarith

end HybridInterpolation

end Research.PrimalSpanMultiRoundCore
