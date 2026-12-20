import Mathlib.Tactic

/-!
# PrimalSpanOperatorFourierCore.lean

Algebraic cores for the operator-Fourier flip bound attack on masked
IP_b^n multi-round primal span lifting.

Scope: does NOT prove the flip bound. Formalizes:
1. alignment weight `k * (1/3)^k ≤ 1/3` for `k ≥ 1` (b = 2 fibre
   alignment: a Fourier mode of block-support `k` aligns with random
   `Y` with probability `(2^b - 1)^{-k} ≤ 3^{-k}`);
2. abstract transport bound from a coupling whose expected flip cost
   splits into mean-weight increase plus excess;
3. telescoping of potential increments: per-round transport bounded by
   `C * q_t + (P_{t+1} - P_t)` sums to `C * Q + P_T - P_0`.

Quantum states, affinity, Fourier distributions, mutual information and
the gadget are external hypotheses, not defined here.
-/

namespace Research.PrimalSpanOperatorFourierCore

/-- Alignment weight bound, b = 2: `k / 3^k ≤ 1 / 3` for `k ≥ 1`.
    A mode of block-support `k` contributes expected flips
    `k * (1/3)^k` under random fibre alignment. -/
theorem alignment_weight_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (1 / 3) ^ k ≤ 1 / 3 := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have ih' := ih hn1
      have hpow : (0 : ℝ) < (1 / 3) ^ n := by positivity
      have hstep : ((n : ℝ) + 1) * (1 / 3) ^ (n + 1)
          ≤ (n : ℝ) * (1 / 3) ^ n := by
        rw [pow_succ]
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith [hpow, hnR]
      push_cast
      linarith [ih', hstep]

/-- General alignment weight: if `0 ≤ ρ ≤ 1/3` then
    `k * ρ^k ≤ 1/3` for `k ≥ 1`.  Here `ρ = 1 / (2^b - 1)`, `b ≥ 2`. -/
theorem alignment_weight_le_general {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3)
    (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * ρ ^ k ≤ 1 / 3 := by
  have h1 : ρ ^ k ≤ (1 / 3) ^ k :=
    pow_le_pow_left₀ hρ0 hρ k
  have hkR : (0 : ℝ) ≤ k := by positivity
  calc (k : ℝ) * ρ ^ k ≤ (k : ℝ) * (1 / 3) ^ k :=
        mul_le_mul_of_nonneg_left h1 hkR
    _ ≤ 1 / 3 := alignment_weight_le k hk

/-- Abstract coupling bound: if transport `W` is at most expected flip
    cost `F`, and `F ≤ (mean' - mean) + excess` with `mean ≤ mean'`,
    then `W ≤ (mean' - mean) + excess`.  The mathematical content
    (existence of such a coupling with `excess = O(q + leakage)`) is
    the missing operator-Fourier lemma, external here. -/
theorem transport_le_mean_add_excess {W F mean mean' excess : ℝ}
    (hW : W ≤ F) (hF : F ≤ (mean' - mean) + excess) :
    W ≤ (mean' - mean) + excess :=
  le_trans hW hF

/-- Potential telescoping: if per-round transport `W t` satisfies
    `W t ≤ C * q t + (P (t+1) - P t)` for all `t < T`, then total
    transport is at most `C * (∑ q t) + P T - P 0`.  This is the
    cumulative/leakage-charged form: potential increments (e.g.
    coordinate-information potential) telescope instead of being
    charged per round. -/
theorem potential_telescoping_bound
    {W q P : ℕ → ℝ} {T : ℕ} {C : ℝ}
    (h : ∀ t ∈ Finset.range T, W t ≤ C * q t + (P (t + 1) - P t)) :
    ∑ t ∈ Finset.range T, W t ≤ C * (∑ t ∈ Finset.range T, q t) + P T - P 0 := by
  have hsum : ∑ t ∈ Finset.range T, W t
      ≤ ∑ t ∈ Finset.range T, (C * q t + (P (t + 1) - P t)) :=
    Finset.sum_le_sum h
  have htele : ∀ T : ℕ, ∑ t ∈ Finset.range T, (P (t + 1) - P t) = P T - P 0 := by
    intro T
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  specialize htele T
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele] at hsum
  linarith

/-- Positive-part potential increments are charged by total variation:
    if `P` is bounded above by `Pmax` and drops are charged to a
    discard budget `D t ≥ P t - P (t+1)` whenever the drop is positive
    (formalized as `P (t+1) - P t ≥ -D t`), then
    `∑ (P (t+1) - P t) ≤ Pmax - P 0` still holds by telescoping;
    discard accounting enters through the per-round hypothesis of
    `potential_telescoping_bound`, not here.  This wrapper records
    that a bounded potential cannot fund unbounded total transport. -/
theorem bounded_potential_total {P : ℕ → ℝ} {T : ℕ} {Pmax : ℝ}
    (hP : P T ≤ Pmax) :
    P T - P 0 ≤ Pmax - P 0 := by linarith

end Research.PrimalSpanOperatorFourierCore
