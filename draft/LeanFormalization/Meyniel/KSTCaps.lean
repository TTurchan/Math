import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Basic

/- Kővári–Sós–Turán caps (Meyniel programme, rank 62).
   Source: `meyniel/analysis-meyniel-polarity.md` §5.2 (and WS1 §1.4).
   Claim: no argument "G is K_{2,t}-free, so c ≥ δ/t" can ever produce a
   constant above 1/2, because √(t−1)/t ≤ 1/2 with equality only at t = 2.
   This caps the *certificate*, not c itself.
   Companion: the incidence graph of a partial linear space with minimum
   degree δ has n ≥ 2δ(δ−1)+2, so the certificate c ≥ δ certifies at most
   1/√2 asymptotically, attained by the projective plane.
   First missing lemma / framework: the Kővári–Sós–Turán bound itself
   (no K_{2,t}-free graph / extremal graph theory framework in Mathlib
   is assumed here); it is stated as an explicit hypothesis below.
   Status: Mathlib DRAFT — written, NOT compiled. Bug-fixing is step 2. -/

namespace Meyniel

open Real

/- Nat shadow of √(t−1)/t ≤ 1/2, namely 4(t−1) ≤ t² (equivalently
   4t ≤ t² + 4). Proved by induction on t; the step uses `omega` after
   rewriting (n+1)² = n² + 2n + 1, with the small cases n = 1 handled
   separately. -/
theorem kst_nat_shadow (t : ℕ) (ht : 1 ≤ t) : 4 * (t - 1) ≤ t * t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n; decide
    · have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
      have h1 : 4 * (n + 1 - 1) = 4 * n := by omega
      rw [h1, hsq]
      omega

/- The real inequality √(t−1)/t ≤ 1/2, with equality only at t = 2.
   This is the load-bearing real step behind the 1/2 cap; its proof is
   the Nat shadow above plus square-root monotonicity. -/
theorem kst_ratio_le_half (t : ℕ) (ht : 1 ≤ t) :
    Real.sqrt (t - 1) / t ≤ 1 / 2 ∧
    (Real.sqrt (t - 1) / t = 1 / 2 ↔ t = 2) := by
  -- Step-3 proof: from the Nat shadow `4(t−1) ≤ t²`. The inequality
  -- is `√(t−1) ≤ t/2` squared; the equality case is `(t−2)² = 0`.
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have hshadow : 4 * ((t:ℝ) - 1) ≤ (t:ℝ) * (t:ℝ) := by
    have h := kst_nat_shadow t ht
    exact_mod_cast h
  have hle : Real.sqrt ((t:ℝ) - 1) ≤ (t:ℝ) / 2 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ (t:ℝ) / 2 by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [hshadow]
  constructor
  · rw [div_le_iff₀ ht0]
    linarith [hle]
  · constructor
    · intro h
      have h2 : 2 * Real.sqrt ((t:ℝ) - 1) = (t:ℝ) := by
        rw [div_eq_iff ht0.ne'] at h
        linarith
      have hsq : (2 * Real.sqrt ((t:ℝ) - 1)) ^ 2 = (t:ℝ) ^ 2 := by rw [h2]
      rw [mul_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ (t:ℝ) - 1)] at hsq
      have hfac : ((t:ℝ) - 2) ^ 2 = 0 := by nlinarith [hsq]
      have h0 : (t:ℝ) - 2 = 0 :=
        (pow_eq_zero_iff (show (2:ℕ) ≠ 0 by norm_num)).mp hfac
      have ht2 : (t:ℝ) = 2 := by linarith
      exact_mod_cast ht2
    · intro h
      subst h
      norm_num [Real.sqrt_one]

/- Kővári–Sós–Turán as an explicit hypothesis: a K_{2,t}-free graph on n
   vertices has minimum degree δ ≤ √(t−1)·√n. The certificate
   c ≥ δ/t then certifies at most (1/2)·√n. -/
theorem kst_certificate_cap (t : ℕ) (ht : 2 ≤ t) (δ n c : ℝ)
    (hδ : 0 ≤ δ) (hn : 0 < n)
    (hKST : δ ≤ Real.sqrt (t - 1) * Real.sqrt n)
    (hcert : δ / t ≤ c) :
    δ / t ≤ (1 / 2) * Real.sqrt n := by
  -- Step-3 proof: divide `hKST` by `t` and use `kst_ratio_le_half`:
  -- `δ/t ≤ (√(t−1)·√n)/t = (√(t−1)/t)·√n ≤ (1/2)·√n`.
  have ht1 : 1 ≤ t := by omega
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hratio := (kst_ratio_le_half t ht1).1
  have hsqrt_n : (0:ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg n
  calc δ / t ≤ (Real.sqrt (t - 1) * Real.sqrt n) / t := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hKST
          (inv_nonneg.mpr (Nat.cast_nonneg t))
    _ = (Real.sqrt (t - 1) / t) * Real.sqrt n := by ring
    _ ≤ (1 / 2) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hratio hsqrt_n

/- Companion: partial linear space incidence graph. With minimum degree δ
   and n ≥ 2δ(δ−1)+2, the certificate c ≥ δ gives δ/√n ≤
   δ/√(2δ(δ−1)+2) (finite form). -/
theorem companion_finite (δ n : ℝ) (hδ : 0 < δ)
    (hn : 2 * δ * (δ - 1) + 2 ≤ n) :
    δ / Real.sqrt n ≤ δ / Real.sqrt (2 * δ * (δ - 1) + 2) := by
  -- Step-3 proof: `√` is monotone and the denominator is positive,
  -- so dividing `δ` by the larger denominator gives the smaller value.
  have hpos : (0:ℝ) < 2 * δ * (δ - 1) + 2 := by
    nlinarith [hδ, sq_nonneg (δ - 1)]
  have hle : Real.sqrt (2 * δ * (δ - 1) + 2) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt hn
  exact div_le_div_of_nonneg_left (le_of_lt hδ) (Real.sqrt_pos.mpr hpos) hle

/- Companion, asymptotic form: δ/√(2δ(δ−1)+2) → 1/√2 as δ → ∞, so the
   certificate c ≥ δ certifies at most 1/√2 asymptotically. Attained by
   the projective plane (its incidence graph has n = δ²+δ+1 with
   δ = q+1, so δ/√n → 1). -/
theorem companion_asymptotic :
    Filter.Tendsto (fun δ : ℝ => δ / Real.sqrt (2 * δ * (δ - 1) + 2))
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
  -- Step-3 proof: for `δ ≥ 1`, `δ/√(2δ(δ−1)+2) = 1/√(2 − 2/δ + 2/δ²)`
  -- (factor `δ²` out of the square root), and the inside tends to `2`.
  have h1 : Filter.Tendsto (fun δ : ℝ => (2:ℝ) / δ) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (2:ℝ))).mul tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using h
  have h2 : Filter.Tendsto (fun δ : ℝ => (2:ℝ) / δ ^ 2) Filter.atTop (nhds 0) := by
    have h := h1.mul tendsto_inv_atTop_zero
    have heq : (fun δ : ℝ => (2:ℝ) / δ ^ 2) = fun δ => (2 / δ) * δ⁻¹ := by
      funext δ
      rw [div_eq_mul_inv, pow_two, mul_inv]
      ring
    rw [heq]
    simpa using h
  have hinner : Filter.Tendsto (fun δ : ℝ => 2 - 2 / δ + 2 / δ ^ 2)
      Filter.atTop (nhds 2) := by
    have h := ((tendsto_const_nhds (x := (2:ℝ))).sub h1).add h2
    simpa using h
  have hsqrt : Filter.Tendsto
      (fun δ : ℝ => Real.sqrt (2 - 2 / δ + 2 / δ ^ 2))
      Filter.atTop (nhds (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto 2).comp hinner
  have hfinal := hsqrt.inv₀
    ((Real.sqrt_ne_zero').mpr (by norm_num : (0:ℝ) < 2))
  have heq : (fun δ : ℝ => δ / Real.sqrt (2 * δ * (δ - 1) + 2))
      =ᶠ[Filter.atTop]
        (fun δ : ℝ => 1 / Real.sqrt (2 - 2 / δ + 2 / δ ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with δ hδ
    have hδ0 : (0:ℝ) < δ := by linarith
    have hδne : δ ≠ 0 := ne_of_gt hδ0
    have hfactor : 2 * δ * (δ - 1) + 2
        = δ ^ 2 * (2 - 2 / δ + 2 / δ ^ 2) := by
      field_simp
    have hspos : (0:ℝ) < 2 - 2 / δ + 2 / δ ^ 2 := by
      have h2δ : (2:ℝ) / δ ≤ 2 := by
        rw [div_le_iff₀ hδ0]
        nlinarith [hδ]
      have h2δ2 : (0:ℝ) < 2 / δ ^ 2 := div_pos (by norm_num) (pow_pos hδ0 2)
      linarith
    rw [hfactor, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ0)]
    rw [div_eq_div_iff (mul_ne_zero hδne (Real.sqrt_pos.mpr hspos).ne')
      (Real.sqrt_pos.mpr hspos).ne']
    ring
  refine (Filter.Tendsto.congr' heq.symm) ?_
  simpa [one_div] using hfinal

end Meyniel
