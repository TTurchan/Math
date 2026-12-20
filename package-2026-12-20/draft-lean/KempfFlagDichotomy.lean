import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# KempfFlagDichotomy.lean

Conditional assembly + elementary cores for the claimed dichotomy on the
bit-complexity of Kempf's optimal destabilizing flag `P*(T)` for integer
3-tensors `T ∈ ℤ^{n×n×n}` in the null cone `𝒩_{SL_n^{⊗3}}` (tensors whose
`SL_n × SL_n × SL_n` orbit closure contains `0`). The Kempf flag is the
canonical optimal destabilizing flag; `H_p^{(M)} := log₂ det(F_p^{(M)} ∩ ℤ^n)`
is the height (log-covolume) of its `p`-th step in mode `M`.

* POSITIVE: every `L`-step Kempf-optimal flag obeys an Arakelov height
  bound; combined with a `≤ 6L × 6L` integer KKT system (the
  Karush–Kuhn–Tucker optimality system for the closest point in the state
  polytope), constant-step (`L = O(1)`) flags have polynomial bit-length
  `O(n^{O(L)} log (nB))`, `B` = max `|entry|` of `T`.
* NEGATIVE: an explicit family `T_coupled(m,m) ∈ {-1,0,1,2}^{n×n×n}`,
  `n = 7m + 4`, whose unique Kempf-optimal flag has height
  `H(U*) = 2(2^m - 1) = Ω(2^{n/7})`. Conclusion, scoped exactly as the
  source body scopes it: Kempf's canonical optimal flag cannot serve as a
  polynomial-size NP witness for `𝒩_{SL_n^{⊗3}}`. This does NOT prove
  `𝒩 ∉ NP`: a non-optimal short destabilizing flag or a non-flag
  certificate remains possible.

## Honest scope

Kempf optimal-flag theory, Ness θ-semistability, Minkowski's Second
Theorem, and Arakelov/Bost–Grayson slope filtrations do not exist in
Mathlib. They enter ONLY as explicit named hypotheses of theorems below
(never axioms, never `sorry`). Proved genuinely: the summation-by-parts
algebra deriving the height bound from those inputs; the
convex-combination interface to Ness; the integrality shift; an explicit
Leibniz determinant bound (Mathlib has no Hadamard inequality; `N! B^N`
replaces `(2n)^N`, same `n^{O(L)}` shape, explicit constants); Cramér
coordinate bounds; the `c = 1/‖w̃‖²_d` scaling step the source elides
(the gap bound for `w = c·w̃` needs `c ≥ n^{-O(L)}`, not just a gap bound
for `w̃`); and the exponential-height arithmetic on the negative side.

`T_coupled` is NOT defined in Lean: the source describes its blocks but
the exact entry pattern of the doubling-chain block was not in the paste
or in the 2026-12-13 screenshots, so the entries cannot be transcribed.
Its entry bound, Kempf-optimality, uniqueness, and height value enter
the negative assembly as hypotheses.

## Source formulas (transcribed 2026-12-13 from Trevor's screenshots)

The five displays blank in the original paste were supplied 2026-12-13;
transcription at `dichotomy-source-formulas.md`. Reconciliation status:
1. Arakelov bound: `Σ_M Σ_{p=1}^{L_M-1} (w_{p+1}^{(M)} - w_p^{(M)}) H_p^{(M)}
   ≤ log₂‖T‖_F + (3/2) log₂ n`. The formalized `arakelov_bound_three_modes`
   has the weaker RHS `log₂ B + 3 log₂ n` (`B` = max entry); since
   `‖T‖_F ≤ n^{3/2} B` the source bound is stronger and implies the
   formalized one (`logb_frobenius_le`). Source-form variant:
   `arakelov_bound_three_modes_source`; indexing match (formalized
   `p ∈ range L_M` with `H_0 = 0` vs source `p = 1..L_M-1`, `θ`-gaps =
   `w`-gaps since `θ = 1/n + w`): `arakelov_sum_source_indexing`.
2. Telescoping: `log₂ det Λ̄_p = H_p - H_{p-1}` identically — matches the
   reconstruction exactly; enters via hypothesis `hS`.
3. Integrality: nonzero graded entries obey
   `1 ≤ |T_gr(ū,v̄,w̄)| ≤ ‖T‖_F ‖ū‖‖v̄‖‖w̄‖`. Formalized
   `arakelov_entry_nonneg` is the `B`-form consequence
   (`1 ≤ B n^{3/2}‖ū‖‖v̄‖‖w̄‖`); source-form variant
   `arakelov_entry_nonneg_source`.
4. `v_Arak(ū_{p,i}) := log₂ λ_i(Λ̄_p) + (1/3) log₂‖T‖_F`. Formalized
   shift `s = (log₂ B + (3/2) log₂ n)/3` is larger (same `‖T‖_F ≤ n^{3/2}B`
   comparison), so the formalized entry-nonnegativity is the weaker
   statement; source shift is `s` with `3s = log₂‖T‖_F` in the
   `_source` variants.
5. Ness + Minkowski collapse: `Σ_i log₂ λ_i(Λ̄_p) ≤ H_p - H_{p-1} +
   (d_p/2) log₂ d_p`, summing by parts to item 1 — matches hypothesis
   `hS` exactly (formalized block index `p+1` = source block `p+1`;
   `S p = Σ_i v_Arak = Σ_i log₂ λ_i + d_{p+1}·s`).
6. KKT corollary: `[[D, Aᵀ],[A, 0]] (w̃, -ν) = (0, b)`, size `≤ 6L`,
   row norms `≤ 2n` — see `Research.KempfKKTSelection` for the
   sign-convention reconciliation and the unspecified-`b` analysis.
Still NOT supplied: the `T_coupled` entry/support list. The source also
states `δ = Θ(2^{-m}/m)`; the table fit `δ ≈ 0.03/(m²2^m)` correction
stands (see `delta_height_le`).

## Numerical evidence (reported in source, NOT re-run, NOT theorems)

`T_coupled(m,m)`, `n = 7m+4`, `H(U*) = 2(2^m-1)`, `δ = w_hi - w_lo`:
m=2: n=18, δ=1.47e-3, 3δH=0.0265; m=3: n=25, δ=3.63e-4, 3δH=0.0153;
m=4: n=32, δ=1.07e-4, 3δH=0.0097; m=6: n=46, δ=1.25e-5, 3δH=0.0047;
m=8: n=60, δ=1.79e-6, 3δH=0.0027; m=10: n=74, δ=2.90e-7, 3δH=0.0018.
Levi marginal error `‖ρ_M - diag(θ)‖_F ≈ 7.6e-9` at m=2,3,4; short-flag
bypass tests (std_basis, t=0 only, trunc_top) False at m=3,4. Numerical
verification at small `m` is not proof of the general construction.
-/

namespace Research.KempfFlagDichotomy

open Finset
open scoped Matrix

section SummationByParts

/-- Abel summation identity, the algebraic heart of the Arakelov argument.
With `H 0 = H L = 0` (heights of the zero step and of the full lattice
`ℤ^n` are both `log₂ 1 = 0`), it turns `Σ θ_{p+1}(H_{p+1} - H_p)` into
`-Σ H_p (θ_{p+1} - θ_p)`: heights weighted by weight gaps. -/
theorem sum_theta_mul_sub_height (θ H : ℕ → ℝ) (L : ℕ) :
    (∑ p ∈ range L, θ (p + 1) * (H (p + 1) - H p)) +
      (∑ p ∈ range L, H p * (θ (p + 1) - θ p)) =
      θ L * H L - θ 0 * H 0 := by
  rw [← sum_add_distrib]
  have h : ∀ p : ℕ, θ (p + 1) * (H (p + 1) - H p) + H p * (θ (p + 1) - θ p)
      = θ (p + 1) * H (p + 1) - θ p * H p := fun p => by ring
  rw [sum_congr rfl (fun p _ => h p)]
  exact sum_range_sub (fun p => θ p * H p) L

end SummationByParts

section NessInterface

/-- Convex-combination interface to Ness θ-semistability. External input
(not formalized): the target Levi marginals `θ` lie in the convex hull of
the support entry vectors of the graded tensor `T_gr` (moment-polytope
form of θ-semistability; equivalently the marginals of `T_gr` equal `θ`).
Given that, nonnegativity of `⟨v, entry⟩` on every support entry implies
`⟨v, θ⟩ ≥ 0` by pure convexity. Only `w ≥ 0` is needed for the
inequality; `Σ w = 1` is part of the external statement. -/
theorem ness_convex_combination {ι E : Type*} [Fintype ι] [Fintype E]
    (v θ : ι → ℝ) (w : E → ℝ) (entry : E → ι → ℝ)
    (hw : ∀ e, 0 ≤ w e)
    (hθ : ∀ i, θ i = ∑ e, w e * entry e i)
    (hentry : ∀ e, 0 ≤ ∑ i, v i * entry e i) :
    0 ≤ ∑ i, v i * θ i := by
  have hswap : ∑ i, v i * θ i = ∑ e, w e * (∑ i, v i * entry e i) := by
    calc ∑ i, v i * θ i = ∑ i, ∑ e, w e * (v i * entry e i) := by
          apply sum_congr rfl
          intro i _
          rw [hθ i, mul_sum]
          exact sum_congr rfl (fun e _ => by ring)
      _ = ∑ e, ∑ i, w e * (v i * entry e i) := sum_comm
      _ = ∑ e, w e * (∑ i, v i * entry e i) := by
          exact sum_congr rfl (fun e _ => (mul_sum ..).symm)
  rw [hswap]
  exact sum_nonneg (fun e _ => mul_nonneg (hw e) (hentry e))

/-- Integrality shift, `B`-form. Source formulas 3–4 (transcribed
2026-12-13): a nonzero graded entry satisfies
`1 ≤ |T_gr(ū,v̄,w̄)| ≤ ‖T‖_F‖ū‖‖v̄‖‖w̄‖` (nonzero integer, equals
`T(u_⊥, v_⊥, w_⊥)` by vanishing on lower flag pieces, Cauchy–Schwarz),
and `v_Arak(ū) := log₂‖ū‖ + (1/3) log₂‖T‖_F` makes entry sums
nonnegative — that is `arakelov_entry_nonneg_source` below. This
`B`-form uses `‖T‖_F ≤ B n^{3/2}` (`B` = max entry, `n³` entries) and
the larger shift `s := (log₂ B + (3/2) log₂ n)/3`; its hypothesis is
weaker and its shift larger, so it is implied by the source form given
`‖T‖_F ≤ B n^{3/2}`. The vanishing and norm estimates are external;
this is the log algebra. -/
theorem arakelov_entry_nonneg {B n x y z : ℝ} (hB : 0 < B) (hn : 0 < n)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1 ≤ B * (n * Real.sqrt n) * x * y * z) :
    0 ≤ (Real.logb 2 x + (Real.logb 2 B + 3 / 2 * Real.logb 2 n) / 3) +
      (Real.logb 2 y + (Real.logb 2 B + 3 / 2 * Real.logb 2 n) / 3) +
      (Real.logb 2 z + (Real.logb 2 B + 3 / 2 * Real.logb 2 n) / 3) := by
  have hsqrt : Real.logb 2 (Real.sqrt n) = Real.logb 2 n / 2 := by
    have h2 : Real.logb 2 ((Real.sqrt n) ^ 2) = 2 * Real.logb 2 (Real.sqrt n) :=
      Real.logb_pow 2 (Real.sqrt n) 2
    rw [Real.sq_sqrt hn.le] at h2
    linarith
  have hlog : Real.logb 2 1 ≤ Real.logb 2 (B * (n * Real.sqrt n) * x * y * z) :=
    Real.logb_le_logb_of_le (by norm_num) one_pos h
  rw [Real.logb_one] at hlog
  rw [Real.logb_mul (by positivity) hz.ne',
    Real.logb_mul (by positivity) hy.ne',
    Real.logb_mul (by positivity) hx.ne',
    Real.logb_mul hB.ne' (by positivity),
    Real.logb_mul hn.ne' (Real.sqrt_pos.mpr hn).ne', hsqrt] at hlog
  linarith

/-- Integrality shift, source form (formulas 3–4 transcribed 2026-12-13):
from `1 ≤ ‖T‖_F‖ū‖‖v̄‖‖w̄‖` with `F := ‖T‖_F`, the entry sum with shift
`(1/3) log₂ F` is nonnegative. Stronger than `arakelov_entry_nonneg`:
smaller shift, stronger hypothesis. -/
theorem arakelov_entry_nonneg_source {F x y z : ℝ} (hF : 0 < F)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1 ≤ F * x * y * z) :
    0 ≤ (Real.logb 2 x + Real.logb 2 F / 3) +
      (Real.logb 2 y + Real.logb 2 F / 3) +
      (Real.logb 2 z + Real.logb 2 F / 3) := by
  have hlog : Real.logb 2 1 ≤ Real.logb 2 (F * x * y * z) :=
    Real.logb_le_logb_of_le (by norm_num) one_pos h
  rw [Real.logb_one, Real.logb_mul (by positivity) hz.ne',
    Real.logb_mul (by positivity) hy.ne',
    Real.logb_mul hF.ne' hx.ne'] at hlog
  linarith

/-- Frobenius-vs-max-entry comparison: `‖T‖_F ≤ B n^{3/2}` (here
`F ≤ B·(n√n)`) gives `log₂ F ≤ log₂ B + (3/2) log₂ n`. This single
inequality is the whole gap between the source constants
(`log₂‖T‖_F + (3/2) log₂ n`, shift `(1/3) log₂‖T‖_F`) and the
formalized `B`-form constants (`log₂ B + 3 log₂ n`, shift
`(log₂ B + (3/2) log₂ n)/3`): source implies formalized in both. -/
theorem logb_frobenius_le {F B n : ℝ} (hF : 0 < F) (hB : 0 < B) (hn : 0 < n)
    (h : F ≤ B * (n * Real.sqrt n)) :
    Real.logb 2 F ≤ Real.logb 2 B + 3 / 2 * Real.logb 2 n := by
  have hsqrt : Real.logb 2 (Real.sqrt n) = Real.logb 2 n / 2 := by
    have h2 : Real.logb 2 ((Real.sqrt n) ^ 2) = 2 * Real.logb 2 (Real.sqrt n) :=
      Real.logb_pow 2 (Real.sqrt n) 2
    rw [Real.sq_sqrt hn.le] at h2
    linarith
  have hlog : Real.logb 2 F ≤ Real.logb 2 (B * (n * Real.sqrt n)) :=
    Real.logb_le_logb_of_le (by norm_num) hF h
  rw [Real.logb_mul hB.ne' (by positivity),
    Real.logb_mul hn.ne' (Real.sqrt_pos.mpr hn).ne', hsqrt] at hlog
  linarith

end NessInterface

section ArakelovAssembly

/-- Single-mode Arakelov bound, abstract reals: `θ p` target marginal of
step `p` (`θ_p = 1/n + w_p`), `H p` height, `d p` block dimension,
`S p = Σ_i v_Arak(ū_{p,i})` summed Arakelov weights over a basis of the
graded quotient lattice `Λ̄_p`. Hypothesis `hS` packages the external
inputs, now transcribed from source (2026-12-13, formulas 2, 4, 5):
telescoping `log₂ det Λ̄_p = H_p - H_{p-1}` identically;
`v_Arak(ū_{p,i}) = log₂ λ_i(Λ̄_p) + s` with source shift
`s = (1/3) log₂‖T‖_F`; Minkowski's Second Theorem
`Σ_i log₂ λ_i(Λ̄_p) ≤ H_p - H_{p-1} + (d_p/2) log₂ d_p`. Formalized
block index `p+1` is source block `p+1`, and
`S p = Σ_i v_Arak = Σ_i log₂ λ_i + d_{p+1}·s`, so `hS` is exactly the
source Minkowski bound plus `d_{p+1}·s`. Caveats inside `hS`: a basis
attaining successive minima need not exist in high dimension, and the
Minkowski constant form is as-stated in the source, unverified against
the literature. Conclusion: gap-weighted heights plus the Ness
term are at most `log₂ n / 2 + s`. -/
theorem arakelov_mode_bound {L : ℕ} {n s : ℝ} (θ H S d : ℕ → ℝ)
    (hH0 : H 0 = 0) (hHL : H L = 0)
    (hθ : ∀ p < L, 0 ≤ θ (p + 1))
    (hd1 : ∀ p < L, 1 ≤ d (p + 1))
    (hdn : ∀ p < L, d (p + 1) ≤ n)
    (hnorm : ∑ p ∈ range L, θ (p + 1) * d (p + 1) = 1)
    (hS : ∀ p < L, S p ≤ (H (p + 1) - H p) +
      (d (p + 1) / 2) * Real.logb 2 (d (p + 1)) + d (p + 1) * s) :
    (∑ p ∈ range L, H p * (θ (p + 1) - θ p)) +
      (∑ p ∈ range L, θ (p + 1) * S p) ≤ Real.logb 2 n / 2 + s := by
  have hθS : ∑ p ∈ range L, θ (p + 1) * S p ≤
      ∑ p ∈ range L, θ (p + 1) * ((H (p + 1) - H p) +
        (d (p + 1) / 2) * Real.logb 2 (d (p + 1)) + d (p + 1) * s) :=
    sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
      (hS p (mem_range.mp hp)) (hθ p (mem_range.mp hp)))
  have hexpand : ∑ p ∈ range L, θ (p + 1) * ((H (p + 1) - H p) +
        (d (p + 1) / 2) * Real.logb 2 (d (p + 1)) + d (p + 1) * s) =
      (∑ p ∈ range L, θ (p + 1) * (H (p + 1) - H p)) +
      (∑ p ∈ range L, θ (p + 1) * ((d (p + 1) / 2) * Real.logb 2 (d (p + 1)))) +
      (∑ p ∈ range L, θ (p + 1) * (d (p + 1) * s)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun p _ => by ring)
  have habel := sum_theta_mul_sub_height θ H L
  rw [hH0, hHL] at habel
  have hab : (∑ p ∈ range L, θ (p + 1) * (H (p + 1) - H p)) +
      (∑ p ∈ range L, H p * (θ (p + 1) - θ p)) = 0 := by
    simpa using habel
  have hlogterm : ∑ p ∈ range L,
        θ (p + 1) * ((d (p + 1) / 2) * Real.logb 2 (d (p + 1)))
      ≤ Real.logb 2 n / 2 := by
    have hterm : ∀ p ∈ range L,
        θ (p + 1) * ((d (p + 1) / 2) * Real.logb 2 (d (p + 1)))
          ≤ (Real.logb 2 n / 2) * (θ (p + 1) * d (p + 1)) := by
      intro p hp
      have hpL : p < L := mem_range.mp hp
      have hlog : Real.logb 2 (d (p + 1)) ≤ Real.logb 2 n :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith [hd1 p hpL]) (hdn p hpL)
      have hd2 : (0 : ℝ) ≤ d (p + 1) / 2 := by linarith [hd1 p hpL]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog hd2) (hθ p hpL)
      have heq : θ (p + 1) * ((d (p + 1) / 2) * Real.logb 2 n)
          = (Real.logb 2 n / 2) * (θ (p + 1) * d (p + 1)) := by ring
      linarith
    calc ∑ p ∈ range L, θ (p + 1) * ((d (p + 1) / 2) * Real.logb 2 (d (p + 1)))
        ≤ ∑ p ∈ range L, (Real.logb 2 n / 2) * (θ (p + 1) * d (p + 1)) :=
          sum_le_sum hterm
      _ = Real.logb 2 n / 2 := by rw [← mul_sum, hnorm, mul_one]
  have hsterm : ∑ p ∈ range L, θ (p + 1) * (d (p + 1) * s) = s := by
    have hfact : ∑ p ∈ range L, θ (p + 1) * (d (p + 1) * s)
        = (∑ p ∈ range L, θ (p + 1) * d (p + 1)) * s := by
      rw [sum_mul]
      exact sum_congr rfl (fun p _ => by ring)
    rw [hfact, hnorm, one_mul]
  linarith [hθS, hlogterm, hexpand.le, hexpand.ge, hsterm.le, hsterm.ge,
    hab.le, hab.ge]

/-- Multi-mode Arakelov bound. `hNess` is the external Ness/Kempf input
`0 ≤ ⟨v_Arak, θ⟩`; see `ness_convex_combination` and
`arakelov_entry_nonneg` for the proved interface. The unformalized part
is `θ` lying in the convex hull of the support entry vectors of `T_gr`
(θ-semistability of the graded tensor under the Levi subgroup). -/
theorem arakelov_bound {ι : Type*} [Fintype ι] {n s : ℝ}
    (L : ι → ℕ) (θ H S d : ι → ℕ → ℝ)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (L M) = 0)
    (hθ : ∀ M, ∀ p < L M, 0 ≤ θ M (p + 1))
    (hd1 : ∀ M, ∀ p < L M, 1 ≤ d M (p + 1))
    (hdn : ∀ M, ∀ p < L M, d M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (L M), θ M (p + 1) * d M (p + 1) = 1)
    (hS : ∀ M, ∀ p < L M, S M p ≤ (H M (p + 1) - H M p) +
      (d M (p + 1) / 2) * Real.logb 2 (d M (p + 1)) + d M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (L M), θ M (p + 1) * S M p) :
    ∑ M, ∑ p ∈ range (L M), H M p * (θ M (p + 1) - θ M p)
      ≤ (Fintype.card ι : ℝ) * (Real.logb 2 n / 2 + s) := by
  have hmode : ∀ M ∈ (univ : Finset ι),
      (∑ p ∈ range (L M), H M p * (θ M (p + 1) - θ M p)) +
        (∑ p ∈ range (L M), θ M (p + 1) * S M p) ≤ Real.logb 2 n / 2 + s :=
    fun M _ => arakelov_mode_bound (θ M) (H M) (S M) (d M) (hH0 M) (hHL M)
      (hθ M) (hd1 M) (hdn M) (hnorm M) (hS M)
  have hsum := sum_le_sum hmode
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at hsum
  linarith

/-- Arakelov bound for three modes, `B`-form: with shift `s` satisfying
`3s = log₂ B + (3/2) log₂ n`, total gap-weighted height is at most
`log₂ B + 3 log₂ n`. The source bound (formula 1, transcribed
2026-12-13) is `Σ_M Σ_{p=1}^{L_M-1} (w_{p+1} - w_p) H_p ≤
log₂‖T‖_F + (3/2) log₂ n`, which is stronger; see
`arakelov_bound_three_modes_source` for the source form and
`logb_frobenius_le` for source ⟹ this form. Indexing: formalized
`p ∈ range (L M)` with `H M 0 = 0` and `θ`-gaps; source
`p = 1..L_M-1` with `w`-gaps; equal since `θ = 1/n + w`
(`arakelov_sum_source_indexing`). -/
theorem arakelov_bound_three_modes {n B s : ℝ}
    (hs : 3 * s = Real.logb 2 B + 3 / 2 * Real.logb 2 n)
    (L : Fin 3 → ℕ) (θ H S d : Fin 3 → ℕ → ℝ)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (L M) = 0)
    (hθ : ∀ M, ∀ p < L M, 0 ≤ θ M (p + 1))
    (hd1 : ∀ M, ∀ p < L M, 1 ≤ d M (p + 1))
    (hdn : ∀ M, ∀ p < L M, d M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (L M), θ M (p + 1) * d M (p + 1) = 1)
    (hS : ∀ M, ∀ p < L M, S M p ≤ (H M (p + 1) - H M p) +
      (d M (p + 1) / 2) * Real.logb 2 (d M (p + 1)) + d M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (L M), θ M (p + 1) * S M p) :
    ∑ M, ∑ p ∈ range (L M), H M p * (θ M (p + 1) - θ M p)
      ≤ Real.logb 2 B + 3 * Real.logb 2 n := by
  have h := arakelov_bound L θ H S d hH0 hHL hθ hd1 hdn hnorm hS hNess
  simp only [Fintype.card_fin] at h
  push_cast at h
  linarith

/-- Arakelov bound for three modes, source form (formula 1 transcribed
2026-12-13): with shift `s` satisfying `3s = log₂ F`, `F := ‖T‖_F`,
total gap-weighted height is at most `log₂ F + (3/2) log₂ n` — the
source's exact RHS. Implies `arakelov_bound_three_modes` given
`F ≤ B n^{3/2}`, via `logb_frobenius_le`. -/
theorem arakelov_bound_three_modes_source {n F s : ℝ}
    (hs : 3 * s = Real.logb 2 F)
    (L : Fin 3 → ℕ) (θ H S d : Fin 3 → ℕ → ℝ)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (L M) = 0)
    (hθ : ∀ M, ∀ p < L M, 0 ≤ θ M (p + 1))
    (hd1 : ∀ M, ∀ p < L M, 1 ≤ d M (p + 1))
    (hdn : ∀ M, ∀ p < L M, d M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (L M), θ M (p + 1) * d M (p + 1) = 1)
    (hS : ∀ M, ∀ p < L M, S M p ≤ (H M (p + 1) - H M p) +
      (d M (p + 1) / 2) * Real.logb 2 (d M (p + 1)) + d M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (L M), θ M (p + 1) * S M p) :
    ∑ M, ∑ p ∈ range (L M), H M p * (θ M (p + 1) - θ M p)
      ≤ Real.logb 2 F + 3 / 2 * Real.logb 2 n := by
  have h := arakelov_bound L θ H S d hH0 hHL hθ hd1 hdn hnorm hS hNess
  simp only [Fintype.card_fin] at h
  push_cast at h
  linarith

/-- Indexing reconciliation: the formalized sum over `p ∈ range L`
equals the source sum over `p = 1..L-1` (formula 1), given `H 0 = 0`
(the `p = 0` term vanishes; `θ`-gaps equal `w`-gaps since
`θ = 1/n + w`, so no further shift). -/
theorem arakelov_sum_source_indexing (θ H : ℕ → ℝ) (L : ℕ) (hH0 : H 0 = 0) :
    (∑ p ∈ range L, H p * (θ (p + 1) - θ p))
      = ∑ p ∈ Finset.Ico 1 L, H p * (θ (p + 1) - θ p) := by
  cases L with
  | zero => simp
  | succ L =>
    rw [sum_range_succ', Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, hH0, zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun p _ => by rw [add_comm 1 p])

/-- Single-step extraction. External inputs: heights `H_p ≥ 0` (since
`det(F_p ∩ ℤ^n)²` is a positive integer Gram determinant, so `det ≥ 1`)
and gaps `≥ 0` (Kempf weights strictly increase; here only `≥` needed).
Then each `H_p · gap_p` is at most the total bound `R`. -/
theorem height_mul_gap_le {ι : Type*} [Fintype ι] {R : ℝ}
    (L : ι → ℕ) (θ H : ι → ℕ → ℝ)
    (hHnn : ∀ M p, 0 ≤ H M p)
    (hgapnn : ∀ M, ∀ p < L M, 0 ≤ θ M (p + 1) - θ M p)
    (hbound : ∑ M, ∑ p ∈ range (L M), H M p * (θ M (p + 1) - θ M p) ≤ R)
    (M : ι) {p : ℕ} (hp : p < L M) :
    H M p * (θ M (p + 1) - θ M p) ≤ R := by
  have hterm : ∀ M' ∈ (univ : Finset ι), ∀ q ∈ range (L M'),
      0 ≤ H M' q * (θ M' (q + 1) - θ M' q) :=
    fun M' _ q hq => mul_nonneg (hHnn M' q) (hgapnn M' q (mem_range.mp hq))
  have h1 : H M p * (θ M (p + 1) - θ M p)
      ≤ ∑ q ∈ range (L M), H M q * (θ M (q + 1) - θ M q) :=
    single_le_sum (fun q hq => hterm M (mem_univ M) q hq) (mem_range.mpr hp)
  have h2 : (∑ q ∈ range (L M), H M q * (θ M (q + 1) - θ M q))
      ≤ ∑ M', ∑ q ∈ range (L M'), H M' q * (θ M' (q + 1) - θ M' q) :=
    single_le_sum (fun M' _ => sum_nonneg (fun q hq => hterm M' (mem_univ M') q hq))
      (mem_univ M)
  linarith

end ArakelovAssembly

section DeterminantBound

/-- Product bound by induction (Mathlib's `prod_le_prod` is for ordered
monoids, not `ℤ`). -/
theorem prod_abs_le_pow_card {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) {B₀ : ℤ}
    (hB0 : 0 ≤ B₀) (hf : ∀ i ∈ s, |f i| ≤ B₀) :
    ∏ i ∈ s, |f i| ≤ B₀ ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [prod_insert has, card_insert_of_notMem has, pow_succ]
    have hprod_nn : 0 ≤ ∏ i ∈ s, |f i| :=
      prod_nonneg (fun i _ => abs_nonneg _)
    have h1 : |f a| * ∏ i ∈ s, |f i| ≤ B₀ * B₀ ^ s.card :=
      mul_le_mul (hf a (mem_insert_self a s))
        (ih (fun i hi => hf i (mem_insert_of_mem hi))) hprod_nn hB0
    linarith [h1]

/-- Leibniz determinant bound for integer matrices. Mathlib has no
Hadamard inequality; this explicit `N! B₀^N` bound replaces the source's
Hadamard `(2n)^N` — weaker by `N!`, same `n^{O(L)}` shape at `N ≤ 6L`,
with explicit constants. -/
theorem abs_det_le_factorial_mul_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    {B₀ : ℤ} (hB : ∀ i j, |A i j| ≤ B₀) (hB0 : 0 ≤ B₀) :
    |A.det| ≤ (N.factorial : ℤ) * B₀ ^ N := by
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| ≤ B₀ ^ N := by
    intro σ
    have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod : |∏ i, A (σ i) i| ≤ B₀ ^ N := by
      rw [Finset.abs_prod]
      have h := prod_abs_le_pow_card (univ : Finset (Fin N))
        (fun i => A (σ i) i) hB0 (fun i _ => hB (σ i) i)
      rwa [card_univ, Fintype.card_fin] at h
    calc |Equiv.Perm.sign σ • ∏ i, A (σ i) i|
        = |∏ i, A (σ i) i| := by
          rw [Units.smul_def, smul_eq_mul, abs_mul, hsign, one_mul]
      _ ≤ B₀ ^ N := hprod
  calc |A.det|
      = |∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i, A (σ i) i| := by
        rw [Matrix.det_apply]
    _ ≤ ∑ σ : Equiv.Perm (Fin N), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), B₀ ^ N := sum_le_sum (fun σ _ => hterm σ)
    _ = (N.factorial : ℤ) * B₀ ^ N := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Cramér numerator bound: `cramer K b i` is the determinant of `K` with
column `i` replaced by `b`, so the Leibniz bound applies. -/
theorem abs_cramer_le {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℤ)
    {B₀ : ℤ} (hK : ∀ i j, |K i j| ≤ B₀) (hb : ∀ i, |b i| ≤ B₀) (hB0 : 0 ≤ B₀)
    (i : Fin N) :
    |Matrix.cramer K b i| ≤ (N.factorial : ℤ) * B₀ ^ N := by
  rw [Matrix.cramer_apply]
  refine abs_det_le_factorial_mul_pow _ (fun j k => ?_) hB0
  by_cases hk : k = i
  · subst hk
    rw [Matrix.updateCol_self]
    exact hb j
  · rw [Matrix.updateCol_ne hk]
    exact hK j k

end DeterminantBound

section KKTGapBound

/-- Solution of an integer linear system `K x = b` via Cramér's rule, over
`ℝ`. Source KKT system (formula 6, transcribed 2026-12-13):
`[[D, Aᵀ],[A, 0]] (w̃, -ν) = (0, b)`, size `≤ 6L`, row norms `≤ 2n`,
for rescaled Kempf weights `w̃ = w*/c`. Expanded, the top block row is
stationarity `D w̃ - Aᵀν = 0`; the sign convention reconciliation and
construction of such a system from KKT data (constraint selection,
discharging the size claim) are in `Research.KempfKKTSelection`
(`exists_kkt_system`). What remains external there: that Kempf/Ness
theory produces the KKT data, and the source's unspecified RHS `b`
(formalized for any integer `b` with `|b| ≤ 2n`). -/
noncomputable def kktSolution {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (b : Fin N → ℤ) : Fin N → ℝ :=
  fun i => (Matrix.cramer K b i : ℝ) / (K.det : ℝ)

/-- The Cramér vector really solves the system (when `det K ≠ 0`). -/
theorem kktSolution_spec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℤ)
    (hdet : K.det ≠ 0) :
    (K.map (Int.cast : ℤ → ℝ)) *ᵥ kktSolution K b = fun i => (b i : ℝ) := by
  have hdetR : (K.det : ℝ) ≠ 0 := by exact_mod_cast hdet
  funext i
  have hi : ∑ j, K i j * Matrix.cramer K b j = K.det * b i := by
    have h := congrFun (Matrix.mulVec_cramer K b) i
    rw [Matrix.mulVec_apply_eq_sum] at h
    simpa using h
  have hiR : ∑ j, (K i j : ℝ) * (Matrix.cramer K b j : ℝ)
      = (K.det : ℝ) * (b i : ℝ) := by
    exact_mod_cast hi
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.map_apply, kktSolution, ← mul_div_assoc]
  rw [← Finset.sum_div, hiR]
  field_simp

/-- Coordinate bound: `|x_i| ≤ N! (2n)^N` (numerator bound, denominator a
nonzero integer). This is what bounds `‖w̃‖²_d` and hence lower-bounds
`c = 1/‖w̃‖²_d` in `kkt_gap_bound`. -/
theorem kktSolution_abs_le {N n : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (b : Fin N → ℤ) (hK : ∀ i j, |K i j| ≤ 2 * n) (hb : ∀ i, |b i| ≤ 2 * n)
    (hdet : K.det ≠ 0) (i : Fin N) :
    |kktSolution K b i| ≤ (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N := by
  have hdet1 : (1 : ℝ) ≤ |(K.det : ℝ)| := by
    have h : 1 ≤ |K.det| := Int.one_le_abs hdet
    exact_mod_cast h
  have hcramR : |(Matrix.cramer K b i : ℝ)|
      ≤ (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N := by
    have h := abs_cramer_le K b hK hb (by positivity) i
    exact_mod_cast h
  show |(Matrix.cramer K b i : ℝ) / (K.det : ℝ)| ≤ _
  rw [abs_div]
  have hdetpos : (0 : ℝ) < |(K.det : ℝ)| := by linarith
  have hle : |(Matrix.cramer K b i : ℝ)| / |(K.det : ℝ)|
      ≤ |(Matrix.cramer K b i : ℝ)| := by
    rw [div_le_iff₀ hdetpos]
    have h := mul_le_mul_of_nonneg_left hdet1
      (abs_nonneg (Matrix.cramer K b i : ℝ))
    simpa using h
  linarith

/-- Gap bound for Cramér coordinates: distinct coordinates differ by at
least `1 / (N! (2n)^N)` (common denominator `det K`, nonzero integer
numerator difference). -/
theorem kktSolution_gap_le {N n : ℕ} (hn : 1 ≤ n)
    (K : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℤ)
    (hK : ∀ i j, |K i j| ≤ 2 * n) (_hb : ∀ i, |b i| ≤ 2 * n)
    (hdet : K.det ≠ 0) {i j : Fin N}
    (hij : kktSolution K b i ≠ kktSolution K b j) :
    1 / ((N.factorial : ℝ) * (2 * (n : ℝ)) ^ N)
      ≤ |kktSolution K b i - kktSolution K b j| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcr : Matrix.cramer K b i ≠ Matrix.cramer K b j := by
    intro h
    apply hij
    show (Matrix.cramer K b i : ℝ) / (K.det : ℝ)
      = (Matrix.cramer K b j : ℝ) / (K.det : ℝ)
    rw [h]
  have hdiff1 : (1 : ℝ)
      ≤ |((Matrix.cramer K b i - Matrix.cramer K b j : ℤ) : ℝ)| := by
    have h : 1 ≤ |Matrix.cramer K b i - Matrix.cramer K b j| :=
      Int.one_le_abs (sub_ne_zero.mpr hcr)
    exact_mod_cast h
  have hMpos : (0 : ℝ) < (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N := by positivity
  have hdetR : |(K.det : ℝ)| ≤ (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N := by
    have h := abs_det_le_factorial_mul_pow K hK (by positivity)
    exact_mod_cast h
  have hdetpos : (0 : ℝ) < |(K.det : ℝ)| := by
    have h : (1 : ℝ) ≤ |(K.det : ℝ)| := by
      have h1 : 1 ≤ |K.det| := Int.one_le_abs hdet
      exact_mod_cast h1
    linarith
  have hdiff : kktSolution K b i - kktSolution K b j
      = ((Matrix.cramer K b i - Matrix.cramer K b j : ℤ) : ℝ) / (K.det : ℝ) := by
    show (Matrix.cramer K b i : ℝ) / (K.det : ℝ)
        - (Matrix.cramer K b j : ℝ) / (K.det : ℝ) = _
    push_cast
    rw [sub_div]
  rw [hdiff, abs_div, le_div_iff₀ hdetpos, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ hMpos]
  have h := mul_le_mul_of_nonneg_right hdiff1 hMpos.le
  nlinarith [h, hdetR]

/-- KKT gap bound with the scaling step the source elides. Weights are
`w = c · w̃` with `c = ‖x*‖² > 0` and `c · ‖w̃‖²_d = 1` (since
`c = ‖w‖²_d = c²‖w̃‖²_d`), where `‖w̃‖²_d = Σ_M Σ_p d_p (w̃_p^{(M)})²
≤ 3n · max|x_i|²`. Hypothesis `hD` is that bound with
`D := ‖w̃‖²_d`, using `kktSolution_abs_le` for `max|x_i|`; `hcD` is
`c · D = 1`. Conclusion: distinct weights differ by at least
`1 / (3n ((6L)! (2n)^{6L})³)` — explicit form of the source's `n^{-O(L)}`. -/
theorem kkt_gap_bound {N L n : ℕ} (hn : 1 ≤ n) (hN : N ≤ 6 * L)
    (K : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℤ)
    (hK : ∀ i j, |K i j| ≤ 2 * n) (hb : ∀ i, |b i| ≤ 2 * n)
    (hdet : K.det ≠ 0) {c D : ℝ} (hc : 0 < c)
    (hD : D ≤ 3 * (n : ℝ) * ((N.factorial : ℝ) * (2 * (n : ℝ)) ^ N) ^ 2)
    (hcD : c * D = 1) {i j : Fin N}
    (hij : kktSolution K b i ≠ kktSolution K b j) :
    1 / (3 * (n : ℝ) * (((6 * L).factorial : ℝ) * (2 * (n : ℝ)) ^ (6 * L)) ^ 3)
      ≤ |c * kktSolution K b i - c * kktSolution K b j| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set M : ℝ := (N.factorial : ℝ) * (2 * (n : ℝ)) ^ N with hMdef
  set M' : ℝ := ((6 * L).factorial : ℝ) * (2 * (n : ℝ)) ^ (6 * L) with hM'def
  have hMpos : 0 < M := by positivity
  have hMM' : M ≤ M' := by
    rw [hMdef, hM'def]
    have hfact : (N.factorial : ℝ) ≤ ((6 * L).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hN
    have hpow : (2 * (n : ℝ)) ^ N ≤ (2 * (n : ℝ)) ^ (6 * L) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n)) hN
    exact mul_le_mul hfact hpow (by positivity) (by positivity)
  have hgap := kktSolution_gap_le hn K b hK hb hdet hij
  rw [← hMdef] at hgap
  have h3nM : (0 : ℝ) < 3 * (n : ℝ) * M ^ 2 := by positivity
  have hcge : 1 ≤ c * (3 * (n : ℝ) * M ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hD hc.le
    rw [hcD] at h
    exact h
  have hdiff : |c * kktSolution K b i - c * kktSolution K b j|
      = c * |kktSolution K b i - kktSolution K b j| := by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
  rw [hdiff]
  have h1 : 1 / (3 * (n : ℝ) * M' ^ 3) ≤ 1 / (3 * (n : ℝ) * M ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hMpos.le hMM' 3) (by positivity)
  have h2 : 1 / (3 * (n : ℝ) * M ^ 3)
      ≤ c * |kktSolution K b i - kktSolution K b j| := by
    have hceq : c * (1 / M) ≤ c * |kktSolution K b i - kktSolution K b j| :=
      mul_le_mul_of_nonneg_left hgap hc.le
    have h3 : 1 / (3 * (n : ℝ) * M ^ 3) ≤ c * (1 / M) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ) * M ^ 3)]
      have hMne : M ≠ 0 := hMpos.ne'
      have heq : c * (1 / M) * (3 * (n : ℝ) * M ^ 3)
          = c * (3 * (n : ℝ) * M ^ 2) := by
        field_simp
      rw [heq]
      exact hcge
    linarith
  linarith

end KKTGapBound

section PositiveAssembly

/-- Denominator algebra: `3n((6L)!(2n)^{6L})³ = 3((6L)!)³ 2^{18L} n^{18L+1}`,
so the height bound below is polynomial in `n` for each fixed `L`. -/
theorem gap_denominator_eq (L : ℕ) (n : ℝ) :
    3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3
      = 3 * ((6 * L).factorial : ℝ) ^ 3 * 2 ^ (18 * L) * n ^ (18 * L + 1) := by
  have h1 : ((2 * n) ^ (6 * L)) ^ 3 = 2 ^ (18 * L) * n ^ (18 * L) := by
    rw [← pow_mul, mul_pow, show 6 * L * 3 = 18 * L by ring]
  rw [mul_pow, h1, pow_succ']
  ring

/-- Positive assembly: constant-step Kempf-optimal flags have polynomial
height. Hypotheses: the Arakelov inputs of `arakelov_bound_three_modes`
(Ness `hNess`; Minkowski/telescoping/shift packaged in `hS`), height and
gap nonnegativity, and the KKT gap lower bound `hgap`. The bound in
`hgap` is the output of `kkt_gap_bound` when `n` is a natural cast, the
`θ`-gaps equal `c·(x_i - x_j)` for coordinates of the KKT solution
(`θ = 1/n + c·w̃`, strict increase of weights giving distinct
coordinates), and `D = ‖w̃‖²_d ≤ 3n·max|x_i|²` via `kktSolution_abs_le`.
Existence of the `≤ 6L` integer KKT system from KKT data is proved in
`Research.KempfKKTSelection` (`positive_assembly_of_kkt` derives `hgap`).
Conclusion: `H_p ≤ (log₂ B + 3 log₂ n) · 3n((6L)!(2n)^{6L})³`,
polynomial in `n` for fixed `L` by `gap_denominator_eq`. Source-form
variant with `log₂‖T‖_F + (3/2) log₂ n`: `positive_assembly_source`. -/
theorem positive_assembly {n B : ℝ} (hn : 0 < n) {L : ℕ}
    (Lm : Fin 3 → ℕ) (θ H S d : Fin 3 → ℕ → ℝ) (s : ℝ)
    (hs : 3 * s = Real.logb 2 B + 3 / 2 * Real.logb 2 n)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (Lm M) = 0)
    (hθ : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1))
    (hd1 : ∀ M, ∀ p < Lm M, 1 ≤ d M (p + 1))
    (hdn : ∀ M, ∀ p < Lm M, d M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (Lm M), θ M (p + 1) * d M (p + 1) = 1)
    (hS : ∀ M, ∀ p < Lm M, S M p ≤ (H M (p + 1) - H M p) +
      (d M (p + 1) / 2) * Real.logb 2 (d M (p + 1)) + d M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (Lm M), θ M (p + 1) * S M p)
    (hHnn : ∀ M p, 0 ≤ H M p)
    (hgapnn : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1) - θ M p)
    (hgap : ∀ M, ∀ p, 1 ≤ p → p < Lm M →
      1 / (3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3)
        ≤ θ M (p + 1) - θ M p)
    (M : Fin 3) {p : ℕ} (hp1 : 1 ≤ p) (hpL : p < Lm M) :
    H M p ≤ (Real.logb 2 B + 3 * Real.logb 2 n) *
      (3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3) := by
  have hbound := arakelov_bound_three_modes hs Lm θ H S d hH0 hHL hθ hd1 hdn
    hnorm hS hNess
  have hterm := height_mul_gap_le Lm θ H hHnn hgapnn hbound M hpL
  set G : ℝ := 3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3 with hGdef
  have hGpos : 0 < G := by positivity
  have hstep : H M p * (1 / G) ≤ Real.logb 2 B + 3 * Real.logb 2 n :=
    le_trans (mul_le_mul_of_nonneg_left (hgap M p hp1 hpL) (hHnn M p)) hterm
  rw [mul_one_div, div_le_iff₀ hGpos] at hstep
  exact hstep

/-- Positive assembly, source form: shift `s` with `3s = log₂ F`,
`F := ‖T‖_F` (formulas 1, 4 transcribed 2026-12-13), concluding
`H_p ≤ (log₂ F + (3/2) log₂ n) · 3n((6L)!(2n)^{6L})³`. Stronger than
`positive_assembly` given `F ≤ B n^{3/2}` (`logb_frobenius_le`); the
source corollary's `H_p ≤ n^{O(L)} log₂(nB)` follows from either. -/
theorem positive_assembly_source {n F : ℝ} (hn : 0 < n) {L : ℕ}
    (Lm : Fin 3 → ℕ) (θ H S d : Fin 3 → ℕ → ℝ) (s : ℝ)
    (hs : 3 * s = Real.logb 2 F)
    (hH0 : ∀ M, H M 0 = 0) (hHL : ∀ M, H M (Lm M) = 0)
    (hθ : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1))
    (hd1 : ∀ M, ∀ p < Lm M, 1 ≤ d M (p + 1))
    (hdn : ∀ M, ∀ p < Lm M, d M (p + 1) ≤ n)
    (hnorm : ∀ M, ∑ p ∈ range (Lm M), θ M (p + 1) * d M (p + 1) = 1)
    (hS : ∀ M, ∀ p < Lm M, S M p ≤ (H M (p + 1) - H M p) +
      (d M (p + 1) / 2) * Real.logb 2 (d M (p + 1)) + d M (p + 1) * s)
    (hNess : 0 ≤ ∑ M, ∑ p ∈ range (Lm M), θ M (p + 1) * S M p)
    (hHnn : ∀ M p, 0 ≤ H M p)
    (hgapnn : ∀ M, ∀ p < Lm M, 0 ≤ θ M (p + 1) - θ M p)
    (hgap : ∀ M, ∀ p, 1 ≤ p → p < Lm M →
      1 / (3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3)
        ≤ θ M (p + 1) - θ M p)
    (M : Fin 3) {p : ℕ} (hp1 : 1 ≤ p) (hpL : p < Lm M) :
    H M p ≤ (Real.logb 2 F + 3 / 2 * Real.logb 2 n) *
      (3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3) := by
  have hbound := arakelov_bound_three_modes_source hs Lm θ H S d hH0 hHL
    hθ hd1 hdn hnorm hS hNess
  have hterm := height_mul_gap_le Lm θ H hHnn hgapnn hbound M hpL
  set G : ℝ := 3 * n * (((6 * L).factorial : ℝ) * (2 * n) ^ (6 * L)) ^ 3 with hGdef
  have hGpos : 0 < G := by positivity
  have hstep : H M p * (1 / G) ≤ Real.logb 2 F + 3 / 2 * Real.logb 2 n :=
    le_trans (mul_le_mul_of_nonneg_left (hgap M p hp1 hpL) (hHnn M p)) hterm
  rw [mul_one_div, div_le_iff₀ hGpos] at hstep
  exact hstep

end PositiveAssembly

section ReciprocalTower

/-- Closed reciprocal-squaring loop scales `x_t = 2^{2^t}` (Block 1 of
`T_coupled`), with `y_t = x_t⁻¹`, `x_t y_t = 1`. Scale cancellation under
Levi conjugation is already formalized in `ClosedReciprocalLoopLevi`;
here only the tower arithmetic itself. -/
def towerX (t : ℕ) : ℝ := 2 ^ (2 ^ t)

theorem towerX_pos (t : ℕ) : 0 < towerX t := by
  unfold towerX
  positivity

theorem towerX_succ (t : ℕ) : towerX (t + 1) = (towerX t) ^ 2 := by
  show (2 : ℝ) ^ (2 ^ (t + 1)) = ((2 : ℝ) ^ (2 ^ t)) ^ 2
  rw [← pow_mul, pow_succ', mul_comm (2 : ℕ) (2 ^ t)]

theorem towerX_mul_inv (t : ℕ) : towerX t * (towerX t)⁻¹ = 1 :=
  mul_inv_cancel₀ (towerX_pos t).ne'

theorem towerX_inv_eq (t : ℕ) : (towerX t)⁻¹ = (1 / 2) ^ (2 ^ t) := by
  show ((2 : ℝ) ^ (2 ^ t))⁻¹ = (1 / 2) ^ (2 ^ t)
  rw [one_div, ← inv_pow]

theorem two_le_towerX (t : ℕ) : 2 ≤ towerX t := by
  show (2 : ℝ) ≤ 2 ^ (2 ^ t)
  have h : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ t) := pow_le_pow_right₀ (by norm_num) h

end ReciprocalTower

section NegativeArithmetic

/-- Exact height identity for the claimed optimal flag of
`T_coupled(m,m)`: `H(U*) = 2(2^m - 1)`, `n = 7m + 4`, and
`8 · 2^n = (H(U*) + 2)^7`, i.e. `H(U*) = 2^{(n+3)/7} - 2`. -/
theorem coupled_height_exact (m : ℕ) :
    8 * (2 : ℝ) ^ (7 * m + 4) = (2 * ((2 : ℝ) ^ m - 1) + 2) ^ 7 := by
  have h1 : 2 * ((2 : ℝ) ^ m - 1) + 2 = 2 ^ (m + 1) := by
    rw [pow_succ]
    ring
  calc 8 * (2 : ℝ) ^ (7 * m + 4) = (2 : ℝ) ^ (7 * m + 4) * 2 ^ 3 := by
        rw [show (2 : ℝ) ^ 3 = 8 by norm_num]
        ring
    _ = (2 : ℝ) ^ ((7 * m + 4) + 3) := (pow_add (2 : ℝ) (7 * m + 4) 3).symm
    _ = (2 : ℝ) ^ (7 * m + 7) := by
        rw [show (7 * m + 4) + 3 = 7 * m + 7 by ring]
    _ = (2 * ((2 : ℝ) ^ m - 1) + 2) ^ 7 := by
        rw [h1, ← pow_mul, show (m + 1) * 7 = 7 * m + 7 by ring]

/-- `2^n ≤ H(U*)^7` for `m ≥ 2`, i.e. `H(U*) ≥ 2^{n/7}` with `n = 7m + 4`:
the `Ω(2^{n/7})` lower bound with constant `1`. -/
theorem coupled_height_ge (m : ℕ) (hm : 2 ≤ m) :
    (2 : ℝ) ^ (7 * m + 4) ≤ (2 * ((2 : ℝ) ^ m - 1)) ^ 7 := by
  have h2m : (4 : ℝ) ≤ 2 ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hH : 3 / 2 * (2 : ℝ) ^ m ≤ 2 * ((2 : ℝ) ^ m - 1) := by linarith
  have hHnn : (0 : ℝ) ≤ 3 / 2 * (2 : ℝ) ^ m := by positivity
  calc (2 : ℝ) ^ (7 * m + 4) = 16 * ((2 : ℝ) ^ m) ^ 7 := by
        rw [pow_add, ← pow_mul, show m * 7 = 7 * m by ring,
          show (2 : ℝ) ^ 4 = 16 by norm_num]
        ring
    _ ≤ (3 / 2) ^ 7 * ((2 : ℝ) ^ m) ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        norm_num
    _ = (3 / 2 * (2 : ℝ) ^ m) ^ 7 := by rw [mul_pow]
    _ ≤ (2 * ((2 : ℝ) ^ m - 1)) ^ 7 := pow_le_pow_left₀ hHnn hH 7

/-- The claimed height beats every fixed polynomial in `n = 7m + 4`:
for each `k`, eventually `(7m+4)^k < H(U*)`. Precise sense in which the
canonical optimal flag is not a polynomial-size witness. -/
theorem coupled_height_superpolynomial (k : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ((7 * m + 4 : ℕ) : ℝ) ^ k < 2 * ((2 : ℝ) ^ m - 1) := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (show (1 : ℝ) < 2 by norm_num)
  have hC := h.const_mul_left (2 * 11 ^ k)
  have hev := hC.eventuallyLE
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m₀, hm₀⟩ := hev
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hbound := hm₀ m (le_trans (le_max_left _ _) hm)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hbound
  have hnm : ((7 * m + 4 : ℕ) : ℝ) ≤ 11 * m := by
    push_cast
    have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hpow : ((7 * m + 4 : ℕ) : ℝ) ^ k ≤ 11 ^ k * (m : ℝ) ^ k := by
    calc ((7 * m + 4 : ℕ) : ℝ) ^ k ≤ (11 * (m : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) hnm k
      _ = 11 ^ k * (m : ℝ) ^ k := by rw [mul_pow]
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm1
  nlinarith [hbound, hpow, h2m]

/-- Gap-height product arithmetic: if `δ ≤ C/(m 2^m)`, then
`3δH(U*) ≤ 6C/m`, matching the table's decaying `3δH` column. Note:
the source states `δ = Θ(2^{-m}/m)`, but its own table fits
`δ ≈ 0.03/(m²2^m)` (verified 2026-12-13: `δ·m²·2^m → 0.0297`);
the hypothesis `δ ≤ C/(m2^m)` holds under either, so this lemma is
unaffected, but the source's `Θ(2^{-m}/m)` claim itself appears wrong
by a factor `m`. -/
theorem delta_height_le {δ C : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hδ : δ ≤ C / ((m : ℝ) * 2 ^ m)) :
    3 * δ * (2 * ((2 : ℝ) ^ m - 1)) ≤ 6 * C / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have h2mne : (2 : ℝ) ^ m ≠ 0 := h2m.ne'
  have hHnn : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ m - 1) := by
    have h1 : (1 : ℝ) ≤ 2 ^ m := by
      calc (1 : ℝ) = 2 ^ 0 := by norm_num
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (Nat.zero_le m)
    linarith
  have h1 : 3 * δ * (2 * ((2 : ℝ) ^ m - 1))
      ≤ 3 * (C / ((m : ℝ) * 2 ^ m)) * (2 * ((2 : ℝ) ^ m - 1)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ (by norm_num)) hHnn
  have h2 : 3 * (C / ((m : ℝ) * 2 ^ m)) * (2 * ((2 : ℝ) ^ m - 1))
      ≤ 6 * C / m := by
    rw [le_div_iff₀ hmR]
    field_simp
    nlinarith [hC, h2m, hmR]
  linarith

end NegativeArithmetic

section NegativeAssembly

/-- Negative assembly, scoped exactly as the source body scopes it.
Hypothesis package (external, NOT formalized): for each `m`, the tensor
`T_coupled(m,m) ∈ {-1,0,1,2}^{n×n×n}`, `n = 7m+4`, lies in the null cone
and its unique Kempf-optimal destabilizing flag has height
`2(2^m - 1)`. Entries are not defined in Lean (exact entry pattern of the
doubling-chain block was in neither the paste nor the 2026-12-13
screenshots); optimality and uniqueness are Kempf theory; source
evidence is numerical at `m = 2..10` plus a proof sketch. Conclusion: the canonical optimal
flag's height beats every fixed polynomial in `n`, so it cannot serve as
a polynomial-size NP witness. This does not rule out a non-optimal short
destabilizing flag or a non-flag certificate, hence does not prove
`𝒩_{SL_n^{⊗3}} ∉ NP`. -/
theorem negative_assembly (k : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ height : ℝ,
      height = 2 * ((2 : ℝ) ^ m - 1) → ((7 * m + 4 : ℕ) : ℝ) ^ k < height := by
  obtain ⟨m₀, hm₀⟩ := coupled_height_superpolynomial k
  refine ⟨m₀, fun m hm height hheight => ?_⟩
  rw [hheight]
  exact hm₀ m hm

end NegativeAssembly

end Research.KempfFlagDichotomy
