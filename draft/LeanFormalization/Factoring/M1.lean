/-
  Functional M1 refuted (rank 24).
  Source: ~/workspace/factoring/analysis-factoring-m1.md.
  Status: DRAFT, step 1 (writing only; nothing compiled; bug-fixing is step 2).
  Mathlib is assumed available for the statements below (`import Mathlib`);
  a Mathlib fetch is running in the background and is assumed NOT to have
  succeeded here, so nothing in this file has been checked against Mathlib.
  Statements are taken from the note as given; primary sources (Harvey 2020)
  were not re-read. Caveats recorded in LEDGER.md.
  First missing lemma / framework: real square-root and ceiling estimates —
  the integral bound for the second difference of `F (x, y) = 2√(Nxy)` plus
  the ceiling-error bookkeeping. Elementary real analysis; no missing Mathlib
  theory, but the estimates have to be built.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- The centre `C_{a,b} = ⌈√(4abN)⌉` (note §1). -/
noncomputable def centre (a b N : ℕ) : ℕ := ⌈Real.sqrt ((4 : ℝ) * a * b * N)⌉₊

/-- The BSGS exponent `E_{a,b} = aN + b - ⌈√(4abN)⌉`, as an integer (note §1).
Stated over ℤ so the alternating sum below is exact. -/
noncomputable def bsgsExp (a b N : ℕ) : ℤ := (a : ℤ) * N + b - centre a b N

/-- Mixed second difference of the centre over a `2×2` block (note §3.1):
`Δ_C (a,b) = C_{a+1,b+1} - C_{a+1,b} - C_{a,b+1} + C_{a,b}`. -/
noncomputable def deltaC (a b N : ℕ) : ℤ :=
  (centre (a + 1) (b + 1) N : ℤ) - centre (a + 1) b N - centre a (b + 1) N
    + centre a b N

/-- `√(4xyN) = 2√N·√x·√y` for nonnegative `x, y`. -/
private theorem sqrt_four_mul (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (4 * x * y * N) = 2 * Real.sqrt N * Real.sqrt x * Real.sqrt y := by
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4 * x * y) (N : ℝ),
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4 * x) y,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4) x]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h4]
  ring

/-- `√(x+1) - √x ≥ 1 / (2√(x+1))` for `x ≥ 0` (rationalizing the difference). -/
private theorem sqrt_sub_ge (x : ℝ) (hx : 0 ≤ x) :
    1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have hpos : (0:ℝ) < Real.sqrt (x + 1) + Real.sqrt x := by
    have h1 : (0:ℝ) < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
    have h2 : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg _
    linarith
  have h1 : Real.sqrt (x + 1) - Real.sqrt x
      = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
    rw [eq_div_iff hpos.ne']
    have e1 : (Real.sqrt (x + 1)) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
    have e2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
    have key : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
      calc (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x)
          = Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 := by ring
        _ = 1 := by rw [e1, e2]; ring
    exact key
  rw [h1]
  apply one_div_le_one_div_of_le hpos
  have hle : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Rank 24, Lemma (note §3.1, proved): for all `a, b ≥ 1`,
`Δ_C (a,b) ≥ √N / (2√((a+1)(b+1))) - 2 > 0` whenever `ab ≤ r ≪ N`.
Proof (from the note): `F (x, y) = 2√(Nxy)` has `F_{xy} = √N / (2√(xy))`;
the second difference of `F` over the unit square is `∬ F_{xy}`, between
`√N / (2√((a+1)(b+1)))` and `√N / (2√(ab))`. Each `⌈·⌉` contributes an error
in `[0,1)`, and the alternating sum of four such errors lies in `(-2,2)`. -/
theorem deltaC_lower_bound {N a b : ℕ} :
    Real.sqrt N / (2 * Real.sqrt ((a + 1) * (b + 1))) - 2 < (deltaC a b N : ℝ) := by
  -- Ceiling bounds: `√(4xyN) ≤ C_{x,y} < √(4xyN) + 1`.
  have hC : ∀ x y : ℕ, Real.sqrt (4 * x * y * N) ≤ (centre x y N : ℝ)
      ∧ (centre x y N : ℝ) < Real.sqrt (4 * x * y * N) + 1 := by
    intro x y
    constructor
    · exact Nat.le_ceil _
    · exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  -- Cast `deltaC` to ℝ.
  have hcast : (deltaC a b N : ℝ) = (centre (a + 1) (b + 1) N : ℝ)
      - (centre (a + 1) b N : ℝ) - (centre a (b + 1) N : ℝ)
      + (centre a b N : ℝ) := by
    simp only [deltaC, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  -- The second difference of `F(x,y) = √(4xyN)` factors:
  -- `ΔF = 2√N (√(a+1) - √a) (√(b+1) - √b)`.
  have hΔF : Real.sqrt (4 * (a + 1) * (b + 1) * N)
      - Real.sqrt (4 * (a + 1) * b * N) - Real.sqrt (4 * a * (b + 1) * N)
      + Real.sqrt (4 * a * b * N)
      = 2 * Real.sqrt N * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ))
        * (Real.sqrt ((b : ℝ) + 1) - Real.sqrt (b : ℝ)) := by
    rw [sqrt_four_mul N (by positivity : (0:ℝ) ≤ (a:ℝ) + 1) (by positivity : (0:ℝ) ≤ (b:ℝ) + 1),
      sqrt_four_mul N (by positivity : (0:ℝ) ≤ (a:ℝ) + 1) (by positivity : (0:ℝ) ≤ (b:ℝ)),
      sqrt_four_mul N (by positivity : (0:ℝ) ≤ (a:ℝ)) (by positivity : (0:ℝ) ≤ (b:ℝ) + 1),
      sqrt_four_mul N (by positivity : (0:ℝ) ≤ (a:ℝ)) (by positivity : (0:ℝ) ≤ (b:ℝ))]
    ring
  -- Lower-bound the factors.
  have hsub_a := sqrt_sub_ge (a : ℝ) (by positivity)
  have hsub_b := sqrt_sub_ge (b : ℝ) (by positivity)
  have hNnn : (0:ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hdiff_a : (0:ℝ) ≤ Real.sqrt ((a:ℝ) + 1) - Real.sqrt (a:ℝ) := by
    have := Real.sqrt_le_sqrt (show (a:ℝ) ≤ (a:ℝ) + 1 by linarith)
    linarith
  have hprod : 2 * Real.sqrt N * (1 / (2 * Real.sqrt ((a:ℝ) + 1)))
        * (1 / (2 * Real.sqrt ((b:ℝ) + 1)))
      ≤ 2 * Real.sqrt N * (Real.sqrt ((a:ℝ) + 1) - Real.sqrt (a:ℝ))
        * (Real.sqrt ((b:ℝ) + 1) - Real.sqrt (b:ℝ)) := by
    have e1 : 2 * Real.sqrt N * (1 / (2 * Real.sqrt ((a:ℝ) + 1)))
        ≤ 2 * Real.sqrt N * (Real.sqrt ((a:ℝ) + 1) - Real.sqrt (a:ℝ)) :=
      mul_le_mul_of_nonneg_left hsub_a (by positivity)
    calc 2 * Real.sqrt N * (1 / (2 * Real.sqrt ((a:ℝ) + 1)))
          * (1 / (2 * Real.sqrt ((b:ℝ) + 1)))
        = (2 * Real.sqrt N * (1 / (2 * Real.sqrt ((a:ℝ) + 1))))
          * (1 / (2 * Real.sqrt ((b:ℝ) + 1))) := by ring
      _ ≤ (2 * Real.sqrt N * (Real.sqrt ((a:ℝ) + 1) - Real.sqrt (a:ℝ)))
          * (Real.sqrt ((b:ℝ) + 1) - Real.sqrt (b:ℝ)) := by
        exact mul_le_mul e1 hsub_b (by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) hNnn) hdiff_a)
  -- Evaluate the product.
  have hsa : (0:ℝ) < Real.sqrt ((a:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsb : (0:ℝ) < Real.sqrt ((b:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hval : 2 * Real.sqrt N * (1 / (2 * Real.sqrt ((a:ℝ) + 1)))
        * (1 / (2 * Real.sqrt ((b:ℝ) + 1)))
      = Real.sqrt N / (2 * Real.sqrt (((a:ℝ) + 1) * ((b:ℝ) + 1))) := by
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ (a:ℝ) + 1)]
    have hsa' : Real.sqrt ((a:ℝ) + 1) ≠ 0 := ne_of_gt hsa
    have hsb' : Real.sqrt ((b:ℝ) + 1) ≠ 0 := ne_of_gt hsb
    field_simp
  -- Assemble: `Δ_C > ΔF - 2 ≥ √N/(2√((a+1)(b+1))) - 2`.
  have hbound : Real.sqrt (4 * (a + 1) * (b + 1) * N)
      - Real.sqrt (4 * (a + 1) * b * N) - Real.sqrt (4 * a * (b + 1) * N)
      + Real.sqrt (4 * a * b * N) - 2 < (deltaC a b N : ℝ) := by
    rw [hcast]
    have c1 := (hC (a + 1) (b + 1)).1
    have c2 := (hC (a + 1) b).2
    have c3 := (hC a (b + 1)).2
    have c4 := (hC a b).1
    push_cast at c1 c2 c3 c4
    linarith
  rw [hΔF] at hbound
  linarith [hbound, hprod, hval]

/-- Rank 24, positivity corollary: `Δ_C > 0` on every block with
`16 * ((a+1)*(b+1)) < N` (a clean sufficient condition for the note's
`ab ≤ r ≪ N`). -/
theorem deltaC_pos {N a b : ℕ} (h : 16 * ((a + 1) * (b + 1)) < N) :
    0 < deltaC a b N := by
  have hN : (0:ℝ) < (N:ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hlb := deltaC_lower_bound (N := N) (a := a) (b := b)
  -- `√((a+1)(b+1)) < √N / 4`, since `(a+1)(b+1) < N/16`.
  have h1 : Real.sqrt (((a:ℝ) + 1) * ((b:ℝ) + 1)) < Real.sqrt (N:ℝ) / 4 := by
    have hlt : ((a:ℝ) + 1) * ((b:ℝ) + 1) < (N:ℝ) / 16 := by
      have h' : 16 * (((a:ℝ) + 1) * ((b:ℝ) + 1)) < (N:ℝ) := by exact_mod_cast h
      linarith
    have h2 : Real.sqrt (((a:ℝ) + 1) * ((b:ℝ) + 1)) < Real.sqrt ((N:ℝ) / 16) :=
      Real.sqrt_lt_sqrt (by positivity) hlt
    have h3 : Real.sqrt ((N:ℝ) / 16) = Real.sqrt (N:ℝ) / 4 := by
      rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ (N:ℝ))]
      have h16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16:ℝ) = 4 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [h16]
    rwa [h3] at h2
  -- Hence `√N / (2√((a+1)(b+1))) > 2`, so `Δ_C > 0`.
  have h2 : (2:ℝ) < Real.sqrt (N:ℝ) / (2 * Real.sqrt (((a:ℝ) + 1) * ((b:ℝ) + 1))) := by
    rw [lt_div_iff₀ (by positivity :
      (0:ℝ) < 2 * Real.sqrt (((a:ℝ) + 1) * ((b:ℝ) + 1)))]
    linarith [h1, Real.sqrt_nonneg (N:ℝ)]
  have h3 : (0:ℝ) < (deltaC a b N : ℝ) := by linarith
  exact_mod_cast h3

/-- Rank 24, Theorem 1 (note §3.2): (F-exact) is false — no integers `U_a, V_b`
satisfy `E_{a,b} = U_a + V_b` for all four pairs of any `2×2` block with
`(a+1)(b+1) ≤ r`, for any semiprime `N` with `r ≪ √N`. The `aN + b` part of
`E` is additively separable, so its second difference is 0; hence the second
difference of `E` is `-Δ_C`. Any additively separable function has second
difference 0, so (F-exact) requires `Δ_C = 0` on every block — contradicting
`deltaC_pos`. The hypothesis `16 * r < N` is the clean form of `r ≪ N`.
It fails already on the single block `(1,1), (1,2), (2,1), (2,2)`:
`Δ_C (1,1) ≈ 0.34√N`, e.g. 346 at `N = 1009 × 1013`. -/
theorem functional_M1_false {N r : ℕ} (U V : ℕ → ℤ) {a b : ℕ}
    (hblock : (a + 1) * (b + 1) ≤ r) (hr : 16 * r < N) :
    ¬ (bsgsExp a b N = U a + V b ∧ bsgsExp (a + 1) b N = U (a + 1) + V b ∧
      bsgsExp a (b + 1) N = U a + V (b + 1) ∧
      bsgsExp (a + 1) (b + 1) N = U (a + 1) + V (b + 1)) := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpos : 0 < deltaC a b N :=
    deltaC_pos (by omega : 16 * ((a + 1) * (b + 1)) < N)
  have hzero : deltaC a b N = 0 := by
    simp only [bsgsExp, deltaC] at h1 h2 h3 h4 ⊢
    omega
  omega

/-- Rank 24, Theorem 2 (note §3.3): (F-approx) fails on `≥ 1/4` of the pairs.
Load-bearing per-block step (stated here): on a block, the signed (alternating)
sum of the four residuals `e` equals `-Δ_C`; if all four pairs satisfied
`|e| ≤ L`, then `|Δ_C| ≤ 4L`. So `4L < Δ_C` forces a bad pair on the block.
The counting conclusion (disjoint blocks anchored at odd `(a,b)`: blocks/pairs
`0.180, 0.201, 0.213, 0.220 → 1/4`; at least `~¼·r log r` bad pairs; cost
`≥ N^{1/3-o(1)}`, worse than `N^{1/5}`) is a tiling + counting argument over
the blocks and is recorded in the ledger, not formalized here. -/
theorem approx_bad_pair {N a b : ℕ} (L : ℝ) (e : ℕ → ℕ → ℝ)
    (hL : 0 ≤ L)
    (hDelta : (4 : ℝ) * L < (deltaC a b N : ℝ))
    (hsum : e (a + 1) (b + 1) - e (a + 1) b - e a (b + 1) + e a b
      = -((deltaC a b N : ℝ))) :
    ¬ ∀ x y, |e x y| ≤ L := by
  intro h
  have h1 := h (a + 1) (b + 1)
  have h2 := h (a + 1) b
  have h3 := h a (b + 1)
  have h4 := h a b
  have t1 := abs_add_le (e (a + 1) (b + 1) - e (a + 1) b - e a (b + 1)) (e a b)
  have t2 : |e (a + 1) (b + 1) - e (a + 1) b - e a (b + 1)|
      ≤ |e (a + 1) (b + 1) - e (a + 1) b| + |e a (b + 1)| := by
    have h := abs_sub_le (e (a + 1) (b + 1) - e (a + 1) b) 0 (e a (b + 1))
    simpa using h
  have t3 : |e (a + 1) (b + 1) - e (a + 1) b|
      ≤ |e (a + 1) (b + 1)| + |e (a + 1) b| := by
    have h := abs_sub_le (e (a + 1) (b + 1)) 0 (e (a + 1) b)
    simpa using h
  have htri : |e (a + 1) (b + 1) - e (a + 1) b - e a (b + 1) + e a b| ≤ 4 * L := by
    linarith
  rw [hsum, abs_neg] at htri
  have hpos : (0:ℝ) < (deltaC a b N : ℝ) := by linarith
  rw [abs_of_pos hpos] at htri
  linarith

/-- Rank 24, mod-ord version, conditional core (note §3.4): in the group,
(F-exact) only needs `E_{a,b} ≡ U_a + V_b (mod ord_N α)`, so a block is killed
only if `ord_N (α) ∤ Δ_C (a,b)`. The clean arithmetic fact: a positive integer
`d` strictly below `ord` cannot be divisible by `ord`. Applied with
`d = Δ_C (a,b)`: the note checks `Δ_C < √N / 2` for every block, so if
`ord_N (α) > √N / 2` then `ord ∣ Δ_C` forces `Δ_C = 0`, impossible; and the
gcd of `Δ_C` over the whole tiling at `ρ = 1/3` is 1 for `1009×1013`,
`10007×10009` and `99991×100003` (checked).
OPEN (not proved for every `N`): that the gcd of `Δ_C` over the tiling is 1
(or small) for every `N` / over arbitrary large subsets of blocks. The
integer-exponent refutation (Thms 1–2 above) is unconditional; the mod-`α`
refutation is conditional on this gcd/large-order condition. -/
theorem mod_ord_kills_block {ord d : ℕ} (hd : 0 < d) (hord : d < ord) :
    ¬ ord ∣ d := by
  intro hdvd
  have hle : ord ≤ d := Nat.le_of_dvd hd hdvd
  omega

/-
  Scope claim (note §3.5, §8) — recorded, not formalized: the obstruction is
  pure real analysis (`∂²√(ab)/∂a∂b ≠ 0`), not arithmetic. The mixed second
  difference of `√(ab)` is `≍ 1/√(ab)` while the budget allows `≍ 1/(r√(ab))`,
  a factor `r` too small, on every `2×2` block. Equivalently: the obstruction
  is that `√(ab)` is a *product* of a function of `a` and a function of `b`,
  and the BSGS exponent needs a *sum*. No reparametrisation, restriction,
  averaging, or hypothesis (GRH, divisor bound) changes the mixed partial
  derivative of `√(ab)`. This is a meta-claim about proof methods, not a
  single theorem statement.
-/
