/-
  Cogentic deterministic paper (rank 45) + randomized L[1/3, 105] (rank 87).
  Sources: ~/workspace/factoring/analysis-factoring-cheapest-checks.md;
  ~/workspace/factoring/analysis-factoring-eth-cogentic.md.
  Status: DRAFT, step 1 (writing only; nothing compiled; bug-fixing is step 2).
  Mathlib is assumed available for the statements below (`import Mathlib`);
  a Mathlib fetch is running in the background and is assumed NOT to have
  succeeded here, so nothing in this file has been checked against Mathlib.
  Statements are taken from the notes as given; primary sources (Cogentic
  papers) were not re-read. Caveats recorded in LEDGER.md.
  First missing lemma / framework: real log/exp numerics (interval bounds for
  `e ^ ·` and real powers); the paper's definitions (`e (N; a, b)`, `Kidx`,
  `L`-notation) would need to be built as definitions. Cogentic Thm 1.1 is
  UNVERIFIED, so the bound `E [T] ≤ L_N [1/3, 105]` is NOT stated as a theorem
  here — only the arithmetic facts about the paper's claimed constants.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-- Helper: `a ^ (p/q) < b` from the natural-power comparison `a ^ p < b ^ q`.
Proved by raising both sides to the `q`-th real power and using
`Real.rpow_lt_rpow_iff`. -/
private theorem rpow_div_lt_of_pow_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p q : ℕ} (hq : 0 < q) (h : a ^ p < b ^ q) :
    a ^ ((p : ℝ) / q) < b := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have h1 : (a ^ ((p : ℝ) / q)) ^ (q : ℝ) = a ^ p := by
    rw [← Real.rpow_mul (le_of_lt ha), div_mul_cancel₀ _ hq', Real.rpow_natCast]
  have h2 : (a ^ ((p : ℝ) / q)) ^ (q : ℝ) < b ^ (q : ℝ) := by
    rw [h1]
    simp only [Real.rpow_natCast]
    exact h
  exact (Real.rpow_lt_rpow_iff (by positivity) (le_of_lt hb)
    (by exact_mod_cast hq)).mp h2

/-- Helper: `b < a ^ (p/q)` from the natural-power comparison `b ^ q < a ^ p`. -/
private theorem lt_rpow_div_of_lt_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p q : ℕ} (hq : 0 < q) (h : b ^ q < a ^ p) :
    b < a ^ ((p : ℝ) / q) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have h1 : (a ^ ((p : ℝ) / q)) ^ (q : ℝ) = a ^ p := by
    rw [← Real.rpow_mul (le_of_lt ha), div_mul_cancel₀ _ hq', Real.rpow_natCast]
  have h2 : b ^ (q : ℝ) < (a ^ ((p : ℝ) / q)) ^ (q : ℝ) := by
    rw [h1]
    simp only [Real.rpow_natCast]
    exact h
  exact (Real.rpow_lt_rpow_iff (le_of_lt hb) (by positivity)
    (by exact_mod_cast hq)).mp h2

/-- Rank 45, FAIL 1 at RSA-2048 (note §2.2): `ln Kidx = 1539 > 3L^{3/4} = 694`
with `L = ln N = 1419.6` — Steps 1 and 3, which cost `poly (Kidx)`, already
exceed the claimed total runtime `exp (3L^{3/4})`. (Table value `ln Kidx = 1538.8`.) -/
theorem cogentic_kidx_exceeds_runtime :
    3 * (1419.6 : ℝ) ^ ((3 : ℝ) / 4) < 1538.8 := by
  -- `1419.6 ^ (3/4) < 232`, since `1419.6 ^ 3 < 232 ^ 4` (checked by `norm_num`).
  have h : (1419.6 : ℝ) ^ ((3 : ℝ) / 4) < 232 :=
    rpow_div_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  linarith

/-- Rank 45, FAIL 2 at RSA-2048 (note §2.2): the Step-3 guard fails,
`ln (4 · Kidx) = 1540` vs `κ · e (N; 13, 20) = 76.9` — i.e. `4 · Kidx ≤ 2 ^ e13,20`
is false by `~ e ^ 1463`. So Step 3 does not output `M̃` at RSA-2048; it falls
back to trial division up to `N - 1`. -/
theorem cogentic_guard_fails :
    (76.9 : ℝ) < Real.log 4 + 1538.8 := by
  -- `Real.log 4 > 0`, since `4 > 1`.
  have h : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- Rank 45, FAIL 3 at RSA-2048 (note §2.2): `ln M̃ ≤ exp ((ln N) ^ 0.65)`
fails — `ln M̃ ≥ ln Lidx ≈ Kidx ≈ e ^ 1539 ≈ 10 ^ 668` (in nats, i.e. `M̃`
has `~ 10 ^ 668` bits) vs the claimed cap `exp (L ^ 0.65) = e ^ 112 ≈ 10 ^ 48`.
Stated as: the claimed cap exponent `L ^ 0.65 ≈ 112` is far below `ln Kidx`. -/
theorem cogentic_mtilde_cap_fails :
    (1419.6 : ℝ) ^ ((0.65 : ℝ)) < 1538.8 := by
  -- `1419.6 ^ 0.65 = 1419.6 ^ (13/20) < 113`, since `1419.6 ^ 13 < 113 ^ 20`.
  have h : (1419.6 : ℝ) ^ ((13 : ℝ) / 20) < 113 :=
    rpow_div_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have he : (0.65 : ℝ) = 13 / 20 := by norm_num
  rw [he]
  exact lt_trans h (by norm_num)

/-- Rank 45, toy scale (note §2.1): `N = 101 · 103`, `M* = 5100` — the l.c.m.
of the individual orders `[5100, 850, 510, 1275]` of small primes mod `N`. -/
theorem cogentic_toy_mstar :
    ([5100, 850, 510, 1275].foldl Nat.lcm 1) = 5100 := by decide

/-- Rank 45, root cause (note §2.2): §8.2's prose
"`Kidx = exp ((κ + o (1)) L^{0.64} L2)`" has the wrong constant — from the
definition, `ln Kidx ≈ L^{0.64} · ln L / κ`, constant `1 / κ ≈ 1.4427`, not
`κ ≈ 0.6931` (a factor `1 / κ² ≈ 2.08` in the exponent). The guard first passes
only at `ln L ≈ 733` (i.e. `ln N ≈ e ^ 733`); the runtime crossover
(`ln Kidx < 3L^{3/4}`) is at `ln L ≈ 22.5`. -/
theorem one_div_log_two : (1 : ℝ) / Real.log 2 > 1.44 := by
  -- `Real.log 2 < 0.6931471808` (`Real.log_two_lt_d9`), so
  -- `1 / log 2 > 1 / 0.6931471808 ≈ 1.4427 > 1.44`.
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h3 : (1:ℝ) / 0.6931471808 < 1 / Real.log 2 :=
    one_div_lt_one_div_of_lt h2 hlt
  have h4 : (1.44:ℝ) < 1 / 0.6931471808 := by norm_num
  linarith

/-- Rank 87, phase budget (note §4.4): one outer phase costs `≤ 37` (setup)
plus the M_cap budget `21.15` plus the recursive-call cost `104 · 2 ^ (-1/3)
= 82.56` (coordinator's recomputation: `82.5449`); `21.15 + 82.56 = 103.71
< 104 < 105`. (The note's §6.2 table records `103.69` in one place vs `103.71`
in §4.4; both are as the note states them in the two places.) -/
theorem cogentic_phase_budget :
    (21.15 : ℝ) + 104 * (2 : ℝ) ^ ((-1 : ℝ) / 3) < 104 := by
  -- `2 ^ (1/3) > 1.256`, since `1.256 ^ 3 < 2`; hence `2 ^ (-1/3) < 1/1.256`
  -- and `104 * (1/1.256) ≈ 82.80`, so the sum is `< 21.15 + 82.85 < 104`.
  have h23 : (1.256 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    lt_rpow_div_of_lt_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hneg : (2 : ℝ) ^ ((-1 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [show ((-1 : ℝ) / 3) = -((1 : ℝ) / 3) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  rw [hneg]
  have h4 : ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ < 1 / 1.256 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1.256) h23
  have h5 : (104 : ℝ) * (1 / 1.256) < 82.85 := by norm_num
  linarith

/-- Rank 87, fixed point (note §4.4, §9): the recursion contracts an induction
constant `c` to `c · 2 ^ (-1/3) ≈ 0.7937 c` per recursive call while each outer
phase adds the M_cap budget of 21.15. Closed form: `c* = 21.15 / (1 - 2 ^ (-1/3))
= 102.52` (coordinator's recomputation: `102.5209`). 105 is that fixed point
plus 2.48 units of rounding slack. -/
theorem cogentic_fixed_point :
    (102.52 : ℝ) < (21.15 : ℝ) / (1 - (2 : ℝ) ^ ((-1 : ℝ) / 3)) ∧
    (21.15 : ℝ) / (1 - (2 : ℝ) ^ ((-1 : ℝ) / 3)) < 102.53 := by
  -- Pin `2 ^ (-1/3)` in `(0.793699, 0.79371)` via the cube bounds
  -- `2 * 0.793699 ^ 3 < 1 < 2 * 0.79371 ^ 3` on `2 ^ (1/3)`, then divide.
  have hneg : (2 : ℝ) ^ ((-1 : ℝ) / 3) = 1 / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show ((-1 : ℝ) / 3) = -((1 : ℝ) / 3) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_eq_one_div]
  have hypos : (0:ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hy_hi : (2 : ℝ) ^ ((1 : ℝ) / 3) < 1 / 0.793699 := by
    apply rpow_div_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    rw [one_div, inv_pow]
    norm_num
  have hlo : (0.793699 : ℝ) < (2 : ℝ) ^ ((-1 : ℝ) / 3) := by
    rw [hneg, ← one_div_one_div (0.793699 : ℝ)]
    exact one_div_lt_one_div_of_lt hypos hy_hi
  have hy_lo : (1 : ℝ) / 0.79371 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    apply lt_rpow_div_of_lt_pow (by norm_num) (by norm_num) (by norm_num)
    rw [one_div, inv_pow]
    norm_num
  have hhi : (2 : ℝ) ^ ((-1 : ℝ) / 3) < 0.79371 := by
    rw [hneg, ← one_div_one_div (0.79371 : ℝ)]
    exact one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1 / 0.79371) hy_lo
  have h1x : (0:ℝ) < 1 - (2 : ℝ) ^ ((-1 : ℝ) / 3) := by linarith
  constructor
  · rw [lt_div_iff₀ h1x]
    linarith
  · rw [div_lt_iff₀ h1x]
    linarith

/-- Rank 87, never beats NFS (note §4.4, §0): the log-ratio
`(105 - 1.923) · Λ_{1/3} (N)` is positive and strictly increasing in `N`, so
`L [1/3, 105]` never beats `L [1/3, 1.923]` at any size. At `N = 2 ^ 2048`
the ratio is `2 ^ 6265.2` (`Λ_{1/3} (2 ^ 2048) ≈ 42.13`; NFS at RSA-2048
`≈ 2 ^ 117` operations, the Cogentic bound `≈ 2 ^ 6382`). Stated as the bit
figure: `((105 - 1.923) * 42.13) / log 2` lies in `(6265, 6266)`. -/
theorem cogentic_never_beats_nfs :
    (6265 : ℝ) < ((105 - 1.923) * 42.13) / Real.log 2 ∧
    ((105 - 1.923) * 42.13) / Real.log 2 < 6266 := by
  -- `(105 - 1.923) * 42.13 = 4342.63401` nats; divide by
  -- `0.6931471803 < log 2 < 0.6931471808` (`Real.log_two_gt_d9` /
  -- `Real.log_two_lt_d9`).
  have h2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgt : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ h2pos]
    linarith
  · rw [div_lt_iff₀ h2pos]
    linarith

/-
  Conclusions (note §0, §2.2) — recorded, not formalized: Thms 1.1 and 1.3 as
  stated (all `N`, fixed constants) are not established by the proof as written.
  The asymptotic claim would only follow for `ln N ≳ e ^ 733` — a threshold the
  paper never computes. Caveats: (i) the `M̃` mechanism is NOT shown circular —
  the flaw is in the quantitative accounting, not the mechanism; (ii) the
  algorithm still always outputs a correct divisor (via trial-division fallback)
  — the failure is of the claimed time/size bounds; (iii) Lemma 11.1 was
  verified at toy scale only (`N = 101·103`); (iv) Props 9.3/10.1, Lemmas
  7.4/7.5/8.2(2)–(3), and Part I Lemmas 3.1/4.2/5.1/6.3/6.4 were NOT re-derived.
  For rank 87: Cogentic Thm 1.1 is UNVERIFIED (no peer review, no independent
  mathematical verification, zero Lean files in the repo); the whole constant
  computation above is conditional on it. The bound is a limsup statement about
  the leading term only; no stated finite range, no exhibited threshold `N₀`.
-/
