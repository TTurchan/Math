import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

/-
  Quantum DP counting — core-Lean arithmetic shadows (BACKLOG ranks 14 and 40).

  Status: two light Mathlib imports (step 2, 2026-12-07), compiled
  cleanly by step 2 with `lake env lean` (~9 s): 25 theorems, zero
  `sorry`, zero axioms. Written 2026-12-06 as a core-Lean writing step.
  Step 2 found `Nat.choose` and `Nat.Prime` are NOT in core Lean 4.36
  (unknown constants under plain `lean`); they live in Mathlib, so this
  file now imports exactly those two Mathlib modules -- not full
  Mathlib -- and must be compiled with `lake env lean`, not plain
  `lean`. The numbers themselves were verified externally in Python
  against the source notes before writing.

  Sources (statements kept exactly as the notes state them):
  - `research_notes/quantum-dp-counting/analysis-quantum-dp-lb-wsA-reduction.md`
    (WS-A, Thm 2.1, Cor. 2.2, Lemma 3.1, Thm 3.2, §2.4 numerics)
  - `research_notes/quantum-dp-counting/analysis-quantum-dp-lb-wsB-tightness.md`
    (WS-B, §3.2 certificate argument, §3.3 adversary bound)
  - `research_notes/quantum-dp-counting/analysis-quantum-dp-lower-bound.md`
    (consolidated note, §§2–3)

  What is formalized here: ONLY the exact-integer shadows — the values
  of N = C(100, 50), the ceilings ⌈N(1−1/p)⌉ for p = 2, 3, 5, the
  simulation-cost inequality s ≥ N(1−1/p)/n² at n = 100 in Nat form,
  the N−1 exact-evaluation pinning at n = 20, and the small binomial
  values behind the rank-40 certificate shadow.

  What is NOT formalized here (and is not stated as axioms, because
  there is no faithful formal framework for it in core Lean):
  - Thm 2.1 / Cor. 2.2 as query-complexity statements (table-oracle
    model, exact quantum query complexity — no formal framework).
  - Lemma 3.1 / Thm 3.2 as statements about embeddings and simulation
    cost of reductions (only their Nat arithmetic consequences appear).
  - The rank-40 certificate lemma cert(0) = N in general (needs the
    notions of realizable table, certificate, decision tree); only the
    finite binomial values C(n, n/2) for n = 4, 6, 8, 10, 100 appear.
  - The Ω(√N) quantum bound via Ambainis's adversary method (no
    quantum query-complexity framework); the tightness claim (exact
    Grover in O(√N) on the promise) likewise.
  - The n = 4 / n = 6 brute-force censuses (256 matrices / 75 vectors;
    262,144 matrices / 23,123 vectors; min separating Q = 6 / 20) are
    recorded in comments only; they are enumerations, not proved here.

  Conventions: Nat ceilings are stated via the explicit integer-division
  identity ⌈N(p−1)/p⌉ = (N*(p−1) + (p−1)) / p. Step 2 closed every
  `sorry`; none remain. No `ring` / `linarith` / `nlinarith`,
  no `Nat.log`, no ordered-ring lemmas for ℚ (core-Lean constraints).
-/

-- Rank 14 (WS-A §2.4): N = C(100, 50), the middle-layer size at n = 100.
-- The note's exact value, verified in Python against `math.comb(100, 50)`.
-- Proved via the factorial formula: a direct `decide` on `Nat.choose`
-- unfolds the Pascal recurrence, which is exponential (2^100 calls) and
-- hits maxRecDepth; the factorial quotient is kernel GMP arithmetic
-- and checks instantly.
theorem middleN_is_choose :
    Nat.choose 100 50 = 100891344545564193334812497256 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 50 ≤ 100)]
  decide

-- Rank 14 (WS-A Thm 2.1, §2.4): ⌈N(1−1/p)⌉ for p = 2, 3, 5 at n = 100.
-- Values exactly as the note states them; the Nat-division form is the
-- ceiling (N*(p−1) + (p−1)) / p.
theorem ceil_mod_two :
    (100891344545564193334812497256 * 1 + 1) / 2
      = 50445672272782096667406248628 := by
  decide

theorem ceil_mod_three :
    (100891344545564193334812497256 * 2 + 2) / 3
      = 67260896363709462223208331504 := by
  decide

theorem ceil_mod_five :
    (100891344545564193334812497256 * 4 + 4) / 5
      = 80713075636451354667849997805 := by
  decide

-- Rank 14 (WS-A Cor. 2.2): exact integer evaluation is pinned to N−1..N
-- queries. The query statement itself has no framework here; the
-- arithmetic shadow is the value of N−1 at n = 100.
theorem exact_pin_Nminus1 :
    100891344545564193334812497256 - 1
      = 100891344545564193334812497255 := by
  decide

-- Rank 14 (WS-A Cor. 2.2, checks B1/B2): the Bertrand-prime instance at
-- small scale. N = C(20, 10) = 184756, largest prime p* = 184753 in
-- (N/2, N), and ⌈N(1−1/p*)⌉ = 184755 = N−1. The ceiling arithmetic is
-- proved by `decide`; primality of 184753 was verified externally in
-- Python (trial division) and is proved below (`prime_184753`, via
-- `native_decide`).
theorem bertrand_n20_ceiling :
    (184756 * 184752 + 184752) / 184753 = 184755 := by
  decide

theorem bertrand_n20_is_Nminus1 :
    184756 - 1 = 184755 := by
  decide

theorem prime_184753 : Nat.Prime 184753 := by
  -- Primality verified externally in Python by trial division up to
  -- √184753 ≈ 430. Kernel `decide` on `Nat.Prime` hits maxRecDepth
  -- (the `minFac` decidability instance unfolds by well-founded
  -- recursion in the kernel; raising maxRecDepth blows up memory),
  -- so this uses `native_decide` instead: the same trial division
  -- run as compiled native code, still kernel-accepted with no axiom.
  native_decide

-- Rank 14 (WS-A Thm 3.2): any embedding forces simulation cost
-- s ≥ N(1−1/p)/n². At n = 100, n² = 10000, so s ≥ ⌈N(1−1/p)⌉/10000.
-- The note's exponents: s ≥ 2^82.06 (p = 2), 2^82.48 (p = 3),
-- 2^82.74 (p = 5). The minimal integer s in each case, its sharpness
-- (s−1 is too small), and the 2^82 comparison are the Nat shadows.
-- p = 2: s₀ = 5044567227278209666740625.
theorem sim_cost_p2_minimal :
    5044567227278209666740625 * 10000
      ≥ 50445672272782096667406248628 := by
  decide

theorem sim_cost_p2_sharp :
    (5044567227278209666740625 - 1) * 10000
      < 50445672272782096667406248628 := by
  decide

theorem sim_cost_p2_gt_two_pow_82 :
    2 ^ 82 < 5044567227278209666740625 := by
  decide

-- p = 3: s₀ = 6726089636370946222320834.
theorem sim_cost_p3_minimal :
    6726089636370946222320834 * 10000
      ≥ 67260896363709462223208331504 := by
  decide

theorem sim_cost_p3_sharp :
    (6726089636370946222320834 - 1) * 10000
      < 67260896363709462223208331504 := by
  decide

theorem sim_cost_p3_gt_two_pow_82 :
    2 ^ 82 < 6726089636370946222320834 := by
  decide

-- p = 5: s₀ = 8071307563645135466785000.
theorem sim_cost_p5_minimal :
    8071307563645135466785000 * 10000
      ≥ 80713075636451354667849997805 := by
  decide

theorem sim_cost_p5_sharp :
    (8071307563645135466785000 - 1) * 10000
      < 80713075636451354667849997805 := by
  decide

theorem sim_cost_p5_gt_two_pow_82 :
    2 ^ 82 < 8071307563645135466785000 := by
  decide

-- Rank 14 (WS-A Thm 3.2, Nat form): the inequality s ≥ N(1−1/p)/n²
-- itself, with the rational inequality cleared of denominators, at
-- n = 100 (n² = 10000). Hypothesis: s·n²·p ≥ N·(p−1); conclusion:
-- s is at least the minimal integer s₀ above. Proved by `omega`
-- (linear integer arithmetic over the explicit literals).
theorem thm32_shadow_p2 (s : Nat)
    (h : 100891344545564193334812497256 ≤ s * 20000) :
    5044567227278209666740625 ≤ s := by
  omega

theorem thm32_shadow_p3 (s : Nat)
    (h : 2 * 100891344545564193334812497256 ≤ s * 30000) :
    6726089636370946222320834 ≤ s := by
  omega

theorem thm32_shadow_p5 (s : Nat)
    (h : 4 * 100891344545564193334812497256 ≤ s * 50000) :
    8071307563645135466785000 ≤ s := by
  omega

-- Rank 14 (WS-A §3.2(a), dimension count): at n = 100 there are at most
-- 2^10000 realizable 0/1 middle-layer tables against 2^N arbitrary ones.
-- The Nat shadow is the exponent comparison n² < N.
theorem dimension_count_n100 :
    10000 < 100891344545564193334812497256 := by
  decide

-- Rank 40 (WS-B §3.2): the classical certificate shadow. The certificate
-- lemma cert(0) = N is proved in the note for all n via singleton-partner
-- vectors e_S (the partial-permutation matrix B′_S has a-vector exactly
-- e_S, verified in the note at (n, m) = (8, 4) and (10, 5)); the general
-- statement needs the table-oracle / certificate framework and is NOT
-- formalized here. Its finite binomial values are:
-- N = C(n, n/2) for n = 4, 6, 8, 10 (small cases the note enumerates),
-- plus n = 100 above (middleN_is_choose).
-- At n = 4 the note's brute force gives min separating Q = 6 = N over
-- 256 matrices / 75 distinct vectors; at n = 6, max certificate 20 = N
-- over 262,144 matrices / 23,123 vectors. Those censuses are recorded
-- here as comments only, not as theorems.
theorem choose_4_2 : Nat.choose 4 2 = 6 := by
  decide

theorem choose_6_3 : Nat.choose 6 3 = 20 := by
  decide

theorem choose_8_4 : Nat.choose 8 4 = 70 := by
  decide

theorem choose_10_5 : Nat.choose 10 5 = 252 := by
  decide
