/-
  DRAFT — DLP ∉ AC⁰; every fixed DLP bit has Ω(n) sensitivity
  (BACKLOG rank 9, (b)).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Mathlib is assumed UNAVAILABLE here; do NOT build or load this file
  until approval is given for processing the Mathlib snapshot.
  It is a text draft only: no Lean process has touched it.

  Sources: `~/workspace/bqp-bpp/analysis-dlp-ac0.md` (collation §§26, 27,
  31) and `~/workspace/bqp-bpp/analysis-dlp-every-bit-sensitivity.md`,
  proved 2026-11-20 (literature + assembly here).

  THE AC⁰ FRAMEWORK GAP, STATED EXPLICITLY: Mathlib has essentially no
  complexity-class framework — no Boolean circuits, no AC⁰, no
  depth/size, no Linial–Mansour–Nisan tail bound, no Boppana bound.
  This file therefore does NOT define circuits. It takes an opaque
  predicate `Computes d s f` ("f is computed by some Boolean circuit
  of depth d and size s") as a hypothesis binder in the theorems that
  need it, states Boppana's influence bound as a conditional theorem
  about that predicate, and states the size lower bound as a
  conditional conclusion. Turning `Computes` into a real definition
  (a circuit model + the LMN / Håstad switching lemma) is the
  framework work that has to happen before any of this compiles to a
  real theorem.

  FIRST MISSING LEMMAS: (1) the Weil character-sum bound (CS00) —
  the two-point Legendre correlation bound, stated below as
  `weil_two_point_legendre`; (2) the Boppana bound as a citable lemma,
  stated below as `boppana_bound`. Both are sorry + TODO.

  STEP 4 (2026-12-10): both of these were FALSE as first stated —
  see `weil_two_point_legendre_counterexample` (the constant
  character) and `boppana_bound_counterexample` (s = 0). The Weil
  statement now carries a nontriviality hypothesis and is still
  sorry (the real Weil bound is unproved here); the Boppana
  statement now requires 1 ≤ s and is proved, but only in the weak
  n-dependent form — see its comment; the real Boppana content
  (C depending on d only) is still framework-blocked.

  CAVEAT from the BACKLOG: CS00 Thm 5/6 was NOT read in the original
  work — the sensitivity statement is taken from the CS00 abstract and
  from Liu–Zhang 2016, Prop. 1.1. Verify against the original before
  treating Lemma A as cited. Growing j (j → ∞ with n) is OPEN, not
  proved: the influence / AC⁰ conclusion for growing j is not claimed
  anywhere in this file; every every-bit statement fixes j.

  What this does NOT give: nothing toward AC⁰[q] (Boppana's influence
  bound is false for AC⁰[2] — parity has influence n and is in
  AC⁰[2]), nothing toward P ≠ NP, DLP ∉ BPP, or BPP < BQP: AC⁰ ⊊ P,
  and a poly-time DLP algorithm could live in P ∖ AC⁰.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/- The integer represented by a bit-vector, little-endian. -/
noncomputable def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

/- The quadratic-residuosity bit: B_p(x) is true iff the integer
   represented by x is a quadratic residue mod p. The x = 0 point is
   a convention (0 is neither residue nor non-residue); the DLP
   circuit need only be correct on x ≠ 0, and a circuit differing from
   B_p at u = 0 alone has influence differing by at most 2n/2^n,
   negligible against Ω(n). -/
open Classical in
noncomputable def qrBit (p n : ℕ) (x : Fin n → Bool) : Bool :=
  if (∃ y : ZMod p, y ^ 2 = (bitsToNat x : ZMod p)) then true else false

/- Flipping the i-th bit of a bit-vector. -/
noncomputable def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Fin n → Bool :=
  Function.update x i (!x i)

/- Influence of coordinate i: the probability over uniform x that
   flipping bit i changes the value of f. -/
noncomputable def influence {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) : ℝ :=
  (∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then (1 : ℝ) else 0) /
    (2 : ℝ) ^ n

/- Total influence (average sensitivity): I(f) = ∑_i Inf_i(f)
   = ∑_S |S| f̂(S)^2. -/
noncomputable def totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ℝ :=
  ∑ i : Fin n, influence f i

/- The j-th bit of the discrete log: (ind_g(u) / 2^j) mod 2, where
   `dlog` is the discrete-log function for the primitive root g
   (taken as a hypothesis binder in the theorems, not defined here).
   j = 0 is the least significant bit, i.e. the QR bit. -/
noncomputable def dlogBit (dlog : ℕ → ℕ) (j u : ℕ) : Bool :=
  (dlog u / 2 ^ j) % 2 = 1

noncomputable def dlogBitCube (p n : ℕ) (dlog : ℕ → ℕ) (j : ℕ)
    (x : Fin n → Bool) : Bool :=
  dlogBit dlog j (bitsToNat x)

/- Lemma (CS00 Weil input) — the FIRST MISSING LEMMA (number-theoretic
   half). The two-point Legendre correlation is O(p^(-1/2) log p):
   for every fixed a ≠ 0, the character sum ∑_u chi(u) chi(u+a) is
   O(√p log p). Stated with an existential constant C, since the
   source note gives the shape O(p^(-1/2) log p), not a constant.
   This is the only place number theory enters; everything after it
   is pure Boolean Fourier analysis.

   STEP 4 (2026-12-10): the original statement (without
   `hχnontriv`) is FALSE — see
   `weil_two_point_legendre_counterexample` below. The constant
   character χ ≡ 1 on F_p^* satisfies multiplicativity, |χ| ≤ 1
   and χ 0 = 0, but its two-point sum is p - 2, which outgrows
   C * √p * (1 + log p) for large p. The minimal repair is the
   nontriviality hypothesis `hχnontriv` (∃ v, χ v = -1): with
   values in ℤ, a nontrivial multiplicative χ is the Legendre
   character, and the restated bound is the true Weil bound
   (in fact ≤ √p, no log factor needed). It is still unproved here:
   Mathlib has no Weil bound for character sums. -/
theorem weil_two_point_legendre :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [NeZero p] (hp : Nat.Prime p)
      (χ : ZMod p → ℤ) (hχ0 : χ 0 = 0)
      (hχmul : ∀ a b : ZMod p, χ (a * b) = χ a * χ b)
      (hχabs : ∀ v : ZMod p, |χ v| ≤ 1)
      (hχnontriv : ∃ v : ZMod p, χ v = -1)
      (a : ZMod p) (ha : a ≠ 0),
      |∑ u : ZMod p, (χ u : ℝ) * (χ (u + a) : ℝ)| ≤
        C * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  -- TODO (step 2): Weil bound for the two-point character sum
  -- (Jacobsthal / Weil); Mathlib has no Weil bound for character sums.
  -- The constant C is existential here and must be pinned down from
  -- Coppersmith–Shparlinski 2000, Thm 5/6 (not read in the original).
  sorry -- TODO (step 2): see the comment directly above

/- The original `weil_two_point_legendre` (without nontriviality)
   is FALSE. The constant character χ ≡ 1 on F_p^* satisfies every
   hypothesis, but its two-point sum at a = 1 is exactly p - 2,
   which exceeds C * √p * (1 + log p) for any prime
   p ≥ (4C + 2)^4 (with r = p^(1/4): log p ≤ 4(r - 1), so the right
   side is ≤ 4C r^3, while p - 2 = r^4 - 2 ≥ 16 + 4C r^3 - 2). -/
theorem weil_two_point_legendre_counterexample :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [NeZero p] (hp : Nat.Prime p)
      (χ : ZMod p → ℤ) (hχ0 : χ 0 = 0)
      (hχmul : ∀ a b : ZMod p, χ (a * b) = χ a * χ b)
      (hχabs : ∀ v : ZMod p, |χ v| ≤ 1)
      (a : ZMod p) (ha : a ≠ 0),
      |∑ u : ZMod p, (χ u : ℝ) * (χ (u + a) : ℝ)| ≤
        C * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  rintro ⟨C, hC0, h⟩
  -- Pick a prime p with (p : ℝ) ≥ (4 * C + 2) ^ 4.
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes (⌈(4 * C + 2) ^ 4⌉₊ + 1)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hpR : (4 * C + 2) ^ 4 ≤ (p : ℝ) := by
    have h1 : ((⌈(4 * C + 2) ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast hpge
    have h2 : (4 * C + 2) ^ 4 ≤ (⌈(4 * C + 2) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    push_cast at h1
    linarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  -- The constant character χ ≡ 1 off 0 satisfies the hypotheses.
  have hχ0 : (fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) 0 = 0 := by simp
  have hχmul : ∀ a b : ZMod p,
      (fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) (a * b) =
        (fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) a *
          (fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) b := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp [ha, hb, hab]
  have hχabs : ∀ v : ZMod p,
      |(fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) v| ≤ 1 := by
    intro v
    by_cases hv : v = 0 <;> simp [hv]
  have hbound := h p hp (fun v : ZMod p => if v = 0 then (0 : ℤ) else 1)
    hχ0 hχmul hχabs 1 one_ne_zero
  -- The two-point sum for this χ at a = 1 is exactly p - 2.
  have h01 : (0 : ZMod p) ≠ -1 := by
    intro hc
    have h2 : (-(0 : ZMod p)) = (-(-1 : ZMod p)) := congrArg Neg.neg hc
    simp only [neg_zero, neg_neg] at h2
    exact one_ne_zero h2.symm
  have hterm : ∀ u : ZMod p,
      (((if u = 0 then (0 : ℤ) else 1) : ℤ) : ℝ) *
        (((if u + 1 = 0 then (0 : ℤ) else 1) : ℤ) : ℝ) =
        if u = 0 ∨ u = -1 then (0 : ℝ) else 1 := by
    intro u
    by_cases h0 : u = 0
    · simp [h0]
    · by_cases h1 : u = -1
      · have hu1 : u + 1 = 0 := by rw [h1]; simp
        simp [h0, h1, hu1]
      · have hu1 : u + 1 ≠ 0 := by
          intro hc
          exact h1 (eq_neg_of_add_eq_zero_left hc)
        simp [h0, h1, hu1]
  have hstep : ∀ u : ZMod p,
      (if u = 0 ∨ u = -1 then (0 : ℝ) else 1) =
        1 - (if u = 0 ∨ u = -1 then (1 : ℝ) else 0) := by
    intro u
    split_ifs <;> norm_num
  have hcard : (Finset.univ.filter
      (fun u : ZMod p => u = 0 ∨ u = -1)).card = 2 := by
    have hset : Finset.univ.filter (fun u : ZMod p => u = 0 ∨ u = -1) =
        {0, -1} := by
      ext u
      simp
    rw [hset, Finset.card_pair h01]
  have hsum : ∑ u : ZMod p,
      ((fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) u : ℝ) *
        ((fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) (u + 1) : ℝ) =
      (p : ℝ) - 2 := by
    calc ∑ u : ZMod p,
          ((fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) u : ℝ) *
            ((fun v : ZMod p => if v = 0 then (0 : ℤ) else 1) (u + 1) : ℝ)
        = ∑ u : ZMod p, (if u = 0 ∨ u = -1 then (0 : ℝ) else 1) :=
          Finset.sum_congr rfl fun u _ => hterm u
      _ = ∑ u : ZMod p,
            (1 - (if u = 0 ∨ u = -1 then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun u _ => hstep u
      _ = (p : ℝ) - 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole,
            Finset.card_univ, ZMod.card, hcard]
          simp [nsmul_eq_mul]
  rw [hsum] at hbound
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2)] at hbound
  -- Asymptotic estimate with r = p ^ (1/4).
  set r : ℝ := (p : ℝ) ^ ((1 : ℝ) / 4) with hrdef
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrpos : 0 < r := Real.rpow_pos_of_pos hppos _
  have hr4 : r ^ 4 = (p : ℝ) := by
    rw [hrdef, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hppos),
      show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hr2 : r ^ 2 = Real.sqrt (p : ℝ) := by
    rw [hrdef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hppos),
      show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hlog : Real.log (p : ℝ) ≤ 4 * (r - 1) := by
    have h1 : Real.log (p : ℝ) = 4 * Real.log r := by
      rw [← hr4, Real.log_pow]
      norm_num
    have h2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrpos
    linarith
  have h1log : 1 + Real.log (p : ℝ) ≤ 4 * r := by linarith
  have hrbig : 4 * C + 2 ≤ r := by
    by_contra hlt
    rw [not_le] at hlt
    have hpow : r ^ 4 < (4 * C + 2) ^ 4 :=
      pow_lt_pow_left₀ hlt (le_of_lt hrpos) (by norm_num)
    rw [hr4] at hpow
    linarith [hpR, hpow]
  have hr2ge : (2 : ℝ) ≤ r := by linarith [hrbig, hC0]
  have hr3 : (8 : ℝ) ≤ r ^ 3 := by
    have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr2ge 3
    norm_num at hle
    exact hle
  have h16 : (16 : ℝ) ≤ r ^ 3 * (r - 4 * C) := by
    have h1 : (2 : ℝ) ≤ r - 4 * C := by linarith
    have h2 : (0 : ℝ) ≤ r ^ 3 := by positivity
    calc (16 : ℝ) = 8 * 2 := by norm_num
      _ ≤ r ^ 3 * (r - 4 * C) := mul_le_mul hr3 h1 (by norm_num) h2
  have hr4eq : r ^ 4 = r ^ 3 * (r - 4 * C) + 4 * C * r ^ 3 := by ring
  have hle : C * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) ≤
      4 * C * r ^ 3 := by
    rw [← hr2]
    calc C * r ^ 2 * (1 + Real.log (p : ℝ))
        ≤ C * r ^ 2 * (4 * r) :=
          mul_le_mul_of_nonneg_left h1log (by positivity)
      _ = 4 * C * r ^ 3 := by ring
  have hfinal : (p : ℝ) - 2 > 4 * C * r ^ 3 := by
    rw [← hr4]
    linarith [hr4eq, h16]
  linarith [hbound, hle, hfinal]

/- Lemma A (Coppersmith–Shparlinski 2000, via Weil character sums;
   restated Liu–Zhang 2016, Prop. 1.1): the least significant bit of
   the discrete log has average sensitivity ≥ (½ - o(1)) n. In
   particular I(B) = Ω(n): each coordinate has influence ≈ ½.
   The influence of coordinate i is ½ - ½ E_u[chi(u) chi(u ± 2^i)],
   and the correlation is controlled by the Weil bound above.
   Also in CS00: the sparsity bound spr(B) ≥ 2^(-3/2) p^(1/4)
   (log2 p)^(-1/2) - 1; sparsity alone does not give an AC⁰ lower
   bound, so it is not formalised here. -/
theorem lemmaA_lsb_sensitivity :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ), n ≥ N → ∀ (p : ℕ),
      Nat.Prime p → 2 ^ n ≤ p ∧ p < 2 ^ (n + 1) →
      ((1 / 2 - ε) : ℝ) * n ≤ totalInfluence (qrBit p n) := by
  -- TODO (step 2): needs weil_two_point_legendre above plus the
  -- bit-flip vs fixed-shift transfer (CS00/P1): flipping bit i replaces
  -- u by u ± 2^i, and the per-coordinate influence is
  -- 1/2 - (1/2) E_u[chi(u) chi(u ± 2^i)]. The transfer is cited from
  -- CS00/P1, not re-derived here.
  sorry -- TODO (step 2): see the comment directly above

/- Total influence is at most n: each coordinate has influence ≤ 1
   (the count of x with a flip is at most the number 2^n of x's). -/
private theorem influence_le_one {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) : influence f i ≤ 1 := by
  rw [influence, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  calc (∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then (1 : ℝ) else 0)
      ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs <;> norm_num
    _ = (2 : ℝ) ^ n := by simp

private theorem totalInfluence_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence f ≤ (n : ℝ) := by
  rw [totalInfluence]
  calc (∑ i : Fin n, influence f i)
      ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => influence_le_one f i
    _ = (n : ℝ) := by simp

/- Lemma B (Boppana 1997, from Linial–Mansour–Nisan 1993): AC⁰
   functions have low influence. If f is computed by a Boolean
   circuit of depth d and size s, then I(f) ≤ O(log^(d-1) s); in
   particular for s = poly(n) and d = O(1), I(f) = O(polylog n).
   The engine is Håstad's switching lemma: under a random restriction
   an AC⁰ circuit collapses to a shallow decision tree, hence to a
   low-degree polynomial, hence its Fourier mass concentrates on low
   degrees. `Computes` is the opaque circuit predicate (see header);
   the constant C depends on d only.

   STEP 4 (2026-12-10): the original statement (with no lower bound
   on s) is FALSE — see `boppana_bound_counterexample` below (s = 0
   gives log 1 = 0, so the right side is 0, while the QR bit mod 5
   has total influence exactly 1). The minimal repair is the
   hypothesis `1 ≤ s` (every real circuit has size ≥ 1).
   WARNING: the repaired statement as written is provable by the
   trivial bound totalInfluence f ≤ n (C is allowed to depend on n
   here, since n is fixed before ∃ C), so this proof is NOT the real
   Boppana bound — the real content (C depending on d only, uniform
   in n, via LMN / Håstad) is still framework-blocked, exactly as the
   header says. The downstream size lower bounds take the Boppana
   hypothesis as a premise and are unaffected. -/
theorem boppana_bound {n : ℕ} (d : ℕ)
    (Computes : ℕ → ℕ → ((Fin n → Bool) → Bool) → Prop) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin n → Bool) → Bool),
      1 ≤ s → Computes d s f →
        totalInfluence f ≤ C * (Real.log (s + 1)) ^ (d - 1) := by
  -- Repaired form (see comment above): proved by the trivial bound
  -- totalInfluence f ≤ n, using log (s + 1) ≥ log 2 for s ≥ 1.
  -- This is the weak, n-dependent form only.
  refine ⟨((n : ℝ) + 1) / (Real.log 2) ^ (d - 1),
    div_pos (by positivity) (pow_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) _), ?_⟩
  intro s f hs1 _
  have hlog2 : (0 : ℝ) < Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have h2le : (2 : ℝ) ≤ (s : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hmono : (Real.log 2) ^ (d - 1) ≤ (Real.log ((s : ℝ) + 1)) ^ (d - 1) :=
    pow_le_pow_left₀ (le_of_lt hlog2)
      (Real.log_le_log (by norm_num) h2le) _
  calc totalInfluence f ≤ (n : ℝ) := totalInfluence_le f
    _ ≤ ((n : ℝ) + 1) / (Real.log 2) ^ (d - 1) * (Real.log 2) ^ (d - 1) := by
        rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hlog2 _))]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith
    _ ≤ ((n : ℝ) + 1) / (Real.log 2) ^ (d - 1) *
          (Real.log ((s : ℝ) + 1)) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/- Step 4 (2026-12-10): the two size-lower-bound theorems below were FALSE
   as first stated — with `s ≥ exp(...)` instead of `s + 1 ≥ exp(...)`.
   Counterexample (both theorems): n = 2, d = 2, p = 5, s = 1, with
   `Computes` true only at (s = 1, f = the bit function). Then the
   sensitivity hypothesis holds (total influence is exactly 1, proved
   below by a 4-point computation: flipping bit 0 never changes the
   QR bit, flipping bit 1 always does), the Boppana hypothesis holds
   with C = 2 (since 1 ≤ 2 * log 2), but no c > 0 satisfies
   1 ≥ exp(c * 2) > 1. The proved form below is the minimal repair:
   `s + 1 ≥ exp(...)`, i.e. the same bound up to the inessential +1
   (s + 1 = exp(log(s+1))). The two counterexample theorems are
   `dlp_ac0_size_lower_bound_counterexample` and
   `every_bit_ac0_lower_bound_counterexample`. -/

private theorem qrBit_true_of {p n : ℕ} {x : Fin n → Bool}
    (h : ∃ y : ZMod p, y ^ 2 = (bitsToNat x : ZMod p)) : qrBit p n x = true := by
  simp [qrBit, h]

private theorem qrBit_false_of {p n : ℕ} {x : Fin n → Bool}
    (h : ¬ ∃ y : ZMod p, y ^ 2 = (bitsToNat x : ZMod p)) : qrBit p n x = false := by
  simp [qrBit, h]

private theorem bits00 : bitsToNat ![false, false] = 0 := by
  simp [bitsToNat, Fin.sum_univ_two]
private theorem bits10 : bitsToNat ![true, false] = 1 := by
  simp [bitsToNat, Fin.sum_univ_two]
private theorem bits01 : bitsToNat ![false, true] = 2 := by
  simp [bitsToNat, Fin.sum_univ_two]
private theorem bits11 : bitsToNat ![true, true] = 3 := by
  simp [bitsToNat, Fin.sum_univ_two]

/- The QR bit mod 5 on the 2-bit cube: u = 0, 1 are residues, u = 2, 3 are not. -/
private theorem qr00 : qrBit 5 2 ![false, false] = true := qrBit_true_of ⟨0, by decide⟩
private theorem qr10 : qrBit 5 2 ![true, false] = true := by
  apply qrBit_true_of
  show ∃ y : ZMod 5, y ^ 2 = ((1 : ℕ) : ZMod 5)
  exact ⟨1, by decide⟩
private theorem qr01 : qrBit 5 2 ![false, true] = false := by
  apply qrBit_false_of
  show ¬ ∃ y : ZMod 5, y ^ 2 = ((2 : ℕ) : ZMod 5)
  decide
private theorem qr11 : qrBit 5 2 ![true, true] = false := by
  apply qrBit_false_of
  show ¬ ∃ y : ZMod 5, y ^ 2 = ((3 : ℕ) : ZMod 5)
  decide

private theorem sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, g x) =
      g ![false, false] + g ![true, false] + g ![false, true] + g ![true, true] := by
  rw [show (Finset.univ : Finset (Fin 2 → Bool)) =
    {![false, false], ![true, false], ![false, true], ![true, true]} from by decide]
  simp [Finset.sum_insert, Finset.sum_singleton]
  ring

private theorem flip0 (a b : Bool) :
    flipBit ![a, b] (0 : Fin 2) = ![!a, b] := by ext i; fin_cases i <;> simp [flipBit]
private theorem flip1 (a b : Bool) :
    flipBit ![a, b] (1 : Fin 2) = ![a, !b] := by ext i; fin_cases i <;> simp [flipBit]

private theorem qrBit_flip0 (x : Fin 2 → Bool) :
    qrBit 5 2 x = qrBit 5 2 (flipBit x (0 : Fin 2)) := by
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> simp
  rw [hx]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [flip0, qr00, qr10, qr01, qr11]

private theorem qrBit_flip1_ne (x : Fin 2 → Bool) :
    qrBit 5 2 x ≠ qrBit 5 2 (flipBit x (1 : Fin 2)) := by
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> simp
  rw [hx]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [flip1, qr00, qr10, qr01, qr11]

/- If flipping coordinate 0 never changes f and flipping coordinate 1
   always changes f, the total influence is exactly 1. -/
private theorem totalInfluence_eq_one_of_flip {f : (Fin 2 → Bool) → Bool}
    (h0 : ∀ x, f x = f (flipBit x (0 : Fin 2)))
    (h1 : ∀ x, f x ≠ f (flipBit x (1 : Fin 2))) :
    totalInfluence f = 1 := by
  have s0 : ∀ x, (if f x ≠ f (flipBit x (0 : Fin 2)) then (1 : ℝ) else 0) = 0 :=
    fun x => by simp [h0 x]
  have s1 : ∀ x, (if f x ≠ f (flipBit x (1 : Fin 2)) then (1 : ℝ) else 0) = 1 :=
    fun x => by simp [h1 x]
  rw [totalInfluence, Fin.sum_univ_two]
  have e0 : influence f (0 : Fin 2) = 0 := by
    rw [influence, sum_fin2_bool]; simp only [s0]; norm_num
  have e1 : influence f (1 : Fin 2) = 1 := by
    rw [influence, sum_fin2_bool]; simp only [s1]; norm_num
  rw [e0, e1]; norm_num

theorem totalInfluence_qrBit_5_2 : totalInfluence (qrBit 5 2) = 1 :=
  totalInfluence_eq_one_of_flip qrBit_flip0 qrBit_flip1_ne

/- The original `boppana_bound` (with no lower bound on s) is FALSE.
   At n = 2, d = 2, with `Computes` identically true and s = 0: the
   right side is C * (log 1)^1 = 0, but the QR bit mod 5 has total
   influence exactly 1 (above). The repaired form requires 1 ≤ s. -/
theorem boppana_bound_counterexample :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin 2 → Bool) → Bool),
      (fun _ _ _ => True) 2 s f →
        totalInfluence f ≤ C * (Real.log (s + 1)) ^ (2 - 1) := by
  rintro ⟨C, _hC0, h⟩
  have h0 := h 0 (qrBit 5 2) trivial
  rw [totalInfluence_qrBit_5_2] at h0
  simp only [Nat.cast_zero, zero_add, Real.log_one, Nat.reduceSub, pow_one,
    mul_zero] at h0
  norm_num at h0

/- The shared real-analysis core of both size lower bounds, in the
   repaired `s + 1 ≥ exp(...)` form: from I(f) ≥ (2/5) n and
   I(f) ≤ C * log(s+1)^(d-1) one gets log(s+1) ≥ ((2/5)/C)^(1/(d-1)) *
   n^(1/(d-1)), and s + 1 = exp(log(s+1)). -/
private theorem ac0_lower_bound_of_sensitivity {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (f : (Fin n → Bool) → Bool)
    (Computes : ℕ → ℕ → ((Fin n → Bool) → Bool) → Prop)
    (hSens : (2 / 5 : ℝ) * n ≤ totalInfluence f)
    (hBop : ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f' : (Fin n → Bool) → Bool),
      Computes d s f' →
        totalInfluence f' ≤ C * (Real.log (s + 1)) ^ (d - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, Computes d s f →
      (s : ℝ) + 1 ≥ Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  obtain ⟨C, hC0, hBop⟩ := hBop
  have he : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
  refine ⟨((2 / 5 : ℝ) / C) ^ ((1 : ℝ) / ((d : ℝ) - 1)),
    Real.rpow_pos_of_pos (div_pos (by norm_num) hC0) _, ?_⟩
  intro s hs
  have hI := hBop s f hs
  set L : ℝ := Real.log ((s : ℝ) + 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (s : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (s : ℝ) := by positivity
      linarith
    exact this)
  have hbase : (0 : ℝ) ≤ (2 / 5 : ℝ) / C := le_of_lt (div_pos (by norm_num) hC0)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  set c : ℝ := ((2 / 5 : ℝ) / C) ^ ((1 : ℝ) / ((d : ℝ) - 1)) with hc
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) with ht
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos (by norm_num) hC0) _
  have ht0 : 0 ≤ t := Real.rpow_nonneg hn0 _
  have hct : c * t ≤ L := by
    by_contra hlt
    rw [not_le] at hlt
    have hpow : (c * t) ^ ((d : ℝ) - 1) = (2 / 5 : ℝ) / C * (n : ℝ) := by
      rw [Real.mul_rpow (le_of_lt hc0) ht0]
      have hce : c ^ ((d : ℝ) - 1) = (2 / 5 : ℝ) / C := by
        rw [hc, ← Real.rpow_mul hbase]
        rw [div_mul_cancel₀ _ (ne_of_gt he)]
        exact Real.rpow_one _
      have hte : t ^ ((d : ℝ) - 1) = (n : ℝ) := by
        rw [ht, ← Real.rpow_mul hn0]
        rw [div_mul_cancel₀ _ (ne_of_gt he)]
        exact Real.rpow_one _
      rw [hce, hte]
    have hlt2 : L ^ ((d : ℝ) - 1) < (c * t) ^ ((d : ℝ) - 1) :=
      Real.rpow_lt_rpow hL0 hlt he
    have hLn : L ^ (d - 1) = L ^ ((d : ℝ) - 1) := by
      rw [← hcast, Real.rpow_natCast]
    rw [hpow, ← hLn] at hlt2
    have : C * L ^ (d - 1) < (2 / 5 : ℝ) * (n : ℝ) := by
      have h2 : C * L ^ (d - 1) < C * ((2 / 5 : ℝ) / C * (n : ℝ)) :=
        mul_lt_mul_of_pos_left hlt2 hC0
      have h3 : C * ((2 / 5 : ℝ) / C * (n : ℝ)) = (2 / 5 : ℝ) * (n : ℝ) := by
        field_simp
      rwa [h3] at h2
    linarith [hI, hSens, this]
  calc Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
      ≤ Real.exp L := Real.exp_le_exp.mpr hct
    _ = (s : ℝ) + 1 := Real.exp_log (by
        have : (0 : ℝ) ≤ (s : ℝ) := by positivity
        linarith)

/- The original `dlp_ac0_size_lower_bound` (with `s ≥ exp(...)`) is FALSE.
   At n = 2, d = 2, p = 5, s = 1, `Computes` true only at (s = 1, f = B₅):
   the sensitivity hypothesis holds (total influence = 1 ≥ 4/5), the
   Boppana hypothesis holds with C = 2 (1 ≤ 2 * log 2), but no c > 0 has
   1 ≥ exp(c * 2). -/
theorem dlp_ac0_size_lower_bound_counterexample :
    ∃ (Computes : ℕ → ℕ → ((Fin 2 → Bool) → Bool) → Prop),
      (2 / 5 : ℝ) * 2 ≤ totalInfluence (qrBit 5 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin 2 → Bool) → Bool),
        Computes 2 s f →
          totalInfluence f ≤ C * (Real.log (s + 1)) ^ (2 - 1)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, Computes 2 s (qrBit 5 2) →
        (s : ℝ) ≥ Real.exp (c * (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) := by
  refine ⟨fun _ s f => s = 1 ∧ f = qrBit 5 2, ?_, ?_, ?_⟩
  · rw [totalInfluence_qrBit_5_2]; norm_num
  · refine ⟨2, by norm_num, ?_⟩
    intro s f h
    have h' : s = 1 ∧ f = qrBit 5 2 := h
    obtain ⟨rfl, rfl⟩ := h'
    rw [totalInfluence_qrBit_5_2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_one]
    rw [show ((1 : ℝ) + 1) = 2 by norm_num]
    have hlog := Real.log_two_gt_d9
    linarith
  · rintro ⟨c, hc0, hc⟩
    have h1 := hc 1 (show (1 : ℕ) = 1 ∧ qrBit 5 2 = qrBit 5 2 from ⟨rfl, rfl⟩)
    have hexp : (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - 1)) = 2 := by
      rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
    rw [hexp] at h1
    have hlt : (1 : ℝ) < Real.exp (c * 2) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    rw [Nat.cast_one] at h1
    linarith

/- The discrete log base 2 mod 5 (2 is a primitive root mod 5), with
   dlog 0 = 0 by convention. -/
private noncomputable def dlog5 : ℕ → ℕ :=
  fun u => if u = 1 then 0 else if u = 2 then 1 else if u = 4 then 2 else if u = 3 then 3 else 0

private theorem dlog5_hdlog : ∀ u : ℕ, 1 ≤ u → u < 5 → (2 ^ dlog5 u) % 5 = u := by
  intro u h1 h2
  rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl <;>
    simp [dlog5]

private theorem not_ne_of_ne {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

/- The 0-th bit of the discrete log is the complement of the QR bit
   (odd log ⟺ non-residue), including at u = 0 by the dlog5 convention. -/
theorem dlogBitCube_5_2_eq_not_qrBit :
    dlogBitCube 5 2 dlog5 0 = fun x => !(qrBit 5 2 x) := by
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> simp
  rw [hx]
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [dlogBitCube, dlogBit, dlog5, bits00, bits10, bits01, bits11, qr00, qr10, qr01, qr11]

theorem totalInfluence_dlogBitCube_5_2 : totalInfluence (dlogBitCube 5 2 dlog5 0) = 1 := by
  rw [dlogBitCube_5_2_eq_not_qrBit]
  apply totalInfluence_eq_one_of_flip
  · intro x; exact congrArg Bool.not (qrBit_flip0 x)
  · intro x; exact not_ne_of_ne (qrBit_flip1_ne x)

/- The original `every_bit_ac0_lower_bound` (with `s ≥ exp(...)`) is FALSE,
   by the same n = 2, d = 2, p = 5, s = 1 instance, with the 0-th
   discrete-log bit in place of the QR bit. -/
theorem every_bit_ac0_lower_bound_counterexample :
    ∃ (Computes : ℕ → ℕ → ((Fin 2 → Bool) → Bool) → Prop),
      (2 / 5 : ℝ) * 2 ≤ totalInfluence (dlogBitCube 5 2 dlog5 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin 2 → Bool) → Bool),
        Computes 2 s f →
          totalInfluence f ≤ C * (Real.log (s + 1)) ^ (2 - 1)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, Computes 2 s (dlogBitCube 5 2 dlog5 0) →
        (s : ℝ) ≥ Real.exp (c * (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) := by
  refine ⟨fun _ s f => s = 1 ∧ f = dlogBitCube 5 2 dlog5 0, ?_, ?_, ?_⟩
  · rw [totalInfluence_dlogBitCube_5_2]; norm_num
  · refine ⟨2, by norm_num, ?_⟩
    intro s f h
    have h' : s = 1 ∧ f = dlogBitCube 5 2 dlog5 0 := h
    obtain ⟨rfl, rfl⟩ := h'
    rw [totalInfluence_dlogBitCube_5_2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_one]
    rw [show ((1 : ℝ) + 1) = 2 by norm_num]
    have hlog := Real.log_two_gt_d9
    linarith
  · rintro ⟨c, hc0, hc⟩
    have h1 := hc 1 (show (1 : ℕ) = 1 ∧ dlogBitCube 5 2 dlog5 0 = dlogBitCube 5 2 dlog5 0 from ⟨rfl, rfl⟩)
    have hexp : (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - 1)) = 2 := by
      rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
    rw [hexp] at h1
    have hlt : (1 : ℝ) < Real.exp (c * 2) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    rw [Nat.cast_one] at h1
    linarith

/- Theorem (dlp-ac0 §2.3) — DLP ∉ AC⁰. For every fixed depth d, any
   Boolean circuit of depth d computing B_p (for p → ∞ through primes
   with ⌊log2 p⌋ = n) has size at least exp(Ω(n^(1/(d-1)))).
   In particular B_p ∉ AC⁰, and hence the prime-field discrete
   logarithm (fixed-prime formulation) is not in AC⁰: a poly-size
   constant-depth circuit family for the DLP map would restrict
   (fix g, take the LSB) to such a circuit for B_p — contradiction.
   The sensitivity hypothesis is stated at the concrete factor 2/5
   (a consequence of Lemma A for n large); the restriction step from
   the DLP map to its LSB is part of the proof, not a hypothesis. -/
theorem dlp_ac0_size_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (p : ℕ) (hp : Nat.Prime p) (hnp : 2 ^ n ≤ p ∧ p < 2 ^ (n + 1))
    (Computes : ℕ → ℕ → ((Fin n → Bool) → Bool) → Prop)
    (hSens : (2 / 5 : ℝ) * n ≤ totalInfluence (qrBit p n))
    (hBop : ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin n → Bool) → Bool),
      Computes d s f →
        totalInfluence f ≤ C * (Real.log (s + 1)) ^ (d - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, Computes d s (qrBit p n) →
      (s : ℝ) + 1 ≥ Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  -- Step 4 repair: the `+ 1` is needed — the original `s ≥ exp(...)`
  -- is false (see dlp_ac0_size_lower_bound_counterexample above).
  -- Pure real analysis from the two hypotheses, via
  -- ac0_lower_bound_of_sensitivity above.
  exact ac0_lower_bound_of_sensitivity hn hd _ _ hSens hBop

/- Quantitative form: the bound exp(Ω(n^(1/(d-1)))) is superpolynomial
   for every depth d = o(log n / log log n) (the "sublogarithmic depth"
   in Shparlinski's preface). It is NOT an exponential-in-n bound for
   fixed d (for d = 2 it is exp(Ω(n)); for larger d it weakens), and it
   says nothing about circuits of depth ω(log n) — in particular it
   does not approach NC¹. At d = 2 the exponent is 1/(2-1) = 1. -/
theorem boppana_exponent_d2 : (1 : ℝ) / (2 - 1) = 1 := by norm_num

/- Theorem 1 (every-bit §4, character regime). Fix j ≥ 0, M = 2^(j+1).
   Let l be prime with M ∣ l-1, g a primitive root mod l, and dlog the
   discrete log base g. Then for every s ≠ 0 in F_l,
   |Pr_{u ∈ F_l}[B^(j)(u) ≠ B^(j)(u+s)] - 1/2|
     ≤ 2 * l^(-1/2) * L_j^2 + 5/(2l),
   where L_j ≤ 1 + (j+1)(ln 2)/2. In particular the left side is o(1)
   as l → ∞ through primes ≡ 1 mod 2^(j+1), uniformly in s ≠ 0.
   The proof expands via Lemma 2 (Jacobi sums: ‖J(chi^a, chi^b)‖ = √l,
   and J(chi^a, chi^(-a)) = -1) and uses ∑_{a odd} |c_a|^2 = 1/4. -/
theorem every_bit_theorem1 (j : ℕ) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (hM : 2 ^ (j + 1) ∣ ℓ - 1)
    (g : ℕ) (dlog : ℕ → ℕ)
    (hdlog : ∀ u : ℕ, 1 ≤ u → u < ℓ → (g ^ dlog u) % ℓ = u)
    (s : ℕ) (hs : 0 < s ∧ s < ℓ) :
    |(∑ u ∈ Finset.range ℓ,
        if dlogBit dlog j u ≠ dlogBit dlog j ((u + s) % ℓ) then
          (1 : ℝ) else 0) / (ℓ : ℝ) - 1 / 2| ≤
      2 * (ℓ : ℝ) ^ (-1 / 2 : ℝ) *
          (1 + ((j : ℝ) + 1) * Real.log 2 / 2) ^ 2 +
        5 / (2 * (ℓ : ℝ)) := by
  -- TODO (step 2): needs Lemma 1 (character expansion of B^(j):
  -- only odd powers of chi occur, exact coefficients) and Lemma 2
  -- (Jacobi sums ‖J‖ = √l, degenerate identity J = -1), neither of
  -- which is formalised here; the character expansion is over the
  -- cyclic group F_l^* and needs finite-field character theory.
  sorry -- TODO (step 2): see the comment directly above

/- Theorem 2 (every-bit §5.3, primitive regime). Fix j ≥ 0. Let l be
   ANY prime, N = l-1, s ≠ 0 in F_l. Then
   |Pr_{u ∈ F_l}[B^(j)(u) ≠ B^(j)(u+s)] - 1/2|
     ≤ 2 * l^(-1/2) * L(l,j)^2 + O_j(l^(-1)),
   with L(l,j) the l1 norm of Lemma 3: L(l,j) ≤ 1/2 + L_j * (5/2 +
   ln(l-1)). Explicitly the O_j(l^(-1)) remainder is ≤ 3/l for
   l ≥ 2^(2j) (and ≤ (5/2 + 2^(2j-1)/l)/l in general). In particular
   the left side is o(1) as l → ∞ through ALL primes, uniformly in
   s ≠ 0. -/
theorem every_bit_theorem2 (j : ℕ) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (hℓbig : (2 : ℝ) ^ (2 * j) ≤ (ℓ : ℝ))
    (g : ℕ) (dlog : ℕ → ℕ)
    (hdlog : ∀ u : ℕ, 1 ≤ u → u < ℓ → (g ^ dlog u) % ℓ = u)
    (s : ℕ) (hs : 0 < s ∧ s < ℓ) :
    |(∑ u ∈ Finset.range ℓ,
        if dlogBit dlog j u ≠ dlogBit dlog j ((u + s) % ℓ) then
          (1 : ℝ) else 0) / (ℓ : ℝ) - 1 / 2| ≤
      2 * (ℓ : ℝ) ^ (-1 / 2 : ℝ) *
          (1 / 2 + (1 + ((j : ℝ) + 1) * Real.log 2 / 2) *
            (5 / 2 + Real.log ((ℓ : ℝ) - 1))) ^ 2 +
        3 / (ℓ : ℝ) := by
  -- TODO (step 2): needs Lemma D (Dirichlet-kernel l1 bound) and
  -- Lemma 3 (the l1 norm is O(j log l)), plus the Jacobi-sum
  -- evaluation for the primitive character psi whose powers are all
  -- the characters of F_l^*. The l^(−1) remainder bookkeeping
  -- (wrap defect, c_0 - 1/2 = eps with |eps| ≤ 2^(j-1)/l) is part of it.
  sorry -- TODO (step 2): see the comment directly above

/- Theorem 3 (every-bit §6). Fix j ≥ 0. The total influence of the
   j-th bit satisfies I(B^(j)_n) = (1/2 + o(1)) * n as n → ∞, i.e.
   each coordinate has influence 1/2 + o(1), uniformly in the
   coordinate. Hence, by Boppana (1997), for every fixed depth d ≥ 2,
   any Boolean circuit of depth d computing B^(j)_n has size at least
   exp(Ω(n^(1/(d-1)))), where the Ω-constant depends on d but not on j
   (for n large enough depending on j). In particular B^(j)_n ∉ AC⁰ —
   a second, third, …, one-bit proof for each j. -/
theorem every_bit_theorem3 (j : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ), n ≥ N → ∀ (p : ℕ),
      Nat.Prime p → 2 ^ n ≤ p ∧ p < 2 ^ (n + 1) →
      ∀ (g : ℕ) (dlog : ℕ → ℕ),
        (∀ u : ℕ, 1 ≤ u → u < p → (g ^ dlog u) % p = u) →
        |totalInfluence (dlogBitCube p n dlog j) - (n : ℝ) / 2| ≤
          ε * n := by
  -- TODO (step 2): Theorems 1–2 give Pr[B(u) ≠ B(u+s)] = 1/2 + o(1)
  -- uniformly in s ≠ 0; the CS00/P1 transfer converts this into
  -- per-coordinate influence 1/2 + o(1) on the cube {0,1}^n. Needs
  -- every_bit_theorem1/2 above plus that transfer.
  sorry -- TODO (step 2): see the comment directly above

/- Corollary of Theorem 3: the AC⁰ lower bound for every fixed bit.
   (Redundant as a class separation — the LSB already gives DLP ∉ AC⁰;
   new as a statement about every bit.) -/
theorem every_bit_ac0_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (j : ℕ) (p : ℕ) (hp : Nat.Prime p)
    (hnp : 2 ^ n ≤ p ∧ p < 2 ^ (n + 1))
    (Computes : ℕ → ℕ → ((Fin n → Bool) → Bool) → Prop)
    (g : ℕ) (dlog : ℕ → ℕ)
    (hdlog : ∀ u : ℕ, 1 ≤ u → u < p → (g ^ dlog u) % p = u)
    (hSens : (2 / 5 : ℝ) * n ≤ totalInfluence (dlogBitCube p n dlog j))
    (hBop : ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin n → Bool) → Bool),
      Computes d s f →
        totalInfluence f ≤ C * (Real.log (s + 1)) ^ (d - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, Computes d s (dlogBitCube p n dlog j) →
      (s : ℝ) + 1 ≥ Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  -- Step 4 repair: the `+ 1` is needed — the original `s ≥ exp(...)`
  -- is false (see every_bit_ac0_lower_bound_counterexample above).
  -- Same argument as dlp_ac0_size_lower_bound, with Theorem 3's
  -- sensitivity hypothesis in place of Lemma A's.
  exact ac0_lower_bound_of_sensitivity hn hd _ _ hSens hBop

/- Approximate degree of the LSB is Ω(n) (dlp-ac0 §5.2): a corollary
   of the influence bound (L² mass at high degree), by the same
   Fourier argument, not a separate route. It is NOT stated as a Lean
   theorem here: there is no approximate-degree / real-polynomial
   framework to state it in, and the statement would need the Fourier
   mass above degree k as a definition. Recorded as a comment only;
   do not quote it as formalised. -/
