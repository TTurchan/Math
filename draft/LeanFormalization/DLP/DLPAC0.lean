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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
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
   is pure Boolean Fourier analysis. -/
theorem weil_two_point_legendre :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [NeZero p] (hp : Nat.Prime p)
      (χ : ZMod p → ℤ) (hχ0 : χ 0 = 0)
      (hχmul : ∀ a b : ZMod p, χ (a * b) = χ a * χ b)
      (hχabs : ∀ v : ZMod p, |χ v| ≤ 1)
      (a : ZMod p) (ha : a ≠ 0),
      |∑ u : ZMod p, (χ u : ℝ) * (χ (u + a) : ℝ)| ≤
        C * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  -- TODO (step 2): Weil bound for the two-point character sum
  -- (Jacobsthal / Weil); Mathlib has no Weil bound for character sums.
  -- The constant C is existential here and must be pinned down from
  -- Coppersmith–Shparlinski 2000, Thm 5/6 (not read in the original).
  sorry -- TODO (step 2): see the comment directly above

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

/- Lemma B (Boppana 1997, from Linial–Mansour–Nisan 1993): AC⁰
   functions have low influence. If f is computed by a Boolean
   circuit of depth d and size s, then I(f) ≤ O(log^(d-1) s); in
   particular for s = poly(n) and d = O(1), I(f) = O(polylog n).
   The engine is Håstad's switching lemma: under a random restriction
   an AC⁰ circuit collapses to a shallow decision tree, hence to a
   low-degree polynomial, hence its Fourier mass concentrates on low
   degrees. `Computes` is the opaque circuit predicate (see header);
   the constant C depends on d only. -/
theorem boppana_bound {n : ℕ} (d : ℕ)
    (Computes : ℕ → ℕ → ((Fin n → Bool) → Bool) → Prop) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : (Fin n → Bool) → Bool),
      Computes d s f →
        totalInfluence f ≤ C * (Real.log (s + 1)) ^ (d - 1) := by
  -- TODO (step 2): the Boppana bound as a citable lemma. Needs a real
  -- Boolean-circuit model for `Computes`, the LMN Fourier tail bound
  -- ∑_{|S|≥k} f̂(S)^2 ≤ 2^(-Ω(k/log^(d-1) m)), and Håstad's switching
  -- lemma. None of this framework exists in Mathlib.
  sorry -- TODO (step 2): see the comment directly above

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
      (s : ℝ) ≥ Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  -- TODO (step 2): from Lemma B, I(B_p) ≤ O(log^(d-1) s); from the
  -- sensitivity hypothesis, I(B_p) ≥ (2/5) n; hence log^(d-1) s ≥ Ω(n),
  -- i.e. s ≥ exp(Ω(n^(1/(d-1)))), superpolynomial for every fixed d.
  -- Needs boppana_bound above and the DLP-map-to-LSB restriction.
  sorry -- TODO (step 2): see the comment directly above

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
      (s : ℝ) ≥ Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  -- TODO (step 2): same argument as dlp_ac0_size_lower_bound, with
  -- Theorem 3 in place of Lemma A. The Ω-constant depends on d but
  -- not on j.
  sorry -- TODO (step 2): see the comment directly above

/- Approximate degree of the LSB is Ω(n) (dlp-ac0 §5.2): a corollary
   of the influence bound (L² mass at high degree), by the same
   Fourier argument, not a separate route. It is NOT stated as a Lean
   theorem here: there is no approximate-degree / real-polynomial
   framework to state it in, and the statement would need the Fourier
   mass above degree k as a definition. Recorded as a comment only;
   do not quote it as formalised. -/
