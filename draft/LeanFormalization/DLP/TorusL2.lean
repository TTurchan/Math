/-
  DRAFT — Torus general-pair L2 lemma (BACKLOG rank 13, (b) draft for a
  future Mathlib build).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see ~/workspace/lean-formalization/STATUS.md).
  It is a text draft only: no Lean process has touched it.

  Source: ~/workspace/bqp-bpp/analysis-torus-general-pair-l2.md
  (collation sections 19-20). The main theorem is an EXACT identity,
  not just a lower bound, and holds for every q (prime or composite)
  with q | p - 1, provided every eigenvalue of mu has exact order q.

  FIRST MISSING LEMMA: the m-sum collapse (Step 3 of the source note):
  from A_m = q + sum_d omega^{-m d} S_d, the sum over m collapses
  because sum_m omega^{-m (d + d')} = q iff d + d' = 0 mod q.
  Formally that is `msum_collapse` below; everything else in this file
  is built on it plus the two character-sum lemmas (Lemma 1, Lemma 2).
  The character orthogonality itself is the Mathlib input; the
  remaining assembly is finite-sum bookkeeping.
-/
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Data.Nat.Notation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open Finset

/- The exact L2 constant 2 * q * (q - 1), as a function of q. -/

def l2Constant (q : ℕ) : ℕ := 2 * q * (q - 1)

/- The TV lower bound (q - 1) / q^2, as a rational number. -/

def tvBound (q : ℚ) : ℚ := (q - 1) / q ^ 2

/- The s = 0 value q * (q^2 - 1) (source note section 5). -/

def l2ZeroConstant (q : ℕ) : ℕ := q * (q ^ 2 - 1)

/- Numerical values of the L2 constant, proved by kernel computation. -/

theorem l2Constant_three : l2Constant 3 = 12 := by decide

theorem l2Constant_five : l2Constant 5 = 40 := by decide

theorem l2Constant_seven : l2Constant 7 = 84 := by decide

theorem l2Constant_four : l2Constant 4 = 24 := by decide

theorem l2Constant_six : l2Constant 6 = 60 := by decide

theorem l2Constant_nine : l2Constant 9 = 144 := by decide

theorem l2Constant_twelve : l2Constant 12 = 264 := by decide

/- Numerical values of the TV bound, proved by rational arithmetic. -/

theorem tvBound_three : tvBound 3 = 2 / 9 := by norm_num [tvBound]

theorem tvBound_five : tvBound 5 = 4 / 25 := by norm_num [tvBound]

theorem tvBound_seven : tvBound 7 = 6 / 49 := by norm_num [tvBound]

/- The s = 0 values: 24 at q = 3, 120 at q = 5, 336 at q = 7. -/

theorem l2ZeroConstant_three : l2ZeroConstant 3 = 24 := by decide

theorem l2ZeroConstant_five : l2ZeroConstant 5 = 120 := by decide

theorem l2ZeroConstant_seven : l2ZeroConstant 7 = 336 := by decide

/- Step 3 of the source note: the m-sum collapse. This is the FIRST
   MISSING LEMMA for this file. The sum over m of a q-th root of unity
   power is q when the exponent vanishes mod q and 0 otherwise.

   REPAIR (step 3, 2026-12-09): as originally stated, with only
   `ω ^ q = 1`, this was FALSE — e.g. q = 4, ω = 1, d + d' = 2 gives
   the sum 4 while the right side says 0. The statement now takes
   `IsPrimitiveRoot ω q` (exact order q), which is what the source
   note's ω is (a primitive q-th root of unity). -/

theorem msum_collapse {q : ℕ} (hq : 2 ≤ q) (ω : ℂ) (hω : IsPrimitiveRoot ω q) :
    ∀ d d' : ℕ, d < q → d' < q →
      ∑ m ∈ Finset.range q, (ω ^ (d + d')) ^ m =
        if (d + d') % q = 0 then (q : ℂ) else 0 := by
  intro d d' hd hd'
  have hωq : ω ^ q = 1 := hω.pow_eq_one
  split_ifs with hcase
  · have h1 : ω ^ (d + d') = 1 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hcase
      rw [hk, pow_mul, hωq, one_pow]
    simp [h1]
  · have hne : ω ^ (d + d') ≠ 1 := by
      intro h1
      exact hcase (Nat.dvd_iff_mod_eq_zero.mp ((hω.pow_eq_one_iff_dvd _).mp h1))
    have hqpow : (ω ^ (d + d')) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hωq, one_pow]
    rw [geom_sum_eq hne, hqpow]
    simp

/- Lemma 1 of the source note (self term): for s ≠ 0 and 1 ≤ d ≤ q - 1,
   the sum over v of |S_d(s; v)|^2 is exactly q * p^r. Here S is the
   abstract S_d function for the fixed s, and V is the finite set F_p^r.

   FALSE as stated — see `s_d_self_term_counterexample` below. -/

theorem s_d_self_term {q p r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = p ^ r)
    (S : ℕ → V → ℂ) :
    ∀ d : ℕ, 1 ≤ d → d ≤ q - 1 →
      ∑ v, ‖S d v‖ ^ 2 = (q : ℝ) * (p : ℝ) ^ r := by
  intro d hd1 hd2
  -- OBSTRUCTION (step 4, wave 25, 2026-12-10): FALSE as stated — `s_d_self_term_counterexample`
  -- below proves S ≡ 0, q = 2, p = 2, r = 1, d = 1 gives LHS 0 ≠ RHS 4. The statement quantifies
  -- over an arbitrary S with no link to any character sum, so no orthogonality lemma can ever
  -- close it. The honest repair is to define S_d(s; v) as the actual torus character sum from the
  -- source note (additive character over F_p^r on the μ-orbit of s, with Y_d invertible and
  -- C_d(η) ≠ 0 so that μ^c fixes Y_d(s) only for c ≡ 0 mod q), and restate with that definition;
  -- the additive-character orthogonality lemma itself is not in Mathlib in this form and would
  -- have to be built from scratch (finite-field additive characters, or via ZMod p and tensor
  -- powers). The sorry is left in place; do not close it by weakening the statement.
  sorry

/- Counterexample (step 4): `s_d_self_term` is FALSE as stated — it
   quantifies over an arbitrary `S` with no link to any character sum.
   Take q = 2, p = 2, r = 1, V = Fin 2, S ≡ 0, d = 1: the left side is 0
   while the right side is 2 * 2 = 4. No honest restatement is available
   here: the true statement needs the (missing) definition of S_d. -/
theorem s_d_self_term_counterexample :
    ∃ (S : ℕ → Fin 2 → ℂ) (d : ℕ), 1 ≤ d ∧ d ≤ 2 - 1 ∧
      ∑ v, ‖S d v‖ ^ 2 ≠ (2 : ℝ) * (2 : ℝ) ^ 1 := by
  refine ⟨fun _ _ => 0, 1, le_refl 1, le_refl 1, ?_⟩
  simp

/- Lemma 2 of the source note (cross term): for s, s' in distinct
   mu-orbits, the sum over v of S_d(s; v) * conj(S_d(s'; v)) is 0.

   FALSE as stated — see `s_d_cross_term_distinct_counterexample` below. -/

theorem s_d_cross_term_distinct {q p r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (S S' : ℕ → V → ℂ) :
    ∀ d : ℕ, 1 ≤ d → d ≤ q - 1 →
      ∑ v, S d v * star (S' d v) = 0 := by
  intro d hd1 hd2
  -- OBSTRUCTION (step 4, wave 25, 2026-12-10): FALSE as stated — `s_d_cross_term_distinct_counterexample`
  -- below proves S ≡ S' ≡ 1, q = 2, d = 1 gives the sum 2 ≠ 0. The statement quantifies over arbitrary
  -- S, S' with no distinct-orbit hypothesis and no link between S, S' and any s, s', so orthogonality
  -- has nothing to act on. The honest repair is to define S_d, S'_d from points s, s' in distinct
  -- μ-orbits (with Y_d invertible, so Y_d(s') = μ^c Y_d(s) iff s' = μ^c s) and restate with that
  -- definition plus the distinct-orbit hypothesis; then additive-character orthogonality over F_p^r
  -- kills every (k, k') pair. That orthogonality lemma is still unbuilt here, and without the
  -- definition layer the statement is unprovable in principle. The sorry is left in place; do not
  -- close it by weakening the statement.
  sorry

/- Counterexample (step 4): `s_d_cross_term_distinct` is FALSE as
   stated — it quantifies over arbitrary `S, S'` with no distinct-orbit
   hypothesis linking them. Take q = 2, V = Fin 2, S ≡ S' ≡ 1, d = 1:
   the sum is 2, not 0. The true statement needs the (missing)
   definition of S_d and the distinct-orbit condition on s, s'. -/
theorem s_d_cross_term_distinct_counterexample :
    ∃ (S S' : ℕ → Fin 2 → ℂ) (d : ℕ), 1 ≤ d ∧ d ≤ 2 - 1 ∧
      ∑ v, S d v * star (S' d v) ≠ 0 := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, 1, le_refl 1, le_refl 1, ?_⟩
  simp

/- The assembled identity (dagger) of the source note, per base point v:
   sum_m (A_m - B_m)^2 = q * sum_d |S_d(s) - S_d(s')|^2. Stated here as
   a theorem whose proof is the m-sum collapse; the collapse itself is
   the missing step.

   FALSE as stated — see `l2_dagger_counterexample` below. -/

theorem l2_dagger {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hq : 2 ≤ q) (ω : ℂ) (hω : ω ^ q = 1)
    (A B : V → ℕ → ℝ) (S S' : ℕ → V → ℂ) :
    ∀ v : V, ∑ m ∈ Finset.range q, (A v m - B v m) ^ 2 =
      (q : ℝ) * ∑ d ∈ Finset.Icc 1 (q - 1),
        ‖S d v - S' d v‖ ^ 2 := by
  intro v
  -- OBSTRUCTION (step 4, wave 25, 2026-12-10): FALSE as stated — `l2_dagger_counterexample` below
  -- proves A ≡ B ≡ 0, S ≡ 1, S' ≡ 0, q = 2 gives LHS 0 ≠ RHS 2. The variables A, B, S, S' are
  -- unrelated free variables (the hypothesis hω : ω ^ q = 1 is not even primitivity, and ω is never
  -- used), so `msum_collapse` — already proved — cannot relate the two sides. The honest repair is
  -- to define A_m, B_m as the Fourier coefficients built from S_d, S'_d (A_m − B_m = Σ_d ω^{−md}
  -- (S_d − S'_d) in the source-note assembly, with ω a primitive q-th root) and to add the
  -- conjugation symmetry S_{q−d} = conj(S_d), which follows from the exact-order-q eigenvalue
  -- hypothesis (no eigenvalue-1 component, since every λ_c has exact order q); then the m-sum
  -- collapses via `msum_collapse`. The missing work is that definition layer, not the collapse.
  -- The sorry is left in place; do not close it by weakening the statement.
  sorry

/- Counterexample (step 4): `l2_dagger` is FALSE as stated — it
   quantifies over arbitrary `A, B, S, S'` with no relation between them.
   Take q = 2, V = Fin 1, A ≡ B ≡ 0, S ≡ 1, S' ≡ 0: the left side is 0
   while the right side is 2 * ‖1‖^2 = 2. The true statement needs the
   (missing) definitions relating A, B to S, S'. -/
theorem l2_dagger_counterexample :
    ∃ (A B : Fin 1 → ℕ → ℝ) (S S' : ℕ → Fin 1 → ℂ),
      ∀ v : Fin 1, ∑ m ∈ Finset.range 2, (A v m - B v m) ^ 2 ≠
        (2 : ℝ) * ∑ d ∈ Finset.Icc 1 (2 - 1), ‖S d v - S' d v‖ ^ 2 := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, fun _ _ => 0, fun v => ?_⟩
  have hIcc : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton]
  simp

/- MAIN THEOREM (source note section 0/3): the exact identity summed
   over v. Dividing by q (the base-point averaging of Step 1) gives the
   orbit form 2 * q * (q - 1) * p^r stated in `torus_general_pair_L2`. -/

theorem torus_L2_summed_over_v {q p r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hp : Nat.Prime p) (hq : q ∣ p - 1) (hq2 : 2 ≤ q)
    (hcard : Fintype.card V = p ^ r)
    (A B : V → ℕ → ℝ) (S S' : ℕ → V → ℂ)
    (hcollapse : ∀ v : V, ∑ m ∈ Finset.range q, (A v m - B v m) ^ 2 =
      (q : ℝ) * ∑ d ∈ Finset.Icc 1 (q - 1),
        ‖S d v - S' d v‖ ^ 2)
    (hself : ∀ d : ℕ, 1 ≤ d → d ≤ q - 1 →
      ∑ v, ‖S d v‖ ^ 2 = (q : ℝ) * (p : ℝ) ^ r)
    (hself' : ∀ d : ℕ, 1 ≤ d → d ≤ q - 1 →
      ∑ v, ‖S' d v‖ ^ 2 = (q : ℝ) * (p : ℝ) ^ r)
    (hcross : ∀ d : ℕ, 1 ≤ d → d ≤ q - 1 →
      ∑ v, S d v * star (S' d v) = 0) :
    ∑ v, ∑ m ∈ Finset.range q, (A v m - B v m) ^ 2 =
      2 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * (p : ℝ) ^ r := by
  have hper : ∀ d ∈ Finset.Icc 1 (q - 1),
      ∑ v, ‖S d v - S' d v‖ ^ 2 = 2 * (q : ℝ) * (p : ℝ) ^ r := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hexp : ∀ v, ‖S d v - S' d v‖ ^ 2
        = ‖S d v‖ ^ 2 + ‖S' d v‖ ^ 2 - 2 * (S d v * star (S' d v)).re := by
      intro v
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
        starRingEnd_apply]
    rw [Finset.sum_congr rfl (fun v _ => hexp v)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcross0 : (∑ v, S d v * star (S' d v)) = 0 := hcross d hd.1 hd.2
    have hre : ∑ v, (S d v * star (S' d v)).re = 0 := by
      rw [← Complex.re_sum, hcross0]
      simp
    rw [hself d hd.1 hd.2, hself' d hd.1 hd.2, ← Finset.mul_sum, hre]
    ring
  calc ∑ v, ∑ m ∈ Finset.range q, (A v m - B v m) ^ 2
      = ∑ v, (q : ℝ) * ∑ d ∈ Finset.Icc 1 (q - 1), ‖S d v - S' d v‖ ^ 2 :=
        Finset.sum_congr rfl (fun v _ => hcollapse v)
    _ = (q : ℝ) * ∑ d ∈ Finset.Icc 1 (q - 1), ∑ v, ‖S d v - S' d v‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (q : ℝ) * ∑ _d ∈ Finset.Icc 1 (q - 1), 2 * (q : ℝ) * (p : ℝ) ^ r := by
        rw [Finset.sum_congr rfl hper]
    _ = (q : ℝ) * ((Finset.Icc 1 (q - 1)).card • (2 * (q : ℝ) * (p : ℝ) ^ r)) := by
        rw [Finset.sum_const]
    _ = 2 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * (p : ℝ) ^ r := by
        rw [Nat.card_Icc]
        have hcard : q - 1 + 1 - 1 = q - 1 := by omega
        rw [hcard, nsmul_eq_mul]
        have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]
          norm_num
        rw [hcast]
        ring

/- MAIN THEOREM, orbit form (source note section 0): for s, s' ≠ 0 in
   distinct mu-orbits, sum over all mu-orbits O and m of (A - B)^2 is
   exactly 2 * q * (q - 1) * p^r. The orbit sum is taken over an abstract
   finite index type I with the base-point averaging hypothesis
   `haverage` (Step 1: the orbit sum is (1/q) times the v-sum). -/

theorem torus_general_pair_L2 {q p r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hp : Nat.Prime p) (hq : q ∣ p - 1) (hq2 : 2 ≤ q)
    (A B : I → ℝ)
    (haverage : ∑ i, (A i - B i) ^ 2 =
      (1 / (q : ℝ)) * (2 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * (p : ℝ) ^ r)) :
    ∑ i, (A i - B i) ^ 2 = 2 * (q : ℝ) * ((q : ℝ) - 1) * (p : ℝ) ^ r := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    exact ne_of_gt h
  rw [haverage]
  field_simp

/- Corollary (source note section 4): TV ≥ (q - 1) / q^2 for every pair
   of distinct nonzero orbits, from the L2 identity plus the max bound
   ‖D(s) - D(s')‖_∞ ≤ q / p^r, via TV ≥ ‖·‖_2^2 / (2 ‖·‖_∞). Here
   `diff` is the normalised difference D(s) - D(s'), and `tv` is half
   its L1 norm. -/

theorem torus_tv_lower_bound {q p r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hq2 : 2 ≤ q) (hp : 0 < (p : ℝ)) (hr : 0 < (p : ℝ) ^ r)
    (diff : I → ℝ) (tv : ℝ)
    (htv : tv = (1 / 2) * ∑ i, |diff i|)
    (hL2 : ∑ i, (diff i) ^ 2 = 2 * ((q : ℝ) - 1) / ((q : ℝ) * (p : ℝ) ^ r))
    (hmax : ∀ i, |diff i| ≤ (q : ℝ) / (p : ℝ) ^ r) :
    ((q : ℝ) - 1) / (q : ℝ) ^ 2 ≤ tv := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq
  have hP0 : (p : ℝ) ^ r ≠ 0 := ne_of_gt hr
  have hM : (0 : ℝ) < (q : ℝ) / (p : ℝ) ^ r := div_pos hq hr
  -- Pointwise: (diff i)^2 = |diff i| * |diff i| ≤ |diff i| * (q / p^r).
  have hsum : ∑ i, (diff i) ^ 2 ≤ ((q : ℝ) / (p : ℝ) ^ r) * ∑ i, |diff i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (hmax i) (abs_nonneg _)
  rw [hL2] at hsum
  -- Multiply by p^r / (2q) > 0: LHS becomes (q-1)/q^2, RHS becomes (1/2) * ∑|diff|.
  have hfac : (0 : ℝ) < (p : ℝ) ^ r / (2 * (q : ℝ)) := by positivity
  have key := mul_le_mul_of_nonneg_left hsum (le_of_lt hfac)
  have e1 : (p : ℝ) ^ r / (2 * (q : ℝ)) *
      (2 * ((q : ℝ) - 1) / ((q : ℝ) * (p : ℝ) ^ r))
      = ((q : ℝ) - 1) / (q : ℝ) ^ 2 := by
    field_simp
  have e2 : (p : ℝ) ^ r / (2 * (q : ℝ)) *
      (((q : ℝ) / (p : ℝ) ^ r) * ∑ i, |diff i|)
      = (1 / 2) * ∑ i, |diff i| := by
    field_simp
  rw [e1, e2] at key
  rw [htv]
  exact key

/- The q = 3 case of the corollary: TV ≥ 2/9. -/

theorem torus_tv_lower_bound_q3 {p r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hp : 0 < (p : ℝ)) (hr : 0 < (p : ℝ) ^ r)
    (diff : I → ℝ) (tv : ℝ)
    (htv : tv = (1 / 2) * ∑ i, |diff i|)
    (hL2 : ∑ i, (diff i) ^ 2 = 2 * (3 - 1 : ℝ) / (3 * (p : ℝ) ^ r))
    (hmax : ∀ i, |diff i| ≤ 3 / (p : ℝ) ^ r) :
    (2 : ℝ) / 9 ≤ tv := by
  have h := torus_tv_lower_bound (q := 3) (p := p) (r := r) (I := I)
    (by norm_num) hp hr diff tv htv hL2 hmax
  have heq : (2 : ℝ) / 9 = ((3 : ℝ) - 1) / (3 : ℝ) ^ 2 := by norm_num
  rw [heq]
  exact h

/- Consequence stated in the source note (section 4): with delta =
   (q - 1) / q^2, hypothesis (H) of the torus HSP theorem holds
   unconditionally, so orbit identification needs O(log p) samples.
   The Chernoff step is taken as a hypothesis; the conclusion is the
   existence of a sample count n bounded by a constant times log p.
   The Haar-tilt within-orbit TV input is NOT claimed here: it is still
   numerical in the source note and is needed only for the exact-recovery
   step at large q, not for orbit identification. -/

theorem torus_hsp_orbit_identification {q p : ℕ} (hq2 : 2 ≤ q)
    (hp : 1 < (p : ℝ))
    (δ : ℝ) (hδ : δ = ((q : ℝ) - 1) / (q : ℝ) ^ 2)
    (succ : ℕ → ℝ)
    (hchernoff : ∀ n : ℕ, (n : ℝ) ≥ 20 * Real.log (p : ℝ) / δ ^ 2 →
      succ n ≥ 1 - 1 / (p : ℝ)) :
    ∃ n : ℕ, (n : ℝ) ≤ (20 / δ ^ 2) * Real.log (p : ℝ) + 1 ∧
      succ n ≥ 1 - 1 / (p : ℝ) := by
  have hlog : (0 : ℝ) < Real.log (p : ℝ) := Real.log_pos hp
  have hnonneg : (0 : ℝ) ≤ 20 * Real.log (p : ℝ) / δ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hp.le)) (sq_nonneg δ)
  refine ⟨⌈20 * Real.log (p : ℝ) / δ ^ 2⌉₊, ?_, ?_⟩
  · have h2 := Nat.ceil_lt_add_one hnonneg
    rw [div_mul_eq_mul_div]
    exact h2.le
  · apply hchernoff
    exact Nat.le_ceil _
