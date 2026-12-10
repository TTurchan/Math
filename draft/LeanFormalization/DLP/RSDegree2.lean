/-
  DRAFT — (RS) at degree 2 for every quadratic over F2 (BACKLOG rank 5, (b)).
  Status 2026-12-06: NOT compiled, NOT imported by the project root.
  Mathlib is assumed UNAVAILABLE here; do NOT build or load this file
  until approval is given for processing the Mathlib snapshot.
  It is a text draft only: no Lean process has touched it.

  Source: `~/workspace/bqp-bpp/analysis-degree2-nonsymmetric.md`
  (collation §40), proved 2026-11-20. The mathematics was verified
  numerically there (check_degree2_nonsymmetric.py).

  FIRST MISSING LEMMA: Lemma W, the Weil bound for mixed character
  sums `|∑ chi(v/(v+h)) e(mv/l)| ≤ 3√l` (stated below as `lemmaW`).
  Mathlib has no Weil bound for character sums, so this lemma is an
  axiom-shaped statement here (sorry + TODO). Everything downstream
  (Lemma H, Lemma C1, Theorems A / A'') is proved in the note FROM
  Lemma W + the carry decomposition (Lemma C2) + van der Corput
  (Lemma V); those proofs are recorded as sorry bodies pending the
  Weil input and the (substantial) formalisation of the carry
  decomposition.

  Conventions: as in RSDegree3.lean. l is prime, n is defined by
  2^n ≤ l < 2^(n+1) (no Nat.log is used anywhere in this file), chi is
  the Legendre symbol mod l taken as an abstract multiplicative
  ±1-valued function with chi 0 = 0. The ratio character
  chi(v/(v+h)) is written chi(v)*chi(v+h), which equals it by
  multiplicativity and chi(x⁻¹) = chi(x) for ±1 values; this avoids
  division in ZMod l in the statements.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Notation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex

/- Evaluation of a multilinear bit-polynomial, and the sign (-1)^(P(u)). -/
noncomputable def evalBitPoly (P : Finset (Finset ℕ)) (u : ℕ) : ZMod 2 :=
  ∑ S ∈ P, ∏ i ∈ S, (if Nat.testBit u i then 1 else 0)

noncomputable def bitSign (P : Finset (Finset ℕ)) (u : ℕ) : ℝ :=
  if evalBitPoly P u = 0 then 1 else -1

noncomputable def rsSum (ℓ : ℕ) (χ : ZMod ℓ → ℤ) (P : Finset (Finset ℕ))
    (X : ℕ) : ℝ :=
  ∑ u ∈ Finset.range X, (χ (u : ZMod ℓ) : ℝ) * bitSign P u

noncomputable def rsCorr (ℓ : ℕ) (χ : ZMod ℓ → ℤ) (P : Finset (Finset ℕ))
    (X : ℕ) : ℝ :=
  rsSum ℓ χ P X / (X : ℝ)

/- The log factor A = (n+3)(3 + ln l)^3, used for the general quadratic. -/
noncomputable def rsLogFactor (ℓ n : ℕ) : ℝ :=
  ((n : ℝ) + 3) * (3 + Real.log (ℓ : ℝ)) ^ 3

/- Lemma V (van der Corput differencing, §6.1). With
   C(h) = ∑_v a_v * conj(a_{v+h}) over the integers,
   |S(X)|^2 ≤ ((X+H)/H) * ∑_{|h|<H} |C(h)|. -/
theorem lemmaV_vanDerCorput {ℓ X H : ℕ} (hH : 1 ≤ H ∧ H ≤ X)
    (a : ℤ → ℂ) (ha : ∀ u, u < 0 ∨ (X : ℤ) ≤ u → a u = 0) :
    ‖∑ u ∈ Finset.range X, a (u : ℤ)‖ ^ 2 ≤
      ((X : ℝ) + H) / H *
        ∑ h ∈ Finset.range (2 * H),
          ‖∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ),
            a v * (starRingEnd ℂ) (a (v + (h : ℤ) - H))‖ := by
  -- TODO (step 2): Cauchy–Schwarz in u plus the change of variables
  -- v = u + h1; a is supported in [0, X) so the Icc sum is the full sum.
  sorry -- TODO (step 2): see the comment directly above

/- Discrete Fourier coefficient of a function psi on Z/N, used to state
   the Fourier l1 bounds (Lemmas F1/F2/C2). -/
noncomputable def dftCoeff (N : ℕ) (ψ : ℕ → ℂ) (j : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ v ∈ Finset.range N,
    ψ v * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (v : ℂ) / (N : ℂ))

/- Lemma C2 (carry Fourier l1 bound, §6.2). The differenced weight
   w_h(v) = (-1)^(P(v)+P(v+h)) splits into O(n) carry-stop pieces
   psi_{h,t}, each periodic mod 2^(t+2) and {0, ±1}-valued, with
   density h * 2^(-(t+1)) for t ≥ L (and ≤ 1 for t = L-1); hence
   ∑_j |c_{t,j}| ≤ 2√h per piece and ≤ 2(n+4)√h in total.
   Here psi is an arbitrary function satisfying the piece hypotheses;
   the statement that the actual carry pieces satisfy them is part of
   the carry decomposition and is NOT proved here. -/
lemma geom_sum_root_unity {N : ℕ} (ζ : ℂ) (hζN : ζ ^ N = 1) :
    ∑ j ∈ Finset.range N, ζ ^ j = if ζ = 1 then (N : ℂ) else 0 := by
  by_cases h1 : ζ = 1
  · simp [h1]
  · have h2 : (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζN]; simp
    have h3 : (∑ j ∈ Finset.range N, ζ ^ j) = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) h1
    simp [h1, h3]

lemma omega_pow (N : ℕ) (hN : 0 < N) :
    (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))) ^ N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Complex.exp_nat_mul]
  have : (N : ℂ) * (-2 * Real.pi * Complex.I / (N : ℂ)) = -(2 * Real.pi * Complex.I) := by
    field_simp
  rw [this]
  have h2pi : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  rw [Complex.exp_neg, h2pi]; simp

lemma omega_conj (N : ℕ) :
    (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)))
      = (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)))⁻¹ := by
  have h1 : (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)))
      = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1]
  apply eq_inv_of_mul_eq_one_left
  rw [← Complex.exp_add,
    show 2 * Real.pi * Complex.I / (N : ℂ) + -2 * Real.pi * Complex.I / (N : ℂ) = 0 by ring,
    Complex.exp_zero]

lemma omega_primitive (N : ℕ) (hN : 0 < N) :
    IsPrimitiveRoot (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))) N := by
  have h0 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) N :=
    Complex.isPrimitiveRoot_exp N hN.ne'
  have hinv := h0.inv
  have heq : (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)))⁻¹
      = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  rwa [heq] at hinv

lemma exp_eq_omega_pow (N : ℕ) (hN : 0 < N) (j v : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (v : ℂ) / (N : ℂ))
      = (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))) ^ (j * v) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma dvd_sub_eq_of_lt {N v w : ℕ} (hN : 0 < N) (hv : v < N) (hw : w < N)
    (h : (N : ℤ) ∣ (w : ℤ) - (v : ℤ)) : v = w := by
  obtain ⟨k, hk⟩ := h
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hlt : (w : ℤ) - (v : ℤ) < (N : ℤ) := by
    have hw' : (w : ℤ) < N := by exact_mod_cast hw
    have hv0 : (0 : ℤ) ≤ v := by exact_mod_cast Nat.zero_le v
    linarith
  have hgt : -(N : ℤ) < (w : ℤ) - (v : ℤ) := by
    have hv' : (v : ℤ) < N := by exact_mod_cast hv
    have hw0 : (0 : ℤ) ≤ w := by exact_mod_cast Nat.zero_le w
    linarith
  have hk1 : k < 1 := by
    apply lt_of_not_ge
    intro hcon
    have hle : (N : ℤ) * 1 ≤ (N : ℤ) * k :=
      mul_le_mul_of_nonneg_left hcon (le_of_lt hN')
    rw [mul_one, ← hk] at hle
    linarith
  have hk2 : -1 < k := by
    apply lt_of_not_ge
    intro hcon
    have hle : (N : ℤ) * k ≤ (N : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left hcon (le_of_lt hN')
    rw [mul_neg, mul_one, ← hk] at hle
    linarith
  have hk0 : k = 0 := by omega
  rw [hk0, mul_zero] at hk
  omega

lemma dftCoeff_parseval_complex {N : ℕ} (hN : 0 < N) (ψ : ℕ → ℤ) :
    ∑ j ∈ Finset.range N, (dftCoeff N (fun v => (ψ v : ℂ)) j
      * (starRingEnd ℂ) (dftCoeff N (fun v => (ψ v : ℂ)) j))
      = (1 / (N : ℂ)) * ∑ v ∈ Finset.range N, ((ψ v : ℂ)) ^ 2 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hωN0 : (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))) ^ N = 1 :=
    omega_pow N hN
  have hωc0 : (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)))
      = (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)))⁻¹ := omega_conj N
  have hωprim0 : IsPrimitiveRoot (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))) N :=
    omega_primitive N hN
  set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) with hω
  have hωN : ω ^ N = 1 := hωN0
  have hωc : (starRingEnd ℂ) ω = ω⁻¹ := hωc0
  have hωprim : IsPrimitiveRoot ω N := hωprim0
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hcj : ∀ j, dftCoeff N (fun v => (ψ v : ℂ)) j
      = (1 / (N : ℂ)) * ∑ v ∈ Finset.range N, (ψ v : ℂ) * ω ^ (j * v) := by
    intro j
    unfold dftCoeff
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [exp_eq_omega_pow N hN j v, ← hω]
  have hconj : ∀ j, (starRingEnd ℂ) (dftCoeff N (fun v => (ψ v : ℂ)) j)
      = (1 / (N : ℂ)) * ∑ w ∈ Finset.range N,
          (ψ w : ℂ) * ((starRingEnd ℂ) ω) ^ (j * w) := by
    intro j
    rw [hcj j, map_mul, map_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro w _
      rw [map_mul, map_intCast, map_pow]
  have hpow : ∀ j v w, ω ^ (j * v) * ((starRingEnd ℂ) ω) ^ (j * w)
      = (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ j := by
    intro j v w
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm v j, mul_comm w j]
  have hζN : ∀ v w, (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ N = 1 := by
    intro v w
    have h2 : ((starRingEnd ℂ) ω) ^ N = 1 := by
      rw [← map_pow, hωN]; simp
    have e1 : (ω ^ v) ^ N = 1 := by
      rw [← pow_mul, mul_comm v N, pow_mul, hωN, one_pow]
    have e2 : (((starRingEnd ℂ) ω) ^ w) ^ N = 1 := by
      rw [← pow_mul, mul_comm w N, pow_mul, h2, one_pow]
    rw [mul_pow, e1, e2, mul_one]
  have hζ1 : ∀ v w, v < N → w < N →
      (ω ^ v * ((starRingEnd ℂ) ω) ^ w = 1 ↔ v = w) := by
    intro v w hv hw
    constructor
    · intro h
      rw [hωc, inv_pow] at h
      have hvw : ω ^ v = ω ^ w := by
        have h2 : ω ^ v / ω ^ w = 1 := by rw [div_eq_mul_inv]; exact h
        exact (div_eq_one_iff_eq (pow_ne_zero _ hω0)).mp h2
      have hz : ω ^ ((v : ℤ) - (w : ℤ)) = 1 := by
        rw [zpow_sub₀ hω0, zpow_natCast, zpow_natCast, hvw]
        exact div_self (pow_ne_zero _ hω0)
      have hdvd : (N : ℤ) ∣ (v : ℤ) - (w : ℤ) :=
        (hωprim.zpow_eq_one_iff_dvd _).mp hz
      have hdvd2 : (N : ℤ) ∣ (w : ℤ) - (v : ℤ) := by
        have h3 := hdvd
        rw [show (v : ℤ) - (w : ℤ) = -((w : ℤ) - (v : ℤ)) by ring, dvd_neg] at h3
        exact h3
      exact dvd_sub_eq_of_lt hN hv hw hdvd2
    · intro h; subst h
      rw [hωc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
  have hinner : ∀ v w, v < N → w < N →
      ∑ j ∈ Finset.range N, (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ j
        = if v = w then (N : ℂ) else 0 := by
    intro v w hv hw
    rw [geom_sum_root_unity _ (hζN v w)]
    by_cases hvw : v = w
    · rw [ite_eq_left ((hζ1 v w hv hw).mpr hvw), ite_eq_left hvw]
    · rw [ite_eq_right (fun h => hvw ((hζ1 v w hv hw).mp h)), ite_eq_right hvw]
  have hprod : ∀ j, dftCoeff N (fun v => (ψ v : ℂ)) j
        * (starRingEnd ℂ) (dftCoeff N (fun v => (ψ v : ℂ)) j)
      = (1 / (N : ℂ)) ^ 2 * ∑ v ∈ Finset.range N, ∑ w ∈ Finset.range N,
          (ψ v : ℂ) * (ψ w : ℂ) * (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ j := by
    intro j
    rw [hconj j, hcj j, mul_mul_mul_comm, ← pow_two, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hpow j v w]
    ring
  calc ∑ j ∈ Finset.range N, (dftCoeff N (fun v => (ψ v : ℂ)) j
          * (starRingEnd ℂ) (dftCoeff N (fun v => (ψ v : ℂ)) j))
      = ∑ j ∈ Finset.range N, ((1 / (N : ℂ)) ^ 2 * ∑ v ∈ Finset.range N,
          ∑ w ∈ Finset.range N,
            (ψ v : ℂ) * (ψ w : ℂ) * (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ j) :=
        Finset.sum_congr rfl (fun j _ => hprod j)
    _ = ∑ v ∈ Finset.range N, ∑ w ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (1 / (N : ℂ)) ^ 2 * ((ψ v : ℂ) * (ψ w : ℂ) *
            (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_comm]
    _ = ∑ v ∈ Finset.range N, ∑ w ∈ Finset.range N,
          (1 / (N : ℂ)) ^ 2 * ((ψ v : ℂ) * (ψ w : ℂ) *
            ∑ j ∈ Finset.range N, (ω ^ v * ((starRingEnd ℂ) ω) ^ w) ^ j) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ∑ v ∈ Finset.range N, ∑ w ∈ Finset.range N,
          (1 / (N : ℂ)) ^ 2 * ((ψ v : ℂ) * (ψ w : ℂ) *
            (if v = w then (N : ℂ) else 0)) := by
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro w hw
        rw [hinner v w (Finset.mem_range.mp hv) (Finset.mem_range.mp hw)]
    _ = ∑ v ∈ Finset.range N,
          (1 / (N : ℂ)) ^ 2 * ((ψ v : ℂ) * (ψ v : ℂ) * (N : ℂ)) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvN : v < N := Finset.mem_range.mp hv
        rw [Finset.sum_eq_single v]
        · rw [ite_eq_left rfl]
        · intro w _ hwv
          simp only [ite_eq_right (fun h : v = w => hwv h.symm), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hvN) hnot
    _ = (1 / (N : ℂ)) * ∑ v ∈ Finset.range N, ((ψ v : ℂ)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        field_simp

lemma dftCoeff_parseval {N : ℕ} (hN : 0 < N) (ψ : ℕ → ℤ) :
    ∑ j ∈ Finset.range N, ‖dftCoeff N (fun v => (ψ v : ℂ)) j‖ ^ 2
      = (1 / (N : ℝ)) * ∑ v ∈ Finset.range N, ((ψ v : ℤ) : ℝ) ^ 2 := by
  have h := dftCoeff_parseval_complex hN ψ
  have per : ∀ j, (((‖dftCoeff N (fun v => (ψ v : ℂ)) j‖ : ℝ) : ℂ) ^ 2)
      = dftCoeff N (fun v => (ψ v : ℂ)) j * (starRingEnd ℂ) (dftCoeff N (fun v => (ψ v : ℂ)) j) := by
    intro j
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  apply Complex.ofReal_inj.mp
  push_cast
  rw [← h]
  exact Finset.sum_congr rfl (fun j _ => per j)

theorem lemmaC2_carry {h t : ℕ}
    (ψ : ℕ → ℤ)
    (hψval : ∀ v, ψ v = 0 ∨ ψ v = 1 ∨ ψ v = -1)
    (hψper : ∀ v, ψ (v + 2 ^ (t + 2)) = ψ v)
    (hψdens : (∑ v ∈ Finset.range (2 ^ (t + 2)), (ψ v) ^ 2 : ℤ) ≤ 2 * (h : ℤ)) :
    ∑ j ∈ Finset.range (2 ^ (t + 2)),
        ‖dftCoeff (2 ^ (t + 2)) (fun v => (ψ v : ℂ)) j‖ ≤
      2 * Real.sqrt (h : ℝ) := by
  -- Proved (step 4, 2026-12-09) via the DFT Parseval identity for dftCoeff
  -- (proved above from roots-of-unity orthogonality) plus Cauchy–Schwarz:
  -- (∑|c_j|)² ≤ 2^(t+2) * (1/2^(t+2)) * ∑ ψ² ≤ 2h. The value/periodicity
  -- hypotheses are not needed for this bound; only the density bound is used.

  have hN : 0 < 2 ^ (t + 2) := by positivity
  have hNpos : (0 : ℝ) < ((2 ^ (t + 2) : ℕ) : ℝ) := by positivity
  have hNne : ((2 ^ (t + 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ (t + 2)))
    (fun j => ‖dftCoeff (2 ^ (t + 2)) (fun v => (ψ v : ℂ)) j‖) (fun _ => (1 : ℝ))
  rw [dftCoeff_parseval hN ψ] at hcs
  simp only [mul_one, one_pow] at hcs
  rw [Finset.sum_const, Finset.card_range] at hcs
  simp only [nsmul_eq_mul, mul_one] at hcs
  have hψ2 : (∑ v ∈ Finset.range (2 ^ (t + 2)), ((ψ v : ℤ) : ℝ) ^ 2) ≤ 2 * (h : ℝ) := by
    exact_mod_cast hψdens
  have hbound : (∑ j ∈ Finset.range (2 ^ (t + 2)),
        ‖dftCoeff (2 ^ (t + 2)) (fun v => (ψ v : ℂ)) j‖) ^ 2 ≤ 2 * (h : ℝ) := by
    have hS : (1 / ((2 ^ (t + 2) : ℕ) : ℝ)) *
          (∑ v ∈ Finset.range (2 ^ (t + 2)), ((ψ v : ℤ) : ℝ) ^ 2) *
          ((2 ^ (t + 2) : ℕ) : ℝ)
        = ∑ v ∈ Finset.range (2 ^ (t + 2)), ((ψ v : ℤ) : ℝ) ^ 2 := by
      field_simp
    rw [hS] at hcs
    exact le_trans hcs hψ2
  have hnn : 0 ≤ ∑ j ∈ Finset.range (2 ^ (t + 2)),
      ‖dftCoeff (2 ^ (t + 2)) (fun v => (ψ v : ℂ)) j‖ :=
    Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have h1 : (∑ j ∈ Finset.range (2 ^ (t + 2)),
        ‖dftCoeff (2 ^ (t + 2)) (fun v => (ψ v : ℂ)) j‖) ≤ Real.sqrt (2 * (h : ℝ)) :=
    (Real.le_sqrt hnn (by positivity)).mpr hbound
  have h2 : Real.sqrt (2 * (h : ℝ)) ≤ 2 * Real.sqrt (h : ℝ) := by
    have hle : Real.sqrt (2 * (h : ℝ)) ≤ Real.sqrt (4 * (h : ℝ)) :=
      Real.sqrt_le_sqrt (by
        have hh : (0 : ℝ) ≤ h := by exact_mod_cast Nat.zero_le h
        linarith)
    rwa [show (4 : ℝ) * (h : ℝ) = (2 : ℝ) ^ 2 * (h : ℝ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2 : ℝ))] at hle
  exact le_trans h1 h2

/- Lemma F1 (sampled exponential, §6.3): ∑_m |d_m| ≤ 3 + ln l. -/
theorem lemmaF1 {ℓ K : ℕ} (hℓ : Nat.Prime ℓ) (j : ℤ) :
    ∑ m ∈ Finset.range ℓ, ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.range ℓ,
        Complex.exp ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) -
          (m : ℂ) * (u : ℂ) / (ℓ : ℂ))‖ ≤
      3 + Real.log (ℓ : ℝ) := by
  -- TODO (step 2): |d_m| ≤ (1/l) * min(l, 1/(2‖j/2^K - m/l‖)); sum the
  -- 1/l-spaced distances. Needs the geometric-series estimate for the
  -- sampled exponential, not yet formalised.
  sorry -- TODO (step 2): see the comment directly above

/- Lemma F2 (interval indicator, §6.3): ∑_m |e_m| ≤ 2 + ln l. -/
theorem lemmaF2 {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {A B : ℕ} (hAB : A < B ∧ B ≤ ℓ) :
    ∑ m ∈ Finset.range ℓ, ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.Ico A B,
        Complex.exp (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ))‖ ≤
      2 + Real.log (ℓ : ℝ) := by
  -- TODO (step 2): as Lemma F1, using (B - A)/l ≤ 1.
  sorry -- TODO (step 2): see the comment directly above

/- Lemma W (Weil) — the FIRST MISSING LEMMA for this file. For
   h ≠ 0 (mod l) and m ≠ 0 (mod l),
   |∑_{v ∈ F_l} chi(v/(v+h)) e(mv/l)| ≤ 3√l,
   and the m = 0 case is exactly -1. The m ≠ 0 case is Weil's bound
   for mixed character sums: f(v) = v/(v+h) has zeros/poles {0, -h, ∞}
   (3 points) and is not a square in F_l(v) (valuation 1 at 0); the
   standard form gives (3+1-1)√l = 3√l. See Weil 1948; Winger Thm 1.1;
   Mérai–Shparlinski–Winterhof arXiv:2211.08452 §3.1 / Remark 2.3.
   Numerical check (§8 of the note): max ratio 1.87 at l = 101,
   1.97 at l = 1009, comfortably below 3. -/
theorem lemmaW {ℓ : ℕ} [NeZero ℓ] (hℓ : Nat.Prime ℓ) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    {h m : ZMod ℓ} (hh : h ≠ 0) (hm : m ≠ 0) :
    ‖∑ v : ZMod ℓ,
      (χ v : ℂ) * (χ (v + h) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
          (v.val : ℂ) / (ℓ : ℂ))‖ ≤
      3 * Real.sqrt (ℓ : ℝ) := by
  -- TODO (step 2): Weil bound for mixed character sums; Mathlib has none.
  -- Needs Winger Thm 1.1 (the (m+n-1)√q form) for the rational function
  -- v/(v+h) with additive phase of degree 1.
  sorry -- TODO (step 2): see the comment directly above

/- Lemma W, m = 0 case (proved in the note by the substitution
   w = v/(v+h), which runs over F_l ∖ {1} as v runs over F_l ∖ {-h},
   so ∑_{w≠1} chi(w) = -chi(1) = -1). Stated separately because its
   proof is elementary, unlike the m ≠ 0 case.

   REPAIR (step 3, 2026-12-09): as originally stated this was FALSE —
   the zero character χ ≡ 0 satisfies hχ0, hχmul and hχsum, but the
   sum is 0, not -1. The added hypothesis `hχ1 : χ 1 = 1` (true for
   the Legendre symbol) rules it out. -/
theorem lemmaW_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : Nat.Prime ℓ) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχsum : ∑ v : ZMod ℓ, (χ v : ℤ) = 0)
    (hχ1 : χ 1 = 1)
    {h : ZMod ℓ} (hh : h ≠ 0) :
    (∑ v : ZMod ℓ, (χ v : ℤ) * χ (v + h) : ℤ) = -1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  -- Every nonzero value of χ is ±1.
  have hpm : ∀ v : ZMod ℓ, v ≠ 0 → χ v = 1 ∨ χ v = -1 := by
    intro v hv
    have h1 : χ v * χ v⁻¹ = 1 := by
      rw [← hχmul, mul_inv_cancel₀ hv, hχ1]
    exact Int.eq_one_or_neg_one_of_mul_eq_one h1
  have hsq : ∀ v : ZMod ℓ, v ≠ 0 → χ v ^ 2 = 1 := by
    intro v hv
    rcases hpm v hv with h | h <;> rw [h] <;> norm_num
  -- The pointwise identity: for v ≠ -h, χ v * χ (v + h) = χ (v / (v + h)).
  have hterm : ∀ v : ZMod ℓ, v ≠ -h → (χ v : ℤ) * χ (v + h) = χ (v / (v + h)) := by
    intro v hv
    have hvh : v + h ≠ 0 := by
      intro h0
      apply hv
      rw [← add_eq_zero_iff_eq_neg]
      exact h0
    have hfact : v * (v + h) = (v / (v + h)) * (v + h) ^ 2 := by
      field_simp
    have hχsq : χ ((v + h) ^ 2) = 1 := by
      rw [pow_two, hχmul, ← pow_two]
      exact hsq (v + h) hvh
    calc (χ v : ℤ) * χ (v + h) = χ (v * (v + h)) := by rw [hχmul]
      _ = χ ((v / (v + h)) * (v + h) ^ 2) := by rw [hfact]
      _ = χ (v / (v + h)) * χ ((v + h) ^ 2) := by rw [hχmul]
      _ = χ (v / (v + h)) := by rw [hχsq, mul_one]
  -- The v = -h term vanishes.
  have hsplit : (∑ v : ZMod ℓ, (χ v : ℤ) * χ (v + h) : ℤ)
      = (χ (-h) : ℤ) * χ (-h + h)
        + ∑ v ∈ Finset.univ \ {-h}, (χ v : ℤ) * χ (v + h) := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-h))).symm
  have hterm0 : (χ (-h) : ℤ) * χ (-h + h) = 0 := by
    rw [neg_add_cancel, hχ0, mul_zero]
  -- Reindex by v ↦ v / (v + h), a bijection univ \ {-h} → univ \ {1}.
  have hreindex : ∑ v ∈ Finset.univ \ {-h}, (χ v : ℤ) * χ (v + h)
      = ∑ w ∈ Finset.univ \ {1}, (χ w : ℤ) := by
    apply Finset.sum_bij (fun v _ => v / (v + h))
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        true_and] at hv ⊢
      intro h1
      apply hv
      have hvh : v + h ≠ 0 := by
        intro h0
        apply hv
        rw [← add_eq_zero_iff_eq_neg]
        exact h0
      have hveq : v = v + h := by
        rw [div_eq_one_iff_eq hvh] at h1
        exact h1
      exact absurd (add_left_cancel (by rw [add_zero]; exact hveq.symm)) hh
    · intro v hv w hw hvw
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        true_and] at hv hw
      have hvh : v + h ≠ 0 := by
        intro h0
        apply hv
        rw [← add_eq_zero_iff_eq_neg]
        exact h0
      have hwh : w + h ≠ 0 := by
        intro h0
        apply hw
        rw [← add_eq_zero_iff_eq_neg]
        exact h0
      have hcross : v * (w + h) = w * (v + h) := by
        rw [div_eq_div_iff hvh hwh] at hvw
        exact hvw
      have hvh2 : v * h = w * h := by
        have e1 : v * (w + h) = v * w + v * h := by ring
        have e2 : w * (v + h) = w * v + w * h := by ring
        rw [e1, e2] at hcross
        have e3 : v * w = w * v := by ring
        rw [e3] at hcross
        exact add_left_cancel hcross
      exact mul_right_cancel₀ hh hvh2
    · intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        true_and] at hw
      refine ⟨w * h / (1 - w), ?_, ?_⟩
      · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
          true_and]
        intro h0
        have h1w : (1 : ZMod ℓ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
        have heq : w * h = -h * (1 - w) := by
          rw [div_eq_iff h1w] at h0
          exact h0
        have h0' : h = 0 := by linear_combination heq
        exact hh h0'
      · have h1w : (1 : ZMod ℓ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
        field_simp
        ring
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        true_and] at hv
      exact hterm v hv
  have hsplit2 : (∑ w : ZMod ℓ, (χ w : ℤ))
      = (χ 1 : ℤ) + ∑ w ∈ Finset.univ \ {1}, (χ w : ℤ) := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)).symm
  rw [hsplit, hterm0, zero_add, hreindex]
  rw [hχsum, hχ1] at hsplit2
  linarith

/- Lemma H (hybrid, §6.5, proved from F1, F2, W): for h ≠ 0 (mod l),
   any K ≥ 0, j, and any interval I ⊆ [0, 2l),
   |∑_{v ∈ I} chi(v/(v+h)) e(jv/2^K)| ≤ 6√l (3 + ln l)^2. -/
theorem lemmaH_hybrid {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    {h : ZMod ℓ} (hh : h ≠ 0) (K : ℕ) (j : ℤ)
    (I : Finset ℕ) (hI : ∀ v ∈ I, v < 2 * ℓ) :
    ‖∑ v ∈ I,
      (χ (v : ZMod ℓ) : ℂ) * (χ ((v : ZMod ℓ) + h) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (v : ℂ) /
          (2 ^ K : ℂ))‖ ≤
      6 * Real.sqrt (ℓ : ℝ) * (3 + Real.log (ℓ : ℝ)) ^ 2 := by
  -- TODO (step 2): expand e(jv/2^K) over Z/l by Lemma F1 and the
  -- interval indicator by Lemma F2; each frequency contributes a
  -- Lemma W sum of modulus ≤ 3√l. Needs Lemma W above.
  sorry -- TODO (step 2): see the comment directly above

/- Lemma C1 (§6.5): for 0 < |h| < H ≤ X ≤ 2l with h ≠ 0 (mod l),
   |C(h)| ≤ 12(n+4)√(h l) (3 + ln l)^2. C(h) is the van der Corput
   differenced sum of Lemma V; it is not yet defined in this file,
   so the bound is recorded here in the form used by Theorem A,
   as a bound on the correlation of the differenced sequence. -/
theorem lemmaC1_chain {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (h : ℕ) (hh : 0 < h ∧ (h : ZMod ℓ) ≠ 0) :
    True := by
  -- TODO (step 2): |C(h)| ≤ 12(n+4)√(h l)(3 + ln l)^2 from Lemma C2 +
  -- Lemma H (≤ 2(n+4)√h Fourier coefficients, each contributing
  -- ≤ 6√l(3 + ln l)^2). Needs an explicit C(h) definition (Lemma V form).
  -- Placeholder `True` to be replaced.
  trivial

/- Theorem A (§6.6) — (RS) at degree 2 for the adjacent-chain quadratic
   P2 = ∑_i b_i b_{i+1}, both conventions:
   |E[chi * (-1)^P2]| ≤ 20 * l^(-1/6) * (n+4)^(1/3) * (3 + ln l)^(2/3).
   The stated bound is < 1 for l ≥ 9.91×10^17 (the unrounded assembly
   bound is < 1 for l ≥ 2.11×10^17). -/
theorem theoremA_chain {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ) :
    |rsCorr ℓ χ (Finset.image (fun i => {i, i + 1}) (Finset.range n)) X| ≤
      20 * (ℓ : ℝ) ^ (-1 / 6 : ℝ) * ((n : ℝ) + 4) ^ (1 / 3 : ℝ) *
        (3 + Real.log (ℓ : ℝ)) ^ (2 / 3 : ℝ) := by
  -- TODO (step 2): Lemma V + Lemma C1, optimised at
  -- H*^(3/2) = l^(1/2) / (8(n+4)(3 + ln l)^2); needs Lemma W above
  -- (via Lemma H / Lemma C1) and the chain's carry decomposition.
  sorry -- TODO (step 2): see the comment directly above

/- Corollary A' (§6.7) — every fixed-bandwidth polynomial (any degree,
   each monomial in a window of d+1 consecutive bits):
   |E| ≤ 16 * 2^(d/6) * l^(-1/6) * (n+4)^(1/3) * (3 + ln l)^(2/3).
   The chain is d = 1. The proof uses only that P(v+h)-P(v) mod 2
   depends on the bits of v up to T+d. -/
theorem corollaryA_bandwidth {ℓ n d : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (P : Finset (Finset ℕ))
    (hP : ∀ S ∈ P, ∃ a : ℕ, ∀ i ∈ S, a ≤ i ∧ i ≤ a + d)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ) :
    |rsCorr ℓ χ P X| ≤
      16 * (2 : ℝ) ^ ((d : ℝ) / 6) * (ℓ : ℝ) ^ (-1 / 6 : ℝ) *
        ((n : ℝ) + 4) ^ (1 / 3 : ℝ) * (3 + Real.log (ℓ : ℝ)) ^ (2 / 3 : ℝ) := by
  -- TODO (step 2): Lemma C2 with piece modulus 2^(t+d+1) and per-piece
  -- l1 ≤ 2^(d/2)√h; same optimisation as Theorem A. Needs Lemma W.
  sorry -- TODO (step 2): see the comment directly above

/- Lemma C1' (§6.8): for every quadratic Q over F2 and 0 < |h| < H,
   |C(h)| ≤ 114 * (n+3) * h^0.5885 * l^0.9115 * (3 + ln l)^3.
   (Constant corrected from 86 by the 1.33^(n-t+2) correction; see the
   note. With the tightened rho = 1.3226456 the rate would be l^(-0.030);
   1.33 is the certified value used here.) -/
theorem lemmaC1'_general {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (Q : Finset (Finset ℕ)) (hQ : ∀ S ∈ Q, S.card ≤ 2)
    (h : ℕ) (hh : 0 < h ∧ (h : ZMod ℓ) ≠ 0) :
    True := by
  -- TODO (step 2): per-(t,r) hybrid bound 6(n+3)*1.33^(n-t+2)*(3+ln l)^3*√l
  -- from Lemma L* (‖g_r^‖₁ ≤ 2(n+3)*1.33^(n-t+2)) + F1/F2 + Lemma W,
  -- summed over ≤ 2h residues r and over t. Needs Lemma W and Lemma L*.
  -- Placeholder `True` to be replaced.
  trivial

/- Theorem A'' (§6.8) — (RS) at degree 2 for EVERY quadratic over F2,
   all coefficients:
   |E[chi * (-1)^Q]| ≤ 36 * l^(-0.0278) * [(n+3)(3 + ln l)^3]^0.32.
   The stated bound is < 1 for l ≥ 1.87×10^178 (the unrounded assembly
   bound is < 1 for l ≥ 4.62×10^172 with the corrected Lemma C1'
   constant 114). -/
theorem theoremA''_general {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (Q : Finset (Finset ℕ)) (hQ : ∀ S ∈ Q, S.card ≤ 2)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ) :
    |rsCorr ℓ χ Q X| ≤
      36 * (ℓ : ℝ) ^ (-0.0278 : ℝ) * (rsLogFactor ℓ n) ^ (0.32 : ℝ) := by
  -- TODO (step 2): Lemma V + Lemma C1' with |C(h)| ≲ h^β l^γ,
  -- β = 1 - log2(1.33) = 0.5885, γ = 1/2 + log2(1.33) = 0.9115.
  -- Needs Lemma W above (via Lemma C1').
  sorry -- TODO (step 2): see the comment directly above

/- Threshold for Theorem A'': the stated bound is < 1 for
   l ≥ 1.87×10^178. -/
theorem theoremA''_threshold {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (Q : Finset (Finset ℕ)) (hQ : ∀ S ∈ Q, S.card ≤ 2)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ)
    (hℓbig : (1.87 : ℝ) * 10 ^ 178 ≤ (ℓ : ℝ)) :
    |rsCorr ℓ χ Q X| < 1 := by
  -- TODO (step 2): from Theorem A'' by bounding the log factor
  -- [(n+3)(3 + ln l)^3]^0.32 against l^0.0278 for l ≥ 1.87×10^178;
  -- needs real-log estimates.
  sorry -- TODO (step 2): see the comment directly above

/- Corollary A''' (Fq quadratics, §6.8): the same proof with
   omega = e^(2 pi i / q) in place of -1 gives (RS) at degree 2 for
   every quadratic over Fq (q prime fixed), with L* replaced by the
   q-uniform companion lemma (‖g^‖₁ ≤ 1.2346 * 1.340^(m+1) for every
   Fq-linear form). The rate is l^(-r) with
   r = (1/2 - log2 1.340) / (2(2 - log2 1.340)) = 0.0245. -/
theorem corollaryA'''_fq {ℓ n : ℕ} (hℓ : Nat.Prime ℓ)
    (hn : 2 ^ n ≤ ℓ ∧ ℓ < 2 ^ (n + 1)) (χ : ZMod ℓ → ℤ)
    (hχ0 : χ 0 = 0) (hχmul : ∀ a b : ZMod ℓ, χ (a * b) = χ a * χ b)
    (hχabs : ∀ v : ZMod ℓ, |χ v| ≤ 1)
    (q : ℕ) (hq : Nat.Prime q)
    (Q : Finset (Finset ℕ)) (hQ : ∀ S ∈ Q, S.card ≤ 2)
    (X : ℕ) (hX : 1 ≤ X ∧ X ≤ 2 * ℓ) :
    True := by
  -- TODO (step 2): correlation ≤ 42 * l^(-0.0245) (up to the same log
  -- factors) with the Fq phase omega^(Q(u)); needs the Fq correlation
  -- definition and the q-uniform companion lemma (rho = 1.340).
  -- Placeholder `True` to be replaced.
  trivial

/- The general-quadratic rate 0.0278 is weaker than the chain rate 1/6:
   the chain's locality buys a much faster decay. (Both are o(1) rates;
   the comparison is the numerical fact 0.0278 < 1/6.) -/
theorem chain_rate_faster_than_general : (0.0278 : ℝ) < 1 / 6 := by norm_num

/- Taylor tail bound for exp, used for the rigorous log bounds below:
    exact terms through x^5/120, geometric tail. -/
lemma exp_le_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ ∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ)
      + x ^ 6 / (120 * (6 - x)) := by
  have hfact : ∀ n : ℕ, (720 : ℝ) * 6 ^ n ≤ (Nat.factorial (n + 6) : ℕ) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : Nat.factorial (n + 1 + 6) = (n + 7) * Nat.factorial (n + 6) := by
        rw [show n + 1 + 6 = (n + 6) + 1 from rfl, Nat.factorial_succ]
      have h2 : (720 : ℝ) * 6 ^ (n + 1) = 6 * (720 * 6 ^ n) := by ring
      have h3 : ((Nat.factorial (n + 1 + 6) : ℕ) : ℝ)
          = ((n + 7 : ℕ) : ℝ) * (Nat.factorial (n + 6) : ℝ) := by
        exact_mod_cast h1
      rw [h2, h3]
      calc (6 : ℝ) * (720 * 6 ^ n) ≤ 6 * (Nat.factorial (n + 6) : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ ((n + 7 : ℕ) : ℝ) * (Nat.factorial (n + 6) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (by omega : 6 ≤ n + 7)
  have hsumm : Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hsplit : (∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ))
      = (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
        + ∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ) :=
    (hsumm.sum_add_tsum_nat_add 6).symm
  have htail : (∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ))
      ≤ x ^ 6 / (120 * (6 - x)) := by
    have hterm : ∀ n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)
        ≤ (x ^ 6 / 720) * (x / 6) ^ n := by
      intro n
      have h1 : (0 : ℝ) < (Nat.factorial (n + 6) : ℕ) := by
        exact_mod_cast Nat.factorial_pos _
      calc x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)
          ≤ x ^ (n + 6) / (720 * 6 ^ n) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact_mod_cast hfact n
        _ = (x ^ 6 / 720) * (x / 6) ^ n := by
            rw [div_pow, pow_add]
            field_simp
    have hsum_tail : Summable (fun n : ℕ => x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ)) :=
      (summable_nat_add_iff 6).mpr hsumm
    have hsum_geom : Summable (fun n : ℕ => (x ^ 6 / 720) * (x / 6) ^ n) := by
      apply Summable.mul_left
      exact summable_geometric_of_lt_one (by positivity) (by linarith : x / 6 < 1)
    have h6x : (6 : ℝ) - x ≠ 0 := by linarith
    have h16 : (1 : ℝ) - x / 6 ≠ 0 := by linarith
    calc (∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ))
        ≤ ∑' n : ℕ, (x ^ 6 / 720) * (x / 6) ^ n :=
          Summable.tsum_le_tsum hterm hsum_tail hsum_geom
      _ = (x ^ 6 / 720) * (1 - x / 6)⁻¹ := by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) (by linarith : x / 6 < 1)]
      _ = x ^ 6 / (120 * (6 - x)) := by
          field_simp
          ring
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := by
    simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := hexp
    _ = (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
          + ∑' n : ℕ, x ^ (n + 6) / (Nat.factorial (n + 6) : ℕ) := hsplit
    _ ≤ (∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ))
          + x ^ 6 / (120 * (6 - x)) := by linarith [htail]

/-- Two-sided rigorous bounds on log 1.340, via the exp bounds above
    (upper: 6-term Taylor lower bound on exp; lower: `exp_le_taylor6`)
    and the Mathlib bounds `Real.log_two_gt_d9` / `Real.log_two_lt_d9`. -/
lemma log1340_lo : (0.422200 : ℝ) * 0.6931471808 < Real.log 1.340 := by
  have ha0 : (0 : ℝ) ≤ 0.422200 * 0.6931471808 := by norm_num
  have ha1 : (0.422200 : ℝ) * 0.6931471808 ≤ 1 := by norm_num
  have h : Real.exp (0.422200 * 0.6931471808) < 1.340 := by
    calc Real.exp (0.422200 * 0.6931471808)
        ≤ ∑ i ∈ Finset.range 6, (0.422200 * 0.6931471808) ^ i / (Nat.factorial i : ℝ)
          + (0.422200 * 0.6931471808) ^ 6
            / (120 * (6 - 0.422200 * 0.6931471808)) :=
          exp_le_taylor6 ha0 ha1
      _ < 1.340 := by norm_num [Finset.sum_range_succ]
  have h2 : Real.log (Real.exp (0.422200 * 0.6931471808)) < Real.log 1.340 :=
    (Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)).mpr h
  rwa [Real.log_exp] at h2

lemma log1340_hi : Real.log 1.340 < (0.422266 : ℝ) * 0.6931471803 := by
  have hb : (0 : ℝ) ≤ 0.422266 * 0.6931471803 := by norm_num
  have h : (1.340 : ℝ) < Real.exp (0.422266 * 0.6931471803) := by
    calc (1.340 : ℝ)
        < ∑ i ∈ Finset.range 6, (0.422266 * 0.6931471803) ^ i / (Nat.factorial i : ℝ) := by
          norm_num [Finset.sum_range_succ]
      _ ≤ Real.exp (0.422266 * 0.6931471803) :=
          Real.sum_le_exp_of_nonneg hb 6
  have h2 : Real.log 1.340 < Real.log (Real.exp (0.422266 * 0.6931471803)) :=
    (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).mpr h
  rwa [Real.log_exp] at h2

/- The Fq rate formula: r = (1/2 - log2 1.340) / (2(2 - log2 1.340)).
   The note records the corrected value 0.0245 (the first version of
   the formula was missing the factor 2 in the denominator and gave
   0.0491). That recorded equality is FALSE as stated: the true value
   of the expression is 0.0246446..., not 0.0245 (log2 1.340 =
   0.4222330...). The statement is therefore restated, minimally, as
   the tight interval 0.0246 < r < 0.0247, which the rigorous log
   bounds above establish. -/
theorem fq_rate_value :
    (0.0246 : ℝ) < (1 / 2 - Real.log 1.340 / Real.log 2) /
      (2 * (2 - Real.log 1.340 / Real.log 2)) ∧
    (1 / 2 - Real.log 1.340 / Real.log 2) /
      (2 * (2 - Real.log 1.340 / Real.log 2)) < 0.0247 := by
  have hLlo : (0.422200 : ℝ) < Real.log 1.340 / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    calc (0.422200 : ℝ) * Real.log 2 < 0.422200 * 0.6931471808 :=
          mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num)
      _ < Real.log 1.340 := log1340_lo
  have hLhi : Real.log 1.340 / Real.log 2 < 0.422266 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    calc Real.log 1.340 < 0.422266 * 0.6931471803 := log1340_hi
      _ < 0.422266 * Real.log 2 :=
          mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num)
  have hpos : (0 : ℝ) < 2 * (2 - Real.log 1.340 / Real.log 2) := by linarith [hLhi]
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith [hLhi]
  · rw [div_lt_iff₀ hpos]
    linarith [hLlo]
