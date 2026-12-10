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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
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

/- Helper: shifting a range sum by `h` does not change it, when the summand
   vanishes below `h` and at/above `M`. -/
lemma sum_range_shift {g : ℕ → ℂ} {M h : ℕ} (hhM : h ≤ M)
    (hlo : ∀ j, j < h → g j = 0) (hhi : ∀ j, M ≤ j → g j = 0) :
    ∑ i ∈ Finset.range M, g (i + h) = ∑ j ∈ Finset.range M, g j := by
  have hsplit : ∑ j ∈ Finset.range M, g j
      = ∑ j ∈ Finset.range (M - h), g (h + j) := by
    conv_lhs => rw [show M = h + (M - h) by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun j hj => hlo j (Finset.mem_range.mp hj)), zero_add]
  rw [hsplit]
  conv_lhs => rw [show M = (M - h) + h by omega, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range h, g (M - h + i + h) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have he : M - h + i + h = M + i := by omega
    rw [he]
    exact hhi _ (by omega)
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]

/- Helper: a sum over the integer interval `[-H, X]` is a range sum. -/
lemma sum_Icc_negH_eq_sum_range {H X : ℕ} (f : ℤ → ℂ) :
    ∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ), f v
      = ∑ j ∈ Finset.range (X + H + 1), f ((j : ℤ) - (H : ℤ)) := by
  apply Finset.sum_nbij' (fun v => (v + (H : ℤ)).toNat) (fun j => (j : ℤ) - (H : ℤ))
  · intro v hv
    rw [Finset.mem_Icc] at hv
    show (v + (H : ℤ)).toNat ∈ Finset.range (X + H + 1)
    rw [Finset.mem_range]
    have hnn : (0 : ℤ) ≤ v + (H : ℤ) := by omega
    have hcast : ((v + (H : ℤ)).toNat : ℤ) = v + (H : ℤ) := Int.toNat_of_nonneg hnn
    have hle : ((v + (H : ℤ)).toNat : ℤ) < (X : ℤ) + (H : ℤ) + 1 := by
      rw [hcast]; omega
    exact_mod_cast hle
  · intro j hj
    rw [Finset.mem_range] at hj
    show (j : ℤ) - (H : ℤ) ∈ Finset.Icc (-(H : ℤ)) (X : ℤ)
    rw [Finset.mem_Icc]
    constructor <;> omega
  · intro v hv
    rw [Finset.mem_Icc] at hv
    show ((v + (H : ℤ)).toNat : ℤ) - (H : ℤ) = v
    have hnn : (0 : ℤ) ≤ v + (H : ℤ) := by omega
    rw [Int.toNat_of_nonneg hnn]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    show ((j : ℤ) - (H : ℤ) + (H : ℤ)).toNat = j
    rw [show (j : ℤ) - (H : ℤ) + (H : ℤ) = (j : ℤ) by ring, Int.toNat_natCast]
  · intro v hv
    rw [Finset.mem_Icc] at hv
    show f v = f (((v + (H : ℤ)).toNat : ℤ) - (H : ℤ))
    have hnn : (0 : ℤ) ≤ v + (H : ℤ) := by omega
    rw [Int.toNat_of_nonneg hnn]
    congr 1
    omega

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

  set S : ℂ := ∑ u ∈ Finset.range X, a (u : ℤ) with hSdef
  set B : ℕ → ℂ := fun i => a ((i : ℤ) - (H : ℤ)) with hBdef
  set w : ℕ → ℂ := fun i => ∑ h ∈ Finset.range H, B (i + h) with hwdef
  set C : ℤ → ℂ := fun d => ∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ),
    a v * (starRingEnd ℂ) (a (v + d)) with hCdef
  have hH1 : 1 ≤ H := hH.1
  have hHX : H ≤ X := hH.2
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  -- Step 1: shift identity
  have hshift : ∀ h ∈ Finset.range H, ∑ i ∈ Finset.range (X + H), B (i + h) = S := by
    intro h hh
    have hhH : h < H := Finset.mem_range.mp hh
    have hloa : ∀ j, j < h → (fun j => a ((j : ℤ) - (H : ℤ))) j = 0 := by
      intro j hj
      show a ((j : ℤ) - (H : ℤ)) = 0
      apply ha
      left
      have hj' : (j : ℤ) < (h : ℤ) := by exact_mod_cast hj
      have hh' : (h : ℤ) < (H : ℤ) := by exact_mod_cast hhH
      omega
    have hhia : ∀ j, X + H ≤ j → (fun j => a ((j : ℤ) - (H : ℤ))) j = 0 := by
      intro j hj
      show a ((j : ℤ) - (H : ℤ)) = 0
      apply ha
      right
      have hj' : (X : ℤ) + (H : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
      omega
    have hsh := sum_range_shift (M := X + H) (h := h)
      (g := fun j => a ((j : ℤ) - (H : ℤ))) (by omega) hloa hhia
    have e1 : ∑ i ∈ Finset.range (X + H), B (i + h)
        = ∑ i ∈ Finset.range (X + H), a (((i + h : ℕ) : ℤ) - (H : ℤ)) :=
      Finset.sum_congr rfl (fun i _ => rfl)
    have hsh' : ∑ i ∈ Finset.range (X + H), a (((i + h : ℕ) : ℤ) - (H : ℤ))
        = ∑ j ∈ Finset.range (X + H), a ((j : ℤ) - (H : ℤ)) := hsh
    rw [e1, hsh']
    conv_lhs => rw [show X + H = H + X by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun j hj => by
      have hj' : j < H := Finset.mem_range.mp hj
      show a ((j : ℤ) - (H : ℤ)) = 0
      apply ha
      left
      have hj'' : (j : ℤ) < (H : ℤ) := by exact_mod_cast hj'
      omega), zero_add]
    rw [hSdef]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    push_cast
    ring
  -- Step 2: H • S = ∑ w
  have hHS : (H : ℂ) * S = ∑ i ∈ Finset.range (X + H), w i := by
    calc (H : ℂ) * S = (Finset.range H).card • S := by
            rw [Finset.card_range, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.range H, S := by rw [Finset.sum_const]
      _ = ∑ h ∈ Finset.range H, ∑ i ∈ Finset.range (X + H), B (i + h) := by
            apply Finset.sum_congr rfl
            intro h hh
            exact (hshift h hh).symm
      _ = ∑ i ∈ Finset.range (X + H), ∑ h ∈ Finset.range H, B (i + h) :=
            Finset.sum_comm
      _ = ∑ i ∈ Finset.range (X + H), w i :=
            Finset.sum_congr rfl (fun i _ => rfl)
  -- Step 3: Cauchy–Schwarz in i
  have hCS : ((H : ℝ) ^ 2) * ‖S‖ ^ 2
      ≤ ((X : ℝ) + H) * ∑ i ∈ Finset.range (X + H), ‖w i‖ ^ 2 := by
    have h1 : ‖(H : ℂ) * S‖ ^ 2 ≤ (∑ i ∈ Finset.range (X + H), ‖w i‖) ^ 2 := by
      rw [hHS]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le (Finset.range (X + H)) w) 2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (X + H))
      (fun i => ‖w i‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow] at h2
    rw [Finset.sum_const, Finset.card_range] at h2
    simp only [nsmul_eq_mul, mul_one] at h2
    push_cast at h2
    have h3 : ‖(H : ℂ) * S‖ = (H : ℝ) * ‖S‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [h3] at h1
    have h4 : ((H : ℝ) * ‖S‖) ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by ring
    rw [h4] at h1
    exact le_trans h1 (by rw [mul_comm]; exact h2)
  -- Step 4: expansion identity
  have hCeq : ∀ h1 ∈ Finset.range H, ∀ h2 ∈ Finset.range H,
      ∑ i ∈ Finset.range (X + H), B (i + h1) * (starRingEnd ℂ) (B (i + h2))
        = C ((h2 : ℤ) - (h1 : ℤ)) := by
    intro h1 hh1 h2 hh2
    have hh1' : h1 < H := Finset.mem_range.mp hh1
    have hh2' : h2 < H := Finset.mem_range.mp hh2
    set g : ℕ → ℂ := fun j => a ((j : ℤ) - (H : ℤ))
      * (starRingEnd ℂ) (a ((j : ℤ) - (H : ℤ) + ((h2 : ℤ) - (h1 : ℤ)))) with hgdef
    have hL : ∑ i ∈ Finset.range (X + H), B (i + h1) * (starRingEnd ℂ) (B (i + h2))
        = ∑ i ∈ Finset.range (X + H), g (i + h1) := by
      apply Finset.sum_congr rfl
      intro i _
      show a (((i + h1 : ℕ) : ℤ) - (H : ℤ)) * (starRingEnd ℂ) (a (((i + h2 : ℕ) : ℤ) - (H : ℤ)))
          = a (((i + h1 : ℕ) : ℤ) - (H : ℤ))
            * (starRingEnd ℂ) (a (((i + h1 : ℕ) : ℤ) - (H : ℤ) + ((h2 : ℤ) - (h1 : ℤ))))
      congr 1
      congr 1
      congr 1
      push_cast
      ring
    have hsh : ∑ i ∈ Finset.range (X + H), g (i + h1)
        = ∑ j ∈ Finset.range (X + H), g j := by
      apply sum_range_shift (M := X + H) (h := h1) (g := g)
      · omega
      · intro j hj
        have hneg : (j : ℤ) - (H : ℤ) < 0 := by
          have hj' : (j : ℤ) < (h1 : ℤ) := by exact_mod_cast hj
          have hh1'' : (h1 : ℤ) < (H : ℤ) := by exact_mod_cast hh1'
          omega
        show a ((j : ℤ) - (H : ℤ)) * (starRingEnd ℂ)
            (a ((j : ℤ) - (H : ℤ) + ((h2 : ℤ) - (h1 : ℤ)))) = 0
        rw [ha _ (Or.inl hneg), zero_mul]
      · intro j hj
        have hge : (X : ℤ) ≤ (j : ℤ) - (H : ℤ) := by
          have hj' : (X : ℤ) + (H : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
          omega
        show a ((j : ℤ) - (H : ℤ)) * (starRingEnd ℂ)
            (a ((j : ℤ) - (H : ℤ) + ((h2 : ℤ) - (h1 : ℤ)))) = 0
        rw [ha _ (Or.inr hge), zero_mul]
    have hR : C ((h2 : ℤ) - (h1 : ℤ)) = ∑ j ∈ Finset.range (X + H), g j := by
      have hCrange : C ((h2 : ℤ) - (h1 : ℤ)) = ∑ j ∈ Finset.range (X + H + 1), g j := by
        show (∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ),
              a v * (starRingEnd ℂ) (a (v + ((h2 : ℤ) - (h1 : ℤ)))))
            = ∑ j ∈ Finset.range (X + H + 1), g j
        rw [sum_Icc_negH_eq_sum_range]
      rw [hCrange, Finset.sum_range_succ]
      have hgM : g (X + H) = 0 := by
        show a (((X + H : ℕ) : ℤ) - (H : ℤ)) * (starRingEnd ℂ)
            (a (((X + H : ℕ) : ℤ) - (H : ℤ) + ((h2 : ℤ) - (h1 : ℤ)))) = 0
        rw [show (((X + H : ℕ) : ℤ) - (H : ℤ)) = (X : ℤ) by push_cast; ring,
          ha _ (Or.inr (le_refl _)), zero_mul]
      rw [hgM, add_zero]
    rw [hL, hsh, ← hR]
  have hexp : (∑ i ∈ Finset.range (X + H), ‖w i‖ ^ 2 : ℝ)
      ≤ ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, ‖C ((h2 : ℤ) - (h1 : ℤ))‖ := by
    have hid : ((∑ i ∈ Finset.range (X + H), ‖w i‖ ^ 2 : ℝ) : ℂ)
        = ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, C ((h2 : ℤ) - (h1 : ℤ)) := by
      have per : ∀ i, (((‖w i‖ : ℝ) : ℂ) ^ 2) = w i * (starRingEnd ℂ) (w i) := by
        intro i
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [Complex.ofReal_sum]
      calc ∑ i ∈ Finset.range (X + H), ((‖w i‖ ^ 2 : ℝ) : ℂ)
          = ∑ i ∈ Finset.range (X + H), (((‖w i‖ : ℝ) : ℂ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Complex.ofReal_pow]
        _ = ∑ i ∈ Finset.range (X + H), w i * (starRingEnd ℂ) (w i) :=
            Finset.sum_congr rfl (fun i _ => per i)
        _ = ∑ i ∈ Finset.range (X + H), ∑ h1 ∈ Finset.range H,
              ∑ h2 ∈ Finset.range H,
              B (i + h1) * (starRingEnd ℂ) (B (i + h2)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [show w i = ∑ h ∈ Finset.range H, B (i + h) from rfl,
              map_sum, Finset.sum_mul_sum]
        _ = ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H,
              ∑ i ∈ Finset.range (X + H),
              B (i + h1) * (starRingEnd ℂ) (B (i + h2)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro h1 _
            rw [Finset.sum_comm]
        _ = ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, C ((h2 : ℤ) - (h1 : ℤ)) := by
            apply Finset.sum_congr rfl
            intro h1 hh1
            apply Finset.sum_congr rfl
            intro h2 hh2
            exact hCeq h1 hh1 h2 hh2
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hid
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))] at hnorm
    rw [hnorm]
    calc ‖∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, C ((h2 : ℤ) - (h1 : ℤ))‖
        ≤ ∑ h1 ∈ Finset.range H, ‖∑ h2 ∈ Finset.range H, C ((h2 : ℤ) - (h1 : ℤ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, ‖C ((h2 : ℤ) - (h1 : ℤ))‖ :=
          Finset.sum_le_sum (fun h1 _ => norm_sum_le _ _)
  -- Step 5: fiber count
  have hfib : ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, ‖C ((h2 : ℤ) - (h1 : ℤ))‖
      ≤ (H : ℝ) * ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by
    have hinner : ∀ h1 ∈ Finset.range H,
        ∑ h2 ∈ Finset.range H, ‖C ((h2 : ℤ) - (h1 : ℤ))‖
          ≤ ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by
      intro h1 hh1
      have hh1' : h1 < H := Finset.mem_range.mp hh1
      set φ : ℕ → ℕ := fun h2 => ((h2 : ℤ) - (h1 : ℤ) + (H : ℤ)).toNat with hφdef
      have hnnφ : ∀ h2 : ℕ, (0 : ℤ) ≤ (h2 : ℤ) - (h1 : ℤ) + (H : ℤ) := by
        intro h2
        have h1le : (h1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast (le_of_lt hh1')
        have h2nn : (0 : ℤ) ≤ (h2 : ℤ) := by exact_mod_cast Nat.zero_le h2
        omega
      have hφinj : Set.InjOn φ (Finset.range H) := by
        intro a ha b hb hab
        have h1' : (((a : ℤ) - (h1 : ℤ) + (H : ℤ)).toNat : ℤ)
            = (a : ℤ) - (h1 : ℤ) + (H : ℤ) := Int.toNat_of_nonneg (hnnφ a)
        have h2' : (((b : ℤ) - (h1 : ℤ) + (H : ℤ)).toNat : ℤ)
            = (b : ℤ) - (h1 : ℤ) + (H : ℤ) := Int.toNat_of_nonneg (hnnφ b)
        have hab' := congrArg (fun n : ℕ => (n : ℤ)) hab
        simp only [hφdef] at hab'
        rw [h1', h2'] at hab'
        have hcast : (a : ℤ) = (b : ℤ) := by omega
        exact_mod_cast hcast
      have hφmem : ∀ h2 ∈ Finset.range H, φ h2 ∈ Finset.range (2 * H) := by
        intro h2 hh2
        have hh2' : h2 < H := Finset.mem_range.mp hh2
        rw [Finset.mem_range]
        have hcast : ((φ h2 : ℕ) : ℤ) = (h2 : ℤ) - (h1 : ℤ) + (H : ℤ) := by
          show (((h2 : ℤ) - (h1 : ℤ) + (H : ℤ)).toNat : ℤ) = _
          exact Int.toNat_of_nonneg (hnnφ h2)
        have hlt : ((φ h2 : ℕ) : ℤ) < (2 * H : ℤ) := by
          rw [hcast]
          have hh1'' : (h1 : ℤ) < (H : ℤ) := by exact_mod_cast hh1'
          have hh2'' : (h2 : ℤ) < (H : ℤ) := by exact_mod_cast hh2'
          have h2nn : (0 : ℤ) ≤ (h2 : ℤ) := by exact_mod_cast Nat.zero_le h2
          omega
        exact_mod_cast hlt
      have himg : ∑ h2 ∈ Finset.range H, ‖C ((h2 : ℤ) - (h1 : ℤ))‖
          = ∑ k ∈ (Finset.range H).image φ, ‖C ((k : ℤ) - (H : ℤ))‖ := by
        rw [Finset.sum_image hφinj]
        apply Finset.sum_congr rfl
        intro h2 hh2
        have hcast : ((φ h2 : ℕ) : ℤ) = (h2 : ℤ) - (h1 : ℤ) + (H : ℤ) := by
          show (((h2 : ℤ) - (h1 : ℤ) + (H : ℤ)).toNat : ℤ) = _
          exact Int.toNat_of_nonneg (hnnφ h2)
        congr 2
        rw [hcast]
        ring
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨h2, hh2, rfl⟩ := hk
        exact hφmem h2 hh2
      · intro k _ _
        exact norm_nonneg _
    calc ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H, ‖C ((h2 : ℤ) - (h1 : ℤ))‖
        ≤ ∑ h1 ∈ Finset.range H, ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ :=
          Finset.sum_le_sum (fun h1 hh1 => hinner h1 hh1)
      _ = (H : ℝ) * ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 6: combine and divide by H^2
  have hmain : ((H : ℝ) ^ 2) * ‖S‖ ^ 2 ≤ ((X : ℝ) + H) * (H : ℝ) *
      ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by
    calc ((H : ℝ) ^ 2) * ‖S‖ ^ 2
        ≤ ((X : ℝ) + H) * ∑ i ∈ Finset.range (X + H), ‖w i‖ ^ 2 := hCS
      _ ≤ ((X : ℝ) + H) * (∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H,
            ‖C ((h2 : ℤ) - (h1 : ℤ))‖) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ ((X : ℝ) + H) * ((H : ℝ) * ∑ k ∈ Finset.range (2 * H),
            ‖C ((k : ℤ) - (H : ℤ))‖) :=
          mul_le_mul_of_nonneg_left hfib (by positivity)
      _ = ((X : ℝ) + H) * (H : ℝ) * ∑ k ∈ Finset.range (2 * H),
            ‖C ((k : ℤ) - (H : ℤ))‖ := by ring
  have hfinal : ‖S‖ ^ 2 ≤ ((X : ℝ) + H) / H *
      ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
    have hdiv : (H : ℝ) * ‖S‖ ^ 2 ≤ ((X : ℝ) + H) *
        ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by
      have h1 : (H : ℝ) * ((H : ℝ) * ‖S‖ ^ 2)
          ≤ (H : ℝ) * (((X : ℝ) + H) *
            ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖) := by
        have e1 : (H : ℝ) * ((H : ℝ) * ‖S‖ ^ 2) = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by ring
        have e2 : (H : ℝ) * (((X : ℝ) + H) *
            ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖)
            = ((X : ℝ) + H) * (H : ℝ) *
              ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖ := by ring
        rw [e1, e2]
        exact hmain
      exact le_of_mul_le_mul_left h1 hHpos
    rw [mul_comm (‖S‖ ^ 2) (H : ℝ)]
    exact hdiv
  have hgoal : ∑ k ∈ Finset.range (2 * H), ‖C ((k : ℤ) - (H : ℤ))‖
      = ∑ h ∈ Finset.range (2 * H),
          ‖∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ),
            a v * (starRingEnd ℂ) (a (v + (h : ℤ) - H))‖ := by
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    show (∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ),
            a v * (starRingEnd ℂ) (a (v + ((k : ℤ) - (H : ℤ)))))
        = ∑ v ∈ Finset.Icc (-(H : ℤ)) (X : ℤ),
            a v * (starRingEnd ℂ) (a (v + (k : ℤ) - H))
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    congr 1
    congr 1
    ring
  rw [hgoal] at hfinal
  exact hfinal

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

/-- Harmonic sum bound: `H_n ≤ 1 + log n` for `n ≥ 1`. -/
theorem harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hpos.ne'] at h2
    have h3 : (1 : ℝ) - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [h3] at h2
    have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [ih, h2]

/-- `exp(2πiα)` depends only on `α` mod 1. -/
theorem exp_two_pi_mul_I_sub_int (α : ℝ) (n : ℤ) :
    Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)
      = Complex.exp ((2 * Real.pi * (α - n) : ℝ) * Complex.I) := by
  have h : ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I
      = (n : ℂ) * (2 * Real.pi * Complex.I)
        + ((2 * Real.pi * (α - n) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- `|exp(2πiδ) - 1| = 2|sin πδ|`. -/
theorem norm_exp_two_pi_sub_one (δ : ℝ) :
    ‖Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) - 1‖
      = 2 * |Real.sin (Real.pi * δ)| := by
  have hexp : Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I)
      = (Real.cos (2 * Real.pi * δ) : ℂ)
        + (Real.sin (2 * Real.pi * δ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnormsq : Complex.normSq
        (Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) - 1)
      = (2 * Real.sin (Real.pi * δ)) ^ 2 := by
    rw [hexp]
    have hsub : (Real.cos (2 * Real.pi * δ) : ℂ)
          + (Real.sin (2 * Real.pi * δ) : ℂ) * Complex.I - 1
        = ((Real.cos (2 * Real.pi * δ) - 1 : ℝ) : ℂ)
          + ((Real.sin (2 * Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub, Complex.normSq_add_mul_I]
    have hcos : Real.cos (2 * Real.pi * δ)
        = 1 - 2 * (Real.sin (Real.pi * δ)) ^ 2 := by
      rw [show 2 * Real.pi * δ = 2 * (Real.pi * δ) by ring,
        Real.cos_two_mul_eq_one_sub]
    have hsin : Real.sin (2 * Real.pi * δ)
        = 2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ) := by
      rw [show 2 * Real.pi * δ = 2 * (Real.pi * δ) by ring, Real.sin_two_mul]
    rw [hcos, hsin]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * δ)
    have hid : (1 - 2 * (Real.sin (Real.pi * δ)) ^ 2 - 1) ^ 2
          + (2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ)) ^ 2
        = 4 * (Real.sin (Real.pi * δ)) ^ 2
          * ((Real.sin (Real.pi * δ)) ^ 2 + (Real.cos (Real.pi * δ)) ^ 2) := by
      ring
    rw [hid, hcs]
    ring
  rw [Complex.normSq_eq_norm_sq] at hnormsq
  have h2 : ‖Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) - 1‖ ^ 2
      = |2 * Real.sin (Real.pi * δ)| ^ 2 := by
    rw [hnormsq, sq_abs]
  have h3 := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h2
  rw [h3, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Dirichlet kernel bound: for `ζ = exp(2πiα)`, `‖∑_{u<n} ζ^u‖ ≤ n` and
`2‖α‖·‖∑_{u<n} ζ^u‖ ≤ 1`, where `‖α‖ = |α - round α|` is the distance from
`α` to the nearest integer. The second estimate is the geometric-series bound
`‖∑‖ ≤ 2/|1-ζ|` plus Jordan's inequality `|1-ζ| = 2|sin πα| ≥ 4‖α‖`. -/
theorem dirichlet_kernel_bound (α : ℝ) (n : ℕ) :
    ‖∑ u ∈ Finset.range n,
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) ^ u‖ ≤ n ∧
      2 * |α - round α| *
        ‖∑ u ∈ Finset.range n,
          Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) ^ u‖ ≤ 1 := by
  set ζ : ℂ := Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) with hζdef
  set δ : ℝ := α - round α with hδdef
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hbound : ‖∑ u ∈ Finset.range n, ζ ^ u‖ ≤ n := by
    calc ‖∑ u ∈ Finset.range n, ζ ^ u‖
        ≤ ∑ u ∈ Finset.range n, ‖ζ ^ u‖ := norm_sum_le _ _
      _ = ∑ u ∈ Finset.range n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [norm_pow, hζnorm, one_pow]
      _ = n := by simp
  refine ⟨hbound, ?_⟩
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round α
  by_cases hd : δ = 0
  · simp [hd]
  · have hζδ : ζ = Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) := by
      rw [hζdef, exp_two_pi_mul_I_sub_int α (round α)]
    have hnorm1 : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * δ)| := by
      rw [hζδ]
      exact norm_exp_two_pi_sub_one δ
    have hjordan : 4 * |δ| ≤ ‖ζ - 1‖ := by
      rw [hnorm1]
      have hj : 2 / Real.pi * |Real.pi * δ| ≤ |Real.sin (Real.pi * δ)| :=
        Real.mul_abs_le_abs_sin (by
          rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
          calc Real.pi * |δ| ≤ Real.pi * (1 / 2) :=
                mul_le_mul_of_nonneg_left hδ Real.pi_pos.le
            _ = Real.pi / 2 := by ring)
      have h2 : 2 / Real.pi * |Real.pi * δ| = 2 * |δ| := by
        rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
        field_simp
      linarith [hj, h2]
    have hζne : ζ ≠ 1 := by
      intro h1
      have h0 : ‖ζ - 1‖ = 0 := by rw [h1]; simp
      have h00 : |δ| = 0 := by linarith [hjordan, h0, abs_nonneg δ]
      exact hd (abs_eq_zero.mp h00)
    have hgeom : ‖∑ u ∈ Finset.range n, ζ ^ u‖ ≤ 2 / ‖ζ - 1‖ := by
      rw [geom_sum_eq hζne n, norm_div]
      have h1 : ‖ζ ^ n - 1‖ ≤ 2 := by
        calc ‖ζ ^ n - 1‖ ≤ ‖ζ ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, hζnorm, one_pow, norm_one]; norm_num
      calc ‖ζ ^ n - 1‖ / ‖ζ - 1‖ ≤ 2 / ‖ζ - 1‖ := by gcongr
        _ = 2 / ‖ζ - 1‖ := rfl
    have hpos : (0 : ℝ) < ‖ζ - 1‖ := by
      have hposδ : (0 : ℝ) < |δ| := abs_pos.mpr hd
      linarith [hjordan]
    calc 2 * |δ| * ‖∑ u ∈ Finset.range n, ζ ^ u‖
        ≤ 2 * |δ| * (2 / ‖ζ - 1‖) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * |δ| / ‖ζ - 1‖ := by ring
      _ ≤ 1 := by
          rw [div_le_one hpos]
          exact hjordan

/-- Weight of one grid point in the annulus count: `1` for the two central
points `s = 0, 1`, and `1/(2(s-1))` resp. `1/(2|s|)` further out. -/
noncomputable def annulusWeight (s : ℤ) : ℝ :=
  if s = 0 then 1 else if s = 1 then 1
    else if 2 ≤ s then 1 / (2 * ((s : ℝ) - 1)) else 1 / (2 * |(s : ℝ)|)

theorem annulusWeight_zero {s : ℤ} (h : s = 0) : annulusWeight s = 1 := by
  simp only [annulusWeight, ite_eq_left h]

theorem annulusWeight_one {s : ℤ} (h : s = 1) : annulusWeight s = 1 := by
  simp only [annulusWeight, ite_eq_right (by omega : ¬ s = 0), ite_eq_left h]

theorem annulusWeight_ge_two {s : ℤ} (h : 2 ≤ s) :
    annulusWeight s = 1 / (2 * ((s : ℝ) - 1)) := by
  simp only [annulusWeight, ite_eq_right (by omega : ¬ s = 0),
    ite_eq_right (by omega : ¬ s = 1), ite_eq_left h]

theorem annulusWeight_le_neg_one {s : ℤ} (h : s ≤ -1) :
    annulusWeight s = 1 / (2 * |(s : ℝ)|) := by
  simp only [annulusWeight, ite_eq_right (by omega : ¬ s = 0),
    ite_eq_right (by omega : ¬ s = 1), ite_eq_right (by omega : ¬ 2 ≤ s)]

/-- A finite set of integers contains at most one point equal to `a`. -/
theorem card_filter_eq_le_one (S : Finset ℤ) (a : ℤ) :
    (S.filter (· = a)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  rw [hx.2, hy.2]

/-- If `φ` is injective on `T` and takes values in `[1, ℓ]`, the sum of `1/φ`
over `T` is at most the harmonic sum `H_ℓ`. -/
theorem sum_inv_le_harmonic {ℓ : ℕ} (T : Finset ℤ) (φ : ℤ → ℕ)
    (hφ : Set.InjOn φ T) (hφmem : ∀ t ∈ T, 1 ≤ φ t ∧ φ t ≤ ℓ) :
    ∑ t ∈ T, (1 : ℝ) / (φ t) ≤ ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
  have hsum : ∑ t ∈ T, (1 : ℝ) / (φ t)
      = ∑ j ∈ T.image φ, (1 : ℝ) / j :=
    (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hφ).symm
  rw [hsum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_image] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    rw [Finset.mem_Icc]
    exact hφmem t ht
  · intro j _ _
    positivity

/-- Annulus count for the `1/ℓ`-grid: the `annulusWeight` weights over a set `S`
of integers in `[-ℓ/2, ℓ/2+1]` sum to at most `2 + H_ℓ`. At most one point has
`s = 0` or `s = 1` (weight `≤ 1` each); for `s ≥ 2` the weights are
`1/(2(s-1))` with distinct values `s - 1 ∈ [1, ℓ]`; for `s ≤ -1` they are
`1/(2|s|)` with distinct values `|s| ∈ [1, ℓ]`. -/
theorem count_annulus {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (S : Finset ℤ) (hS : ∀ s ∈ S, -(ℓ : ℝ) / 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (ℓ : ℝ) / 2 + 1) :
    ∑ s ∈ S, annulusWeight s ≤ 2 + ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
  have hA : ∑ s ∈ S.filter (fun s => s = 0), annulusWeight s ≤ 1 := by
    calc ∑ s ∈ S.filter (fun s => s = 0), annulusWeight s
        ≤ ∑ s ∈ S.filter (fun s => s = 0), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_filter] at hs
          exact le_of_eq (annulusWeight_zero hs.2)
      _ = ((S.filter (fun s => s = 0)).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast card_filter_eq_le_one S 0
  have hB : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => s = 1),
      annulusWeight s ≤ 1 := by
    calc ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => s = 1),
            annulusWeight s
        ≤ ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => s = 1),
            (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_filter] at hs
          exact le_of_eq (annulusWeight_one hs.2)
      _ = (((S.filter (fun s => ¬ s = 0)).filter (fun s => s = 1)).card : ℝ) := by simp
      _ ≤ 1 := by
          exact_mod_cast card_filter_eq_le_one (S.filter (fun s => ¬ s = 0)) 1
  have hC : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ s = 1)).filter
        (fun s => 2 ≤ s), annulusWeight s
      ≤ (1 / 2) * ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
    have hCeval : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s), annulusWeight s
        = ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s),
          (1 : ℝ) / (2 * ((s : ℝ) - 1)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      exact annulusWeight_ge_two hs.2
    rw [hCeval]
    have hC2 : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s),
          (1 : ℝ) / (2 * ((s : ℝ) - 1))
        = (1 / 2) * ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s), (1 : ℝ) / ((s : ℝ) - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [one_div, mul_inv, one_div, one_div]
    rw [hC2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hφ : ∀ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s),
        (((s - 1).toNat : ℕ) : ℝ) = (s : ℝ) - 1 := by
      intro s hs
      have hs2 : (2 : ℤ) ≤ s := (Finset.mem_filter.mp hs).2
      have h1 : ((s - 1).toNat : ℤ) = s - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : (((s - 1).toNat : ℤ) : ℝ) = ((s - 1).toNat : ℝ) := Int.cast_natCast _
      rw [← h2, h1]
      push_cast
      ring
    have hsum : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s), (1 : ℝ) / ((s : ℝ) - 1)
        = ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => 2 ≤ s),
          (1 : ℝ) / (((s - 1).toNat : ℕ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hφ s hs]
    rw [hsum]
    apply sum_inv_le_harmonic _ (fun s => (s - 1).toNat)
    · intro a ha b hb hab
      have ha2 : (2 : ℤ) ≤ a := (Finset.mem_filter.mp ha).2
      have hb2 : (2 : ℤ) ≤ b := (Finset.mem_filter.mp hb).2
      have h1 : ((a - 1).toNat : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : ((b - 1).toNat : ℤ) = b - 1 := Int.toNat_of_nonneg (by omega)
      have h3 : ((a - 1).toNat : ℤ) = ((b - 1).toNat : ℤ) := by exact_mod_cast hab
      rw [h1, h2] at h3
      omega
    · intro t ht
      have ht2 : (2 : ℤ) ≤ t := (Finset.mem_filter.mp ht).2
      have htS : t ∈ S :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
      have htb := hS t htS
      have h1 : ((t - 1).toNat : ℤ) = t - 1 := Int.toNat_of_nonneg (by omega)
      constructor
      · have hle : (1 : ℤ) ≤ ((t - 1).toNat : ℤ) := by rw [h1]; omega
        exact_mod_cast hle
      · have hle : ((t - 1).toNat : ℤ) ≤ (ℓ : ℤ) := by
          rw [h1]
          have htr : ((t - 1 : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
            push_cast
            have hℓr : (0 : ℝ) ≤ ℓ := by positivity
            linarith [htb.2, hℓr]
          exact_mod_cast htr
        exact_mod_cast hle
  have hD : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ s = 1)).filter
        (fun s => ¬ 2 ≤ s), annulusWeight s
      ≤ (1 / 2) * ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
    have hDeval : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s), annulusWeight s
        = ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s),
          (1 : ℝ) / (2 * |(s : ℝ)|) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      have hs3 : ¬ 2 ≤ s := hs.2
      have h1 := Finset.mem_filter.mp hs.1
      have hs2 : s ≠ 1 := h1.2
      have h0 := Finset.mem_filter.mp h1.1
      have hs1 : s ≠ 0 := h0.2
      exact annulusWeight_le_neg_one (by omega)
    rw [hDeval]
    have hD2 : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s),
          (1 : ℝ) / (2 * |(s : ℝ)|)
        = (1 / 2) * ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s), (1 : ℝ) / |(s : ℝ)| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [one_div, mul_inv, one_div, one_div]
    rw [hD2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hφ : ∀ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s),
        (((-s).toNat : ℕ) : ℝ) = |(s : ℝ)| := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have hs1 : s ≤ -1 := by
        have h1 := Finset.mem_filter.mp hs.1
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := h2.2
        have h4 := h1.2
        have h5 := hs.2
        omega
      have h1 : (((-s).toNat : ℤ)) = -s := Int.toNat_of_nonneg (by omega)
      have h2 : (((-s).toNat : ℤ) : ℝ) = ((-s).toNat : ℝ) := Int.cast_natCast _
      rw [← h2, h1]
      push_cast
      have hs0 : (s : ℝ) ≤ 0 := by
        have h : (s : ℝ) ≤ -1 := by exact_mod_cast hs1
        linarith
      rw [abs_of_nonpos hs0]
    have hsum : ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s), (1 : ℝ) / |(s : ℝ)|
        = ∑ s ∈ ((S.filter (fun s => ¬ s = 0)).filter
          (fun s => ¬ s = 1)).filter (fun s => ¬ 2 ≤ s),
          (1 : ℝ) / (((-s).toNat : ℕ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hφ s hs]
    rw [hsum]
    apply sum_inv_le_harmonic _ (fun s => (-s).toNat)
    · intro a ha b hb hab
      have ha1 : a ≤ -1 := by
        have h1 := (Finset.mem_filter.mp ha).1
        have h2 := (Finset.mem_filter.mp h1).1
        have h3 := (Finset.mem_filter.mp h2).2
        have h4 := (Finset.mem_filter.mp h1).2
        have h5 := (Finset.mem_filter.mp ha).2
        omega
      have hb1 : b ≤ -1 := by
        have h1 := (Finset.mem_filter.mp hb).1
        have h2 := (Finset.mem_filter.mp h1).1
        have h3 := (Finset.mem_filter.mp h2).2
        have h4 := (Finset.mem_filter.mp h1).2
        have h5 := (Finset.mem_filter.mp hb).2
        omega
      have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have h2 : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      have h3 : ((-a).toNat : ℤ) = ((-b).toNat : ℤ) := by exact_mod_cast hab
      rw [h1, h2] at h3
      omega
    · intro t ht
      have htS : t ∈ S :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
      have htb := hS t htS
      have ht1 : t ≤ -1 := by
        have h1 := (Finset.mem_filter.mp ht).1
        have h2 := (Finset.mem_filter.mp h1).1
        have h3 := (Finset.mem_filter.mp h2).2
        have h4 := (Finset.mem_filter.mp h1).2
        have h5 := (Finset.mem_filter.mp ht).2
        omega
      constructor
      · have hle : (1 : ℤ) ≤ ((-t).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -t)]
          omega
        exact_mod_cast hle
      · have hle : ((-t).toNat : ℤ) ≤ (ℓ : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -t)]
          have htr : ((-t : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
            push_cast
            have hℓr : (0 : ℝ) ≤ ℓ := by positivity
            linarith [htb.1, hℓr]
          exact_mod_cast htr
        exact_mod_cast hle
  have e1 := Finset.sum_filter_add_sum_filter_not S (fun s => s = 0) annulusWeight
  have e2 := Finset.sum_filter_add_sum_filter_not (S.filter (fun s => ¬ s = 0))
    (fun s => s = 1) annulusWeight
  have e3 := Finset.sum_filter_add_sum_filter_not
    ((S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ s = 1))
    (fun s => 2 ≤ s) annulusWeight
  rw [← e1, ← e2, ← e3]
  linarith [hA, hB, hC, hD]

/-- Weight for the centred (`f = 0`) annulus count: `1` at `s = 0`, else `1/(2|s|)`. -/
noncomputable def annulusWeightZero (s : ℤ) : ℝ :=
  if s = 0 then 1 else 1 / (2 * |(s : ℝ)|)

theorem annulusWeightZero_zero {s : ℤ} (h : s = 0) : annulusWeightZero s = 1 := by
  simp only [annulusWeightZero, ite_eq_left h]

theorem annulusWeightZero_ne_zero {s : ℤ} (h : s ≠ 0) :
    annulusWeightZero s = 1 / (2 * |(s : ℝ)|) := by
  simp only [annulusWeightZero, ite_eq_right h]

/-- Annulus count for the centred `1/ℓ`-grid (`f = 0`): the `annulusWeightZero`
weights over a set `S` of integers in `[-ℓ/2, ℓ/2+1]` sum to at most `1 + H_ℓ`.
At most one point has `s = 0` (weight `≤ 1`); the positive and negative points
each contribute at most `(1/2) H_ℓ` since `|s|` takes distinct values in
`[1, ℓ]` on each side. -/
theorem count_annulus_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (S : Finset ℤ) (hS : ∀ s ∈ S, -(ℓ : ℝ) / 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (ℓ : ℝ) / 2 + 1) :
    ∑ s ∈ S, annulusWeightZero s ≤ 1 + ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
  have hA : ∑ s ∈ S.filter (fun s => s = 0), annulusWeightZero s ≤ 1 := by
    calc ∑ s ∈ S.filter (fun s => s = 0), annulusWeightZero s
        ≤ ∑ s ∈ S.filter (fun s => s = 0), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_filter] at hs
          exact le_of_eq (annulusWeightZero_zero hs.2)
      _ = ((S.filter (fun s => s = 0)).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast card_filter_eq_le_one S 0
  have hB : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
        annulusWeightZero s
      ≤ (1 / 2) * ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
    have hBeval : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
          annulusWeightZero s
        = ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
          (1 : ℝ) / (2 * (s : ℝ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s ≠ 0 := (Finset.mem_filter.mp hs.1).2
      rw [annulusWeightZero_ne_zero hs0,
        abs_of_nonneg (by exact_mod_cast hs.2.le : (0 : ℝ) ≤ (s : ℝ))]
    rw [hBeval]
    have hB2 : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
          (1 : ℝ) / (2 * (s : ℝ))
        = (1 / 2) * ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
          (1 : ℝ) / (s : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [one_div, mul_inv, one_div, one_div]
    rw [hB2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hφ : ∀ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
        ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by
      intro s hs
      have hs0 : (0 : ℤ) ≤ s := by
        have h2 := (Finset.mem_filter.mp hs).2
        omega
      have h1 : ((s.toNat : ℤ)) = s := Int.toNat_of_nonneg hs0
      have h2 : (((s.toNat : ℤ) : ℝ)) = ((s.toNat : ℕ) : ℝ) := Int.cast_natCast _
      rw [← h2, h1]
    have hsum : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
          (1 : ℝ) / (s : ℝ)
        = ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => 0 < s),
          (1 : ℝ) / ((s.toNat : ℕ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hφ s hs]
    rw [hsum]
    apply sum_inv_le_harmonic _ (fun s => s.toNat)
    · intro a ha b hb hab
      have ha0 : (0 : ℤ) ≤ a := by
        have h2 := (Finset.mem_filter.mp ha).2
        omega
      have hb0 : (0 : ℤ) ≤ b := by
        have h2 := (Finset.mem_filter.mp hb).2
        omega
      have h1 : ((a.toNat : ℤ)) = a := Int.toNat_of_nonneg ha0
      have h2 : ((b.toNat : ℤ)) = b := Int.toNat_of_nonneg hb0
      have h3 : ((a.toNat : ℤ)) = ((b.toNat : ℤ)) := by exact_mod_cast hab
      rw [h1, h2] at h3
      exact h3
    · intro t ht
      have htS : t ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      have htb := hS t htS
      have ht0 : (0 : ℤ) < t := (Finset.mem_filter.mp ht).2
      have h1 : ((t.toNat : ℤ)) = t := Int.toNat_of_nonneg ht0.le
      constructor
      · have hle : (1 : ℤ) ≤ ((t.toNat : ℤ)) := by rw [h1]; omega
        exact_mod_cast hle
      · have hle : ((t.toNat : ℤ)) ≤ (ℓ : ℤ) := by
          rw [h1]
          have h2t : (2 * t : ℤ) ≤ (ℓ : ℤ) + 2 := by
            have hreal : (2 : ℝ) * (t : ℝ) ≤ (ℓ : ℝ) + 2 := by
              have hℓr : (0 : ℝ) ≤ ℓ := by positivity
              linarith [htb.2, hℓr]
            have hcast : (((2 * t : ℤ) : ℝ)) = 2 * (t : ℝ) := by push_cast; ring
            have hcast2 : (((ℓ : ℤ) + 2 : ℤ) : ℝ) = (ℓ : ℝ) + 2 := by push_cast; ring
            rw [← hcast, ← hcast2] at hreal
            exact_mod_cast hreal
          omega
        exact_mod_cast hle
  have hC : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
        annulusWeightZero s
      ≤ (1 / 2) * ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
    have hCeval : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
          annulusWeightZero s
        = ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
          (1 : ℝ) / (2 * |(s : ℝ)|) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s ≠ 0 := (Finset.mem_filter.mp hs.1).2
      exact annulusWeightZero_ne_zero hs0
    rw [hCeval]
    have hC2 : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
          (1 : ℝ) / (2 * |(s : ℝ)|)
        = (1 / 2) * ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
          (1 : ℝ) / |(s : ℝ)| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [one_div, mul_inv, one_div, one_div]
    rw [hC2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hφ : ∀ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
        (((-s).toNat : ℕ) : ℝ) = |(s : ℝ)| := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have hs1 : s ≤ -1 := by
        have h1 := Finset.mem_filter.mp hs.1
        have h2 := h1.2
        have h3 := hs.2
        omega
      have h1 : (((-s).toNat : ℤ)) = -s := Int.toNat_of_nonneg (by omega)
      have h2 : (((-s).toNat : ℤ) : ℝ) = ((-s).toNat : ℝ) := Int.cast_natCast _
      rw [← h2, h1]
      push_cast
      have hs0 : (s : ℝ) ≤ 0 := by
        have h : (s : ℝ) ≤ -1 := by exact_mod_cast hs1
        linarith
      rw [abs_of_nonpos hs0]
    have hsum : ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
          (1 : ℝ) / |(s : ℝ)|
        = ∑ s ∈ (S.filter (fun s => ¬ s = 0)).filter (fun s => ¬ 0 < s),
          (1 : ℝ) / (((-s).toNat : ℕ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hφ s hs]
    rw [hsum]
    apply sum_inv_le_harmonic _ (fun s => (-s).toNat)
    · intro a ha b hb hab
      have ha1 : a ≤ -1 := by
        have h1 := (Finset.mem_filter.mp ha).1
        have h2 := (Finset.mem_filter.mp h1).2
        have h3 := (Finset.mem_filter.mp ha).2
        omega
      have hb1 : b ≤ -1 := by
        have h1 := (Finset.mem_filter.mp hb).1
        have h2 := (Finset.mem_filter.mp h1).2
        have h3 := (Finset.mem_filter.mp hb).2
        omega
      have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have h2 : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      have h3 : ((-a).toNat : ℤ) = ((-b).toNat : ℤ) := by exact_mod_cast hab
      rw [h1, h2] at h3
      omega
    · intro t ht
      have htS : t ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      have htb := hS t htS
      have ht1 : t ≤ -1 := by
        have h1 := (Finset.mem_filter.mp ht).1
        have h2 := (Finset.mem_filter.mp h1).2
        have h3 := (Finset.mem_filter.mp ht).2
        omega
      have h1 : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      constructor
      · have hle : (1 : ℤ) ≤ ((-t).toNat : ℤ) := by rw [h1]; omega
        exact_mod_cast hle
      · have hle : ((-t).toNat : ℤ) ≤ (ℓ : ℤ) := by
          rw [h1]
          have htr : ((-t : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
            push_cast
            have hℓr : (0 : ℝ) ≤ ℓ := by positivity
            linarith [htb.1, hℓr]
          exact_mod_cast htr
        exact_mod_cast hle
  have e1 := Finset.sum_filter_add_sum_filter_not S (fun s => s = 0) annulusWeightZero
  have e2 := Finset.sum_filter_add_sum_filter_not (S.filter (fun s => ¬ s = 0))
    (fun s => 0 < s) annulusWeightZero
  rw [← e1, ← e2]
  linarith [hA, hB, hC]

/-- Reparametrization of the `1/ℓ`-grid by signed distance to `θ`: for
`m ∈ range ℓ`, the distance `‖θ - m/ℓ‖` from `θ` to the grid point `m/ℓ`
equals `|f - s_m| / ℓ`, where `f = ℓθ - ⌊ℓθ⌋ ∈ [0, 1)` is the fractional part
of `ℓθ` and `s_m = m + round(θ - m/ℓ)·ℓ - ⌊ℓθ⌋` is an integer. The map
`m ↦ s_m` is injective on `range ℓ`, and every `s_m` lies in `[-ℓ/2, ℓ/2+1]`. -/
theorem reparam_grid (θ : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (s : ℕ → ℤ) (f : ℝ), f = (ℓ : ℝ) * θ - ⌊(ℓ : ℝ) * θ⌋ ∧ 0 ≤ f ∧ f < 1 ∧
      (∀ m ∈ Finset.range ℓ, |θ - (m : ℝ) / ℓ - round (θ - (m : ℝ) / ℓ)|
        = |f - (s m : ℝ)| / ℓ) ∧
      (∀ m ∈ Finset.range ℓ, -(ℓ : ℝ) / 2 ≤ (s m : ℝ) ∧ (s m : ℝ) ≤ (ℓ : ℝ) / 2 + 1) ∧
      Set.InjOn s (Finset.range ℓ) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
  set f : ℝ := (ℓ : ℝ) * θ - ⌊(ℓ : ℝ) * θ⌋ with hfdef
  set s : ℕ → ℤ := fun m => (m : ℤ) + round (θ - (m : ℝ) / ℓ) * (ℓ : ℤ)
    - ⌊(ℓ : ℝ) * θ⌋ with hsdef
  have hf0 : 0 ≤ f := by
    have h := Int.floor_le ((ℓ : ℝ) * θ)
    simp only [hfdef]
    linarith
  have hf1 : f < 1 := by
    have h := Int.lt_floor_add_one ((ℓ : ℝ) * θ)
    simp only [hfdef]
    linarith
  have hdist : ∀ m : ℕ, |θ - (m : ℝ) / ℓ - round (θ - (m : ℝ) / ℓ)|
      = |f - (s m : ℝ)| / ℓ := by
    intro m
    have h1 : f - (s m : ℝ)
        = (ℓ : ℝ) * (θ - (m : ℝ) / ℓ - round (θ - (m : ℝ) / ℓ)) := by
      simp only [hsdef, hfdef]
      push_cast
      field_simp
      ring
    rw [h1, abs_mul, abs_of_nonneg hℓpos.le, mul_div_cancel_left₀ _ hℓ0]
  have hrange : ∀ m ∈ Finset.range ℓ,
      -(ℓ : ℝ) / 2 ≤ (s m : ℝ) ∧ (s m : ℝ) ≤ (ℓ : ℝ) / 2 + 1 := by
    intro m hm
    have habs : |θ - (m : ℝ) / ℓ - round (θ - (m : ℝ) / ℓ)| ≤ 1 / 2 :=
      abs_sub_round _
    have hle : |f - (s m : ℝ)| ≤ (ℓ : ℝ) / 2 := by
      have h2 : |f - (s m : ℝ)|
          = (ℓ : ℝ) * |θ - (m : ℝ) / ℓ - round (θ - (m : ℝ) / ℓ)| := by
        have hd := hdist m
        rw [eq_div_iff hℓ0] at hd
        rw [← hd]
        ring
      rw [h2]
      calc (ℓ : ℝ) * |θ - (m : ℝ) / ℓ - round (θ - (m : ℝ) / ℓ)|
          ≤ (ℓ : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left habs hℓpos.le
        _ = (ℓ : ℝ) / 2 := by ring
    rw [abs_le] at hle
    constructor <;> linarith [hf0, hf1, hle.1, hle.2]
  have hinj : Set.InjOn s (Finset.range ℓ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hmod : ∀ m ∈ Finset.range ℓ,
        (s m + ⌊(ℓ : ℝ) * θ⌋) % (ℓ : ℤ) = (m : ℤ) := by
      intro m hm
      simp only [Finset.mem_range] at hm
      have h1 : s m + ⌊(ℓ : ℝ) * θ⌋
          = (m : ℤ) + round (θ - (m : ℝ) / ℓ) * (ℓ : ℤ) := by
        simp only [hsdef]
        ring
      rw [h1, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]
    have h2 := hmod a (Finset.mem_range.mpr ha)
    have h3 := hmod b (Finset.mem_range.mpr hb)
    rw [hab] at h2
    have hab' : (a : ℤ) = (b : ℤ) := by rw [← h2, h3]
    exact_mod_cast hab'
  exact ⟨s, f, rfl, hf0, hf1, fun m _ => hdist m, hrange, hinj⟩

/-- From the kernel bound, `(1/ℓ)·‖∑_{u<n} exp(2πiαu)‖ ≤ 1/(2|f-s|)` when
`|α - round α| = |f-s|/ℓ` and `|f-s| > 0`. -/
theorem kernel_term_le {ℓ n : ℕ} (α : ℝ) (f : ℝ) (s : ℤ)
    (hdist : |α - round α| = |f - (s : ℝ)| / (ℓ : ℝ))
    (hdpos : 0 < |f - (s : ℝ)|) :
    (1 / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range n,
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) ^ u‖
      ≤ 1 / (2 * |f - (s : ℝ)|) := by
  obtain ⟨-, hk2⟩ := dirichlet_kernel_bound α n
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |f - (s : ℝ)|)]
  have h2k : 2 * (|f - (s : ℝ)| / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range n,
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) ^ u‖ ≤ 1 := by
    rw [← hdist]
    exact hk2
  have heq : (1 / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range n,
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) ^ u‖ * (2 * |f - (s : ℝ)|)
      = 2 * (|f - (s : ℝ)| / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range n,
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) ^ u‖ := by ring
  rw [heq]
  exact h2k

/-- Lemma F1 (sampled exponential, §6.3): `∑_m |d_m| ≤ 3 + ln l`.

REPAIR (step 4, 2026-12-10): as originally stated this was FALSE. The exponent
was real, `exp(ju/2^K - mu/l)`, so the terms grow exponentially instead of
oscillating: at `ℓ = 101, j = 1, K = 0` the left side is `≈ 6.72 × 10⁴¹`
while the bound is `3 + ln 101 ≈ 7.62` (verified independently in Python).
The intended statement has the `2πi` phase, `exp(2πi(ju/2^K - mu/l))`,
matching `lemmaW` and `lemmaH_hybrid`, which already use the `2πi` factor.
With the phase, the sum is `1.0` at `ℓ = 101, j = 1, K = 0` (roots-of-unity
filter), far below the bound.

Proof: the Dirichlet-kernel bound (`dirichlet_kernel_bound`) gives each term
`≤ (1/ℓ)·min(ℓ, 1/(2‖j/2^K - m/ℓ‖))`; the `1/ℓ`-grid annulus count
(`reparam_grid` + `count_annulus`) sums these to `≤ 2 + H_ℓ ≤ 3 + ln ℓ`. -/
theorem lemmaF1 {ℓ K : ℕ} (hℓ : Nat.Prime ℓ) (j : ℤ) :
    ∑ m ∈ Finset.range ℓ, ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.range ℓ,
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) -
          (m : ℂ) * (u : ℂ) / (ℓ : ℂ)))‖ ≤
      3 + Real.log (ℓ : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
  obtain ⟨s, f, hfdef, hf0, hf1, hdist, hrange, hinj⟩ :=
    reparam_grid ((j : ℝ) / (2 ^ K : ℝ)) hℓ1
  have hexp : ∀ m u : ℕ, Complex.exp (2 * Real.pi * Complex.I *
        ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) - (m : ℂ) * (u : ℂ) / (ℓ : ℂ)))
      = Complex.exp ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
        * Complex.I) ^ u := by
    intro m u
    have he : 2 * Real.pi * Complex.I * ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ)
          - (m : ℂ) * (u : ℂ) / (ℓ : ℂ))
        = (u : ℂ) * ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
          * Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_nat_mul]
  have hpt : ∀ m ∈ Finset.range ℓ,
      ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.range ℓ,
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) -
            (m : ℂ) * (u : ℂ) / (ℓ : ℂ)))‖ ≤ annulusWeight (s m) := by
    intro m hm
    have hsum : (∑ u ∈ Finset.range ℓ,
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) -
            (m : ℂ) * (u : ℂ) / (ℓ : ℂ))))
        = ∑ u ∈ Finset.range ℓ,
          Complex.exp ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
            * Complex.I) ^ u :=
      Finset.sum_congr rfl (fun u _ => hexp m u)
    rw [hsum]
    have hnorm : ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.range ℓ,
          Complex.exp ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
            * Complex.I) ^ u‖
        = (1 / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range ℓ,
          Complex.exp ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
            * Complex.I) ^ u‖ := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    rw [hnorm]
    obtain ⟨hk1, -⟩ := dirichlet_kernel_bound
      ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) ℓ
    have hkey : (1 / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range ℓ,
          Complex.exp ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
            * Complex.I) ^ u‖ ≤ 1 := by
      calc (1 / (ℓ : ℝ)) * ‖∑ u ∈ Finset.range ℓ,
            Complex.exp ((2 * Real.pi * ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) : ℝ)
              * Complex.I) ^ u‖
          ≤ (1 / (ℓ : ℝ)) * ℓ :=
            mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ = 1 := by field_simp
    by_cases h0 : s m = 0
    · rw [annulusWeight_zero h0]
      exact hkey
    · by_cases h1 : s m = 1
      · rw [annulusWeight_one h1]
        exact hkey
      · by_cases h2 : 2 ≤ s m
        · rw [annulusWeight_ge_two h2]
          have hsm : (2 : ℝ) ≤ (s m : ℝ) := by exact_mod_cast h2
          have hdpos : (0 : ℝ) < |f - (s m : ℝ)| := by
            have hlt : f - (s m : ℝ) < 0 := by linarith [hf1]
            rw [abs_of_neg hlt]
            linarith [hf1, hsm]
          have hkey2 := kernel_term_le (n := ℓ)
            ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) f (s m) (hdist m hm) hdpos
          have hle : 1 / (2 * |f - (s m : ℝ)|) ≤ 1 / (2 * ((s m : ℝ) - 1)) := by
            apply one_div_le_one_div_of_le
              (by linarith [hsm] : (0 : ℝ) < 2 * ((s m : ℝ) - 1))
            have habs : |f - (s m : ℝ)| = (s m : ℝ) - f := by
              rw [abs_sub_comm,
                abs_of_nonneg (by linarith [hf1, hsm] : (0 : ℝ) ≤ (s m : ℝ) - f)]
            rw [habs]
            linarith [hf1]
          exact hkey2.trans hle
        · have hle : s m ≤ -1 := by omega
          rw [annulusWeight_le_neg_one hle]
          have hsm : (s m : ℝ) ≤ -1 := by exact_mod_cast hle
          have hdpos : (0 : ℝ) < |f - (s m : ℝ)| := by
            have hgt : (0 : ℝ) < f - (s m : ℝ) := by linarith [hf0]
            rw [abs_of_pos hgt]
            linarith [hf0, hsm]
          have hkey2 := kernel_term_le (n := ℓ)
            ((j : ℝ) / (2 ^ K : ℝ) - (m : ℝ) / ℓ) f (s m) (hdist m hm) hdpos
          have hle2 : 1 / (2 * |f - (s m : ℝ)|) ≤ 1 / (2 * |(s m : ℝ)|) := by
            apply one_div_le_one_div_of_le
              (by linarith [abs_pos.mpr (show (s m : ℝ) ≠ 0 by exact_mod_cast h0)] :
                (0 : ℝ) < 2 * |(s m : ℝ)|)
            have habs : |f - (s m : ℝ)| = f - (s m : ℝ) :=
              abs_of_nonneg (by linarith [hf0, hsm] : (0 : ℝ) ≤ f - (s m : ℝ))
            have habs2 : |(s m : ℝ)| = -(s m : ℝ) :=
              abs_of_nonpos (by linarith [hsm] : (s m : ℝ) ≤ 0)
            rw [habs, habs2]
            linarith [hf0]
          exact hkey2.trans hle2
  calc ∑ m ∈ Finset.range ℓ, ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.range ℓ,
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (u : ℂ) / (2 ^ K : ℂ) -
            (m : ℂ) * (u : ℂ) / (ℓ : ℂ)))‖
      ≤ ∑ m ∈ Finset.range ℓ, annulusWeight (s m) := Finset.sum_le_sum hpt
    _ = ∑ s' ∈ (Finset.range ℓ).image s, annulusWeight s' :=
        (Finset.sum_image (f := annulusWeight) hinj).symm
    _ ≤ 2 + ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
        apply count_annulus hℓ1
        intro s' hs'
        simp only [Finset.mem_image] at hs'
        obtain ⟨m, hm, rfl⟩ := hs'
        exact hrange m hm
    _ ≤ 3 + Real.log (ℓ : ℝ) := by
        have hh := harmonic_le_one_add_log (n := ℓ) (by omega : 1 ≤ ℓ)
        linarith

/-- Lemma F2 (interval indicator, §6.3): `∑_m |e_m| ≤ 2 + ln l`.

REPAIR (step 4, 2026-12-10): as originally stated the exponent was real,
`exp(-mu/l)`, so the inner sum is a decaying real geometric sum, not the
Fourier expansion of the interval indicator: it cannot feed `lemmaH`, which
needs the interval indicator's Fourier expansion. The intended statement has
the `2πi` phase, `exp(-2πi·mu/l)`, matching `lemmaW` and `lemmaH_hybrid`.

Proof: as for F1, but with the interval sum (length `L = B - A`) in place of
the full range, and the centred annulus count (`reparam_grid` at `θ = 0` +
`count_annulus_zero`), giving `≤ 1 + H_ℓ ≤ 2 + ln ℓ`. -/
theorem lemmaF2 {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {A B : ℕ} (hAB : A < B ∧ B ≤ ℓ) :
    ∑ m ∈ Finset.range ℓ, ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.Ico A B,
        Complex.exp (2 * Real.pi * Complex.I * (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ)))‖ ≤
      2 + Real.log (ℓ : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
  have hL : B - A ≤ ℓ := by omega
  obtain ⟨s, f, hfdef, hf0, hf1, hdist, hrange, hinj⟩ := reparam_grid (0 : ℝ) hℓ1
  have hf0' : f = 0 := by
    rw [hfdef]
    simp
  have hexp : ∀ m u : ℕ, Complex.exp (2 * Real.pi * Complex.I *
        (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ)))
      = Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ u := by
    intro m u
    have he : 2 * Real.pi * Complex.I * (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ))
        = (u : ℂ) * ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_nat_mul]
  have hsum : ∀ m : ℕ, (∑ u ∈ Finset.Ico A B,
        Complex.exp (2 * Real.pi * Complex.I * (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ))))
      = Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ A *
        ∑ t ∈ Finset.range (B - A),
          Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ t := by
    intro m
    simp only [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [hexp m (A + t), pow_add]
  have hpt : ∀ m ∈ Finset.range ℓ,
      ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.Ico A B,
          Complex.exp (2 * Real.pi * Complex.I * (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ)))‖
        ≤ annulusWeightZero (s m) := by
    intro m hm
    rw [hsum m]
    have hnorm : ‖(1 / (ℓ : ℂ)) * (Complex.exp
          ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ A *
          ∑ t ∈ Finset.range (B - A),
            Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ t)‖
        = (1 / (ℓ : ℝ)) * ‖∑ t ∈ Finset.range (B - A),
          Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ t‖ := by
      have h1 : ‖Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ A‖
          = 1 := by
        rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
      have h2 : ‖(1 : ℂ) / (ℓ : ℂ)‖ = 1 / (ℓ : ℝ) := by
        rw [norm_div, norm_one, Complex.norm_natCast]
      rw [norm_mul, h2, norm_mul, h1, one_mul]
    rw [hnorm]
    obtain ⟨hk1, -⟩ := dirichlet_kernel_bound (-(m : ℝ) / ℓ) (B - A)
    have hkey : (1 / (ℓ : ℝ)) * ‖∑ t ∈ Finset.range (B - A),
          Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ t‖ ≤ 1 := by
      calc (1 / (ℓ : ℝ)) * ‖∑ t ∈ Finset.range (B - A),
            Complex.exp ((2 * Real.pi * (-(m : ℝ) / ℓ) : ℝ) * Complex.I) ^ t‖
          ≤ (1 / (ℓ : ℝ)) * ((B - A : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one hℓpos]
            exact_mod_cast hL
    by_cases h0 : s m = 0
    · rw [annulusWeightZero_zero h0]
      exact hkey
    · rw [annulusWeightZero_ne_zero h0]
      have hdpos : (0 : ℝ) < |(s m : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast h0 : (s m : ℝ) ≠ 0)
      have hdist' : |-(m : ℝ) / ℓ - round (-(m : ℝ) / ℓ)| = |(s m : ℝ)| / ℓ := by
        have hd := hdist m hm
        rw [hf0'] at hd
        rw [zero_sub, zero_sub, abs_neg, ← neg_div] at hd
        exact hd
      have hdist0 : |-(m : ℝ) / ℓ - round (-(m : ℝ) / ℓ)|
          = |(0 : ℝ) - (s m : ℝ)| / ℓ := by
        rw [zero_sub, abs_neg]
        exact hdist'
      have hdpos0 : (0 : ℝ) < |(0 : ℝ) - (s m : ℝ)| := by
        rw [zero_sub, abs_neg]
        exact hdpos
      have hkey2 := kernel_term_le (n := B - A) (-(m : ℝ) / ℓ) 0 (s m) hdist0 hdpos0
      simpa only [zero_sub, abs_neg] using hkey2
  calc ∑ m ∈ Finset.range ℓ, ‖(1 / (ℓ : ℂ)) * ∑ u ∈ Finset.Ico A B,
          Complex.exp (2 * Real.pi * Complex.I * (-(m : ℂ) * (u : ℂ) / (ℓ : ℂ)))‖
      ≤ ∑ m ∈ Finset.range ℓ, annulusWeightZero (s m) := Finset.sum_le_sum hpt
    _ = ∑ s' ∈ (Finset.range ℓ).image s, annulusWeightZero s' :=
        (Finset.sum_image (f := annulusWeightZero) hinj).symm
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / k := by
        apply count_annulus_zero hℓ1
        intro s' hs'
        simp only [Finset.mem_image] at hs'
        obtain ⟨m, hm, rfl⟩ := hs'
        exact hrange m hm
    _ ≤ 2 + Real.log (ℓ : ℝ) := by
        have hh := harmonic_le_one_add_log (n := ℓ) (by omega : 1 ≤ ℓ)
        linarith

/-- Counterexample to the ORIGINAL (pre-repair) `lemmaF1` statement, whose
exponent was real: at `ℓ = 101, j = 1, K = 0` the left side is `≈ 6.72 × 10⁴¹`
while the bound is `3 + ln 101 ≈ 7.62`. The `m = 0` summand alone already
exceeds the bound: it is `(1/101)·∑_{u<101} e^u ≥ (1/101)·e^100 ≥ (1/101)·11^10`,
while `3 + ln 101 < 10`. -/
theorem lemmaF1_counterexample :
    ¬ (∑ m ∈ Finset.range 101, ‖(1 / (101 : ℂ)) * ∑ u ∈ Finset.range 101,
        Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
          (m : ℂ) * (u : ℂ) / (101 : ℂ))‖ ≤ 3 + Real.log (101 : ℝ)) := by
  intro h
  have hlog : Real.log (101 : ℝ) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 101)]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h7]
    calc (101 : ℝ) < 128 := by norm_num
      _ = 2 ^ 7 := by norm_num
      _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
  have hexp100 : (11 : ℝ) ^ 10 ≤ Real.exp 100 := by
    have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have h100 : Real.exp 100 = (Real.exp 10) ^ 10 := by
      rw [show (100 : ℝ) = (10 : ℕ) * 10 by norm_num, Real.exp_nat_mul]
    rw [h100]
    exact pow_le_pow_left₀ (by norm_num) h10 10
  have h0 : (3 : ℝ) + Real.log 101 < ‖(1 / (101 : ℂ)) * ∑ u ∈ Finset.range 101,
        Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
          (0 : ℂ) * (u : ℂ) / (101 : ℂ))‖ := by
    have hexp : ∀ u : ℕ, Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
          (0 : ℂ) * (u : ℂ) / (101 : ℂ))
        = ((Real.exp (u : ℝ) : ℝ) : ℂ) := by
      intro u
      have he : (1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) - (0 : ℂ) * (u : ℂ) / (101 : ℂ)
          = ((u : ℝ) : ℂ) := by
        push_cast
        ring
      rw [he, ← Complex.ofReal_exp]
    have hsum : (∑ u ∈ Finset.range 101,
          Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
            (0 : ℂ) * (u : ℂ) / (101 : ℂ)))
        = ((∑ u ∈ Finset.range 101, Real.exp (u : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro u _
      exact hexp u
    have hnorm : ‖(1 / (101 : ℂ)) * ∑ u ∈ Finset.range 101,
          Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
            (0 : ℂ) * (u : ℂ) / (101 : ℂ))‖
        = (1 / 101) * ∑ u ∈ Finset.range 101, Real.exp (u : ℝ) := by
      rw [hsum]
      have hcast : (1 / (101 : ℂ)) *
            ((∑ u ∈ Finset.range 101, Real.exp (u : ℝ) : ℝ) : ℂ)
          = (((1 : ℝ) / 101) * ∑ u ∈ Finset.range 101, Real.exp (u : ℝ) : ℝ) := by
        push_cast
        ring
      rw [hcast, Complex.norm_real]
      exact Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 101)
        (Finset.sum_nonneg (fun u _ => Real.exp_nonneg _)))
    rw [hnorm]
    have hge : Real.exp 100 ≤ ∑ u ∈ Finset.range 101, Real.exp (u : ℝ) := by
      apply Finset.single_le_sum (f := fun u : ℕ => Real.exp (u : ℝ))
        (fun u _ => Real.exp_nonneg _)
      simp
    have hnum : (10 : ℝ) < (1 / 101) * 11 ^ 10 := by norm_num
    calc (3 : ℝ) + Real.log 101 < 3 + 7 := by linarith [hlog]
      _ = 10 := by norm_num
      _ < (1 / 101) * 11 ^ 10 := hnum
      _ ≤ (1 / 101) * ∑ u ∈ Finset.range 101, Real.exp (u : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans hexp100 hge) (by norm_num)
  have hle : ‖(1 / (101 : ℂ)) * ∑ u ∈ Finset.range 101,
        Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
          (0 : ℂ) * (u : ℂ) / (101 : ℂ))‖
      ≤ ∑ m ∈ Finset.range 101, ‖(1 / (101 : ℂ)) * ∑ u ∈ Finset.range 101,
        Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
          (m : ℂ) * (u : ℂ) / (101 : ℂ))‖ := by
    apply Finset.single_le_sum (f := fun m : ℕ => ‖(1 / (101 : ℂ)) * ∑ u ∈ Finset.range 101,
        Complex.exp ((1 : ℂ) * (u : ℂ) / (2 ^ 0 : ℂ) -
          (m : ℂ) * (u : ℂ) / (101 : ℂ))‖)
      (fun m _ => norm_nonneg _)
    simp
  linarith [h, h0, hle]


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
