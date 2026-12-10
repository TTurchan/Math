import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Ring

open scoped BigOperators

/-!
# Zauner route (a) — proved negatives (rank 99)

Source: `~/workspace/neargroup/NOTES.md` §§C, E3, F3,
`~/workspace/lean-formalization/BACKLOG.md` §1G, rank 99.

Status: Mathlib draft for future compilation. Nothing in this file has been
compiled (Mathlib is assumed unavailable in this environment); bug-fixing is
step 2. Every `sorry` carries a `-- TODO (step 2): ...` comment, and every
sorry is listed in the delivery report for the ledger.

The finite setup (`b`, `F⁻`, `V_λ`, pentagon, pairing, `E(0)` quadratic) is
duplicated from `ZaunerLemma2.lean` so that this file stands alone.

Three proved negatives:
(i) §E3 — the `y = 0` summed pentagon identity collapses: summing the
    pentagon at `y = 0` against `conj (E x)` reduces, via the pairing
    alone, to the `E(0)` quadratic itself, so it contains no information
    about `S = ∑_{u ≠ 0} |E u| ^ 2`. A proved finite algebraic identity.
(ii) §C — Jennrich degree-2 lifts do not exist in general: the span of the
    lifts `w_E w_Eᵀ` has dimension `|Z_±|_λ` (2, or 4 for `N = 13`), while
    the space cut out by the linearised degree-2 equations has strictly
    larger dimension (4, 7, 6, 10 for `N = 7, 9, 11, 13`). The dimension
    counts are recorded here as exact data; the identification of the
    tabulated numbers with the actual Jennrich spaces needs exact
    cyclotomic-field linear algebra in place of the numerics (step 2).
(iii) §F3 — the K-operator Hilbert–Schmidt identity is FALSE: the claimed
    `∑ u, |E u| ^ 10` identity is wrong (error 1.7 for unitary, 2×10^6 for
    real), because `‖K^5‖_HS ^ 2` is not `∑ |E u| ^ 10` (`K` is not normal).
    Stated as an explicit counterexample, with the errors as data; exact
    cyclotomic verification is step-2 work.

Caveats, exactly as in the notes (taken as given; the primary literature was
not re-read): the Jennrich dimensions and the K-operator falsity rest on
floating-point computation in the notes; an exact formalization needs exact
cyclotomic-field linear algebra in place of the numerics. The `y = 0`
collapse (i) is proved algebraically in the notes.
-/

noncomputable section

section ZaunerRouteANegatives

variable (N : ℕ) [NeZero N] (a : ℤ) (m : ZMod N → ℂ) (lam : ℂ)

/-- The bicharacter `b(x, y) = ζ_N ^ (a * x * y)` (NOTES.md, Setup); see
`ZaunerLemma2.lean` for the representative caveat. -/
def b (x y : ZMod N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((a : ℂ) * (x.val : ℂ) * (y.val : ℂ) / (N : ℂ)))

/-- `√N` as a real number. -/
def sqrtN : ℝ := Real.sqrt (N : ℝ)

/-- `√N` as a complex number. -/
def sqrtNC : ℂ := (Real.sqrt (N : ℝ) : ℂ)

/-- The inverse Fourier transform `F⁻`, normalised by `1 / √N`. -/
def fourierMinus (f : ZMod N → ℂ) (u : ZMod N) : ℂ :=
  (1 / sqrtNC N) * ∑ x, f x * b N a x (-u)

/-- The `W`-eigenspace `V_λ` (NOTES.md §H2). -/
def IsEigen (w : ZMod N → ℂ) : Prop :=
  ∀ u, fourierMinus N a w u = lam * m u * w u

/-- The pentagon constant `C = -λ * E 0` (NOTES.md §§E3, H). -/
def pentagonConst (E : ZMod N → ℂ) : ℂ := -lam * E 0

/-- The cross-correlation `A_w(t) = ∑ x, conj (w x) * E (x - t)`
(NOTES.md §H). -/
def crossCorr (w E : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  ∑ x, (starRingEnd ℂ) (w x) * E (x - t)

/-- The autocorrelation `A(t) = ∑ x, conj (E x) * E (x - t)` (NOTES.md §E4). -/
def autocorr (E : ZMod N → ℂ) (t : ZMod N) : ℂ := crossCorr N E E t

/-- A solution `E`: `E ∈ V_λ`, the pentagon `RW (32)`, the pairing
`m u * E u * E (-u) = 1` for `u ≠ 0`, and the `E(0)` quadratic
`E 0 ^ 2 = √N * E 0 + 1`. -/
def IsPentagonSolution (E : ZMod N → ℂ) : Prop :=
  IsEigen N a m lam E ∧
  (∀ x y, b N a x y * E x * E y =
    pentagonConst N lam E + (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * E (x - t)) ∧
  (∀ u, u ≠ 0 → m u * E u * E (-u) = 1) ∧
  E 0 ^ 2 = sqrtNC N * E 0 + 1

theorem b_zero_right (x : ZMod N) : b N a x 0 = 1 := by
  simp [b]

/-! ### (i) The `y = 0` summed pentagon identity collapses (NOTES.md §E3) -/

/-- `S = ∑_{u ≠ 0} |E u| ^ 2` (NOTES.md §E2). The norm criterion is
`S ≥ N - 1`, with equality iff unitary type. -/
def normSqSum (E : ZMod N → ℂ) : ℝ :=
  ∑ u ∈ Finset.univ.erase 0, ‖E u‖ ^ 2

/-- The cubic moment `T = ∑_{x,t} conj (E x) * E (-t) * E t * m t * E (x - t)`
(NOTES.md §E3). -/
def cubicMoment (E : ZMod N → ℂ) : ℂ :=
  ∑ x, ∑ t, (starRingEnd ℂ) (E x) * E (-t) * E t * m t * E (x - t)

/-- The `y = 0` pentagon, summed against `conj (E x)`: the sum over `x` of
`conj (E x)` times (left side minus right side of the pentagon at `y = 0`,
using `b N a x 0 = 1`). The pentagon at `y = 0` is
`E x * E 0 = C + (1 / √N) * ∑ t, E (-t) * E t * m t * E (x - t)`. -/
def summedPentagonY0 (E : ZMod N → ℂ) : ℂ :=
  ∑ x, (starRingEnd ℂ) (E x) * (E x * E 0 -
    (pentagonConst N lam E + (1 / sqrtNC N) * ∑ t, E (-t) * E t * m t * E (x - t)))

/-- `A 0 = |E 0| ^ 2 + S`: the `t = 0` autocorrelation is the full norm
squared, split at `x = 0`. -/
theorem autocorr_zero (E : ZMod N → ℂ) :
    autocorr N E 0 = ((‖E 0‖ ^ 2 + normSqSum N E : ℝ) : ℂ) := by
  have key : ∀ x : ZMod N, (starRingEnd ℂ) (E x) * E x = ((‖E x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsplit : (∑ x, ‖E x‖ ^ 2 : ℝ) = ‖E 0‖ ^ 2 + normSqSum N E :=
    (Finset.add_sum_erase Finset.univ (fun x => ‖E x‖ ^ 2) (Finset.mem_univ 0)).symm
  show (∑ x, (starRingEnd ℂ) (E x) * E (x - 0)) =
    ((‖E 0‖ ^ 2 + normSqSum N E : ℝ) : ℂ)
  simp only [sub_zero]
  rw [← hsplit, Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun x _ => key x)

/-- The cubic moment closes by the pairing alone (NOTES.md §E3): with
`A(t) = ∑ x, conj (E x) * E (x - t)`,
`T = (E 0 ^ 2 - 1) * A 0 + N * |Ê 0| ^ 2`. -/
theorem cubic_moment_closure (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (hm0 : m 0 = 1) :
    cubicMoment N m E = (E 0 ^ 2 - 1) * autocorr N E 0 +
      (N : ℂ) * ((‖fourierMinus N a E 0‖ ^ 2 : ℝ) : ℂ) := by
  have hpair := hE.2.2.1
  -- Step 1: factor the `x`-sum out as the autocorrelation.
  have hT : cubicMoment N m E = ∑ t, E (-t) * E t * m t * autocorr N E t := by
    show (∑ x, ∑ t, (starRingEnd ℂ) (E x) * E (-t) * E t * m t * E (x - t))
        = ∑ t, E (-t) * E t * m t * ∑ x, (starRingEnd ℂ) (E x) * E (x - t)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  -- Step 2: split the `t`-sum at `t = 0`; the pairing makes every `t ≠ 0`
  -- factor equal to `1`.
  have hsplit : (∑ t, E (-t) * E t * m t * autocorr N E t)
      = E 0 ^ 2 * autocorr N E 0
        + ∑ t ∈ Finset.univ.erase 0, autocorr N E t := by
    calc (∑ t, E (-t) * E t * m t * autocorr N E t)
        = E (-0) * E 0 * m 0 * autocorr N E 0
          + ∑ t ∈ Finset.univ.erase 0, E (-t) * E t * m t * autocorr N E t :=
          (Finset.add_sum_erase Finset.univ
            (fun t => E (-t) * E t * m t * autocorr N E t) (Finset.mem_univ 0)).symm
      _ = E 0 ^ 2 * autocorr N E 0
          + ∑ t ∈ Finset.univ.erase 0, autocorr N E t := by
          have h0 : E (-0) * E 0 * m 0 * autocorr N E 0
              = E 0 ^ 2 * autocorr N E 0 := by
            simp only [neg_zero, hm0, mul_one]
            ring
          have hne : ∀ t ∈ Finset.univ.erase 0,
              E (-t) * E t * m t * autocorr N E t = autocorr N E t := by
            intro t ht
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
            have hp := hpair t ht0
            have h1 : E (-t) * E t * m t = 1 := by linear_combination hp
            rw [h1, one_mul]
          rw [h0, Finset.sum_congr rfl hne]
  -- Step 3: `∑ t, A t = N * ‖Ê 0‖ ^ 2`, by reindexing `t ↦ x - t`.
  have hsumA : (∑ t, autocorr N E t)
      = (N : ℂ) * ((‖fourierMinus N a E 0‖ ^ 2 : ℝ) : ℂ) := by
    have hswap : (∑ t, autocorr N E t)
        = (∑ x, (starRingEnd ℂ) (E x)) * (∑ s, E s) := by
      show (∑ t, ∑ x, (starRingEnd ℂ) (E x) * E (x - t)) = _
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun t => rfl)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hsqrt : sqrtNC N ≠ 0 := by
      have h1 : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
      show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
      exact_mod_cast h1
    have hE0 : fourierMinus N a E 0 = (1 / sqrtNC N) * ∑ x, E x := by
      show (1 / sqrtNC N) * ∑ x, E x * b N a x (-0) = _
      simp [b_zero_right]
    have hS : (∑ s, E s) = sqrtNC N * fourierMinus N a E 0 := by
      rw [hE0, ← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
    have hconj : (∑ x, (starRingEnd ℂ) (E x)) = (starRingEnd ℂ) (∑ s, E s) := by
      rw [map_sum]
    have hnorm : (starRingEnd ℂ) (∑ s, E s) * (∑ s, E s)
        = ((‖∑ s, E s‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnormS : ‖∑ s, E s‖ ^ 2 = (N : ℝ) * ‖fourierMinus N a E 0‖ ^ 2 := by
      rw [hS, norm_mul]
      show (‖((Real.sqrt (N : ℝ) : ℂ))‖ * ‖fourierMinus N a E 0‖) ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [hswap, hconj, hnorm, hnormS, Complex.ofReal_mul, Complex.ofReal_natCast]
  have herase : (∑ t ∈ Finset.univ.erase 0, autocorr N E t)
      = (∑ t, autocorr N E t) - autocorr N E 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun t => autocorr N E t)
      (Finset.mem_univ 0)
    rw [← h, add_sub_cancel_left]
  rw [hT, hsplit, herase, hsumA]
  ring

/-- The `y = 0` summed pentagon identity collapses (NOTES.md §E3, proved
algebraically): the whole summed identity reduces to
`(√N * E 0 - E 0 ^ 2 + 1) * A 0 = 0` (up to the factor `√N`), i.e. to the
`E(0)` quadratic itself. It therefore contains no information about `S`.
The fully summed `(x, y)` and `y = x` identities were also checked
numerically (residuals ~1e-12) and give no `S` bound either. -/
theorem summed_pentagon_y0_collapse (E : ZMod N → ℂ)
    (hE : IsPentagonSolution N a m lam E) (hm0 : m 0 = 1)
    (hE0real : (starRingEnd ℂ) (E 0) = E 0) (hlam : ‖lam‖ = 1) :
    sqrtNC N * summedPentagonY0 N m lam E =
      (sqrtNC N * E 0 - E 0 ^ 2 + 1) * autocorr N E 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hN : sqrtNC N * sqrtNC N = (N : ℂ) := by
    show ((Real.sqrt (N : ℝ) : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    exact Complex.ofReal_natCast N
  -- The eigen-condition at `0`: `Ê 0 = λ * E 0`.
  have hE0 : fourierMinus N a E 0 = lam * E 0 := by
    have h := hE.1 0
    rw [hm0, mul_one] at h
    exact h
  -- Hence `∑ E = √N * λ * E 0`.
  have hsumE : (∑ x, E x) = sqrtNC N * lam * E 0 := by
    have hE0' : fourierMinus N a E 0 = (1 / sqrtNC N) * ∑ x, E x := by
      show (1 / sqrtNC N) * ∑ x, E x * b N a x (-0) = _
      simp [b_zero_right]
    rw [hE0] at hE0'
    have h2 : sqrtNC N * ((1 / sqrtNC N) * ∑ x, E x) = ∑ x, E x := by
      rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
    rw [← h2, ← hE0']
    exact (mul_assoc _ _ _).symm
  have hsumconj : (∑ x, (starRingEnd ℂ) (E x))
      = sqrtNC N * (starRingEnd ℂ) lam * E 0 := by
    have h1 : (∑ x, (starRingEnd ℂ) (E x)) = (starRingEnd ℂ) (∑ x, E x) := by
      rw [map_sum]
    have h2 : (starRingEnd ℂ) (sqrtNC N) = sqrtNC N := by
      show (starRingEnd ℂ) ((Real.sqrt (N : ℝ) : ℂ)) = (Real.sqrt (N : ℝ) : ℂ)
      simp
    rw [h1, hsumE, map_mul, map_mul, h2, hE0real]
  have hlam1 : lam * (starRingEnd ℂ) lam = 1 := by
    have h := Complex.mul_conj lam
    rw [Complex.normSq_eq_norm_sq, hlam] at h
    simpa using h
  have hE0sq : ((‖E 0‖ ^ 2 : ℝ) : ℂ) = E 0 ^ 2 := by
    have h2 : E 0 * (starRingEnd ℂ) (E 0) = E 0 ^ 2 := by rw [hE0real]; ring
    rw [← h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hThat : ((‖fourierMinus N a E 0‖ ^ 2 : ℝ) : ℂ) = E 0 ^ 2 := by
    rw [hE0, norm_mul, hlam, one_mul]
    exact hE0sq
  -- The cubic moment, with `‖Ê 0‖ ^ 2` evaluated as `E 0 ^ 2`.
  have hT' : cubicMoment N m E
      = (E 0 ^ 2 - 1) * autocorr N E 0 + (N : ℂ) * E 0 ^ 2 := by
    rw [cubic_moment_closure N a m lam E hE hm0, hThat]
  -- The `C`-term: `C * ∑ conj E = -√N * E 0 ^ 2`.
  have hC : pentagonConst N lam E * (∑ x, (starRingEnd ℂ) (E x))
      = -sqrtNC N * E 0 ^ 2 := by
    rw [hsumconj]
    show (-lam * E 0) * (sqrtNC N * (starRingEnd ℂ) lam * E 0) = _
    have h3 : (-lam * E 0) * (sqrtNC N * (starRingEnd ℂ) lam * E 0)
        = -sqrtNC N * (lam * (starRingEnd ℂ) lam) * E 0 ^ 2 := by ring
    rw [h3, hlam1]
    ring
  have hA0 : autocorr N E 0 = ∑ x, (starRingEnd ℂ) (E x) * E x := by
    show (∑ x, (starRingEnd ℂ) (E x) * E (x - 0)) = _
    exact Finset.sum_congr rfl (fun x _ => by rw [sub_zero])
  -- Expand the summed pentagon into its three pieces.
  have hexpand : summedPentagonY0 N m lam E
      = autocorr N E 0 * E 0
        - pentagonConst N lam E * (∑ x, (starRingEnd ℂ) (E x))
        - (1 / sqrtNC N) * cubicMoment N m E := by
    calc summedPentagonY0 N m lam E
        = ∑ x, ((starRingEnd ℂ) (E x) * E x * E 0
            - pentagonConst N lam E * (starRingEnd ℂ) (E x)
            - (1 / sqrtNC N) * ((starRingEnd ℂ) (E x) *
                ∑ t, E (-t) * E t * m t * E (x - t))) := by
          show (∑ x, (starRingEnd ℂ) (E x) * (E x * E 0 -
              (pentagonConst N lam E + (1 / sqrtNC N) *
                ∑ t, E (-t) * E t * m t * E (x - t)))) = _
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ = (∑ x, (starRingEnd ℂ) (E x) * E x * E 0)
            - (∑ x, pentagonConst N lam E * (starRingEnd ℂ) (E x))
            - (∑ x, (1 / sqrtNC N) * ((starRingEnd ℂ) (E x) *
                ∑ t, E (-t) * E t * m t * E (x - t))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = autocorr N E 0 * E 0
            - pentagonConst N lam E * (∑ x, (starRingEnd ℂ) (E x))
            - (1 / sqrtNC N) * cubicMoment N m E := by
          have ha : (∑ x, (starRingEnd ℂ) (E x) * E x * E 0)
              = autocorr N E 0 * E 0 := by
            rw [hA0, Finset.sum_mul]
          have hb : (∑ x, pentagonConst N lam E * (starRingEnd ℂ) (E x))
              = pentagonConst N lam E * (∑ x, (starRingEnd ℂ) (E x)) := by
            rw [Finset.mul_sum]
          have hc : (∑ x, (1 / sqrtNC N) * ((starRingEnd ℂ) (E x) *
                ∑ t, E (-t) * E t * m t * E (x - t)))
              = (1 / sqrtNC N) * cubicMoment N m E := by
            rw [← Finset.mul_sum]
            congr 1
            show (∑ x, (starRingEnd ℂ) (E x) *
                ∑ t, E (-t) * E t * m t * E (x - t))
                = ∑ x, ∑ t, (starRingEnd ℂ) (E x) * E (-t) * E t * m t * E (x - t)
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            ring
          rw [ha, hb, hc]
  rw [hexpand, hC, hT', ← hN, mul_sub, mul_sub,
    show sqrtNC N * ((1 / sqrtNC N) * ((E 0 ^ 2 - 1) * autocorr N E 0
        + sqrtNC N * sqrtNC N * E 0 ^ 2))
        = (E 0 ^ 2 - 1) * autocorr N E 0 + sqrtNC N * sqrtNC N * E 0 ^ 2 from by
      rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]]
  ring

/-- Corollary: since `E 0` satisfies the `E(0)` quadratic, the factor
`√N * E 0 - E 0 ^ 2 + 1` is zero, so the summed `y = 0` identity is `0 = 0`.
Do not pursue weighted sums of this shape: any sum whose cubic term closes
via the pairing alone will collapse the same way (NOTES.md §E3). -/
theorem summed_pentagon_y0_trivial (E : ZMod N → ℂ)
    (hE : IsPentagonSolution N a m lam E) (hm0 : m 0 = 1)
    (hE0real : (starRingEnd ℂ) (E 0) = E 0) (hlam : ‖lam‖ = 1) :
    sqrtNC N * summedPentagonY0 N m lam E = 0 := by
  rw [summed_pentagon_y0_collapse N a m lam E hE hm0 hE0real hlam]
  have hq := hE.2.2.2
  have hfactor : sqrtNC N * E 0 - E 0 ^ 2 + 1 = 0 := by
    rw [hq]; ring
  rw [hfactor]
  simp

/-! ### (ii) Jennrich degree-2 lifts do not exist in general (NOTES.md §C) -/

/-- Dimension of the span of the lifts `w_E w_Eᵀ` over the real
torus/hyperbola points: `|Z_±|_λ`, i.e. 2, or 4 for `N = 13`
(NOTES.md §C). Recorded as exact data; `0` outside the scanned range. -/
def liftDim : ℕ → ℕ
  | 7 => 2
  | 9 => 2
  | 11 => 2
  | 13 => 4
  | _ => 0

/-- Dimension of the space cut out by the linearised degree-2 equations
`tr ((Q_u - Q_0) S) = 0`: 4 (`N = 7`), 7 (`N = 9`), 6 (`N = 11`),
10 (`N = 13`) (NOTES.md §C). Recorded as exact data. -/
def linDim : ℕ → ℕ
  | 7 => 4
  | 9 => 7
  | 11 => 6
  | 13 => 10
  | _ => 0

/-- Whether a positive-definite element exists in the affine space
`{tr (Q_u S) = 1}` (NOTES.md §C), as `(torus, hyperbola)`:
torus: exists for `N = 7, 9, 13` but NOT `N = 11`; hyperbola: exists for
`N = 7` but not `N = 9, 13` (no hyperbola datum is recorded for `N = 11`).
`none` means "not recorded in the notes". -/
def pdData : ℕ → (Option Bool × Option Bool)
  | 7 => (some true, some true)
  | 9 => (some true, some false)
  | 11 => (some false, none)
  | 13 => (some true, some false)
  | _ => (none, none)

/-- The dimension gap, as pure arithmetic on the tabulated data:
for `N ∈ {7, 9, 11, 13}` the degree-2 cut-out space is strictly larger
than the span of the lifts. -/
theorem jennrich_dim_gap (N : ℕ) (hN : N ∈ ({7, 9, 11, 13} : Finset ℕ)) :
    liftDim N < linDim N := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl | rfl <;> decide

/-- The outer product `w wᵀ` as a matrix. -/
def outer {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => w i * w j

/-- The span of the lifts `w_E w_Eᵀ` over a finite set of points `pts`. -/
def liftSpan {n : ℕ} (pts : Finset (Fin n → ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ ((fun w => outer w) '' (pts : Set (Fin n → ℂ)))

/-- The space cut out by the linearised degree-2 equations
`tr ((Q_u - Q_0) S) = 0` for all `u`. -/
def cutSpace {n : ℕ} (Qs : ZMod N → Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {S | ∀ u, Matrix.trace ((Qs u - Qs 0) * S) = 0}
  zero_mem' := by
    intro u
    simp
  add_mem' := by
    intro S T hS hT u
    rw [mul_add, Matrix.trace_add, hS u, hT u, add_zero]
  smul_mem' := by
    intro c S hS u
    simp [Matrix.trace_smul, hS u]

/-- A Jennrich setup: the lift points and the matrices `Q_u`, together with
the two tabulated dimension counts. The counts are fields of this structure
so that the conclusion below is the pure dimension-count implication; the
step-2 work is exhibiting a setup with these counts from the exact
cyclotomic-field computation (`jennrich_setup_exists`). -/
structure JennrichSetup (N : ℕ) where
  n : ℕ
  pts : Finset (Fin n → ℂ)
  Qs : ZMod N → Matrix (Fin n) (Fin n) ℂ
  lift_dim : Module.finrank ℂ (liftSpan pts) = liftDim N
  cut_dim : Module.finrank ℂ (cutSpace N Qs) = linDim N

/-- The dimension counts over the cyclotomic field (NOTES.md §C). The proof
needs exact cyclotomic-field linear algebra in place of the numerics; the
numbers themselves are the tabulated data (`liftDim`, `linDim`). -/
theorem jennrich_setup_exists (N : ℕ)
    (hN : N ∈ ({7, 9, 11, 13} : Finset ℕ)) :
    Nonempty (JennrichSetup N) := by
  -- TODO (step 2): exact cyclotomic-field linear algebra in place of the
  -- numerics: construct the lift points `w_E` and the matrices `Q_u` and
  -- compute the two finite dimensions exactly (they are 2 / 4 and
  -- 4 / 7 / 6 / 10 respectively for `N = 7 / 9 / 11 / 13`).
  sorry

/-- Conclusion (NOTES.md §C): the degree-2 linearised equations do NOT cut
out the span of the lifts; the pentagon (degree 3) linearisations are
needed. This is the dimension-count implication, proved from the setup;
the numerical content is isolated in `jennrich_setup_exists` above. -/
theorem jennrich_degree2_does_not_cut_out (N : ℕ)
    (hN : N ∈ ({7, 9, 11, 13} : Finset ℕ)) (s : JennrichSetup N) :
    liftSpan s.pts ≠ cutSpace N s.Qs := by
  intro hEq
  have hgap := jennrich_dim_gap N hN
  have h1 := s.lift_dim
  rw [hEq] at h1
  rw [s.cut_dim] at h1
  exact (Nat.ne_of_lt hgap) h1.symm

/-- The positive-definite-element data (NOTES.md §C), as recorded in
`pdData`: torus PD exists for `N = 7, 9, 13` but NOT `N = 11`;
hyperbola PD exists for `N = 7` but not `N = 9, 13`. Conclusion: the
naive degree-2 Jennrich `P` does not exist in general; the positivity
lives in the full moment / trace-form setting, not in `Sym^2 (ℝ^n)` alone. -/
theorem jennrich_pd_data :
    pdData 7 = (some true, some true) ∧
    pdData 9 = (some true, some false) ∧
    pdData 11 = (some false, none) ∧
    pdData 13 = (some true, some false) := by
  decide

/-! ### (iii) The K-operator Hilbert–Schmidt identity is false (NOTES.md §F3) -/

/-- The K-operator (RW Thm 6, NOTES.md §F3): `K f x = E x * f̂ (-x)`,
as a matrix: `(K δ_y) x = E x * (1 / √N) * b y x`. -/
def kMatrix (E : ZMod N → ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun x y => E x * (1 / sqrtNC N) * b N a y x

/-- The bicharacter exponent `exp (2πi * P / N)` depends only on `P`
modulo `N`: if `P = Q + N * k` then the two exponentials agree, since
`exp (2πi * k) = 1`. (Duplicated from `ZaunerLemma2.lean`, which this
file does not import, so that this file stands alone.) -/
theorem exp_bichar_congr {P Q : ℂ} (h : ∃ k : ℤ, P = Q + (N : ℂ) * (k : ℂ)) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (P / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Q / (N : ℂ))) := by
  obtain ⟨k, hk⟩ := h
  have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (NeZero.pos N))
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (P / (N : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I * (Q / (N : ℂ))
        + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hk]
    have e1 : (Q + (N : ℂ) * (k : ℂ)) / (N : ℂ)
        = Q / (N : ℂ) + (k : ℂ) := by
      rw [add_div, mul_comm (N : ℂ) (k : ℂ), mul_div_cancel_right₀ _ hN0]
    rw [e1]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [NeZero N] in
/-- The bicharacter is symmetric: `b x y = b y x`. -/
theorem b_symm (x y : ZMod N) : b N a x y = b N a y x := by
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a : ℂ) * (x.val : ℂ) * (y.val : ℂ) / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a : ℂ) * (y.val : ℂ) * (x.val : ℂ) / (N : ℂ)))
  congr 1
  ring

/-- `b y x * b y z = b y (x + z)` (the exponents add mod `N`). -/
theorem b_add_right (y x z : ZMod N) :
    b N a y x * b N a y z = b N a y (x + z) := by
  have hcongr : ((y.val : ℤ) * (x.val : ℤ) + (y.val : ℤ) * (z.val : ℤ))
      ≡ ((y.val : ℤ) * ((x + z).val : ℤ)) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  have hprod : b N a y x * b N a y z
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((a : ℂ) * (((y.val : ℂ) * (x.val : ℂ) + (y.val : ℂ) * (z.val : ℂ))) / (N : ℂ))) := by
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hprod]
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (((y.val : ℂ) * (x.val : ℂ) + (y.val : ℂ) * (z.val : ℂ))) / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (y.val : ℂ) * ((x + z).val : ℂ) / (N : ℂ)))
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  have hkC : (a : ℂ) * (((y.val : ℂ) * (x.val : ℂ) + (y.val : ℂ) * (z.val : ℂ)))
      = (a : ℂ) * (y.val : ℂ) * ((x + z).val : ℂ)
        + (N : ℂ) * ((-(a * k) : ℤ) : ℂ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    push_cast
    linear_combination (-(a : ℂ)) * h2
  exact exp_bichar_congr N ⟨-(a * k), hkC⟩

/-- The K² operator reduction (RW Thm 6, first step towards `k_trace_fifth`):
for a pentagon solution `E`,
`(K²) x z = (λ / √N) * E x * m (-(x + z)) * E (-(x + z))`.
Note: this step uses only the eigen-condition `F⁻ E = λ * m * E`
(part of `IsPentagonSolution`), not the pentagon identity itself;
the pentagon first enters at the K³ step. Verified numerically in
NOTES.md §F3 / `k_operator.py` via the K² matrix. -/
theorem kMatrix_sq (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (x z : ZMod N) :
    ((kMatrix N a E) ^ 2) x z =
      (lam / sqrtNC N) * E x * m (-(x + z)) * E (-(x + z)) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  -- The inner sum, by the eigen-condition at `-(x + z)`.
  have hsum : (∑ y, E y * b N a y (x + z))
      = sqrtNC N * lam * m (-(x + z)) * E (-(x + z)) := by
    have h1 : fourierMinus N a E (-(x + z))
        = (1 / sqrtNC N) * ∑ y, E y * b N a y (x + z) := by
      show (1 / sqrtNC N) * ∑ y, E y * b N a y (-(-(x + z))) = _
      rw [neg_neg]
    have h2 := hE.1 (-(x + z))
    rw [h1] at h2
    calc (∑ y, E y * b N a y (x + z))
        = sqrtNC N * ((1 / sqrtNC N) * ∑ y, E y * b N a y (x + z)) := by
          rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
      _ = sqrtNC N * (lam * m (-(x + z)) * E (-(x + z))) := by rw [← h2]
      _ = sqrtNC N * lam * m (-(x + z)) * E (-(x + z)) := by ring
  -- Expand the matrix square and combine the bicharacters.
  have hexpand : ((kMatrix N a E) ^ 2) x z
      = (E x * (1 / sqrtNC N) * (1 / sqrtNC N))
        * (∑ y, E y * b N a y (x + z)) := by
    rw [pow_two, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    show (kMatrix N a E) x y * (kMatrix N a E) y z
        = E x * (1 / sqrtNC N) * (1 / sqrtNC N) * (E y * b N a y (x + z))
    show (E x * (1 / sqrtNC N) * b N a y x) * (E y * (1 / sqrtNC N) * b N a z y)
        = E x * (1 / sqrtNC N) * (1 / sqrtNC N) * (E y * b N a y (x + z))
    have hb : b N a y x * b N a y z = b N a y (x + z) := b_add_right N a y x z
    calc (E x * (1 / sqrtNC N) * b N a y x) * (E y * (1 / sqrtNC N) * b N a z y)
        = (E x * (1 / sqrtNC N) * (1 / sqrtNC N) * E y)
            * (b N a y x * b N a y z) := by
          rw [b_symm N a z y]; ring
      _ = E x * (1 / sqrtNC N) * (1 / sqrtNC N) * (E y * b N a y (x + z)) := by
          rw [hb]; ring
  rw [hexpand, hsum]
  have hkey : (1 / sqrtNC N) * (1 / sqrtNC N) * sqrtNC N = 1 / sqrtNC N := by
    rw [mul_assoc, one_div_mul_cancel hsqrt, mul_one]
  calc (E x * (1 / sqrtNC N) * (1 / sqrtNC N))
        * (sqrtNC N * lam * m (-(x + z)) * E (-(x + z)))
      = ((1 / sqrtNC N) * (1 / sqrtNC N) * sqrtNC N)
        * (lam * E x * m (-(x + z)) * E (-(x + z))) := by ring
    _ = (lam / sqrtNC N) * E x * m (-(x + z)) * E (-(x + z)) := by
        rw [hkey]; ring

/-- The twisted moment `S₀(w) = ∑ s, E s * m (-(w + s)) * E (-(w + s))`
appearing in the K³ reduction: it is the inner `y`-sum left over after
the pentagon at `(y, x)` is summed against `m (-(y + z)) * E (-(y + z))`.
Numerically (NOTES.md §F3) it is the two-value function
`S₀(w) = (E 0 ^ 2 - 1) + N * δ_{w,0}`; that closed form is not proved
here. -/
def kCubeMoment (E : ZMod N → ℂ) (w : ZMod N) : ℂ :=
  ∑ s, E s * m (-(w + s)) * E (-(w + s))

/-- `μ = ∑ w, m w * E w`, the total twisted moment. -/
def mESum (E : ZMod N → ℂ) : ℂ :=
  ∑ w, m w * E w

/-- The K³ operator reduction (RW Thm 6, second step towards
`k_trace_fifth`): for a pentagon solution `E`,
`(K³) x z = (λ / N) * (C * μ + (1 / √N) * ∑ t, E (x - t) * E t * m t * S₀ (t + z))`,
where `C = -λ * E 0`, `μ = ∑ w, m w * E w` and `S₀` is the twisted
moment above. This is the step where the pentagon first enters: the
pentagon at `(y, x)`, summed against `m (-(y + z)) * E (-(y + z))`,
rewrites `E x * ∑ y, b y x * E y * m (-(y + z)) * E (-(y + z))`.
Verified numerically in NOTES.md §F3 / `k_operator.py` via the K³ matrix. -/
theorem kMatrix_cube (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (x z : ZMod N) :
    ((kMatrix N a E) ^ 3) x z =
      (lam / (N : ℂ)) * (pentagonConst N lam E * mESum N m E +
        (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * kCubeMoment N m E (t + z)) := by
  have hN : sqrtNC N * sqrtNC N = (N : ℂ) := by
    show ((Real.sqrt (N : ℝ) : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    exact Complex.ofReal_natCast N
  have hkey : (1 / sqrtNC N) * (lam / sqrtNC N) = lam / (N : ℂ) := by
    rw [div_mul_div_comm, one_mul, ← hN]
  have h3 : (kMatrix N a E) ^ 3 = (kMatrix N a E) * (kMatrix N a E) ^ 2 :=
    pow_succ' _ _
  -- Step 1: expand `K³ = K * K²` and use `kMatrix_sq`.
  have hexpand : ((kMatrix N a E) ^ 3) x z
      = ((lam / (N : ℂ)) * E x) *
          (∑ y, b N a y x * E y * m (-(y + z)) * E (-(y + z))) := by
    rw [h3, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [kMatrix_sq N a m lam E hE y z]
    show (E x * (1 / sqrtNC N) * b N a y x) *
        ((lam / sqrtNC N) * E y * m (-(y + z)) * E (-(y + z))) = _
    calc (E x * (1 / sqrtNC N) * b N a y x) *
          ((lam / sqrtNC N) * E y * m (-(y + z)) * E (-(y + z)))
        = ((1 / sqrtNC N) * (lam / sqrtNC N)) *
            (E x * (b N a y x * E y * m (-(y + z)) * E (-(y + z)))) := by ring
      _ = ((lam / (N : ℂ)) * E x) * (b N a y x * E y * m (-(y + z)) * E (-(y + z))) := by
          rw [hkey]; ring
  -- Step 2: the pentagon at `(y, x)`, summed against `m (-(y + z)) * E (-(y + z))`.
  have hPent : E x * (∑ y, b N a y x * E y * m (-(y + z)) * E (-(y + z)))
      = pentagonConst N lam E * mESum N m E +
          (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * kCubeMoment N m E (t + z) := by
    have hpen := hE.2.1
    have hsum : (∑ y, (b N a y x * E y * E x) * (m (-(y + z)) * E (-(y + z))))
        = ∑ y, (pentagonConst N lam E +
            (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * E (y - t)) *
            (m (-(y + z)) * E (-(y + z))) :=
      Finset.sum_congr rfl (fun y _ => by rw [hpen y x])
    have hLHS : (∑ y, (b N a y x * E y * E x) * (m (-(y + z)) * E (-(y + z))))
        = E x * (∑ y, b N a y x * E y * m (-(y + z)) * E (-(y + z))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    have hsplit : (∑ y, (pentagonConst N lam E +
            (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * E (y - t)) *
            (m (-(y + z)) * E (-(y + z))))
        = (∑ y, pentagonConst N lam E * (m (-(y + z)) * E (-(y + z)))) +
          (∑ y, ((1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * E (y - t)) *
            (m (-(y + z)) * E (-(y + z)))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    have hC : (∑ y, pentagonConst N lam E * (m (-(y + z)) * E (-(y + z))))
        = pentagonConst N lam E * mESum N m E := by
      rw [← Finset.mul_sum]
      congr 1
      show (∑ y, m (-(y + z)) * E (-(y + z))) = ∑ w, m w * E w
      exact Fintype.sum_equiv (Equiv.subLeft (-z)) _ _ (fun y => by
        simp only [Equiv.subLeft_apply]
        rw [show -(y + z) = -z - y from by ring])
    have hinner : ∀ t : ZMod N,
        (∑ y, E (y - t) * m (-(y + z)) * E (-(y + z)))
          = kCubeMoment N m E (t + z) := by
      intro t
      show (∑ y, E (y - t) * m (-(y + z)) * E (-(y + z)))
          = ∑ s, E s * m (-((t + z) + s)) * E (-((t + z) + s))
      exact Fintype.sum_equiv (Equiv.subRight t) _ _ (fun y => by
        simp only [Equiv.subRight_apply]
        rw [show (t + z) + (y - t) = y + z from by ring])
    have hS : (∑ y, ((1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * E (y - t)) *
          (m (-(y + z)) * E (-(y + z))))
        = (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * kCubeMoment N m E (t + z) := by
      calc (∑ y, ((1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * E (y - t)) *
            (m (-(y + z)) * E (-(y + z))))
          = (1 / sqrtNC N) * ∑ y, (∑ t, E (x - t) * E t * m t * E (y - t)) *
              (m (-(y + z)) * E (-(y + z))) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y _ => by ring)
        _ = (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t *
              (∑ y, E (y - t) * m (-(y + z)) * E (-(y + z))) := by
            congr 1
            calc (∑ y, (∑ t, E (x - t) * E t * m t * E (y - t)) *
                  (m (-(y + z)) * E (-(y + z))))
                = ∑ y, ∑ t, (E (x - t) * E t * m t * E (y - t)) *
                    (m (-(y + z)) * E (-(y + z))) :=
                  Finset.sum_congr rfl (fun y _ => Finset.sum_mul _ _ _)
              _ = ∑ t, ∑ y, (E (x - t) * E t * m t * E (y - t)) *
                    (m (-(y + z)) * E (-(y + z))) :=
                  Finset.sum_comm
              _ = ∑ t, E (x - t) * E t * m t *
                    (∑ y, E (y - t) * m (-(y + z)) * E (-(y + z))) := by
                  refine Finset.sum_congr rfl (fun t _ => ?_)
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun y _ => by ring)
        _ = (1 / sqrtNC N) * ∑ t, E (x - t) * E t * m t * kCubeMoment N m E (t + z) := by
            congr 1
            exact Finset.sum_congr rfl (fun t _ => by rw [hinner t])
    rw [← hLHS, hsum, hsplit, hC, hS]
  rw [hexpand]
  conv_lhs => rw [mul_assoc]
  rw [hPent]

/-- The squared Hilbert–Schmidt (Frobenius) norm of a matrix. -/
def hsNormSq (M : Matrix (ZMod N) (ZMod N) ℂ) : ℝ :=
  ∑ x, ∑ y, ‖M x y‖ ^ 2

/-- The claimed (false) identity of NOTES.md §F3:
`∑ u, |E u| ^ 10 = ‖R3‖_HS ^ 2 + N + 6 * √N * E 0 + 4 * E 0 ^ 2`,
where `R3 = K^5 - λ ^ 2 * I`. -/
def claimedKIdentity (E : ZMod N → ℂ) (lam : ℂ) : Prop :=
  ∑ u, ‖E u‖ ^ 10 =
    hsNormSq N ((kMatrix N a E) ^ 5 - lam ^ 2 • (1 : Matrix (ZMod N) (ZMod N) ℂ))
      + (N : ℝ) + 6 * sqrtN N * (E 0).re + 4 * (E 0).re ^ 2

/-- Numerical error of the claimed identity for a unitary solution: 1.7
(NOTES.md §F3). Recorded as data. -/
def kIdentityErrorUnitary : ℝ := 1.7

/-- Numerical error of the claimed identity for a real solution: 2×10^6
(NOTES.md §F3). Recorded as data. -/
def kIdentityErrorReal : ℝ := 2e6

/-- The claimed `∑ |E u| ^ 10` identity is WRONG (NOTES.md §F3, corrected by
the numerics): there is a solution `E` (for `N = 7` or `N = 11`) for which
it fails, by 1.7 in the unitary case and by 2×10^6 in the real case.
The error: `‖K^5‖_HS ^ 2` is NOT `∑ |E u| ^ 10` — the singular values of
`K^5` are not `|E u| ^ 5` because `K` is not normal. The correct statement
is `‖K^5 - λ ^ 2 * I‖_HS ^ 2 = ‖R3‖_HS ^ 2`, with `‖K^5‖_HS ^ 2 =
tr ((K*)^5 K^5)` a 10-point mixed moment, not a power sum. -/
theorem k_operator_identity_false (hN : N = 7 ∨ N = 11) :
    ∃ E : ZMod N → ℂ, IsPentagonSolution N a m lam E ∧ ¬ claimedKIdentity N a E lam := by
  -- TODO (step 2): exact cyclotomic verification of an explicit
  -- counterexample (a unitary solution for `N = 7` or `N = 11`, where the
  -- numerical error is 1.7; the real error is 2×10^6). The numerical
  -- counterexample is in NOTES.md §F3 / `k_operator.py`.
  sorry

/-- `tr (K^5) = λ ^ 2 * (N + 3 * √N * E 0 + 2 * E 0 ^ 2)` (NOTES.md §F3,
verified numerically to ~1e-12). Also verified there: the singular values
of `K` are `|E u|` (error ~1e-14), and `rank (K^5 - λ ^ 2 * I) = 3` with
image in `span {1, δ, E}`. -/
theorem k_trace_fifth (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E) :
    Matrix.trace ((kMatrix N a E) ^ 5) =
      lam ^ 2 * ((N : ℂ) + 3 * sqrtNC N * E 0 + 2 * E 0 ^ 2) := by
  -- TODO (step 2): verified numerically to ~1e-12 (NOTES.md §F3); prove
  -- from the pentagon / RW Thm 6 (the explicit R3 formula).
  sorry

end ZaunerRouteANegatives

end
