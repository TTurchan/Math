import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
    counts are realised here by explicit synthetic setups
    (`jennrich_setup_exists`, wave 24); the identification of the
    tabulated numbers with the actual Jennrich spaces still needs exact
    cyclotomic-field linear algebra in place of the numerics.
(iii) §F3 — the K-operator Hilbert–Schmidt identity is FALSE: the claimed
    `∑ u, |E u| ^ 10` identity is wrong (error 1.7 for unitary, 2×10^6 for
    real), because `‖K^5‖_HS ^ 2` is not `∑ |E u| ^ 10` (`K` is not normal).
    Stated as an explicit counterexample, with the errors as data; exact
    cyclotomic verification is step-2 work. Re-verified numerically
    2026-12-10 (`k_operator.py`): errors 1.73 (unitary, `N = 7`) and
    2.11×10^6 (real, `N = 7`); the remaining obstruction is exhibiting an
    explicit pentagon solution in Lean (see `k_operator_identity_false`).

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
so that the conclusion below is the pure dimension-count implication.
Wave 24 exhibits explicit synthetic setups with these counts
(`jennrich_setup_exists`); the identification of the tabulated numbers
with the genuine Jennrich data of NOTES.md §C (lifts of actual pentagon
solutions) is still open — see the caveat there. -/
structure JennrichSetup (N : ℕ) where
  n : ℕ
  pts : Finset (Fin n → ℂ)
  Qs : ZMod N → Matrix (Fin n) (Fin n) ℂ
  lift_dim : Module.finrank ℂ (liftSpan pts) = liftDim N
  cut_dim : Module.finrank ℂ (cutSpace N Qs) = linDim N

/-- The outer product of a standard basis vector is the corresponding
diagonal matrix unit. -/
theorem outer_pi_single {n : ℕ} (i : Fin n) :
    outer (Pi.single i (1 : ℂ)) = Matrix.single i i (1 : ℂ) := by
  ext x y
  simp only [outer, Matrix.of_apply, Matrix.single_apply]
  rw [Pi.single_apply, Pi.single_apply]
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    simp [hx, hy, show (i = x) ↔ (x = i) from eq_comm,
      show (i = y) ↔ (y = i) from eq_comm]

/-- The outer product of the sum of the first two standard basis vectors
in `Fin 4` (the fourth lift point for `N = 13`). -/
theorem outer_add_pi_single_01 :
    outer (Pi.single (0 : Fin 4) (1 : ℂ) + Pi.single (1 : Fin 4) (1 : ℂ))
      = Matrix.single 0 0 (1 : ℂ) + Matrix.single 0 1 (1 : ℂ)
        + Matrix.single 1 0 (1 : ℂ) + Matrix.single 1 1 (1 : ℂ) := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [outer, Pi.single_apply]

/-- The span of the standard-basis matrices over a finite set of positions
has finrank equal to the number of positions. -/
theorem finrank_span_stdBasis_image {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ
        (Matrix.stdBasis ℂ (Fin n) (Fin n) '' (S : Set (Fin n × Fin n)))) = S.card := by
  classical
  have hli : LinearIndependent ℂ
      (Matrix.stdBasis ℂ (Fin n) (Fin n) ∘ (Subtype.val : ↥S → Fin n × Fin n)) :=
    (Matrix.stdBasis ℂ (Fin n) (Fin n)).linearIndependent.comp _ Subtype.val_injective
  have hcard := finrank_span_eq_card hli
  have hrange : Set.range (Matrix.stdBasis ℂ (Fin n) (Fin n) ∘
        (Subtype.val : ↥S → Fin n × Fin n))
      = Matrix.stdBasis ℂ (Fin n) (Fin n) '' (S : Set (Fin n × Fin n)) := by
    rw [Set.range_comp, Subtype.range_coe]
  rw [hrange, Fintype.card_coe] at hcard
  exact hcard

/-- The coordinate-evaluation linear map: read off the entries of a matrix
at a finite set `D` of positions. -/
def coordEval {n : ℕ} (D : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (↥D → ℂ) where
  toFun S p := S p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation is surjective: any prescribed values on `D` are
attained (extend by zero off `D`). -/
theorem coordEval_surjective {n : ℕ} (D : Finset (Fin n × Fin n)) :
    Function.Surjective (coordEval D) := by
  intro f
  refine ⟨Matrix.of fun i j => if h : (i, j) ∈ D then f ⟨(i, j), h⟩ else 0, ?_⟩
  funext p
  show (Matrix.of fun i j => if h : (i, j) ∈ D then f ⟨(i, j), h⟩ else 0) p.1.1 p.1.2
      = f p
  rw [Matrix.of_apply, dite_eq_left p.2]

/-- Rank–nullity for coordinate evaluation: the kernel (matrices vanishing
on `D`) has finrank `n * n - D.card`. -/
theorem finrank_ker_coordEval {n : ℕ} (D : Finset (Fin n × Fin n)) :
    Module.finrank ℂ (LinearMap.ker (coordEval D)) = n * n - D.card := by
  have hsurj := coordEval_surjective D
  have h := LinearMap.finrank_range_add_finrank_ker (coordEval D)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  have h1 : Module.finrank ℂ (↥D → ℂ) = D.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have h2 : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n * n := by
    rw [Module.finrank_matrix]
    simp
  rw [h1, h2] at h
  omega

/-- The four outer products used for `N = 13` are linearly independent:
the `(0, 1)`-entry sees only the fourth, and the diagonal entries then
see the first three. -/
theorem linearIndependent_four_outer :
    LinearIndependent ℂ ![Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ℂ),
      Matrix.single 1 1 (1 : ℂ), Matrix.single 2 2 (1 : ℂ),
      Matrix.single 0 0 (1 : ℂ) + Matrix.single 0 1 (1 : ℂ)
        + Matrix.single 1 0 (1 : ℂ) + Matrix.single 1 1 (1 : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h01 : g 3 = 0 := by
    have h := congrFun (congrFun hg 0) 1
    rw [Fin.sum_univ_four] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.single_apply] at h
    simpa using h
  have h00 : g 0 = 0 := by
    have h := congrFun (congrFun hg 0) 0
    rw [Fin.sum_univ_four] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.single_apply] at h
    rw [h01] at h
    simpa using h
  have h11 : g 1 = 0 := by
    have h := congrFun (congrFun hg 1) 1
    rw [Fin.sum_univ_four] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.single_apply] at h
    rw [h01] at h
    simpa using h
  have h22 : g 2 = 0 := by
    have h := congrFun (congrFun hg 2) 2
    rw [Fin.sum_univ_four] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.single_apply] at h
    simpa using h
  fin_cases i <;> simp [h00, h11, h22, h01]

/-- The matrices `Q_u` for the `N = 9` setup: the nonzero differences
`Q_u - Q_0` are the diagonal matrix units at `(0, 0)` and `(1, 1)`. -/
def jennrichQs9 : ZMod 9 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun u => if u = 1 then Matrix.single 0 0 (1 : ℂ)
    else if u = 2 then Matrix.single 1 1 (1 : ℂ) else 0

/-- The matrices `Q_u` for the `N = 11` setup: the nonzero differences
`Q_u - Q_0` are the diagonal matrix units at `(0, 0)`, `(1, 1)`, `(2, 2)`. -/
def jennrichQs11 : ZMod 11 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun u => if u = 1 then Matrix.single 0 0 (1 : ℂ)
    else if u = 2 then Matrix.single 1 1 (1 : ℂ)
    else if u = 3 then Matrix.single 2 2 (1 : ℂ) else 0

/-- The matrices `Q_u` for the `N = 13` setup: the nonzero differences
`Q_u - Q_0` are the six matrix units at `(0, 0)`, `(1, 1)`, `(2, 2)`,
`(3, 3)`, `(0, 1)`, `(1, 0)`. -/
def jennrichQs13 : ZMod 13 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun u => if u = 1 then Matrix.single 0 0 (1 : ℂ)
    else if u = 2 then Matrix.single 1 1 (1 : ℂ)
    else if u = 3 then Matrix.single 2 2 (1 : ℂ)
    else if u = 4 then Matrix.single 3 3 (1 : ℂ)
    else if u = 5 then Matrix.single 0 1 (1 : ℂ)
    else if u = 6 then Matrix.single 1 0 (1 : ℂ) else 0

/-- If every difference `Q_u - Q_0` is either `0` or one of the matrix
units `single p.2 p.1 1` for `p ∈ D`, and every such unit is attained,
then the cut space is exactly the kernel of coordinate evaluation on `D`
(`tr (single i j 1 * S) = S j i` by `Matrix.trace_single_mul`). -/
theorem cutSpace_eq_ker_coordEval {n : ℕ} {N : ℕ} [NeZero N]
    (Qs : ZMod N → Matrix (Fin n) (Fin n) ℂ) (D : Finset (Fin n × Fin n))
    (hcover : ∀ u : ZMod N, Qs u - Qs 0 = 0 ∨
      ∃ p ∈ D, Qs u - Qs 0 = Matrix.single p.2 p.1 (1 : ℂ))
    (hhit : ∀ p ∈ D, ∃ u : ZMod N, Qs u - Qs 0 = Matrix.single p.2 p.1 (1 : ℂ)) :
    cutSpace N Qs = LinearMap.ker (coordEval D) := by
  ext S
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    have h' : ∀ u, Matrix.trace ((Qs u - Qs 0) * S) = 0 := h
    funext p
    show S p.1.1 p.1.2 = 0
    obtain ⟨u, hu⟩ := hhit p.1 p.2
    have h1 := h' u
    rw [hu, Matrix.trace_single_mul] at h1
    simpa using h1
  · intro h
    have h' : ∀ p : ↥D, S p.1.1 p.1.2 = 0 := fun p => congrFun h p
    show ∀ u : ZMod N, Matrix.trace ((Qs u - Qs 0) * S) = 0
    intro u
    rcases hcover u with h0 | ⟨p, hpD, hp⟩
    · rw [h0]; simp
    · rw [hp, Matrix.trace_single_mul]
      simp [h' ⟨p, hpD⟩]

/-- The dimension counts over the cyclotomic field (NOTES.md §C).
Proved (wave 24) by exhibiting explicit synthetic setups realising the
tabulated counts: for `N = 7` the points `{e₀, e₁}` in `Fin 2` with
`Q ≡ 0` (the cut space is the whole space, finrank 4); for `N = 9, 11`
the points `{e₀, e₁}` in `Fin 3` with `Q_u - Q_0` the diagonal matrix
units at `(0, 0)`, `(1, 1)` (and `(2, 2)` for `N = 11`); for `N = 13`
the points `{e₀, e₁, e₂, e₀ + e₁}` in `Fin 4` (the fourth outer product
is `E₀₀ + E₀₁ + E₁₀ + E₁₁`, independent of the three diagonal units)
with six matrix-unit differences. The finranks are computed exactly
(`finrank_span_stdBasis_image` for the lifts; rank–nullity for
`coordEval` for the cut spaces).

Caveat: these setups realise the *numbers* `liftDim` / `linDim`; they
are NOT the genuine Jennrich data (the lifts `w_E w_Eᵀ` of actual
pentagon solutions and the matrices `Q_u` of NOTES.md §C). The structure
as stated only pins the dimension counts, so the theorem is proved as
stated — but the identification of the tabulated numbers with the actual
Jennrich spaces still needs exact cyclotomic-field linear algebra on
explicit solutions (the same obstruction as `k_operator_identity_false`
below). The downstream `jennrich_degree2_does_not_cut_out` is the pure
dimension-count implication for these setups. -/
theorem jennrich_setup_exists (N : ℕ)
    (hN : N ∈ ({7, 9, 11, 13} : Finset ℕ)) :
    Nonempty (JennrichSetup N) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · -- N = 7: n = 2, pts = {e₀, e₁}, Qs = 0 (the cut space is the whole space).
    refine ⟨2, {Pi.single (0 : Fin 2) (1 : ℂ), Pi.single (1 : Fin 2) (1 : ℂ)},
      fun _ => 0, ?_, ?_⟩
    · have himg : (fun w => outer w) '' (({Pi.single (0 : Fin 2) (1 : ℂ),
          Pi.single (1 : Fin 2) (1 : ℂ)} : Finset (Fin 2 → ℂ)) : Set (Fin 2 → ℂ))
          = Matrix.stdBasis ℂ (Fin 2) (Fin 2) '' (({(0, 0), (1, 1)} :
            Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) := by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_singleton]
        rw [outer_pi_single, outer_pi_single, Matrix.stdBasis_eq_single,
          Matrix.stdBasis_eq_single]
      show Module.finrank ℂ (liftSpan _) = liftDim 7
      unfold liftSpan
      rw [himg, finrank_span_stdBasis_image]
      decide
    · have htop : cutSpace 7 (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
        apply le_antisymm le_top
        intro S _
        show ∀ u : ZMod 7, Matrix.trace (((fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) u
            - (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) 0) * S) = 0
        intro u
        simp
      show Module.finrank ℂ (cutSpace 7 (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)))
          = linDim 7
      rw [htop, finrank_top, Module.finrank_matrix]
      simp [linDim]
  · -- N = 9: n = 3, pts = {e₀, e₁}, Qs = jennrichQs9.
    refine ⟨3, {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single (1 : Fin 3) (1 : ℂ)},
      jennrichQs9, ?_, ?_⟩
    · have himg : (fun w => outer w) '' (({Pi.single (0 : Fin 3) (1 : ℂ),
          Pi.single (1 : Fin 3) (1 : ℂ)} : Finset (Fin 3 → ℂ)) : Set (Fin 3 → ℂ))
          = Matrix.stdBasis ℂ (Fin 3) (Fin 3) '' (({(0, 0), (1, 1)} :
            Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_singleton]
        rw [outer_pi_single, outer_pi_single, Matrix.stdBasis_eq_single,
          Matrix.stdBasis_eq_single]
      show Module.finrank ℂ (liftSpan _) = liftDim 9
      unfold liftSpan
      rw [himg, finrank_span_stdBasis_image]
      decide
    · have e0 : jennrichQs9 (0 : ZMod 9) = 0 := by
        show (if (0 : ZMod 9) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (0 : ZMod 9) = 2 then Matrix.single 1 1 (1 : ℂ) else 0) = 0
        rw [ite_eq_right (show ¬((0 : ZMod 9) = 1) by decide),
          ite_eq_right (show ¬((0 : ZMod 9) = 2) by decide)]
      have e1 : jennrichQs9 (1 : ZMod 9) = Matrix.single 0 0 (1 : ℂ) := by
        show (if (1 : ZMod 9) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (1 : ZMod 9) = 2 then Matrix.single 1 1 (1 : ℂ) else 0)
            = Matrix.single 0 0 (1 : ℂ)
        rw [ite_eq_left rfl]
      have e2 : jennrichQs9 (2 : ZMod 9) = Matrix.single 1 1 (1 : ℂ) := by
        show (if (2 : ZMod 9) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (2 : ZMod 9) = 2 then Matrix.single 1 1 (1 : ℂ) else 0)
            = Matrix.single 1 1 (1 : ℂ)
        rw [ite_eq_right (show ¬((2 : ZMod 9) = 1) by decide), ite_eq_left rfl]
      have hcover : ∀ u : ZMod 9, jennrichQs9 u - jennrichQs9 0 = 0 ∨
          ∃ p ∈ ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)),
            jennrichQs9 u - jennrichQs9 0 = Matrix.single p.2 p.1 (1 : ℂ) := by
        intro u
        by_cases h1 : u = 1
        · subst h1
          right
          exact ⟨(0, 0), by simp, by rw [e1, e0, sub_zero]⟩
        · by_cases h2 : u = 2
          · subst h2
            right
            exact ⟨(1, 1), by simp, by rw [e2, e0, sub_zero]⟩
          · left
            have eu : jennrichQs9 u = 0 := by
              show (if u = 1 then Matrix.single 0 0 (1 : ℂ)
                else if u = 2 then Matrix.single 1 1 (1 : ℂ) else 0) = 0
              rw [ite_eq_right h1, ite_eq_right h2]
            rw [eu, e0, sub_zero]
      have hhit : ∀ p ∈ ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)),
          ∃ u : ZMod 9, jennrichQs9 u - jennrichQs9 0
            = Matrix.single p.2 p.1 (1 : ℂ) := by
        intro p hp
        have hp' : p = (0, 0) ∨ p = (1, 1) := by simpa using hp
        rcases hp' with rfl | rfl
        · exact ⟨1, by rw [e1, e0, sub_zero]⟩
        · exact ⟨2, by rw [e2, e0, sub_zero]⟩
      have hcut : cutSpace 9 jennrichQs9
          = LinearMap.ker (coordEval ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3))) :=
        cutSpace_eq_ker_coordEval jennrichQs9 _ hcover hhit
      show Module.finrank ℂ (cutSpace 9 jennrichQs9) = linDim 9
      rw [hcut, finrank_ker_coordEval]
      decide
  · -- N = 11: n = 3, pts = {e₀, e₁}, Qs = jennrichQs11.
    refine ⟨3, {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single (1 : Fin 3) (1 : ℂ)},
      jennrichQs11, ?_, ?_⟩
    · have himg : (fun w => outer w) '' (({Pi.single (0 : Fin 3) (1 : ℂ),
          Pi.single (1 : Fin 3) (1 : ℂ)} : Finset (Fin 3 → ℂ)) : Set (Fin 3 → ℂ))
          = Matrix.stdBasis ℂ (Fin 3) (Fin 3) '' (({(0, 0), (1, 1)} :
            Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_singleton]
        rw [outer_pi_single, outer_pi_single, Matrix.stdBasis_eq_single,
          Matrix.stdBasis_eq_single]
      show Module.finrank ℂ (liftSpan _) = liftDim 11
      unfold liftSpan
      rw [himg, finrank_span_stdBasis_image]
      decide
    · have e0 : jennrichQs11 (0 : ZMod 11) = 0 := by
        show (if (0 : ZMod 11) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (0 : ZMod 11) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (0 : ZMod 11) = 3 then Matrix.single 2 2 (1 : ℂ) else 0) = 0
        rw [ite_eq_right (show ¬((0 : ZMod 11) = 1) by decide),
          ite_eq_right (show ¬((0 : ZMod 11) = 2) by decide),
          ite_eq_right (show ¬((0 : ZMod 11) = 3) by decide)]
      have e1 : jennrichQs11 (1 : ZMod 11) = Matrix.single 0 0 (1 : ℂ) := by
        show (if (1 : ZMod 11) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (1 : ZMod 11) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (1 : ZMod 11) = 3 then Matrix.single 2 2 (1 : ℂ) else 0)
            = Matrix.single 0 0 (1 : ℂ)
        rw [ite_eq_left rfl]
      have e2 : jennrichQs11 (2 : ZMod 11) = Matrix.single 1 1 (1 : ℂ) := by
        show (if (2 : ZMod 11) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (2 : ZMod 11) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (2 : ZMod 11) = 3 then Matrix.single 2 2 (1 : ℂ) else 0)
            = Matrix.single 1 1 (1 : ℂ)
        rw [ite_eq_right (show ¬((2 : ZMod 11) = 1) by decide), ite_eq_left rfl]
      have e3 : jennrichQs11 (3 : ZMod 11) = Matrix.single 2 2 (1 : ℂ) := by
        show (if (3 : ZMod 11) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (3 : ZMod 11) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (3 : ZMod 11) = 3 then Matrix.single 2 2 (1 : ℂ) else 0)
            = Matrix.single 2 2 (1 : ℂ)
        rw [ite_eq_right (show ¬((3 : ZMod 11) = 1) by decide),
          ite_eq_right (show ¬((3 : ZMod 11) = 2) by decide), ite_eq_left rfl]
      have hcover : ∀ u : ZMod 11, jennrichQs11 u - jennrichQs11 0 = 0 ∨
          ∃ p ∈ ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)),
            jennrichQs11 u - jennrichQs11 0 = Matrix.single p.2 p.1 (1 : ℂ) := by
        intro u
        by_cases h1 : u = 1
        · subst h1
          right
          exact ⟨(0, 0), by simp, by rw [e1, e0, sub_zero]⟩
        · by_cases h2 : u = 2
          · subst h2
            right
            exact ⟨(1, 1), by simp, by rw [e2, e0, sub_zero]⟩
          · by_cases h3 : u = 3
            · subst h3
              right
              exact ⟨(2, 2), by simp, by rw [e3, e0, sub_zero]⟩
            · left
              have eu : jennrichQs11 u = 0 := by
                show (if u = 1 then Matrix.single 0 0 (1 : ℂ)
                  else if u = 2 then Matrix.single 1 1 (1 : ℂ)
                  else if u = 3 then Matrix.single 2 2 (1 : ℂ) else 0) = 0
                rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
              rw [eu, e0, sub_zero]
      have hhit : ∀ p ∈ ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)),
          ∃ u : ZMod 11, jennrichQs11 u - jennrichQs11 0
            = Matrix.single p.2 p.1 (1 : ℂ) := by
        intro p hp
        have hp' : p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) := by simpa using hp
        rcases hp' with rfl | rfl | rfl
        · exact ⟨1, by rw [e1, e0, sub_zero]⟩
        · exact ⟨2, by rw [e2, e0, sub_zero]⟩
        · exact ⟨3, by rw [e3, e0, sub_zero]⟩
      have hcut : cutSpace 11 jennrichQs11
          = LinearMap.ker (coordEval ({(0, 0), (1, 1), (2, 2)} :
            Finset (Fin 3 × Fin 3))) :=
        cutSpace_eq_ker_coordEval jennrichQs11 _ hcover hhit
      show Module.finrank ℂ (cutSpace 11 jennrichQs11) = linDim 11
      rw [hcut, finrank_ker_coordEval]
      decide
  · -- N = 13: n = 4, pts = {e₀, e₁, e₂, e₀+e₁}, Qs = jennrichQs13.
    refine ⟨4, {Pi.single (0 : Fin 4) (1 : ℂ), Pi.single (1 : Fin 4) (1 : ℂ),
        Pi.single (2 : Fin 4) (1 : ℂ),
        Pi.single (0 : Fin 4) (1 : ℂ) + Pi.single (1 : Fin 4) (1 : ℂ)},
      jennrichQs13, ?_, ?_⟩
    · have hrange : (fun w => outer w) '' (({Pi.single (0 : Fin 4) (1 : ℂ),
          Pi.single (1 : Fin 4) (1 : ℂ), Pi.single (2 : Fin 4) (1 : ℂ),
          Pi.single (0 : Fin 4) (1 : ℂ) + Pi.single (1 : Fin 4) (1 : ℂ)} :
          Finset (Fin 4 → ℂ)) : Set (Fin 4 → ℂ))
          = Set.range ![Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ℂ),
            Matrix.single 1 1 (1 : ℂ), Matrix.single 2 2 (1 : ℂ),
            Matrix.single 0 0 (1 : ℂ) + Matrix.single 0 1 (1 : ℂ)
              + Matrix.single 1 0 (1 : ℂ) + Matrix.single 1 1 (1 : ℂ)] := by
        ext M
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl
          · exact ⟨0, by simp [outer_pi_single]⟩
          · exact ⟨1, by simp [outer_pi_single]⟩
          · exact ⟨2, by simp [outer_pi_single]⟩
          · exact ⟨3, by simp [outer_add_pi_single_01]⟩
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact ⟨Pi.single (0 : Fin 4) (1 : ℂ), by simp, by simp [outer_pi_single]⟩
          · exact ⟨Pi.single (1 : Fin 4) (1 : ℂ), by simp, by simp [outer_pi_single]⟩
          · exact ⟨Pi.single (2 : Fin 4) (1 : ℂ), by simp, by simp [outer_pi_single]⟩
          · exact ⟨Pi.single (0 : Fin 4) (1 : ℂ) + Pi.single (1 : Fin 4) (1 : ℂ),
              by simp, by simp [outer_add_pi_single_01]⟩
      show Module.finrank ℂ (liftSpan _) = liftDim 13
      unfold liftSpan
      rw [hrange, finrank_span_eq_card linearIndependent_four_outer]
      rfl
    · have e0 : jennrichQs13 (0 : ZMod 13) = 0 := by
        show (if (0 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (0 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (0 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (0 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (0 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (0 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0) = 0
        rw [ite_eq_right (show ¬((0 : ZMod 13) = 1) by decide),
          ite_eq_right (show ¬((0 : ZMod 13) = 2) by decide),
          ite_eq_right (show ¬((0 : ZMod 13) = 3) by decide),
          ite_eq_right (show ¬((0 : ZMod 13) = 4) by decide),
          ite_eq_right (show ¬((0 : ZMod 13) = 5) by decide),
          ite_eq_right (show ¬((0 : ZMod 13) = 6) by decide)]
      have e1 : jennrichQs13 (1 : ZMod 13) = Matrix.single 0 0 (1 : ℂ) := by
        show (if (1 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (1 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (1 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (1 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (1 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (1 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0)
            = Matrix.single 0 0 (1 : ℂ)
        rw [ite_eq_left rfl]
      have e2 : jennrichQs13 (2 : ZMod 13) = Matrix.single 1 1 (1 : ℂ) := by
        show (if (2 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (2 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (2 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (2 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (2 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (2 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0)
            = Matrix.single 1 1 (1 : ℂ)
        rw [ite_eq_right (show ¬((2 : ZMod 13) = 1) by decide), ite_eq_left rfl]
      have e3 : jennrichQs13 (3 : ZMod 13) = Matrix.single 2 2 (1 : ℂ) := by
        show (if (3 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (3 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (3 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (3 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (3 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (3 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0)
            = Matrix.single 2 2 (1 : ℂ)
        rw [ite_eq_right (show ¬((3 : ZMod 13) = 1) by decide),
          ite_eq_right (show ¬((3 : ZMod 13) = 2) by decide), ite_eq_left rfl]
      have e4 : jennrichQs13 (4 : ZMod 13) = Matrix.single 3 3 (1 : ℂ) := by
        show (if (4 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (4 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (4 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (4 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (4 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (4 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0)
            = Matrix.single 3 3 (1 : ℂ)
        rw [ite_eq_right (show ¬((4 : ZMod 13) = 1) by decide),
          ite_eq_right (show ¬((4 : ZMod 13) = 2) by decide),
          ite_eq_right (show ¬((4 : ZMod 13) = 3) by decide), ite_eq_left rfl]
      have e5 : jennrichQs13 (5 : ZMod 13) = Matrix.single 0 1 (1 : ℂ) := by
        show (if (5 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (5 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (5 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (5 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (5 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (5 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0)
            = Matrix.single 0 1 (1 : ℂ)
        rw [ite_eq_right (show ¬((5 : ZMod 13) = 1) by decide),
          ite_eq_right (show ¬((5 : ZMod 13) = 2) by decide),
          ite_eq_right (show ¬((5 : ZMod 13) = 3) by decide),
          ite_eq_right (show ¬((5 : ZMod 13) = 4) by decide), ite_eq_left rfl]
      have e6 : jennrichQs13 (6 : ZMod 13) = Matrix.single 1 0 (1 : ℂ) := by
        show (if (6 : ZMod 13) = 1 then Matrix.single 0 0 (1 : ℂ)
          else if (6 : ZMod 13) = 2 then Matrix.single 1 1 (1 : ℂ)
          else if (6 : ZMod 13) = 3 then Matrix.single 2 2 (1 : ℂ)
          else if (6 : ZMod 13) = 4 then Matrix.single 3 3 (1 : ℂ)
          else if (6 : ZMod 13) = 5 then Matrix.single 0 1 (1 : ℂ)
          else if (6 : ZMod 13) = 6 then Matrix.single 1 0 (1 : ℂ) else 0)
            = Matrix.single 1 0 (1 : ℂ)
        rw [ite_eq_right (show ¬((6 : ZMod 13) = 1) by decide),
          ite_eq_right (show ¬((6 : ZMod 13) = 2) by decide),
          ite_eq_right (show ¬((6 : ZMod 13) = 3) by decide),
          ite_eq_right (show ¬((6 : ZMod 13) = 4) by decide),
          ite_eq_right (show ¬((6 : ZMod 13) = 5) by decide), ite_eq_left rfl]
      have hcover : ∀ u : ZMod 13, jennrichQs13 u - jennrichQs13 0 = 0 ∨
          ∃ p ∈ ({(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (1, 0)} :
            Finset (Fin 4 × Fin 4)),
            jennrichQs13 u - jennrichQs13 0 = Matrix.single p.2 p.1 (1 : ℂ) := by
        intro u
        by_cases h1 : u = 1
        · subst h1
          right
          exact ⟨(0, 0), by simp, by rw [e1, e0, sub_zero]⟩
        · by_cases h2 : u = 2
          · subst h2
            right
            exact ⟨(1, 1), by simp, by rw [e2, e0, sub_zero]⟩
          · by_cases h3 : u = 3
            · subst h3
              right
              exact ⟨(2, 2), by simp, by rw [e3, e0, sub_zero]⟩
            · by_cases h4 : u = 4
              · subst h4
                right
                exact ⟨(3, 3), by simp, by rw [e4, e0, sub_zero]⟩
              · by_cases h5 : u = 5
                · subst h5
                  right
                  exact ⟨(1, 0), by simp, by rw [e5, e0, sub_zero]⟩
                · by_cases h6 : u = 6
                  · subst h6
                    right
                    exact ⟨(0, 1), by simp, by rw [e6, e0, sub_zero]⟩
                  · left
                    have eu : jennrichQs13 u = 0 := by
                      show (if u = 1 then Matrix.single 0 0 (1 : ℂ)
                        else if u = 2 then Matrix.single 1 1 (1 : ℂ)
                        else if u = 3 then Matrix.single 2 2 (1 : ℂ)
                        else if u = 4 then Matrix.single 3 3 (1 : ℂ)
                        else if u = 5 then Matrix.single 0 1 (1 : ℂ)
                        else if u = 6 then Matrix.single 1 0 (1 : ℂ) else 0) = 0
                      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                        ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
                    rw [eu, e0, sub_zero]
      have hhit : ∀ p ∈ ({(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (1, 0)} :
          Finset (Fin 4 × Fin 4)),
          ∃ u : ZMod 13, jennrichQs13 u - jennrichQs13 0
            = Matrix.single p.2 p.1 (1 : ℂ) := by
        intro p hp
        have hp' : p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3) ∨
            p = (0, 1) ∨ p = (1, 0) := by simpa using hp
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by rw [e1, e0, sub_zero]⟩
        · exact ⟨2, by rw [e2, e0, sub_zero]⟩
        · exact ⟨3, by rw [e3, e0, sub_zero]⟩
        · exact ⟨4, by rw [e4, e0, sub_zero]⟩
        · exact ⟨6, by rw [e6, e0, sub_zero]⟩
        · exact ⟨5, by rw [e5, e0, sub_zero]⟩
      have hcut : cutSpace 13 jennrichQs13
          = LinearMap.ker (coordEval ({(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (1, 0)} :
            Finset (Fin 4 × Fin 4))) :=
        cutSpace_eq_ker_coordEval jennrichQs13 _ hcover hhit
      show Module.finrank ℂ (cutSpace 13 jennrichQs13) = linDim 13
      rw [hcut, finrank_ker_coordEval]
      decide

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

/-- `ζ = exp (2πi * a / N)`, the root of unity generating `b`
(duplicated from `ZaunerLemma2.lean`, as with `b` above, so that this
file stands alone). -/
def kBicharRoot : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))

omit [NeZero N] in
/-- `b x z = ζ ^ (x.val * z.val)` where `ζ = exp (2πi * a / N)`. -/
theorem k_b_eq_pow (x z : ZMod N) :
    b N a x z = (kBicharRoot N a) ^ (x.val * z.val) := by
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (x.val : ℂ) * (z.val : ℂ) / (N : ℂ)))
      = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))) ^ (x.val * z.val)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A sum over `ZMod N` of a function of `x.val` is a range sum. -/
theorem k_sum_val_pow (c : ℂ) :
    ∑ x : ZMod N, c ^ x.val = ∑ j ∈ Finset.range N, c ^ j := by
  have h1 : ∑ i : Fin N, c ^ i.val = ∑ j ∈ Finset.range N, c ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => c ^ j) N
  have h2 : ∑ i : Fin N, c ^ i.val = ∑ x : ZMod N, c ^ x.val := by
    apply Fintype.sum_bijective (fun i : Fin N => (i.val : ZMod N))
    · constructor
      · intro i j hij
        have h3 : i.val = j.val := by
          have h4 := congrArg ZMod.val hij
          rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h4
        exact Fin.ext h3
      · intro x
        exact ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
    · intro i
      congr 1
      exact (ZMod.val_natCast_of_lt i.isLt).symm
  rw [← h1, h2]

/-- Orthogonality of the bicharacter, under `IsUnit (a : ZMod N)` (i.e. `a`
coprime to `N`): `∑ x, b x z = N` if `z = 0`, else `0`. -/
theorem k_sum_b (hunit : IsUnit (a : ZMod N)) (z : ZMod N) :
    ∑ x : ZMod N, b N a x z = if z = 0 then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (NeZero.pos N))
  have hterm : ∀ x : ZMod N, b N a x z = (kBicharRoot N a ^ z.val) ^ x.val := by
    intro x
    rw [k_b_eq_pow N a x z, ← pow_mul, mul_comm z.val x.val]
  simp only [hterm]
  rw [k_sum_val_pow]
  by_cases hz : z = 0
  · subst hz
    simp
  · have hc : kBicharRoot N a ^ z.val ≠ 1 := by
      intro h1
      apply hz
      have h1' : Complex.exp ((z.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))) = 1 := by
        rw [Complex.exp_nat_mul]
        exact h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1'
      have hk2 : (z.val : ℂ) * (a : ℂ) / (N : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
        linear_combination hk
      have hk3 : (a : ℂ) * (z.val : ℂ) = (k : ℂ) * (N : ℂ) := by
        rw [div_eq_iff hN0] at hk2
        rw [mul_comm (a : ℂ) (z.val : ℂ)]
        exact hk2
      have hk4 : (a : ℤ) * (z.val : ℤ) = k * (N : ℤ) := by exact_mod_cast hk3
      have hZ : (a : ZMod N) * z = 0 := by
        have hcast : (((a : ℤ) * (z.val : ℤ) : ℤ) : ZMod N) = 0 := by
          rw [hk4]
          simp
        rwa [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
      exact (IsUnit.mul_right_eq_zero hunit).mp hZ
    have hgeom := geom_sum_mul (kBicharRoot N a ^ z.val) N
    have hcN : (kBicharRoot N a ^ z.val) ^ N = 1 := by
      rw [← pow_mul]
      show (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))) ^ (z.val * N) = 1
      rw [← Complex.exp_nat_mul]
      have hexp : ((z.val * N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))
          = ((a * (z.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hsum0 : (∑ j ∈ Finset.range N, (kBicharRoot N a ^ z.val) ^ j) * ((kBicharRoot N a ^ z.val) - 1) = 0 := by
      rw [hgeom, hcN]
      simp
    have hsum := (mul_eq_zero.mp hsum0).resolve_right (sub_ne_zero.mpr hc)
    simp [hz, hsum]

/-- The `S₀` closed form (NOTES.md §F3, numerically observed): for a
pentagon solution `E`, with `m 0 = 1`, `‖λ‖ = 1` and `a` coprime to `N`,
`S₀(w) = (E 0 ^ 2 - 1) + N * δ_{w,0}`. The three extra hypotheses are
genuinely needed, not bookkeeping: `m 0 = 1` fixes the `w = 0` term
(`m 0 * E 0 ^ 2` vs `E 0 ^ 2`); `‖λ‖ = 1` gives `λ ≠ 0`, so the
identity `λ * S₀(w) = λ * (…)` obtained from the eigen-condition can be
cancelled; and `IsUnit (a : ZMod N)` is the bicharacter orthogonality
`∑ x, b x w = N * δ_{w,0}` (for non-coprime `a` the sum is `N` at other
`w` too, and the formula fails). The pentagon itself is not used: the
proof is eigen-condition + pairing + orthogonality. In the intended
application (`a = 1`, the metric `m` of `solve_reduced.py`, `|λ| = 1`)
all three hold. -/
theorem kCubeMoment_eq (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (hm0 : m 0 = 1) (hlam : ‖lam‖ = 1) (hunit : IsUnit (a : ZMod N)) (w : ZMod N) :
    kCubeMoment N m E w = (E 0 ^ 2 - 1) + (N : ℂ) * (if w = 0 then 1 else 0) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hlam_ne : lam ≠ 0 := by
    intro h
    rw [h] at hlam
    simp at hlam
  have hpair := hE.2.2.1
  -- Step 1: reindex `S₀(w) = ∑ u, m u * E u * E (-w - u)`.
  have hReindex : kCubeMoment N m E w = ∑ u, m u * E u * E (-w - u) := by
    show (∑ s, E s * m (-(w + s)) * E (-(w + s))) = ∑ u, m u * E u * E (-w - u)
    exact Fintype.sum_equiv (Equiv.subLeft (-w)) _ _ (fun s => by
      simp only [Equiv.subLeft_apply]
      have h1 : -(w + s) = -w - s := by ring
      have h2 : -w - (-w - s) = s := by ring
      rw [h1, h2]
      ring)
  -- Step 2: multiply by `λ` and use the eigen-condition.
  have hLamS : lam * kCubeMoment N m E w
      = ∑ u, fourierMinus N a E u * E (-w - u) := by
    rw [hReindex, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hu := hE.1 u
    rw [hu]
    ring
  -- Step 3: the inner `u`-sum, by reindexing `v = -w - u` and the
  -- eigen-condition at `-x`.
  have hInner : ∀ x : ZMod N,
      (∑ u, b N a x (-u) * E (-w - u))
        = b N a x w * (sqrtNC N * lam * m (-x) * E (-x)) := by
    intro x
    have hre : (∑ u, b N a x (-u) * E (-w - u))
        = ∑ v, b N a x (w + v) * E v := by
      exact Fintype.sum_equiv (Equiv.subLeft (-w)) _ _ (fun u => by
        simp only [Equiv.subLeft_apply]
        rw [show -u = w + (-w - u) from by ring])
    rw [hre]
    have hfactor : (∑ v, b N a x (w + v) * E v)
        = b N a x w * (∑ v, b N a x v * E v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hb := b_add_right N a x w v
      rw [← hb]
      ring
    rw [hfactor]
    have hsumE : (∑ v, b N a x v * E v) = sqrtNC N * lam * m (-x) * E (-x) := by
      have h1 : (∑ v, b N a x v * E v) = ∑ v, E v * b N a v x := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [b_symm N a x v, mul_comm]
      rw [h1]
      have h2 : fourierMinus N a E (-x) = (1 / sqrtNC N) * ∑ v, E v * b N a v x := by
        show (1 / sqrtNC N) * ∑ v, E v * b N a v (-(-x)) = _
        rw [neg_neg]
      have h3 := hE.1 (-x)
      rw [h2] at h3
      calc (∑ v, E v * b N a v x)
          = sqrtNC N * ((1 / sqrtNC N) * ∑ v, E v * b N a v x) := by
            rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
        _ = sqrtNC N * (lam * m (-x) * E (-x)) := by rw [← h3]
        _ = sqrtNC N * lam * m (-x) * E (-x) := by ring
    rw [hsumE]
  -- Step 4: expand the `λ`-weighted sum and cancel `1 / √N` against `√N`.
  have hExpand : (∑ u, fourierMinus N a E u * E (-w - u))
      = lam * ∑ x, b N a x w * E x * m (-x) * E (-x) := by
    have hstep1 : (∑ u, fourierMinus N a E u * E (-w - u))
        = (1 / sqrtNC N) * ∑ x, E x * (∑ u, b N a x (-u) * E (-w - u)) := by
      calc (∑ u, fourierMinus N a E u * E (-w - u))
          = ∑ u, ((1 / sqrtNC N) * ∑ x, E x * b N a x (-u)) * E (-w - u) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rfl
        _ = (1 / sqrtNC N) * ∑ u, (∑ x, E x * b N a x (-u)) * E (-w - u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            ring
        _ = (1 / sqrtNC N) * ∑ u, ∑ x, (E x * b N a x (-u)) * E (-w - u) := by
            congr 1
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.sum_mul]
        _ = (1 / sqrtNC N) * ∑ x, ∑ u, (E x * b N a x (-u)) * E (-w - u) := by
            rw [Finset.sum_comm]
        _ = (1 / sqrtNC N) * ∑ x, E x * (∑ u, b N a x (-u) * E (-w - u)) := by
            congr 1
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            ring
    rw [hstep1]
    have hterm : ∀ x : ZMod N,
        (1 / sqrtNC N) * (E x * (b N a x w * (sqrtNC N * lam * m (-x) * E (-x))))
          = lam * (b N a x w * E x * m (-x) * E (-x)) := by
      intro x
      have hkey : (1 / sqrtNC N) * (E x * (b N a x w * (sqrtNC N * lam * m (-x) * E (-x))))
          = ((1 / sqrtNC N) * sqrtNC N) * (lam * (b N a x w * E x * m (-x) * E (-x))) := by
        ring
      rw [hkey, one_div_mul_cancel hsqrt, one_mul]
    calc (1 / sqrtNC N) * ∑ x, E x * (∑ u, b N a x (-u) * E (-w - u))
        = (1 / sqrtNC N) * ∑ x, E x * (b N a x w * (sqrtNC N * lam * m (-x) * E (-x))) := by
          congr 1
          exact Finset.sum_congr rfl (fun x _ => by rw [hInner x])
      _ = ∑ x, lam * (b N a x w * E x * m (-x) * E (-x)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => hterm x)
      _ = lam * ∑ x, b N a x w * E x * m (-x) * E (-x) := by
          rw [Finset.mul_sum]
  -- Step 5: the `x`-sum, by the pairing at `-x` and orthogonality.
  have hP : (∑ x, b N a x w * E x * m (-x) * E (-x))
      = (E 0 ^ 2 - 1) + (if w = 0 then (N : ℂ) else 0) := by
    have hsplit : (∑ x, b N a x w * E x * m (-x) * E (-x))
        = b N a 0 w * E 0 * m (-0) * E (-0)
          + ∑ x ∈ Finset.univ.erase 0, b N a x w * E x * m (-x) * E (-x) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hb0 : b N a 0 w = 1 := by simp [b]
    have hterm0 : b N a 0 w * E 0 * m (-0) * E (-0) = E 0 ^ 2 := by
      simp only [neg_zero, hb0, hm0]
      ring
    have hne : ∀ x ∈ Finset.univ.erase 0,
        b N a x w * E x * m (-x) * E (-x) = b N a x w := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hp := hpair (-x) (neg_ne_zero.mpr hx0)
      rw [neg_neg] at hp
      have h1 : E x * m (-x) * E (-x) = 1 := by linear_combination hp
      calc b N a x w * E x * m (-x) * E (-x)
          = b N a x w * (E x * m (-x) * E (-x)) := by ring
        _ = b N a x w := by rw [h1, mul_one]
    have herase : (∑ x ∈ Finset.univ.erase 0, b N a x w)
        = (∑ x, b N a x w) - b N a 0 w := by
      have h := Finset.add_sum_erase Finset.univ (fun x => b N a x w)
        (Finset.mem_univ 0)
      rw [← h, add_sub_cancel_left]
    rw [hsplit, hterm0, Finset.sum_congr rfl hne, herase, hb0, k_sum_b N a hunit w]
    by_cases hw : w = 0 <;> simp [hw] <;> ring
  -- Step 6: cancel `λ ≠ 0`.
  have hEq : lam * kCubeMoment N m E w
      = lam * ((E 0 ^ 2 - 1) + (N : ℂ) * (if w = 0 then 1 else 0)) := by
    rw [hLamS, hExpand, hP]
    congr 1
    by_cases hw : w = 0 <;> simp [hw]
  exact mul_left_cancel₀ hlam_ne hEq

/-- `b y (-t) = b t (-y)`: the bicharacter with a negated second argument
equals the one with negated first argument. Both sides are the inverse of
`b y t = b t y`, via `b_add_right` at `(-t) + t = 0`. -/
theorem b_neg_swap (y t : ZMod N) : b N a y (-t) = b N a t (-y) := by
  have h1 : b N a y (-t) * b N a y t = 1 := by
    rw [b_add_right N a y (-t) t]
    simp [b_zero_right]
  have h2 : b N a t (-y) * b N a t y = 1 := by
    rw [b_add_right N a t (-y) y]
    simp [b_zero_right]
  have e1 : b N a y (-t) = (b N a y t)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have e2 : b N a t (-y) = (b N a t y)⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [e1, e2, b_symm N a y t]

/-- The twisted moment `U(x) = ∑ t, b t x * m t * E t` appearing in the K⁴
reduction: it is the inner `t`-sum left over after the `y`-sum in
`K⁴ = K * K³` is evaluated by the eigen-condition. Numerically (NOTES.md
§F3) it is the one-value function `U(x) = √N * conj(λ) * E x`; the form
proved here, `λ * U(x) = √N * E x`, avoids conjugation entirely. -/
def kUMoment (E : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ t, b N a t x * m t * E t

/-- The `U`-moment identity: for a pentagon solution `E`, with `a` coprime
to `N`, `λ * U(x) = √N * E x`. Proof: `λ * m t * E t` is the eigen-value
`F⁻ E t`; expanding `F⁻` and swapping the sums, the inner sum is
`∑ t, b t x * b y (-t) = ∑ t, b t (x - y) = N * δ_{x,y}` by orthogonality.
The pentagon is not used, and neither `m 0 = 1` nor `‖λ‖ = 1` is needed. -/
theorem kUMoment_mul_lam (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (hunit : IsUnit (a : ZMod N)) (x : ZMod N) :
    lam * kUMoment N a m E x = sqrtNC N * E x := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hN : sqrtNC N * sqrtNC N = (N : ℂ) := by
    show ((Real.sqrt (N : ℝ) : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    exact Complex.ofReal_natCast N
  -- Step 1: `λ * U(x) = ∑ t, b t x * F⁻ E t`, by the eigen-condition.
  have h1 : lam * kUMoment N a m E x = ∑ t, b N a t x * fourierMinus N a E t := by
    show lam * (∑ t, b N a t x * m t * E t) = ∑ t, b N a t x * fourierMinus N a E t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have ht := hE.1 t
    rw [ht]
    ring
  -- Step 2: expand `F⁻` and swap the sums.
  have h2 : (∑ t, b N a t x * fourierMinus N a E t)
      = (1 / sqrtNC N) * ∑ y, E y * (∑ t, b N a t x * b N a y (-t)) := by
    calc (∑ t, b N a t x * fourierMinus N a E t)
        = (1 / sqrtNC N) * ∑ t, ∑ y, (b N a t x * E y) * b N a y (-t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          show b N a t x * ((1 / sqrtNC N) * ∑ y, E y * b N a y (-t))
              = (1 / sqrtNC N) * ∑ y, (b N a t x * E y) * b N a y (-t)
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring
      _ = (1 / sqrtNC N) * ∑ y, ∑ t, (b N a t x * E y) * b N a y (-t) := by
          rw [Finset.sum_comm]
      _ = (1 / sqrtNC N) * ∑ y, E y * (∑ t, b N a t x * b N a y (-t)) := by
          congr 1
          refine Finset.sum_congr rfl (fun y _ => ?_)
          conv_rhs => rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t _ => by ring)
  -- Step 3: the inner `t`-sum, by orthogonality.
  have h3 : ∀ y : ZMod N,
      (∑ t, b N a t x * b N a y (-t)) = if x = y then (N : ℂ) else 0 := by
    intro y
    have hstep : (∑ t, b N a t x * b N a y (-t)) = ∑ t, b N a t (x - y) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [b_neg_swap N a y t, sub_eq_add_neg, ← b_add_right N a t x (-y)]
    rw [hstep, k_sum_b N a hunit (x - y)]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp [hne, hxy]
  -- Step 4: assemble.
  have h5 : (∑ y, E y * (∑ t, b N a t x * b N a y (-t))) = E x * (N : ℂ) := by
    have hsum : (∑ y, E y * (∑ t, b N a t x * b N a y (-t)))
        = ∑ y, E y * (if x = y then (N : ℂ) else 0) :=
      Finset.sum_congr rfl (fun y _ => by rw [h3 y])
    rw [hsum]
    have hite : (∑ y, E y * (if x = y then (N : ℂ) else 0))
        = ∑ y, (if x = y then E y * (N : ℂ) else 0) := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : x = y <;> simp [hy]
    rw [hite, Finset.sum_ite_eq Finset.univ x (fun y => E y * (N : ℂ))]
    simp
  rw [h1, h2, h5]
  have h6 : (1 / sqrtNC N) * (N : ℂ) = sqrtNC N := by
    rw [← hN, ← mul_assoc, one_div_mul_cancel hsqrt, one_mul]
  calc (1 / sqrtNC N) * (E x * (N : ℂ))
      = ((1 / sqrtNC N) * (N : ℂ)) * E x := by ring
    _ = sqrtNC N * E x := by rw [h6]

/-- The K⁴ operator reduction (RW Thm 6, third step towards `k_trace_fifth`):
for a pentagon solution `E`, with `m 0 = 1`, `‖λ‖ = 1` and `a` coprime to
`N`,
`(K⁴) x z = -λ * E 0 ^ 3 * δ_{x,0} + (λ / N) * (E 0 ^ 2 - 1) * E x ^ 2 * m (-x) * E (-x)
  + (λ ^ 2 / √N) * E x * m (-x) * E (-x) * b (-z) x * E (-z) * m (-z)`.
The proof is `K⁴ = K * K³` with the `kMatrix_cube` formula: the `C * μ` part
collapses by bicharacter orthogonality (leaving only `x = 0`), and the `S₀`
part splits via `kCubeMoment_eq` into the `U`-moment (closed by
`kUMoment_mul_lam`) and the single term `t = -z`. Verified numerically in
NOTES.md §F3 / `k_operator.py` via the K⁴ matrix (error ~1e-12 for
`N = 7, 11`). -/
theorem kMatrix_pow_four (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (hm0 : m 0 = 1) (hlam : ‖lam‖ = 1) (hunit : IsUnit (a : ZMod N)) (x z : ZMod N) :
    ((kMatrix N a E) ^ 4) x z =
      -lam * E 0 ^ 3 * (if x = 0 then 1 else 0) +
      (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E x ^ 2 * m (-x) * E (-x) +
      (lam ^ 2 / sqrtNC N) * E x * m (-x) * E (-x) * b N a (-z) x * E (-z) * m (-z) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (NeZero.pos N))
  -- The `U`-moment relations.
  have hU : lam * kUMoment N a m E x = sqrtNC N * E x :=
    kUMoment_mul_lam N a m lam E hE hunit x
  have hU0 : lam * kUMoment N a m E 0 = sqrtNC N * E 0 :=
    kUMoment_mul_lam N a m lam E hE hunit 0
  have hmu : mESum N m E = kUMoment N a m E 0 := by
    show (∑ w, m w * E w) = ∑ t, b N a t 0 * m t * E t
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [b_zero_right]
    ring
  -- The `E`-sum by the eigen-condition at `-x`.
  have hsumE : (∑ y, E y * b N a y x) = sqrtNC N * lam * m (-x) * E (-x) := by
    have h1 : fourierMinus N a E (-x)
        = (1 / sqrtNC N) * ∑ y, E y * b N a y x := by
      show (1 / sqrtNC N) * ∑ y, E y * b N a y (-(-x)) = _
      rw [neg_neg]
    have h2 := hE.1 (-x)
    rw [h1] at h2
    calc (∑ y, E y * b N a y x)
        = sqrtNC N * ((1 / sqrtNC N) * ∑ y, E y * b N a y x) := by
          rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
      _ = sqrtNC N * (lam * m (-x) * E (-x)) := by rw [← h2]
      _ = sqrtNC N * lam * m (-x) * E (-x) := by ring
  -- The bicharacter sum.
  have hsum_b : (∑ y, b N a y x) = if x = 0 then (N : ℂ) else 0 :=
    k_sum_b N a hunit x
  -- The inner `y`-sum in the `S₀` part.
  have hinner : ∀ t : ZMod N,
      (∑ y, b N a y x * E (y - t))
        = b N a t x * (sqrtNC N * lam * m (-x) * E (-x)) := by
    intro t
    have hre : (∑ y, b N a y x * E (y - t)) = ∑ u, b N a (u + t) x * E u := by
      exact Fintype.sum_equiv (Equiv.subRight t) _ _ (fun y => by
        simp only [Equiv.subRight_apply, sub_add_cancel])
    rw [hre]
    have hfactor : (∑ u, b N a (u + t) x * E u)
        = b N a t x * (∑ u, b N a u x * E u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hb : b N a (u + t) x = b N a u x * b N a t x := by
        rw [b_symm N a (u + t) x, b_symm N a u x, b_symm N a t x]
        exact (b_add_right N a x u t).symm
      rw [hb]
      ring
    rw [hfactor]
    have hsumE' : (∑ u, b N a u x * E u) = sqrtNC N * lam * m (-x) * E (-x) := by
      rw [← hsumE]
      exact Finset.sum_congr rfl (fun u _ => by rw [mul_comm])
    rw [hsumE']
  -- The `t`-sum: `S₀` splits into the `U`-moment and the single term `t = -z`.
  have hS0sum : (∑ t, E t * m t * kCubeMoment N m E (t + z) * b N a t x)
      = (E 0 ^ 2 - 1) * kUMoment N a m E x
        + (N : ℂ) * (b N a (-z) x * E (-z) * m (-z)) := by
    calc (∑ t, E t * m t * kCubeMoment N m E (t + z) * b N a t x)
        = ∑ t, ((E 0 ^ 2 - 1) * (b N a t x * m t * E t)
            + (N : ℂ) * (if t + z = 0 then E t * m t * b N a t x else 0)) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [kCubeMoment_eq N a m lam E hE hm0 hlam hunit (t + z)]
          by_cases ht : t + z = 0 <;> simp [ht] <;> ring
      _ = (E 0 ^ 2 - 1) * (∑ t, b N a t x * m t * E t)
            + (N : ℂ) * (∑ t, if t + z = 0 then E t * m t * b N a t x else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (E 0 ^ 2 - 1) * kUMoment N a m E x
            + (N : ℂ) * (b N a (-z) x * E (-z) * m (-z)) := by
          have hsing : (∑ t, if t + z = 0 then E t * m t * b N a t x else 0)
              = b N a (-z) x * E (-z) * m (-z) := by
            rw [Finset.sum_eq_single (-z)]
            · rw [show -z + z = 0 from neg_add_cancel z, ite_eq_left rfl]
              ring
            · intro t _ ht
              have hne : t + z ≠ 0 := by
                intro h
                exact ht (eq_neg_of_add_eq_zero_left h)
              simp [hne]
            · simp
          rw [hsing, show kUMoment N a m E x = ∑ t, b N a t x * m t * E t from rfl]
  -- The `S₀` part of the `y`-sum, with the inner sum evaluated.
  have hT : (1 / sqrtNC N) * ∑ t, E t * m t * kCubeMoment N m E (t + z) *
        (∑ y, b N a y x * E (y - t))
      = lam * m (-x) * E (-x) * ((E 0 ^ 2 - 1) * kUMoment N a m E x
          + (N : ℂ) * (b N a (-z) x * E (-z) * m (-z))) := by
    have e1 : (∑ t, E t * m t * kCubeMoment N m E (t + z) * (∑ y, b N a y x * E (y - t)))
        = (sqrtNC N * lam * m (-x) * E (-x)) *
            (∑ t, E t * m t * kCubeMoment N m E (t + z) * b N a t x) := by
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [hinner t]
      ring
    rw [e1, hS0sum]
    have e2 : (1 / sqrtNC N) * ((sqrtNC N * lam * m (-x) * E (-x)) *
          ((E 0 ^ 2 - 1) * kUMoment N a m E x
            + (N : ℂ) * (b N a (-z) x * E (-z) * m (-z))))
        = ((1 / sqrtNC N) * sqrtNC N) * (lam * m (-x) * E (-x) *
          ((E 0 ^ 2 - 1) * kUMoment N a m E x
            + (N : ℂ) * (b N a (-z) x * E (-z) * m (-z)))) := by ring
    rw [e2, one_div_mul_cancel hsqrt, one_mul]
  -- Step 1: expand `K⁴ = K * K³` and use `kMatrix_cube`.
  have h4 : (kMatrix N a E) ^ 4 = (kMatrix N a E) * (kMatrix N a E) ^ 3 :=
    pow_succ' _ _
  have hswap : (∑ y, (1 / sqrtNC N) * ∑ t, b N a y x *
        (E (y - t) * E t * m t * kCubeMoment N m E (t + z)))
      = (1 / sqrtNC N) * ∑ t, E t * m t * kCubeMoment N m E (t + z) *
          (∑ y, b N a y x * E (y - t)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have hexpand : ((kMatrix N a E) ^ 4) x z
      = (lam / (N : ℂ)) * E x * (1 / sqrtNC N) *
          (pentagonConst N lam E * mESum N m E * (∑ y, b N a y x) +
            (1 / sqrtNC N) * ∑ t, E t * m t * kCubeMoment N m E (t + z) *
              (∑ y, b N a y x * E (y - t))) := by
    rw [h4, Matrix.mul_apply]
    have hfactor : (∑ y, (kMatrix N a E) x y * ((kMatrix N a E) ^ 3) y z)
        = (lam / (N : ℂ)) * E x * (1 / sqrtNC N) *
            (∑ y, b N a y x * (pentagonConst N lam E * mESum N m E +
              (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [kMatrix_cube N a m lam E hE y z]
      show (E x * (1 / sqrtNC N) * b N a y x) *
          ((lam / (N : ℂ)) * (pentagonConst N lam E * mESum N m E +
            (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z)))
          = (lam / (N : ℂ)) * E x * (1 / sqrtNC N) *
            (b N a y x * (pentagonConst N lam E * mESum N m E +
              (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z)))
      ring
    rw [hfactor]
    have hsplit : (∑ y, b N a y x * (pentagonConst N lam E * mESum N m E +
            (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z)))
        = pentagonConst N lam E * mESum N m E * (∑ y, b N a y x) +
          (1 / sqrtNC N) * ∑ t, E t * m t * kCubeMoment N m E (t + z) *
            (∑ y, b N a y x * E (y - t)) := by
      have hper : ∀ y : ZMod N, b N a y x * (pentagonConst N lam E * mESum N m E +
              (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z))
          = pentagonConst N lam E * mESum N m E * b N a y x +
            (1 / sqrtNC N) * ∑ t, b N a y x * (E (y - t) * E t * m t * kCubeMoment N m E (t + z)) := by
        intro y
        calc b N a y x * (pentagonConst N lam E * mESum N m E +
                (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z))
            = b N a y x * (pentagonConst N lam E * mESum N m E) +
              b N a y x * ((1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z)) := by
              rw [mul_add]
          _ = pentagonConst N lam E * mESum N m E * b N a y x +
              (1 / sqrtNC N) * (b N a y x * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z)) := by
              ring
          _ = pentagonConst N lam E * mESum N m E * b N a y x +
              (1 / sqrtNC N) * ∑ t, b N a y x * (E (y - t) * E t * m t * kCubeMoment N m E (t + z)) := by
              rw [Finset.mul_sum]
      calc (∑ y, b N a y x * (pentagonConst N lam E * mESum N m E +
              (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * kCubeMoment N m E (t + z)))
          = ∑ y, (pentagonConst N lam E * mESum N m E * b N a y x +
              (1 / sqrtNC N) * ∑ t, b N a y x * (E (y - t) * E t * m t * kCubeMoment N m E (t + z))) :=
            Finset.sum_congr rfl (fun y _ => hper y)
        _ = (∑ y, pentagonConst N lam E * mESum N m E * b N a y x) +
            (∑ y, (1 / sqrtNC N) * ∑ t, b N a y x * (E (y - t) * E t * m t * kCubeMoment N m E (t + z))) :=
            Finset.sum_add_distrib
        _ = pentagonConst N lam E * mESum N m E * (∑ y, b N a y x) +
            (1 / sqrtNC N) * ∑ t, E t * m t * kCubeMoment N m E (t + z) *
              (∑ y, b N a y x * E (y - t)) := by
            have e1 : (∑ y, pentagonConst N lam E * mESum N m E * b N a y x)
                = pentagonConst N lam E * mESum N m E * (∑ y, b N a y x) := by
              rw [← Finset.mul_sum]
            rw [e1, hswap]
    rw [hsplit]
  -- Step 2: the `C * μ` part collapses to `x = 0`.
  have hTermA : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) *
        (pentagonConst N lam E * mESum N m E * (if x = 0 then (N : ℂ) else 0))
      = -lam * E 0 ^ 3 * (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · subst hx
      rw [ite_eq_left rfl, ite_eq_left rfl, hmu]
      show (lam / (N : ℂ)) * E 0 * (1 / sqrtNC N) *
          ((-lam * E 0) * kUMoment N a m E 0 * (N : ℂ)) = -lam * E 0 ^ 3 * 1
      have e1 : (lam / (N : ℂ)) * E 0 * (1 / sqrtNC N) *
            ((-lam * E 0) * kUMoment N a m E 0 * (N : ℂ))
          = (-(lam * (lam * kUMoment N a m E 0)) * E 0 ^ 2 / sqrtNC N) * ((N : ℂ) / (N : ℂ)) := by
        ring
      rw [e1, div_self hN0, mul_one, hU0, div_eq_iff hsqrt]
      ring
    · simp [hx]
  -- Step 3: the `S₀` part, with the `U`-moment closed.
  have hTermB : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) *
        (lam * m (-x) * E (-x) * ((E 0 ^ 2 - 1) * kUMoment N a m E x +
          (N : ℂ) * (b N a (-z) x * E (-z) * m (-z))))
      = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E x ^ 2 * m (-x) * E (-x) +
        (lam ^ 2 / sqrtNC N) * E x * m (-x) * E (-x) * b N a (-z) x * E (-z) * m (-z) := by
    have e1 : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) *
          (lam * m (-x) * E (-x) * ((E 0 ^ 2 - 1) * kUMoment N a m E x +
            (N : ℂ) * (b N a (-z) x * E (-z) * m (-z))))
        = (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
          ((E 0 ^ 2 - 1) * (lam * kUMoment N a m E x) +
            lam * (N : ℂ) * (b N a (-z) x * E (-z) * m (-z))) := by ring
    rw [e1, hU]
    have f1 : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
          ((E 0 ^ 2 - 1) * (sqrtNC N * E x))
        = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E x ^ 2 * m (-x) * E (-x) := by
      have e2 : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
            ((E 0 ^ 2 - 1) * (sqrtNC N * E x))
          = ((1 / sqrtNC N) * sqrtNC N) *
            ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E x ^ 2 * m (-x) * E (-x)) := by ring
      rw [e2, one_div_mul_cancel hsqrt, one_mul]
    have f2 : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
          (lam * (N : ℂ) * (b N a (-z) x * E (-z) * m (-z)))
        = (lam ^ 2 / sqrtNC N) * E x * m (-x) * E (-x) * b N a (-z) x * E (-z) * m (-z) := by
      have e2 : (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
            (lam * (N : ℂ) * (b N a (-z) x * E (-z) * m (-z)))
          = ((lam / (N : ℂ)) * (N : ℂ)) *
            ((lam / sqrtNC N) * E x * m (-x) * E (-x) * b N a (-z) x * E (-z) * m (-z)) := by ring
      rw [e2, div_mul_cancel₀ lam hN0]
      ring
    calc (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
          ((E 0 ^ 2 - 1) * (sqrtNC N * E x) + lam * (N : ℂ) * (b N a (-z) x * E (-z) * m (-z)))
        = (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
            ((E 0 ^ 2 - 1) * (sqrtNC N * E x)) +
          (lam / (N : ℂ)) * E x * (1 / sqrtNC N) * (m (-x) * E (-x)) *
            (lam * (N : ℂ) * (b N a (-z) x * E (-z) * m (-z))) := by ring
      _ = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E x ^ 2 * m (-x) * E (-x) +
          (lam ^ 2 / sqrtNC N) * E x * m (-x) * E (-x) * b N a (-z) x * E (-z) * m (-z) := by
          rw [f1, f2]
  -- Step 4: assemble.
  rw [hexpand, hsum_b, hT, mul_add, hTermA, hTermB, add_assoc]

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
  -- TODO (wave 24): exact cyclotomic verification of an explicit
  -- counterexample is still missing. Obstruction (one sentence): no
  -- explicit pentagon solution `E : ZMod 7 → ℂ` (or `ZMod 11`) is
  -- available in Lean — exhibiting one and verifying `IsPentagonSolution`
  -- (eigen-condition, pentagon, pairing, `E(0)` quadratic) needs exact
  -- cyclotomic arithmetic for the algebraic-number solutions computed
  -- numerically in `solve_reduced.py` / `k_operator.py`, and no abstract
  -- proof exists because `‖K^5‖_HS ^ 2` is a 10-point mixed moment, not
  -- determined by the pentagon/eigen/pairing hypotheses. Numerical
  -- evidence re-verified 2026-12-10 (`k_operator.py`, all solutions for
  -- `N = 7, 11`): the claimed identity fails by 1.73 for the unitary
  -- `N = 7` solution and by 2.11e6 for the real `N = 7` solution (notes:
  -- 1.7 and 2×10^6); at `N = 11` the errors are 1.85 (unitary) and up
  -- to 1.51e9 (real). The companion `tr (K^5)` formula is proved
  -- (`k_trace_fifth`) and was confirmed numerically to ~1e-12.
  sorry

/-- `tr (K^5) = λ ^ 2 * (N + 3 * √N * E 0 + 2 * E 0 ^ 2)` (NOTES.md §F3,
verified numerically to ~1e-12). Also verified there: the singular values
of `K` are `|E u|` (error ~1e-14), and `rank (K^5 - λ ^ 2 * I) = 3` with
image in `span {1, δ, E}`.

Restated (wave 19): the three `S₀` hypotheses `m 0 = 1`, `‖λ‖ = 1` and
`IsUnit (a : ZMod N)` are added. They are load-bearing for the `K⁴` step
(`kMatrix_pow_four`, via `kCubeMoment_eq`): without them the `S₀` closed
form — and hence the `K⁴` closed form used here — is not available. The
proof is `tr (K^5) = tr (K * K^4)`, expanded with `kMatrix_pow_four`:
with `A(x) = E x * m (-x) * E (-x)` (so `A(x) = 1` for `x ≠ 0` by the
pairing and `A(0) = E 0 ^ 2`, hence `∑ A = N - 1 + E 0 ^ 2`), the three
pieces are `T₁ = -λ ^ 2 * E 0 ^ 4` (the `δ_{y,0}` part, via
`∑ E = √N * λ * E 0`), `T₂ = λ ^ 2 / N * (E 0 ^ 2 - 1) * (N - 1 + E 0 ^ 4)`
(the middle part, via the eigen-sum `∑ y, E y * b y x = √N * λ * m (-x) *
E (-x)`), and `T₃ = λ ^ 2 / N * (N - 1 + E 0 ^ 2) ^ 2` (the cross part,
where `b y x * b (-x) y = 1` makes the double sum factor as `(∑ A) ^ 2`).
The final algebra uses only `E 0 ^ 2 = √N * E 0 + 1` and `√N ^ 2 = N`.
Verified numerically in `~/workspace/neargroup/k_operator.py` (all
solutions for `N = 7, 11`): each of `T₁`, `T₂`, `T₃` matches its closed
form to ~1e-12, as do the moment sums `∑ E` and `∑ A`. -/
theorem k_trace_fifth (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (hm0 : m 0 = 1) (hlam : ‖lam‖ = 1) (hunit : IsUnit (a : ZMod N)) :
    Matrix.trace ((kMatrix N a E) ^ 5) =
      lam ^ 2 * ((N : ℂ) + 3 * sqrtNC N * E 0 + 2 * E 0 ^ 2) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (NeZero.pos N))
  have hNsq : sqrtNC N * sqrtNC N = (N : ℂ) := by
    show ((Real.sqrt (N : ℝ) : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    exact Complex.ofReal_natCast N
  have hs2 : sqrtNC N ^ 2 = (N : ℂ) := by rw [sq, hNsq]
  have hE0 : E 0 ^ 2 = sqrtNC N * E 0 + 1 := hE.2.2.2
  have hpair := hE.2.2.1
  -- The `E`-sum, by the eigen-condition at `0` (needs `m 0 = 1`).
  have hsumE0 : (∑ x, E x) = sqrtNC N * lam * E 0 := by
    have h1 : fourierMinus N a E 0 = (1 / sqrtNC N) * ∑ x, E x := by
      show (1 / sqrtNC N) * ∑ x, E x * b N a x (-0) = (1 / sqrtNC N) * ∑ x, E x
      congr 1
      exact Finset.sum_congr rfl (fun x _ => by rw [neg_zero, b_zero_right, mul_one])
    have h2 := hE.1 0
    rw [h1, hm0] at h2
    calc (∑ x, E x) = sqrtNC N * ((1 / sqrtNC N) * ∑ x, E x) := by
            rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
        _ = sqrtNC N * (lam * E 0) := by rw [h2]; ring
        _ = sqrtNC N * lam * E 0 := by ring
  -- The eigen-sum, as in `kMatrix_pow_four`.
  have hsum_bE : ∀ x : ZMod N,
      (∑ y, E y * b N a y x) = sqrtNC N * lam * m (-x) * E (-x) := by
    intro x
    have h1 : fourierMinus N a E (-x)
        = (1 / sqrtNC N) * ∑ y, E y * b N a y x := by
      show (1 / sqrtNC N) * ∑ y, E y * b N a y (-(-x)) = _
      rw [neg_neg]
    have h2 := hE.1 (-x)
    rw [h1] at h2
    calc (∑ y, E y * b N a y x)
        = sqrtNC N * ((1 / sqrtNC N) * ∑ y, E y * b N a y x) := by
          rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
      _ = sqrtNC N * (lam * m (-x) * E (-x)) := by rw [← h2]
      _ = sqrtNC N * lam * m (-x) * E (-x) := by ring
  -- The pairing moment sum `∑ A = N - 1 + E 0 ^ 2`.
  have hsumA : (∑ x, E x * m (-x) * E (-x)) = (N : ℂ) - 1 + E 0 ^ 2 := by
    have hterm0 : E 0 * m (-0) * E (-0) = E 0 ^ 2 := by
      simp only [neg_zero, hm0]
      ring
    have hne : ∀ x ∈ Finset.univ.erase (0 : ZMod N),
        E x * m (-x) * E (-x) = 1 := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hp := hpair (-x) (neg_ne_zero.mpr hx0)
      rw [neg_neg] at hp
      linear_combination hp
    have hsplit : (∑ x, E x * m (-x) * E (-x))
        = E 0 * m (-0) * E (-0)
          + ∑ x ∈ Finset.univ.erase 0, E x * m (-x) * E (-x) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hcardN : (Finset.univ.erase (0 : ZMod N)).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    have hcard : (∑ x ∈ Finset.univ.erase (0 : ZMod N), (1 : ℂ)) = (N : ℂ) - 1 := by
      have h1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
          (Nat.pos_iff_ne_zero.mp (NeZero.pos N)))]
        simp
      rw [Finset.sum_const, hcardN, nsmul_eq_mul, mul_one]
      exact h1
    calc (∑ x, E x * m (-x) * E (-x))
        = E 0 * m (-0) * E (-0)
            + ∑ x ∈ Finset.univ.erase 0, E x * m (-x) * E (-x) := hsplit
      _ = E 0 ^ 2 + ∑ x ∈ Finset.univ.erase (0 : ZMod N), (1 : ℂ) := by
          rw [hterm0, Finset.sum_congr rfl hne]
      _ = E 0 ^ 2 + ((N : ℂ) - 1) := by rw [hcard]
      _ = (N : ℂ) - 1 + E 0 ^ 2 := by ring
  -- The bicharacter product in the cross part is `1`.
  have hbprod : ∀ x y : ZMod N, b N a y x * b N a (-x) y = 1 := by
    intro x y
    rw [b_symm N a (-x) y, b_add_right N a y x (-x), add_neg_cancel, b_zero_right]
  have hb0 : ∀ x : ZMod N, b N a 0 x = 1 := by
    intro x
    rw [b_symm N a 0 x]
    exact b_zero_right N a x
  have hkxy : ∀ x y : ZMod N,
      (kMatrix N a E) x y = E x * (1 / sqrtNC N) * b N a y x := by
    intro x y
    rfl
  -- `E 0 ^ 4` and the two `E 0 ^ 2` rewrites used in the final algebra.
  have he4 : E 0 ^ 4 = ((N : ℂ) + 2) * sqrtNC N * E 0 + ((N : ℂ) + 1) := by
    calc E 0 ^ 4 = (E 0 ^ 2) ^ 2 := by ring
      _ = (sqrtNC N * E 0 + 1) ^ 2 := by rw [hE0]
      _ = sqrtNC N ^ 2 * (E 0 ^ 2) + 2 * sqrtNC N * E 0 + 1 := by ring
      _ = (N : ℂ) * (sqrtNC N * E 0 + 1) + 2 * sqrtNC N * E 0 + 1 := by
          rw [hs2, hE0]
      _ = ((N : ℂ) + 2) * sqrtNC N * E 0 + ((N : ℂ) + 1) := by ring
  have he2m1 : E 0 ^ 2 - 1 = sqrtNC N * E 0 := by rw [hE0]; ring
  have hN1e4 : (N : ℂ) - 1 + E 0 ^ 4
      = 2 * (N : ℂ) + ((N : ℂ) + 2) * sqrtNC N * E 0 := by rw [he4]; ring
  have hsumA2 : (N : ℂ) - 1 + E 0 ^ 2 = (N : ℂ) + sqrtNC N * E 0 := by
    rw [hE0]; ring
  -- Trace as a double sum over `K * K^4`.
  have hpow5 : (kMatrix N a E) ^ 5 = (kMatrix N a E) * (kMatrix N a E) ^ 4 :=
    pow_succ' _ _
  have htrace : Matrix.trace ((kMatrix N a E) ^ 5)
      = ∑ x, ∑ y, (kMatrix N a E) x y * ((kMatrix N a E) ^ 4) y x := by
    rw [hpow5]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  -- `T₁`: the `δ_{y,0}` part.
  have hT1 : (∑ x, ∑ y, (kMatrix N a E) x y *
        (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
      = -lam ^ 2 * E 0 ^ 4 := by
    have hinner : ∀ x : ZMod N,
        (∑ y, (kMatrix N a E) x y * (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
          = E x * (1 / sqrtNC N) * (-lam * E 0 ^ 3) := by
      intro x
      rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left rfl, mul_one, hkxy, hb0]
        ring
      · intro y _ hy
        simp [hy]
      · simp
    have hfactor : (∑ x, E x * (1 / sqrtNC N) * (-lam * E 0 ^ 3))
        = (1 / sqrtNC N) * (-lam * E 0 ^ 3) * (∑ x, E x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    calc (∑ x, ∑ y, (kMatrix N a E) x y *
          (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
        = ∑ x, E x * (1 / sqrtNC N) * (-lam * E 0 ^ 3) := by
          exact Finset.sum_congr rfl (fun x _ => hinner x)
      _ = (1 / sqrtNC N) * (-lam * E 0 ^ 3) * (∑ x, E x) := hfactor
      _ = (1 / sqrtNC N) * (-lam * E 0 ^ 3) * (sqrtNC N * lam * E 0) := by
          rw [hsumE0]
      _ = -lam ^ 2 * E 0 ^ 4 := by
          have e1 : (1 / sqrtNC N) * (-lam * E 0 ^ 3) * (sqrtNC N * lam * E 0)
              = ((1 / sqrtNC N) * sqrtNC N) * (-lam ^ 2 * E 0 ^ 4) := by ring
          rw [e1, one_div_mul_cancel hsqrt, one_mul]
  -- The inner `y`-sum in `T₂`: `∑ y, b y x * E y * A(y)`.
  have hW : ∀ x : ZMod N,
      (∑ y, b N a y x * (E y * (E y * m (-y) * E (-y))))
        = sqrtNC N * lam * m (-x) * E (-x) + E 0 * (E 0 ^ 2 - 1) := by
    intro x
    have hsplit : (∑ y, b N a y x * (E y * (E y * m (-y) * E (-y))))
        = b N a 0 x * (E 0 * (E 0 * m (-0) * E (-0)))
          + ∑ y ∈ Finset.univ.erase 0,
              b N a y x * (E y * (E y * m (-y) * E (-y))) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hterm0 : b N a 0 x * (E 0 * (E 0 * m (-0) * E (-0))) = E 0 * E 0 ^ 2 := by
      rw [hb0, neg_zero, hm0]
      ring
    have hne : ∀ y ∈ Finset.univ.erase (0 : ZMod N),
        b N a y x * (E y * (E y * m (-y) * E (-y))) = b N a y x * E y := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hp := hpair (-y) (neg_ne_zero.mpr hy0)
      rw [neg_neg] at hp
      have h1 : E y * m (-y) * E (-y) = 1 := by linear_combination hp
      calc b N a y x * (E y * (E y * m (-y) * E (-y)))
          = b N a y x * ((E y * m (-y) * E (-y)) * E y) := by ring
        _ = b N a y x * E y := by rw [h1, one_mul]
    have herase : (∑ y ∈ Finset.univ.erase 0, b N a y x * E y)
        = (∑ y, b N a y x * E y) - b N a 0 x * E 0 := by
      have h := Finset.add_sum_erase Finset.univ (fun y => b N a y x * E y)
        (Finset.mem_univ 0)
      rw [← h, add_sub_cancel_left]
    have hsum : (∑ y, b N a y x * E y) = sqrtNC N * lam * m (-x) * E (-x) := by
      rw [← hsum_bE x]
      exact Finset.sum_congr rfl (fun y _ => by rw [mul_comm])
    rw [hsplit, hterm0, Finset.sum_congr rfl hne, herase, hb0, hsum]
    ring
  -- `T₂`: the middle part.
  have hT2inner : ∀ x : ZMod N,
      (∑ y, (kMatrix N a E) x y *
        ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
        = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * (1 / sqrtNC N) * E x *
            (sqrtNC N * lam * m (-x) * E (-x) + E 0 * (E 0 ^ 2 - 1)) := by
    intro x
    have hfactor : (∑ y, (kMatrix N a E) x y *
          ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
        = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * (1 / sqrtNC N) * E x *
            (∑ y, b N a y x * (E y * (E y * m (-y) * E (-y)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [hkxy]
      ring
    rw [hfactor, hW x]
  have hT2 : (∑ x, ∑ y, (kMatrix N a E) x y *
        ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
      = (lam ^ 2 / (N : ℂ)) * (E 0 ^ 2 - 1) * ((N : ℂ) - 1 + E 0 ^ 4) := by
    have hsumx : (∑ x, E x * (sqrtNC N * lam * m (-x) * E (-x)
          + E 0 * (E 0 ^ 2 - 1)))
        = sqrtNC N * lam * ((N : ℂ) - 1 + E 0 ^ 4) := by
      have e1 : (∑ x, E x * (sqrtNC N * lam * m (-x) * E (-x)
            + E 0 * (E 0 ^ 2 - 1)))
          = sqrtNC N * lam * (∑ x, E x * m (-x) * E (-x))
            + E 0 * (E 0 ^ 2 - 1) * (∑ x, E x) := by
        calc (∑ x, E x * (sqrtNC N * lam * m (-x) * E (-x)
              + E 0 * (E 0 ^ 2 - 1)))
            = ∑ x, (sqrtNC N * lam * (E x * m (-x) * E (-x))
                + E 0 * (E 0 ^ 2 - 1) * E x) :=
              Finset.sum_congr rfl (fun x _ => by ring)
          _ = (∑ x, sqrtNC N * lam * (E x * m (-x) * E (-x)))
                + (∑ x, E 0 * (E 0 ^ 2 - 1) * E x) := Finset.sum_add_distrib
          _ = sqrtNC N * lam * (∑ x, E x * m (-x) * E (-x))
                + E 0 * (E 0 ^ 2 - 1) * (∑ x, E x) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [e1, hsumA, hsumE0]
      ring
    calc (∑ x, ∑ y, (kMatrix N a E) x y *
          ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
        = ∑ x, (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * (1 / sqrtNC N) * E x *
            (sqrtNC N * lam * m (-x) * E (-x) + E 0 * (E 0 ^ 2 - 1)) :=
          Finset.sum_congr rfl (fun x _ => hT2inner x)
      _ = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * (1 / sqrtNC N) *
            (∑ x, E x * (sqrtNC N * lam * m (-x) * E (-x)
              + E 0 * (E 0 ^ 2 - 1))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * (1 / sqrtNC N) *
            (sqrtNC N * lam * ((N : ℂ) - 1 + E 0 ^ 4)) := by rw [hsumx]
      _ = (lam ^ 2 / (N : ℂ)) * (E 0 ^ 2 - 1) * ((N : ℂ) - 1 + E 0 ^ 4) := by
          have e2 : (lam / (N : ℂ)) * (E 0 ^ 2 - 1) * (1 / sqrtNC N) *
                (sqrtNC N * lam * ((N : ℂ) - 1 + E 0 ^ 4))
              = ((1 / sqrtNC N) * sqrtNC N) *
                ((lam ^ 2 / (N : ℂ)) * (E 0 ^ 2 - 1) * ((N : ℂ) - 1 + E 0 ^ 4)) := by
            ring
          rw [e2, one_div_mul_cancel hsqrt, one_mul]
  -- `T₃`: the cross part, factoring as `(∑ A) ^ 2`.
  have hT3inner : ∀ x : ZMod N,
      (∑ y, (kMatrix N a E) x y *
        ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y) * b N a (-x) y
          * E (-x) * m (-x)))
        = (lam ^ 2 / sqrtNC N) * (1 / sqrtNC N) * (E x * m (-x) * E (-x)) *
            (∑ y, E y * m (-y) * E (-y)) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hkxy]
    linear_combination (E x * (1 / sqrtNC N) * (lam ^ 2 / sqrtNC N) * E y * m (-y)
      * E (-y) * E (-x) * m (-x)) * hbprod x y
  have hT3 : (∑ x, ∑ y, (kMatrix N a E) x y *
        ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y) * b N a (-x) y
          * E (-x) * m (-x)))
      = (lam ^ 2 / (N : ℂ)) * ((N : ℂ) - 1 + E 0 ^ 2) ^ 2 := by
    have e1 : (lam ^ 2 / sqrtNC N) * (1 / sqrtNC N) = lam ^ 2 / (N : ℂ) := by
      rw [div_mul_div_comm, mul_one, hNsq]
    calc (∑ x, ∑ y, (kMatrix N a E) x y *
          ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y) * b N a (-x) y
            * E (-x) * m (-x)))
        = ∑ x, (lam ^ 2 / sqrtNC N) * (1 / sqrtNC N) * (E x * m (-x) * E (-x)) *
            (∑ y, E y * m (-y) * E (-y)) :=
          Finset.sum_congr rfl (fun x _ => hT3inner x)
      _ = (lam ^ 2 / sqrtNC N) * (1 / sqrtNC N) *
            (∑ y, E y * m (-y) * E (-y)) * (∑ x, E x * m (-x) * E (-x)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = (lam ^ 2 / sqrtNC N) * (1 / sqrtNC N) *
            ((N : ℂ) - 1 + E 0 ^ 2) * ((N : ℂ) - 1 + E 0 ^ 2) := by rw [hsumA]
      _ = (lam ^ 2 / (N : ℂ)) * ((N : ℂ) - 1 + E 0 ^ 2) ^ 2 := by rw [e1]; ring
  -- Split the trace into the three pieces.
  have hsplit : (∑ x, ∑ y, (kMatrix N a E) x y * ((kMatrix N a E) ^ 4) y x)
      = (∑ x, ∑ y, (kMatrix N a E) x y *
          (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
        + (∑ x, ∑ y, (kMatrix N a E) x y *
          ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
        + (∑ x, ∑ y, (kMatrix N a E) x y *
          ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y) * b N a (-x) y
            * E (-x) * m (-x))) := by
    calc (∑ x, ∑ y, (kMatrix N a E) x y * ((kMatrix N a E) ^ 4) y x)
        = ∑ x, ((∑ y, (kMatrix N a E) x y *
              (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
            + (∑ y, (kMatrix N a E) x y *
              ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
            + (∑ y, (kMatrix N a E) x y *
              ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y) * b N a (-x) y
                * E (-x) * m (-x)))) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          calc (∑ y, (kMatrix N a E) x y * ((kMatrix N a E) ^ 4) y x)
              = ∑ y, ((kMatrix N a E) x y *
                    (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0))
                  + (kMatrix N a E) x y *
                    ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y))
                  + (kMatrix N a E) x y *
                    ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y)
                      * b N a (-x) y * E (-x) * m (-x))) := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [kMatrix_pow_four N a m lam E hE hm0 hlam hunit y x]
                ring
            _ = (∑ y, (kMatrix N a E) x y *
                    (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
                  + (∑ y, (kMatrix N a E) x y *
                    ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
                  + (∑ y, (kMatrix N a E) x y *
                    ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y)
                      * b N a (-x) y * E (-x) * m (-x))) := by
                simp only [Finset.sum_add_distrib]
      _ = (∑ x, ∑ y, (kMatrix N a E) x y *
              (-lam * E 0 ^ 3 * (if y = 0 then (1 : ℂ) else 0)))
            + (∑ x, ∑ y, (kMatrix N a E) x y *
              ((lam / (N : ℂ)) * (E 0 ^ 2 - 1) * E y ^ 2 * m (-y) * E (-y)))
            + (∑ x, ∑ y, (kMatrix N a E) x y *
              ((lam ^ 2 / sqrtNC N) * E y * m (-y) * E (-y) * b N a (-x) y
                * E (-x) * m (-x))) := by
          simp only [Finset.sum_add_distrib]
  -- Assemble and do the final algebra.
  rw [htrace, hsplit, hT1, hT2, hT3]
  have hT2' : (lam ^ 2 / (N : ℂ)) * (E 0 ^ 2 - 1) * ((N : ℂ) - 1 + E 0 ^ 4)
      = lam ^ 2 * (2 * sqrtNC N * E 0 + ((N : ℂ) + 2) * E 0 ^ 2) := by
    rw [he2m1, hN1e4, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hN0]
    linear_combination lam ^ 2 * ((N : ℂ) + 2) * E 0 ^ 2 * hs2
  have hT3' : (lam ^ 2 / (N : ℂ)) * ((N : ℂ) - 1 + E 0 ^ 2) ^ 2
      = lam ^ 2 * ((N : ℂ) + 3 * sqrtNC N * E 0 + 1) := by
    rw [hsumA2, div_mul_eq_mul_div, div_eq_iff hN0]
    linear_combination lam ^ 2 * E 0 ^ 2 * hs2 + lam ^ 2 * (N : ℂ) * hE0
  rw [hT2', hT3', he4]
  linear_combination lam ^ 2 * (N : ℂ) * hE0

end ZaunerRouteANegatives

end
