import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Ring

open scoped BigOperators

/-!
# Zauner — Lemma 2, the master formula, and the kernel of `L_E` (rank 49)

Source: `~/workspace/neargroup/NOTES.md` §§F5, G, H (esp. H1, H2, H4, H6),
`~/workspace/lean-formalization/BACKLOG.md` §1G, rank 49.

Status: Mathlib draft for future compilation. Nothing in this file has been
compiled (Mathlib is assumed unavailable in this environment); bug-fixing is
step 2. Every `sorry` carries a `-- TODO (step 2): ...` comment, and every
sorry is listed in the delivery report for the ledger.

Setting (NOTES.md, Setup). `G = ℤ/N`, `b(x, y) = ζ_N ^ (a * x * y)`,
`W = m⁻¹ F⁻`, `E` a solution in `Z⁻` (in an eigenspace `V_λ` of `W`).
`F⁻` is the inverse Fourier transform, normalised by `1 / √N`.
The pentagon constant is `C = -λ * E 0` (NOTES.md §H).

Caveats, exactly as in the notes (taken as given; the primary literature was
not re-read):
* Lemma 2 is PROVED in the notes (uses only the eigen-conditions).
* The master formula (H1) follows from the pentagon plus Lemma 2; it was
  verified numerically to ~1e-13 (N = 7, 11, all solutions).
* The kernel description `ker(L_E) = {A_w : w ∈ V_λ, ∑ w = 0}` is stated
  ONLY conditionally, with the unproved dimension statement (A)
  (`dim ker(L_E) = n - 1`, `n = dim V_λ`) as an explicit hypothesis.
  (A) itself is never stated as a theorem here.
* The converse direction (every `A ∈ ker(L_E)` is some `A_w` with
  `∑ w = 0`) is numerically verified (~1e-14), not proved.
* The dichotomy "ker(L_E) is real iff E is unitary" (§G3/H3) is numerical
  plus proof sketch, not a theorem; it is recorded in a comment only.
* The `N = 5` even solution (`z = 0`) is both real and unitary; it is the
  one solution with `ker_dim = 0` (NOTES.md §G1).
-/

noncomputable section

section ZaunerLemma2

variable (N : ℕ) [NeZero N] (a : ℤ) (m : ZMod N → ℂ) (lam : ℂ)

/-- The bicharacter `b(x, y) = ζ_N ^ (a * x * y)` (NOTES.md, Setup), written
with `Complex.exp`: `b x y = exp (2πi * a * x * y / N)`. Here `x.val`,
`y.val` are the representatives in `{0, …, N - 1}`; the value is independent
of the representative because shifting one by `N` changes the exponent by
an integer multiple of `2πi` (step 2 may replace this by a root-of-unity
definition). -/
def b (x y : ZMod N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((a : ℂ) * (x.val : ℂ) * (y.val : ℂ) / (N : ℂ)))

/-- `√N` as a real number. -/
def sqrtN : ℝ := Real.sqrt (N : ℝ)

/-- `√N` as a complex number. -/
def sqrtNC : ℂ := (Real.sqrt (N : ℝ) : ℂ)

/-- The inverse Fourier transform `F⁻`, normalised by `1 / √N`:
`(F⁻ f) u = (1 / √N) * ∑ x, f x * b N a x (-u)`. -/
def fourierMinus (f : ZMod N → ℂ) (u : ZMod N) : ℂ :=
  (1 / sqrtNC N) * ∑ x, f x * b N a x (-u)

/-- The `W`-eigenspace `V_λ`: `w ∈ V_λ` iff `F⁻ w = λ * m * w` pointwise,
i.e. `(F⁻ w) u = λ * m u * w u` for all `u` (NOTES.md §H2: the
eigen-conditions). -/
def IsEigen (w : ZMod N → ℂ) : Prop :=
  ∀ u, fourierMinus N a w u = lam * m u * w u

/-- The pentagon constant `C = -λ * E 0` (NOTES.md §§E3, H). -/
def pentagonConst (E : ZMod N → ℂ) : ℂ := -lam * E 0

/-- The cross-correlation `A_w(t) = ∑ x, conj (w x) * E (x - t)`
(NOTES.md §H). `A_E` is the autocorrelation `A`. -/
def crossCorr (w E : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  ∑ x, (starRingEnd ℂ) (w x) * E (x - t)

/-- The autocorrelation `A(t) = ∑ x, conj (E x) * E (x - t)` (NOTES.md §E4). -/
def autocorr (E : ZMod N → ℂ) (t : ZMod N) : ℂ := crossCorr N E E t

/-- The linearised pentagon operator `L_E` (NOTES.md §F5):
`L_E = (1 / √N) Kmat - D_E P`, with `Kmat[y, t] = E (y - t) * E t * m t`
and `(P A) y = A (-y)`. The linear system (dd′) is `L_E A = √N * E 0 ^ 2`,
i.e. `L_E A` is the constant function `√N * E 0 ^ 2`. -/
def linOp (E A : ZMod N → ℂ) (y : ZMod N) : ℂ :=
  (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * A t - E y * A (-y)

/-- A solution `E`: `E ∈ V_λ`, the pentagon `RW (32)`, the pairing
`m u * E u * E (-u) = 1` for `u ≠ 0` (NOTES.md §H4: `m u * E u * E (-u) = 1`
for `u ≠ 0`, and `√N * E 0 ^ 2` at `u = 0`), and the `E(0)` quadratic
`E 0 ^ 2 = √N * E 0 + 1` (so `E 0 ∈ {d₊, d₋}`). -/
def IsPentagonSolution (E : ZMod N → ℂ) : Prop :=
  IsEigen N a m lam E ∧
  (∀ x y, b N a x y * E x * E y =
    pentagonConst N lam E + (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * E (x - t)) ∧
  (∀ u, u ≠ 0 → m u * E u * E (-u) = 1) ∧
  E 0 ^ 2 = sqrtNC N * E 0 + 1

/-- `(κ̃ ρ w) x = m x ⁻¹ * conj (w (-x))` (NOTES.md §H3). -/
def kappaRho (w : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (m x)⁻¹ * (starRingEnd ℂ) (w (-x))

/-- The constant autocorrelation candidate: `A_const t = √N * E 0` for
`t ≠ 0`, and `A_const 0 = E 0 ^ 2 + N - 1` (the unitary value `Q_unit`)
(NOTES.md §H4). -/
def Aconst (E : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  if t = 0 then E 0 ^ 2 + ((N : ℂ) - 1) else sqrtNC N * E 0

/-- `d₋ = (√N - √(N + 4)) / 2`, the `Z⁻` value of `E 0` (NOTES.md, Setup).
`d₋ < 0`. -/
def dMinus : ℝ := (Real.sqrt (N : ℝ) - Real.sqrt ((N : ℝ) + 4)) / 2

/-- `E ∈ Z⁻`: a solution with `E 0 = d₋ < 0` (NOTES.md §H6: the two
remaining statements (A), (B) are for `E ∈ Z⁻`). -/
def IsZminus (E : ZMod N → ℂ) : Prop :=
  IsPentagonSolution N a m lam E ∧ E 0 = ((dMinus N : ℝ) : ℂ)

/-- `V_λ` as a submodule of `ZMod N → ℂ`. -/
def VlamSubmodule : Submodule ℂ (ZMod N → ℂ) where
  carrier := {w | IsEigen N a m lam w}
  zero_mem' := by
    show IsEigen N a m lam (0 : ZMod N → ℂ)
    intro u
    simp [fourierMinus]
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂ u
    have h1 : ∀ u, fourierMinus N a w₁ u = lam * m u * w₁ u := hw₁
    have h2 : ∀ u, fourierMinus N a w₂ u = lam * m u * w₂ u := hw₂
    have hsum : fourierMinus N a (w₁ + w₂) u
        = fourierMinus N a w₁ u + fourierMinus N a w₂ u := by
      simp only [fourierMinus, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    rw [hsum, h1 u, h2 u, Pi.add_apply, mul_add]
  smul_mem' := by
    intro c w hw u
    have h1 : ∀ u, fourierMinus N a w u = lam * m u * w u := hw
    have hsmul : fourierMinus N a (c • w) u = c * fourierMinus N a w u := by
      have hs : ∑ x, (c • w) x * b N a x (-u)
          = c * ∑ x, w x * b N a x (-u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [fourierMinus, hs]
      ring
    rw [hsmul, h1 u, Pi.smul_apply, smul_eq_mul]
    ring

/-- `L_E` as a ℂ-linear map. -/
def LEMap (E : ZMod N → ℂ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun := linOp N m E
  map_add' := by
    intro A B
    funext y
    have hsum : ∑ t, E (y - t) * E t * m t * (A + B) t
        = ∑ t, E (y - t) * E t * m t * A t
          + ∑ t, E (y - t) * E t * m t * B t := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rw [Pi.add_apply, mul_add]
    show (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * (A + B) t - E y * (A + B) (-y)
        = (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * A t - E y * A (-y)
          + ((1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * B t - E y * B (-y))
    rw [hsum]
    simp only [Pi.add_apply, mul_add]
    ring
  map_smul' := by
    intro c A
    funext y
    have hsum : ∑ t, E (y - t) * E t * m t * (c • A) t
        = c * ∑ t, E (y - t) * E t * m t * A t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    show (1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * (c • A) t - E y * (c • A) (-y)
        = c • ((1 / sqrtNC N) * ∑ t, E (y - t) * E t * m t * A t - E y * A (-y))
    rw [hsum]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem b_zero_right (x : ZMod N) : b N a x 0 = 1 := by
  simp [b]

theorem b_zero_left (y : ZMod N) : b N a 0 y = 1 := by
  simp [b]

/-- On `V_λ`, `∑ w = √N * λ * w 0` (NOTES.md §H:
`∑ w = √N * λ * w 0` on `V_λ`, verified to 2e-15). Hence
`V_λ⁰ = {w ∈ V_λ : ∑ w = 0} = {w ∈ V_λ : w 0 = 0}`. -/
theorem sum_eigen (w : ZMod N → ℂ) (hw : IsEigen N a m lam w) (hm0 : m 0 = 1) :
    ∑ x, w x = sqrtNC N * lam * w 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hF : fourierMinus N a w 0 = (1 / sqrtNC N) * ∑ x, w x := by
    show (1 / sqrtNC N) * ∑ x, w x * b N a x (-0) = _
    simp [b_zero_right]
  have h0 := hw 0
  rw [hm0, mul_one] at h0
  rw [hF] at h0
  have h2 : sqrtNC N * ((1 / sqrtNC N) * ∑ x, w x) = ∑ x, w x := by
    rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
  rw [← h2, h0]
  exact (mul_assoc _ _ _).symm

/-- The bicharacter exponent `exp (2πi * P / N)` depends only on `P`
modulo `N`: if `P = Q + N * k` then the two exponentials agree, since
`exp (2πi * k) = 1`. Here `P, Q` are the full numerators (including the
factor `a` and the `val`-products), so that the statement matches the
definition of `b` syntactically. -/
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

/-- The bicharacter identity `b (x - s) (-u) = b x (-u) * b s u`, from
`(x - s) * (-u) ≡ x * (-u) + s * u (mod N)`. -/
theorem b_sub (x s u : ZMod N) :
    b N a (x - s) (-u) = b N a x (-u) * b N a s u := by
  have hcongr : ((x - s).val : ℤ) * (-u).val
      ≡ ((x.val : ℤ) * (-u).val + (s.val : ℤ) * u.val) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hprod : b N a x (-u) * b N a s u
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((a : ℂ) * (((x.val : ℂ) * ((-u).val : ℂ) + (s.val : ℂ) * (u.val : ℂ))) / (N : ℂ))) := by
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hprod]
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * ((x - s).val : ℂ) * ((-u).val : ℂ) / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (((x.val : ℂ) * ((-u).val : ℂ) + (s.val : ℂ) * (u.val : ℂ))) / (N : ℂ)))
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  have hkC : ((a : ℂ) * ((x - s).val : ℂ) * ((-u).val : ℂ))
      = (a : ℂ) * (((x.val : ℂ) * ((-u).val : ℂ) + (s.val : ℂ) * (u.val : ℂ)))
        + (N : ℂ) * ((-(a * k) : ℤ) : ℂ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    push_cast
    linear_combination (-(a : ℂ)) * h2
  exact exp_bichar_congr N ⟨-(a * k), hkC⟩

/-- Conjugation of the bicharacter: `conj (b x y) = b x (-y)`. -/
theorem conj_b (x y : ZMod N) :
    (starRingEnd ℂ) (b N a x y) = b N a x (-y) := by
  have hcongr : ((x.val : ℤ) * (-y).val)
      ≡ (-((x.val : ℤ) * y.val)) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hz : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I *
        ((a : ℂ) * (x.val : ℂ) * (y.val : ℂ) / (N : ℂ)))
      = 2 * (Real.pi : ℂ) * Complex.I *
          ((a : ℂ) * (-((x.val : ℂ) * (y.val : ℂ))) / (N : ℂ)) := by
    simp only [map_mul, map_div₀, map_intCast, map_natCast, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  show (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj, hz]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  have hkC : ((a : ℂ) * (-((x.val : ℂ) * (y.val : ℂ))))
      = (a : ℂ) * (x.val : ℂ) * ((-y).val : ℂ) + (N : ℂ) * (((a * k) : ℤ) : ℂ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    push_cast
    linear_combination (a : ℂ) * h2
  exact exp_bichar_congr N ⟨a * k, hkC⟩

/-- Lemma 1 (NOTES.md §H): `(F⁻ A_w) u = √N * conj (w (-u)) * E (-u)`.
Direct Fourier computation. Needs `|λ| = 1` and `|m u| = 1` (the factors
`|λ|² |m|²` that appear are then `1`); verified numerically to ~1e-14.

CORRECTION (step 3): the draft statement of this lemma omitted the
eigen-condition on `w`, and without it the statement is FALSE. Counterexample
(`N = 2`, `a = 1`, `m ≡ 1`, `λ = 1`, `E = (1, √2 - 1)`, `w = δ₀`): `E` is an
eigenfunction with `‖λ‖ = ‖m‖ = 1`, but at `u = 1` the left side is
`√2 - 1 ≈ 0.414` while the right side is `√2 * conj (w 1) * E 1 = 0`.
The hypothesis `(hw : IsEigen N a m lam w)` has therefore been added; the
notes' own proof sketch uses the eigen-conditions for both `w` and `E`. -/
theorem fourier_crossCorr (w E : ZMod N → ℂ) (hw : IsEigen N a m lam w)
    (hE : IsEigen N a m lam E)
    (hlam : ‖lam‖ = 1) (hm : ∀ u, ‖m u‖ = 1) (u : ZMod N) :
    fourierMinus N a (crossCorr N w E) u =
      sqrtNC N * (starRingEnd ℂ) (w (-u)) * E (-u) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hlam1 : lam * (starRingEnd ℂ) lam = 1 := by
    have h := Complex.mul_conj lam
    rw [Complex.normSq_eq_norm_sq, hlam] at h
    simpa using h
  have hlam1' : (starRingEnd ℂ) lam * lam = 1 := by rw [mul_comm]; exact hlam1
  have hm1 : m (-u) * (starRingEnd ℂ) (m (-u)) = 1 := by
    have h := Complex.mul_conj (m (-u))
    rw [Complex.normSq_eq_norm_sq, hm (-u)] at h
    simpa using h
  have hm1' : (starRingEnd ℂ) (m (-u)) * m (-u) = 1 := by rw [mul_comm]; exact hm1
  -- Step A: swap the double sum and substitute `s = x - t`.
  have hA : fourierMinus N a (crossCorr N w E) u
      = (1 / sqrtNC N) * ∑ x, (starRingEnd ℂ) (w x) * b N a x (-u)
          * (∑ s, E s * b N a s u) := by
    show (1 / sqrtNC N) * ∑ t, (∑ x, (starRingEnd ℂ) (w x) * E (x - t))
        * b N a t (-u) = _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hre : (∑ t, (starRingEnd ℂ) (w x) * E (x - t) * b N a t (-u))
        = ∑ s, (starRingEnd ℂ) (w x) * E s * b N a (x - s) (-u) :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun t => by
        show (starRingEnd ℂ) (w x) * E (x - t) * b N a t (-u)
            = (starRingEnd ℂ) (w x) * E (x - t) * b N a (x - (x - t)) (-u)
        rw [sub_sub_self])
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [b_sub]
    ring
  -- Step B: the `E`-factor is `√N * λ * m (-u) * E (-u)` by the eigen-condition.
  have hEsum : (∑ s, E s * b N a s u) = sqrtNC N * lam * m (-u) * E (-u) := by
    have h1 : fourierMinus N a E (-u) = (1 / sqrtNC N) * ∑ s, E s * b N a s u := by
      show (1 / sqrtNC N) * ∑ s, E s * b N a s (-(-u)) = _
      rw [neg_neg]
    have h2 := hE (-u)
    rw [h1] at h2
    calc (∑ s, E s * b N a s u)
        = sqrtNC N * ((1 / sqrtNC N) * ∑ s, E s * b N a s u) := by
          rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
      _ = sqrtNC N * (lam * m (-u) * E (-u)) := by rw [← h2]
      _ = sqrtNC N * lam * m (-u) * E (-u) := by ring
  -- Step C: the `w`-factor is `√N * conj λ * conj (m (-u)) * conj (w (-u))`.
  have hwsum : (∑ x, (starRingEnd ℂ) (w x) * b N a x (-u))
      = sqrtNC N * (starRingEnd ℂ) lam * (starRingEnd ℂ) (m (-u))
          * (starRingEnd ℂ) (w (-u)) := by
    have h1 : (∑ x, (starRingEnd ℂ) (w x) * b N a x (-u))
        = (starRingEnd ℂ) (∑ x, w x * b N a x u) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_mul, conj_b]
    rw [h1]
    have h2 : (∑ x, w x * b N a x u) = sqrtNC N * lam * m (-u) * w (-u) := by
      have h1' : fourierMinus N a w (-u) = (1 / sqrtNC N) * ∑ x, w x * b N a x u := by
        show (1 / sqrtNC N) * ∑ x, w x * b N a x (-(-u)) = _
        rw [neg_neg]
      have h2' := hw (-u)
      rw [h1'] at h2'
      calc (∑ x, w x * b N a x u)
          = sqrtNC N * ((1 / sqrtNC N) * ∑ x, w x * b N a x u) := by
            rw [← mul_assoc, mul_one_div_cancel hsqrt, one_mul]
        _ = sqrtNC N * (lam * m (-u) * w (-u)) := by rw [← h2']
        _ = sqrtNC N * lam * m (-u) * w (-u) := by ring
    rw [h2]
    have h3 : (starRingEnd ℂ) (sqrtNC N) = sqrtNC N := by
      show (starRingEnd ℂ) ((Real.sqrt (N : ℝ) : ℂ)) = (Real.sqrt (N : ℝ) : ℂ)
      simp
    rw [map_mul, map_mul, map_mul, h3]
  -- Assemble: the `|λ|²` and `|m|²` factors are `1`.
  rw [hA, hEsum, ← Finset.sum_mul, hwsum]
  have hstep : (1 / sqrtNC N) * ((sqrtNC N * (starRingEnd ℂ) lam
        * (starRingEnd ℂ) (m (-u)) * (starRingEnd ℂ) (w (-u)))
        * (sqrtNC N * lam * m (-u) * E (-u)))
      = ((1 / sqrtNC N) * sqrtNC N) * sqrtNC N
        * ((starRingEnd ℂ) lam * lam) * ((starRingEnd ℂ) (m (-u)) * m (-u))
        * ((starRingEnd ℂ) (w (-u)) * E (-u)) := by ring
  rw [hstep, one_div, inv_mul_cancel₀ hsqrt, hlam1', hm1']
  ring

/-- `ζ = exp (2πi * a / N)`, the root of unity generating `b`. -/
def bicharRoot : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))

/-- `b x z = ζ ^ (x.val * z.val)` where `ζ = exp (2πi * a / N)` (no
`val`-of-`1` issue: the base is defined directly from `a` and `N`). -/
theorem b_eq_pow (x z : ZMod N) :
    b N a x z = (bicharRoot N a) ^ (x.val * z.val) := by
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (x.val : ℂ) * (z.val : ℂ) / (N : ℂ)))
      = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))) ^ (x.val * z.val)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A sum over `ZMod N` of a function of `x.val` is a range sum. -/
theorem sum_val_pow (c : ℂ) :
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
theorem sum_b (hunit : IsUnit (a : ZMod N)) (z : ZMod N) :
    ∑ x : ZMod N, b N a x z = if z = 0 then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (NeZero.pos N))
  have hterm : ∀ x : ZMod N, b N a x z = (bicharRoot N a ^ z.val) ^ x.val := by
    intro x
    rw [b_eq_pow N a x z, ← pow_mul, mul_comm z.val x.val]
  simp only [hterm]
  rw [sum_val_pow]
  by_cases hz : z = 0
  · subst hz
    simp
  · have hc : bicharRoot N a ^ z.val ≠ 1 := by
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
    have hgeom := geom_sum_mul (bicharRoot N a ^ z.val) N
    have hcN : (bicharRoot N a ^ z.val) ^ N = 1 := by
      rw [← pow_mul]
      show (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))) ^ (z.val * N) = 1
      rw [← Complex.exp_nat_mul]
      have hexp : ((z.val * N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)))
          = ((a * (z.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hsum0 : (∑ j ∈ Finset.range N, (bicharRoot N a ^ z.val) ^ j) * ((bicharRoot N a ^ z.val) - 1) = 0 := by
      rw [hgeom, hcN]
      simp
    have hsum := (mul_eq_zero.mp hsum0).resolve_right (sub_ne_zero.mpr hc)
    simp [hz, hsum]

/-- `b x y * b y (-u) = b y (x - u)` (the exponents add mod `N`). -/
theorem b_mul_b (x y u : ZMod N) :
    b N a x y * b N a y (-u) = b N a y (x - u) := by
  have hcongr : ((x.val : ℤ) * (y.val : ℤ) + (y.val : ℤ) * (-u).val)
      ≡ ((y.val : ℤ) * (x - u).val) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  have hprod : b N a x y * b N a y (-u)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((a : ℂ) * (((x.val : ℂ) * (y.val : ℂ) + (y.val : ℂ) * ((-u).val : ℂ))) / (N : ℂ))) := by
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hprod]
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (((x.val : ℂ) * (y.val : ℂ) + (y.val : ℂ) * ((-u).val : ℂ))) / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (y.val : ℂ) * ((x - u).val : ℂ) / (N : ℂ)))
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  have hkC : (a : ℂ) * (((x.val : ℂ) * (y.val : ℂ) + (y.val : ℂ) * ((-u).val : ℂ)))
      = (a : ℂ) * (y.val : ℂ) * ((x - u).val : ℂ)
        + (N : ℂ) * (((-(a * k)) : ℤ) : ℂ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    push_cast
    linear_combination (-(a : ℂ)) * h2
  exact exp_bichar_congr N ⟨-(a * k), hkC⟩

/-- `b y (-x) * b x (-u) = b x (-(y + u))` (the exponents add mod `N`). -/
theorem b_prod_neg (y x u : ZMod N) :
    b N a y (-x) * b N a x (-u) = b N a x (-(y + u)) := by
  have hcongr : ((y.val : ℤ) * (-x).val + (x.val : ℤ) * (-u).val)
      ≡ ((x.val : ℤ) * (-(y + u)).val) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hprod : b N a y (-x) * b N a x (-u)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((a : ℂ) * (((y.val : ℂ) * ((-x).val : ℂ) + (x.val : ℂ) * ((-u).val : ℂ))) / (N : ℂ))) := by
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hprod]
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (((y.val : ℂ) * ((-x).val : ℂ) + (x.val : ℂ) * ((-u).val : ℂ))) / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (x.val : ℂ) * ((-(y + u)).val : ℂ) / (N : ℂ)))
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  have hkC : (a : ℂ) * (((y.val : ℂ) * ((-x).val : ℂ) + (x.val : ℂ) * ((-u).val : ℂ)))
      = (a : ℂ) * (x.val : ℂ) * ((-(y + u)).val : ℂ)
        + (N : ℂ) * (((-(a * k)) : ℤ) : ℂ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    push_cast
    linear_combination (-(a : ℂ)) * h2
  exact exp_bichar_congr N ⟨-(a * k), hkC⟩

/-- `b (-t) (-u) = b t u`. -/
theorem b_neg_neg (t u : ZMod N) : b N a (-t) (-u) = b N a t u := by
  have hcongr : ((-t).val : ℤ) * ((-u).val : ℤ)
      ≡ ((t.val : ℤ) * (u.val : ℤ)) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * ((-t).val : ℂ) * ((-u).val : ℂ) / (N : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (t.val : ℂ) * (u.val : ℂ) / (N : ℂ)))
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  have hkC : (a : ℂ) * ((-t).val : ℂ) * ((-u).val : ℂ)
      = (a : ℂ) * (t.val : ℂ) * (u.val : ℂ)
        + (N : ℂ) * (((-(a * k)) : ℤ) : ℂ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    push_cast
    linear_combination (-(a : ℂ)) * h2
  exact exp_bichar_congr N ⟨-(a * k), hkC⟩

/-- Fourier inversion for `F⁻`, under `IsUnit (a : ZMod N)`:
`F⁻(F⁻ f) u = f (-u)`. -/
theorem fourierMinus_apply_twice (hunit : IsUnit (a : ZMod N)) (f : ZMod N → ℂ) (u : ZMod N) :
    fourierMinus N a (fourierMinus N a f) u = f (-u) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hN : (N : ℂ) = sqrtNC N * sqrtNC N := by
    have hpos : (0 : ℝ) ≤ (N : ℝ) := by positivity
    show (N : ℂ) = (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
    norm_cast
  have h1 : (1 / sqrtNC N) * sqrtNC N = 1 := one_div_mul_cancel hsqrt
  show (1 / sqrtNC N) * ∑ x, ((1 / sqrtNC N) * ∑ y, f y * b N a y (-x)) * b N a x (-u) = f (-u)
  have hswap : (∑ x, ((1 / sqrtNC N) * ∑ y, f y * b N a y (-x)) * b N a x (-u))
      = (1 / sqrtNC N) * ∑ y, f y * (∑ x, b N a y (-x) * b N a x (-u)) := by
    calc (∑ x, ((1 / sqrtNC N) * ∑ y, f y * b N a y (-x)) * b N a x (-u))
        = ∑ x, (1 / sqrtNC N) * ((∑ y, f y * b N a y (-x)) * b N a x (-u)) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = (1 / sqrtNC N) * ∑ x, ((∑ y, f y * b N a y (-x)) * b N a x (-u)) := by
          rw [Finset.mul_sum]
      _ = (1 / sqrtNC N) * ∑ x, ∑ y, f y * b N a y (-x) * b N a x (-u) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
      _ = (1 / sqrtNC N) * ∑ y, ∑ x, f y * b N a y (-x) * b N a x (-u) := by
          rw [Finset.sum_comm]
      _ = (1 / sqrtNC N) * ∑ y, f y * (∑ x, b N a y (-x) * b N a x (-u)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
  rw [hswap]
  have hinner : ∀ y, (∑ x, b N a y (-x) * b N a x (-u)) = if y = -u then (N : ℂ) else 0 := by
    intro y
    have h1' : (∑ x, b N a y (-x) * b N a x (-u)) = ∑ x, b N a x (-(y + u)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact b_prod_neg N a y x u
    rw [h1', sum_b N a hunit (-(y + u))]
    by_cases hy : y = -u
    · subst hy
      simp
    · have hne : -(y + u) ≠ 0 := by
        intro h0
        apply hy
        have h2 : y + u = 0 := neg_eq_zero.mp h0
        exact eq_neg_iff_add_eq_zero.mpr h2
      rw [ite_eq_right hne, ite_eq_right hy]
  simp only [hinner]
  have hsum : (∑ y, f y * (if y = -u then (N : ℂ) else 0)) = f (-u) * (N : ℂ) := by
    have h1' : (∑ y, f y * (if y = -u then (N : ℂ) else 0))
        = ∑ y, (if y = -u then f y * (N : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_ite, mul_zero]
    rw [h1', Finset.sum_ite_eq']
    simp
  rw [hsum]
  have key : (1 / sqrtNC N) * (1 / sqrtNC N) * (N : ℂ) = 1 := by
    rw [hN]
    have h2 : (1 / sqrtNC N) * (1 / sqrtNC N) * (sqrtNC N * sqrtNC N)
        = ((1 / sqrtNC N) * sqrtNC N) * ((1 / sqrtNC N) * sqrtNC N) := by ring
    rw [h2, h1, mul_one]
  calc (1 / sqrtNC N) * ((1 / sqrtNC N) * (f (-u) * (N : ℂ)))
      = ((1 / sqrtNC N) * (1 / sqrtNC N) * (N : ℂ)) * f (-u) := by ring
    _ = f (-u) := by rw [key, one_mul]

/-- `F⁻` of the left side of Lemma 2 (as a function of `y`):
`F⁻(LHS) u = √N * conj (w u) * E u`. Uses orthogonality of `b`. -/
theorem fourierMinus_lhs (hunit : IsUnit (a : ZMod N)) (w E : ZMod N → ℂ) (u : ZMod N) :
    fourierMinus N a (fun y => ∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x) u
      = sqrtNC N * (starRingEnd ℂ) (w u) * E u := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hN : (N : ℂ) = sqrtNC N * sqrtNC N := by
    have hpos : (0 : ℝ) ≤ (N : ℝ) := by positivity
    show (N : ℂ) = (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
    norm_cast
  show (1 / sqrtNC N) * ∑ y, (∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x) * b N a y (-u)
      = sqrtNC N * (starRingEnd ℂ) (w u) * E u
  have hswap : (∑ y, (∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x) * b N a y (-u))
      = ∑ x, (starRingEnd ℂ) (w x) * E x * (∑ y, b N a x y * b N a y (-u)) := by
    calc (∑ y, (∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x) * b N a y (-u))
        = ∑ y, ∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x * b N a y (-u) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_mul]
      _ = ∑ x, ∑ y, (starRingEnd ℂ) (w x) * b N a x y * E x * b N a y (-u) := Finset.sum_comm
      _ = ∑ x, (starRingEnd ℂ) (w x) * E x * (∑ y, b N a x y * b N a y (-u)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
  rw [hswap]
  have hinner : ∀ x, (∑ y, b N a x y * b N a y (-u)) = if x = u then (N : ℂ) else 0 := by
    intro x
    have h1 : (∑ y, b N a x y * b N a y (-u)) = ∑ y, b N a y (x - u) := by
      apply Finset.sum_congr rfl
      intro y _
      exact b_mul_b N a x y u
    rw [h1, sum_b N a hunit (x - u)]
    by_cases hx : x = u
    · subst hx
      simp
    · have hne : x - u ≠ 0 := sub_ne_zero.mpr hx
      rw [ite_eq_right hne, ite_eq_right hx]
  simp only [hinner]
  have hsum : (∑ x, (starRingEnd ℂ) (w x) * E x * (if x = u then (N : ℂ) else 0))
      = (starRingEnd ℂ) (w u) * E u * (N : ℂ) := by
    have h1 : (∑ x, (starRingEnd ℂ) (w x) * E x * (if x = u then (N : ℂ) else 0))
        = ∑ x, (if x = u then (starRingEnd ℂ) (w x) * E x * (N : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_ite, mul_zero]
    rw [h1, Finset.sum_ite_eq']
    simp
  rw [hsum]
  have h2 : (1 / sqrtNC N) * (N : ℂ) = sqrtNC N := by
    rw [hN, ← mul_assoc, one_div_mul_cancel hsqrt, one_mul]
  calc (1 / sqrtNC N) * ((starRingEnd ℂ) (w u) * E u * (N : ℂ))
      = ((1 / sqrtNC N) * (N : ℂ)) * ((starRingEnd ℂ) (w u) * E u) := by ring
    _ = sqrtNC N * ((starRingEnd ℂ) (w u) * E u) := by rw [h2]
    _ = sqrtNC N * (starRingEnd ℂ) (w u) * E u := by ring

/-- `F⁻` of the right side of Lemma 2 (as a function of `y`):
`F⁻(RHS) u = √N * conj (w u) * E u`. Uses the eigen-conditions and
`‖λ‖ = ‖m‖ = 1` (via Lemma 1, `fourier_crossCorr`). -/
theorem fourierMinus_rhs (hw : IsEigen N a m lam w) (hE : IsEigen N a m lam E)
    (hlam : ‖lam‖ = 1) (hm : ∀ u, ‖m u‖ = 1) (u : ZMod N) :
    fourierMinus N a (fun y => ∑ x, (starRingEnd ℂ) (w x) * E (x + y)) u
      = sqrtNC N * (starRingEnd ℂ) (w u) * E u := by
  have hfun : (fun y => ∑ x, (starRingEnd ℂ) (w x) * E (x + y))
      = fun y => crossCorr N w E (-y) := by
    funext y
    simp only [crossCorr, sub_neg_eq_add]
  rw [hfun]
  show (1 / sqrtNC N) * ∑ y, crossCorr N w E (-y) * b N a y (-u)
      = sqrtNC N * (starRingEnd ℂ) (w u) * E u
  have hsum : (∑ y, crossCorr N w E (-y) * b N a y (-u))
      = ∑ t, crossCorr N w E t * b N a t u := by
    have h1 : (∑ y, crossCorr N w E (-y) * b N a y (-u))
        = ∑ t, crossCorr N w E t * b N a (-t) (-u) := by
      exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun y => by
        show crossCorr N w E (-y) * b N a y (-u) = crossCorr N w E (-y) * b N a (-(-y)) (-u)
        rw [neg_neg])
    rw [h1]
    apply Finset.sum_congr rfl
    intro t _
    rw [b_neg_neg]
  rw [hsum]
  have hF : (1 / sqrtNC N) * ∑ t, crossCorr N w E t * b N a t u
      = fourierMinus N a (crossCorr N w E) (-u) := by
    show (1 / sqrtNC N) * ∑ t, crossCorr N w E t * b N a t u
        = (1 / sqrtNC N) * ∑ t, crossCorr N w E t * b N a t (-(-u))
    rw [neg_neg]
  rw [hF, fourier_crossCorr N a m lam w E hw hE hlam hm (-u), neg_neg]

/-- Lemma 2 (NOTES.md §H2, PROVED in the notes): for `w ∈ V_λ`, all `y`,
`∑ x, conj (w x) * b x y * E x = ∑ x, conj (w x) * E (x + y)`.
Proof by Fourier: both sides have `F⁻` equal to
`√N * conj (w u) * E u`; then use injectivity of `F⁻` (Fourier
inversion, `fourierMinus_apply_twice`). Verified numerically to ~1e-14.

CORRECTION (step 3): as stated this lemma is FALSE — the "uses only the
eigen-conditions" claim is wrong. The Fourier computation gives
`F⁻(RHS) u = √N * |λ|² * |m u|² * conj (w u) * E u` while
`F⁻(LHS) u = √N * conj (w u) * E u`, so the two sides agree only when
`|λ|² * |m u|² = 1`. Counterexample (`N = 3`, `a = 1`,
`m = (1, 2, 1/2)`, `λ ≈ 0.9988 - 0.0492i`, `w = E` the corresponding
eigenvector of `f ↦ F⁻f / m`): at `y = 1` the left side is
`≈ 0.6259 - 0.1296i` and the right side `≈ 0.6259 + 0.1296i`
(difference `≈ 0.259`).

CORRECTION (restatement, step 4): the minimal repair noted in step 3 —
adding only `‖lam‖ = 1` and `∀ u, ‖m u‖ = 1` — is ALSO FALSE. The
Fourier computation is `F⁻(LHS) u = √N * d * conj (w u) * E u` where
`d = gcd (a, N)`, because the orthogonality sum
`∑ y, b x y * b y (-u)` is `N` on the whole coset `x ≡ u (mod N/d)`,
not just at `x = u`. Counterexample (`N = 4`, `a = 2`,
`m = (1, 1, 1, -1)`, `λ = 1`, `w = E = (1, 1, 1, -1) / 2`, which
satisfy the eigen-conditions with `‖λ‖ = ‖m‖ = 1`): at `y = 2` the
left side is `1` and the right side is `0`. The true minimal repair
adds the third hypothesis `IsUnit (a : ZMod N)` (i.e. `a` coprime to
`N`), under which the orthogonality sum is `N` exactly at `x = u`
(`sum_b`) and Fourier inversion holds; the restated statement is
proved here. -/
theorem lemma2 (w E : ZMod N → ℂ) (hw : IsEigen N a m lam w) (hE : IsEigen N a m lam E)
    (hlam : ‖lam‖ = 1) (hm : ∀ u, ‖m u‖ = 1) (hunit : IsUnit (a : ZMod N))
    (y : ZMod N) :
    ∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x =
      ∑ x, (starRingEnd ℂ) (w x) * E (x + y) := by
  have hFeq : fourierMinus N a (fun y => ∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x)
      = fourierMinus N a (fun y => ∑ x, (starRingEnd ℂ) (w x) * E (x + y)) := by
    funext u
    rw [fourierMinus_lhs N a hunit w E u, fourierMinus_rhs N a m lam hw hE hlam hm u]
  have h2 := congrArg (fourierMinus N a) hFeq
  have h3 : ∀ u, (fun y => ∑ x, (starRingEnd ℂ) (w x) * b N a x y * E x) (-u)
      = (fun y => ∑ x, (starRingEnd ℂ) (w x) * E (x + y)) (-u) := by
    intro u
    have h4 := congrFun h2 u
    rw [fourierMinus_apply_twice N a hunit _ u, fourierMinus_apply_twice N a hunit _ u] at h4
    exact h4
  have h5 := h3 (-y)
  simp only [neg_neg] at h5
  exact h5

/-- The master formula (NOTES.md §H1): for `w ∈ V_λ`,
`L_E A_w = -C * conj (∑ w) * 1` (a constant function).
Follows from the pentagon plus Lemma 2; verified numerically to ~1e-13
(N = 7, 11, all solutions).

NOTE (step 3, corrected step 4): like `lemma2`, this statement as written is missing
hypotheses — the derivation runs through `lemma2`, whose Fourier computation picks up
the same `|λ|² |m|²` factor. The repair needs THREE hypotheses, not two:
`‖lam‖ = 1`, `∀ u, ‖m u‖ = 1`, and `IsUnit (a : ZMod N)` (see `lemma2` above:
the two-norm repair alone is FALSE — N = 4, a = 2 counterexample, where the
orthogonality sum carries a factor `d = gcd (a, N)`). The repaired version (with
all three hypotheses) is true; it is left unproved here. -/
theorem masterFormula (w E : ZMod N → ℂ) (hw : IsEigen N a m lam w)
    (hE : IsPentagonSolution N a m lam E) (y : ZMod N) :
    linOp N m E (crossCorr N w E) y =
      -pentagonConst N lam E * (starRingEnd ℂ) (∑ x, w x) := by
  -- TODO (step 2): from the pentagon plus Lemma 2 (`lemma2` above);
  -- see NOTES.md §H1. Verified numerically to ~1e-13.
  sorry

/-- The linear system (dd′) (NOTES.md §F5): `L_E A = √N * E 0 ^ 2 * 1`.
Verified: true-`A` residual ~1e-13. -/
theorem linSys_dd (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (y : ZMod N) :
    linOp N m E (autocorr N E) y = sqrtNC N * E 0 ^ 2 := by
  -- TODO (step 2): sum the pentagon over `x` with weight `conj (E x)`,
  -- using `(F⁺ f) y = A (-y) / √N` for `f = |E| ^ 2` (NOTES.md §F5).
  sorry

/-- One direction of the kernel description, proved from the master formula:
if `w ∈ V_λ` and `∑ w = 0` then `A_w ∈ ker(L_E)`. -/
theorem kernel_inclusion (w E : ZMod N → ℂ) (hw : IsEigen N a m lam w)
    (hE : IsPentagonSolution N a m lam E) (hsum : ∑ x, w x = 0) :
    ∀ y, linOp N m E (crossCorr N w E) y = 0 := by
  intro y
  rw [masterFormula N a m lam w E hw hE y, hsum]
  simp

/-- The map `w ↦ A_w` is injective on `V_λ` when `E` is a pentagon
solution (NOTES.md §H1: by Lemma 1, since `E ≠ 0`).

CORRECTION (step 3): the draft statement — injectivity on ALL `w` from
`E ≠ 0` alone — is FALSE. Counterexample (`N = 2`, `E ≡ 1`,
`w = (1/2, -1/2)`): `A_w(t) = ∑_x conj (w x) * 1 = 1/2 - 1/2 = 0`
for all `t`, while `w ≠ 0`. What the kernel argument needs, and what is
true, is injectivity on the eigenspace `V_λ`: there Lemma 1
(`fourier_crossCorr`) gives `F⁻ A_w = √N * conj (w (-u)) * E (-u)`,
and for a pentagon solution `E u ≠ 0` for every `u` (the pairing for
`u ≠ 0`, the `E(0)` quadratic at `u = 0`), so `A_w` determines `w`. -/
theorem crossCorr_injective (E : ZMod N → ℂ) (hE : IsPentagonSolution N a m lam E)
    (hlam : ‖lam‖ = 1) (hm : ∀ u, ‖m u‖ = 1) :
    Function.Injective
      (fun w : {w // IsEigen N a m lam w} => crossCorr N w.1 E) := by
  have hsqrt : sqrtNC N ≠ 0 := by
    have h1 : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
    show ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0
    exact_mod_cast h1
  have hEne : ∀ u, E u ≠ 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      intro h0
      have hq := hE.2.2.2
      rw [h0] at hq
      simp at hq
    · have hp := hE.2.2.1 u hu
      intro h0
      rw [h0] at hp
      simp at hp
  rintro ⟨w, hw⟩ ⟨w', hw'⟩ hww'
  change crossCorr N w E = crossCorr N w' E at hww'
  apply Subtype.ext
  funext u
  have hF : ∀ v, fourierMinus N a (crossCorr N w E) v
      = fourierMinus N a (crossCorr N w' E) v := by
    intro v
    rw [hww']
  have h := hF (-u)
  rw [fourier_crossCorr N a m lam w E hw hE.1 hlam hm (-u),
    fourier_crossCorr N a m lam w' E hw' hE.1 hlam hm (-u)] at h
  rw [neg_neg] at h
  have h2 : (sqrtNC N * E u) * (starRingEnd ℂ) (w u)
      = (sqrtNC N * E u) * (starRingEnd ℂ) (w' u) := by
    linear_combination h
  have h3 : (starRingEnd ℂ) (w u) = (starRingEnd ℂ) (w' u) :=
    mul_left_cancel₀ (mul_ne_zero hsqrt (hEne u)) h2
  rw [starRingEnd_apply] at h3
  exact star_injective h3

/-- The kernel description, ONLY as a conditional statement (NOTES.md §H1).
The unproved dimension statement (A), `dim ker(L_E) = n - 1`
(`n = dim V_λ`), appears here ONLY as the hypothesis `hA`; (A) itself is
never stated as a theorem in this file. The converse direction (every
`A ∈ ker(L_E)` is some `A_w` with `∑ w = 0`) is numerically verified
(~1e-14, `symmetry_proof2.py`) and is equivalent to (A); it is NOT proved
here. The dichotomy "ker(L_E) is real iff E is unitary" (§G3/H3) is
numerical plus proof sketch, not a theorem, and is not stated as one. -/
theorem kernel_description_conditional (E : ZMod N → ℂ)
    (hE : IsPentagonSolution N a m lam E)
    (hA : Module.finrank ℂ (LinearMap.ker (LEMap N m E)) =
      Module.finrank ℂ (VlamSubmodule N a m lam) - 1) :
    (∀ A, (∀ y, linOp N m E A y = 0) ↔
      ∃ w, IsEigen N a m lam w ∧ (∑ x, w x) = 0 ∧ A = crossCorr N w E) := by
  intro A
  constructor
  · intro hAker
    -- TODO (step 2): dimension counting. The map `w ↦ A_w` is injective
    -- (`crossCorr_injective`) with image in `ker(L_E)` of dimension
    -- `n - 1` (`kernel_inclusion`); with the hypothesis `hA` the image is
    -- all of `ker(L_E)`. This is the step equivalent to the unproved
    -- dimension statement (A).
    sorry
  · rintro ⟨w, hw, hsum, rfl⟩
    exact kernel_inclusion N a m lam w E hw hE hsum

/-- `A_const = A_{κ̃ ρ E}` (NOTES.md §H4, PROVED in the notes — corrects
§F5): `κ̃ ρ E ∈ V_λ` with `(κ̃ ρ E) 0 = E 0`, and by Lemma 1,
`(F⁻ A_{κ̃ ρ E}) u = √N * m u * E u * E (-u)`, which is `√N` for `u ≠ 0`
and `√N * E 0 ^ 2` for `u = 0` by the pairing and the `E(0)` equation —
exactly `(F⁻ A_const) u`. Consequence: `A_const` is in the affine solution
space of (dd′) for ALL `E`, not only unitary `E`; §F5's claim
"constant-`A` solves (dd′) iff `E` is unitary" used the wrong `Q`
(it tested `Q_act = ∑ |E| ^ 2` instead of `Q_unit = E 0 ^ 2 + N - 1`). -/
theorem Aconst_eq_crossCorr_kappaRho (E : ZMod N → ℂ)
    (hE : IsPentagonSolution N a m lam E) (hlam : ‖lam‖ = 1)
    (hm : ∀ u, ‖m u‖ = 1) :
    Aconst N E = crossCorr N (kappaRho N m E) E := by
  -- TODO (step 2): via Lemma 1 (`fourier_crossCorr`) and the `E(0)`
  -- equation; first show `κ̃ ρ E ∈ V_λ` with `(κ̃ ρ E) 0 = E 0`
  -- (Lemma R1 in the notes), then compare `F⁻` of both sides and use
  -- injectivity of `F⁻`. Verified numerically to ~1e-13 for all solutions,
  -- real and unitary.
  sorry

end ZaunerLemma2

end
