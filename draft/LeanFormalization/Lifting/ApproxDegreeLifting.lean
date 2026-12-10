import LeanFormalization.Lifting.FourierCube
import LeanFormalization.Lifting.DualPolynomial
import LeanFormalization.Lifting.PatternMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lifting/ApproxDegreeLifting.lean

Assembly of Sherstov's pattern-matrix lifting theorem (ECCC TR07-100,
Thm 5.1 / Thm 1.2, §5) from the verified pieces in `FourierCube.lean`,
`DualPolynomial.lean` and `PatternMatrix.lean`.

Sherstov's statement: for `F` the `(n,t,f)`-pattern matrix with
`d = deg_{1/3}(f)`, `Q_{1/5}(F) ≥ Q*(F) ≥ (d/4)·log₂(n/t) − 2`.
The proof (§5): a dual polynomial `ψ` for `f* = (−1)^f` gives the
witness pattern matrix `K` with `‖K‖₁ = 1` (5.4) and
`⟨K, M⟩ > 2/3`, spectral bound (5.6)
`‖K‖ ≤ 2^{-(n+t)/2}·(n/t)^{-(t+d)/2}`, and the discrepancy method
(Thm 2.4) with the protocol-factorisation bound (Thm 2.3) gives the
lower bound.

## Honest weakening (carried, not hidden)

The verified sum-form spectral bound (`patternMatrix_spectral_bound`)
loses a factor `2^t` against Sherstov's max-form (5.6): with the sharp
per-coefficient bound `|φ̂_K(S)| ≤ 2^{-n-t}·m^{-t}` the assembly below
gets `‖K‖ ≤ 2^{-(n-t)/2}·m^{-(t+d)/2}`, NOT
`2^{-(n+t)/2}·m^{-(t+d)/2}`. Carried through the discrepancy step this
costs an explicit `−t/2` in the final bound. The main theorem below
therefore concludes

  `(d/4)·log₂ m − t/2 − 2 ≤ c`

NOT Sherstov's exact `(d/4)·log₂(n/t) − 2`. The max form of Thm 4.3
(and hence Sherstov's exact (5.6) and exact Thm 5.1) stays OPEN here;
it needs a Bessel / projection argument on top of the orthogonality
in `PatternMatrix.lean`.

## What is conditional

The quantum-protocol → factorisation step (Sherstov Thm 2.3) is NOT
formalised here — it needs quantum mechanics. In the main theorem it
enters as an explicit HYPOTHESIS: the matrix `Π` has a factorisation
with Frobenius bounds `a = 2^c·√(2^{t·m})`,
`b = 2^c·√(m^t·2^t)`, and entrywise approximates the sign matrix.
Likewise the entrywise-error hypothesis is the formal content of
"a protocol computes the 0/1 function with error ≤ 1/5". Everything
else — fibre counting, the witness `K`, the discrepancy lemma, and the
logarithmic algebra — is proved unconditionally in this file.

Conventions: `n = t·m` (rows `x : Fin t → Fin m → Bool`, columns
`(V, w)`, `V : Fin t → Fin m`, `w : Fin t → Bool`), `m = n/t` is the
block size. `K` is the pattern matrix of
`φ_K z = 2^{-n}·m^{-t}·ψ z`, written with `zpow` factors
`(2:ℝ)^(-((t*m : ℤ))) * (m:ℝ)^(-(t : ℤ)) * ψ z`; for `m ≥ 1` this is
the positive real number `2^{-n}·m^{-t}`. Spectral bounds are stated
in the `Real.sqrt` form used by `PatternMatrix.lean`, which is
equivalent to the half-integer-power form
`2^{-(n-t)/2}·m^{-(t+d)/2}` (see the comment at `witness_bilinear`).
-/

namespace Lifting

/-! ### 1. Fibre counting -/

/-- The fibre of the projection `x ↦ x|_V ⊕ w` over a fixed `z` is
identified with the free coordinates: the coordinates `(j, k)` with
`k ≠ V j` are free, and the coordinates `(j, V j)` are forced to
`xor (z j) (w j)`. -/
private noncomputable def fiberEquiv {t m : ℕ} (V : Fin t → Fin m) (w : Fin t → Bool) :
    (Fin t → Fin m → Bool) ≃ (Fin t → Bool) × (∀ j, ∀ k : Fin m, k ≠ V j → Bool) where
  toFun x := (fun j => xor (x j (V j)) (w j), fun j k _ => x j k)
  invFun p j k := if h : k = V j then xor (p.1 j) (w j) else p.2 j k h
  left_inv x := by
    funext j k
    by_cases h : k = V j
    · subst h
      simp only [dif_pos rfl]
      cases hx : x j (V j) <;> cases hw : w j <;> simp [hx, hw]
    · simp only [dif_neg h]
  right_inv p := by
    apply Prod.ext
    · funext j
      simp only [dif_pos rfl]
      cases hz : p.1 j <;> cases hw : w j <;> simp [hz, hw]
    · funext j k hk
      simp only [dif_neg hk]

/-- The free-coordinate type has card `2 ^ (t·m − t)`: each of the `t`
blocks contributes `m − 1` free coordinates. -/
private theorem card_free {t m : ℕ} (V : Fin t → Fin m) (hm : 1 ≤ m) :
    Fintype.card (∀ j, ∀ k : Fin m, k ≠ V j → Bool) = 2 ^ (t * m - t) := by
  have h1 : ∀ j : Fin t,
      Fintype.card (∀ k : Fin m, k ≠ V j → Bool) = 2 ^ (m - 1) := by
    intro j
    have hsub : Fintype.card {k : Fin m // k ≠ V j} = m - 1 := by
      have hcompl := Fintype.card_subtype_compl (α := Fin m) (p := fun k => k = V j)
      have hone : Fintype.card {k : Fin m // k = V j} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨V j, rfl⟩, fun ⟨k, hk⟩ => Subtype.ext hk⟩
      rw [hone] at hcompl
      simp only [Fintype.card_fin] at hcompl
      omega
    have e : (∀ k : Fin m, k ≠ V j → Bool) ≃ (∀ k : {k : Fin m // k ≠ V j}, Bool) := {
      toFun f := fun ⟨k, hk⟩ => f k hk
      invFun g := fun k hk => g ⟨k, hk⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    rw [Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      hsub, Fintype.card_bool]
  rw [Fintype.card_pi]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul]
  congr 1
  rw [Nat.sub_mul, one_mul, mul_comm m t]

/-- Fibre counting for the pattern-matrix projection: for fixed
`(V, w)`, each `z` is hit exactly `2 ^ (t·m − t)` times. -/
theorem sum_patternMatrix_fiber {t m : ℕ} (h : (Fin t → Bool) → ℝ)
    (V : Fin t → Fin m) (w : Fin t → Bool) :
    ∑ x : Fin t → Fin m → Bool, h (fun j => xor (x j (V j)) (w j))
      = (2 : ℝ) ^ (t * m - t) * ∑ z : Fin t → Bool, h z := by
  by_cases hm0 : m = 0
  · subst hm0
    by_cases ht0 : t = 0
    · subst ht0
      simp
      congr 1
      funext j
      exact Fin.elim0 j
    · exfalso
      exact (V ⟨0, Nat.pos_of_ne_zero ht0⟩).elim0
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hsum : ∑ x : Fin t → Fin m → Bool, h (fun j => xor (x j (V j)) (w j))
        = ∑ p : (Fin t → Bool) × (∀ j, ∀ k : Fin m, k ≠ V j → Bool), h p.1 := by
      apply Fintype.sum_equiv (fiberEquiv V w)
      intro x
      rfl
    have hcard : (Fintype.card (∀ j, ∀ k : Fin m, k ≠ V j → Bool) : ℝ)
        = (2 : ℝ) ^ (t * m - t) := by
      rw [card_free V hm, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [← Finset.mul_sum]

/-! ### 3. Factorisation / discrepancy lemma (general) -/

/-- Discrepancy against a factored matrix: if `K` has bilinear bound
`C` and `Π` factors as `∑ i, A x i * B y i` with Frobenius bounds
`a, b`, then `|⟨K, Π⟩| ≤ C·a·b`. The proof is Cauchy–Schwarz over
the factor index `i`, after applying the bilinear bound to each
`i`-th column pair. -/
theorem inner_K_factor_le {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    {K : X → Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ u : X → ℝ, ∀ v : Y → ℝ,
      |∑ x, ∑ y, u x * K x y * v y| ≤ C * l2norm u * l2norm v)
    {Pm : X → Y → ℝ} {A : X → ι → ℝ} {B : Y → ι → ℝ} {a b : ℝ}
    (hPm : ∀ x y, Pm x y = ∑ i, A x i * B y i)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∑ x, ∑ i, (A x i) ^ 2 ≤ a ^ 2)
    (hB : ∑ y, ∑ i, (B y i) ^ 2 ≤ b ^ 2) :
    |∑ x, ∑ y, K x y * Pm x y| ≤ C * a * b := by
  have hswap : (∑ x, ∑ y, K x y * Pm x y)
      = ∑ i, ∑ x, ∑ y, K x y * (A x i * B y i) := by
    calc (∑ x, ∑ y, K x y * Pm x y)
        = ∑ x, ∑ y, ∑ i, K x y * (A x i * B y i) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          rw [hPm x y, Finset.mul_sum]
      _ = ∑ y, ∑ x, ∑ i, K x y * (A x i * B y i) := Finset.sum_comm
      _ = ∑ y, ∑ i, ∑ x, K x y * (A x i * B y i) := by
          apply Finset.sum_congr rfl; intro y _
          exact Finset.sum_comm
      _ = ∑ i, ∑ y, ∑ x, K x y * (A x i * B y i) := Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, K x y * (A x i * B y i) := by
          apply Finset.sum_congr rfl; intro i _
          exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ i : ι,
      |∑ x, ∑ y, K x y * (A x i * B y i)|
        ≤ C * l2norm (fun x => A x i) * l2norm (fun y => B y i) := by
    intro i
    have h := hK (fun x => A x i) (fun y => B y i)
    have heq : (∑ x, ∑ y, K x y * (A x i * B y i))
        = ∑ x, ∑ y, (fun x => A x i) x * K x y * (fun y => B y i) y := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    rw [heq]
    exact h
  have hsum1 : |∑ i, ∑ x, ∑ y, K x y * (A x i * B y i)|
      ≤ ∑ i, C * l2norm (fun x => A x i) * l2norm (fun y => B y i) := by
    calc |∑ i, ∑ x, ∑ y, K x y * (A x i * B y i)|
        ≤ ∑ i, |∑ x, ∑ y, K x y * (A x i * B y i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, C * l2norm (fun x => A x i) * l2norm (fun y => B y i) := by
          apply Finset.sum_le_sum; intro i _
          exact hterm i
  have hsum2 : (∑ i, C * l2norm (fun x => A x i) * l2norm (fun y => B y i))
      = C * ∑ i, l2norm (fun x => A x i) * l2norm (fun y => B y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => l2norm (fun x => A x i)) (fun i => l2norm (fun y => B y i))
  have hnormA : (∑ i, (l2norm (fun x => A x i)) ^ 2) = ∑ x, ∑ i, (A x i) ^ 2 := by
    have h : ∀ i : ι, (l2norm (fun x => A x i)) ^ 2 = ∑ x, (A x i) ^ 2 := by
      intro i
      exact Real.sq_sqrt (Finset.sum_nonneg (fun x _ => sq_nonneg _))
    rw [Finset.sum_congr rfl (fun i _ => h i)]
    exact Finset.sum_comm
  have hnormB : (∑ i, (l2norm (fun y => B y i)) ^ 2) = ∑ y, ∑ i, (B y i) ^ 2 := by
    have h : ∀ i : ι, (l2norm (fun y => B y i)) ^ 2 = ∑ y, (B y i) ^ 2 := by
      intro i
      exact Real.sq_sqrt (Finset.sum_nonneg (fun y _ => sq_nonneg _))
    rw [Finset.sum_congr rfl (fun i _ => h i)]
    exact Finset.sum_comm
  have hcs2 : (∑ i, l2norm (fun x => A x i) * l2norm (fun y => B y i))
      ≤ a * b := by
    have hle : (∑ i, l2norm (fun x => A x i) * l2norm (fun y => B y i))
        ≤ Real.sqrt ((∑ i, (l2norm (fun x => A x i)) ^ 2)
            * (∑ i, (l2norm (fun y => B y i)) ^ 2)) := by
      have hSnn : (0 : ℝ) ≤ ∑ i, l2norm (fun x => A x i) * l2norm (fun y => B y i) :=
        Finset.sum_nonneg (fun i _ =>
          mul_nonneg (l2norm_nonneg _) (l2norm_nonneg _))
      rw [← Real.sqrt_sq hSnn]
      exact Real.sqrt_le_sqrt hcs
    rw [hnormA, hnormB] at hle
    have hle2 : Real.sqrt ((∑ x, ∑ i, (A x i) ^ 2) * (∑ y, ∑ i, (B y i) ^ 2))
        ≤ Real.sqrt (a ^ 2 * b ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hA hB (Finset.sum_nonneg (fun y _ =>
        Finset.sum_nonneg (fun i _ => sq_nonneg _))) (sq_nonneg _)
    have hsqrt : Real.sqrt (a ^ 2 * b ^ 2) = a * b := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg ha hb)]
    exact le_trans (le_trans hle hle2) (le_of_eq hsqrt)
  calc |∑ i, ∑ x, ∑ y, K x y * (A x i * B y i)|
      ≤ C * ∑ i, l2norm (fun x => A x i) * l2norm (fun y => B y i) := by
        rw [← hsum2]; exact hsum1
    _ ≤ C * (a * b) := mul_le_mul_of_nonneg_left hcs2 hC
    _ = C * a * b := by ring

/-- Discrepancy against the all-ones matrix: the bilinear bound with
`u = v = 1` gives `|∑ K| ≤ C·√|X|·√|Y|`. -/
theorem inner_K_one_le {X Y : Type*} [Fintype X] [Fintype Y]
    {K : X → Y → ℝ} {C : ℝ}
    (hK : ∀ u : X → ℝ, ∀ v : Y → ℝ,
      |∑ x, ∑ y, u x * K x y * v y| ≤ C * l2norm u * l2norm v) :
    |∑ x, ∑ y, K x y|
      ≤ C * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) := by
  have h := hK (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
  have heq : (∑ x, ∑ y, (fun _ : X => (1 : ℝ)) x * K x y * (fun _ : Y => (1 : ℝ)) y)
      = ∑ x, ∑ y, K x y := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp
  rw [heq] at h
  have h1 : l2norm (fun _ : X => (1 : ℝ)) = Real.sqrt (Fintype.card X) := by
    unfold l2norm
    congr 1
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : l2norm (fun _ : Y => (1 : ℝ)) = Real.sqrt (Fintype.card Y) := by
    unfold l2norm
    congr 1
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1, h2] at h
  exact h

/-! ### 2. The witness matrix `K` -/

/-- The normalising scale `2^{-n}·m^{-t}` with `n = t·m`, as a
`zpow` product (positive for `m ≥ 1`). -/
noncomputable def witnessScale {t m : ℕ} : ℝ :=
  (2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)) * (m : ℝ) ^ (-((t : ℤ)))

theorem witnessScale_pos {t m : ℕ} (hm : 1 ≤ m) : 0 < witnessScale (t := t) (m := m) := by
  unfold witnessScale
  apply mul_pos
  · exact zpow_pos (by norm_num) _
  · exact zpow_pos (by exact_mod_cast hm) _

theorem witnessScale_nonneg {t m : ℕ} (hm : 1 ≤ m) :
    0 ≤ witnessScale (t := t) (m := m) :=
  le_of_lt (witnessScale_pos hm)

/-- The scale cancels the fibre count and the column count:
`2^{-n}·m^{-t} · 2^{n-t} · (m^t·2^t) = 1`. -/
theorem witnessScale_mul {t m : ℕ} (hm : 1 ≤ m) :
    witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t) * ((m : ℝ) ^ t * (2 : ℝ) ^ t)
      = 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2 : (2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)) * (2 : ℝ) ^ (t * m - t) * (2 : ℝ) ^ t = 1 := by
    rw [show (2 : ℝ) ^ (t * m - t) = (2 : ℝ) ^ (((t * m - t : ℕ)) : ℤ) by rw [zpow_natCast],
      show (2 : ℝ) ^ t = (2 : ℝ) ^ (((t : ℕ)) : ℤ) by rw [zpow_natCast],
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (-(((t * m : ℕ)) : ℤ)) + (((t * m - t : ℕ)) : ℤ) + ((t : ℕ) : ℤ) = 0 := by
      have hle : t ≤ t * m := by
        calc t = t * 1 := (mul_one t).symm
          _ ≤ t * m := Nat.mul_le_mul_left t hm
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hexp]
    simp
  have hm' : (m : ℝ) ^ (-((t : ℤ))) * (m : ℝ) ^ t = 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hmR))
  unfold witnessScale
  calc (2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)) * (m : ℝ) ^ (-((t : ℤ)))
        * (2 : ℝ) ^ (t * m - t) * ((m : ℝ) ^ t * (2 : ℝ) ^ t)
      = ((2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)) * (2 : ℝ) ^ (t * m - t) * (2 : ℝ) ^ t)
          * ((m : ℝ) ^ (-((t : ℤ))) * (m : ℝ) ^ t) := by ring
    _ = 1 := by rw [h2, hm', mul_one]

/-- The witness `K`: the pattern matrix of `φ_K z = 2^{-n}·m^{-t}·ψ z`
(Sherstov §5, the matrix `K` in (5.4)–(5.6)). -/
noncomputable def witnessK {t m : ℕ} (ψ : (Fin t → Bool) → ℝ)
    (x : Fin t → Fin m → Bool) (V : Fin t → Fin m) (w : Fin t → Bool) : ℝ :=
  witnessScale (t := t) (m := m) * ψ (fun j => xor (x j (V j)) (w j))

/-- (5.4), first half: `‖K‖₁ = 1`. The fibre count is `2^{n-t}`, the
column count is `m^t·2^t`, and `‖ψ‖₁ = 1`. -/
theorem witness_l1 {t m d : ℕ} {ψ g : (Fin t → Bool) → ℝ} (hm : 1 ≤ m)
    (hdual : DualPoly (2 / 3) g d ψ) :
    ∑ x, ∑ c : (Fin t → Fin m) × (Fin t → Bool), |witnessK ψ x c.1 c.2| = 1 := by
  obtain ⟨_, hnorm, _⟩ := hdual
  have hscale : 0 < witnessScale (t := t) (m := m) := witnessScale_pos hm
  have hper : ∀ c : (Fin t → Fin m) × (Fin t → Bool),
      (∑ x : Fin t → Fin m → Bool, |witnessK ψ x c.1 c.2|)
        = witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t) * ∑ z, |ψ z| := by
    intro c
    have h1 : ∀ x : Fin t → Fin m → Bool,
        |witnessK ψ x c.1 c.2| = witnessScale (t := t) (m := m) * |ψ (fun j => xor (x j (c.1 j)) (c.2 j))| := by
      intro x
      unfold witnessK
      rw [abs_mul, abs_of_pos hscale]
    rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.mul_sum,
      sum_patternMatrix_fiber (fun z => |ψ z|) c.1 c.2]
    ring
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun c _ => hper c)]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card ((Fin t → Fin m) × (Fin t → Bool)) : ℝ)
      = (m : ℝ) ^ t * (2 : ℝ) ^ t := by
    rw [Fintype.card_prod]
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [nsmul_eq_mul, hcard, hnorm, mul_one]
  have hmul := witnessScale_mul (t := t) (m := m) hm
  calc (m : ℝ) ^ t * (2 : ℝ) ^ t * (witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t))
      = witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t) * ((m : ℝ) ^ t * (2 : ℝ) ^ t) := by ring
    _ = 1 := hmul

/-- (5.4), second half: `⟨K, M⟩ = ⟨ψ, g⟩`, hence `> 2/3` by the dual
polynomial's correlation. -/
theorem witness_corr {t m d : ℕ} {ψ g : (Fin t → Bool) → ℝ} (hm : 1 ≤ m)
    (hdual : DualPoly (2 / 3) g d ψ) :
    (∑ x, ∑ c : (Fin t → Fin m) × (Fin t → Bool),
        witnessK ψ x c.1 c.2 * patternMatrix g x c.1 c.2 = ∑ z, ψ z * g z)
      ∧ (∑ x, ∑ c : (Fin t → Fin m) × (Fin t → Bool),
        witnessK ψ x c.1 c.2 * patternMatrix g x c.1 c.2 > 2 / 3) := by
  obtain ⟨_, hnorm, hcorr⟩ := hdual
  have heq : ∑ x, ∑ c : (Fin t → Fin m) × (Fin t → Bool),
        witnessK ψ x c.1 c.2 * patternMatrix g x c.1 c.2 = ∑ z, ψ z * g z := by
    have hper : ∀ c : (Fin t → Fin m) × (Fin t → Bool),
        (∑ x : Fin t → Fin m → Bool, witnessK ψ x c.1 c.2 * patternMatrix g x c.1 c.2)
          = witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t) * ∑ z, ψ z * g z := by
      intro c
      have h1 : ∀ x : Fin t → Fin m → Bool,
          witnessK ψ x c.1 c.2 * patternMatrix g x c.1 c.2
            = witnessScale (t := t) (m := m) * (ψ (fun j => xor (x j (c.1 j)) (c.2 j))
                * g (fun j => xor (x j (c.1 j)) (c.2 j))) := by
        intro x
        unfold witnessK patternMatrix
        ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.mul_sum,
        sum_patternMatrix_fiber (fun z => ψ z * g z) c.1 c.2]
      ring
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun c _ => hper c)]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card ((Fin t → Fin m) × (Fin t → Bool)) : ℝ)
        = (m : ℝ) ^ t * (2 : ℝ) ^ t := by
      rw [Fintype.card_prod]
      simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [nsmul_eq_mul, hcard]
    have hmul := witnessScale_mul (t := t) (m := m) hm
    calc (m : ℝ) ^ t * (2 : ℝ) ^ t * (witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t)
          * ∑ z, ψ z * g z)
        = (witnessScale (t := t) (m := m) * (2 : ℝ) ^ (t * m - t) * ((m : ℝ) ^ t * (2 : ℝ) ^ t))
            * ∑ z, ψ z * g z := by ring
      _ = ∑ z, ψ z * g z := by rw [hmul, one_mul]
  exact ⟨heq, heq ▸ hcorr⟩

/-- The spectral bound for `K`, in `Real.sqrt` form:
`|uᵀ K v| ≤ √(2^{n+t}) · 2^{-n}·m^{-t} · √(m^{t-d}) · ‖u‖₂·‖v‖₂`.
This equals `2^{-(n-t)/2}·m^{-(t+d)/2}·‖u‖₂·‖v‖₂` for `m ≥ 1`:
`√(2^{n+t})·2^{-n} = 2^{-(n-t)/2}` and
`m^{-t}·√(m^{t-d}) = m^{-(t+d)/2}` (for `d ≤ t`; in general the
`√(m^{t-d})` form is the honest one, with `t - d` truncated
subtraction). The `2^t` loss against Sherstov's (5.6)
`2^{-(n+t)/2}·m^{-(t+d)/2}` is exactly the sum-vs-max loss in
`patternMatrix_spectral_bound`: the sum over the `2^t` sets `S`
contributes a factor `2^t`, which cancels one `2^{-t}` from the
per-coefficient bound `|ψ̂(S)| ≤ 2^{-t}`. -/
theorem witness_bilinear {t m d : ℕ} {ψ g : (Fin t → Bool) → ℝ} (hm : 1 ≤ m)
    (hdual : DualPoly (2 / 3) g d ψ)
    (u : (Fin t → Fin m → Bool) → ℝ)
    (v : (Fin t → Fin m) × (Fin t → Bool) → ℝ) :
    |∑ x, ∑ c, u x * witnessK ψ x c.1 c.2 * v c|
      ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t)) * witnessScale (t := t) (m := m)
          * Real.sqrt ((m : ℝ) ^ (t - d)) * l2norm u * l2norm v := by
  obtain ⟨horth, hnorm, _⟩ := hdual
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hscale : 0 < witnessScale (t := t) (m := m) := witnessScale_pos hm
  -- The scaled function whose pattern matrix is `K`.
  set φK : (Fin t → Bool) → ℝ := witnessScale (t := t) (m := m) • ψ with hφKdef
  have hKeq : ∀ (x : Fin t → Fin m → Bool) (V : Fin t → Fin m) (w : Fin t → Bool),
      patternMatrix φK x V w = witnessK ψ x V w := by
    intro x V w
    unfold patternMatrix witnessK
    simp [hφKdef, Pi.smul_apply, smul_eq_mul]
  have hsum_eq : (∑ x, ∑ c, u x * witnessK ψ x c.1 c.2 * v c)
      = ∑ x, ∑ c, u x * patternMatrix φK x c.1 c.2 * v c := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro c _
    rw [hKeq]
  rw [hsum_eq]
  have hspec := patternMatrix_spectral_bound φK u v
  -- Per-coefficient bound for `φK`.
  have hcoeff : ∀ S : Finset (Fin t),
      |fourierCoeff φK S| ≤ witnessScale (t := t) (m := m) * (2 : ℝ) ^ (-(t : ℤ)) := by
    intro S
    have h1 : fourierCoeff φK S = witnessScale (t := t) (m := m) * fourierCoeff ψ S := by
      rw [hφKdef, fourierCoeff_smul]
    rw [h1, abs_mul, abs_of_pos hscale]
    have h2 : |fourierCoeff ψ S| ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
      have h3 := fourierCoeff_bound ψ S
      rw [hnorm, mul_one] at h3
      exact h3
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt hscale)
  have hcoeff0 : ∀ S : Finset (Fin t), S.card < d → fourierCoeff φK S = 0 := by
    intro S hS
    have h0 : fourierCoeff ψ S = 0 :=
      (dualPoly_orth_iff_fourierCoeff S).mp (horth S hS)
    rw [hφKdef, fourierCoeff_smul, h0, mul_zero]
  have hterm : ∀ S : Finset (Fin t),
      |fourierCoeff φK S| * Real.sqrt ((m : ℝ) ^ (t - S.card))
        ≤ witnessScale (t := t) (m := m) * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d)) := by
    intro S
    by_cases hS : S.card < d
    · rw [hcoeff0 S hS, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (le_of_lt hscale)
        (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) (Real.sqrt_nonneg _)
    · have hdS : d ≤ S.card := Nat.le_of_not_lt hS
      have hpow : (m : ℝ) ^ (t - S.card) ≤ (m : ℝ) ^ (t - d) :=
        pow_le_pow_right₀ hmR (Nat.sub_le_sub_left hdS t)
      exact mul_le_mul (hcoeff S) (Real.sqrt_le_sqrt hpow) (Real.sqrt_nonneg _)
        (mul_nonneg (le_of_lt hscale) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
  have hsum_le : (∑ S : Finset (Fin t),
        |fourierCoeff φK S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
      ≤ witnessScale (t := t) (m := m) * Real.sqrt ((m : ℝ) ^ (t - d)) := by
    have hcard : ((Finset.univ : Finset (Finset (Fin t))).card : ℝ) = (2 : ℝ) ^ t := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
    have hpow1 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ t ≠ 0)]
    calc (∑ S : Finset (Fin t),
          |fourierCoeff φK S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
        ≤ ∑ _S : Finset (Fin t),
            (witnessScale (t := t) (m := m) * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d))) :=
          Finset.sum_le_sum (fun S _ => hterm S)
      _ = ((Finset.univ : Finset (Finset (Fin t))).card : ℝ)
            * (witnessScale (t := t) (m := m) * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = witnessScale (t := t) (m := m) * Real.sqrt ((m : ℝ) ^ (t - d)) := by
          rw [hcard]
          calc (2 : ℝ) ^ t
                * (witnessScale (t := t) (m := m) * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d)))
              = ((2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)))
                  * (witnessScale (t := t) (m := m) * Real.sqrt ((m : ℝ) ^ (t - d))) := by ring
            _ = witnessScale (t := t) (m := m) * Real.sqrt ((m : ℝ) ^ (t - d)) := by
                rw [hpow1, one_mul]
  calc |∑ x, ∑ c, u x * patternMatrix φK x c.1 c.2 * v c|
      ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t))
          * (∑ S : Finset (Fin t),
              |fourierCoeff φK S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
          * l2norm u * l2norm v := hspec
    _ ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t))
          * (witnessScale (t := t) (m := m) * Real.sqrt ((m : ℝ) ^ (t - d)))
          * l2norm u * l2norm v := by
        have h1 : Real.sqrt ((2 : ℝ) ^ (t * m + t))
              * (∑ S : Finset (Fin t),
                  |fourierCoeff φK S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
            ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t))
              * (witnessScale (t := t) (m := m) * Real.sqrt ((m : ℝ) ^ (t - d))) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
        have h2 := mul_le_mul_of_nonneg_right h1 (l2norm_nonneg u)
        exact mul_le_mul_of_nonneg_right h2 (l2norm_nonneg v)
    _ = Real.sqrt ((2 : ℝ) ^ (t * m + t)) * witnessScale (t := t) (m := m)
          * Real.sqrt ((m : ℝ) ^ (t - d)) * l2norm u * l2norm v := by ring


/-! ### 4. Main theorem (Sherstov Thm 5.1, with the honest `-t/2` weakening) -/

/-- Sherstov Thm 5.1 (ECCC TR07-100, §5), with the honest weakening
documented in the file header: the bound is
`(d/4)·log₂ m − t/2 − 2 ≤ c`, not Sherstov's exact
`(d/4)·log₂(n/t) − 2`, because the verified sum-form spectral bound
loses a factor `2^t` against (5.6).

Hypotheses:
* `g` is `±1`-valued, `1 ≤ d`, and `g` is not `2/3`-approximable at
  degree `d − 1` (so the dual polynomial exists at degree `d`);
* the size hypothesis `1 ≤ (2/15)·2^{-t}·√(m^d)` (equivalently
  `(15/2)·2^t ≤ m^{d/2}`);
* `Pm` factors as `∑ i, A x i * B y i` with Frobenius bounds
  `a = 2^c·√(2^{t·m})`, `b = 2^c·√(m^t·2^t)` — this is Thm 2.3's
  conclusion as a HYPOTHESIS (the quantum-protocol → factorisation
  step is not formalised here; it needs quantum mechanics);
* `1 − 2·Pm` approximates the sign matrix `M = patternMatrix g`
  entrywise to `2/5` (the formal content of "a protocol computes the
  0/1 function with error ≤ 1/5").

Conclusion: the exponent `c` in the factorisation bounds satisfies
the lifting lower bound. -/
theorem patternMatrix_lifting {t m d : ℕ} {g : (Fin t → Bool) → ℝ} {c : ℝ}
    (hg : ∀ z, g z = 1 ∨ g z = -1)
    (hd1 : 1 ≤ d)
    (hdeg : ¬ ApproxDegLE (2 / 3) g (d - 1))
    (hsize : 1 ≤ (2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d))
    {ι : Type*} [Fintype ι]
    {Pm : (Fin t → Fin m → Bool) → ((Fin t → Fin m) × (Fin t → Bool)) → ℝ}
    {A : (Fin t → Fin m → Bool) → ι → ℝ}
    {B : ((Fin t → Fin m) × (Fin t → Bool)) → ι → ℝ}
    (hPm : ∀ x y, Pm x y = ∑ i, A x i * B y i)
    (hA : ∑ x, ∑ i, (A x i) ^ 2
      ≤ ((2 : ℝ) ^ c * Real.sqrt ((2 : ℝ) ^ (t * m))) ^ 2)
    (hB : ∑ y, ∑ i, (B y i) ^ 2
      ≤ ((2 : ℝ) ^ c * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)) ^ 2)
    (herr : ∀ x y, |(1 - 2 * Pm x y) - patternMatrix g x y.1 y.2| ≤ 2 / 5) :
    (d : ℝ) / 4 * Real.logb 2 m - (t : ℝ) / 2 - 2 ≤ c := by
  -- The size hypothesis forces `m ≥ 2`.
  have hm0 : m ≠ 0 := by
    intro hm0
    subst hm0
    simp only [Nat.cast_zero, zero_pow (show d ≠ 0 by omega), Real.sqrt_zero,
      mul_zero] at hsize
    norm_num at hsize
  have hm1ne : m ≠ 1 := by
    intro hm1
    subst hm1
    simp only [Nat.cast_one, one_pow, Real.sqrt_one, mul_one] at hsize
    have he : (2 : ℝ) ^ (-(t : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hle : (2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) ≤ 2 / 15 := by
      calc (2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ))
          ≤ (2 : ℝ) / 15 * 1 := mul_le_mul_of_nonneg_left he (by norm_num)
        _ = 2 / 15 := mul_one _
    linarith
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hm2 : 2 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  -- `d ≤ t`: `g` is exactly approximable at degree `t`.
  have happ_t : ApproxDegLE (2 / 3) g t := by
    refine ⟨g, ?_, fun z => by rw [sub_self, abs_zero]; norm_num⟩
    intro S hS
    have hcardle : S.card ≤ t := by
      have h := Finset.card_le_univ S
      rwa [Fintype.card_fin] at h
    exact absurd hS (Nat.not_lt_of_ge hcardle)
  have hdt : d ≤ t := by
    by_contra hcon
    push_neg at hcon
    have hle : t ≤ d - 1 := by omega
    exact hdeg (approxDegLE_mono_deg happ_t hle)
  -- The dual polynomial at degree `d`.
  obtain ⟨ψ, hdual⟩ := dualPoly_exists_of_not_approxDegLE (t := t)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) hdeg
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at hdual
  -- The bilinear bound for `K`, and its constant.
  set CK : ℝ := Real.sqrt ((2 : ℝ) ^ (t * m + t)) * witnessScale (t := t) (m := m)
      * Real.sqrt ((m : ℝ) ^ (t - d)) with hCKdef
  have hCKnn : 0 ≤ CK := by
    rw [hCKdef]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (witnessScale_nonneg hm))
      (Real.sqrt_nonneg _)
  have hKbil : ∀ u : (Fin t → Fin m → Bool) → ℝ,
      ∀ v : (Fin t → Fin m) × (Fin t → Bool) → ℝ,
      |∑ x, ∑ y, u x * witnessK ψ x y.1 y.2 * v y|
        ≤ CK * l2norm u * l2norm v := by
    intro u v
    have h := witness_bilinear hm hdual u v
    rw [hCKdef]
    exact h
  -- Cardinities of rows and columns.
  have hcardX : (Fintype.card (Fin t → Fin m → Bool) : ℝ) = (2 : ℝ) ^ (t * m) := by
    have h : Fintype.card (Fin t → Fin m → Bool) = 2 ^ (t * m) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Fintype.card_fin, ← pow_mul, mul_comm m t]
    rw [h]
    simp
  have hcardY : (Fintype.card ((Fin t → Fin m) × (Fin t → Bool)) : ℝ)
      = (m : ℝ) ^ t * (2 : ℝ) ^ t := by
    rw [Fintype.card_prod]
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  -- The key product identity: `CK · √|X| · √|Y| = 2^t / √(m^d)`.
  have hsqrt_m : Real.sqrt ((m : ℝ) ^ (2 * t - d))
      = (m : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) := by
    have hpow : (m : ℝ) ^ (2 * t - d) = (m : ℝ) ^ (2 * t) / (m : ℝ) ^ d := by
      rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hmR)), ← pow_add]
      congr 1
      omega
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ d), ← pow_mul,
      show t * 2 = 2 * t by ring, hpow]
  have hS : Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - d))
        * Real.sqrt ((2 : ℝ) ^ (t * m)) * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)
      = (2 : ℝ) ^ (t * m) * (2 : ℝ) ^ t * ((m : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d)) := by
    have e1 : Real.sqrt ((2 : ℝ) ^ (t * m + t))
        = Real.sqrt ((2 : ℝ) ^ (t * m)) * Real.sqrt ((2 : ℝ) ^ t) := by
      rw [pow_add, Real.sqrt_mul (by positivity)]
    have e2 : Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)
        = Real.sqrt ((m : ℝ) ^ t) * Real.sqrt ((2 : ℝ) ^ t) :=
      Real.sqrt_mul (by positivity) _
    have e3 : Real.sqrt ((m : ℝ) ^ (t - d)) * Real.sqrt ((m : ℝ) ^ t)
        = Real.sqrt ((m : ℝ) ^ (2 * t - d)) := by
      have hexp : (t - d) + t = 2 * t - d := by omega
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (t - d)), ← pow_add,
        hexp]
    have h2n : Real.sqrt ((2 : ℝ) ^ (t * m)) * Real.sqrt ((2 : ℝ) ^ (t * m))
        = (2 : ℝ) ^ (t * m) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (t * m)), ← pow_two,
        Real.sqrt_sq (by positivity)]
    have h2t : Real.sqrt ((2 : ℝ) ^ t) * Real.sqrt ((2 : ℝ) ^ t) = (2 : ℝ) ^ t := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t), ← pow_two,
        Real.sqrt_sq (by positivity)]
    calc Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - d))
          * Real.sqrt ((2 : ℝ) ^ (t * m)) * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)
        = (Real.sqrt ((2 : ℝ) ^ (t * m)) * Real.sqrt ((2 : ℝ) ^ (t * m)))
            * (Real.sqrt ((2 : ℝ) ^ t) * Real.sqrt ((2 : ℝ) ^ t))
            * (Real.sqrt ((m : ℝ) ^ (t - d)) * Real.sqrt ((m : ℝ) ^ t)) := by
          rw [e1, e2]; ring
      _ = (2 : ℝ) ^ (t * m) * (2 : ℝ) ^ t * Real.sqrt ((m : ℝ) ^ (2 * t - d)) := by
          rw [h2n, h2t, e3]
      _ = (2 : ℝ) ^ (t * m) * (2 : ℝ) ^ t * ((m : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d)) := by
          rw [hsqrt_m]
  have hprod : CK * Real.sqrt ((2 : ℝ) ^ (t * m))
        * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)
      = (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) := by
    have e2 : (2 : ℝ) ^ (t * m) * (2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)) = 1 := by
      rw [← zpow_natCast ((2 : ℝ)) (t * m), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have em : (m : ℝ) ^ t * (m : ℝ) ^ (-((t : ℤ))) = 1 := by
      rw [zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hmR))
    calc CK * Real.sqrt ((2 : ℝ) ^ (t * m))
          * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)
        = (Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - d))
            * Real.sqrt ((2 : ℝ) ^ (t * m))
            * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t))
            * witnessScale (t := t) (m := m) := by
          rw [hCKdef]; ring
      _ = ((2 : ℝ) ^ (t * m) * (2 : ℝ) ^ t * ((m : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d)))
            * witnessScale (t := t) (m := m) := by
          rw [hS]
      _ = (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) := by
          unfold witnessScale
          calc ((2 : ℝ) ^ (t * m) * (2 : ℝ) ^ t * ((m : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d)))
                * ((2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)) * (m : ℝ) ^ (-((t : ℤ))))
              = ((2 : ℝ) ^ (t * m) * (2 : ℝ) ^ (-(((t * m : ℕ)) : ℤ)))
                  * ((m : ℝ) ^ t * (m : ℝ) ^ (-((t : ℤ))))
                  * ((2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d)) := by ring
            _ = (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) := by rw [e2, em, one_mul, one_mul]
  -- The two inner-product bounds.
  have hJ1 : |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2|
      ≤ (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) := by
    have h := inner_K_one_le (K := fun (x : Fin t → Fin m → Bool) (y : (Fin t → Fin m) × (Fin t → Bool)) => witnessK ψ x y.1 y.2) hKbil
    rw [hcardX, hcardY] at h
    exact le_trans h (le_of_eq hprod)
  have hP : |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y|
      ≤ (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) * ((2 : ℝ) ^ c * (2 : ℝ) ^ c) := by
    have ha : (0 : ℝ) ≤ (2 : ℝ) ^ c * Real.sqrt ((2 : ℝ) ^ (t * m)) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
    have hb : (0 : ℝ) ≤ (2 : ℝ) ^ c * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
    have h := inner_K_factor_le (K := fun (x : Fin t → Fin m → Bool) (y : (Fin t → Fin m) × (Fin t → Bool)) => witnessK ψ x y.1 y.2) hCKnn hKbil hPm ha hb hA hB
    calc |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y|
        ≤ CK * ((2 : ℝ) ^ c * Real.sqrt ((2 : ℝ) ^ (t * m)))
            * ((2 : ℝ) ^ c * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t)) := h
      _ = (CK * Real.sqrt ((2 : ℝ) ^ (t * m)) * Real.sqrt ((m : ℝ) ^ t * (2 : ℝ) ^ t))
            * ((2 : ℝ) ^ c * (2 : ℝ) ^ c) := by ring
      _ = (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) * ((2 : ℝ) ^ c * (2 : ℝ) ^ c) := by
          rw [hprod]
  -- Lower bound for `⟨K, J − 2Pm⟩` from the correlation and the error.
  have hMgt : ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * patternMatrix g x y.1 y.2 > 2 / 3 :=
    (witness_corr hm hdual).2
  have hL1 : ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), |witnessK ψ x y.1 y.2| = 1 := witness_l1 hm hdual
  have hdiff : |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y)
        - ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * patternMatrix g x y.1 y.2| ≤ 2 / 5 := by
    have heq : (∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y)
          - ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * patternMatrix g x y.1 y.2)
        = ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2
            * ((1 - 2 * Pm x y) - patternMatrix g x y.1 y.2) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      ring
    rw [heq]
    calc |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * ((1 - 2 * Pm x y) - patternMatrix g x y.1 y.2)|
        ≤ ∑ x, |∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * ((1 - 2 * Pm x y) - patternMatrix g x y.1 y.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), |witnessK ψ x y.1 y.2 * ((1 - 2 * Pm x y) - patternMatrix g x y.1 y.2)| :=
          Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), |witnessK ψ x y.1 y.2| * |(1 - 2 * Pm x y) - patternMatrix g x y.1 y.2| := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          rw [abs_mul]
      _ ≤ ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), |witnessK ψ x y.1 y.2| * (2 / 5) := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          exact mul_le_mul_of_nonneg_left (herr x y) (abs_nonneg _)
      _ = 2 / 5 := by
          simp only [← Finset.sum_mul, hL1, one_mul]
  have hJgt : ∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y) > 4 / 15 := by
    have h := abs_le.mp hdiff
    linarith
  -- Upper bound for `⟨K, J − 2Pm⟩` from the factorisation.
  have hJeq : (∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y))
      = (∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2)
        - 2 * (∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y) := by
    have h1 : ∀ (x : Fin t → Fin m → Bool) (y : (Fin t → Fin m) × (Fin t → Bool)),
        witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y)
          = witnessK ψ x y.1 y.2 - 2 * (witnessK ψ x y.1 y.2 * Pm x y) :=
      fun x y => by ring
    have h2 : ∀ x : Fin t → Fin m → Bool,
        (∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y))
          = (∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2)
            - 2 * (∑ y : (Fin t → Fin m) × (Fin t → Bool),
                witnessK ψ x y.1 y.2 * Pm x y) := by
      intro x
      rw [Finset.sum_congr rfl (fun y _ => h1 x y), Finset.sum_sub_distrib]
      congr 1
      simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_sub_distrib]
    congr 1
    simp only [← Finset.mul_sum]
  set s : ℝ := (2 : ℝ) ^ c with hsdef
  have hspos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  set D0 : ℝ := (2 : ℝ) ^ t / Real.sqrt ((m : ℝ) ^ d) with hD0def
  have hD0pos : 0 < D0 := by
    rw [hD0def]
    exact div_pos (pow_pos (by norm_num) _)
      (Real.sqrt_pos_of_pos (pow_pos hmR _))
  have h415 : (4 : ℝ) / 15 < D0 * (1 + 2 * s ^ 2) := by
    have hle : |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y)|
        ≤ D0 * (1 + 2 * s ^ 2) := by
      rw [hJeq]
      calc |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2
            - 2 * (∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y)|
          ≤ |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2|
              + |2 * (∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y)| := abs_sub _ _
        _ = |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2| + 2 * |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y| := by
            rw [abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos (by norm_num)]
        _ ≤ D0 + 2 * (D0 * (s * s)) := by
            have h1 : |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2| ≤ D0 := hJ1
            have h2 : |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * Pm x y| ≤ D0 * (s * s) := hP
            linarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 by norm_num)]
        _ = D0 * (1 + 2 * s ^ 2) := by ring
    have hlt : (4 : ℝ) / 15 < |∑ x, ∑ y : (Fin t → Fin m) × (Fin t → Bool), witnessK ψ x y.1 y.2 * (1 - 2 * Pm x y)| :=
      lt_of_lt_of_le hJgt (le_abs_self _)
    exact lt_of_lt_of_le hlt hle
  -- Divide by `D0`: `2·X < 1 + 2·s²` with `X = (2/15)·2^{-t}·√(m^d)`.
  have hdiv : (4 : ℝ) / 15 / D0
      = 2 * ((2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d)) := by
    rw [hD0def, div_div_eq_mul_div, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hlt2 : 2 * ((2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d))
      < 1 + 2 * s ^ 2 := by
    rw [← hdiv]
    exact (div_lt_iff₀ hD0pos).mpr (by rw [mul_comm]; exact h415)
  have hhalf : (1 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d)
      = ((2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d)) / 2 := by ring
  have hs2 : (1 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d) ≤ s ^ 2 := by
    have hX : (2 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d) ≥ 1 := hsize
    rw [hhalf]
    linarith
  -- Take `log₂`: `−log₂ 15 − t + (d/2)·log₂ m ≤ 2c`.
  have hLHSpos : (0 : ℝ) < (1 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d) := by
    apply mul_pos (mul_pos (by norm_num) (zpow_pos (by norm_num) _))
    exact Real.sqrt_pos_of_pos (pow_pos hmR _)
  have hlog : Real.logb 2 ((1 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d))
      ≤ Real.logb 2 (s ^ 2) :=
    (Real.logb_le_logb (by norm_num) hLHSpos (pow_pos hspos _)).mpr hs2
  have hlogLHS : Real.logb 2 ((1 : ℝ) / 15 * (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ d))
      = -Real.logb 2 15 - (t : ℝ) + (d : ℝ) / 2 * Real.logb 2 (m : ℝ) := by
    have e1 : Real.logb 2 ((1 : ℝ) / 15) = -Real.logb 2 15 := by
      rw [one_div, Real.logb_inv]
    have e2 : Real.logb 2 ((2 : ℝ) ^ (-(t : ℤ))) = -(t : ℝ) := by
      rw [zpow_neg, zpow_natCast, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one
        (by norm_num : (1:ℝ) < 2)]
      simp
    have e3 : Real.logb 2 (Real.sqrt ((m : ℝ) ^ d))
        = (d : ℝ) / 2 * Real.logb 2 (m : ℝ) := by
      have hY : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
      have e : Real.logb 2 ((m : ℝ) ^ d) = 2 * Real.logb 2 (Real.sqrt ((m : ℝ) ^ d)) := by
        have h := Real.logb_pow 2 (Real.sqrt ((m : ℝ) ^ d)) 2
        rw [Real.sq_sqrt hY] at h
        exact h
      have e2' : Real.logb 2 ((m : ℝ) ^ d) = (d : ℝ) * Real.logb 2 (m : ℝ) :=
        Real.logb_pow 2 (m : ℝ) d
      linarith
    rw [Real.logb_mul (by norm_num : ((1:ℝ)/15 * (2:ℝ)^(-(t:ℤ))) ≠ 0)
      (by positivity : Real.sqrt ((m:ℝ)^d) ≠ 0),
      Real.logb_mul (by norm_num : ((1:ℝ)/15) ≠ 0)
      (by positivity : ((2:ℝ)^(-(t:ℤ))) ≠ 0), e1, e2, e3]
    ring
  have hlogRHS : Real.logb 2 (s ^ 2) = 2 * c := by
    rw [hsdef, Real.logb_pow, Real.logb_rpow (by norm_num : (0:ℝ) < 2)
      (by norm_num : (2:ℝ) ≠ 1)]
    norm_num
  have hlog15 : (1 : ℝ) / 2 * Real.logb 2 15 ≤ 2 := by
    have h1 : Real.logb 2 15 ≤ Real.logb 2 16 :=
      (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : Real.logb 2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
      norm_num
    linarith
  rw [hlogLHS, hlogRHS] at hlog
  linarith

end Lifting
