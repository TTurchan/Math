import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanFormalization.Lifting.FourierCube

open scoped symmDiff

/-!
# Lifting/PatternMatrix.lean

Sherstov's pattern matrix and its spectral-norm lemma (ECCC TR07-100 §4,
esp. Theorem 4.3).

Sherstov, "The Pattern Matrix Method", ECCC TR07-100, §4. Definition 4.1:
for `φ : {0,1}^t → ℝ`, the `(n,t,φ)`-pattern matrix `A` has rows
`x ∈ {0,1}^n`, columns `(V,w) ∈ V(n,t) × {0,1}^t` (`V(n,t)` = subsets
`V ⊆ [n]` with exactly one element in each of `t` contiguous blocks of size
`n/t`), entries `A_{x,(V,w)} = φ(x|_V ⊕ w)`. Theorem 4.3: the nonzero
singular values of `A` are `2^{(n+t)/2}·(n/t)^{(t−|S|)/2}·|φ̂(S)|`, each with
multiplicity `(n/t)^{|S|}`; in particular
`‖A‖ = 2^{(n+t)/2}·max_S (n/t)^{(t−|S|)/2}|φ̂(S)|`. The proof uses
`A = Σ_S φ̂(S)A_S` with `A_S A_Tᵀ = A_Sᵀ A_T = 0` for `S≠T` (their
(4.4)/(4.5)), and `A_Sᵀ A_S` having only nonzero eigenvalue
`2^{n+t}(n/t)^{t−|S|}` with multiplicity `(n/t)^{|S|}`.

Coordinates: to avoid Finset-subset pain we write `n = t·m` (`t` blocks of
size `m`). Rows `x : Fin t → Fin m → Bool`; columns `(V, w)` with
`V : Fin t → Fin m`, `w : Fin t → Bool`; projection `x|_V := fun j => x j (V j)`;
entry `φ(x|_V ⊕ w)` where `⊕` is pointwise xor on `Bool`.

We deliberately avoid the `Matrix` API: matrices are plain functions and
the spectral norm is stated as a bilinear-form bound, which is exactly the
form the downstream assembly needs for the discrepancy argument.

Form of the bounds: the exponents in Sherstov's Theorem 4.3 are half-integers
(`2^{(n+t)/2}`, `(n/t)^{(t−|S|)/2}`). Rather than real powers we state them
with `Real.sqrt` of the corresponding natural powers, e.g.
`Real.sqrt ((2:ℝ)^(t*m+t))` in place of `(2:ℝ)^((t*m+t)/2)`. This is the
cleanest correct form: it is what the squared bounds below produce directly
by taking square roots, and it avoids any `Real.rpow` bookkeeping.

The MAX form `‖A‖ = 2^{(n+t)/2}·max_S …` in Sherstov Theorem 4.3 needs a
Bessel/projection argument on top of orthogonality; the SUM form proved here
(`patternMatrix_spectral_bound`) is sufficient for the downstream assembly —
the dual-case corollary `patternMatrix_dual_bound` shows why.
-/

namespace Lifting

/-- The sign of a Boolean: `1` for `false`, `-1` for `true`. -/
private noncomputable def sgn (b : Bool) : ℝ := if b then (-1 : ℝ) else 1

/-- The `(n,t,φ)`-pattern matrix (Sherstov Def 4.1), with `n = t·m`:
rows `x : Fin t → Fin m → Bool`, columns `(V, w)`, entry `φ(x|_V ⊕ w)`. -/
noncomputable def patternMatrix {t m : ℕ} (φ : (Fin t → Bool) → ℝ)
    (x : Fin t → Fin m → Bool) (V : Fin t → Fin m) (w : Fin t → Bool) : ℝ :=
  φ (fun j => xor (x j (V j)) (w j))

/-- The `(n,t,χ_S)`-pattern matrix `A_S`: the pattern matrix of the Fourier
character `χ_S` (Sherstov §4, the `A_S` in the proof of Theorem 4.3). -/
noncomputable def patternChar {t m : ℕ} (S : Finset (Fin t))
    (x : Fin t → Fin m → Bool) (V : Fin t → Fin m) (w : Fin t → Bool) : ℝ :=
  char S (fun j => xor (x j (V j)) (w j))

/-- The ℓ² norm of a real-valued function on a finite type. -/
noncomputable def l2norm {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  Real.sqrt (∑ a, (u a) ^ 2)

theorem l2norm_nonneg {α : Type*} [Fintype α] (u : α → ℝ) : 0 ≤ l2norm u :=
  Real.sqrt_nonneg _

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- The product of the sign factors at a single coordinate. -/
private theorem prod_ite_sgn {m : ℕ} (y : Fin m → Bool) (a : Fin m) :
    ∏ k : Fin m, (if k = a then sgn (y k) else 1) = sgn (y a) := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro k _ hka
    simp [hka]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The sum of a single sign factor over the cube is `0`. -/
theorem sum_sgn_single {m : ℕ} (a : Fin m) :
    ∑ y : Fin m → Bool, sgn (y a) = 0 := by
  have h : ∀ y : Fin m → Bool, sgn (y a)
      = ∏ k : Fin m, (if k = a then sgn (y k) else 1) :=
    fun y => (prod_ite_sgn y a).symm
  have hsum : (∑ y : Fin m → Bool, ∏ k : Fin m, (if k = a then sgn (y k) else 1))
      = ∏ k : Fin m, ∑ b : Bool, (if k = a then sgn b else 1) := by
    rw [show (Finset.univ : Finset (Fin m → Bool))
        = Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset Bool)) from
      Fintype.piFinset_univ.symm]
    exact Finset.sum_prod_piFinset Finset.univ
      (fun k (b : Bool) => if k = a then sgn b else 1)
  rw [Finset.sum_congr rfl (fun y _ => h y), hsum]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [sgn]

/-- The sum of a product of two sign factors: `2^m` if the coordinates agree,
`0` otherwise. -/
theorem sum_sgn_mul {m : ℕ} (a b : Fin m) :
    ∑ y : Fin m → Bool, sgn (y a) * sgn (y b) = if a = b then (2 : ℝ) ^ m else 0 := by
  have h : ∀ y : Fin m → Bool, sgn (y a) * sgn (y b)
      = ∏ k : Fin m, (if k = a then sgn (y k) else 1)
          * (if k = b then sgn (y k) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib, prod_ite_sgn, prod_ite_sgn]
  have hsum : (∑ y : Fin m → Bool, ∏ k : Fin m, (if k = a then sgn (y k) else 1)
        * (if k = b then sgn (y k) else 1))
      = ∏ k : Fin m, ∑ c : Bool, (if k = a then sgn c else 1)
          * (if k = b then sgn c else 1) := by
    rw [show (Finset.univ : Finset (Fin m → Bool))
        = Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset Bool)) from
      Fintype.piFinset_univ.symm]
    exact Finset.sum_prod_piFinset Finset.univ
      (fun k (c : Bool) => (if k = a then sgn c else 1) * (if k = b then sgn c else 1))
  rw [Finset.sum_congr rfl (fun y _ => h y), hsum]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have hinner : ∀ k : Fin m,
        (∑ c : Bool, (if k = a then sgn c else 1) * (if k = a then sgn c else 1))
          = 2 := by
      intro k
      by_cases hka : k = a
      · simp only [hka, ite_true, Fintype.sum_bool]
        norm_num [sgn]
      · simp only [hka, ite_false, Fintype.sum_bool]
        norm_num
    rw [Finset.prod_congr rfl (fun k _ => hinner k), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · simp only [hab, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp only [ite_true, hab, ite_false, Fintype.sum_bool]
    simp [sgn]

/-- The character of the projected xor factors as `χ_S(w)` times a product of
sign factors of `x`: `χ_S(x|_V ⊕ w) = χ_S(w) · ∏_{j∈S} sgn(x j (V j))`. -/
theorem patternChar_factor {t m : ℕ} (S : Finset (Fin t))
    (x : Fin t → Fin m → Bool) (V : Fin t → Fin m) (w : Fin t → Bool) :
    patternChar S x V w = char S w * ∏ j ∈ S, sgn (x j (V j)) := by
  have h1 : patternChar S x V w
      = ∏ j ∈ S, sgn (x j (V j)) * sgn (w j) := by
    unfold patternChar char
    apply Finset.prod_congr rfl
    intro j _
    exact sgn_xor _ _
  rw [h1, Finset.prod_mul_distrib]
  exact mul_comm _ _

/-- Factorisation of a sum over all rows of a product of per-block factors:
the sum over `x` of a product over `j ∈ S` of `f j (x j)` times a product
over `j ∈ T` of `g j (x j)` is the product over `j` of the per-block sums. -/
theorem sum_prod_pi {t m : ℕ} (S T : Finset (Fin t))
    (f g : Fin t → (Fin m → Bool) → ℝ) :
    ∑ x : Fin t → Fin m → Bool, (∏ j ∈ S, f j (x j)) * (∏ j ∈ T, g j (x j))
      = ∏ j : Fin t, ∑ y : Fin m → Bool,
          (if j ∈ S then f j y else 1) * (if j ∈ T then g j y else 1) := by
  have hS : ∀ x : Fin t → Fin m → Bool, (∏ j ∈ S, f j (x j))
      = ∏ j : Fin t, (if j ∈ S then f j (x j) else 1) := by
    intro x
    have h1 : (∏ j ∈ S, f j (x j))
        = ∏ j ∈ Finset.univ.filter (· ∈ S), f j (x j) := by
      rw [show Finset.univ.filter (· ∈ S) = S from by ext j; simp]
    rw [h1, Finset.prod_filter]
  have hT : ∀ x : Fin t → Fin m → Bool, (∏ j ∈ T, g j (x j))
      = ∏ j : Fin t, (if j ∈ T then g j (x j) else 1) := by
    intro x
    have h1 : (∏ j ∈ T, g j (x j))
        = ∏ j ∈ Finset.univ.filter (· ∈ T), g j (x j) := by
      rw [show Finset.univ.filter (· ∈ T) = T from by ext j; simp]
    rw [h1, Finset.prod_filter]
  calc ∑ x : Fin t → Fin m → Bool, (∏ j ∈ S, f j (x j)) * (∏ j ∈ T, g j (x j))
      = ∑ x : Fin t → Fin m → Bool, ∏ j : Fin t,
          (if j ∈ S then f j (x j) else 1) * (if j ∈ T then g j (x j) else 1) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hS x, hT x, ← Finset.prod_mul_distrib]
    _ = ∏ j : Fin t, ∑ y : Fin m → Bool,
          (if j ∈ S then f j y else 1) * (if j ∈ T then g j y else 1) := by
        rw [show (Finset.univ : Finset (Fin t → Fin m → Bool))
            = Fintype.piFinset (fun _ : Fin t => (Finset.univ : Finset (Fin m → Bool)))
          from Fintype.piFinset_univ.symm]
        exact Finset.sum_prod_piFinset Finset.univ
          (fun j (y : Fin m → Bool) =>
            (if j ∈ S then f j y else 1) * (if j ∈ T then g j y else 1))

/-- The per-block sum in the Gram computation: for a fixed block `j`, the sum
over `y : Fin m → Bool` of the sign factors is `2^m` unless `j ∈ S` and the
two chosen coordinates differ, in which case it is `0`. -/
private theorem sum_sgn_ite {t m : ℕ} (S : Finset (Fin t)) (V V' : Fin t → Fin m)
    (j : Fin t) :
    (∑ y : Fin m → Bool, (if j ∈ S then sgn (y (V j)) else 1)
        * (if j ∈ S then sgn (y (V' j)) else 1))
      = if j ∈ S then (if V j = V' j then (2 : ℝ) ^ m else 0) else (2 : ℝ) ^ m := by
  by_cases hj : j ∈ S
  · simp only [hj, ite_true]
    exact sum_sgn_mul (V j) (V' j)
  · simp only [hj, ite_false, one_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    simp

/-- The Gram formula for a single character (the diagonal case of Sherstov's
(4.4)/(4.5)): summing `A_S` against itself over the rows gives
`2^{t·m}·χ_S(w)·χ_S(w')` if `V` and `V'` agree on `S`, and `0` otherwise. -/
theorem patternChar_gram {t m : ℕ} (S : Finset (Fin t))
    (V V' : Fin t → Fin m) (w w' : Fin t → Bool) :
    ∑ x : Fin t → Fin m → Bool, patternChar S x V w * patternChar S x V' w'
      = (2 : ℝ) ^ (t * m) * char S w * char S w'
          * (if (∀ j ∈ S, V j = V' j) then 1 else 0) := by
  have hfactor : ∀ x : Fin t → Fin m → Bool,
      patternChar S x V w * patternChar S x V' w'
        = char S w * char S w'
            * ((∏ j ∈ S, sgn (x j (V j))) * (∏ j ∈ S, sgn (x j (V' j)))) := by
    intro x
    rw [patternChar_factor, patternChar_factor]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hfactor x), ← Finset.mul_sum]
  have hsum := sum_prod_pi S S (fun j y => sgn (y (V j))) (fun j y => sgn (y (V' j)))
  rw [hsum]
  rw [Finset.prod_congr rfl (fun j _ => sum_sgn_ite S V V' j)]
  by_cases hagree : ∀ j ∈ S, V j = V' j
  · rw [ite_eq_left hagree]
    have h2 : ∀ j : Fin t,
        (if j ∈ S then (if V j = V' j then (2 : ℝ) ^ m else 0) else (2 : ℝ) ^ m)
          = (2 : ℝ) ^ m := by
      intro j
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, ite_eq_left (hagree j hj)]
      · rw [ite_eq_right hj]
    rw [Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm m t]
    ring
  · rw [ite_eq_right hagree]
    push Not at hagree
    obtain ⟨j, hjS, hjV⟩ := hagree
    have h0 : (∏ j : Fin t, (if j ∈ S then (if V j = V' j then (2 : ℝ) ^ m else 0)
        else (2 : ℝ) ^ m)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [ite_eq_left hjS, ite_eq_right hjV]
    rw [h0]
    ring

/-- Orthogonality of distinct characters (Sherstov's (4.4)/(4.5)): for
`S ≠ T`, the Gram sum of `A_S` against `A_T` vanishes. The block `j` in the
symmetric difference contributes a factor `∑_y sgn(y (V j)) = 0`. -/
theorem patternChar_gram_vanish {t m : ℕ} {S T : Finset (Fin t)} (hST : S ≠ T)
    (V V' : Fin t → Fin m) (w w' : Fin t → Bool) :
    ∑ x : Fin t → Fin m → Bool, patternChar S x V w * patternChar T x V' w' = 0 := by
  have hfactor : ∀ x : Fin t → Fin m → Bool,
      patternChar S x V w * patternChar T x V' w'
        = char S w * char T w'
            * ((∏ j ∈ S, sgn (x j (V j))) * (∏ j ∈ T, sgn (x j (V' j)))) := by
    intro x
    rw [patternChar_factor, patternChar_factor]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hfactor x), ← Finset.mul_sum]
  have hsum := sum_prod_pi S T (fun j y => sgn (y (V j))) (fun j y => sgn (y (V' j)))
  rw [hsum]
  have hne : (S ∆ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hST (Finset.symmDiff_eq_empty.mp h)
  obtain ⟨j, hj⟩ := hne
  rw [Finset.mem_symmDiff] at hj
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rcases hj with ⟨hjS, hjT⟩ | ⟨hjT, hjS⟩
  · simp only [hjS, hjT, ite_true, ite_false, mul_one]
    exact sum_sgn_single (V j)
  · simp only [hjT, hjS, ite_true, ite_false, one_mul]
    exact sum_sgn_single (V' j)

/-- The agreement class of `V` on `S` — the set of `V'` agreeing with `V` on
all of `S` — has exactly `m^(t−|S|)` elements: the values on `S` are forced
and the `t−|S|` values off `S` are free. -/
theorem agree_class_card {t m : ℕ} (S : Finset (Fin t)) (V : Fin t → Fin m) :
    (Finset.univ.filter (fun V' : Fin t → Fin m => ∀ j ∈ S, V' j = V j)).card
      = m ^ (t - S.card) := by
  have h1 : ((Finset.univ.filter (fun V' : Fin t → Fin m => ∀ j ∈ S, V' j = V j)).card
      : ℝ) = (m : ℝ) ^ (t - S.card) := by
    rw [← Finset.sum_boole]
    have h2 : (∑ V' : Fin t → Fin m, (if (∀ j ∈ S, V' j = V j) then (1 : ℝ) else 0))
        = ∏ j : Fin t, (if j ∈ S then (1 : ℝ) else (m : ℝ)) := by
      have hprod : ∀ V' : Fin t → Fin m,
          (if (∀ j ∈ S, V' j = V j) then (1 : ℝ) else 0)
            = ∏ j : Fin t, (if j ∈ S then (if V' j = V j then (1 : ℝ) else 0)
                else 1) := by
        intro V'
        by_cases hagree : ∀ j ∈ S, V' j = V j
        · rw [ite_eq_left hagree]
          symm
          apply Finset.prod_eq_one
          intro j _
          by_cases hj : j ∈ S
          · rw [ite_eq_left hj, ite_eq_left (hagree j hj)]
          · rw [ite_eq_right hj]
        · rw [ite_eq_right hagree]
          symm
          push Not at hagree
          obtain ⟨j, hjS, hjV⟩ := hagree
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          rw [ite_eq_left hjS, ite_eq_right hjV]
      have hsum2 : (∑ V' : Fin t → Fin m, ∏ j : Fin t,
            (if j ∈ S then (if V' j = V j then (1 : ℝ) else 0) else 1))
          = ∏ j : Fin t, ∑ k : Fin m,
              (if j ∈ S then (if k = V j then (1 : ℝ) else 0) else 1) := by
        rw [show (Finset.univ : Finset (Fin t → Fin m))
            = Fintype.piFinset (fun _ : Fin t => (Finset.univ : Finset (Fin m))) from
          Fintype.piFinset_univ.symm]
        exact Finset.sum_prod_piFinset Finset.univ
          (fun j (k : Fin m) => if j ∈ S then (if k = V j then (1 : ℝ) else 0) else 1)
      rw [Finset.sum_congr rfl (fun V' _ => hprod V'), hsum2]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp only [hj, ite_true]
        rw [Finset.sum_ite_eq' Finset.univ (V j) (fun _ => (1 : ℝ))]
        simp
      · simp only [hj, ite_false]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp
    rw [h2]
    have hsplit : (∏ j : Fin t, (if j ∈ S then (1 : ℝ) else (m : ℝ)))
        = ∏ j ∈ Finset.univ.filter (fun j => j ∉ S), (m : ℝ) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        simp [hj]
      · rw [ite_eq_right hj]
        simp [hj]
    have hcard : (Finset.univ.filter (fun j => j ∉ S)).card = t - S.card := by
      have hEq : Finset.univ.filter (fun j => j ∉ S) = Sᶜ := by
        ext j
        simp [Finset.mem_compl]
      rw [hEq, Finset.card_compl, Fintype.card_fin]
    rw [hsplit, Finset.prod_const, hcard]
  exact_mod_cast h1

/-- The agreement class, with the equality written the other way round. -/
theorem agree_class_card' {t m : ℕ} (S : Finset (Fin t)) (V : Fin t → Fin m) :
    (Finset.univ.filter (fun V' : Fin t → Fin m => ∀ j ∈ S, V j = V' j)).card
      = m ^ (t - S.card) := by
  have hEq : Finset.univ.filter (fun V' : Fin t → Fin m => ∀ j ∈ S, V j = V' j)
      = Finset.univ.filter (fun V' : Fin t → Fin m => ∀ j ∈ S, V' j = V j) := by
    ext V'
    simp [eq_comm]
  rw [hEq, agree_class_card]

/-- Single-character norm bound (the squared form of Sherstov's Theorem 4.3
for one `S`, proved by the elementary Gram-matrix route rather than an
eigenvalue argument): `‖A_S v‖₂² ≤ 2^{t·m+t} · m^{t−|S|} · ‖v‖₂²`. -/
theorem patternChar_norm_bound {t m : ℕ} (S : Finset (Fin t))
    (v : (Fin t → Fin m) × (Fin t → Bool) → ℝ) :
    ∑ x : Fin t → Fin m → Bool, (∑ c, patternChar S x c.1 c.2 * v c) ^ 2
      ≤ (2 : ℝ) ^ (t * m + t) * (m : ℝ) ^ (t - S.card) * ∑ c, (v c) ^ 2 := by
  have hexpand : ∀ x : Fin t → Fin m → Bool,
      (∑ c, patternChar S x c.1 c.2 * v c) ^ 2
        = ∑ c, ∑ c', (patternChar S x c.1 c.2 * v c)
            * (patternChar S x c'.1 c'.2 * v c') := by
    intro x
    rw [pow_two, Finset.sum_mul_sum]
  have hswap : (∑ x : Fin t → Fin m → Bool, ∑ c, ∑ c',
        (patternChar S x c.1 c.2 * v c) * (patternChar S x c'.1 c'.2 * v c'))
      = ∑ c, ∑ c', ∑ x, (patternChar S x c.1 c.2 * v c)
          * (patternChar S x c'.1 c'.2 * v c') := by
    calc (∑ x : Fin t → Fin m → Bool, ∑ c, ∑ c',
          (patternChar S x c.1 c.2 * v c) * (patternChar S x c'.1 c'.2 * v c'))
        = ∑ c, ∑ x, ∑ c', (patternChar S x c.1 c.2 * v c)
            * (patternChar S x c'.1 c'.2 * v c') :=
          Finset.sum_comm
      _ = ∑ c, ∑ c', ∑ x, (patternChar S x c.1 c.2 * v c)
            * (patternChar S x c'.1 c'.2 * v c') := by
          apply Finset.sum_congr rfl; intro c _
          exact Finset.sum_comm
  have hinner : ∀ c c' : (Fin t → Fin m) × (Fin t → Bool),
      (∑ x, (patternChar S x c.1 c.2 * v c) * (patternChar S x c'.1 c'.2 * v c'))
        = v c * v c' * ((2 : ℝ) ^ (t * m) * char S c.2 * char S c'.2
            * (if (∀ j ∈ S, c.1 j = c'.1 j) then 1 else 0)) := by
    intro c c'
    have hterm : ∀ x : Fin t → Fin m → Bool,
        (patternChar S x c.1 c.2 * v c) * (patternChar S x c'.1 c'.2 * v c')
          = (v c * v c') * (patternChar S x c.1 c.2 * patternChar S x c'.1 c'.2) := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, patternChar_gram]
  have hLHS : (∑ x, (∑ c, patternChar S x c.1 c.2 * v c) ^ 2)
      = (2 : ℝ) ^ (t * m) * ∑ V, ∑ V', (if (∀ j ∈ S, V j = V' j) then
          (∑ w, char S w * v (V, w)) * (∑ w', char S w' * v (V', w')) else 0) := by
    calc (∑ x, (∑ c, patternChar S x c.1 c.2 * v c) ^ 2)
        = ∑ c, ∑ c', ∑ x, (patternChar S x c.1 c.2 * v c)
            * (patternChar S x c'.1 c'.2 * v c') := by
          rw [Finset.sum_congr rfl (fun x _ => hexpand x)]
          exact hswap
      _ = ∑ c, ∑ c', v c * v c' * ((2 : ℝ) ^ (t * m) * char S c.2 * char S c'.2
            * (if (∀ j ∈ S, c.1 j = c'.1 j) then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro c' _
          exact hinner c c'
      _ = ∑ V, ∑ w, ∑ V', ∑ w', v (V, w) * v (V', w')
            * ((2 : ℝ) ^ (t * m) * char S w * char S w'
                * (if (∀ j ∈ S, V j = V' j) then 1 else 0)) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ V, ∑ V', ∑ w, ∑ w', v (V, w) * v (V', w')
            * ((2 : ℝ) ^ (t * m) * char S w * char S w'
                * (if (∀ j ∈ S, V j = V' j) then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro V _
          exact Finset.sum_comm
      _ = (2 : ℝ) ^ (t * m) * ∑ V, ∑ V', (if (∀ j ∈ S, V j = V' j) then
            (∑ w, char S w * v (V, w)) * (∑ w', char S w' * v (V', w')) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro V _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro V' _
          by_cases hagree : ∀ j ∈ S, V j = V' j
          · rw [ite_eq_left hagree, ite_eq_left hagree]
            rw [Finset.sum_mul_sum]
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _
            apply Finset.sum_congr rfl; intro w' _
            ring
          · rw [ite_eq_right hagree, ite_eq_right hagree]
            simp
  have hpair : (∑ V : Fin t → Fin m, ∑ V' : Fin t → Fin m,
      (if (∀ j ∈ S, V j = V' j) then
        (∑ w, char S w * v (V, w)) * (∑ w', char S w' * v (V', w')) else 0))
      ≤ (m : ℝ) ^ (t - S.card) * ∑ V, (∑ w, char S w * v (V, w)) ^ 2 := by
    have hle : ∀ V V' : Fin t → Fin m, (if (∀ j ∈ S, V j = V' j) then
          (∑ w, char S w * v (V, w)) * (∑ w', char S w' * v (V', w')) else 0)
        ≤ (if (∀ j ∈ S, V j = V' j) then
          (((∑ w, char S w * v (V, w)) ^ 2 + (∑ w', char S w' * v (V', w')) ^ 2) / 2)
          else 0) := by
      intro V V'
      by_cases hagree : ∀ j ∈ S, V j = V' j
      · rw [ite_eq_left hagree, ite_eq_left hagree]
        have h := two_mul_le_add_pow_two (∑ w, char S w * v (V, w))
          (∑ w', char S w' * v (V', w'))
        linarith
      · rw [ite_eq_right hagree, ite_eq_right hagree]
    have hA : (∑ V : Fin t → Fin m, ∑ V' : Fin t → Fin m,
        (if (∀ j ∈ S, V j = V' j) then
          (∑ w, char S w * v (V, w)) ^ 2 else 0))
        = (m : ℝ) ^ (t - S.card) * ∑ V, (∑ w, char S w * v (V, w)) ^ 2 := by
      have hinner : ∀ V : Fin t → Fin m,
          (∑ V' : Fin t → Fin m, (if (∀ j ∈ S, V j = V' j) then
            (∑ w, char S w * v (V, w)) ^ 2 else 0))
            = (∑ w, char S w * v (V, w)) ^ 2 * (m : ℝ) ^ (t - S.card) := by
        intro V
        rw [← Finset.sum_filter, Finset.sum_const, agree_class_card' S V, nsmul_eq_mul,
          Nat.cast_pow]
        ring
      rw [Finset.sum_congr rfl (fun V _ => hinner V), ← Finset.sum_mul]
      ring
    have hB : (∑ V : Fin t → Fin m, ∑ V' : Fin t → Fin m,
        (if (∀ j ∈ S, V j = V' j) then
          (∑ w', char S w' * v (V', w')) ^ 2 else 0))
        = (m : ℝ) ^ (t - S.card) * ∑ V, (∑ w, char S w * v (V, w)) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ V' : Fin t → Fin m,
          (∑ V : Fin t → Fin m, (if (∀ j ∈ S, V j = V' j) then
            (∑ w', char S w' * v (V', w')) ^ 2 else 0))
            = (∑ w', char S w' * v (V', w')) ^ 2 * (m : ℝ) ^ (t - S.card) := by
        intro V'
        rw [← Finset.sum_filter, Finset.sum_const, agree_class_card S V', nsmul_eq_mul,
          Nat.cast_pow]
        ring
      rw [Finset.sum_congr rfl (fun V' _ => hinner V'), ← Finset.sum_mul]
      ring
    have hsplit : (∑ V, ∑ V', (if (∀ j ∈ S, V j = V' j) then
          ((∑ w, char S w * v (V, w)) ^ 2 + (∑ w', char S w' * v (V', w')) ^ 2) / 2
          else 0))
        = (m : ℝ) ^ (t - S.card) * ∑ V, (∑ w, char S w * v (V, w)) ^ 2 := by
      have hterm : ∀ V V' : Fin t → Fin m, (if (∀ j ∈ S, V j = V' j) then
            ((∑ w, char S w * v (V, w)) ^ 2 + (∑ w', char S w' * v (V', w')) ^ 2) / 2
            else 0)
          = (((if (∀ j ∈ S, V j = V' j) then (∑ w, char S w * v (V, w)) ^ 2 else 0)
              + (if (∀ j ∈ S, V j = V' j) then (∑ w', char S w' * v (V', w')) ^ 2 else 0))
              / 2) := by
        intro V V'
        by_cases hagree : ∀ j ∈ S, V j = V' j
        · rw [ite_eq_left hagree, ite_eq_left hagree, ite_eq_left hagree]
        · rw [ite_eq_right hagree, ite_eq_right hagree, ite_eq_right hagree]
          norm_num
      have h2 : ∀ V : Fin t → Fin m, (∑ V' : Fin t → Fin m,
          ((if (∀ j ∈ S, V j = V' j) then
              (∑ w, char S w * v (V, w)) ^ 2 else 0)
            + (if (∀ j ∈ S, V j = V' j) then (∑ w', char S w' * v (V', w')) ^ 2 else 0))
            / 2)
          = ((∑ V' : Fin t → Fin m, (if (∀ j ∈ S, V j = V' j) then
                (∑ w, char S w * v (V, w)) ^ 2 else 0))
              + (∑ V' : Fin t → Fin m, (if (∀ j ∈ S, V j = V' j) then
                  (∑ w', char S w' * v (V', w')) ^ 2 else 0))) / 2 := by
        intro V
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun V _ => Finset.sum_congr rfl (fun V' _ => hterm V V')),
        Finset.sum_congr rfl (fun V _ => h2 V)]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hA, hB]
      ring
    calc (∑ V : Fin t → Fin m, ∑ V' : Fin t → Fin m,
        (if (∀ j ∈ S, V j = V' j) then
          (∑ w, char S w * v (V, w)) * (∑ w', char S w' * v (V', w')) else 0))
        ≤ ∑ V : Fin t → Fin m, ∑ V' : Fin t → Fin m,
          (if (∀ j ∈ S, V j = V' j) then
            ((∑ w, char S w * v (V, w)) ^ 2 + (∑ w', char S w' * v (V', w')) ^ 2) / 2
            else 0) := by
          apply Finset.sum_le_sum; intro V _
          apply Finset.sum_le_sum; intro V' _
          exact hle V V'
      _ = (m : ℝ) ^ (t - S.card) * ∑ V, (∑ w, char S w * v (V, w)) ^ 2 := hsplit
  have ha2 : ∀ V : Fin t → Fin m, (∑ w, char S w * v (V, w)) ^ 2
      ≤ (2 : ℝ) ^ t * ∑ w, (v (V, w)) ^ 2 := by
    intro V
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t → Bool))
      (fun w => char S w) (fun w => v (V, w))
    have hchi : (∑ w : Fin t → Bool, (char S w) ^ 2) = (2 : ℝ) ^ t := by
      have h1 : ∀ w : Fin t → Bool, (char S w) ^ 2 = 1 := by
        intro w
        rw [← sq_abs, char_abs]
        norm_num
      rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      simp
    rw [hchi] at hcs
    exact hcs
  have hsum_a2 : (∑ V, (∑ w, char S w * v (V, w)) ^ 2)
      ≤ (2 : ℝ) ^ t * ∑ c, (v c) ^ 2 := by
    calc (∑ V, (∑ w, char S w * v (V, w)) ^ 2)
        ≤ ∑ V, (2 : ℝ) ^ t * ∑ w, (v (V, w)) ^ 2 := by
          apply Finset.sum_le_sum; intro V _
          exact ha2 V
      _ = (2 : ℝ) ^ t * ∑ V, ∑ w, (v (V, w)) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ = (2 : ℝ) ^ t * ∑ c, (v c) ^ 2 := by
          congr 1
          exact (Fintype.sum_prod_type
            (fun c : (Fin t → Fin m) × (Fin t → Bool) => (v c) ^ 2)).symm
  rw [hLHS]
  calc (2 : ℝ) ^ (t * m) * (∑ V, ∑ V', (if (∀ j ∈ S, V j = V' j) then
        (∑ w, char S w * v (V, w)) * (∑ w', char S w' * v (V', w')) else 0))
      ≤ (2 : ℝ) ^ (t * m) * ((m : ℝ) ^ (t - S.card)
          * ∑ V, (∑ w, char S w * v (V, w)) ^ 2) :=
        mul_le_mul_of_nonneg_left hpair (by positivity)
    _ ≤ (2 : ℝ) ^ (t * m) * ((m : ℝ) ^ (t - S.card) * ((2 : ℝ) ^ t * ∑ c, (v c) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_a2 (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (t * m + t) * (m : ℝ) ^ (t - S.card) * ∑ c, (v c) ^ 2 := by
        rw [pow_add]
        ring

/-- Sum-form spectral bound (the `Real.sqrt` form of Sherstov's Theorem 4.3):
the bilinear form of the pattern matrix is bounded by
`√(2^{t·m+t}) · (∑_S |φ̂(S)| · √(m^{t−|S|})) · ‖u‖₂ · ‖v‖₂`.
The exponents are stated with `Real.sqrt` of natural powers rather than
half-integer real powers: `Real.sqrt ((2:ℝ)^(t*m+t))` in place of
`(2:ℝ)^((t*m+t)/2)`, which is the form the squared bounds produce directly. -/
theorem patternMatrix_spectral_bound {t m : ℕ} (φ : (Fin t → Bool) → ℝ)
    (u : (Fin t → Fin m → Bool) → ℝ)
    (v : (Fin t → Fin m) × (Fin t → Bool) → ℝ) :
    |∑ x, ∑ c, u x * patternMatrix φ x c.1 c.2 * v c|
      ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t))
          * (∑ S : Finset (Fin t),
              |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
          * l2norm u * l2norm v := by
  have hdecomp : ∀ (x : Fin t → Fin m → Bool) (V : Fin t → Fin m) (w : Fin t → Bool),
      patternMatrix φ x V w
        = ∑ S : Finset (Fin t), fourierCoeff φ S * patternChar S x V w := by
    intro x V w
    exact fourier_inversion φ (fun j => xor (x j (V j)) (w j))
  have hdist : ∀ (x : Fin t → Fin m → Bool) (c : (Fin t → Fin m) × (Fin t → Bool)),
      u x * (∑ S : Finset (Fin t), fourierCoeff φ S * patternChar S x c.1 c.2) * v c
        = ∑ S : Finset (Fin t),
            u x * (fourierCoeff φ S * patternChar S x c.1 c.2) * v c := by
    intro x c
    rw [Finset.mul_sum, Finset.sum_mul]
  have hswap : (∑ x, ∑ c, u x * patternMatrix φ x c.1 c.2 * v c)
      = ∑ S : Finset (Fin t), fourierCoeff φ S
          * (∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c) := by
    calc (∑ x, ∑ c, u x * patternMatrix φ x c.1 c.2 * v c)
        = ∑ x, ∑ c, ∑ S : Finset (Fin t),
            u x * (fourierCoeff φ S * patternChar S x c.1 c.2) * v c := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro c _
          rw [hdecomp x c.1 c.2]
          exact hdist x c
      _ = ∑ x, ∑ S : Finset (Fin t), ∑ c,
            u x * (fourierCoeff φ S * patternChar S x c.1 c.2) * v c := by
          apply Finset.sum_congr rfl; intro x _
          exact Finset.sum_comm
      _ = ∑ S : Finset (Fin t), ∑ x, ∑ c,
            u x * (fourierCoeff φ S * patternChar S x c.1 c.2) * v c :=
          Finset.sum_comm
      _ = ∑ S : Finset (Fin t), fourierCoeff φ S
            * (∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c) := by
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          ring
  have hcs : ∀ w : (Fin t → Fin m → Bool) → ℝ,
      |∑ x, u x * w x| ≤ l2norm u * l2norm w := by
    intro w
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin t → Fin m → Bool)) u w
    have hle : |∑ x, u x * w x|
        ≤ Real.sqrt ((∑ x, (u x) ^ 2) * (∑ x, (w x) ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (Finset.sum_nonneg (fun x _ => sq_nonneg _))] at hle
    exact hle
  have hperS : ∀ S : Finset (Fin t),
      |∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c|
        ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - S.card))
            * l2norm u * l2norm v := by
    intro S
    have hrewrite : (∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c)
        = ∑ x, u x * (∑ c, patternChar S x c.1 c.2 * v c) := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      ring
    rw [hrewrite]
    calc |∑ x, u x * (∑ c, patternChar S x c.1 c.2 * v c)|
        ≤ l2norm u * l2norm (fun x => ∑ c, patternChar S x c.1 c.2 * v c) := hcs _
      _ = l2norm u * Real.sqrt (∑ x, (∑ c, patternChar S x c.1 c.2 * v c) ^ 2) := rfl
      _ ≤ l2norm u * Real.sqrt ((2 : ℝ) ^ (t * m + t) * (m : ℝ) ^ (t - S.card)
            * ∑ c, (v c) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (patternChar_norm_bound S v)) (l2norm_nonneg u)
      _ = l2norm u * (Real.sqrt ((2 : ℝ) ^ (t * m + t) * (m : ℝ) ^ (t - S.card))
            * l2norm v) := by
          rw [Real.sqrt_mul (by positivity :
            (0 : ℝ) ≤ (2 : ℝ) ^ (t * m + t) * (m : ℝ) ^ (t - S.card))]
          rfl
      _ = Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - S.card))
            * l2norm u * l2norm v := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (t * m + t))]
          ring
  rw [hswap]
  calc |∑ S : Finset (Fin t), fourierCoeff φ S
          * (∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c)|
      ≤ ∑ S : Finset (Fin t), |fourierCoeff φ S
          * (∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S : Finset (Fin t), |fourierCoeff φ S|
          * |∑ x, ∑ c, u x * patternChar S x c.1 c.2 * v c| := by
        apply Finset.sum_congr rfl; intro S _
        rw [abs_mul]
    _ ≤ ∑ S : Finset (Fin t), |fourierCoeff φ S|
          * (Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - S.card))
              * l2norm u * l2norm v) := by
        apply Finset.sum_le_sum; intro S _
        exact mul_le_mul_of_nonneg_left (hperS S) (abs_nonneg _)
    _ = Real.sqrt ((2 : ℝ) ^ (t * m + t))
          * (∑ S : Finset (Fin t),
              |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
          * l2norm u * l2norm v := by
        have hterm : ∀ S : Finset (Fin t),
            |fourierCoeff φ S| * (Real.sqrt ((2 : ℝ) ^ (t * m + t))
              * Real.sqrt ((m : ℝ) ^ (t - S.card)) * l2norm u * l2norm v)
              = Real.sqrt ((2 : ℝ) ^ (t * m + t))
                  * (|fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
                  * l2norm u * l2norm v := by
          intro S; ring
        rw [Finset.sum_congr rfl (fun S _ => hterm S)]
        simp only [Finset.mul_sum, Finset.sum_mul]

/-- Dual-case corollary: if every Fourier coefficient satisfies
`|φ̂(S)| ≤ 2^{-t}` (Sherstov Prop 2.1 form with `‖φ‖₁ = 1`) and every
coefficient below degree `d` vanishes, then the bilinear form is bounded by
`√(2^{t·m+t}) · √(m^{t−d}) · ‖u‖₂ · ‖v‖₂`.

Remark on Sherstov (5.6). With the normalisation the assembly uses
(`K` = pattern matrix of `φ = 2^{-n} m^{-t} ψ`, `n = t·m`), Sherstov's
(5.6) is `‖K‖ ≤ 2^{-(n+t)/2} · m^{-(t+d)/2}`. This corollary as stated
does NOT give (5.6): its hypothesis `|φ̂(S)| ≤ 2^{-t}` throws away the
`2^{-n} m^{-t}` scaling, and applied to `φ = 2^{-n} m^{-t} ψ` it only
gives `|uᵀ K v| ≤ 2^{(n+t)/2} m^{(t−d)/2} ‖u‖ ‖v‖`. Feeding the sharp
per-coefficient bound `|φ̂(S)| ≤ 2^{-n-t} m^{-t}` (from `|ψ̂(S)| ≤ 2^{-t}`
with `‖ψ‖₁ = 1`) into the sum-form bound above instead yields
`‖K‖ ≤ 2^{-(n-t)/2} m^{-(t+d)/2}` — a factor `2^t` weaker than (5.6).
The exact (5.6) is what the MAX form of Thm 4.3 gives
(`‖A‖ = 2^{(n+t)/2} · max_S m^{(t−|S|)/2} |φ̂(S)|`); the `2^t` loss here
is exactly the sum-vs-max loss (summing `2^t` terms instead of taking
the max). The MAX form was deliberately not attempted: it needs a
Bessel/projection argument on top of the orthogonality proved here. -/
theorem patternMatrix_dual_bound {t m d : ℕ} (φ : (Fin t → Bool) → ℝ)
    (hbound : ∀ S : Finset (Fin t), |fourierCoeff φ S| ≤ (2 : ℝ) ^ (-(t : ℤ)))
    (hdeg : ∀ S : Finset (Fin t), S.card < d → fourierCoeff φ S = 0)
    (u : (Fin t → Fin m → Bool) → ℝ)
    (v : (Fin t → Fin m) × (Fin t → Bool) → ℝ) :
    |∑ x, ∑ c, u x * patternMatrix φ x c.1 c.2 * v c|
      ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - d))
          * l2norm u * l2norm v := by
  by_cases hm : m = 0
  · subst hm
    by_cases ht : t = 0
    · subst ht
      have hS0 : ∀ S : Finset (Fin 0), S = ∅ := by
        intro S
        ext j
        exact Fin.elim0 j
      have hsum1 : (∑ S : Finset (Fin 0),
            |fourierCoeff φ S| * Real.sqrt ((0 : ℝ) ^ (0 - S.card)))
          = |fourierCoeff φ ∅| := by
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact hS0 S
        rw [huniv, Finset.sum_singleton]
        simp
      have h5 := patternMatrix_spectral_bound φ u v
      simp only [Nat.zero_mul, Nat.add_zero, pow_zero, Real.sqrt_one,
        Nat.cast_zero] at h5
      rw [hsum1] at h5
      have hphi : |fourierCoeff φ ∅| ≤ 1 := by
        by_cases hd : d = 0
        · subst hd
          have h := hbound ∅
          simpa using h
        · have h0 : (∅ : Finset (Fin 0)).card < d := by
            simp [Nat.pos_of_ne_zero hd]
          rw [hdeg ∅ h0]
          simp
      have hRHS : Real.sqrt ((2 : ℝ) ^ (0 * 0 + 0))
          * Real.sqrt (((0 : ℕ) : ℝ) ^ (0 - d))
          * l2norm u * l2norm v = l2norm u * l2norm v := by
        have e2 : (0 : ℕ) - d = 0 := Nat.sub_eq_zero_of_le (Nat.zero_le d)
        rw [e2]
        simp
      rw [hRHS]
      calc |∑ x, ∑ c, u x * patternMatrix φ x c.1 c.2 * v c|
          ≤ 1 * |fourierCoeff φ ∅| * l2norm u * l2norm v := h5
        _ ≤ 1 * 1 * l2norm u * l2norm v := by
            have h1 : (1 : ℝ) * |fourierCoeff φ ∅| ≤ 1 * 1 :=
              mul_le_mul_of_nonneg_left hphi (by norm_num)
            have h2 := mul_le_mul_of_nonneg_right h1 (l2norm_nonneg u)
            exact mul_le_mul_of_nonneg_right h2 (l2norm_nonneg v)
        _ = l2norm u * l2norm v := by ring
    · have ht0 : 0 < t := Nat.pos_of_ne_zero ht
      have : IsEmpty ((Fin t → Fin 0) × (Fin t → Bool)) :=
        ⟨fun c => (c.1 ⟨0, ht0⟩).elim0⟩
      have hsum0 : (∑ x, ∑ c : (Fin t → Fin 0) × (Fin t → Bool),
            u x * patternMatrix φ x c.1 c.2 * v c) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        exact Fintype.sum_empty _
      rw [hsum0, abs_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (l2norm_nonneg u)) (l2norm_nonneg v)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h5 := patternMatrix_spectral_bound φ u v
    have hsum_le : (∑ S : Finset (Fin t),
          |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
        ≤ Real.sqrt ((m : ℝ) ^ (t - d)) := by
      have hrestrict : (∑ S : Finset (Fin t),
            |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
          = ∑ S ∈ Finset.univ.filter (fun S => d ≤ S.card),
              |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro S _ hS
        have hlt : S.card < d := by
          by_contra hcon
          exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, Nat.le_of_not_lt hcon⟩)
        rw [hdeg S hlt, abs_zero, zero_mul]
      rw [hrestrict]
      have hterm : ∀ S ∈ Finset.univ.filter (fun S => d ≤ S.card),
          |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card))
            ≤ (2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d)) := by
        intro S hS
        rw [Finset.mem_filter] at hS
        have hdS : d ≤ S.card := hS.2
        have hpow : (m : ℝ) ^ (t - S.card) ≤ (m : ℝ) ^ (t - d) :=
          pow_le_pow_right₀ hmR (Nat.sub_le_sub_left hdS t)
        exact mul_le_mul (hbound S) (Real.sqrt_le_sqrt hpow) (Real.sqrt_nonneg _)
          (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      calc ∑ S ∈ Finset.univ.filter (fun S => d ≤ S.card),
            |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card))
          ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin t) => d ≤ S.card),
              ((2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d))) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun S : Finset (Fin t) => d ≤ S.card)).card : ℝ)
              * ((2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ t
              * ((2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d))) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (Real.sqrt_nonneg _))
            have hcard : (Finset.univ.filter
                (fun S : Finset (Fin t) => d ≤ S.card)).card ≤ 2 ^ t := by
              calc (Finset.univ.filter
                    (fun S : Finset (Fin t) => d ≤ S.card)).card
                  ≤ Finset.univ.card := Finset.card_filter_le _ _
                _ = Fintype.card (Finset (Fin t)) := by rw [Finset.card_univ]
                _ = 2 ^ t := by rw [Fintype.card_finset, Fintype.card_fin]
            exact_mod_cast hcard
        _ = Real.sqrt ((m : ℝ) ^ (t - d)) := by
            have h1 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)) = 1 := by
              rw [zpow_neg, zpow_natCast,
                mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ t ≠ 0)]
            calc (2 : ℝ) ^ t * ((2 : ℝ) ^ (-(t : ℤ)) * Real.sqrt ((m : ℝ) ^ (t - d)))
                = ((2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)))
                    * Real.sqrt ((m : ℝ) ^ (t - d)) := by ring
              _ = Real.sqrt ((m : ℝ) ^ (t - d)) := by rw [h1, one_mul]
    calc |∑ x, ∑ c, u x * patternMatrix φ x c.1 c.2 * v c|
        ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t))
            * (∑ S : Finset (Fin t),
                |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
            * l2norm u * l2norm v := h5
      _ ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - d))
            * l2norm u * l2norm v := by
          have h1 : Real.sqrt ((2 : ℝ) ^ (t * m + t))
                * (∑ S : Finset (Fin t),
                    |fourierCoeff φ S| * Real.sqrt ((m : ℝ) ^ (t - S.card)))
              ≤ Real.sqrt ((2 : ℝ) ^ (t * m + t)) * Real.sqrt ((m : ℝ) ^ (t - d)) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
          have h2 := mul_le_mul_of_nonneg_right h1 (l2norm_nonneg u)
          have h3 := mul_le_mul_of_nonneg_right h2 (l2norm_nonneg v)
          exact h3

end Lifting
