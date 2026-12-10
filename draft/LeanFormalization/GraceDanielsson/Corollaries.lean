import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.LorentzSVD
import Mathlib.Algebra.Polynomial.Splits

open scoped Matrix

/-!
# Grace–Danielsson: corollaries (§7 of the paper)

Formalization of Corollaries 10–12 of Trevor Turchan,
"Simplices between ellipsoids: an n-dimensional Grace–Danielsson
theorem via the Lorentz group", Nov 2026.

Every result here is stated **conditional on Theorem 1** (the Lorentz
singular value criterion), which is being proved in the sibling files:
each theorem takes as a hypothesis the instance of Theorem 1 at the
ellipsoid in question,

  `hThm : EllipsoidNested n c T ↔ lorentzCriterion n σ`,

together with the Lorentz SVD data `LorentzSVD n (WE n c T) σ`.
The remaining work is then the explicit algebra of the paper's
§7 block computations. The block computations themselves (the values
of the Lorentz singular values for the ball / axial / diagonal cases)
are proved here in their repaired existential form — the special
singular value is existentially quantified, since `LorentzSVD` does
not pin the spatial ordering of `σ` — via the singular-value counting
framework (the characteristic polynomial of `J Wᵀ J W` plus a
multiplicity count), and the passage from the block data to the
closed-form inequality is proved.

Notation: `σ 0` is the largest Lorentz singular value, `σ (Fin.last n)`
is the last one (`σₙ` in the paper), and `σ i.succ` (`i : Fin n`) are
the spatial ones `σ₁, …, σₙ`.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-! ### Singular-value counting framework

The characteristic polynomial of `J Wᵀ J W` for the diagonal
case, the cone argument showing the largest singular value is a
root of the `2 × 2` block quadratic, and the resulting combined
block lemma: one special value `s ≥ 0` witnesses the sum, trace
and determinant identities simultaneously. -/

/-- The (i,j) entry of A = J Wᵀ J W in sum form. -/
theorem A_entry {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (i j : Fin (n + 1)) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) i j
    = (if i = 0 then (1 : ℝ) else -1) *
      ((WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) 0 i *
       (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) 0 j
       - ∑ l : Fin n, (WE n (Function.update (0 : Fin n → ℝ) k d)
           (Matrix.diagonal a)) l.succ i *
         (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) l.succ j) := by
  set W := WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a) with hW
  have h1 : ∀ x y : Fin (n + 1), (lorentzJ n * Wᵀ * lorentzJ n) x y
      = (if x = 0 then (1 : ℝ) else -1) * W y x * (if y = 0 then (1 : ℝ) else -1) := by
    intro x y
    rw [lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply]
  rw [Matrix.mul_apply]
  have hsum : ∑ l : Fin (n + 1), (lorentzJ n * Wᵀ * lorentzJ n) i l * W l j
      = (if i = 0 then (1 : ℝ) else -1) *
        (W 0 i * W 0 j
          - ∑ l : Fin n, W l.succ i * W l.succ j) := by
    simp only [h1]
    have hfac : ∀ l : Fin (n + 1),
        (if i = 0 then (1 : ℝ) else -1) * W l i * (if l = 0 then (1 : ℝ) else -1) * W l j
          = (if i = 0 then (1 : ℝ) else -1) *
            ((if l = 0 then (1 : ℝ) else -1) * W l i * W l j) := by
      intro l; ring
    rw [Finset.sum_congr rfl (fun l _ => hfac l), ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.succ_ne_zero, ite_false, ite_true]
    have hneg : ∀ x : Fin n, (-1 : ℝ) * W x.succ i * W x.succ j
        = -(W x.succ i * W x.succ j) := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => hneg x), Finset.sum_neg_distrib,
      sub_eq_add_neg, one_mul]
  rw [hsum]

theorem A_apply_zero_zero {a : Fin n → ℝ} {d : ℝ} (k : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) 0 0
      = 1 - d ^ 2 := by
  rw [A_entry n k 0 0]
  simp only [ite_true, one_mul, WE_apply_zero_zero, WE_apply_succ_zero,
    Function.update_apply, Pi.zero_apply]
  have hsum : ∑ l : Fin n, (if l = k then d else 0) * (if l = k then d else 0)
      = d ^ 2 := by
    rw [Finset.sum_eq_single k]
    · simp [pow_two]
    · intro l _ hlk
      simp [hlk]
    · simp
  rw [hsum]

theorem A_apply_zero_succ {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (j : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) 0 j.succ
      = if j = k then -(a k) * d else 0 := by
  rw [A_entry n k 0 j.succ]
  simp only [ite_true, one_mul, WE_apply_zero_zero, WE_apply_zero_succ,
    WE_apply_succ_zero, WE_apply_succ_succ, Matrix.diagonal_apply,
    Function.update_apply, Pi.zero_apply]
  have hsum : ∑ l : Fin n, (if l = k then d else 0) * (if l = j then a l else 0)
      = if j = k then d * a k else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k <;> simp [hjk]
    · intro l _ hlj
      simp [hlj]
    · simp
  rw [hsum]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]; ring
  · rw [if_neg hjk, if_neg hjk]; simp

theorem A_apply_succ_zero {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (i : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) i.succ 0
      = if i = k then (a k) * d else 0 := by
  rw [A_entry n k i.succ 0]
  simp only [Fin.succ_ne_zero, ite_false, WE_apply_zero_zero,
    WE_apply_zero_succ, WE_apply_succ_zero, WE_apply_succ_succ,
    Matrix.diagonal_apply, Function.update_apply, Pi.zero_apply]
  have hsum : ∑ l : Fin n, (if l = i then a l else 0) * (if l = k then d else 0)
      = if i = k then a k * d else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hik : i = k <;> simp [hik]
    · intro l _ hli
      simp [hli]
    · simp
  rw [hsum]
  by_cases hik : i = k <;> simp [hik]

theorem A_apply_succ_succ {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (i j : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) i.succ j.succ
      = if i = j then (a i) ^ 2 else 0 := by
  rw [A_entry n k i.succ j.succ]
  simp only [Fin.succ_ne_zero, ite_false, WE_apply_zero_zero,
    WE_apply_zero_succ, WE_apply_succ_zero, WE_apply_succ_succ,
    Matrix.diagonal_apply, Function.update_apply, Pi.zero_apply]
  have hsum : ∑ l : Fin n, (if l = i then a l else 0) * (if l = j then a l else 0)
      = if i = j then (a i) ^ 2 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, pow_two]
    · intro l _ hli
      simp [hli]
    · simp
  rw [hsum]
  by_cases hij : i = j <;> simp [hij, pow_two]

/-- Charmatrix entry: (0,0). -/
theorem charmatrix_A_zero_zero {a : Fin n → ℝ} {d : ℝ} (k : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)).charmatrix 0 0
      = Polynomial.X - Polynomial.C (1 - d ^ 2) := by
  rw [Matrix.charmatrix_apply_eq, A_apply_zero_zero]

/-- Charmatrix entry: (i.succ, 0). -/
theorem charmatrix_A_succ_zero {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (i : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)).charmatrix
        i.succ 0
      = -Polynomial.C (if i = k then (a k) * d else 0) := by
  rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i), A_apply_succ_zero]

/-- Charmatrix entry: (0, j.succ). -/
theorem charmatrix_A_zero_succ {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (j : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)).charmatrix
        0 j.succ
      = -Polynomial.C (if j = k then -(a k) * d else 0) := by
  rw [Matrix.charmatrix_apply_ne _ _ _ (Ne.symm (Fin.succ_ne_zero j)), A_apply_zero_succ]

/-- Charmatrix entry: (i.succ, j.succ). -/
theorem charmatrix_A_succ_succ {a : Fin n → ℝ} {d : ℝ} (k : Fin n) (i j : Fin n) :
    (lorentzJ n * (WE n (Function.update (0 : Fin n → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ n *
      WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)).charmatrix
        i.succ j.succ
      = if i = j then Polynomial.X - Polynomial.C ((a i) ^ 2) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, A_apply_succ_succ]
    simp
  · rw [Matrix.charmatrix_apply_ne _ _ _ (fun h => hij (Fin.succ_inj.mp h)),
      A_apply_succ_succ]
    simp [hij]

/-- Product over `succAbove` equals product over the erased index. -/
theorem prod_succAbove_eq_prod_erase {M : ℕ} {A : Type*} [CommMonoid A]
    (k : Fin (M + 1)) (f : Fin (M + 1) → A) :
    ∏ j : Fin M, f (Fin.succAbove k j) = ∏ i ∈ Finset.univ.erase k, f i := by
  apply Finset.prod_bij (fun j _ => Fin.succAbove k j)
  · intro j _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩
  · intro x _ y _ hxy
    exact Fin.succAbove_right_injective hxy
  · intro x hx
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
    exact ⟨j, Finset.mem_univ j, hj⟩
  · intro j _
    rfl

/-- The characteristic polynomial of `A = J Wᵀ J W` for `W = WE n c (diagonal a)`
with `c` supported at `k`: it is the product over the decoupled coordinates
times the quadratic of the `2 × 2` block. -/
theorem charpoly_A {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} {d : ℝ} (k : Fin N) :
    (lorentzJ N * (WE N (Function.update (0 : Fin N → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ N *
      WE N (Function.update (0 : Fin N → ℝ) k d) (Matrix.diagonal a)).charpoly
    = (∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (a i ^ 2))) *
      (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X +
        Polynomial.C ((a k) ^ 2)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  set A := lorentzJ (M + 1) * (WE (M + 1) (Function.update (0 : Fin (M + 1) → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ (M + 1) *
      WE (M + 1) (Function.update (0 : Fin (M + 1) → ℝ) k d)
        (Matrix.diagonal a) with hA
  set C := A.charmatrix with hC
  have hC00 : C 0 0 = Polynomial.X - Polynomial.C (1 - d ^ 2) := by
    rw [hC, hA]; exact charmatrix_A_zero_zero (M + 1) k
  have hCsucc0 : ∀ i : Fin (M + 1), C i.succ 0
      = -Polynomial.C (if i = k then (a k) * d else 0) := by
    intro i
    rw [hC, hA]; exact charmatrix_A_succ_zero (M + 1) k i
  have hC0succ : ∀ j : Fin (M + 1), C 0 j.succ
      = -Polynomial.C (if j = k then -(a k) * d else 0) := by
    intro j
    rw [hC, hA]; exact charmatrix_A_zero_succ (M + 1) k j
  have hCsuccsucc : ∀ i j : Fin (M + 1), C i.succ j.succ
      = if i = j then Polynomial.X - Polynomial.C ((a i) ^ 2) else 0 := by
    intro i j
    rw [hC, hA]; exact charmatrix_A_succ_succ (M + 1) k i j
  -- Minor 1: deleting row 0 and column 0 leaves a diagonal matrix.
  have hminor1 : C.submatrix Fin.succ Fin.succ
      = Matrix.diagonal (fun i => Polynomial.X - Polynomial.C ((a i) ^ 2)) := by
    ext i j
    rw [Matrix.submatrix_apply, hCsuccsucc]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij, hij]
  have hdet1 : (C.submatrix Fin.succ Fin.succ).det
      = ∏ i : Fin (M + 1), (Polynomial.X - Polynomial.C ((a i) ^ 2)) := by
    rw [hminor1, Matrix.det_diagonal]
  -- Minor 2: the (k.succ, 0) minor.
  have hdet2 : (C.submatrix (Fin.succAbove k.succ) (Fin.succAbove 0)).det
      = (-1 : Polynomial ℝ) ^ (k : ℕ) * Polynomial.C ((a k) * d) *
        ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2)) := by
    rw [Fin.succAbove_zero]
    rw [Matrix.det_succ_row_zero]
    have hM2 : ∀ j : Fin (M + 1),
        (C.submatrix (Fin.succAbove k.succ) Fin.succ) 0 j
          = -Polynomial.C (if j = k then -(a k) * d else 0) := by
      intro j
      rw [Matrix.submatrix_apply, Fin.succ_succAbove_zero k]
      exact hC0succ j
    have hvan2 : ∀ j : Fin (M + 1), j ∈ Finset.univ → j ≠ k →
        (-1 : Polynomial ℝ) ^ (j : ℕ) *
          (C.submatrix (Fin.succAbove k.succ) Fin.succ) 0 j *
          ((C.submatrix (Fin.succAbove k.succ) Fin.succ).submatrix Fin.succ
            j.succAbove).det = 0 := by
      intro j _ hj
      rw [hM2, if_neg hj]
      simp
    rw [Finset.sum_eq_single k hvan2 (by simp)]
    -- The j = k term.
    have hterm : (-1 : Polynomial ℝ) ^ (k : ℕ) *
          (C.submatrix (Fin.succAbove k.succ) Fin.succ) 0 k *
          ((C.submatrix (Fin.succAbove k.succ) Fin.succ).submatrix Fin.succ
            k.succAbove).det
        = (-1 : Polynomial ℝ) ^ (k : ℕ) * Polynomial.C ((a k) * d) *
          ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2)) := by
      rw [hM2, if_pos rfl]
      have hneg : -Polynomial.C (-(a k) * d) = Polynomial.C ((a k) * d) := by
        simp [map_neg]
      rw [hneg]
      congr 1
      -- The inner minor is diagonal over the remaining coordinates.
      have hcomp : (Fin.succAbove k.succ) ∘ Fin.succ
          = Fin.succ ∘ Fin.succAbove k := by
        funext j
        exact Fin.succ_succAbove_succ k j
      have hinner : ((C.submatrix (Fin.succAbove k.succ) Fin.succ).submatrix
            Fin.succ k.succAbove)
          = Matrix.diagonal (fun j => Polynomial.X -
              Polynomial.C ((a (Fin.succAbove k j)) ^ 2)) := by
        rw [Matrix.submatrix_submatrix, hcomp]
        refine Matrix.ext fun i j => ?_
        rw [Matrix.submatrix_apply]
        simp only [Function.comp_apply]
        rw [hCsuccsucc]
        by_cases hij : i = j
        · subst hij
          simp [Matrix.diagonal_apply_eq]
        · simp [Matrix.diagonal_apply_ne _ hij, hij]
      rw [hinner, Matrix.det_diagonal]
      exact prod_succAbove_eq_prod_erase (M := M) k
        (fun i => Polynomial.X - Polynomial.C ((a i) ^ 2))
    exact hterm
  -- Assemble via Laplace expansion along column 0.
  show C.det = _
  rw [Matrix.det_succ_column C 0, Fin.sum_univ_succ]
  have hvan : ∀ i : Fin (M + 1), i ∈ Finset.univ → i ≠ k →
      (-1 : Polynomial ℝ) ^ ((i.succ : ℕ) + ((0 : Fin (M + 1 + 1)) : ℕ)) *
        C i.succ 0 * (C.submatrix i.succ.succAbove (0 : Fin (M + 1 + 1)).succAbove).det
        = 0 := by
    intro i _ hi
    rw [hCsucc0, if_neg hi]
    simp
  rw [Finset.sum_eq_single k hvan (by simp)]
  -- The i = 0 term.
  have hterm0 : (-1 : Polynomial ℝ) ^ (((0 : Fin (M + 1 + 1)) : ℕ) +
        ((0 : Fin (M + 1 + 1)) : ℕ)) * C 0 0 *
        (C.submatrix (0 : Fin (M + 1 + 1)).succAbove
          (0 : Fin (M + 1 + 1)).succAbove).det
      = (Polynomial.X - Polynomial.C (1 - d ^ 2)) *
        ∏ i : Fin (M + 1), (Polynomial.X - Polynomial.C ((a i) ^ 2)) := by
    rw [Fin.succAbove_zero]
    simp [hC00, hdet1]
  -- The i = k.succ term.
  have htermk : (-1 : Polynomial ℝ) ^ ((k.succ : ℕ) + ((0 : Fin (M + 1 + 1)) : ℕ)) *
        C k.succ 0 * (C.submatrix k.succ.succAbove
          (0 : Fin (M + 1 + 1)).succAbove).det
      = (-1 : Polynomial ℝ) ^ ((k : ℕ) + 1) * (-Polynomial.C ((a k) * d)) *
        ((-1 : Polynomial ℝ) ^ (k : ℕ) * Polynomial.C ((a k) * d) *
          ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2))) := by
    simp only [Fin.val_succ, Fin.val_zero, add_zero]
    rw [hCsucc0, if_pos rfl, hdet2]
  rw [hterm0, htermk]
  -- Factor out the product over the erased index.
  have hsplit : ∏ i : Fin (M + 1), (Polynomial.X - Polynomial.C ((a i) ^ 2))
      = (Polynomial.X - Polynomial.C ((a k) ^ 2)) *
        ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  rw [hsplit]
  have hsign : (-1 : Polynomial ℝ) ^ ((k : ℕ) + 1) * (-1 : Polynomial ℝ) ^ (k : ℕ)
      = -1 := by
    rw [← pow_add]
    have h : (k : ℕ) + 1 + (k : ℕ) = 2 * (k : ℕ) + 1 := by ring
    rw [h]
    exact Odd.neg_one_pow ⟨(k : ℕ), rfl⟩
  have hpoly : (Polynomial.X - Polynomial.C (1 - d ^ 2)) *
        (Polynomial.X - Polynomial.C ((a k) ^ 2)) +
        Polynomial.C (((a k) ^ 2) * d ^ 2)
      = Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X +
        Polynomial.C ((a k) ^ 2) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one]
    ring
  have hC2 : (-Polynomial.C ((a k) * d)) * Polynomial.C ((a k) * d)
      = -Polynomial.C (((a k) ^ 2) * d ^ 2) := by
    have hxx : ((a k) * d) * ((a k) * d) = (a k) ^ 2 * d ^ 2 := by ring
    rw [neg_mul, ← map_mul, hxx]
  calc (Polynomial.X - Polynomial.C (1 - d ^ 2)) *
          ((Polynomial.X - Polynomial.C ((a k) ^ 2)) *
            ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2)))
        + (-1 : Polynomial ℝ) ^ ((k : ℕ) + 1) * (-Polynomial.C ((a k) * d)) *
          ((-1 : Polynomial ℝ) ^ (k : ℕ) * Polynomial.C ((a k) * d) *
            ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2)))
      = (∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2))) *
          ((Polynomial.X - Polynomial.C (1 - d ^ 2)) *
            (Polynomial.X - Polynomial.C ((a k) ^ 2)) +
            (-1 : Polynomial ℝ) ^ ((k : ℕ) + 1) * (-Polynomial.C ((a k) * d)) *
              ((-1 : Polynomial ℝ) ^ (k : ℕ) * Polynomial.C ((a k) * d))) := by
        ring
    _ = (∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2))) *
          ((Polynomial.X - Polynomial.C (1 - d ^ 2)) *
            (Polynomial.X - Polynomial.C ((a k) ^ 2)) +
            Polynomial.C (((a k) ^ 2) * d ^ 2)) := by
        congr 2
        rw [show (-1 : Polynomial ℝ) ^ ((k : ℕ) + 1) * (-Polynomial.C ((a k) * d)) *
              ((-1 : Polynomial ℝ) ^ (k : ℕ) * Polynomial.C ((a k) * d))
            = ((-1 : Polynomial ℝ) ^ ((k : ℕ) + 1) * (-1 : Polynomial ℝ) ^ (k : ℕ)) *
              ((-Polynomial.C ((a k) * d)) * Polynomial.C ((a k) * d)) by ring,
          hsign, hC2]
        simp
    _ = (∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C ((a i) ^ 2))) *
          (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X +
            Polynomial.C ((a k) ^ 2)) := by
        rw [hpoly]

/-- Row 0 of `A *ᵥ v`. -/
theorem A_mulVec_zero {N : ℕ} {a : Fin N → ℝ} {d : ℝ} (k : Fin N)
    (v : Fin (N + 1) → ℝ) :
    ((lorentzJ N * (WE N (Function.update (0 : Fin N → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ N *
      WE N (Function.update (0 : Fin N → ℝ) k d) (Matrix.diagonal a)) *ᵥ v) 0
    = (1 - d ^ 2) * v 0 - (a k) * d * v k.succ := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, A_apply_zero_zero]
  have hsum : ∑ j : Fin N, (lorentzJ N * (WE N (Function.update (0 : Fin N → ℝ) k d)
        (Matrix.diagonal a))ᵀ * lorentzJ N *
        WE N (Function.update (0 : Fin N → ℝ) k d) (Matrix.diagonal a)) 0 j.succ *
        v j.succ
      = -(a k) * d * v k.succ := by
    rw [Finset.sum_eq_single k]
    · rw [A_apply_zero_succ, if_pos rfl]
    · intro j _ hjk
      rw [A_apply_zero_succ, if_neg hjk, zero_mul]
    · simp
  rw [hsum]
  ring

/-- Row `k.succ` of `A *ᵥ v`. -/
theorem A_mulVec_succ {N : ℕ} {a : Fin N → ℝ} {d : ℝ} (k : Fin N)
    (v : Fin (N + 1) → ℝ) :
    ((lorentzJ N * (WE N (Function.update (0 : Fin N → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ N *
      WE N (Function.update (0 : Fin N → ℝ) k d) (Matrix.diagonal a)) *ᵥ v) k.succ
    = (a k) * d * v 0 + (a k) ^ 2 * v k.succ := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, A_apply_succ_zero, if_pos rfl]
  have hsum : ∑ j : Fin N, (lorentzJ N * (WE N (Function.update (0 : Fin N → ℝ) k d)
        (Matrix.diagonal a))ᵀ * lorentzJ N *
        WE N (Function.update (0 : Fin N → ℝ) k d) (Matrix.diagonal a)) k.succ j.succ *
        v j.succ
      = (a k) ^ 2 * v k.succ := by
    rw [Finset.sum_eq_single k]
    · rw [A_apply_succ_succ, if_pos rfl]
    · intro j _ hjk
      rw [A_apply_succ_succ, if_neg (Ne.symm hjk), zero_mul]
    · simp
  rw [hsum]

/-- If `v` is a nonzero future cone vector and an eigenvector of `A` with
eigenvalue `λ`, then `λ` is a root of the block quadratic. -/
theorem cone_eigenvalue_root {N : ℕ} {a : Fin N → ℝ} {d : ℝ} (k : Fin N)
    {v : Fin (N + 1) → ℝ} {lam : ℝ}
    (hv : v ∈ LorentzCone N) (hv0 : v ≠ 0)
    (heig : (lorentzJ N * (WE N (Function.update (0 : Fin N → ℝ) k d)
      (Matrix.diagonal a))ᵀ * lorentzJ N *
      WE N (Function.update (0 : Fin N → ℝ) k d) (Matrix.diagonal a)) *ᵥ v
      = lam • v) :
    lam ^ 2 - (1 - d ^ 2 + (a k) ^ 2) * lam + (a k) ^ 2 = 0 := by
  have h0 := congrFun heig 0
  have hk := congrFun heig k.succ
  simp only [A_mulVec_zero, A_mulVec_succ, Pi.smul_apply, smul_eq_mul] at h0 hk
  have hq0 : (lam ^ 2 - (1 - d ^ 2 + (a k) ^ 2) * lam + (a k) ^ 2) * v 0 = 0 := by
    linear_combination ((a k) ^ 2 - lam) * h0 + ((a k) * d) * hk
  have hqk : (lam ^ 2 - (1 - d ^ 2 + (a k) ^ 2) * lam + (a k) ^ 2) * v k.succ
      = 0 := by
    linear_combination (-((a k) * d)) * h0 + (1 - d ^ 2 - lam) * hk
  by_contra hq
  have hv0' : v 0 = 0 := by
    rcases mul_eq_zero.mp hq0 with h | h
    · exact absurd h hq
    · exact h
  have hvk : v k.succ = 0 := by
    rcases mul_eq_zero.mp hqk with h | h
    · exact absurd h hq
    · exact h
  have hsum0 : ∑ i : Fin N, (v i.succ) ^ 2 = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    calc ∑ i : Fin N, (v i.succ) ^ 2 ≤ (v 0) ^ 2 := hv.2
      _ = 0 := by rw [hv0']; norm_num
  have hall : ∀ i : Fin N, v i.succ = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (v i.succ))).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  apply hv0
  funext i
  refine Fin.cases ?_ ?_ i
  · exact hv0'
  · exact fun i' => hall i'

/-- The key similarity identity, re-derived from the SVD data
(the computation inside `lorentzSingularValues_spec`). -/
theorem key_identity {N : ℕ} {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {σ : Fin (N + 1) → ℝ} {Λ P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hΛ : IsLorentz N Λ) (hP : IsLorentz N P)
    (hWP : W * P = Λ * Matrix.diagonal σ) :
    (lorentzJ N * Wᵀ * lorentzJ N * W) * P
      = P * Matrix.diagonal (fun i => σ i ^ 2) := by
  have hS : (lorentzJ N * Pᵀ * lorentzJ N) * P = 1 := lorentz_left_inv N hP.1
  have hPS : P * (lorentzJ N * Pᵀ * lorentzJ N) = 1 := lorentz_right_inv N hP.1
  have hJSig : lorentzJ N * Matrix.diagonal σ * lorentzJ N * Matrix.diagonal σ
      = Matrix.diagonal (fun i => σ i ^ 2) := by
    have h1 : lorentzJ N * Matrix.diagonal σ * lorentzJ N = Matrix.diagonal σ := by
      simp only [lorentzJ, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    calc lorentzJ N * Matrix.diagonal σ * lorentzJ N * Matrix.diagonal σ
        = (lorentzJ N * Matrix.diagonal σ * lorentzJ N) * Matrix.diagonal σ := rfl
      _ = Matrix.diagonal σ * Matrix.diagonal σ := by rw [h1]
      _ = Matrix.diagonal (fun i => σ i ^ 2) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          simp [pow_two]
  have hW : W = Λ * Matrix.diagonal σ * (lorentzJ N * Pᵀ * lorentzJ N) := by
    calc W = W * 1 := (Matrix.mul_one W).symm
      _ = W * (P * (lorentzJ N * Pᵀ * lorentzJ N)) := by rw [hPS]
      _ = (W * P) * (lorentzJ N * Pᵀ * lorentzJ N) := by simp only [Matrix.mul_assoc]
      _ = (Λ * Matrix.diagonal σ) * (lorentzJ N * Pᵀ * lorentzJ N) := by rw [hWP]
  have hWT : Wᵀ = (lorentzJ N * P * lorentzJ N) * (Matrix.diagonal σ * Λᵀ) := by
    have hST : (lorentzJ N * Pᵀ * lorentzJ N)ᵀ = lorentzJ N * P * lorentzJ N := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        lorentzJ_transpose, Matrix.mul_assoc]
    calc Wᵀ = (Λ * Matrix.diagonal σ * (lorentzJ N * Pᵀ * lorentzJ N))ᵀ := by rw [hW]
      _ = (lorentzJ N * Pᵀ * lorentzJ N)ᵀ * (Λ * Matrix.diagonal σ)ᵀ :=
          Matrix.transpose_mul _ _
      _ = (lorentzJ N * Pᵀ * lorentzJ N)ᵀ * (Matrix.diagonal σ * Λᵀ) := by
          congr 1
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = (lorentzJ N * P * lorentzJ N) * (Matrix.diagonal σ * Λᵀ) := by rw [hST]
  have hJA : lorentzJ N * (lorentzJ N * P * lorentzJ N) = P * lorentzJ N := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lorentzJ_mul_self, Matrix.one_mul]
  calc (lorentzJ N * Wᵀ * lorentzJ N * W) * P
      = lorentzJ N * Wᵀ * lorentzJ N * (W * P) := by simp only [Matrix.mul_assoc]
    _ = lorentzJ N * Wᵀ * lorentzJ N * (Λ * Matrix.diagonal σ) := by rw [hWP]
    _ = lorentzJ N * ((lorentzJ N * P * lorentzJ N) * (Matrix.diagonal σ * Λᵀ)) *
          lorentzJ N * (Λ * Matrix.diagonal σ) := by rw [hWT]
    _ = (lorentzJ N * (lorentzJ N * P * lorentzJ N)) * (Matrix.diagonal σ * Λᵀ) *
          lorentzJ N * (Λ * Matrix.diagonal σ) := by simp only [Matrix.mul_assoc]
    _ = (P * lorentzJ N) * (Matrix.diagonal σ * Λᵀ) * lorentzJ N *
          (Λ * Matrix.diagonal σ) := by rw [hJA]
    _ = P * lorentzJ N * Matrix.diagonal σ * (Λᵀ * lorentzJ N * Λ) *
          Matrix.diagonal σ := by simp only [Matrix.mul_assoc]
    _ = P * lorentzJ N * Matrix.diagonal σ * lorentzJ N * Matrix.diagonal σ := by
        rw [hΛ.1]
    _ = P * (lorentzJ N * Matrix.diagonal σ * lorentzJ N * Matrix.diagonal σ) := by
        simp only [Matrix.mul_assoc]
    _ = P * Matrix.diagonal (fun i => σ i ^ 2) := by rw [hJSig]

/-- The first column of `P` is an eigenvector of `A` with eigenvalue `σ 0 ^ 2`. -/
theorem eigen_p0 {N : ℕ} {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {σ : Fin (N + 1) → ℝ} {Λ P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hΛ : IsLorentz N Λ) (hP : IsLorentz N P)
    (hWP : W * P = Λ * Matrix.diagonal σ) :
    (lorentzJ N * Wᵀ * lorentzJ N * W) *ᵥ (P *ᵥ Pi.single 0 1)
      = (σ 0 ^ 2) • (P *ᵥ Pi.single 0 1) := by
  have hkey := key_identity hΛ hP hWP
  calc (lorentzJ N * Wᵀ * lorentzJ N * W) *ᵥ (P *ᵥ Pi.single 0 1)
      = ((lorentzJ N * Wᵀ * lorentzJ N * W) * P) *ᵥ Pi.single 0 1 := by
        rw [Matrix.mulVec_mulVec]
    _ = (P * Matrix.diagonal (fun i => σ i ^ 2)) *ᵥ Pi.single 0 1 := by rw [hkey]
    _ = P *ᵥ (Matrix.diagonal (fun i => σ i ^ 2) *ᵥ Pi.single 0 1) := by
        rw [Matrix.mulVec_mulVec]
    _ = P *ᵥ ((σ 0 ^ 2) • Pi.single 0 1) := by
        congr 1
        funext j
        rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
    _ = (σ 0 ^ 2) • (P *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_smul]

/-- The standard time vector lies in the future cone. -/
theorem e0_mem_cone {N : ℕ} : (Pi.single (0 : Fin (N + 1)) (1 : ℝ)) ∈ LorentzCone N := by
  refine ⟨by simp, ?_⟩
  have : ∀ i : Fin N, ((Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ)
      i.succ) ^ 2 = 0 := by
    intro i
    simp [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  simp only [this]
  simp

/-- The first column of `P` lies in the future cone. -/
theorem p0_mem_cone {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : IsLorentz N P) :
    (P *ᵥ Pi.single (0 : Fin (N + 1)) (1 : ℝ)) ∈ LorentzCone N :=
  hP.2 _ e0_mem_cone

/-- The first column of `P` is nonzero. -/
theorem p0_ne_zero {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : IsLorentz N P) :
    (P *ᵥ Pi.single (0 : Fin (N + 1)) (1 : ℝ)) ≠ 0 := by
  apply IsLorentz.apply_ne_zero N hP
  simp

/-- The multiset of singular values splits off its first element. -/
theorem univ_val_map_succ {N : ℕ} (f : Fin (N + 1) → ℝ) :
    Finset.univ.val.map f
      = f 0 ::ₘ Finset.univ.val.map (fun i : Fin N => f i.succ) := by
  simp only [Fin.univ_val_map]
  rw [List.ofFn_succ]
  rfl

/-- Degree bound for the linear part of the block quadratic. -/
theorem quad_deg_lt {c r : ℝ} :
    (-(Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X)
      + Polynomial.C (r ^ 2)).degree < 2 := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
  have h1 : (-(Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X)).degree ≤ 1 := by
    rw [Polynomial.degree_neg]
    exact Polynomial.degree_C_mul_X_le _
  have h2 : (Polynomial.C (r ^ 2)).degree ≤ 0 := Polynomial.degree_C_le
  exact lt_of_le_of_lt (max_le_max h1 h2) (by decide)

/-- The block quadratic is monic. -/
theorem quad_monic {c r : ℝ} :
    (Polynomial.X ^ 2 - Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X
      + Polynomial.C (r ^ 2)).Monic := by
  have h : Polynomial.X ^ 2 - Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X
      + Polynomial.C (r ^ 2)
      = Polynomial.X ^ 2 + (-(Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X)
        + Polynomial.C (r ^ 2)) := by ring
  rw [h]
  exact Polynomial.monic_X_pow_add quad_deg_lt

/-- The block quadratic has degree 2. -/
theorem quad_natDegree {c r : ℝ} :
    (Polynomial.X ^ 2 - Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X
      + Polynomial.C (r ^ 2)).natDegree = 2 := by
  have h : Polynomial.X ^ 2 - Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X
      + Polynomial.C (r ^ 2)
      = Polynomial.X ^ 2 + (-(Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X)
        + Polynomial.C (r ^ 2)) := by ring
  rw [h]
  have hlt : (-(Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X)
      + Polynomial.C (r ^ 2)).natDegree
      < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_X_pow (R := ℝ)]
    have h1 : (-(Polynomial.C (1 - c ^ 2 + r ^ 2) * Polynomial.X)).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_neg]
      have hle := Polynomial.natDegree_C_mul_X_pow_le (1 - c ^ 2 + r ^ 2) (1 : ℕ)
      simpa using hle
    have h2 : (Polynomial.C (r ^ 2)).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_add_le _ _)
      (max_le_max h1 h2)) (by decide)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_X_pow (R := ℝ)]

/-- Linear coefficient of a monic quadratic in the form `X^2 - C u * X + C v`. -/
theorem coeff_one_X_sq_sub {u v : ℝ} :
    (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v).coeff 1 = -u := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

/-- Constant coefficient of a monic quadratic in the form `X^2 - C u * X + C v`. -/
theorem coeff_zero_X_sq_sub {u v : ℝ} :
    (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v).coeff 0 = v := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

/-- Expanding the factorized form of a monic quadratic. -/
theorem quad_factor_expand {α β : ℝ} :
    (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)
      = Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X
        + Polynomial.C (α * β) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- The combined repaired block lemma: one special value `s ≥ 0` witnesses
the sum, trace and determinant identities simultaneously. -/
theorem block_combined {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    {d : ℝ} (k : Fin N) {σ : Fin (N + 1) → ℝ}
    (hSVD : LorentzSVD N (WE N (Function.update (0 : Fin N → ℝ) k d)
      (Matrix.diagonal a)) σ) :
    ∃ s, 0 ≤ s ∧ (∑ i : Fin N, σ i.succ = (∑ i ∈ Finset.univ.erase k, a i) + s)
      ∧ (σ 0) ^ 2 + s ^ 2 = 1 - d ^ 2 + (a k) ^ 2 ∧ σ 0 * s = a k ∧ s ≤ σ 0 := by
  -- Charpoly identity: the two descriptions of `A.charpoly` agree.
  have hspec := (lorentzSingularValues_spec N hSVD).2
  obtain ⟨Λ, P, hΛ, hP, hWP, _hσ0, hσ⟩ := hSVD
  have hchar := charpoly_A hN (a := a) (d := d) (k := k)
  have hpoly : (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (σ i ^ 2)))
      = (∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (a i ^ 2)))
        * (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
          + Polynomial.C ((a k) ^ 2)) := by
    rw [← hspec]
    exact hchar
  -- Roots multiset identity.
  have hprod_ne : (∏ i ∈ Finset.univ.erase k,
      (Polynomial.X - Polynomial.C (a i ^ 2))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Polynomial.X_sub_C_ne_zero _
  have hq_ne : (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
      + Polynomial.C ((a k) ^ 2)) ≠ 0 :=
    (quad_monic (c := d) (r := a k)).ne_zero
  have hroots : Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2)
      = (Finset.univ.erase k).val.map (fun i : Fin N => a i ^ 2)
        + (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
          + Polynomial.C ((a k) ^ 2)).roots := by
    have hL : (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (σ i ^ 2))).roots
        = Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2) := by
      have h2 := Polynomial.roots_multiset_prod_X_sub_C
        (Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2))
      rwa [Multiset.map_map] at h2
    have hR : ((∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (a i ^ 2)))
        * (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
          + Polynomial.C ((a k) ^ 2))).roots
        = (Finset.univ.erase k).val.map (fun i : Fin N => a i ^ 2)
          + (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
            + Polynomial.C ((a k) ^ 2)).roots := by
      rw [Polynomial.roots_mul (mul_ne_zero hprod_ne hq_ne)]
      congr 1
      have h3 := Polynomial.roots_multiset_prod_X_sub_C
        ((Finset.univ.erase k).val.map (fun i : Fin N => a i ^ 2))
      rwa [Multiset.map_map] at h3
    rw [← hL, hpoly]
    exact hR
  -- The quadratic has exactly two roots.
  have hcard : (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
      + Polynomial.C ((a k) ^ 2)).roots.card = 2 := by
    have h1 := congrArg Multiset.card hroots
    simp only [Multiset.card_map, Multiset.card_add] at h1
    have hu : (Finset.univ : Finset (Fin (N + 1))).val.card = N + 1 := by simp
    have he : (Finset.univ.erase k).val.card = N - 1 := by
      have h : (Finset.univ.erase k).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      exact h
    rw [hu, he] at h1
    omega
  obtain ⟨α, β, hαβ⟩ := Multiset.card_eq_two.mp hcard
  -- The quadratic splits (it has two roots and degree two).
  have hqsplit : Polynomial.Splits (Polynomial.X ^ 2
      - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
      + Polynomial.C ((a k) ^ 2)) := by
    rw [Polynomial.splits_iff_card_roots, quad_natDegree (c := d) (r := a k)]
    exact hcard
  -- The quadratic factors as `(X - α)(X - β)`.
  have hqfac : (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
      + Polynomial.C ((a k) ^ 2))
      = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
    have h1 := hqsplit.eq_prod_roots_of_monic (quad_monic (c := d) (r := a k))
    rw [hαβ] at h1
    simpa using h1
  -- Vieta relations, by comparing coefficients of the factorized form.
  have hsum_ab : α + β = 1 - d ^ 2 + (a k) ^ 2 := by
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
        + Polynomial.C ((a k) ^ 2)).coeff 1
        = ((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)).coeff 1 := by
      rw [hqfac]
    rw [quad_factor_expand] at h1
    simp only [coeff_one_X_sq_sub] at h1
    exact (neg_inj.mp h1).symm
  have hprod_ab : α * β = (a k) ^ 2 := by
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
        + Polynomial.C ((a k) ^ 2)).coeff 0
        = ((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)).coeff 0 := by
      rw [hqfac]
    rw [quad_factor_expand] at h1
    simp only [coeff_zero_X_sq_sub] at h1
    exact h1.symm
  -- The cone argument: `σ 0 ^ 2` is one of the two roots.
  have hcone : (σ 0 ^ 2) ^ 2 - (1 - d ^ 2 + (a k) ^ 2) * (σ 0 ^ 2) + (a k) ^ 2 = 0 :=
    cone_eigenvalue_root k (p0_mem_cone hP) (p0_ne_zero hP) (eigen_p0 hΛ hP hWP)
  have hroot0 : σ 0 ^ 2 = α ∨ σ 0 ^ 2 = β := by
    have heval : Polynomial.eval (σ 0 ^ 2) (Polynomial.X ^ 2
        - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
        + Polynomial.C ((a k) ^ 2)) = 0 := by
      have h1 : Polynomial.eval (σ 0 ^ 2) (Polynomial.X ^ 2
          - Polynomial.C (1 - d ^ 2 + (a k) ^ 2) * Polynomial.X
          + Polynomial.C ((a k) ^ 2))
          = (σ 0 ^ 2) ^ 2 - (1 - d ^ 2 + (a k) ^ 2) * (σ 0 ^ 2) + (a k) ^ 2 := by
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [h1]
      exact hcone
    rw [hqfac] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heval
    rcases mul_eq_zero.mp heval with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  -- Both roots are squares of singular values, hence `≤ σ 0 ^ 2` and `≥ 0`.
  have hα0 : 0 ≤ α := by
    have hmem : α ∈ Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2) := by
      rw [hroots, hαβ]
      simp
    rw [Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact sq_nonneg _
  have hβ0 : 0 ≤ β := by
    have hmem : β ∈ Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2) := by
      rw [hroots, hαβ]
      simp
    rw [Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact sq_nonneg _
  have hα_le : α ≤ σ 0 ^ 2 := by
    have hmem : α ∈ Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2) := by
      rw [hroots, hαβ]
      simp
    rw [Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact pow_le_pow_left₀ (hσ i).1 (hσ i).2 2
  have hβ_le : β ≤ σ 0 ^ 2 := by
    have hmem : β ∈ Finset.univ.val.map (fun i : Fin (N + 1) => σ i ^ 2) := by
      rw [hroots, hαβ]
      simp
    rw [Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact pow_le_pow_left₀ (hσ i).1 (hσ i).2 2
  -- Hence `σ 0 ^ 2` is the larger root and `s ^ 2` the smaller.
  have hmax : σ 0 ^ 2 = max α β := by
    rcases hroot0 with h | h
    · rw [h]
      exact (max_eq_left (h ▸ hβ_le)).symm
    · rw [h]
      exact (max_eq_right (h ▸ hα_le)).symm
  have hs2 : (Real.sqrt (min α β)) ^ 2 = min α β :=
    Real.sq_sqrt (le_min hα0 hβ0)
  refine ⟨Real.sqrt (min α β), Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  have hS : Finset.univ.val.map (fun i : Fin N => σ i.succ ^ 2)
      = (Finset.univ.erase k).val.map (fun i : Fin N => a i ^ 2)
        + {Real.sqrt (min α β) ^ 2} := by
    have hM := hroots
    rw [univ_val_map_succ, hαβ] at hM
    have hpair : ({α, β} : Multiset ℝ) = {σ 0 ^ 2, Real.sqrt (min α β) ^ 2} := by
      rcases hroot0 with h | h
      · have hsb : (Real.sqrt (min α β)) ^ 2 = β := by
          rw [hs2, min_eq_right (h ▸ hβ_le)]
        have e1 : α = σ 0 ^ 2 := h.symm
        have e2 : β = (Real.sqrt (min α β)) ^ 2 := hsb.symm
        nth_rewrite 1 [e1]
        nth_rewrite 1 [e2]
        rfl
      · have hsb : (Real.sqrt (min α β)) ^ 2 = α := by
          rw [hs2, min_eq_left (h ▸ hα_le)]
        have e1 : α = (Real.sqrt (min α β)) ^ 2 := hsb.symm
        have e2 : β = σ 0 ^ 2 := h.symm
        nth_rewrite 1 [e2]
        nth_rewrite 1 [e1]
        exact Multiset.pair_comm _ _
    rw [hpair] at hM
    rw [show ({σ 0 ^ 2, Real.sqrt (min α β) ^ 2} : Multiset ℝ)
        = σ 0 ^ 2 ::ₘ {Real.sqrt (min α β) ^ 2} from rfl,
      Multiset.add_cons] at hM
    exact (Multiset.cons_inj_right _).mp hM
  -- Sum identity, via square roots.
  · have h1 : ∑ i : Fin N, σ i.succ = ∑ i : Fin N, Real.sqrt (σ i.succ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Real.sqrt_sq (hσ i.succ).1).symm
    rw [h1]
    have h2 : ∑ i : Fin N, Real.sqrt (σ i.succ ^ 2)
        = ((Finset.univ.val.map (fun i : Fin N => σ i.succ ^ 2)).map Real.sqrt).sum := by
      show (Finset.univ.val.map (fun i : Fin N => Real.sqrt (σ i.succ ^ 2))).sum = _
      rw [Multiset.map_map]
      rfl
    rw [h2, hS, Multiset.map_add, Multiset.sum_add]
    congr 1
    · rw [Multiset.map_map]
      show (∑ i ∈ Finset.univ.erase k, Real.sqrt (a i ^ 2))
        = ∑ i ∈ Finset.univ.erase k, a i
      exact Finset.sum_congr rfl fun i _ => Real.sqrt_sq (ha i)
    · simp only [Multiset.map_singleton, Multiset.sum_singleton]
      exact Real.sqrt_sq (Real.sqrt_nonneg _)
  -- Trace identity.
  · rw [hs2, hmax, max_add_min]
    exact hsum_ab
  -- Determinant identity.
  · have hmm : max α β * min α β = α * β := by
      rcases le_total α β with h | h
      · rw [max_eq_right h, min_eq_left h, mul_comm]
      · rw [max_eq_left h, min_eq_right h]
    have h1 : σ 0 * Real.sqrt (min α β)
        = Real.sqrt ((σ 0) ^ 2 * min α β) := by
      conv_lhs => rw [← Real.sqrt_sq (hσ 0).1]
      rw [← Real.sqrt_mul (sq_nonneg _)]
    rw [h1, hmax, hmm, hprod_ab]
    exact Real.sqrt_sq (ha k)
  -- The special value does not exceed the largest singular value.
  · have hle : min α β ≤ (σ 0) ^ 2 := by
      rw [hmax]
      exact min_le_max
    calc Real.sqrt (min α β) ≤ Real.sqrt ((σ 0) ^ 2) := Real.sqrt_le_sqrt hle
      _ = σ 0 := Real.sqrt_sq (hσ 0).1


/-! ### Corollary 10: Egan's conjecture -/

/-- The combined repaired Egan block facts: one special value `s ≥ 0`
witnesses the sum, trace and determinant identities simultaneously. -/
theorem egan_block_combined {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    ∃ s, 0 ≤ s ∧ (∑ i : Fin n, σ i.succ = ((n : ℝ) - 1) * r + s)
      ∧ (σ 0) ^ 2 + s ^ 2 = 1 - d ^ 2 + r ^ 2 ∧ σ 0 * s = r ∧ s ≤ σ 0 := by
  have hk : n - 1 < n := by omega
  have hSVD' : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, hk⟩ d)
        (Matrix.diagonal (fun _ => r))) σ := by
    rwa [Matrix.smul_one_eq_diagonal] at hSVD
  obtain ⟨s, hs0, hsum, htr, hdet, hsle⟩ :=
    block_combined (by omega : 0 < n) (a := fun _ => r) (fun _ => hr)
      (⟨n - 1, hk⟩ : Fin n) hSVD'
  have hcard : (∑ i ∈ Finset.univ.erase (⟨n - 1, hk⟩ : Fin n), (fun _ => r) i)
      = ((n : ℝ) - 1) * r := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  refine ⟨s, hs0, ?_, htr, hdet, hsle⟩
  rw [hsum, hcard]

/-- Paper §7, proof of Corollary 10: the coordinates `1, …, n - 1`
decouple and give `σ₁ = ⋯ = σ_{n-1} = r`, so the sum of the spatial
Lorentz singular values is `(n - 1) r + s`, where `s ≥ 0` is the
remaining (special) singular value.

This is the repaired existential form: the original statement with
`σ (Fin.last n)` in place of `s` was false, since the `LorentzSVD`
hypothesis does not pin the spatial ordering of `σ` (a spatial
permutation matrix, which is Lorentz, swaps the special value off the
distinguished index; e.g. `n = 2`, `d = 1/2`, `r = 1/5`). Proved from
`egan_block_combined`, the combined block lemma of the counting
framework. -/
theorem egan_block_sum {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    ∃ s, 0 ≤ s ∧ ∑ i : Fin n, σ i.succ = ((n : ℝ) - 1) * r + s := by
  obtain ⟨s, hs0, hsum, -, -, -⟩ := egan_block_combined n hn hr hSVD
  exact ⟨s, hs0, hsum⟩

/-- Paper §7, proof of Corollary 10: the remaining `2 × 2` block
`[[1, d], [d, r]]` (in the `(0, n)` coordinates) has
`σ₀² + s² = tr = 1 - d² + r²`, where `s ≥ 0` is the special singular
value. Repaired existential form (the original, with `σ (Fin.last n)`
in place of `s`, was false for the same reason as in `egan_block_sum`).
Proved from `egan_block_combined`. -/
theorem egan_block_trace {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    ∃ s, 0 ≤ s ∧ (σ 0) ^ 2 + s ^ 2 = 1 - d ^ 2 + r ^ 2 := by
  obtain ⟨s, hs0, -, htr, -, -⟩ := egan_block_combined n hn hr hSVD
  exact ⟨s, hs0, htr⟩

/-- Paper §7, proof of Corollary 10: the remaining `2 × 2` block has
`σ₀ s = |det| = r`, where `s ≥ 0` is the special singular value.
Repaired existential form (the original, with `σ (Fin.last n)` in place
of `s`, was false for the same reason as in `egan_block_sum`; the
`0 ≤ r` hypothesis is needed since the left side is nonnegative).
Proved from `egan_block_combined`. -/
theorem egan_block_det {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ) :
    ∃ s, 0 ≤ s ∧ σ 0 * s = r := by
  obtain ⟨s, hs0, -, -, hdet, -⟩ := egan_block_combined n hn hr hSVD
  exact ⟨s, hs0, hdet⟩

/-- **Corollary 10 (Egan's conjecture).** A ball of radius `r` whose
centre is at distance `d` from the origin, contained in the interior
of `Bⁿ`, lies in a simplex inscribed in `Bⁿ` iff
`d² ≤ (1 - n r) (1 + (n - 2) r)`.

For `n = 2` this is Euler's inequality, and for `n = 3` the
Grace–Danielsson inequality. The proof is the paper's: from the block
facts, `(σ₀ - σₙ)² = (1 - r)² - d²`, and condition (3) reads
`σ₀ - σₙ ≥ (n - 1) r`, which is equivalent to the stated bound since
`(1 - r)² - (n - 1)² r² = (1 - n r) (1 + (n - 2) r)`.

Note: the proof goes through the repaired combined block facts
(`egan_block_combined`), which give one special value `s ≥ 0`
witnessing the sum, trace and determinant identities simultaneously;
the original block lemmas with `σ (Fin.last n)` in place of `s` were
false as stated (see there). -/
theorem egan_iff {d r : ℝ} {σ : Fin (n + 1) → ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1)) σ)
    (hThm : EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1) ↔
        lorentzCriterion n σ) :
    EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) ⟨n - 1, by omega⟩ d) (r • 1) ↔
        d ^ 2 ≤ (1 - (n : ℝ) * r) * (1 + ((n : ℝ) - 2) * r) := by
  obtain ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩ := hSVD
  obtain ⟨s, _hs0, hsum, htr, hdet, hsle⟩ :=
    egan_block_combined n hn hr ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  have hdiff : (σ 0 - s) ^ 2 = (1 - r) ^ 2 - d ^ 2 := by
    linear_combination htr - 2 * hdet
  have hnum : (1 - (n : ℝ) * r) * (1 + ((n : ℝ) - 2) * r)
      = (1 - r) ^ 2 - (((n : ℝ) - 1) * r) ^ 2 := by ring
  have hnn1 : (0 : ℝ) ≤ ((n : ℝ) - 1) * r := by
    apply mul_nonneg _ hr
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hnn2 : (0 : ℝ) ≤ σ 0 - s := by linarith
  rw [hThm, hnum]
  unfold lorentzCriterion
  rw [hsum]
  constructor
  · intro h
    have hle : ((n : ℝ) - 1) * r ≤ σ 0 - s := by linarith
    have hsq := (sq_le_sq₀ hnn1 hnn2).mpr hle
    linarith [hdiff, hsq]
  · intro h
    have hsq : (((n : ℝ) - 1) * r) ^ 2 ≤ (σ 0 - s) ^ 2 := by
      linarith [hdiff, h]
    have hle := (sq_le_sq₀ hnn1 hnn2).mp hsq
    linarith

/-! ### Corollary 11: axial and centred ellipsoids -/

/-- **Corollary 11, centred case.** A centred ellipsoid with
semi-axes `a₁, …, aₙ` is nested iff `a₁ + ⋯ + aₙ ≤ 1`.

The Lorentz SVD data enter through `hσ0` (`σ₀ = 1`, since the
`W_E` of a centred ellipsoid is `diag(1, a₁, …, aₙ)`) and `hsum`
(the spatial Lorentz singular values sum to `∑ aᵢ`). -/
theorem centred_iff (a : Fin n → ℝ) (_ha : ∀ i, 0 ≤ a i)
    (σ : Fin (n + 1) → ℝ)
    (hThm : EllipsoidNested n 0 (Matrix.diagonal a) ↔ lorentzCriterion n σ)
    (hσ0 : σ 0 = 1) (hsum : ∑ i : Fin n, σ i.succ = ∑ i, a i) :
    EllipsoidNested n 0 (Matrix.diagonal a) ↔ ∑ i, a i ≤ 1 := by
  rw [hThm]
  change (∑ i : Fin n, σ i.succ) ≤ σ 0 ↔ ∑ i, a i ≤ 1
  rw [hsum, hσ0]

/-- The combined repaired axial block facts. -/
theorem axial_block_combined {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    ∃ s, 0 ≤ s ∧ (∑ i : Fin n, σ i.succ = (∑ i, a i - a k) + s)
      ∧ (σ 0) ^ 2 + s ^ 2 = 1 - d ^ 2 + (a k) ^ 2 ∧ σ 0 * s = a k ∧ s ≤ σ 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Fin.elim0 k
  · obtain ⟨s, hs0, hsum, htr, hdet, hsle⟩ :=
      block_combined (Nat.pos_of_ne_zero hn0) (a := a) ha k hSVD
    refine ⟨s, hs0, ?_, htr, hdet, hsle⟩
    rw [hsum]
    have h1 : (∑ i ∈ Finset.univ.erase k, a i) = ∑ i, a i - a k := by
      have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)
      linarith
    rw [h1]

/-- Paper §7, proof of Corollary 11: for a centre at distance `d`
along the axis of `aₖ`, all coordinates except `k` decouple, so the
spatial Lorentz singular values sum to `s + (∑ aᵢ - aₖ)`, where `s ≥ 0`
is the special singular value.

This is the repaired existential form: the original statement with
`σ k.succ` in place of `s` was false, since the `LorentzSVD`
hypothesis does not pin the spatial ordering of `σ` (e.g. `n = 2`,
`k = 0`, `a = (1/5, 1/3)`, `d = 1/2`). Proved from
`axial_block_combined`, the combined block lemma of the counting
framework. -/
theorem axial_block_sum {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    ∃ s, 0 ≤ s ∧ ∑ i : Fin n, σ i.succ = (∑ i, a i - a k) + s := by
  obtain ⟨s, hs0, hsum, -, -, -⟩ := axial_block_combined n ha k hSVD
  exact ⟨s, hs0, hsum⟩

/-- Paper §7, proof of Corollary 11: the `2 × 2` block on axis `k`
has `σ₀² + s² = 1 - d² + aₖ²`, where `s ≥ 0` is the special singular
value. Repaired existential form (the original, with `σ k.succ` in
place of `s`, was false for the same reason as in `axial_block_sum`).
Proved from `axial_block_combined`. -/
theorem axial_block_trace {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    ∃ s, 0 ≤ s ∧ (σ 0) ^ 2 + s ^ 2 = 1 - d ^ 2 + (a k) ^ 2 := by
  obtain ⟨s, hs0, -, htr, -, -⟩ := axial_block_combined n ha k hSVD
  exact ⟨s, hs0, htr⟩

/-- Paper §7, proof of Corollary 11: the `2 × 2` block on axis `k`
has `σ₀ s = aₖ`, where `s ≥ 0` is the special singular value.
Repaired existential form (the original, with `σ k.succ` in place of
`s`, was false for the same reason as in `axial_block_sum`; the
`∀ i, 0 ≤ a i` hypothesis is needed since `σ i.succ = a i` needs
`a i ≥ 0`). Proved from `axial_block_combined`. -/
theorem axial_block_det {d : ℝ} {a : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (k : Fin n)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ) :
    ∃ s, 0 ≤ s ∧ σ 0 * s = a k := by
  obtain ⟨s, hs0, -, -, hdet, -⟩ := axial_block_combined n ha k hSVD
  exact ⟨s, hs0, hdet⟩

/-- **Corollary 11, axial case.** Let `E ⊆ int Bⁿ` have semi-axes
`a₁, …, aₙ`, with its centre at distance `d` along the axis of
`aₖ`. Then `E` is nested iff
`d² ≤ (1 - ∑ aᵢ) (1 - aₖ + ∑_{i ≠ k} aᵢ)`.

The proof is the paper's: from the block facts,
`(σ₀ - σₖ)² = (1 - aₖ)² - d²`, and condition (3) reads
`σₖ + (∑ aᵢ - aₖ) ≤ σ₀`, i.e. `∑ aᵢ - aₖ ≤ σ₀ - σₖ`; squaring
(both sides nonnegative) gives the stated bound, since
`(1 - aₖ)² - (∑ aᵢ - aₖ)² = (1 - ∑ aᵢ)(1 - aₖ + ∑_{i ≠ k} aᵢ)`.

Note: the proof goes through the repaired combined block facts
(`axial_block_combined`), which give one special value `s ≥ 0`
witnessing the sum, trace and determinant identities simultaneously;
the original block lemmas with `σ k.succ` in place of `s` were false
as stated (see there). -/
theorem axial_iff (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (k : Fin n)
    (d : ℝ) (_hd : 0 ≤ d) (σ : Fin (n + 1) → ℝ)
    (hSVD : LorentzSVD n
      (WE n (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a)) σ)
    (hThm : EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a) ↔
        lorentzCriterion n σ) :
    EllipsoidNested n
      (Function.update (0 : Fin n → ℝ) k d) (Matrix.diagonal a) ↔
        d ^ 2 ≤ (1 - ∑ i, a i) * (1 - a k + (∑ i, a i - a k)) := by
  obtain ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩ := hSVD
  obtain ⟨s, _hs0, hsum, htr, hdet, hsle⟩ :=
    axial_block_combined n ha k ⟨Λ, P, hΛ, hP, hEq, h0, hσ⟩
  have hdiff : (σ 0 - s) ^ 2 = (1 - a k) ^ 2 - d ^ 2 := by
    linear_combination htr - 2 * hdet
  have hnum : (1 - ∑ i, a i) * (1 - a k + (∑ i, a i - a k))
      = (1 - a k) ^ 2 - (∑ i, a i - a k) ^ 2 := by ring
  have hnn1 : (0 : ℝ) ≤ ∑ i, a i - a k := by
    have hle := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ k)
    linarith
  have hnn2 : (0 : ℝ) ≤ σ 0 - s := by linarith
  rw [hThm, hnum]
  unfold lorentzCriterion
  rw [hsum]
  constructor
  · intro h
    have hle : ∑ i, a i - a k ≤ σ 0 - s := by linarith
    have hsq := (sq_le_sq₀ hnn1 hnn2).mpr hle
    linarith [hdiff, hsq]
  · intro h
    have hsq : (∑ i, a i - a k) ^ 2 ≤ (σ 0 - s) ^ 2 := by
      linarith [hdiff, h]
    have hle := (sq_le_sq₀ hnn1 hnn2).mp hsq
    linarith

/-! ### Corollary 12: ellipsoid in ellipsoid -/

/-- Nesting of an ellipsoid inside another ellipsoid: there is a
simplex `Δ` with `E ⊆ Δ ⊆ F`. This is the `F`-analogue of
`EllipsoidNested` (which is nesting inside the unit ball). -/
def EllipsoidNestedIn (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v : Fin (n + 1) → Fin n → ℝ,
    Ellipsoid n c T ⊆ Simplex n v ∧ Simplex n v ⊆ Ellipsoid n f S

/-- Image of an ellipsoid under the affine map `x ↦ S⁻¹ (x - f)`. -/
theorem affine_image_ellipsoid (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    (fun x => S⁻¹ *ᵥ (x - f)) '' Ellipsoid n c T =
      Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) := by
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hInv2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hInv1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hA : ∀ y : Fin n → ℝ, S⁻¹ *ᵥ (S *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hInv1, Matrix.one_mulVec]
  have hB : ∀ z : Fin n → ℝ, S *ᵥ (S⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hInv2, Matrix.one_mulVec]
  have hBT : ∀ u : Fin n → ℝ, S *ᵥ ((S⁻¹ * T) *ᵥ u) = T *ᵥ u := fun u => by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hInv2, Matrix.one_mul]
  ext x
  simp only [Set.mem_image, Ellipsoid, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, hxy⟩
    refine ⟨u, hu, ?_⟩
    rw [← hxy]
    have h1 : c + T *ᵥ u - f = (c - f) + T *ᵥ u := by abel
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨S *ᵥ (S⁻¹ *ᵥ (c - f) + (S⁻¹ * T) *ᵥ u) + f, ⟨u, hu, ?_⟩, ?_⟩
    · rw [Matrix.mulVec_add, hB, hBT]
      abel
    · rw [add_sub_cancel_right, hA]

/-- Image of the ellipsoid `F` under the affine map `x ↦ S⁻¹ (x - f)`:
it is the unit ball. -/
theorem affine_image_unitBall (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.det ≠ 0) :
    (fun x => S⁻¹ *ᵥ (x - f)) '' Ellipsoid n f S = unitBall n := by
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hInv1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hA : ∀ y : Fin n → ℝ, S⁻¹ *ᵥ (S *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hInv1, Matrix.one_mulVec]
  ext x
  simp only [Set.mem_image, Ellipsoid, unitBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, hxy⟩
    rw [← hxy, add_sub_cancel_left, hA]
    exact hu
  · intro hx
    exact ⟨f + S *ᵥ x, ⟨x, hx, rfl⟩, by rw [add_sub_cancel_left, hA]⟩

/-- Image of a simplex under the affine map `x ↦ S⁻¹ (x - f)`: the
convex hull of the transformed vertices, via `AffineMap.image_convexHull`. -/
theorem affine_image_simplex (v : Fin (n + 1) → Fin n → ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v =
      Simplex n (fun i => S⁻¹ *ᵥ (v i - f)) := by
  let aff : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.mk' (fun x => S⁻¹ *ᵥ (x - f)) (Matrix.toLin' S⁻¹) 0 (by
      intro p'
      simp only [Matrix.toLin'_apply, vsub_eq_sub, sub_zero, vadd_eq_add]
      rw [Matrix.mulVec_sub, zero_sub, Matrix.mulVec_neg, sub_eq_add_neg])
  calc (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v
      = aff '' convexHull ℝ (Set.range v) := rfl
    _ = convexHull ℝ (aff '' Set.range v) := AffineMap.image_convexHull aff _
    _ = convexHull ℝ (Set.range (fun i => S⁻¹ *ᵥ (v i - f))) := by
        rw [← Set.range_comp]
        congr 1
    _ = Simplex n (fun i => S⁻¹ *ᵥ (v i - f)) := rfl

/-- Paper §7, proof of Corollary 12: the affine map
`x ↦ S⁻¹ (x - f)` maps `F` onto `Bⁿ`, maps simplices to simplices,
and preserves inclusion, so nesting inside `F` is equivalent to
nesting of the transformed ellipsoid inside the unit ball. -/
theorem affine_transfer (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    EllipsoidNestedIn n c T f S ↔
      EllipsoidNested n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) := by
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hInv2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hInv1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hAB : ∀ y : Fin n → ℝ, S⁻¹ *ᵥ (S *ᵥ y + f - f) = y := fun y => by
    rw [add_sub_cancel_right]
    rw [Matrix.mulVec_mulVec, hInv1, Matrix.one_mulVec]
  have hBA : ∀ x : Fin n → ℝ, S *ᵥ (S⁻¹ *ᵥ (x - f)) + f = x := fun x => by
    rw [Matrix.mulVec_mulVec, hInv2, Matrix.one_mulVec, sub_add_cancel]
  have hAE := affine_image_ellipsoid n c T f S hS
  have hAF := affine_image_unitBall n f S hS
  have hBE : (fun y => S *ᵥ y + f) '' Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T)
      = Ellipsoid n c T := by
    rw [← hAE, Set.image_image]
    have hid : (fun x => S *ᵥ S⁻¹ *ᵥ (x - f) + f) = id :=
      funext fun x => hBA x
    rw [hid, Set.image_id]
  have hBF : (fun y => S *ᵥ y + f) '' unitBall n = Ellipsoid n f S := by
    rw [← hAF, Set.image_image]
    have hid : (fun x => S *ᵥ S⁻¹ *ᵥ (x - f) + f) = id :=
      funext fun x => hBA x
    rw [hid, Set.image_id]
  have hBS : ∀ v : Fin (n + 1) → Fin n → ℝ,
      (fun y => S *ᵥ y + f) '' Simplex n v =
        Simplex n (fun i => S *ᵥ v i + f) := by
    intro v
    have h1 := affine_image_simplex n (fun i => S *ᵥ v i + f) f S
    have hABv : (fun i => S⁻¹ *ᵥ ((S *ᵥ v i + f) - f)) = v := by
      funext i
      exact hAB (v i)
    rw [hABv] at h1
    rw [← h1, Set.image_image]
    have hid : (fun x => S *ᵥ S⁻¹ *ᵥ (x - f) + f) = id :=
      funext fun x => hBA x
    rw [hid, Set.image_id]
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨fun i => S⁻¹ *ᵥ (v i - f), ?_, ?_⟩
    · have hsub : Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) ⊆
          (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v := by
        rw [← hAE]
        exact Set.image_mono h1
      rw [affine_image_simplex] at hsub
      exact hsub
    · have hsub : (fun x => S⁻¹ *ᵥ (x - f)) '' Simplex n v ⊆
          (fun x => S⁻¹ *ᵥ (x - f)) '' Ellipsoid n f S := Set.image_mono h2
      rw [affine_image_simplex, hAF] at hsub
      exact hsub
  · rintro ⟨v, h1, h2⟩
    refine ⟨fun i => S *ᵥ v i + f, ?_, ?_⟩
    · have hsub : (fun y => S *ᵥ y + f) '' Ellipsoid n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T)
          ⊆ (fun y => S *ᵥ y + f) '' Simplex n v := Set.image_mono h1
      rw [hBE, hBS] at hsub
      exact hsub
    · have hsub : (fun y => S *ᵥ y + f) '' Simplex n v ⊆
          (fun y => S *ᵥ y + f) '' unitBall n := Set.image_mono h2
      rw [hBS, hBF] at hsub
      exact hsub

/-- **Corollary 12, criterion form.** `E` satisfies `E ⊆ Δ ⊆ F` for
some simplex `Δ` iff the affine image ellipsoid
`{S⁻¹ (c - f) + S⁻¹ T u}` satisfies Theorem 1's criterion
(equivalently, by Theorem 9, the Clifford conditions). -/
theorem ellipsoid_in_ellipsoid_iff_criterion
    (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0)
    (σ : Fin (n + 1) → ℝ)
    (_hSVD : LorentzSVD n (WE n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T)) σ)
    (hThm : EllipsoidNested n (S⁻¹ *ᵥ (c - f)) (S⁻¹ * T) ↔
      lorentzCriterion n σ) :
    EllipsoidNestedIn n c T f S ↔ lorentzCriterion n σ := by
  rw [affine_transfer n c T f S hS, hThm]

/-- The inverse of a diagonal matrix is the diagonal of the inverses.
Used to compute the affine image of a coaxial ellipsoid. -/
theorem diag_inv_mul_diag (s a : Fin n → ℝ) (hs : ∀ i, s i ≠ 0) :
    (Matrix.diagonal s)⁻¹ * Matrix.diagonal a =
      Matrix.diagonal (fun i => a i / s i) := by
  have hinv : (Matrix.diagonal s)⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hs i)
  rw [hinv, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [div_eq_mul_inv, mul_comm]

/-- **Corollary 12, coaxial concentric case.** If `E` and `F` are
coaxial with semi-axes `aᵢ` and `sᵢ` and concentric, the condition is
`∑ aᵢ / sᵢ ≤ 1`. This follows from the centred case of Corollary 11
applied to the affine image ellipsoid, whose semi-axes are `aᵢ / sᵢ`.

(The `n = 3` form in terms of `δ² = gᵀ Q_F⁻¹ g` and the elementary
symmetric functions of the eigenvalues of `Q_F⁻¹ Q_E` is not
formalized here; it is the same statement read through Theorem 9.) -/
theorem coaxial_concentric_iff (a s : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, 0 < s i) (σ : Fin (n + 1) → ℝ)
    (_hSVD : LorentzSVD n
      (WE n 0 ((Matrix.diagonal s)⁻¹ * Matrix.diagonal a)) σ)
    (hThm : EllipsoidNested n 0 ((Matrix.diagonal s)⁻¹ * Matrix.diagonal a) ↔
      lorentzCriterion n σ)
    (hσ0 : σ 0 = 1)
    (hsum : ∑ i : Fin n, σ i.succ = ∑ i, a i / s i) :
    EllipsoidNestedIn n 0 (Matrix.diagonal a) 0 (Matrix.diagonal s) ↔
      ∑ i, a i / s i ≤ 1 := by
  have hdet : (Matrix.diagonal s).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ne_of_gt (hs i))
  have hT : (Matrix.diagonal s)⁻¹ * Matrix.diagonal a =
      Matrix.diagonal (fun i => a i / s i) :=
    diag_inv_mul_diag n s a (fun i => ne_of_gt (hs i))
  rw [hT] at hThm
  rw [affine_transfer n 0 (Matrix.diagonal a) 0 (Matrix.diagonal s) hdet, hT]
  simp only [sub_self, Matrix.mulVec_zero]
  exact centred_iff n (fun i => a i / s i)
    (fun i => div_nonneg (ha i) (le_of_lt (hs i))) σ hThm hσ0 hsum

end GraceDanielsson
