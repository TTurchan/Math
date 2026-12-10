import LeanFormalization.GraceDanielsson.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

open scoped Matrix

/-!
# Grace–Danielsson §5: the constant-diagonal lemma (Lemma 6)

Lemma 6 of the paper: every real symmetric `K ∈ ℝ^{N×N}` is orthogonally
similar to a matrix whose diagonal entries all equal `tr K / N`.

The paper's proof is a Givens-rotation induction: if some diagonal entry
differs from `t = tr K / N`, there are `i, j` with `K_ii > t > K_jj`; a
Givens rotation in the `(i, j)`-plane moves the `(i, i)` entry continuously
from `K_ii` (at angle `0`) to `K_jj` (at angle `π/2`), so some angle makes
it equal `t`; removing index `i` and repeating on the remaining principal
block (whose mean diagonal is still `t`) finishes after at most `N - 1`
rotations. (Schur–Horn gives the same conclusion.)

Mathlib has no Schur–Horn theorem (only a passing mention in
`Mathlib.LinearAlgebra.Matrix.Spectrum`, whose `.olean` is not in the
fetched cache, so it cannot be imported here). The Givens-rotation
induction is formalized below in full: the single-rotation lemma
(`givens_exists_eq`, via the intermediate value theorem), the permutation
that moves the fixed index to the last position
(`permMatrix_conj_apply`), the block extension (`extendOrth`), and the
strong induction (`constant_diagonal_aux`). The supporting lemmas proved
earlier — invariance of the trace under orthogonal conjugation (the mean
diagonal is preserved at every step of the induction) and the `N = 1`
case — are genuine steps of the argument.
-/

namespace GraceDanielsson

/-- The trace — hence the mean diagonal — is unchanged by orthogonal
conjugation. This is what makes the induction in Lemma 6 work: after a
rotation fixes one diagonal entry to `t = tr K / N`, the remaining
principal block still has mean diagonal `t`. -/
theorem trace_orthogonal_conj {N : ℕ} (O K : Matrix (Fin N) (Fin N) ℝ)
    (hO : O * Oᵀ = 1) :
    Matrix.trace (Oᵀ * K * O) = Matrix.trace K := by
  rw [Matrix.trace_mul_comm (Oᵀ * K) O, ← Matrix.mul_assoc, hO, Matrix.one_mul]

/-- Lemma 6 in the case `N = 1`, where `O = 1` works. -/
theorem constant_diagonal_one (K : Matrix (Fin 1) (Fin 1) ℝ) (_hK : Kᵀ = K) :
    ∃ O : Matrix (Fin 1) (Fin 1) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        ∀ i, (Oᵀ * K * O) i i = Matrix.trace K / (1 : ℝ) := by
  refine ⟨1, by simp, by simp, ?_⟩
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp [Matrix.trace]

/-- A sum whose summand vanishes off `{i, j}` reduces to two terms. -/
theorem sum_eq_two_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (f : Fin N → ℝ)
    (hf : ∀ b, b ≠ i → b ≠ j → f b = 0) :
    ∑ b, f b = f i + f j := by
  have hsub : ∑ b, f b = ∑ b ∈ ({i, j} : Finset (Fin N)), f b := by
    rw [Finset.sum_subset (Finset.subset_univ {i, j})]
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2
  rw [hsub, Finset.sum_pair hij]

/-- The Givens rotation in the `(i, j)`-plane with `cos = c`, `sin = s`:
columns `G eᵢ = c eᵢ + s eⱼ`, `G eⱼ = -s eᵢ + c eⱼ`, `G eₖ = eₖ` else. -/
noncomputable def givens {N : ℕ} (i j : Fin N) (c s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b =>
    if b = i then (if a = i then c else if a = j then s else 0)
    else if b = j then (if a = i then -s else if a = j then c else 0)
    else if a = b then 1 else 0

theorem givens_apply_ii {N : ℕ} {i j : Fin N} (c s : ℝ) :
    (givens i j c s) i i = c := by simp [givens]

theorem givens_apply_ij {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ) :
    (givens i j c s) i j = -s := by simp [givens, Ne.symm hij]

theorem givens_apply_ji {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ) :
    (givens i j c s) j i = s := by simp [givens, Ne.symm hij]

theorem givens_apply_jj {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ) :
    (givens i j c s) j j = c := by simp [givens, Ne.symm hij]

theorem givens_apply_row_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    {a : Fin N} (hai : a ≠ i) (haj : a ≠ j) (b : Fin N) :
    (givens i j c s) a b = if a = b then 1 else 0 := by
  by_cases hbi : b = i
  · subst hbi; simp [givens, hai, haj]
  · by_cases hbj : b = j
    · subst hbj; simp [givens, hai, haj]
    · simp [givens, Matrix.of_apply, hbi, hbj]

theorem givens_apply_col_of_ne {N : ℕ} {i j : Fin N} (_hij : i ≠ j) (c s : ℝ)
    {b : Fin N} (hbi : b ≠ i) (hbj : b ≠ j) (a : Fin N) :
    (givens i j c s) a b = if a = b then 1 else 0 := by
  simp [givens, Matrix.of_apply, hbi, hbj]

/-- The action of a Givens rotation on a vector. -/
theorem givens_mulVec {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    (v : Fin N → ℝ) (a : Fin N) :
    (givens i j c s *ᵥ v) a =
      if a = i then c * v i - s * v j
      else if a = j then s * v i + c * v j
      else v a := by
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hai : a = i
  · rw [ite_eq_left hai, hai]
    have h1 : ∑ b, (givens i j c s) i b * v b = c * v i + -s * v j := by
      rw [sum_eq_two_of_ne hij _ (fun b hbi hbj => by
        rw [givens_apply_col_of_ne hij c s hbi hbj, ite_eq_right (Ne.symm hbi)]; simp),
        givens_apply_ii, givens_apply_ij hij]
    rw [h1]; ring
  · by_cases haj : a = j
    · rw [ite_eq_right hai, ite_eq_left haj, haj]
      have h1 : ∑ b, (givens i j c s) j b * v b = s * v i + c * v j := by
        rw [sum_eq_two_of_ne hij _ (fun b hbi hbj => by
          rw [givens_apply_col_of_ne hij c s hbi hbj, ite_eq_right (Ne.symm hbj)]; simp),
          givens_apply_ji hij, givens_apply_jj hij]
      rw [h1]
    · rw [ite_eq_right hai, ite_eq_right haj]
      have h1 : ∑ b, (givens i j c s) a b * v b = v a := by
        rw [Finset.sum_eq_single a (fun b _ hba => by
          rw [givens_apply_row_of_ne hij c s hai haj, ite_eq_right (Ne.symm hba)]; simp)
          (by simp)]
        rw [givens_apply_row_of_ne hij c s hai haj, ite_eq_left rfl, one_mul]
      exact h1

/-- Entries of a Givens rotation off the `(i, j)`-plane in the transpose
direction: for `a ∈ {i, j}` and `b ∉ {i, j}`, `G b a = 0`. -/
theorem givens_apply_transpose_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    {a : Fin N} (ha : a = i ∨ a = j) {b : Fin N} (hbi : b ≠ i) (hbj : b ≠ j) :
    (givens i j c s) b a = 0 := by
  rcases ha with rfl | rfl <;> simp [givens, hbi, hbj, Ne.symm hij]

/-- The action of the transpose of a Givens rotation on a vector. -/
theorem givens_transpose_mulVec {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    (w : Fin N → ℝ) (a : Fin N) :
    ((givens i j c s)ᵀ *ᵥ w) a =
      if a = i then c * w i + s * w j
      else if a = j then -s * w i + c * w j
      else w a := by
  have h1 : ((givens i j c s)ᵀ *ᵥ w) a = ∑ b, (givens i j c s) b a * w b := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.transpose_apply]
  rw [h1]
  by_cases hai : a = i
  · rw [ite_eq_left hai, hai]
    have h2 : ∑ b, (givens i j c s) b i * w b = c * w i + s * w j := by
      rw [sum_eq_two_of_ne hij _ (fun b hbi hbj => by
        rw [givens_apply_transpose_of_ne hij c s (Or.inl rfl) hbi hbj]; simp),
        givens_apply_ii, givens_apply_ji hij]
    rw [h2]
  · by_cases haj : a = j
    · rw [ite_eq_right hai, ite_eq_left haj, haj]
      have h2 : ∑ b, (givens i j c s) b j * w b = -s * w i + c * w j := by
        rw [sum_eq_two_of_ne hij _ (fun b hbi hbj => by
          rw [givens_apply_transpose_of_ne hij c s (Or.inr rfl) hbi hbj]; simp),
          givens_apply_ij hij, givens_apply_jj hij]
      rw [h2]
    · rw [ite_eq_right hai, ite_eq_right haj]
      have h2 : ∑ b, (givens i j c s) b a * w b = w a := by
        rw [Finset.sum_eq_single a (fun b _ hba => by
          rw [givens_apply_col_of_ne hij c s hai haj, ite_eq_right hba]; simp)
          (by simp)]
        rw [givens_apply_col_of_ne hij c s hai haj, ite_eq_left rfl, one_mul]
      exact h2

/-- A Givens rotation with `c² + s² = 1` is orthogonal. -/
theorem givens_orthogonal {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (givens i j c s)ᵀ * (givens i j c s) = 1 ∧
      (givens i j c s) * (givens i j c s)ᵀ = 1 := by
  have h1 : ∀ v, (givens i j c s)ᵀ *ᵥ ((givens i j c s) *ᵥ v) = v := by
    intro v
    funext a
    rw [givens_transpose_mulVec hij]
    by_cases hai : a = i
    · rw [hai, ite_eq_left rfl, givens_mulVec hij, givens_mulVec hij,
        ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
      have hid : c * (c * v i - s * v j) + s * (s * v i + c * v j)
          = (c ^ 2 + s ^ 2) * v i := by ring
      rw [hid, hcs, one_mul]
    · by_cases haj : a = j
      · rw [haj, ite_eq_right (Ne.symm hij), ite_eq_left rfl, givens_mulVec hij,
          givens_mulVec hij, ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
        have hid : -s * (c * v i - s * v j) + c * (s * v i + c * v j)
            = (c ^ 2 + s ^ 2) * v j := by ring
        rw [hid, hcs, one_mul]
      · rw [ite_eq_right hai, ite_eq_right haj, givens_mulVec hij, ite_eq_right hai, ite_eq_right haj]
  have h2 : ∀ v, (givens i j c s) *ᵥ ((givens i j c s)ᵀ *ᵥ v) = v := by
    intro v
    funext a
    rw [givens_mulVec hij]
    by_cases hai : a = i
    · rw [hai, ite_eq_left rfl, givens_transpose_mulVec hij, givens_transpose_mulVec hij,
        ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
      have hid : c * (c * v i + s * v j) - s * (-s * v i + c * v j)
          = (c ^ 2 + s ^ 2) * v i := by ring
      rw [hid, hcs, one_mul]
    · by_cases haj : a = j
      · rw [haj, ite_eq_right (Ne.symm hij), ite_eq_left rfl, givens_transpose_mulVec hij,
          givens_transpose_mulVec hij, ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
        have hid : s * (c * v i + s * v j) + c * (-s * v i + c * v j)
            = (c ^ 2 + s ^ 2) * v j := by ring
        rw [hid, hcs, one_mul]
      · rw [ite_eq_right hai, ite_eq_right haj, givens_transpose_mulVec hij, ite_eq_right hai, ite_eq_right haj]
  constructor
  · ext a b
    have h := congrFun (h1 (Pi.single b (1 : ℝ))) a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single] at h
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply] at h
    rw [Matrix.one_apply]
    exact h
  · ext a b
    have h := congrFun (h2 (Pi.single b (1 : ℝ))) a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single] at h
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply] at h
    rw [Matrix.one_apply]
    exact h

/-- The `(i, i)` entry of a Givens-conjugated symmetric matrix. -/
theorem givens_entry_ii {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (hK : Kᵀ = K) :
    ((givens i j c s)ᵀ * K * (givens i j c s)) i i
      = c ^ 2 * K i i + 2 * c * s * K i j + s ^ 2 * K j j := by
  have hKji : K j i = K i j := by
    have h := congrFun (congrFun hK j) i
    rw [Matrix.transpose_apply] at h
    exact h.symm
  have e1 : ∀ a, ((givens i j c s)ᵀ * K) i a = c * K i a + s * K j a := by
    intro a
    rw [Matrix.mul_apply]
    have h3 : (∑ b, ((givens i j c s)ᵀ) i b * K b a)
        = ∑ b, (givens i j c s) b i * K b a :=
      Finset.sum_congr rfl fun b _ => by rw [Matrix.transpose_apply]
    rw [h3, sum_eq_two_of_ne hij _ (fun b hbi hbj => by
      rw [givens_apply_transpose_of_ne hij c s (Or.inl rfl) hbi hbj]; simp),
      givens_apply_ii, givens_apply_ji hij]
  rw [Matrix.mul_apply]
  have h2 : ∑ a, ((givens i j c s)ᵀ * K) i a * (givens i j c s) a i
      = ((givens i j c s)ᵀ * K) i i * (givens i j c s) i i
        + ((givens i j c s)ᵀ * K) i j * (givens i j c s) j i := by
    apply sum_eq_two_of_ne hij
    intro a hai haj
    rw [givens_apply_transpose_of_ne hij c s (Or.inl rfl) hai haj]; simp
  rw [h2, e1, e1, givens_apply_ii, givens_apply_ji hij, hKji]
  ring

/-- A Givens rotation can move the `(i, i)` entry to any value between
`K j j` and `K i i` (intermediate value theorem in the angle). -/
theorem givens_exists_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (K : Matrix (Fin N) (Fin N) ℝ) (hK : Kᵀ = K)
    {t : ℝ} (hi : t < K i i) (hj : K j j < t) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ((givens i j c s)ᵀ * K * (givens i j c s)) i i = t := by
  set f : ℝ → ℝ := fun θ => (Real.cos θ) ^ 2 * K i i
    + 2 * Real.cos θ * Real.sin θ * K i j + (Real.sin θ) ^ 2 * K j j with hf
  have hfcont : Continuous f := by fun_prop
  have hf0 : f 0 = K i i := by simp [hf]
  have hfpi : f (Real.pi / 2) = K j j := by simp [hf]
  have ht : t ∈ Set.Icc (f (Real.pi / 2)) (f 0) :=
    ⟨by rw [hfpi]; exact le_of_lt hj, by rw [hf0]; exact le_of_lt hi⟩
  obtain ⟨θ, _hθ, hθf⟩ := intermediate_value_Icc'
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) hfcont.continuousOn ht
  refine ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ, ?_⟩
  rw [givens_entry_ii hij (Real.cos θ) (Real.sin θ) K hK]
  exact hθf

/-- The extension of an `(N-1) × (N-1)` orthogonal matrix to an `N × N`
orthogonal matrix fixing the last basis vector. -/
noncomputable def extendOrth {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b =>
    if ha : a = Fin.last m then (if b = Fin.last m then 1 else 0)
    else if hb : b = Fin.last m then 0
    else O' (Fin.castPred a ha) (Fin.castPred b hb)

theorem extendOrth_apply_last_last {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) :
    (extendOrth O') (Fin.last m) (Fin.last m) = 1 := by simp [extendOrth]

theorem extendOrth_apply_last {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ)
    {b : Fin (m + 1)} (hb : b ≠ Fin.last m) :
    (extendOrth O') (Fin.last m) b = 0 := by simp [extendOrth, hb]

theorem extendOrth_apply_of_last {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ)
    {a : Fin (m + 1)} (ha : a ≠ Fin.last m) :
    (extendOrth O') a (Fin.last m) = 0 := by simp [extendOrth, ha]

theorem extendOrth_apply_castSucc_of_ne {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ)
    (x' : Fin m) {a : Fin (m + 1)} (ha : a ≠ Fin.last m) :
    (extendOrth O') (Fin.castSucc x') a = O' x' (Fin.castPred a ha) := by
  simp [extendOrth, Fin.castSucc_ne_last, ha]

theorem extendOrth_apply_of_ne_castSucc {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ)
    {a : Fin (m + 1)} (ha : a ≠ Fin.last m) (x' : Fin m) :
    (extendOrth O') a (Fin.castSucc x') = O' (Fin.castPred a ha) x' := by
  simp [extendOrth, Fin.castSucc_ne_last, ha]

/-- The extension of an orthogonal matrix is orthogonal. -/
theorem extendOrth_orthogonal {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ)
    (hO' : O'ᵀ * O' = 1) :
    (extendOrth O')ᵀ * (extendOrth O') = 1 ∧
      (extendOrth O') * (extendOrth O')ᵀ = 1 := by
  have hmain : (extendOrth O')ᵀ * (extendOrth O') = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ x, (extendOrth O')ᵀ a x * (extendOrth O') x b
        = ∑ x, (extendOrth O') x a * (extendOrth O') x b :=
      Finset.sum_congr rfl fun x _ => by rw [Matrix.transpose_apply]
    rw [hsum]
    by_cases ha : a = Fin.last m
    · subst ha
      by_cases hb : b = Fin.last m
      · subst hb
        rw [Finset.sum_eq_single (Fin.last m) (fun x _ hx => by
          rw [extendOrth_apply_of_last O' hx]; simp) (by simp)]
        rw [extendOrth_apply_last_last]
        simp
      · rw [ite_eq_right (Ne.symm hb)]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x = Fin.last m
        · subst hx
          rw [extendOrth_apply_last_last, extendOrth_apply_last O' hb]; simp
        · rw [extendOrth_apply_of_last O' hx]; simp
    · by_cases hb : b = Fin.last m
      · subst hb
        rw [ite_eq_right ha]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x = Fin.last m
        · subst hx
          rw [extendOrth_apply_last O' ha]; simp
        · rw [extendOrth_apply_of_last O' hx]; simp
      · rw [Fin.sum_univ_castSucc]
        rw [extendOrth_apply_last O' ha, extendOrth_apply_last O' hb]
        simp only [mul_zero, add_zero]
        have hcast : ∀ x', (extendOrth O') (Fin.castSucc x') a
              * (extendOrth O') (Fin.castSucc x') b
            = O' x' (Fin.castPred a ha) * O' x' (Fin.castPred b hb) := by
          intro x'
          rw [extendOrth_apply_castSucc_of_ne O' x' ha,
            extendOrth_apply_castSucc_of_ne O' x' hb]
        rw [Finset.sum_congr rfl fun x' _ => hcast x']
        have hmat : ∑ x', O' x' (Fin.castPred a ha) * O' x' (Fin.castPred b hb)
            = (O'ᵀ * O') (Fin.castPred a ha) (Fin.castPred b hb) := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun x' _ => by rw [Matrix.transpose_apply]
        rw [hmat, hO', Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : Fin.castPred a ha ≠ Fin.castPred b hb := by
            intro hcon
            apply hab
            have ha' : a = Fin.castSucc (Fin.castPred a ha) :=
              (Fin.castSucc_castPred a ha).symm
            have hb' : b = Fin.castSucc (Fin.castPred b hb) :=
              (Fin.castSucc_castPred b hb).symm
            rw [ha', hb', hcon]
          rw [ite_eq_right hne, ite_eq_right hab]
  refine ⟨hmain, ?_⟩
  exact mul_eq_one_comm.1 hmain

/-- The extended matrix conjugates `K1` to a matrix with all diagonal
entries `t`, when the submatrix does. -/
theorem extendOrth_diag {m : ℕ} (K1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (O' : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (hK1 : K1 (Fin.last m) (Fin.last m) = t)
    (hdiag : ∀ k, (O'ᵀ * K1.submatrix Fin.castSucc Fin.castSucc * O') k k = t) :
    ∀ a, ((extendOrth O')ᵀ * K1 * (extendOrth O')) a a = t := by
  intro a
  by_cases ha : a = Fin.last m
  · subst ha
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.last m) (fun y _ hy => by
      rw [extendOrth_apply_of_last O' hy]; simp) (by simp)]
    rw [extendOrth_apply_last_last, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.last m) (fun x _ hx => by
      rw [Matrix.transpose_apply, extendOrth_apply_of_last O' hx]; simp) (by simp)]
    rw [Matrix.transpose_apply, extendOrth_apply_last_last, one_mul, hK1]
  · have hrow : ∀ y : Fin (m + 1), ((extendOrth O')ᵀ * K1) a y
        = ∑ x', O' x' (Fin.castPred a ha) * K1 (Fin.castSucc x') y := by
      intro y
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      rw [show (extendOrth O')ᵀ a (Fin.last m) = 0 by
        rw [Matrix.transpose_apply, extendOrth_apply_last O' ha]]
      simp only [zero_mul, add_zero]
      exact Finset.sum_congr rfl fun x' _ => by
        rw [Matrix.transpose_apply, extendOrth_apply_castSucc_of_ne O' x' ha]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    rw [extendOrth_apply_last O' ha, mul_zero, add_zero]
    rw [Finset.sum_congr rfl (fun y' _ => by
      rw [hrow, extendOrth_apply_castSucc_of_ne O' y' ha])]
    have hmat : (∑ y', (∑ x', O' x' (Fin.castPred a ha)
          * K1 (Fin.castSucc x') (Fin.castSucc y'))
          * O' y' (Fin.castPred a ha))
        = (O'ᵀ * K1.submatrix Fin.castSucc Fin.castSucc * O')
          (Fin.castPred a ha) (Fin.castPred a ha) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y' _
      congr 1
    rw [hmat]
    exact hdiag _

/-- A permutation matrix conjugates `K` by permuting indices. -/
theorem permMatrix_conj_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (K : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N) :
    ((σ.permMatrix ℝ)ᵀ * K * σ.permMatrix ℝ) a b = K (σ.symm a) (σ.symm b) := by
  have hcol : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N),
      M x y = (M *ᵥ Pi.single y (1 : ℝ)) x := by
    intro M x y
    rw [Matrix.mulVec_single]
    simp [Matrix.col_apply]
  rw [hcol ((σ.permMatrix ℝ)ᵀ * K * σ.permMatrix ℝ) a b,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e1 : (σ.permMatrix ℝ) *ᵥ (Pi.single b (1 : ℝ)) = Pi.single (σ.symm b) 1 := by
    funext z
    rw [Matrix.permMatrix_mulVec]
    simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]
  rw [e1]
  have e3 : K *ᵥ (Pi.single (σ.symm b) (1 : ℝ)) = K.col (σ.symm b) := by
    rw [Matrix.mulVec_single]; simp
  rw [e3, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  simp [Matrix.col_apply]

/-- A permutation matrix is orthogonal. -/
theorem permMatrix_orthogonal {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (σ.permMatrix ℝ)ᵀ * (σ.permMatrix ℝ) = 1 ∧
      (σ.permMatrix ℝ) * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix]
  constructor
  · rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  · rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- The constant-diagonal property is preserved under orthogonal
conjugation. -/
theorem constant_diagonal_of_conj {N : ℕ} (Q K : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Qᵀ * Q = 1 ∧ Q * Qᵀ = 1)
    (h : ∃ O : Matrix (Fin N) (Fin N) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ i, (Oᵀ * (Qᵀ * K * Q) * O) i i
        = Matrix.trace (Qᵀ * K * Q) / (N : ℝ)) :
    ∃ O : Matrix (Fin N) (Fin N) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ i, (Oᵀ * K * O) i i = Matrix.trace K / (N : ℝ) := by
  obtain ⟨O1, hO1a, hO1b, hdiag⟩ := h
  refine ⟨Q * O1, ?_, ?_, ?_⟩
  · calc (Q * O1)ᵀ * (Q * O1) = O1ᵀ * (Qᵀ * Q) * O1 := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = O1ᵀ * O1 := by rw [hQ.1, Matrix.mul_one]
      _ = 1 := hO1a
  · calc (Q * O1) * (Q * O1)ᵀ = Q * (O1 * O1ᵀ) * Qᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [hO1b, Matrix.mul_one]
      _ = 1 := hQ.2
  · intro i
    have hmat : (Q * O1)ᵀ * K * (Q * O1) = O1ᵀ * (Qᵀ * K * Q) * O1 := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hmat, hdiag i, trace_orthogonal_conj Q K hQ.2]

/-- The constant-diagonal lemma, proved by strong induction on `N`
(Givens-rotation induction). -/
theorem constant_diagonal_aux : ∀ N : ℕ, ∀ K : Matrix (Fin N) (Fin N) ℝ,
    Kᵀ = K → 0 < N →
    ∃ O : Matrix (Fin N) (Fin N) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ i, (Oᵀ * K * O) i i = Matrix.trace K / (N : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro K hK hN
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact absurd hN (lt_irrefl 0)
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      by_cases hm : m = 0
      · subst hm
        obtain ⟨O, hO1, hO2, hdiag⟩ := constant_diagonal_one K hK
        refine ⟨O, hO1, hO2, ?_⟩
        intro i
        rw [hdiag i]
        simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        set t : ℝ := Matrix.trace K / ((m + 1 : ℕ) : ℝ) with ht
        by_cases hall : ∀ i, K i i = t
        · refine ⟨1, by simp, by simp, ?_⟩
          intro i
          simp [hall i]
        · push Not at hall
          obtain ⟨i0, hi0⟩ := hall
          have hsum : ∑ i, K i i = ((m + 1 : ℕ) : ℝ) * t := by
            have htr : Matrix.trace K = ∑ i, K i i := rfl
            rw [← htr, ht, ← mul_div_assoc, mul_div_cancel_left₀ _ hm1]
          have hex_gt : ∃ i, t < K i i := by
            by_contra hcon
            push Not at hcon
            have hlt : ∑ i, K i i < ((m + 1 : ℕ) : ℝ) * t := by
              have h1 : ∑ i, K i i < ∑ _i : Fin (m + 1), t :=
                Finset.sum_lt_sum (fun i _ => hcon i)
                  ⟨i0, Finset.mem_univ i0, lt_of_le_of_ne (hcon i0) hi0⟩
              rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul] at h1
            rw [hsum] at hlt
            exact lt_irrefl _ hlt
          have hex_lt : ∃ j, K j j < t := by
            by_contra hcon
            push Not at hcon
            have hgt : ((m + 1 : ℕ) : ℝ) * t < ∑ i, K i i := by
              have h1 : ∑ _i : Fin (m + 1), t < ∑ i, K i i :=
                Finset.sum_lt_sum (fun i _ => hcon i)
                  ⟨i0, Finset.mem_univ i0, lt_of_le_of_ne (hcon i0) (Ne.symm hi0)⟩
              rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul] at h1
            rw [hsum] at hgt
            exact lt_irrefl _ hgt
          obtain ⟨i, hi⟩ := hex_gt
          obtain ⟨j, hj⟩ := hex_lt
          have hij : i ≠ j := by
            intro hcon; subst hcon; linarith
          set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m) with hσ
          set P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := σ.permMatrix ℝ with hP
          have hPorth := permMatrix_orthogonal σ
          set K2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Pᵀ * K * P with hK2def
          have hK2sym : K2ᵀ = K2 := by
            rw [hK2def, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, hK]
            simp only [Matrix.mul_assoc]
          have hK2last : K2 (Fin.last m) (Fin.last m) = K i i := by
            rw [hK2def, permMatrix_conj_apply, hσ]
            simp
          have hσj : Fin.last m ≠ σ j := by
            intro hcon
            have h2 : σ (Fin.last m) = j := by
              rw [hcon, hσ]
              exact Equiv.swap_apply_self _ _ _
            have h3 : σ (Fin.last m) = i := by
              rw [hσ]
              exact Equiv.swap_apply_right _ _
            rw [h2] at h3
            subst h3; linarith
          have hK2j : K2 (σ j) (σ j) = K j j := by
            rw [hK2def, permMatrix_conj_apply, hσ]
            simp
          have htrK2 : Matrix.trace K2 = Matrix.trace K :=
            trace_orthogonal_conj P K hPorth.2
          obtain ⟨c, s, hcs, hG⟩ := givens_exists_eq (i := Fin.last m) (j := σ j)
            hσj K2 hK2sym (t := t) (by rw [hK2last]; exact hi) (by rw [hK2j]; exact hj)
          set G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
            givens (Fin.last m) (σ j) c s with hGdef
          set K1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Gᵀ * K2 * G with hK1def
          have hK1sym : K1ᵀ = K1 := by
            rw [hK1def, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, hK2sym]
            simp only [Matrix.mul_assoc]
          have hK1last : K1 (Fin.last m) (Fin.last m) = t := hG
          have hGorth := givens_orthogonal hσj hcs
          have htrK1 : Matrix.trace K1 = Matrix.trace K := by
            rw [hK1def, trace_orthogonal_conj G K2 hGorth.2, htrK2]
          have hK1'sym : (K1.submatrix Fin.castSucc Fin.castSucc)ᵀ
              = K1.submatrix Fin.castSucc Fin.castSucc := by
            rw [Matrix.transpose_submatrix, hK1sym]
          have htrK1' : Matrix.trace (K1.submatrix Fin.castSucc Fin.castSucc)
              = (m : ℝ) * t := by
            have hsum1 : Matrix.trace K1
                = ∑ a', K1 (Fin.castSucc a') (Fin.castSucc a')
                  + K1 (Fin.last m) (Fin.last m) := by
              have htr : Matrix.trace K1 = ∑ a, K1 a a := rfl
              rw [htr, Fin.sum_univ_castSucc]
            have hsum2 : Matrix.trace (K1.submatrix Fin.castSucc Fin.castSucc)
                = ∑ a', K1 (Fin.castSucc a') (Fin.castSucc a') := by
              have htr : Matrix.trace (K1.submatrix Fin.castSucc Fin.castSucc)
                  = ∑ a', (K1.submatrix Fin.castSucc Fin.castSucc) a' a' := rfl
              rw [htr]
              exact Finset.sum_congr rfl fun a' _ => Matrix.submatrix_apply _ _ _ _ _
            have htrK : Matrix.trace K = (m : ℝ) * t + t := by
              have htr : Matrix.trace K = ∑ i, K i i := rfl
              rw [htr, hsum]
              push_cast
              ring
            rw [hK1last, htrK1] at hsum1
            linarith
          obtain ⟨O', hO'1, hO'2, hO'diag⟩ :=
            ih m (by omega) (K1.submatrix Fin.castSucc Fin.castSucc) hK1'sym hmpos
          have htdiag : Matrix.trace (K1.submatrix Fin.castSucc Fin.castSucc)
              / (m : ℝ) = t := by
            rw [htrK1', mul_div_cancel_left₀ _ (by exact_mod_cast hmpos.ne')]
          set Õ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := extendOrth O' with hÕdef
          have hÕorth := extendOrth_orthogonal O' hO'1
          have hÕdiag : ∀ a, ((extendOrth O')ᵀ * K1 * (extendOrth O')) a a = t :=
            extendOrth_diag K1 O' t hK1last
              (fun k => by rw [hO'diag k]; exact htdiag)
          refine ⟨P * G * Õ, ?_, ?_, ?_⟩
          · calc (P * G * Õ)ᵀ * (P * G * Õ)
                = Õᵀ * (Gᵀ * (Pᵀ * P) * G) * Õ := by
                  rw [Matrix.transpose_mul, Matrix.transpose_mul]
                  simp only [Matrix.mul_assoc]
              _ = Õᵀ * (Gᵀ * G) * Õ := by rw [hPorth.1, Matrix.mul_one]
              _ = Õᵀ * Õ := by rw [hGorth.1, Matrix.mul_one]
              _ = 1 := hÕorth.1
          · calc (P * G * Õ) * (P * G * Õ)ᵀ
                = P * (G * (Õ * Õᵀ) * Gᵀ) * Pᵀ := by
                  rw [Matrix.transpose_mul, Matrix.transpose_mul]
                  simp only [Matrix.mul_assoc]
              _ = P * (G * Gᵀ) * Pᵀ := by rw [hÕorth.2, Matrix.mul_one]
              _ = P * Pᵀ := by rw [hGorth.2, Matrix.mul_one]
              _ = 1 := hPorth.2
          · intro a
            have hmat : (P * G * Õ)ᵀ * K * (P * G * Õ) = Õᵀ * K1 * Õ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, hK1def, hK2def]
              simp only [Matrix.mul_assoc]
            rw [hmat, hÕdiag a]

/-- Lemma 6 (Constant-diagonal lemma), paper §5: every real symmetric
matrix is orthogonally similar to a matrix with all diagonal entries
equal to `tr K / N`.

Proved by the Givens-rotation strong induction `constant_diagonal_aux`
below: if some diagonal entry differs from `t = tr K / N`, there are
`i, j` with `K_ii > t > K_jj`; after swapping `i` to the last index, a
Givens rotation fixes the last diagonal entry to `t`, and the induction
hypothesis applied to the remaining principal block (whose mean diagonal
is still `t`) finishes the job. -/
theorem constant_diagonal {N : ℕ} (hN : 0 < N) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : Kᵀ = K) :
    ∃ O : Matrix (Fin N) (Fin N) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        ∀ i, (Oᵀ * K * O) i i = Matrix.trace K / (N : ℝ) :=
  constant_diagonal_aux N K hK hN

end GraceDanielsson
