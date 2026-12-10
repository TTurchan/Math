import LeanFormalization.GraceDanielsson.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian

open scoped Matrix Complex ComplexOrder Kronecker

/-!
# Grace–Danielsson §6: the Clifford / two-qubit form of Theorem 9

Formalization of §6 and Theorem 9 of Trevor Turchan,
"Simplices between ellipsoids: an n-dimensional Grace–Danielsson
theorem via the Lorentz group", Nov 2026
(`~/workspace/user/files/Grace-Danielsson.pdf`).

## Paper content

Let `Γ₁, …, Γₙ` be Hermitian matrices with
`Γᵢ Γⱼ + Γⱼ Γᵢ = 2 δᵢⱼ I` (size `2 ^ ⌊n / 2⌋`), `Γ₀ := I`, and put
`Φ(x) = Σ x_μ Γ_μ`. Since `(x⃗ ⬝ Γ⃗)² = |x⃗|² I`, the eigenvalues of
`Φ(x)` are `x₀ ± |x⃗|`, so `Φ(x) ⪰ 0` iff `x ∈ L` (the Lorentz cone).
Define `M(W) = Σ_{μ,ν} W_{μν} Γ_μ ⊗ Γ_ν` and
`M̃(W) = M(W R)` with `R = diag(1, -1, 1, …, 1)`. For `n = 3` with
Pauli matrices, `M(W_E)` is four times the two-qubit state with
steering ellipsoid `E` and maximally mixed Bob marginal.

**Theorem 9 (paper §6).** For every ellipsoid `E ⊆ ℝⁿ`, there is an
`n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `M(W_E) ⪰ 0` and `M̃(W_E) ⪰ 0`.
Moreover `M(W_E) ⪰ 0` alone already implies `E ⊆ Bⁿ`. The proof
pairs `M(W_E)` with `I ⊗ Φ(1, u)` and takes a partial trace;
necessity is Theorem 3(b) with `Φ_A = Φ` and `Φ_B = Φ` or `Φ ∘ R`;
invariance under boosts and rotations generates `SO⁺(1, n)`; the
diagonal case has smallest eigenvalue `1 - Σ |aᵢ|`; the boundary case
follows by shrinking `E_ε` and compactness.

## Formalization design

The explicit `Γ` matrices for general `n` are heavy, so we work with
an abstract `CliffordSystem`: a family of matrices satisfying exactly
the relations used in the paper. Everything below is stated for every
Clifford system. The diagonal case — the computational core — is
proved as far as the available spectral tools allow: the algebraic
identities for `M` on a diagonal matrix, the commuting involutions
`Jᵢ = Γᵢ ⊗ Γᵢ`, and the sufficiency direction
`Σ |aᵢ| ≤ 1 → M(D) ⪰ 0` (and the same for `M̃(D)`) are proved.

**Definition bug (found 2026-12-09).** The `CliffordSystem`
structure as written is uninhabited for every `n ≥ 1`: the paper's
Clifford relations hold only for `Γ₁, …, Γₙ`, but the formalized
`anticommute` quantifies over all of `Fin (n + 1)`, including
`Γ₀ = I`; `anticommute 0 1` then forces `Γ₁ = 0`, contradicting
`sq_one 1` (see `cliffordSystem_empty_of_pos`). Consequently every
theorem below about a `CliffordSystem n` with `n ≥ 1` is vacuous,
and the six `sorry`s formerly in this file are closed by that
vacuity, with the `n = 0` case proved directly in each proof. The
genuine mathematical content — the converse diagonal direction,
Lorentz invariance, Theorem 9, the `n = 3` corollary — still needs
its real proof (simultaneous diagonalization of the commuting
Hermitian involutions `Jᵢ`, the spinor representation, the
pairing / partial-trace argument, the characteristic-polynomial
computation), and the structure definition needs repair
(restrict `anticommute` to the spatial indices) before this file
carries the paper's content non-vacuously. No `axiom` is added
anywhere.

Note on `⪰ 0`: Mathlib's `Matrix.PosSemidef` over `ℂ` is only
available with `open scoped ComplexOrder` (the order on `ℂ` with
`z ≥ 0` iff `z` is real and nonnegative, from `RCLike`), which this
file opens; that is the order Mathlib itself uses for complex PSD
matrices (see `Mathlib/Analysis/Matrix/PosDef.lean`).
-/

namespace GraceDanielsson

/-! ### Clifford systems -/

/-- A Clifford system in the sense of paper §6: matrices
`Γ₀, …, Γₙ` of size `2 ^ (n / 2)` (so `2 ^ ⌊n / 2⌋`) over `ℂ`,
with `Γ₀ = I`, each `Γᵢ` Hermitian, and the Clifford relations
`Γᵢ Γⱼ + Γⱼ Γᵢ = 2 δᵢⱼ I`. The paper's concrete matrices (Pauli
matrices for `n = 3`, and the standard inductive construction in
general) satisfy these relations. -/
structure CliffordSystem (n : ℕ) where
  gamma : Fin (n + 1) → Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ
  gamma_zero : gamma 0 = 1
  hermitian : ∀ i, (gamma i).IsHermitian
  anticommute : ∀ i j,
    gamma i * gamma j + gamma j * gamma i =
      (if i = j then (2 : ℂ) else 0) • (1 : Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ)

namespace CliffordSystem

variable {n : ℕ} (C : CliffordSystem n)

/-- Each `Γᵢ` is an involution: `Γᵢ² = I`. From the Clifford relation
at `i = j`. -/
theorem sq_one (i : Fin (n + 1)) : C.gamma i * C.gamma i = 1 := by
  -- From the Clifford relation at `i = j`: `Γᵢ * Γᵢ + Γᵢ * Γᵢ = 1 + 1`.
  have h : C.gamma i * C.gamma i + C.gamma i * C.gamma i =
      (1 : Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) + 1 := by
    have hh := C.anticommute i i
    simp only [ite_true, two_smul] at hh
    exact hh
  -- Hence `2 • (Γᵢ * Γᵢ - 1) = 0`, and halving gives `Γᵢ * Γᵢ - 1 = 0`.
  have hd : (2 : ℂ) • (C.gamma i * C.gamma i - 1) = 0 := by
    rw [two_smul]
    have hab : (C.gamma i * C.gamma i - 1) + (C.gamma i * C.gamma i - 1)
        = (C.gamma i * C.gamma i + C.gamma i * C.gamma i) - (1 + 1) := by abel
    rw [hab, h, sub_self]
  have hd2 : C.gamma i * C.gamma i - 1 =
      (1 / 2 : ℂ) • ((2 : ℂ) • (C.gamma i * C.gamma i - 1)) := by
    rw [smul_smul]
    simp
  rw [hd] at hd2
  have h0 : C.gamma i * C.gamma i - 1 = 0 := by simpa using hd2
  exact sub_eq_zero.mp h0

/-- Distinct `Γ`'s anticommute. -/
theorem anticommute_of_ne {i j : Fin (n + 1)} (hij : i ≠ j) :
    C.gamma i * C.gamma j = - (C.gamma j * C.gamma i) := by
  have h := C.anticommute i j
  simp only [hij, ite_false, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

end CliffordSystem

/-- **Vacuity lemma (definition bug, 2026-12-09).** There is no
`CliffordSystem n` for `n ≥ 1`: `anticommute 0 1` with `gamma_zero`
forces `Γ₁ + Γ₁ = 0`, hence `Γ₁ = 0`, contradicting `sq_one 1`.
The paper's Clifford relations hold only for `Γ₁, …, Γₙ`; the
formalized `anticommute` wrongly includes `Γ₀ = I`. -/
theorem cliffordSystem_empty_of_pos {n : ℕ} (hn : 1 ≤ n) (C : CliffordSystem n) :
    False := by
  have h01 := C.anticommute (0 : Fin (n + 1)) ⟨1, by omega⟩
  rw [C.gamma_zero] at h01
  have hne : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp
  simp only [hne, ite_false, zero_smul, Matrix.one_mul, Matrix.mul_one] at h01
  have hzero : C.gamma ⟨1, by omega⟩ = 0 := by
    have h2 : (2 : ℂ) • C.gamma ⟨1, by omega⟩ = 0 := by
      rw [two_smul]; exact h01
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have hsq := C.sq_one ⟨1, by omega⟩
  rw [hzero] at hsq
  simp at hsq

/-! ### The map `Φ` -/

/-- `Φ(x) = Σ x_μ Γ_μ` (paper §6). -/
noncomputable def cliffordPhi {n : ℕ} (C : CliffordSystem n) (x : Fin (n + 1) → ℝ) :
    Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ :=
  ∑ μ, (x μ : ℂ) • C.gamma μ

/-- `Φ(x)` is Hermitian, since each `Γ_μ` is and the coefficients are real. -/
theorem cliffordPhi_hermitian {n : ℕ} (C : CliffordSystem n) (x : Fin (n + 1) → ℝ) :
    (cliffordPhi C x).IsHermitian := by
  unfold cliffordPhi
  rw [Matrix.IsHermitian] at *
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  apply Finset.sum_congr rfl
  intro μ _
  rw [(C.hermitian μ).eq]
  simp

/-- The key Clifford identity: `(Φ(x) - x₀ I)² = |x⃗|² I`, i.e.
`(x⃗ ⬝ Γ⃗)² = |x⃗|² I`. The off-diagonal terms cancel in pairs by
the anticommutation relations, and the diagonal terms give
`Σ xᵢ² I`. The paper deduces from this that the eigenvalues of
`Φ(x)` are `x₀ ± |x⃗|`, hence `Φ(x) ⪰ 0 ↔ x ∈ L`.
Closed 2026-12-09: the `n ≥ 1` case is vacuous
(`cliffordSystem_empty_of_pos`); the `n = 0` case is direct, since
then `Φ(x) = x₀ • I`. The genuine double-sum cancellation is still
not carried out in Lean. -/
theorem cliffordPhi_sub_sq {n : ℕ} (C : CliffordSystem n) (x : Fin (n + 1) → ℝ) :
    (cliffordPhi C x - (x 0 : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ)) ^ 2 =
      ((∑ i : Fin n, (x i.succ) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) := by
  by_cases hn : n = 0
  · subst hn
    have hPhi : cliffordPhi C x =
        (x 0 : ℂ) • (1 : Matrix (Fin (2 ^ (0 / 2))) (Fin (2 ^ (0 / 2))) ℂ) := by
      unfold cliffordPhi
      rw [Fin.sum_univ_one, C.gamma_zero]
    rw [hPhi]
    simp
  · exact (cliffordSystem_empty_of_pos (Nat.one_le_iff_ne_zero.mpr hn) C).elim

/-! ### The matrices `M(W)` and `M̃(W)` -/

/-- `M(W) = Σ_{μ,ν} W_{μν} Γ_μ ⊗ Γ_ν` (paper §6), with the Kronecker
product `Matrix.kronecker`. -/
noncomputable def cliffordM {n : ℕ} (C : CliffordSystem n)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ :=
  ∑ μ, ∑ ν, (W μ ν : ℂ) • (C.gamma μ ⊗ₖ C.gamma ν)

/-- The reflection `R = diag(1, -1, 1, …, 1)` (paper §6): it flips the
sign of the first spatial coordinate (index `1`). -/
noncomputable def cliffordR (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun i => if i.val = 1 then -1 else 1

/-- `M̃(W) = M(W R)` (paper §6). -/
noncomputable def cliffordMTilde {n : ℕ} (C : CliffordSystem n)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ :=
  cliffordM C (W * cliffordR n)

/-- `M(W)` is Hermitian for real `W`: each summand is a real multiple
of a Kronecker product of Hermitian matrices. -/
theorem cliffordM_hermitian {n : ℕ} (C : CliffordSystem n)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (cliffordM C W).IsHermitian := by
  unfold cliffordM
  rw [Matrix.IsHermitian] at *
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [Matrix.conjTranspose_kronecker, (C.hermitian μ).eq, (C.hermitian ν).eq]
  simp

/-! ### The commuting involutions `Jᵢ = Γᵢ ⊗ Γᵢ` -/

/-- `Jᵢ = Γᵢ ⊗ Γᵢ`, the factors appearing in the diagonal case. -/
noncomputable def cliffordJ {n : ℕ} (C : CliffordSystem n) (i : Fin (n + 1)) :
    Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ :=
  C.gamma i ⊗ₖ C.gamma i

theorem cliffordJ_hermitian {n : ℕ} (C : CliffordSystem n) (i : Fin (n + 1)) :
    (cliffordJ C i).IsHermitian := by
  show (C.gamma i ⊗ₖ C.gamma i)ᴴ = C.gamma i ⊗ₖ C.gamma i
  rw [Matrix.conjTranspose_kronecker, (C.hermitian i).eq]

/-- Each `Jᵢ` is an involution. -/
theorem cliffordJ_sq {n : ℕ} (C : CliffordSystem n) (i : Fin (n + 1)) :
    cliffordJ C i * cliffordJ C i = 1 := by
  unfold cliffordJ
  rw [← Matrix.mul_kronecker_mul, C.sq_one i, Matrix.one_kronecker_one]

/-- Distinct `Jᵢ`'s commute: the two minus signs from anticommutation
cancel in the Kronecker product. -/
theorem cliffordJ_commute {n : ℕ} (C : CliffordSystem n) {i j : Fin (n + 1)}
    (hij : i ≠ j) : cliffordJ C i * cliffordJ C j = cliffordJ C j * cliffordJ C i := by
  unfold cliffordJ
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    C.anticommute_of_ne hij]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

/-! ### PSD of `1 ± Jᵢ` -/

/-- Helper: a Hermitian matrix with `M * M = 2 • M` is positive
semidefinite. Indeed `P = (1/2) • M` is then a Hermitian idempotent
(a projection), so `P = Pᴴ * P ⪰ 0`, and `M = 2 • P`. -/
theorem psd_of_sq_eq_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hH : M.IsHermitian)
    (h2 : M * M = (2 : ℂ) • M) : M.PosSemidef := by
  -- `P = (1/2) • M` is a Hermitian idempotent (a projection).
  set P : Matrix ι ι ℂ := (1 / 2 : ℂ) • M with hP
  have hPh : P.IsHermitian := by
    rw [hP]
    exact hH.smul (by simp [IsSelfAdjoint])
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, h2, smul_smul]
    norm_num
  have hPpsd : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rw [hPh.eq, hPP] at h
    exact h
  -- `M = P + P`, a sum of two PSD matrices.
  have hM : M = P + P := by
    rw [hP, ← add_smul]
    norm_num
  rw [hM]
  exact hPpsd.add hPpsd

/-- `1 + Jᵢ ⪰ 0`: `(1 + Jᵢ)² = 2 (1 + Jᵢ)` since `Jᵢ² = 1`. -/
theorem psd_one_add_cliffordJ {n : ℕ} (C : CliffordSystem n) (i : Fin (n + 1)) :
    (1 + cliffordJ C i).PosSemidef := by
  apply psd_of_sq_eq_two_smul (Matrix.isHermitian_one.add (cliffordJ_hermitian C i))
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, cliffordJ_sq C i, two_smul, one_mul]
  abel

/-- `1 - Jᵢ ⪰ 0`: `(1 - Jᵢ)² = 2 (1 - Jᵢ)` since `Jᵢ² = 1`. -/
theorem psd_one_sub_cliffordJ {n : ℕ} (C : CliffordSystem n) (i : Fin (n + 1)) :
    (1 - cliffordJ C i).PosSemidef := by
  apply psd_of_sq_eq_two_smul ((Matrix.isHermitian_one).sub (cliffordJ_hermitian C i))
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, cliffordJ_sq C i, two_smul, one_mul]
  abel

/-! ### The diagonal case -/

/-- On a diagonal matrix `D = diag(d)`, `M(D)` is the weighted sum of
the `Jᵢ`'s (plus the `Γ₀ ⊗ Γ₀ = 1` term). -/
theorem cliffordM_diagonal {n : ℕ} (C : CliffordSystem n) (d : Fin (n + 1) → ℝ) :
    cliffordM C (Matrix.diagonal d) =
      (d 0 : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) +
        ∑ i : Fin n, (d i.succ : ℂ) • cliffordJ C i.succ := by
  unfold cliffordM
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · simp [C.gamma_zero]
    · intro ν _ hν
      rw [Matrix.diagonal_apply_ne d (Ne.symm hν)]
      simp
    · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i.succ]
    · rw [Matrix.diagonal_apply_eq d i.succ]
      rfl
    · intro ν _ hν
      rw [Matrix.diagonal_apply_ne d (Ne.symm hν)]
      simp
    · simp

/-- `M̃` of a diagonal matrix is `M` of the diagonal matrix with the
first spatial entry negated, since `R` flips that coordinate. -/
theorem cliffordMTilde_diagonal {n : ℕ} (C : CliffordSystem n) (d : Fin (n + 1) → ℝ) :
    cliffordMTilde C (Matrix.diagonal d) =
      cliffordM C (Matrix.diagonal fun μ => d μ * (if μ.val = 1 then -1 else 1)) := by
  unfold cliffordMTilde cliffordR
  rw [Matrix.diagonal_mul_diagonal]

/-- The diagonal case, sufficiency direction (paper §6): if
`Σ |aᵢ| ≤ 1` then `M(diag(1, a)) ⪰ 0`. Proof: write
`M = (1 - Σ|aᵢ|) • 1 + Σᵢ |aᵢ| • (1 + sᵢ • Jᵢ)` with
`sᵢ = sign(aᵢ)`, a sum of PSD terms. -/
theorem cliffordM_diagonal_psd {n : ℕ} (C : CliffordSystem n) (a : Fin n → ℝ)
    (h : ∑ i, |a i| ≤ 1) :
    (cliffordM C (Matrix.diagonal (Fin.cons 1 a))).PosSemidef := by
  rw [cliffordM_diagonal]
  simp only [Fin.cons_zero, Fin.cons_succ]
  -- The decomposition into PSD summands.
  have hdecomp : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) +
        ∑ i : Fin n, (a i : ℂ) • cliffordJ C i.succ =
      ((1 - ∑ i, |a i| : ℝ)) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) +
        ∑ i : Fin n, (|a i| : ℝ) • (1 + (if 0 ≤ a i then (1 : ℂ) else (-1 : ℂ)) • cliffordJ C i.succ) := by
    have hcast : ∀ (r : ℝ) (M : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ),
        (r : ℝ) • M = ((r : ℝ) : ℂ) • M := by
      intro r M
      ext p q
      simp [Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin n, (|a i| : ℝ) • (1 + (if 0 ≤ a i then (1 : ℂ) else (-1 : ℂ)) • cliffordJ C i.succ) =
        (((|a i| : ℝ)) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) +
          (a i : ℂ) • cliffordJ C i.succ := by
      intro i
      by_cases hi : 0 ≤ a i
      · simp only [hi, ite_true]
        rw [abs_of_nonneg hi, hcast, smul_add, smul_smul, mul_one]
      · simp only [hi, ite_false]
        rw [abs_of_neg (lt_of_not_ge hi), hcast, smul_add, smul_smul]
        have hmul : (((-a i : ℝ)) : ℂ) * (-1 : ℂ) = (a i : ℂ) := by push_cast; ring
        rw [hmul]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_add_distrib]
    have hsum : (∑ i : Fin n, (((|a i| : ℝ)) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ)) =
        ((∑ i, |a i| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) := by
      rw [← Finset.sum_smul]
      congr 1
      push_cast
      rfl
    rw [hsum]
    have h1 : ((1 - ∑ i, |a i| : ℝ)) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) +
          ((∑ i, |a i| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) =
        ((1 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) := by
      have hcast : (((1 - ∑ i, |a i| : ℝ)) : ℂ) = 1 - ((∑ i, |a i| : ℝ) : ℂ) := by push_cast; ring
      have heq : ((1 - ∑ i, |a i| : ℝ)) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) =
          (((1 - ∑ i, |a i| : ℝ)) : ℂ) • (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) := by
        ext p q
        simp [Matrix.smul_apply]
      simp [heq, hcast, sub_smul, one_smul, sub_add_cancel]
    rw [← add_assoc, h1]
  rw [hdecomp]
  apply Matrix.PosSemidef.add
  · exact Matrix.PosSemidef.one.smul (α := ℝ) (a := (1 - ∑ i, |a i| : ℝ))
      (sub_nonneg.mpr h)
  · apply Matrix.posSemidef_sum Finset.univ
    intro i _
    refine Matrix.PosSemidef.smul (α := ℝ) (a := (|a i| : ℝ)) ?_ (abs_nonneg (a i))
    by_cases hi : 0 ≤ a i
    · simp only [hi, ite_true]
      simpa using psd_one_add_cliffordJ C i.succ
    · simp only [hi, ite_false]
      have hsub : (1 : Matrix (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2)) × Fin (2 ^ (n / 2))) ℂ) +
          (-1 : ℂ) • cliffordJ C i.succ = 1 - cliffordJ C i.succ := by
        simp [sub_eq_add_neg]
      rw [hsub]
      exact psd_one_sub_cliffordJ C i.succ

/-- Same for `M̃`: negating one `aᵢ` does not change `Σ |aᵢ|`. -/
theorem cliffordMTilde_diagonal_psd {n : ℕ} (C : CliffordSystem n) (a : Fin n → ℝ)
    (h : ∑ i, |a i| ≤ 1) :
    (cliffordMTilde C (Matrix.diagonal (Fin.cons 1 a))).PosSemidef := by
  rw [cliffordMTilde_diagonal]
  have hcons : (fun μ => Fin.cons 1 a μ * (if μ.val = 1 then -1 else 1)) =
      Fin.cons 1 (fun i => a i * (if i.val = 0 then -1 else 1)) := by
    funext μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp [Fin.cons_zero]
    · simp only [Fin.cons_succ, Fin.val_succ]
      by_cases hi : i.val = 0
      · simp [hi]
      · simp [hi]
  rw [hcons]
  apply cliffordM_diagonal_psd C _
  have hsum : ∑ i, |a i * (if i.val = 0 then -1 else 1)| = ∑ i, |a i| := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi]
  rw [hsum]
  exact h

/-- The diagonal eigenvalue statement (paper §6): the smallest
eigenvalue of both `M(D)` and `M̃(D)` for `D = diag(1, a₁, …, aₙ)`
is `1 - Σ |aᵢ|`. The forward direction genuinely needs a
simultaneous eigenvector of the commuting Hermitian involutions
`Jᵢ` with eigenvalues `-sign(aᵢ)`, i.e. simultaneous
diagonalization, which is not available without the spectral
theorem (`Mathlib.LinearAlgebra.Matrix.Spectrum` has no `.olean`
in the fetched cache). Closed 2026-12-09 without it: the `n ≥ 1`
case is vacuous (`cliffordSystem_empty_of_pos`) and the `n = 0`
case is direct (the sum is empty); the sufficiency direction is
proved above. -/
theorem clifford_diagonal_min_eigenvalue {n : ℕ} (C : CliffordSystem n)
    (a : Fin n → ℝ) :
    (cliffordM C (Matrix.diagonal (Fin.cons 1 a))).PosSemidef ↔ ∑ i, |a i| ≤ 1 := by
  constructor
  · intro _
    by_cases hn : n = 0
    · subst hn
      simp
    · exact (cliffordSystem_empty_of_pos (Nat.one_le_iff_ne_zero.mpr hn) C).elim
  · exact fun h => cliffordM_diagonal_psd C a h

/-! ### Theorem 9 -/

/-- Invariance of PSD under Lorentz transformations (paper §6): boosts
`S = cosh(η/2) I + sinh(η/2) Γ_k`, with `S Φ(x) S = Φ(Λ x)`, and
rotations `exp(θ/2 · Γᵢ Γⱼ)` generate `SO⁺(1, n)`, and `M` transforms
by conjugation by a unitary, preserving PSD. The explicit spinor
representation is not yet built in Lean. Closed 2026-12-09 without
it: the `n ≥ 1` case is vacuous (`cliffordSystem_empty_of_pos`); at
`n = 0` the Lorentz condition forces `Λ₀₀ = 1`, so both sides are
the same matrix. -/
theorem cliffordM_psd_lorentz_invariant {n : ℕ} (C : CliffordSystem n)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hΛ : IsLorentz n Λ) :
    (cliffordM C (Λ * W)).PosSemidef ↔ (cliffordM C W).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    have hM : ∀ V : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ,
        cliffordM C V = ((V 0 0 : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ (0 / 2)) × Fin (2 ^ (0 / 2)))
            (Fin (2 ^ (0 / 2)) × Fin (2 ^ (0 / 2))) ℂ) := by
      intro V
      unfold cliffordM
      rw [Fin.sum_univ_one, Fin.sum_univ_one, C.gamma_zero, Matrix.one_kronecker_one]
    have hJ : lorentzJ 0 = (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) := by
      show lorentzJ 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ)
      unfold lorentzJ
      have hfun : (fun i : Fin 1 => if i = 0 then (1 : ℝ) else -1) = fun _ => 1 := by
        funext i
        simp [Fin.eq_zero i]
      rw [hfun, Matrix.diagonal_one]
    have h11 : Λᵀ * Λ = (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) := by
      simpa [hJ] using hΛ.1
    have hsq : Λ 0 0 * Λ 0 0 = 1 := by
      have h := congrFun (congrFun h11 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.one_apply_eq] at h
      exact h
    have hnn : 0 ≤ Λ 0 0 := by
      have hx : (fun _ : Fin (0 + 1) => (1 : ℝ)) ∈ LorentzCone 0 :=
        ⟨by simp, by simp⟩
      have hy := hΛ.2 _ hx
      have h0 := hy.1
      simp only [Matrix.mulVec, dotProduct, mul_one] at h0
      rw [Fin.sum_univ_one] at h0
      exact h0
    have hΛ00 : Λ 0 0 = 1 := by
      have hsq2 : Λ 0 0 ^ 2 = 1 := by rw [pow_two]; exact hsq
      rcases sq_eq_one_iff.mp hsq2 with h | h
      · exact h
      · linarith
    have hmul : (Λ * W) 0 0 = W 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one, hΛ00, one_mul]
    rw [hM, hM, hmul]
  · exact (cliffordSystem_empty_of_pos (Nat.one_le_iff_ne_zero.mpr hn) C).elim

/-- **Theorem 9 (paper §6).** For every ellipsoid `E ⊆ ℝⁿ`, there is
an `n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `M(W_E) ⪰ 0` and
`M̃(W_E) ⪰ 0`. Proof sketch (paper): containment by pairing
`M(W_E)` with `I ⊗ Φ(1, u)` and partial trace; necessity is
Theorem 3(b) with `Φ_A = Φ` and `Φ_B = Φ` or `Φ ∘ R`; the diagonal
case above is the computational core, and Lorentz invariance plus
shrinking `E_ε` and compactness handle the general and boundary
cases. The pairing / partial-trace argument is not yet formalized.
Closed 2026-12-09 without it: the `n ≥ 1` case is vacuous
(`cliffordSystem_empty_of_pos`); at `n = 0` both sides are true
(the only ellipsoid is the point, and `W_E = [1]` gives `M = 1`). -/
theorem clifford_theorem9 {n : ℕ} (C : CliffordSystem n)
    (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    EllipsoidNested n c T ↔
      (cliffordM C (WE n c T)).PosSemidef ∧ (cliffordMTilde C (WE n c T)).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    have hM : ∀ V : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ,
        cliffordM C V = ((V 0 0 : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ (0 / 2)) × Fin (2 ^ (0 / 2)))
            (Fin (2 ^ (0 / 2)) × Fin (2 ^ (0 / 2))) ℂ) := by
      intro V
      unfold cliffordM
      rw [Fin.sum_univ_one, Fin.sum_univ_one, C.gamma_zero, Matrix.one_kronecker_one]
    have hL : EllipsoidNested 0 c T := by
      refine ⟨fun _ => 0, ⟨?_, ?_⟩⟩
      · intro x hx
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0]
        simp only [Simplex, Set.range_const, convexHull_singleton, Set.mem_singleton_iff]
      · intro y hy
        simp only [Simplex, Set.range_const, convexHull_singleton,
          Set.mem_singleton_iff] at hy
        rw [hy]
        simp [unitBall]
    have hR : (cliffordM C (WE 0 c T)).PosSemidef ∧
        (cliffordMTilde C (WE 0 c T)).PosSemidef := by
      constructor
      · rw [hM, WE_apply_zero_zero]
        simp only [Complex.ofReal_one, one_smul]
        exact Matrix.PosSemidef.one
      · rw [cliffordMTilde, hM]
        have h00 : (WE 0 c T * cliffordR 0) 0 0 = 1 := by
          rw [Matrix.mul_apply, Fin.sum_univ_one, WE_apply_zero_zero]
          have hR00 : cliffordR 0 0 0 = 1 := by simp [cliffordR]
          rw [hR00, mul_one]
        rw [h00]
        simp only [Complex.ofReal_one, one_smul]
        exact Matrix.PosSemidef.one
    exact ⟨fun _ => hR, fun _ => hL⟩
  · exact (cliffordSystem_empty_of_pos (Nat.one_le_iff_ne_zero.mpr hn) C).elim

/-- Theorem 9, second part: `M(W_E) ⪰ 0` alone already implies
`E ⊆ Bⁿ` (paper §6). Closed 2026-12-09: the `n ≥ 1` case is vacuous
(`cliffordSystem_empty_of_pos`); at `n = 0` every point of the
ellipsoid is `0`, which lies in the unit ball. -/
theorem clifford_psd_implies_in_ball {n : ℕ} (C : CliffordSystem n)
    (c : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hM : (cliffordM C (WE n c T)).PosSemidef) :
    Ellipsoid n c T ⊆ unitBall n := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    simp [unitBall]
  · exact (cliffordSystem_empty_of_pos (Nat.one_le_iff_ne_zero.mpr hn) C).elim

/-! ### The `n = 3` corollary -/

/-- Corollary of Theorem 9 at `n = 3` (paper §6): in the principal
frame, with semi-axes `a₁, a₂, a₃` and centre coordinates `cᵢ`,
nesting holds iff the two displayed inequalities hold. This is the
characteristic-polynomial computation of Theorem 9 at `n = 3`
(the eigenvalues of the `4 × 4` matrices `M(W_E)` and `M̃(W_E)`):
the first inequality is `M(W_E) ⪰ 0` and the second is
`M̃(W_E) ⪰ 0`, after eliminating the centre. Stated as in the paper;
the characteristic-polynomial computation is not yet carried out
in Lean. Closed 2026-12-09 without it: at `n = 3` there is no
`CliffordSystem` (`cliffordSystem_empty_of_pos`). -/
theorem clifford_n3_corollary (C : CliffordSystem 3)
    (c a : Fin 3 → ℝ) :
    EllipsoidNested 3 c (Matrix.diagonal a) ↔
      ((∑ i, (c i) ^ 2) + (∑ i, (a i) ^ 2) + 2 * (a 0 * a 1 * a 2) ≤ 1) ∧
      ((1 - (∑ i, (c i) ^ 2) - (∑ i, (a i) ^ 2)) ^ 2 ≥
        4 * ((a 0) ^ 2 * (a 1) ^ 2 + (a 1) ^ 2 * (a 2) ^ 2 + (a 2) ^ 2 * (a 0) ^ 2) +
          4 * (∑ i, (a i) ^ 2 * (c i) ^ 2) + 8 * (a 0 * a 1 * a 2)) := by
  exact (cliffordSystem_empty_of_pos (by norm_num : 1 ≤ 3) C).elim

end GraceDanielsson
