import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.ConstantDiagonal
import LeanFormalization.GraceDanielsson.Lemma2
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix

/-!
# Grace–Danielsson §5: the centred case (Proposition 7)

Proposition 7 of the paper: let `D = diag(1, a₁, ..., aₙ)` with `aᵢ ≥ 0`
and `Σ aᵢ ≤ 1`. Then `D = Σ_{k=0}^n u_k u_kᵀ` with every `u_k ∈ L`
(the Lorentz cone). Consequently the centred ellipsoid with semi-axes
`a₁, ..., aₙ` lies in a simplex `conv{π(u₀), ..., π(uₙ)} ⊆ Bⁿ`; if
`Σ aᵢ = 1` every vertex lies on the sphere.

Proof (paper): `K = D^{1/2} J D^{1/2} = diag(1, -a₁, ..., -aₙ)`, so
`tr K = 1 - Σ aᵢ ≥ 0`. Lemma 6 gives an orthogonal `O` with every
diagonal entry of `Oᵀ K O` equal to `tr K / (n+1) ≥ 0`. Let `u_k` be the
columns of `U = D^{1/2} O`, with signs chosen so that `(u_k)₀ ≥ 0`.
Then `U Uᵀ = D` and `u_kᵀ J u_k = (Oᵀ K O)_{kk} ≥ 0`, so `u_k ∈ L`.
Lemma 2 gives the simplex.

The decomposition `centred_decomp` below is proved in full, and the
simplex consequence `centred_nested` is proved from it via Lemma 2
(ii)⇒(i) (`Lemma2.lean`): for the centred ellipsoid, `W_E = D` itself,
and `W_E` maps nonzero future vectors to nonzero future vectors because
`aᵢ ≤ 1` (from `Σ aᵢ ≤ 1` and `aᵢ ≥ 0`).
-/

namespace GraceDanielsson

/-- Proposition 7 (Centred ellipsoids), decomposition part: for
`D = diag(1, a₁, ..., aₙ)` with `aᵢ ≥ 0` and `Σ aᵢ ≤ 1`, there are
vectors `u₀, ..., uₙ` in the Lorentz cone `L` with
`D = Σ_k u_k u_kᵀ`. -/
theorem centred_decomp (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1) :
    ∃ u : Fin (n + 1) → (Fin (n + 1) → ℝ),
      (∀ k, u k ∈ LorentzCone n) ∧
        Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) a)
          = ∑ k, Matrix.vecMulVec (u k) (u k) := by
  -- The diagonal of `D`, of `K = D^{1/2} J D^{1/2}`, and of `D^{1/2}`.
  set dD : Fin (n + 1) → ℝ := Fin.cons (α := fun _ => ℝ) (1 : ℝ) a with hdD
  set dK : Fin (n + 1) → ℝ :=
    Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun i => -a i) with hdK
  set s : Fin (n + 1) → ℝ :=
    Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun i => Real.sqrt (a i)) with hs
  set K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal dK with hKdef
  have hdD0 : dD 0 = 1 := by simp [hdD]
  have hdDsucc : ∀ i : Fin n, dD i.succ = a i := by intro i; simp [hdD]
  have hs0 : s 0 = 1 := by simp [hs]
  have hssucc : ∀ i : Fin n, s i.succ = Real.sqrt (a i) := by intro i; simp [hs]
  -- `tr K = 1 - Σ aᵢ ≥ 0`.
  have htrK : Matrix.trace K = 1 - ∑ i, a i := by
    have h1 : Matrix.trace K = ∑ i, dK i := by simp [hKdef, Matrix.trace]
    rw [h1, Fin.sum_univ_succ]
    simp only [hdK, Fin.cons_zero, Fin.cons_succ, Finset.sum_neg_distrib]
    ring
  have htr_nonneg : 0 ≤ Matrix.trace K / ((n + 1 : ℕ) : ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    rw [htrK]
    linarith
  -- Lemma 6 applied to the symmetric matrix `K`.
  obtain ⟨O, hO1, hO2, hdiag⟩ :=
    constant_diagonal (N := n + 1) (Nat.succ_pos n) K (by simp [hKdef])
  -- The diagonal entry `(Oᵀ K O)_{kk}`, computed via `K` diagonal.
  have hentry : ∀ k : Fin (n + 1),
      (Oᵀ * K * O) k k = (O 0 k) ^ 2 - ∑ i, a i * (O i.succ k) ^ 2 := by
    intro k
    have h1 : (Oᵀ * K * O) k k = ∑ i, dK i * (O i k) ^ 2 := by
      rw [hKdef]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      apply Finset.sum_congr rfl
      intro i _
      have hsum' : (∑ j, O j k * (if j = i then dK j else 0)) = O i k * dK i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
      rw [hsum']; ring
    rw [h1, Fin.sum_univ_succ]
    simp only [hdK, Fin.cons_zero, Fin.cons_succ]
    have h2 : (∑ i, -a i * (O i.succ k) ^ 2)
        = -(∑ i, a i * (O i.succ k) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [neg_mul]
    rw [h2]
    ring
  -- Sign choice: `ε k = ±1` chosen so `(u_k)₀ = ε k * O 0 k ≥ 0`.
  set ε : Fin (n + 1) → ℝ := fun k => if O 0 k < 0 then -1 else 1 with hε
  have hε_sq : ∀ k : Fin (n + 1), (ε k) ^ 2 = 1 := by
    intro k
    simp only [hε]
    split <;> norm_num
  have hε0 : ∀ k : Fin (n + 1), 0 ≤ ε k * O 0 k := by
    intro k
    simp only [hε]
    split
    · rename_i h
      linarith
    · rename_i h
      have h' : 0 ≤ O 0 k := not_lt.mp h
      simpa using h'
  -- The vectors `u_k`: the columns of `U = D^{1/2} O`, with the sign
  -- choice above. `u k i = ε k * s i * O i k`.
  refine ⟨fun k i => ε k * s i * O i k, ?_, ?_⟩
  · -- Every `u_k` lies in the Lorentz cone.
    intro k
    refine ⟨?_, ?_⟩
    · show 0 ≤ ε k * s 0 * O 0 k
      rw [hs0]
      simpa using hε0 k
    · -- `(u_k)₀² - Σ (u_k)ᵢ² = (Oᵀ K O)_{kk} = tr K / (n+1) ≥ 0`.
      have hsucc : ∀ i : Fin n, (ε k * s i.succ * O i.succ k) ^ 2
          = a i * (O i.succ k) ^ 2 := by
        intro i
        rw [hssucc, mul_pow, mul_pow, hε_sq, Real.sq_sqrt (ha i)]
        ring
      have h0 : (ε k * s 0 * O 0 k) ^ 2 = (O 0 k) ^ 2 := by
        rw [hs0, mul_pow, mul_pow, hε_sq]
        ring
      have hsum_eq : (∑ i : Fin n, (ε k * s i.succ * O i.succ k) ^ 2)
          = ∑ i, a i * (O i.succ k) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => hsucc i)
      show (∑ i : Fin n, (ε k * s i.succ * O i.succ k) ^ 2)
        ≤ (ε k * s 0 * O 0 k) ^ 2
      rw [hsum_eq, h0]
      have hkey := hdiag k
      rw [hentry k] at hkey
      have hnonneg : 0 ≤ (O 0 k) ^ 2 - ∑ i, a i * (O i.succ k) ^ 2 := by
        rw [hkey]
        exact htr_nonneg
      linarith
  · -- `D = Σ_k u_k u_kᵀ`, from `O * Oᵀ = 1` and `(s i)² = dD i`.
    ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hterm : ∀ k : Fin (n + 1),
        (ε k * s i * O i k) * (ε k * s j * O j k)
          = s i * s j * (O i k * O j k) := by
      intro k
      have hεε : ε k * ε k = 1 := by
        have h := hε_sq k
        rw [pow_two] at h
        exact h
      calc (ε k * s i * O i k) * (ε k * s j * O j k)
          = (ε k * ε k) * (s i * s j) * (O i k * O j k) := by ring
        _ = s i * s j * (O i k * O j k) := by rw [hεε, one_mul]
    have hsum2 : (∑ k, (ε k * s i * O i k) * (ε k * s j * O j k))
        = s i * s j * ∑ k, O i k * O j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hterm k)
    rw [hsum2]
    have hOO : (∑ k, O i k * O j k)
        = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by
      have h1 : (∑ k, O i k * O j k) = (O * Oᵀ) i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.transpose_apply]
      rw [h1, hO2]
    rw [hOO]
    have hs2 : (s i) ^ 2 = dD i := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [hs0, hdD0]
      · simp [hssucc, hdDsucc, Real.sq_sqrt (ha j)]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
      rw [← pow_two]
      exact hs2.symm
    · simp only [Matrix.diagonal_apply_ne dD hij, Matrix.one_apply_ne hij, mul_zero]

/-- Proposition 7 (Centred ellipsoids), simplex consequence: the centred
ellipsoid with semi-axes `a₁, ..., aₙ` (with `aᵢ ≥ 0`, `Σ aᵢ ≤ 1`) is
nested in a simplex inside the unit ball.

Proof (paper): apply `centred_decomp` to get `u_k ∈ L` with
`D = Σ_k u_k u_kᵀ`; Lemma 2 (ii)⇒(i) then gives the centred ellipsoid
nested in `conv{π(u₀), ..., π(uₙ)} ⊆ Bⁿ`, where `π(x) = x⃗ / x₀`.
If `Σ aᵢ = 1` then `tr K = 0`, every `u_k` is null
(`u_kᵀ J u_k = 0`), and every vertex lies on the sphere. -/
theorem centred_nested (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1) :
    EllipsoidNested n 0 (Matrix.diagonal a) := by
  obtain ⟨u, huL, huD⟩ := centred_decomp n a ha hsum
  -- `W_E` for the centred ellipsoid is `D` itself.
  have hWE : WE n 0 (Matrix.diagonal a)
      = Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) a) := by
    ext i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [WE, Matrix.diagonal]
    · simp [WE, Matrix.diagonal, Ne.symm (Fin.succ_ne_zero j')]
    · simp [WE, Matrix.diagonal]
    · by_cases hij : i' = j'
      · subst hij
        simp [WE, Matrix.diagonal]
      · have hne : i'.succ ≠ j'.succ := by simpa using hij
        simp [WE, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hne]
  -- The Lorentz decomposition of `W_E` is the centred decomposition.
  have hdec : HasLorentzDecomp n n (WE n 0 (Matrix.diagonal a)) := by
    rw [hWE]
    exact ⟨u, u, huL, huL, huD⟩
  -- `W_E` maps nonzero future vectors to nonzero future vectors
  -- (here `aᵢ ≤ 1`, since `Σ aᵢ ≤ 1` and `aᵢ ≥ 0`).
  have hW : ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n 0 (Matrix.diagonal a) *ᵥ y ∈ LorentzCone n ∧
        WE n 0 (Matrix.diagonal a) *ᵥ y ≠ 0 := by
    intro y hy hyne
    have hy0 : 0 < y 0 := lorentzCone_pos_of_ne_zero n hy hyne
    have hy0' : y 0 ≠ 0 := ne_of_gt hy0
    have ha1 : ∀ i, a i ≤ 1 := by
      intro i
      calc a i ≤ ∑ i, a i :=
            Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
        _ ≤ 1 := hsum
    have hWE0 : (WE n 0 (Matrix.diagonal a) *ᵥ y) 0 = y 0 := by
      show (∑ j, WE n 0 (Matrix.diagonal a) 0 j * y j) = y 0
      rw [Fin.sum_univ_succ]
      simp [WE]
    have hWEsucc : ∀ i : Fin n,
        (WE n 0 (Matrix.diagonal a) *ᵥ y) i.succ = a i * y i.succ := by
      intro i
      show (∑ j, WE n 0 (Matrix.diagonal a) i.succ j * y j) = a i * y i.succ
      rw [Fin.sum_univ_succ]
      simp only [WE_apply_succ_zero, WE_apply_succ_succ]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal]
      · intro j _ hji
        simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
      · simp
    constructor
    · rw [mem_lorentzCone]
      refine ⟨by rw [hWE0]; exact le_of_lt hy0, ?_⟩
      rw [hWE0]
      calc ∑ i : Fin n, ((WE n 0 (Matrix.diagonal a) *ᵥ y) i.succ) ^ 2
          = ∑ i : Fin n, (a i * y i.succ) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hWEsucc i]
        _ ≤ ∑ i : Fin n, (y i.succ) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hai : (a i) ^ 2 ≤ 1 := by
              simpa using pow_le_pow_left₀ (ha i) (ha1 i) 2
            calc (a i * y i.succ) ^ 2 = (a i) ^ 2 * (y i.succ) ^ 2 := by ring
              _ ≤ 1 * (y i.succ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hai (sq_nonneg _)
              _ = (y i.succ) ^ 2 := one_mul _
        _ ≤ (y 0) ^ 2 := hy.2
    · intro hzero
      have h0 : (WE n 0 (Matrix.diagonal a) *ᵥ y) 0 = 0 := by
        rw [hzero]
        rfl
      rw [hWE0] at h0
      exact absurd h0 hy0'
  -- Lemma 2 (ii)⇒(i) gives the simplex; `E_{W_E} = E` identifies it.
  obtain ⟨v, hv⟩ := lemma2_ii_imp_i n hW hdec
  rw [steeringSet_WE n] at hv
  exact ⟨v, hv⟩

end GraceDanielsson
