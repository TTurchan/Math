import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.Centred
import LeanFormalization.GraceDanielsson.Lemma2
import LeanFormalization.GraceDanielsson.LorentzSVD
import LeanFormalization.GraceDanielsson.Theorem3

open scoped Matrix

/-!
# Grace–Danielsson Theorem 1: the main theorem

Paper §4 (Theorem 1). Let `E` be an ellipsoid in the unit ball `Bⁿ` with
associated matrix `W_E`, and let `σ₀ ≥ σ₁ ≥ ⋯ ≥ σₙ` be its Lorentz singular
values (the singular values of `W_E` relative to the Lorentz group). Then
there is an `n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `σ₁ + ⋯ + σₙ ≤ σ₀`.

* Necessity is Theorem 3(c) (`Theorem3.lean`): a nested simplex gives a
  Lorentz decomposition of `W_E`, and the trace argument gives the
  criterion. Both theorems are stated with an affinely independent
  simplex, matching `theorem3c`; the paper's statement from
  `EllipsoidNested` alone is false (see the counterexample in the
  docstring of `grace_danielsson_theorem1`).
* Sufficiency is the assembly done here: the Lorentz SVD
  (`LorentzSVD.lean`, Proposition 5) writes `W_E = Λ · diag σ · P⁻¹`;
  writing `diag σ = σ₀ · D` with `D = diag (1, σ₁/σ₀, …, σₙ/σ₀)` and
  using the centred decomposition of `D` with linearly independent left
  factors (`centred_decomp_linIndep`, which handles the singular case
  by restricting to the support of the scaled singular values) gives a
  Lorentz decomposition of `W_E` with linearly independent left
  factors; Lemma 2 (ii)⇒(i) with affine independence
  (`lemma2_ii_imp_i_affine`) then produces the simplex, and
  `E_{W_E} = E` (`steeringSet_WE`) identifies it with `E`.

The paper states Theorem 1 for `E` contained in the *interior* of `Bⁿ`
(that is the hypothesis of Proposition 5: `W_E` maps `L ∖ {0}` into the
interior of `L`). The main theorem below takes that hypothesis in its
`W_E`-form, as required by Lemma 2; `WE_maps_cone_of_ellipsoid_interior`
derives it from the paper's hypothesis, and
`grace_danielsson_theorem1_interior` restates the theorem in the paper's
form.
-/

namespace GraceDanielsson

variable (n : ℕ)

/-- `J` preserves the future Lorentz cone: it flips the spatial signs,
so `x₀` and `∑ xᵢ²` are unchanged. -/
theorem lorentzJ_mem_cone {x : Fin (n + 1) → ℝ} (hx : x ∈ LorentzCone n) :
    lorentzJ n *ᵥ x ∈ LorentzCone n := by
  rw [mem_lorentzCone] at hx ⊢
  obtain ⟨hx0, hx2⟩ := hx
  have hJ : ∀ i, (lorentzJ n *ᵥ x) i = (if i = 0 then (1 : ℝ) else -1) * x i := by
    intro i
    simp only [lorentzJ, Matrix.mulVec_diagonal]
  constructor
  · rw [hJ 0]
    simpa using hx0
  · have h0 : (lorentzJ n *ᵥ x) 0 = x 0 := by rw [hJ 0]; simp
    rw [h0]
    calc ∑ i : Fin n, ((lorentzJ n *ᵥ x) i.succ) ^ 2
        = ∑ i : Fin n, (x i.succ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hJ i.succ, ite_eq_right (Fin.succ_ne_zero i)]
          ring
      _ ≤ (x 0) ^ 2 := hx2

/-- The Lorentz cone is closed under nonnegative scaling. -/
theorem lorentzCone_smul {x : Fin (n + 1) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ LorentzCone n) : r • x ∈ LorentzCone n := by
  rw [mem_lorentzCone] at hx ⊢
  obtain ⟨hx0, hx2⟩ := hx
  constructor
  · show 0 ≤ (r • x) 0
    rw [Pi.smul_apply]
    exact mul_nonneg hr hx0
  · have hsum : ∑ i : Fin n, ((r • x) i.succ) ^ 2
        = r ^ 2 * ∑ i : Fin n, (x i.succ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply]
      ring
    have h0 : (r • x) 0 = r * x 0 := Pi.smul_apply _ _ _
    rw [hsum, h0, mul_pow]
    exact mul_le_mul_of_nonneg_left hx2 (sq_nonneg r)

/-- `SimplexGen` with `k = n` is the `n`-simplex of `Basic.lean`. -/
theorem simplexGen_eq_simplex (v : Fin (n + 1) → Fin n → ℝ) :
    SimplexGen n n v = Simplex n v := rfl

/-- If `E` is contained in the interior of the ball, then `W_E` maps
nonzero future vectors to nonzero future vectors (the hypothesis of
Proposition 5; paper §4). Proof sketch: for `y ∈ L ∖ {0}`, `y₀ > 0`,
and `u = y⃗ / y₀` has `∑ uᵢ² ≤ 1`, so `c + Tu ∈ E` lies in the
interior of the ball; `W_E y = y₀ · (1, c + Tu)`, hence `(W_E y)₀ = y₀`
and `∑ (W_E y)ᵢ² = y₀² ∑ (c + Tu)ᵢ² < y₀²`. -/
theorem WE_maps_cone_of_ellipsoid_interior {c : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ x ∈ Ellipsoid n c T, ∑ i, (x i) ^ 2 < 1) :
    ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n c T *ᵥ y ∈ LorentzCone n ∧ WE n c T *ᵥ y ≠ 0 := by
  intro y hy hyne
  have hy0 : 0 < y 0 := lorentzCone_pos_of_ne_zero n hy hyne
  have hy0' : y 0 ≠ 0 := ne_of_gt hy0
  -- Entries of `W_E *ᵥ y`.
  have hWE0 : (WE n c T *ᵥ y) 0 = y 0 := by
    show (∑ j, WE n c T 0 j * y j) = y 0
    rw [Fin.sum_univ_succ]
    simp [WE]
  have hWEsucc : ∀ i : Fin n,
      (WE n c T *ᵥ y) i.succ = c i * y 0 + (T *ᵥ fun j => y j.succ) i := by
    intro i
    show (∑ j, WE n c T i.succ j * y j) = c i * y 0 + (T *ᵥ fun j => y j.succ) i
    rw [Fin.sum_univ_succ]
    simp only [WE_apply_succ_zero, WE_apply_succ_succ]
    congr 1
  -- The point `c + Tu` is in `E`, where `u = y⃗ / y₀`.
  set u : Fin n → ℝ := fun j => y j.succ / y 0 with hu_def
  have hu_sum : ∑ i, (u i) ^ 2 ≤ 1 := by
    have h1 : ∑ i, (u i) ^ 2 = (∑ i : Fin n, (y i.succ) ^ 2) / (y 0) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow]
    rw [h1, div_le_one (pow_pos hy0 2)]
    exact hy.2
  have hz : c + T *ᵥ u ∈ Ellipsoid n c T := ⟨u, hu_sum, rfl⟩
  have hzlt := hE _ hz
  -- `(W_E y) i.succ = y₀ * (c + Tu) i`.
  have hsucc_eq : ∀ i : Fin n,
      (WE n c T *ᵥ y) i.succ = y 0 * (c + T *ᵥ u) i := by
    intro i
    rw [hWEsucc i]
    have hTu : (T *ᵥ fun j => y j.succ) i = y 0 * (T *ᵥ u) i := by
      show (∑ j, T i j * y j.succ) = y 0 * ∑ j, T i j * u j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hu_def]
      field_simp
    rw [hTu]
    simp only [Pi.add_apply]
    ring
  constructor
  · rw [mem_lorentzCone]
    refine ⟨by rw [hWE0]; exact le_of_lt hy0, ?_⟩
    rw [hWE0]
    calc ∑ i : Fin n, ((WE n c T *ᵥ y) i.succ) ^ 2
        = (y 0) ^ 2 * ∑ i, ((c + T *ᵥ u) i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hsucc_eq i]
          ring
      _ ≤ (y 0) ^ 2 := by
          have h1 : (y 0) ^ 2 * ∑ i, ((c + T *ᵥ u) i) ^ 2 ≤ (y 0) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hzlt) (le_of_lt (pow_pos hy0 2))
          simpa using h1
  · intro hzero
    have h0 : (WE n c T *ᵥ y) 0 = 0 := by
      rw [hzero]
      rfl
    rw [hWE0] at h0
    exact absurd h0 hy0'

/-- Linear independence from a diagonal sum of rank-one terms: if
`∑ k, (u k) (u k)ᵀ = diag d` with every `d i ≠ 0`, then the `u k` are
linearly independent. (The matrix `M` with columns `u k` satisfies
`M * Mᵀ = diag d`, hence is invertible.) -/
theorem linIndep_of_diag_vecMulVec_sum {m : ℕ} {d : Fin (m + 1) → ℝ}
    (hd : ∀ i, d i ≠ 0) {u : Fin (m + 1) → Fin (m + 1) → ℝ}
    (h : Matrix.diagonal d = ∑ k, Matrix.vecMulVec (u k) (u k)) :
    LinearIndependent ℝ u := by
  classical
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i k => u k i with hM
  have hMM : M * Mᵀ = Matrix.diagonal d := by
    rw [h]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, hM, Matrix.of_apply]
  set Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal fun i => (d i)⁻¹ with hDinv
  have hDinv1 : Matrix.diagonal d * Dinv = 1 := by
    rw [hDinv, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => d i * (d i)⁻¹) = (1 : Fin (m + 1) → ℝ) := by
      funext i
      exact mul_inv_cancel₀ (hd i)
    rw [h1]
    exact Matrix.diagonal_one
  have hright : M * (Mᵀ * Dinv) = 1 := by
    rw [← Matrix.mul_assoc, hMM, hDinv1]
  have hleft : (Mᵀ * Dinv) * M = 1 := mul_eq_one_comm.mp hright
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hMg : M *ᵥ g = 0 := by
    funext i
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Matrix.mulVec_apply_eq_sum]
    calc ∑ k, M i k * g k = ∑ k, g k * u k i := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hM]
          simp only [Matrix.of_apply, mul_comm]
      _ = 0 := hi
  have hgg : g = ((Mᵀ * Dinv) * M) *ᵥ g := by
    rw [hleft, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hMg, Matrix.mulVec_zero] at hgg
  intro i
  exact congrFun hgg i

/-- Projectivisation preserves (linear → affine) independence: if the
`u k` are linearly independent future vectors, their projectivisations
`π(u k) = (u k)⃗ / (u k)₀` are affinely independent. The lifted vectors
`(1, π(u k))` are the nonzero scalar multiples `(u k 0)⁻¹ • u k`. -/
theorem affineIndependent_proj_of_linearIndependent {m k : ℕ}
    {u : Fin (k + 1) → Fin (m + 1) → ℝ}
    (hu : LinearIndependent ℝ u) (huL : ∀ k, u k ∈ LorentzCone m)
    (hune : ∀ k, u k ≠ 0) :
    AffineIndependent ℝ (fun k => proj m (u k)) := by
  have hpos : ∀ k, 0 < u k 0 :=
    fun k => lorentzCone_pos_of_ne_zero m (huL k) (hune k)
  set w : Fin (k + 1) → Fin (m + 1) → ℝ :=
    fun k => Fin.cons (1 : ℝ) (proj m (u k)) with hw
  have hw_eq : ∀ k, w k = (u k 0)⁻¹ • u k := by
    intro k
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [hw, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact (inv_mul_cancel₀ (ne_of_gt (hpos k))).symm
    · simp only [hw, Fin.cons_succ, proj, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
        mul_comm]
  have hwLI : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k, (g k * (u k 0)⁻¹) • u k = 0 := by
      have h2 : (∑ k, g k • w k) = ∑ k, (g k * (u k 0)⁻¹) • u k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hw_eq k, smul_smul]
      rw [← h2, hg]
    have h3 := (Fintype.linearIndependent_iff (v := u)).mp hu _ hg'
    intro k
    have hk := h3 k
    exact (mul_eq_zero.mp hk).resolve_right (inv_ne_zero (ne_of_gt (hpos k)))
  rw [affineIndependent_iff]
  intro s g hg0 hg1
  set g' : Fin (k + 1) → ℝ := fun e => if e ∈ s then g e else 0 with hg'
  have hsum' : ∑ e, g' e • w e = 0 := by
    have h2 : (∑ e, g' e • w e) = ∑ e ∈ s, g e • w e := by
      have hite : (∑ e, g' e • w e)
          = ∑ e ∈ Finset.univ, (if e ∈ s then g e • w e else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ s <;> simp [hg', he]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2]
    have h3 : (∑ e ∈ s, g e • w e) = 0 := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have h4 : (∑ e ∈ s, g e • w e) 0 = ∑ e ∈ s, g e := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, Fin.cons_zero,
            mul_one]
        rw [h4, hg0]
        rfl
      · have h4 : (∑ e ∈ s, g e • w e) i'.succ
            = (∑ e ∈ s, g e • (fun k => proj m (u k)) e) i' := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, Fin.cons_succ]
        rw [h4]
        have h5 := congrFun hg1 i'
        simpa only [Finset.sum_apply, Pi.zero_apply] using h5
    exact h3
  have h4 := (Fintype.linearIndependent_iff (v := w)).mp hwLI _ hsum'
  intro e he
  have h5 := h4 e
  simpa [hg', he] using h5


/-- Centred decomposition with linearly independent left factors: for
`D = diag (1, a)` with `aᵢ ≥ 0` and `∑ aᵢ ≤ 1`, there are `x k, y k ∈ L`
with the `x k` linearly independent and `D = ∑ k, x k (y k)ᵀ`.

The centred decomposition (`centred_decomp`) alone does not give this:
its vectors are the columns of `D^{1/2} O`, which are dependent when
some `aᵢ = 0`. Instead, restrict to the support `S = {i : aᵢ > 0}`
(dimension `r`): there `D^{1/2}` is invertible, so the restricted
vectors are independent (by `linIndep_of_diag_vecMulVec_sum`); embed
them into `ℝ^{n+1}` (zero padding), and adjoin the vectors `(1, eⱼ)`
for `j ∉ S` with right factor `0`. The embedded vectors and the
`(1, eⱼ)` are jointly independent: the `(1, eⱼ)` are the only ones with
a nonzero `j`-th spatial coordinate. -/
theorem centred_decomp_linIndep (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1) :
    ∃ x y : Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ k, x k ∈ LorentzCone n) ∧ (∀ k, y k ∈ LorentzCone n) ∧
      LinearIndependent ℝ x ∧
      Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) a)
        = ∑ k, Matrix.vecMulVec (x k) (y k) := by
  classical
  -- Support of `a`.
  set S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < a i) with hSdef
  set r : ℕ := S.card with hrdef
  have haS : ∀ i ∈ S, 0 < a i := by
    intro i hi
    rw [hSdef] at hi
    exact (Finset.mem_filter.mp hi).2
  have haZ : ∀ i ∉ S, a i = 0 := by
    intro i hi
    have hle : a i ≤ 0 := by
      by_contra hcon
      exact hi (by
        rw [hSdef]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hcon⟩)
    exact le_antisymm hle (ha i)
  -- The support, enumerated.
  let eS : ↥S ≃ Fin r := Finset.equivFin S
  let ψ : Fin r → Fin n := fun j => (eS.symm j).val
  have hψmem : ∀ j, ψ j ∈ S := fun j => (eS.symm j).property
  have hψidx : ∀ j, eS ⟨ψ j, hψmem j⟩ = j := fun j => eS.apply_symm_apply j
  have hidxψ : ∀ i (hi : i ∈ S), ψ (eS ⟨i, hi⟩) = i :=
    fun i hi => congrArg Subtype.val (eS.symm_apply_apply ⟨i, hi⟩)
  have hψinj : Function.Injective ψ := by
    intro j₁ j₂ h
    have h2 : eS.symm j₁ = eS.symm j₂ := Subtype.ext h
    exact eS.symm.injective h2
  -- The complement, enumerated.
  have hcardC : Sᶜ.card = n - r := by
    rw [Finset.card_compl, Fintype.card_fin, hrdef]
  let eC : ↥Sᶜ ≃ Fin (Sᶜ.card) := Finset.equivFin Sᶜ
  let φ : Fin (n - r) → Fin n := fun j => (eC.symm ((finCongr hcardC).symm j)).val
  have hφmem : ∀ j, φ j ∉ S := fun j =>
    Finset.mem_compl.mp (eC.symm ((finCongr hcardC).symm j)).property
  have hφinj : Function.Injective φ := by
    intro j₁ j₂ h
    have h2 : eC.symm ((finCongr hcardC).symm j₁)
        = eC.symm ((finCongr hcardC).symm j₂) := Subtype.ext h
    have h3 := eC.symm.injective h2
    exact (finCongr hcardC).symm.injective h3
  -- Restricted singular values.
  set aS : Fin r → ℝ := fun j => a (ψ j) with haSdef
  have haSpos : ∀ j, 0 < aS j := fun j => haS _ (hψmem j)
  have hsumS : ∑ j, aS j ≤ 1 := by
    have h1 : ∑ j, aS j = ∑ i ∈ S, a i := by
      apply Finset.sum_bij (fun j _ => ψ j)
      · intro j _; exact hψmem j
      · intro j₁ _ j₂ _ h; exact hψinj h
      · intro i hi; exact ⟨eS ⟨i, hi⟩, Finset.mem_univ _, hidxψ i hi⟩
      · intro j _
        rfl
    rw [h1]
    calc ∑ i ∈ S, a i ≤ ∑ i, a i := Finset.sum_le_univ_sum_of_nonneg (fun i => ha i)
      _ ≤ 1 := hsum
  obtain ⟨u', hu'L, hu'D⟩ := centred_decomp r aS (fun j => (haSpos j).le) hsumS
  have hu'LI : LinearIndependent ℝ u' := by
    apply linIndep_of_diag_vecMulVec_sum (m := r)
      (d := Fin.cons (α := fun _ => ℝ) (1 : ℝ) aS)
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · simp only [Fin.cons_succ]
        exact ne_of_gt (haSpos j)
    · exact hu'D
  -- Embedding of the `r`-dimensional vectors into `ℝ^{n+1}`.
  let idx : ∀ i ∈ S, Fin r := fun i hi => eS ⟨i, hi⟩
  set Xemb : Fin (r + 1) → Fin (n + 1) → ℝ := fun k =>
    Fin.cons (u' k 0) (fun i' => if h : i' ∈ S then u' k (idx i' h).succ else 0)
    with hXemb
  have hXemb0 : ∀ k, Xemb k 0 = u' k 0 := by
    intro k
    simp [hXemb]
  have hXembS : ∀ k (i' : Fin n) (hi : i' ∈ S),
      Xemb k i'.succ = u' k (idx i' hi).succ := by
    intro k i' hi
    simp only [hXemb, Fin.cons_succ]
    rw [dite_eq_left hi]
  have hXembZ : ∀ k (i' : Fin n) (hi : i' ∉ S), Xemb k i'.succ = 0 := by
    intro k i' hi
    simp only [hXemb, Fin.cons_succ]
    rw [dite_eq_right hi]
  have hXembψ : ∀ k (j : Fin r), Xemb k (ψ j).succ = u' k j.succ := by
    intro k j
    rw [hXembS k (ψ j) (hψmem j)]
    exact congrArg (fun t => u' k t.succ) (hψidx j)
  have hXembL : ∀ k, Xemb k ∈ LorentzCone n := by
    intro k
    obtain ⟨h0, h2⟩ := hu'L k
    refine ⟨?_, ?_⟩
    · rw [hXemb0]; exact h0
    · rw [hXemb0]
      have hsum_eq : ∑ i : Fin n, (Xemb k i.succ) ^ 2
          = ∑ j : Fin r, (u' k j.succ) ^ 2 := by
        have hcomp : ∑ i ∈ Sᶜ, (Xemb k i.succ) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hXembZ k i (Finset.mem_compl.mp hi)]
          simp
        have hsplit := Finset.sum_add_sum_compl S (fun i => (Xemb k i.succ) ^ 2)
        rw [hcomp, add_zero] at hsplit
        rw [← hsplit]
        symm
        apply Finset.sum_bij (fun j _ => ψ j)
        · intro j _; exact hψmem j
        · intro j₁ _ j₂ _ h; exact hψinj h
        · intro i hi; exact ⟨idx i hi, Finset.mem_univ _, hidxψ i hi⟩
        · intro j _
          rw [hXembψ k j]
      rw [hsum_eq]
      exact h2
  have hXembLI : LinearIndependent ℝ Xemb := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k, g k • u' k = 0 := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have h0 := congrFun hg 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hXemb0] at h0
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          using h0
      · have h0 := congrFun hg (ψ j).succ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hXembψ] at h0
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          using h0
    exact (Fintype.linearIndependent_iff (v := u')).mp hu'LI _ hg'
  -- The extra left factors `(1, eⱼ)` for `j ∉ S`, with zero right factors.
  set Xextra : Fin (n - r) → Fin (n + 1) → ℝ := fun j =>
    Fin.cons (1 : ℝ) (Pi.single (φ j) 1) with hXextra
  have hXextraL : ∀ j, Xextra j ∈ LorentzCone n := by
    intro j
    refine ⟨?_, ?_⟩
    · show 0 ≤ Xextra j 0
      simp [hXextra]
    · show ∑ i : Fin n, (Xextra j i.succ) ^ 2 ≤ (Xextra j 0) ^ 2
      have h1 : ∑ i : Fin n, (Xextra j i.succ) ^ 2 = 1 := by
        simp only [hXextra, Fin.cons_succ]
        rw [Finset.sum_eq_single (φ j)]
        · simp
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi]
          simp
        · simp
      rw [h1]
      simp [hXextra]
  -- Combined family on the sum type.
  set Xsum : Fin (r + 1) ⊕ Fin (n - r) → Fin (n + 1) → ℝ :=
    Sum.elim Xemb Xextra with hXsum
  set Ysum : Fin (r + 1) ⊕ Fin (n - r) → Fin (n + 1) → ℝ :=
    Sum.elim Xemb (fun _ => 0) with hYsum
  have hXsumLI : LinearIndependent ℝ Xsum := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgr : ∀ j, g (Sum.inr j) = 0 := by
      intro j
      have h0 := congrFun hg (φ j).succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Fintype.sum_sum_type] at h0
      simp only [hXsum, Sum.elim_inl, Sum.elim_inr] at h0
      have hA : ∑ k, g (Sum.inl k) * Xemb k (φ j).succ = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [hXembZ k (φ j) (hφmem j), mul_zero]
      have hB : ∑ j', g (Sum.inr j') * Xextra j' (φ j).succ = g (Sum.inr j) := by
        rw [Finset.sum_eq_single j]
        · simp only [hXextra, Fin.cons_succ, Pi.single_eq_same, mul_one]
        · intro j' _ hj'
          have hne : φ j ≠ φ j' := fun h => hj' (hφinj h.symm)
          have h0 : Xextra j' (φ j).succ = 0 := by
            simp only [hXextra, Fin.cons_succ, Pi.single_eq_of_ne hne]
          rw [h0, mul_zero]
        · simp
      rw [hA, hB, zero_add] at h0
      exact h0
    have hgemb : ∑ k, g (Sum.inl k) • Xemb k = 0 := by
      have h1 : (∑ s, g s • Xsum s)
          = (∑ k, g (Sum.inl k) • Xemb k) + (∑ j, g (Sum.inr j) • Xextra j) := by
        rw [Fintype.sum_sum_type]
        simp only [hXsum, Sum.elim_inl, Sum.elim_inr]
      rw [h1] at hg
      have h2 : (∑ j, g (Sum.inr j) • Xextra j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hgr j, zero_smul]
      rw [h2, add_zero] at hg
      exact hg
    have h3 := (Fintype.linearIndependent_iff (v := Xemb)).mp hXembLI _ hgemb
    intro s
    cases s with
    | inl k => exact h3 k
    | inr j => exact hgr j
  have hsumD : Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) a)
      = ∑ s, Matrix.vecMulVec (Xsum s) (Ysum s) := by
    rw [Fintype.sum_sum_type]
    simp only [hXsum, hYsum, Sum.elim_inl, Sum.elim_inr]
    have hzero : (∑ j, Matrix.vecMulVec (Xextra j) (0 : Fin (n + 1) → ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact Matrix.vecMulVec_zero _
    rw [hzero, add_zero]
    ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hentry : ∀ p q : Fin (r + 1),
        (∑ k, u' k p * u' k q)
          = Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) aS) p q := by
      intro p q
      have h := congrFun (congrFun hu'D p) q
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at h
      exact h.symm
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have hs : (∑ k, Xemb k 0 * Xemb k 0) = ∑ k, u' k 0 * u' k 0 :=
        Finset.sum_congr rfl fun k _ => by rw [hXemb0]
      rw [hs, hentry 0 0]
      simp
    · by_cases hj : j' ∈ S
      · have hs : (∑ k, Xemb k 0 * Xemb k j'.succ)
            = ∑ k, u' k 0 * u' k (idx j' hj).succ :=
          Finset.sum_congr rfl fun k _ => by rw [hXemb0, hXembS k j' hj]
        rw [hs, hentry 0 (idx j' hj).succ,
          Matrix.diagonal_apply_ne _ (Ne.symm (Fin.succ_ne_zero j')),
          Matrix.diagonal_apply_ne _ (Ne.symm (Fin.succ_ne_zero _))]
      · have hs : (∑ k, Xemb k 0 * Xemb k j'.succ) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hXembZ k j' hj, mul_zero]
        rw [hs, Matrix.diagonal_apply_ne _ (Ne.symm (Fin.succ_ne_zero j'))]
    · by_cases hi : i' ∈ S
      · have hs : (∑ k, Xemb k i'.succ * Xemb k 0)
            = ∑ k, u' k (idx i' hi).succ * u' k 0 :=
          Finset.sum_congr rfl fun k _ => by rw [hXembS k i' hi, hXemb0]
        rw [hs, hentry (idx i' hi).succ 0,
          Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i'),
          Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _)]
      · have hs : (∑ k, Xemb k i'.succ * Xemb k 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hXembZ k i' hi, zero_mul]
        rw [hs, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]
    · by_cases hi : i' ∈ S <;> by_cases hj : j' ∈ S
      · have hs : (∑ k, Xemb k i'.succ * Xemb k j'.succ)
            = ∑ k, u' k (idx i' hi).succ * u' k (idx j' hj).succ :=
          Finset.sum_congr rfl fun k _ => by rw [hXembS k i' hi, hXembS k j' hj]
        rw [hs, hentry (idx i' hi).succ (idx j' hj).succ]
        by_cases hij : i' = j'
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Fin.cons_succ, haSdef]
          exact congrArg a (hidxψ i' hi).symm
        · have hne : idx i' hi ≠ idx j' hj := by
            intro hcon
            apply hij
            have hcon2 : ψ (idx i' hi) = ψ (idx j' hj) := by rw [hcon]
            rwa [hidxψ i' hi, hidxψ j' hj] at hcon2
          rw [Matrix.diagonal_apply_ne _
              (fun h => hij (Fin.succ_inj.mp h)),
            Matrix.diagonal_apply_ne _
              (fun h => hne (Fin.succ_inj.mp h))]
      · have hs : (∑ k, Xemb k i'.succ * Xemb k j'.succ) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hXembZ k j' hj, mul_zero]
        rw [hs, Matrix.diagonal_apply_ne _
          (by intro h; rw [Fin.succ_inj.mp h] at hi; exact hj hi)]
      · have hs : (∑ k, Xemb k i'.succ * Xemb k j'.succ) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hXembZ k i' hi, zero_mul]
        rw [hs, Matrix.diagonal_apply_ne _
          (by intro h; rw [← Fin.succ_inj.mp h] at hj; exact hi hj)]
      · have hs : (∑ k, Xemb k i'.succ * Xemb k j'.succ) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hXembZ k i' hi, zero_mul]
        rw [hs]
        by_cases hij : i' = j'
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          simp only [Fin.cons_succ]
          exact haZ i' hi
        · rw [Matrix.diagonal_apply_ne _
            (fun h => hij (Fin.succ_inj.mp h))]
  -- Transport along the index equivalence to `Fin (n + 1)`.
  have hrle : r ≤ n := by
    rw [hrdef]
    simpa using Finset.card_le_univ S
  have hcast : r + 1 + (n - r) = n + 1 := by omega
  let E : Fin (n + 1) ≃ Fin (r + 1) ⊕ Fin (n - r) :=
    (finCongr hcast).symm.trans (finSumFinEquiv (m := r + 1) (n := n - r)).symm
  refine ⟨fun j => Xsum (E j), fun j => Ysum (E j), ?_, ?_, ?_, ?_⟩
  · intro j
    show Xsum (E j) ∈ LorentzCone n
    cases h : E j with
    | inl k => exact hXembL k
    | inr j' => exact hXextraL j'
  · intro j
    show Ysum (E j) ∈ LorentzCone n
    cases h : E j with
    | inl k => exact hXembL k
    | inr j' =>
      show (0 : Fin (n + 1) → ℝ) ∈ LorentzCone n
      exact ⟨le_refl 0, by simp⟩
  · exact hXsumLI.comp E E.injective
  · exact hsumD.trans
      (Equiv.sum_comp E (fun s => Matrix.vecMulVec (Xsum s) (Ysum s))).symm


/-- Lemma 2 (ii)⇒(i) with affine independence: if `W = ∑ j, x j (y j)ᵀ`
with `x j, y j ∈ L` and the `x j` linearly independent (and hence
nonzero), then the steering set is contained in the simplex spanned by
the projectivisations `π(x j)`, which are affinely independent
(`affineIndependent_proj_of_linearIndependent`) and lie in `Bⁿ`.

This is the copy of `lemma2_ii_imp_i` (`Lemma2.lean`) with the affine
independence conclusion added; it is needed here because
`lemma2_ii_imp_i` only returns the nesting, and the vertices it
produces are not accessible from its statement. -/
theorem lemma2_ii_imp_i_affine {k : ℕ} {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {x y : Fin (k + 1) → Fin (n + 1) → ℝ}
    (hxL : ∀ j, x j ∈ LorentzCone n) (hyL : ∀ j, y j ∈ LorentzCone n)
    (hWdec : W = ∑ j, Matrix.vecMulVec (x j) (y j))
    (hW : ∀ y ∈ LorentzCone n, y ≠ 0 → W *ᵥ y ∈ LorentzCone n ∧ W *ᵥ y ≠ 0)
    (hxLI : LinearIndependent ℝ x) :
    ∃ v : Fin (k + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      Nesting n (SteeringSet n W) (SimplexGen n k v) := by
  classical
  have hxne : ∀ j, x j ≠ 0 := fun j => hxLI.ne_zero j
  set v : Fin (k + 1) → Fin n → ℝ := fun j => proj n (x j) with hv_def
  have hvj : ∀ j, v j = proj n (x j) := fun j => by rw [hv_def]
  refine ⟨v, affineIndependent_proj_of_linearIndependent hxLI hxL hxne, ⟨?_, ?_⟩⟩
  · -- `E_W ⊆ Δ`: write `π(W y₀)` as a convex combination of the `π(x j)`.
    intro z hz
    obtain ⟨y₀, hy₀L, hy₀ne, rfl⟩ := hz
    obtain ⟨hwL, hwne⟩ := hW y₀ hy₀L hy₀ne
    have hwpos : 0 < (W *ᵥ y₀) 0 := lorentzCone_pos_of_ne_zero n hwL hwne
    have hw0ne : (W *ᵥ y₀) 0 ≠ 0 := ne_of_gt hwpos
    set c : Fin (k + 1) → ℝ := fun j => y j ⬝ᵥ y₀ with hc_def
    have hc0 : ∀ j, 0 ≤ c j :=
      fun j => lorentzCone_dotProduct_nonneg n (hyL j) hy₀L
    have hWy : W *ᵥ y₀ = ∑ j, c j • x j := by
      rw [hWdec, Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun j _ => vecMulVec_mulVec_real n (x j) (y j) y₀
    have hw0 : (W *ᵥ y₀) 0 = ∑ j, c j * x j 0 := by
      rw [hWy]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hws : ∀ i : Fin n, (W *ᵥ y₀) i.succ = ∑ j, c j * x j i.succ := by
      intro i
      rw [hWy]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set wgt : Fin (k + 1) → ℝ := fun j => c j * x j 0 / (W *ᵥ y₀) 0 with hwgt_def
    have hwgt0 : ∀ j ∈ Finset.univ, 0 ≤ wgt j := by
      intro j _
      simp only [hwgt_def]
      exact div_nonneg (mul_nonneg (hc0 j) (hxL j).1) (le_of_lt hwpos)
    have hwgtsum : ∑ j, wgt j = 1 := by
      simp only [hwgt_def]
      rw [← Finset.sum_div, ← hw0]
      exact div_self hw0ne
    have hcm : Finset.univ.centerMass wgt v = proj n (W *ᵥ y₀) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwgtsum]
      funext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ j, wgt j * v j i = c j * x j i.succ / (W *ᵥ y₀) 0 := by
        intro j
        have hxj0 : x j 0 ≠ 0 :=
          ne_of_gt (lorentzCone_pos_of_ne_zero n (hxL j) (hxne j))
        rw [hvj j]
        show (c j * x j 0 / (W *ᵥ y₀) 0) * (x j i.succ / x j 0)
          = c j * x j i.succ / (W *ᵥ y₀) 0
        rw [div_mul_div_comm,
          show c j * x j 0 * x j i.succ = (c j * x j i.succ) * x j 0 by ring,
          mul_div_mul_right _ _ hxj0]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div, ← hws i]
      rfl
    rw [← hcm]
    change Finset.univ.centerMass wgt v ∈ convexHull ℝ (Set.range v)
    exact Finset.centerMass_mem_convexHull Finset.univ hwgt0
      (by rw [hwgtsum]; exact one_pos) (fun j _ => Set.mem_range_self j)
  · -- `Δ ⊆ Bⁿ`: every vertex is in `Bⁿ` and `Bⁿ` is convex.
    apply convexHull_min
    · intro z hz
      obtain ⟨j, rfl⟩ := hz
      have h := proj_mem_unitBall n (hxL j) (hxne j)
      simpa [hvj j] using h
    · exact convex_unitBall n

/-- **Theorem 1 (Grace–Danielsson, paper §4).** Let `E` be the ellipsoid
with data `(c, T)`, let `σ` be its Lorentz singular values (a Lorentz
SVD of `W_E`), and assume `W_E` maps nonzero future vectors to nonzero
future vectors (equivalently, `E` lies in the interior of the ball;
see `WE_maps_cone_of_ellipsoid_interior`). Then `E` admits an
`n`-simplex `Δ` with `E ⊆ Δ ⊆ Bⁿ` iff `σ₁ + ⋯ + σₙ ≤ σ₀`.

RESTATEMENT (2026-12-09): the left-hand side takes the nesting with an
*affinely independent* simplex as hypothesis, matching `theorem3c`
(`Theorem3.lean`); the paper's statement from `EllipsoidNested` alone
is FALSE without affine independence. Counterexample (`n = 3`): the
flat disk of radius `0.6` in the plane `z = 0` (`c = 0`,
`T = diag (0.6, 0.6, 0)`) is nested in the degenerate square simplex
with vertices `(±1/√2, ±1/√2, 0)`, yet `σ = (1, 0.6, 0.6, 0)` has
`σ₁ + σ₂ + σ₃ = 1.2 > 1`.

Necessity is Theorem 3(c), proved in `Theorem3.lean`. Sufficiency is
proved here from the Lorentz SVD, the centred decomposition with
linearly independent left factors (`centred_decomp_linIndep`, which
handles the singular case by restricting to the support of `a` and
adjoining the vectors `(1, eⱼ)` for the zero coordinates), and Lemma 2
(ii)⇒(i) with affine independence (`lemma2_ii_imp_i_affine`). -/
theorem grace_danielsson_theorem1 {c : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (n + 1) → ℝ}
    (hW : ∀ y ∈ LorentzCone n, y ≠ 0 →
      WE n c T *ᵥ y ∈ LorentzCone n ∧ WE n c T *ᵥ y ≠ 0)
    (hsvd : LorentzSVD n (WE n c T) σ) :
    (∃ v : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      Nesting n (Ellipsoid n c T) (SimplexGen n n v)) ↔ lorentzCriterion n σ := by
  constructor
  · intro hnest
    exact theorem3c n hnest hsvd
  · intro hcrit
    obtain ⟨Λ, P, hΛ, hP, hWP, hσ0, hσ⟩ := hsvd
    -- Scaled singular values `aᵢ = σᵢ₊₁ / σ₀`, satisfying `∑ aᵢ ≤ 1`.
    set a : Fin n → ℝ := fun i => σ i.succ / σ 0 with ha_def
    have ha_nonneg : ∀ i, 0 ≤ a i :=
      fun i => div_nonneg (hσ i.succ).1 hσ0.le
    have ha_sum : ∑ i, a i ≤ 1 := by
      have hsum : ∑ i, a i = (∑ i : Fin n, σ i.succ) / σ 0 := by
        simp only [ha_def, Finset.sum_div]
      rw [hsum, div_le_one hσ0]
      exact hcrit
    obtain ⟨xD, yD, hxD, hyD, hxDLI, hD⟩ :=
      centred_decomp_linIndep n a ha_nonneg ha_sum
    -- `diag σ = σ₀ • diag (1, a₁, …, aₙ)`.
    have hdiag : Matrix.diagonal σ
        = σ 0 • Matrix.diagonal (Fin.cons (α := fun _ => ℝ) (1 : ℝ) a) := by
      ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
      · by_cases hij : i' = j'
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            Fin.cons_succ, ha_def, smul_eq_mul]
          field_simp
        · have hne : i'.succ ≠ j'.succ := by simpa using hij
          simp [Matrix.diagonal_apply_ne _ hne]
    -- `W_E = Λ · diag σ · (J Pᵀ J)`, since `P⁻¹ = J Pᵀ J`.
    have hPinv : P * (lorentzJ n * Pᵀ * lorentzJ n) = 1 := lorentz_right_inv n hP.1
    have hWmat : WE n c T
        = Λ * Matrix.diagonal σ * (lorentzJ n * Pᵀ * lorentzJ n) := by
      have h1 : WE n c T * (P * (lorentzJ n * Pᵀ * lorentzJ n))
          = Λ * Matrix.diagonal σ * (lorentzJ n * Pᵀ * lorentzJ n) := by
        rw [← Matrix.mul_assoc, hWP]
      rwa [hPinv, Matrix.mul_one] at h1
    -- Substitute the diagonal and the centred decomposition.
    rw [hdiag, hD] at hWmat
    -- `(J Pᵀ J)ᵀ = J P J`.
    have hMT : (lorentzJ n * Pᵀ * lorentzJ n)ᵀ = lorentzJ n * P * lorentzJ n := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        lorentzJ_transpose, Matrix.mul_assoc]
    -- The Lorentz decomposition of `W_E` (Lemma 2 (ii)), with linearly
    -- independent left factors.
    set x' : Fin (n + 1) → Fin (n + 1) → ℝ := fun k => σ 0 • (Λ *ᵥ xD k)
      with hx'def
    set y' : Fin (n + 1) → Fin (n + 1) → ℝ :=
      fun k => (lorentzJ n * P * lorentzJ n) *ᵥ yD k with hy'def
    have hx'L : ∀ k, x' k ∈ LorentzCone n := by
      intro k
      show σ 0 • (Λ *ᵥ xD k) ∈ LorentzCone n
      exact lorentzCone_smul n (le_of_lt hσ0) (hΛ.2 _ (hxD k))
    have hy'L : ∀ k, y' k ∈ LorentzCone n := by
      intro k
      have h3 : lorentzJ n *ᵥ (P *ᵥ (lorentzJ n *ᵥ yD k)) ∈ LorentzCone n :=
        lorentzJ_mem_cone n (hP.2 _ (lorentzJ_mem_cone n (hyD k)))
      have h4 : (lorentzJ n * P * lorentzJ n) *ᵥ yD k
          = lorentzJ n *ᵥ (P *ᵥ (lorentzJ n *ᵥ yD k)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [hy'def]
      rwa [h4]
    have hx'LI : LinearIndependent ℝ x' := by
      have hleft : (lorentzJ n * Λᵀ * lorentzJ n) * Λ = 1 := by
        calc (lorentzJ n * Λᵀ * lorentzJ n) * Λ
            = lorentzJ n * (Λᵀ * lorentzJ n * Λ) := by simp only [Matrix.mul_assoc]
          _ = lorentzJ n * lorentzJ n := by rw [hΛ.1]
          _ = 1 := lorentzJ_mul_self n
      have hker : LinearMap.ker (σ 0 • Matrix.mulVecLin Λ) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro v₁ v₂ h
        have hsub : Λ *ᵥ (v₁ - v₂) = 0 := by
          have h1 : σ 0 • (Λ *ᵥ (v₁ - v₂)) = 0 := by
            have h2 : (σ 0 • Matrix.mulVecLin Λ) (v₁ - v₂) = 0 := by
              rw [map_sub, h, sub_self]
            simpa using h2
          rcases smul_eq_zero.mp h1 with h | h
          · exact absurd h (ne_of_gt hσ0)
          · exact h
        have hv3 : ((lorentzJ n * Λᵀ * lorentzJ n) * Λ) *ᵥ (v₁ - v₂) = v₁ - v₂ := by
          rw [hleft, Matrix.one_mulVec]
        rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero] at hv3
        exact sub_eq_zero.mp hv3.symm
      have hdisj : Disjoint (Submodule.span ℝ (Set.range xD))
          (LinearMap.ker (σ 0 • Matrix.mulVecLin Λ)) := by
        rw [hker]
        exact disjoint_bot_right
      have hmap := hxDLI.map hdisj
      convert hmap using 1
      funext k
      simp [hx'def]
    have hWsum : WE n c T = ∑ k, Matrix.vecMulVec (x' k) (y' k) := by
      rw [hWmat, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hx'def, hy'def]
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.smul_vecMulVec]
      congr 1
      rw [← Matrix.mulVec_transpose, hMT]
    -- Lemma 2 (ii)⇒(i) with affine independence gives the simplex;
    -- `E_{W_E} = E` identifies it.
    obtain ⟨v, hv_aff, hv⟩ := lemma2_ii_imp_i_affine n hx'L hy'L hWsum hW hx'LI
    rw [steeringSet_WE n] at hv
    exact ⟨v, hv_aff, hv⟩

/-- **Theorem 1 in the paper's form:** `E` contained in the interior of
the ball. -/
theorem grace_danielsson_theorem1_interior {c : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} {σ : Fin (n + 1) → ℝ}
    (hE : ∀ x ∈ Ellipsoid n c T, ∑ i, (x i) ^ 2 < 1)
    (hsvd : LorentzSVD n (WE n c T) σ) :
    (∃ v : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧
      Nesting n (Ellipsoid n c T) (SimplexGen n n v)) ↔ lorentzCriterion n σ :=
  grace_danielsson_theorem1 n (WE_maps_cone_of_ellipsoid_interior n hE) hsvd

end GraceDanielsson

