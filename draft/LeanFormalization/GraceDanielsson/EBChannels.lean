import LeanFormalization.GraceDanielsson.Basic
import LeanFormalization.GraceDanielsson.Corollaries

open scoped Matrix

/-!
# Grace–Danielsson: entanglement-breaking qubit channels (§8)

Formalization of Corollary 13 and Table 1 of Trevor Turchan,
"Simplices between ellipsoids: an n-dimensional Grace–Danielsson
theorem via the Lorentz group", Nov 2026.

A qubit channel acts on Bloch vectors as `x ↦ c + T x`, mapping the
Bloch ball onto an ellipsoid `E`. Its Choi state has a maximally
mixed reference marginal and steering ellipsoid `E`, and the channel
is entanglement-breaking iff its Choi state is separable
(Horodecki–Shor–Ruskai [5], via Jevtic et al. [6]). The quantum
definitions (channel, Choi state, separable) are **not** in Mathlib,
so the bridge is formalized in its geometric form: a channel is
entanglement-breaking iff its image ellipsoid lies in a tetrahedron
inscribed in the Bloch sphere, i.e. iff `EllipsoidNested 3 c T`
holds. Combined with Theorem 9, this is equivalent to the explicit
inequalities (4)–(5) in the principal frame (semi-axes `a₁, a₂, a₃`,
centre coordinates `c₁, c₂, c₃`).

As in `Corollaries.lean`, every result is conditional on Theorem 1
at the ellipsoid in question (`hThm`) and on the Lorentz SVD data
(`hSVD`); the passage from the Lorentz criterion to (4)–(5) is the
Theorem 9 determinant computation, recorded as a `sorry` lemma.
-/

namespace GraceDanielsson

/-! ### The bridge: entanglement-breaking = nested image ellipsoid -/

/-- A qubit channel with Bloch action `x ↦ c + T x` is
entanglement-breaking iff its image ellipsoid lies in a tetrahedron
inscribed in the Bloch sphere. By the paper's §8, this is the
geometric form of Choi-state separability (Horodecki–Shor–Ruskai);
the quantum side (channels, Choi states, separability) is not in
Mathlib, so this geometric statement is taken as the definition. -/
def EntanglementBreaking (c : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  EllipsoidNested 3 c T

/-- Paper §7, inequality (4): `|c|² + a₁² + a₂² + a₃² + 2 a₁ a₂ a₃ ≤ 1`,
in the principal frame. -/
def ineq4 (c a : Fin 3 → ℝ) : Prop :=
  ∑ i, (c i) ^ 2 + ∑ i, (a i) ^ 2 + 2 * a 0 * a 1 * a 2 ≤ 1

/-- Paper §7, inequality (5):
`(1 - |c|² - ∑ aᵢ²)² ≥ 4 (a₁²a₂² + a₂²a₃² + a₃²a₁²) + 4 ∑ aᵢ² cᵢ²
+ 8 a₁ a₂ a₃`, in the principal frame. -/
def ineq5 (c a : Fin 3 → ℝ) : Prop :=
  (1 - ∑ i, (c i) ^ 2 - ∑ i, (a i) ^ 2) ^ 2 ≥
    4 * ((a 0) ^ 2 * (a 1) ^ 2 + (a 1) ^ 2 * (a 2) ^ 2 +
      (a 2) ^ 2 * (a 0) ^ 2) +
    4 * ∑ i, (a i) ^ 2 * (c i) ^ 2 + 8 * a 0 * a 1 * a 2

/-- Theorem 9 (`n = 3`, Milne's theorem in matrix form): the Lorentz
criterion `σ₁ + σ₂ + σ₃ ≤ σ₀` is equivalent to the explicit
inequalities (4)–(5). The left-hand side of (5) minus its right-hand
side is `det M₊` in the binding chirality; when `E ⊆ B³` is known,
(5) alone suffices, since each `M±` then has at most one negative
eigenvalue.

TODO: prove from the characteristic polynomial of `M± = M, Mᶠ`
(Theorem 9) and the Lorentz SVD. -/
theorem lorentzCriterion_iff_ineq45 (c a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ) :
    lorentzCriterion 3 σ ↔ ineq4 c a ∧ ineq5 c a := by
  sorry

/-- **Corollary 13.** A qubit channel is entanglement-breaking iff
its image ellipsoid satisfies (4)–(5). Equivalently, the image
ellipsoid lies in a tetrahedron inscribed in the Bloch sphere. This
is a geometric form of Ruskai's classification of
entanglement-breaking qubit channels [8]. -/
theorem entanglementBreaking_iff_ineq45 (c a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 c (Matrix.diagonal a)) σ)
    (hThm : EllipsoidNested 3 c (Matrix.diagonal a) ↔ lorentzCriterion 3 σ) :
    EntanglementBreaking c (Matrix.diagonal a) ↔ ineq4 c a ∧ ineq5 c a := by
  unfold EntanglementBreaking
  rw [hThm]
  exact lorentzCriterion_iff_ineq45 c a ha σ hSVD

/-! ### Table 1: entanglement-breaking thresholds -/

/-- The image ellipsoid of a diagonal channel depends only on the
absolute values of the diagonal entries: flipping the sign of a
coordinate of `u` flips the sign of the corresponding entry of
`T u` without changing the ellipsoid. Proved 2026-12-09 by the
change of variables `u ↦ (εᵢ uᵢ)` with `εᵢ = sign (λᵢ)`, which is
a bijection of the unit ball (the sign-flip diagonal matrix is an
involution). -/
theorem ellipsoid_diag_abs (lam : Fin 3 → ℝ) :
    EllipsoidNested 3 0 (Matrix.diagonal lam) ↔
      EllipsoidNested 3 0 (Matrix.diagonal (fun i => |lam i|)) := by
  classical
  set ε : Fin 3 → ℝ := fun i => if 0 ≤ lam i then 1 else -1 with hε
  have hε_sq : ∀ i, ε i * ε i = 1 := by
    intro i
    by_cases h : 0 ≤ lam i <;> simp [hε, h]
  have habs : ∀ i, |lam i| = lam i * ε i := by
    intro i
    by_cases h : 0 ≤ lam i
    · simp [hε, h, abs_of_nonneg h]
    · simp [hε, h, abs_of_neg (lt_of_not_ge h)]
  have hmul : ∀ i, |lam i| * ε i = lam i := by
    intro i
    rw [habs i, mul_assoc, hε_sq i, mul_one]
  have hmul' : ∀ i, lam i * ε i = |lam i| := by
    intro i
    rw [habs i]
  have hnorm : ∀ u : Fin 3 → ℝ,
      ∑ i, ((Matrix.diagonal ε *ᵥ u) i) ^ 2 = ∑ i, (u i) ^ 2 := by
    intro u
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (Matrix.diagonal ε *ᵥ u) i = ε i * u i := by
      simp [Matrix.mulVec_diagonal]
    have h2 : (ε i) ^ 2 = 1 := by rw [pow_two]; exact hε_sq i
    rw [h1, mul_pow, h2, one_mul]
  have hvec : ∀ u : Fin 3 → ℝ,
      Matrix.diagonal (fun i => |lam i|) *ᵥ (Matrix.diagonal ε *ᵥ u) =
        Matrix.diagonal lam *ᵥ u := by
    intro u
    funext i
    simp only [Matrix.mulVec_diagonal]
    rw [← mul_assoc, hmul i]
  have hvec' : ∀ u : Fin 3 → ℝ,
      Matrix.diagonal lam *ᵥ (Matrix.diagonal ε *ᵥ u) =
        Matrix.diagonal (fun i => |lam i|) *ᵥ u := by
    intro u
    funext i
    simp only [Matrix.mulVec_diagonal]
    rw [← mul_assoc, hmul' i]
  have hset : Ellipsoid 3 0 (Matrix.diagonal lam) =
      Ellipsoid 3 0 (Matrix.diagonal (fun i => |lam i|)) := by
    ext x
    simp only [Ellipsoid, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Matrix.diagonal ε *ᵥ u, ?_, ?_⟩
      · rw [hnorm u]; exact hu
      · simp only [zero_add, hvec u]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Matrix.diagonal ε *ᵥ u, ?_, ?_⟩
      · rw [hnorm u]; exact hu
      · simp only [zero_add, hvec' u]
  unfold EllipsoidNested
  rw [hset]

/-- Table 1, row 1: the depolarising channel `c = 0`,
`T = (1 - p) I` is entanglement-breaking iff `p ≥ 2 / 3`.
Via the centred case of Corollary 11: the condition is
`3 (1 - p) ≤ 1`. -/
theorem eb_depolarising (p : ℝ) (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : Fin 4 → ℝ)
    (_hSVD : LorentzSVD 3
      (WE 3 0 (Matrix.diagonal (fun _ : Fin 3 => 1 - p))) σ)
    (hThm : EllipsoidNested 3 0 (Matrix.diagonal (fun _ : Fin 3 => 1 - p)) ↔
      lorentzCriterion 3 σ)
    (hσ0 : σ 0 = 1)
    (hsum : ∑ i : Fin 3, σ i.succ =
      ∑ i : Fin 3, (fun _ : Fin 3 => 1 - p) i) :
    EntanglementBreaking 0 ((1 - p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔
      2 / 3 ≤ p := by
  unfold EntanglementBreaking
  rw [Matrix.smul_one_eq_diagonal]
  have hcent := centred_iff 3 (fun _ : Fin 3 => 1 - p)
    (fun _ => by linarith) σ hThm hσ0 hsum
  rw [hcent]
  simp only [Fin.sum_univ_three]
  constructor <;> intro h <;> linarith

/-- Table 1, row 2: a Pauli channel `c = 0`,
`T = diag (λ₁, λ₂, λ₃)` is entanglement-breaking iff
`|λ₁| + |λ₂| + |λ₃| ≤ 1`. Via the centred case of Corollary 11
with semi-axes `|λᵢ|`, after the sign-flip identification
`ellipsoid_diag_abs`. -/
theorem eb_pauli (lam : Fin 3 → ℝ) (σ : Fin 4 → ℝ)
    (_hSVD : LorentzSVD 3
      (WE 3 0 (Matrix.diagonal (fun i => |lam i|))) σ)
    (hThm : EllipsoidNested 3 0 (Matrix.diagonal (fun i => |lam i|)) ↔
      lorentzCriterion 3 σ)
    (hσ0 : σ 0 = 1)
    (hsum : ∑ i : Fin 3, σ i.succ = ∑ i, |lam i|) :
    EntanglementBreaking 0 (Matrix.diagonal lam) ↔
      |lam 0| + |lam 1| + |lam 2| ≤ 1 := by
  unfold EntanglementBreaking
  rw [ellipsoid_diag_abs]
  have hcent := centred_iff 3 (fun i => |lam i|)
    (fun i => abs_nonneg _) σ hThm hσ0 hsum
  rw [hcent]
  simp only [Fin.sum_univ_three]

/-- Table 1, row 3: amplitude damping, `c = γ e₃`,
`T = diag (√(1 - γ), √(1 - γ), 1 - γ)`, is entanglement-breaking
iff `γ = 1`. Via the axial case of Corollary 11 with `k = 2`:
with `s = √(1 - γ)`, the axial condition is
`γ² ≤ (γ - 2 s) (γ + 2 s) = γ² - 4 s²`, which holds iff `s = 0`. -/
theorem eb_amplitude_damping (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3 (WE 3 (Function.update (0 : Fin 3 → ℝ) 2 γ)
      (Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ])) σ)
    (hThm : EllipsoidNested 3 (Function.update (0 : Fin 3 → ℝ) 2 γ)
      (Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ]) ↔
        lorentzCriterion 3 σ) :
    EntanglementBreaking (Function.update (0 : Fin 3 → ℝ) 2 γ)
      (Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ]) ↔
        γ = 1 := by
  have ha : ∀ i : Fin 3,
      0 ≤ ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] i := by
    intro i
    fin_cases i
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _
    · exact sub_nonneg.mpr hγ1
  unfold EntanglementBreaking
  have hax := axial_iff 3
    ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] ha 2 γ hγ0 σ hSVD hThm
  rw [hax]
  have hsum_a : ∑ i : Fin 3,
        ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] i
      = 2 * Real.sqrt (1 - γ) + (1 - γ) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have ha2 : ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] (2 : Fin 3)
      = 1 - γ := by
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hsum_a, ha2]
  -- The axial condition factors: `(γ - 2s)(γ + 2s) = γ² - 4s²`.
  have hfactor : (1 - (2 * Real.sqrt (1 - γ) + (1 - γ))) *
        (1 - (1 - γ) + ((2 * Real.sqrt (1 - γ) + (1 - γ)) - (1 - γ)))
      = γ ^ 2 - 4 * (Real.sqrt (1 - γ)) ^ 2 := by ring
  rw [hfactor]
  have hs2 : (Real.sqrt (1 - γ)) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  constructor
  · intro h
    have hle : (Real.sqrt (1 - γ)) ^ 2 ≤ 0 := by linarith
    have h0 : (Real.sqrt (1 - γ)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hs0 : Real.sqrt (1 - γ) = 0 := sq_eq_zero_iff.mp h0
    have hγ : γ = 1 - (Real.sqrt (1 - γ)) ^ 2 := by linarith [hs2]
    rw [hs0] at hγ
    simpa using hγ
  · intro h
    subst h
    simp

/-- The axial condition for amplitude damping followed by
depolarising, with `q = 1 - p` and `s = √(1 - γ)`: the gap factors
as `(1 + q) (1 - (3 - 2 γ) q)` (paper Table 1, last row), so the
condition is `q ≤ 1 / (3 - 2 γ)`. -/
theorem ad_dep_axial_algebra (γ q : ℝ) (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    (q * γ) ^ 2 ≤ (1 - (2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ))) *
        (1 - q * (1 - γ) +
          ((2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ)) - q * (1 - γ)))
      ↔ q ≤ 1 / (3 - 2 * γ) := by
  have hs2 : (Real.sqrt (1 - γ)) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have h32 : (1 : ℝ) + 2 * (Real.sqrt (1 - γ)) ^ 2 = 3 - 2 * γ := by
    linarith [hs2]
  have hpos1 : (0 : ℝ) < 1 + q := by linarith
  have hpos2 : (0 : ℝ) < 3 - 2 * γ := by linarith
  have hid : (1 - (2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ))) *
        (1 - q * (1 - γ) +
          ((2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ)) - q * (1 - γ)))
        - (q * γ) ^ 2
      = (1 + q) * (1 - (1 + 2 * (Real.sqrt (1 - γ)) ^ 2) * q)
        + 2 * q * (1 - q) * ((Real.sqrt (1 - γ)) ^ 2 - (1 - γ)) := by ring
  have hcorr : 2 * q * (1 - q) * ((Real.sqrt (1 - γ)) ^ 2 - (1 - γ)) = 0 := by
    rw [hs2]; ring
  have hexp : (1 - (2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ))) *
        (1 - q * (1 - γ) +
          ((2 * (q * Real.sqrt (1 - γ)) + q * (1 - γ)) - q * (1 - γ)))
      = (q * γ) ^ 2 + (1 + q) * (1 - (3 - 2 * γ) * q) := by
    rw [hcorr] at hid
    rw [h32] at hid
    linarith [hid]
  constructor
  · intro h
    have hge : (0 : ℝ) ≤ (1 + q) * (1 - (3 - 2 * γ) * q) := by
      linarith [hexp, h]
    have h1 : (0 : ℝ) ≤ 1 - (3 - 2 * γ) * q := by
      by_contra hc
      have hc' : 1 - (3 - 2 * γ) * q < 0 := lt_of_not_ge hc
      have hneg : (1 + q) * (1 - (3 - 2 * γ) * q) < 0 :=
        mul_neg_of_pos_of_neg hpos1 hc'
      linarith
    rw [le_div_iff₀ hpos2]
    linarith [h1]
  · intro h
    rw [le_div_iff₀ hpos2] at h
    have hge : (0 : ℝ) ≤ (1 + q) * (1 - (3 - 2 * γ) * q) :=
      mul_nonneg (by linarith) (by linarith [h])
    linarith [hexp, hge]

/-- Table 1, row 4: amplitude damping followed by depolarising
(`(1 - p)` times the amplitude-damping ellipsoid) is
entanglement-breaking iff `p ≥ 2 (1 - γ) / (3 - 2 γ)`. Via the axial
case of Corollary 11 with `k = 2` and the factorisation above. -/
theorem eb_ad_depolarising (γ p : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : Fin 4 → ℝ)
    (hSVD : LorentzSVD 3
      (WE 3 (Function.update (0 : Fin 3 → ℝ) 2 ((1 - p) * γ))
        (Matrix.diagonal ![(1 - p) * Real.sqrt (1 - γ),
          (1 - p) * Real.sqrt (1 - γ), (1 - p) * (1 - γ)])) σ)
    (hThm : EllipsoidNested 3
      (Function.update (0 : Fin 3 → ℝ) 2 ((1 - p) * γ))
        (Matrix.diagonal ![(1 - p) * Real.sqrt (1 - γ),
          (1 - p) * Real.sqrt (1 - γ), (1 - p) * (1 - γ)]) ↔
        lorentzCriterion 3 σ) :
    EntanglementBreaking (Function.update (0 : Fin 3 → ℝ) 2 ((1 - p) * γ))
      (Matrix.diagonal ![(1 - p) * Real.sqrt (1 - γ),
        (1 - p) * Real.sqrt (1 - γ), (1 - p) * (1 - γ)]) ↔
        2 * (1 - γ) / (3 - 2 * γ) ≤ p := by
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hq1 : (1 : ℝ) - p ≤ 1 := by linarith
  have hpos2 : (0 : ℝ) < 3 - 2 * γ := by linarith
  have ha : ∀ i : Fin 3,
      0 ≤ ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
        (1 - p) * (1 - γ)] i := by
    intro i
    fin_cases i
    · exact mul_nonneg hq0 (Real.sqrt_nonneg _)
    · exact mul_nonneg hq0 (Real.sqrt_nonneg _)
    · exact mul_nonneg hq0 (sub_nonneg.mpr hγ1)
  unfold EntanglementBreaking
  have hax := axial_iff 3
    ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
      (1 - p) * (1 - γ)] ha 2 ((1 - p) * γ) (mul_nonneg hq0 hγ0)
    σ hSVD hThm
  rw [hax]
  have hsum_a : ∑ i : Fin 3,
        ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
          (1 - p) * (1 - γ)] i
      = 2 * ((1 - p) * Real.sqrt (1 - γ)) + (1 - p) * (1 - γ) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have ha2 : ![(1 - p) * Real.sqrt (1 - γ), (1 - p) * Real.sqrt (1 - γ),
        (1 - p) * (1 - γ)] (2 : Fin 3) = (1 - p) * (1 - γ) := by
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hsum_a, ha2]
  have halg := ad_dep_axial_algebra γ (1 - p) hγ0 hγ1 hq0 hq1
  have hfin : ((1 : ℝ) - p ≤ 1 / (3 - 2 * γ)) ↔
      2 * (1 - γ) / (3 - 2 * γ) ≤ p := by
    rw [le_div_iff₀ hpos2, div_le_iff₀ hpos2]
    constructor <;> intro h <;> linarith
  exact halg.trans hfin

end GraceDanielsson
