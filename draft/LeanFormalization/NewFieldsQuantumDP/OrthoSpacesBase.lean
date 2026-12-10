import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic

/-
  Ortho-spaces: base theory (BACKLOG rank 108).

  Source: `new-fields/analysis-ortho-spaces.md`.
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): Mathlib inner-product /
  Hilbert-space machinery (orthonormal bases, `InnerProductSpace`,
  `EuclideanSpace`) for Propositions 3.1/3.3 and Theorem 3.2, plus the
  finite-model enumerations (Bron-Kerbosch maximal cliques) for the
  independence countermodels. The structure-level lemmas below
  (no-splitting, (O5) redundancy, dimension well-definedness,
  ortho-linear determination by frame values) are proved from the
  axioms alone and need no Mathlib machinery.

  Axioms as stated in the source note, with (O2) replaced by the
  pairwise version (O2*) (Prop. 1.1: (O2) is false in Hilbert space)
  and (O5) proved redundant (Prop. 1.2). (O0) is the scalar-action
  law the sketch omitted. (D) is the domain convention: `x + y` is
  defined iff `x ⊥ y`; here `add` is a total function whose values
  are only constrained on `⊥`-pairs.
-/

namespace OrthoSpacesBase

/-- The ortho-space axioms (O0), (O1), (O2*), (O3), (O4), with (D).
(O5) is redundant (see `o5_redundant` below) and (O6)-(O8) are stated
as separate predicates, since each is independent. -/
structure OrthoSpace (F : Type*) [Field F] where
  V : Type*
  zero : V
  perp : V → V → Prop
  add : V → V → V
  smul : F → V → V
  smul_one : ∀ x : V, smul 1 x = x
  smul_mul : ∀ (a b : F) (x : V), smul (a * b) x = smul a (smul b x)
  smul_zero : ∀ x : V, smul 0 x = zero
  smul_zero' : ∀ a : F, smul a zero = zero
  perp_symm : ∀ x y : V, perp x y → perp y x
  perp_zero : ∀ x : V, perp x zero
  perp_irrefl : ∀ x : V, perp x x → x = zero
  add_comm : ∀ x y : V, perp x y → add x y = add y x
  add_zero : ∀ x : V, add x zero = x
  add_assoc : ∀ x y z : V, perp x y → perp y z → perp x z →
    perp (add x y) z ∧ perp x (add y z) ∧ add (add x y) z = add x (add y z)
  smul_perp : ∀ (a b : F) (x y : V), perp x y → perp (smul a x) (smul b y)
  smul_add : ∀ (a : F) (x y : V), perp x y → smul a (add x y) = add (smul a x) (smul a y)

/-- A frame is a maximal pairwise-compatible set (source note §1.2,
(O6); every frame contains `0`, see `zero_mem_frame`). -/
def IsFrame {F : Type*} [Field F] (O : OrthoSpace F) (S : Set O.V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → O.perp x y) ∧
  (∀ T : Set O.V, S ⊆ T → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y) → T = S)

/-- A compatible sum of a finite list: each partial sum must be
compatible with the next summand (source note Lemma 2.1). -/
inductive IsSumOf {F : Type*} [Field F] (O : OrthoSpace F) : List O.V → O.V → Prop
  | nil : IsSumOf O [] O.zero
  | cons {x : O.V} {xs : List O.V} {w : O.V} :
      O.perp x w → IsSumOf O xs w → IsSumOf O (x :: xs) (O.add x w)

/-- `lam` is a frame expansion of `v` over the frame `S`: `v` is the
compatible sum of the finitely many non-zero terms `lam f • f`. -/
def IsFrameExpansion {F : Type*} [Field F] (O : OrthoSpace F) (S : Set O.V)
    (v : O.V) (lam : O.V → F) : Prop :=
  ∃ supp : List O.V, (∀ f ∈ supp, f ∈ S ∧ f ≠ O.zero) ∧
    (∀ f, f ∉ supp → lam f = 0) ∧
    IsSumOf O (supp.map fun f => O.smul (lam f) f) v

/-- (O6): all frames have the same cardinality. -/
def SatisfiesO6 {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ S T : Set O.V, IsFrame O S → IsFrame O T → Nat.card S = Nat.card T

/-- (O7): every vector is a compatible sum of scalar multiples of
frame elements, for every frame. -/
def SatisfiesO7 {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (S : Set O.V), IsFrame O S → ∀ v : O.V,
    ∃ lam : O.V → F, IsFrameExpansion O S v lam

/-- (O8): the scalars in an (O7) expansion are unique for each frame. -/
def SatisfiesO8 {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (S : Set O.V), IsFrame O S → ∀ (v : O.V) (lam mu : O.V → F),
    IsFrameExpansion O S v lam → IsFrameExpansion O S v mu →
    ∀ f ∈ S, f ≠ O.zero → lam f = mu f

/-- Lemma 2.3 of the source note: every frame contains `0`. -/
theorem zero_mem_frame {F : Type*} [Field F] (O : OrthoSpace F) {S : Set O.V}
    (hS : IsFrame O S) : O.zero ∈ S := by
  by_contra h0
  have hpair : ∀ x ∈ S ∪ {O.zero}, ∀ y ∈ S ∪ {O.zero}, x ≠ y → O.perp x y := by
    intro x hx y hy hxy
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hS.1 x hx y hy hxy
    · exact O.perp_zero x
    · exact O.perp_symm _ _ (O.perp_zero y)
    · exact absurd rfl hxy
  have hEq := hS.2 (S ∪ {O.zero}) Set.subset_union_left hpair
  have hmem : O.zero ∈ S ∪ {O.zero} := Set.mem_union_right S (Set.mem_singleton _)
  rw [hEq] at hmem
  exact h0 hmem

/-- Theorem 1 of the source note: dimension is well-defined.
`dim V = |ℱ| - 1` for any frame `ℱ` (Remark 2.4: the `-1` makes it
agree with Hilbert dimension). -/
noncomputable def orthoDim {F : Type*} [Field F] (O : OrthoSpace F)
    (hEx : ∃ S : Set O.V, IsFrame O S) : ℕ :=
  Nat.card (Classical.choose hEx : Set O.V) - 1

theorem frame_card_eq_dim {F : Type*} [Field F] (O : OrthoSpace F)
    (h6 : SatisfiesO6 O) (hEx : ∃ S : Set O.V, IsFrame O S)
    {S : Set O.V} (hS : IsFrame O S) (hfin : S.Finite) :
    Nat.card S = orthoDim O hEx + 1 := by
  -- (Step 2 repair: the `hfin` hypothesis is load-bearing. As stated
  -- in step 1 (no finiteness), the theorem is FALSE: an infinite frame
  -- has `Nat.card S = 0` while `orthoDim O hEx + 1 = 1`. The step-1
  -- proof also used `Nat.card_pos.mpr`, but `Nat.card_pos` is not an
  -- iff in Mathlib v4.36.0 — it needs `Nonempty` and `Finite` instances.)
  have h0 : O.zero ∈ S := zero_mem_frame O hS
  have : Nonempty S := ⟨⟨O.zero, h0⟩⟩
  have : Finite S := hfin
  have hpos : 0 < Nat.card S := Nat.card_pos
  have h := h6 S (Classical.choose hEx : Set O.V) hS (Classical.choose_spec hEx)
  unfold orthoDim
  rw [h]
  omega

/-- Theorem 2 of the source note: under (O7) and (O8), every vector
has exactly one frame expansion over every frame. -/
theorem unique_frame_decomposition {F : Type*} [Field F] (O : OrthoSpace F)
    (h7 : SatisfiesO7 O) (h8 : SatisfiesO8 O)
    (S : Set O.V) (hS : IsFrame O S) (v : O.V) :
    ∃ lam : O.V → F, IsFrameExpansion O S v lam ∧
      ∀ mu : O.V → F, IsFrameExpansion O S v mu →
        ∀ f ∈ S, f ≠ O.zero → lam f = mu f := by
  obtain ⟨lam, hlam⟩ := h7 S hS v
  exact ⟨lam, hlam, fun mu hmu f hf hf0 => h8 S hS v lam mu hlam hmu f hf hf0⟩

/-- Lemma 2.2 of the source note (no-splitting lemma):
`λx ⊥ μx` iff `x = 0` or `λ = 0` or `μ = 0`. -/
theorem no_splitting {F : Type*} [Field F] (O : OrthoSpace F)
    {a b : F} {x : O.V} (h : O.perp (O.smul a x) (O.smul b x)) :
    x = O.zero ∨ a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inr (Or.inl ha)
  · by_cases hb : b = 0
    · exact Or.inr (Or.inr hb)
    · left
      have h' := O.smul_perp a⁻¹ b⁻¹ (O.smul a x) (O.smul b x) h
      rw [← O.smul_mul, ← O.smul_mul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
        O.smul_one] at h'
      exact O.perp_irrefl x h'

/-- Proposition 1.2 of the source note: (O5) is redundant — it follows
from (O0)+(O1)+(O3)+(O4)+(D), via the no-splitting lemma. -/
theorem o5_redundant {F : Type*} [Field F] (O : OrthoSpace F)
    {a b : F} {x : O.V} (h : O.perp (O.smul a x) (O.smul b x)) :
    O.smul (a + b) x = O.add (O.smul a x) (O.smul b x) := by
  rcases no_splitting O h with rfl | rfl | rfl
  · rw [O.smul_zero', O.smul_zero', O.smul_zero', O.add_zero]
  · rw [zero_add, O.smul_zero,
      O.add_comm O.zero (O.smul b x) (O.perp_symm _ _ (O.perp_zero _)), O.add_zero]
  · rw [add_zero, O.smul_zero, O.add_zero]

/-- Proposition 1.1 of the source note: (O2) is false in Hilbert
space. In `ℝ²`, `x = e₁`, `y = e₂`, `z = e₁ - e₂`: `x ⊥ y` and
`(x + y) ⊥ z`, but `x` is not orthogonal to `y + z = e₁`. -/
theorem o2_fails_in_hilbert :
    ∃ x y z : EuclideanSpace ℝ (Fin 2),
      inner ℝ x y = 0 ∧ inner ℝ (x + y) z = 0 ∧ inner ℝ x (y + z) ≠ 0 := by
  -- (Step 2, proved with x = e₁, y = e₂, z = e₁ - e₂.)
  have h12 : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.single, PiLp.inner_apply]
  have h21 : inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.single, PiLp.inner_apply]
  have h11 : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    simp [EuclideanSpace.single]
  have h22 : inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
    simp [EuclideanSpace.single]
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1, h12, ?_, ?_⟩
  · rw [inner_add_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]
    norm_num
  · have heq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by abel
    rw [heq, h11]
    norm_num

/-- Proposition 3.1 of the source note: Hilbert space satisfies
(O0), (O1), (O2*), (O3), (O4) (and (O5), by `o5_redundant`). -/
noncomputable def hilbertOrthoSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : OrthoSpace ℂ where
  V := H
  zero := 0
  perp := fun x y => inner ℂ x y = 0
  add := fun x y => x + y
  smul := fun c x => c • x
  smul_one := by intro x; simp
  smul_mul := by intro a b x; simp [mul_smul]
  smul_zero := by intro x; simp
  smul_zero' := by intro a; simp
  perp_symm := by
    intro x y h
    rw [← inner_conj_symm, h]
    simp
  perp_zero := by
    intro x
    exact inner_zero_right x
  perp_irrefl := by
    intro x h
    exact inner_self_eq_zero.mp h
  add_comm := by
    intro x y _
    exact add_comm x y
  add_zero := by
    intro x
    exact add_zero x
  add_assoc := by
    intro x y z hxy hyz hxz
    refine ⟨?_, ?_, add_assoc x y z⟩
    · rw [inner_add_left, hxz, hyz]; simp
    · rw [inner_add_right, hxy, hxz]; simp
  smul_perp := by
    intro a b x y h
    rw [inner_smul_left, inner_smul_right, h]
    simp
  smul_add := by
    intro a x y _
    exact smul_add a x y

/-- Theorem 3.2 of the source note, CORRECTED: the frames of a Hilbert space
are exactly `{0} ∪ E'` where `E'` is obtained from a maximal orthonormal set
`E` by replacing each `e ∈ E` by ONE non-zero scalar multiple (chosen by a
function `c : E → ℂ`); hence (O6) holds and `dim H` is the Hilbert dimension.
As stated in step 1 (taking ALL non-zero multiples of each `e`), the theorem
is FALSE — see `hilbert_frames_false` below. -/
theorem hilbert_frames {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set H) :
    IsFrame (hilbertOrthoSpace (H := H)) S ↔
      ∃ E : Set H, (∀ e ∈ E, ‖e‖ = 1) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0) ∧
        (∀ u : H, (∀ e ∈ E, inner ℂ u e = 0) → u = 0) ∧
        ∃ c : E → ℂ, (∀ e, c e ≠ 0) ∧
          S = {0} ∪ (fun e : E => (c e) • (e : H)) '' Set.univ := by
  constructor
  · -- (⇒) Every frame has the stated form.
    intro hS
    -- Uniqueness of the frame element with a given normalization.
    have huniq : ∀ w₁ w₂ : H, w₁ ∈ S → w₁ ≠ 0 → w₂ ∈ S → w₂ ≠ 0 →
        ((‖w₁‖⁻¹ : ℝ) : ℂ) • w₁ = ((‖w₂‖⁻¹ : ℝ) : ℂ) • w₂ → w₁ = w₂ := by
      intro w₁ w₂ hw₁ h01 hw₂ h02 hnorm
      by_contra hne
      have hperp : inner ℂ w₁ w₂ = 0 := hS.1 w₁ hw₁ w₂ hw₂ hne
      have h2 : inner ℂ (((‖w₁‖⁻¹ : ℝ) : ℂ) • w₁) w₂
          = inner ℂ (((‖w₂‖⁻¹ : ℝ) : ℂ) • w₂) w₂ := by rw [hnorm]
      rw [inner_smul_left, inner_smul_left, hperp, mul_zero,
        inner_self_eq_norm_sq_to_K] at h2
      have hR : (starRingEnd ℂ) ((‖w₂‖⁻¹ : ℝ) : ℂ) * ((‖w₂‖ : ℂ) ^ 2) ≠ 0 := by
        apply mul_ne_zero
        · rw [starRingEnd_apply]
          exact star_ne_zero.mpr
            (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h02)))
        · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h02))
      exact hR h2.symm
    refine ⟨(fun v : H => ((‖v‖⁻¹ : ℝ) : ℂ) • v) '' {v ∈ S | v ≠ 0}, ?_, ?_, ?_, ?_⟩
    · -- The normalized elements have norm 1.
      intro e he
      obtain ⟨v, hv, hve⟩ := (Set.mem_image _ _ _).mp he
      obtain ⟨hvS, hv0⟩ := hv
      rw [← hve]
      show ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    · -- The normalized elements are pairwise orthogonal.
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨v₁, hv₁, hve₁⟩ := (Set.mem_image _ _ _).mp he₁
      obtain ⟨v₂, hv₂, hve₂⟩ := (Set.mem_image _ _ _).mp he₂
      obtain ⟨hvS₁, hv01⟩ := hv₁
      obtain ⟨hvS₂, hv02⟩ := hv₂
      have hv₁₂ : v₁ ≠ v₂ := fun h => hne (by rw [← hve₁, ← hve₂, h])
      have h12 : inner ℂ v₁ v₂ = 0 := hS.1 v₁ hvS₁ v₂ hvS₂ hv₁₂
      rw [← hve₁, ← hve₂]
      show inner ℂ (((‖v₁‖⁻¹ : ℝ) : ℂ) • v₁) (((‖v₂‖⁻¹ : ℝ) : ℂ) • v₂) = 0
      rw [inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero]
    · -- Maximality: a vector orthogonal to all normalized elements is 0.
      intro u hu
      have huS : ∀ v ∈ S, inner ℂ u v = 0 := by
        intro v hv
        by_cases hv0 : v = 0
        · rw [hv0]
          exact inner_zero_right _
        · have hmem : ((‖v‖⁻¹ : ℝ) : ℂ) • v
            ∈ (fun w : H => ((‖w‖⁻¹ : ℝ) : ℂ) • w) '' {w ∈ S | w ≠ 0} :=
            (Set.mem_image _ _ _).mpr ⟨v, ⟨hv, hv0⟩, rfl⟩
          have h0 := hu _ hmem
          rw [inner_smul_right] at h0
          exact (mul_eq_zero.mp h0).resolve_left
            (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv0)))
      by_contra hu0
      have huNS : u ∉ S := by
        intro huS''
        exact hu0 (inner_self_eq_zero.mp (huS u huS''))
      have hpair : ∀ x ∈ S ∪ {u}, ∀ y ∈ S ∪ {u}, x ≠ y →
          (hilbertOrthoSpace (H := H)).perp x y := by
        intro x hx y hy hxy
        rcases (Set.mem_union _ _ _).mp hx with hxS | hxU <;>
          rcases (Set.mem_union _ _ _).mp hy with hyS | hyU
        · exact hS.1 x hxS y hyS hxy
        · have hyu : y = u := Set.mem_singleton_iff.mp hyU
          rw [hyu]
          have hxu : inner ℂ x u = 0 := by
            have h := huS x hxS
            rw [← inner_conj_symm, starRingEnd_apply] at h
            exact star_eq_zero.mp h
          exact hxu
        · have hxu : x = u := Set.mem_singleton_iff.mp hxU
          rw [hxu]
          exact huS y hyS
        · have hxu : x = u := Set.mem_singleton_iff.mp hxU
          have hyu : y = u := Set.mem_singleton_iff.mp hyU
          exact absurd (hxu.trans hyu.symm) hxy
      have hEq := hS.2 (S ∪ {u}) Set.subset_union_left hpair
      have hmemU : u ∈ S ∪ {u} := Set.mem_union_right S (Set.mem_singleton u)
      exact huNS (hEq ▸ hmemU)
    · -- The choice function and the description of `S`.
      have hex : ∀ e : (fun v : H => ((‖v‖⁻¹ : ℝ) : ℂ) • v) '' {v ∈ S | v ≠ 0},
          ∃ w : H, w ∈ S ∧ w ≠ 0 ∧ ((‖w‖⁻¹ : ℝ) : ℂ) • w = (e : H) := by
        intro e
        obtain ⟨v, hv, hve⟩ := (Set.mem_image _ _ _).mp e.2
        exact ⟨v, hv.1, hv.2, hve⟩
      choose w hwS hw0 hwe using hex
      refine ⟨fun e => (‖w e‖ : ℂ), fun e => ?_, ?_⟩
      · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw0 e))
      · apply Set.Subset.antisymm
        · intro v hv
          by_cases hv0 : v = 0
          · rw [hv0]
            exact Set.mem_union_left _ (Set.mem_singleton 0)
          · apply Set.mem_union_right
            have hmemE : ((‖v‖⁻¹ : ℝ) : ℂ) • v
                ∈ (fun w : H => ((‖w‖⁻¹ : ℝ) : ℂ) • w) '' {w ∈ S | w ≠ 0} :=
              (Set.mem_image _ _ _).mpr ⟨v, ⟨hv, hv0⟩, rfl⟩
            have hwev : w ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, hmemE⟩ = v :=
              huniq _ v (hwS _) (hw0 _) hv hv0 (hwe _)
            refine (Set.mem_image _ _ _).mpr
              ⟨⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, hmemE⟩, Set.mem_univ _, ?_⟩
            show (‖w ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, hmemE⟩‖ : ℂ) •
                (((‖v‖⁻¹ : ℝ) : ℂ) • v) = v
            rw [hwev, smul_smul,
              show (‖v‖ : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) = 1 by
                rw [← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0),
                  Complex.ofReal_one],
              one_smul]
        · intro v hv
          rcases (Set.mem_union _ _ _).mp hv with hv0 | hvI
          · have hv0' : v = 0 := Set.mem_singleton_iff.mp hv0
            rw [hv0']
            exact zero_mem_frame _ hS
          · obtain ⟨e, -, he⟩ := (Set.mem_image _ _ _).mp hvI
            rw [← he]
            show (‖w e‖ : ℂ) • (e : H) ∈ S
            rw [← hwe e]
            have hwe' : (‖w e‖ : ℂ) • (((‖w e‖⁻¹ : ℝ) : ℂ) • w e) = w e := by
              rw [smul_smul,
                show (‖w e‖ : ℂ) * ((‖w e‖⁻¹ : ℝ) : ℂ) = 1 by
                  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hw0 e)),
                    Complex.ofReal_one],
                one_smul]
            rw [hwe']
            exact hwS e
  · -- (⇐) A set of the stated form is a frame.
    rintro ⟨E, hnorm, horth, hmax, c, hc, hS⟩
    constructor
    · intro x hx y hy hxy
      rw [hS] at hx hy
      rcases (Set.mem_union _ _ _).mp hx with hx0 | ⟨e₁, -, hx1⟩ <;>
        rcases (Set.mem_union _ _ _).mp hy with hy0 | ⟨e₂, -, hy1⟩
      · exact absurd ((Set.mem_singleton_iff.mp hx0).trans
          (Set.mem_singleton_iff.mp hy0).symm) hxy
      · rw [Set.mem_singleton_iff.mp hx0]
        exact inner_zero_left _
      · rw [Set.mem_singleton_iff.mp hy0]
        exact inner_zero_right _
      · rw [← hx1, ← hy1]
        show inner ℂ ((c e₁) • (e₁ : H)) ((c e₂) • (e₂ : H)) = 0
        by_cases he : e₁ = e₂
        · rw [he] at hx1
          exact absurd (hx1.symm.trans hy1) hxy
        · rw [inner_smul_left, inner_smul_right,
            horth _ e₁.2 _ e₂.2 (fun h => he (Subtype.ext h)), mul_zero, mul_zero]
    · intro T hST hpair
      apply Set.Subset.antisymm _ hST
      intro v hv
      by_cases hv0 : v = 0
      · rw [hS, hv0]
        exact Set.mem_union_left _ (Set.mem_singleton 0)
      · by_cases hex : ∃ e : E, v = (c e) • (e : H)
        · obtain ⟨e, he⟩ := hex
          rw [hS]
          apply Set.mem_union_right
          exact ⟨e, Set.mem_univ e, he.symm⟩
        · push_neg at hex
          have hperp : ∀ e ∈ E, inner ℂ v e = 0 := by
            intro e he
            have hmem : (c ⟨e, he⟩) • e ∈ S := by
              rw [hS]
              apply Set.mem_union_right
              exact ⟨⟨e, he⟩, Set.mem_univ _, rfl⟩
            have hp := hpair v hv _ (hST hmem) (hex ⟨e, he⟩)
            have h2 : inner ℂ v ((c ⟨e, he⟩) • e) = 0 := hp
            rw [inner_smul_right] at h2
            exact (mul_eq_zero.mp h2).resolve_left (hc ⟨e, he⟩)
          exact absurd (hmax v hperp) hv0

/-- `hilbert_frames` as stated is FALSE. In `H = ℂ`, `S = {0, 1}` is a frame
(maximal pairwise-orthogonal set), but the right-hand side would force
`S = ℂ`: any maximal orthonormal set `E` is nonempty, and then every nonzero
`v` is a nonzero scalar multiple of an element of `E`. The source note's
"replacing each `e ∈ E` by a non-zero scalar multiple" means choosing ONE
multiple per `e`, not taking ALL of them; see the restated `hilbert_frames`
above. -/
theorem hilbert_frames_false :
    ∃ S : Set ℂ, IsFrame (hilbertOrthoSpace (H := ℂ)) S ∧
      ¬ ∃ E : Set ℂ, (∀ e ∈ E, ‖e‖ = 1) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0) ∧
        (∀ u : ℂ, (∀ e ∈ E, inner ℂ u e = 0) → u = 0) ∧
        S = {0} ∪ {v | ∃ e ∈ E, ∃ c : ℂ, c ≠ 0 ∧ v = c • e} := by
  refine ⟨{0, 1}, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with h0 | h1
    · rcases Set.mem_insert_iff.mp hy with h0' | h1'
      · exact absurd (h0.trans h0'.symm) hxy
      · rw [h0, Set.mem_singleton_iff.mp h1']
        exact inner_zero_left _
    · rcases Set.mem_insert_iff.mp hy with h0' | h1'
      · rw [Set.mem_singleton_iff.mp h1, h0']
        exact inner_zero_right _
      · exact absurd ((Set.mem_singleton_iff.mp h1).trans
          (Set.mem_singleton_iff.mp h1').symm) hxy
  · intro T hST hpair
    apply Set.Subset.antisymm _ hST
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]; exact Set.mem_insert 0 _
    · by_cases h1 : v = 1
      · rw [h1]; exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
      · have hv1 : inner ℂ v 1 = 0 :=
          hpair v hv (1 : ℂ) (hST (Set.mem_insert_of_mem (0 : ℂ) (Set.mem_singleton (1 : ℂ)))) h1
        rw [RCLike.inner_apply, one_mul, starRingEnd_apply, star_eq_zero] at hv1
        exact absurd hv1 h0
  · rintro ⟨E, hnorm, _horth, hmax, hS⟩
    have hne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h10 := hmax 1 (by simp [h])
      norm_num at h10
    obtain ⟨e₀, he₀⟩ := hne
    have he₀0 : e₀ ≠ 0 := by
      intro h
      have hnorm0 := hnorm e₀ he₀
      rw [h, norm_zero] at hnorm0
      exact absurd hnorm0 (by norm_num)
    have h2 : (2 : ℂ) ∈ {0} ∪ {v | ∃ e ∈ E, ∃ c : ℂ, c ≠ 0 ∧ v = c • e} := by
      apply Set.mem_union_right
      exact ⟨e₀, he₀, 2 / e₀, div_ne_zero (by norm_num) he₀0,
        by rw [smul_eq_mul, div_mul_cancel₀ _ he₀0]⟩
    rw [← hS] at h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with h | h <;> norm_num at h

/-- Inversion principle for `IsSumOf` (proved via the recursor directly:
the `cases`/`induction` tactics fail here because the indices of `IsSumOf`
live in `hilbertOrthoSpace.V`, definitionally but not syntactically `H`). -/
theorem isSumOf_inv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {l : List H} {v : H} (h : IsSumOf (hilbertOrthoSpace (H := H)) l v) :
    (l = [] ∧ v = 0) ∨
      ∃ x xs w, l = x :: xs ∧ v = x + w ∧
        (hilbertOrthoSpace (H := H)).perp x w ∧
        IsSumOf (hilbertOrthoSpace (H := H)) xs w := by
  exact IsSumOf.rec (motive := fun l v _ =>
      (l = [] ∧ v = (hilbertOrthoSpace (H := H)).zero) ∨
        ∃ x xs w, l = x :: xs ∧ v = (hilbertOrthoSpace (H := H)).add x w ∧
          (hilbertOrthoSpace (H := H)).perp x w ∧
          IsSumOf (hilbertOrthoSpace (H := H)) xs w)
    (Or.inl ⟨rfl, rfl⟩)
    (fun hperp hsum _ => Or.inr ⟨_, _, _, rfl, rfl, hperp, hsum⟩) h

/-- The inner product of a compatible sum is the sum of the inner
products of the summands. -/
theorem isSumOf_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {l : List H} {v : H} (h : IsSumOf (hilbertOrthoSpace (H := H)) l v) (y : H) :
    inner ℂ v y = (l.map fun x => inner ℂ x y).sum := by
  induction l generalizing v with
  | nil =>
    rcases isSumOf_inv h with ⟨hl, hv⟩ | ⟨x, xs, w, hl, hv, hperp, hsum⟩
    · subst hv
      show inner ℂ (0 : H) y = 0
      exact inner_zero_left _
    · have hl2 : ([] : List H) = x :: xs := hl
      exact absurd hl2.symm (List.cons_ne_nil _ _)
  | cons x xs ih =>
    rcases isSumOf_inv h with ⟨hl, hv⟩ | ⟨x', xs', w, hl, hv, hperp, hsum⟩
    · have hl2 : (x :: xs) = ([] : List H) := hl
      exact absurd hl2 (List.cons_ne_nil _ _)
    · have hl2 : x :: xs = x' :: xs' := hl
      injection hl2 with hx hxs
      subst hx
      subst hxs
      subst hv
      rw [inner_add_left, ih hsum, List.map_cons, List.sum_cons]

/-- The inner product of a frame expansion with a frame element: it is
`(starRingEnd ℂ) (lam f₀) * ‖f₀‖²`, unless `lam f₀ = 0` (in which case the
inner product is also `0`). The point is that a frame element can occur
twice in the support only with coefficient `0` (the compatibility condition
in `IsSumOf` forces this, via the inner product with the partial sum). -/
theorem frame_expansion_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Set H}
    (hS : IsFrame (hilbertOrthoSpace (H := H)) S)
    {lam : H → ℂ} {f₀ : H} (hf₀ : f₀ ∈ S) (hf₀0 : f₀ ≠ 0) :
    ∀ (supp : List H), (∀ f ∈ supp, f ∈ S) → (f₀ ∉ supp → lam f₀ = 0) →
      ∀ {v : H}, IsSumOf (hilbertOrthoSpace (H := H))
        (supp.map fun f => (lam f) • f) v →
      inner ℂ v f₀ = (starRingEnd ℂ) (lam f₀) * ‖f₀‖ ^ 2 ∨
        (lam f₀ = 0 ∧ inner ℂ v f₀ = 0) := by
  intro supp
  induction supp with
  | nil =>
    intro _ hlam v hsum
    rcases isSumOf_inv hsum with ⟨hl, hv⟩ | ⟨x, xs, w, hl, hv, hperp, hsum'⟩
    · subst hv
      right
      refine ⟨hlam (by simp), ?_⟩
      show inner ℂ (0 : H) f₀ = 0
      exact inner_zero_left _
    · have hl2 : ([] : List H) = x :: xs := hl
      exact absurd hl2.symm (List.cons_ne_nil _ _)
  | cons f rest ih =>
    intro hSmem hlam v hsum
    rcases isSumOf_inv hsum with ⟨hl, hv⟩ | ⟨x, xs, w, hl, hv, hperp, hsumt⟩
    · have hl2 : (lam f) • f :: rest.map (fun f => (lam f) • f) = ([] : List H) := hl
      exact absurd hl2 (List.cons_ne_nil _ _)
    · have hl2 : (lam f) • f :: rest.map (fun f => (lam f) • f) = x :: xs := hl
      injection hl2 with hx hxs
      subst hx
      subst hxs
      subst hv
      -- `v = (lam f • f) + w`, with `(lam f • f) ⊥ w` and `w` the sum over `rest`.
      show inner ℂ ((lam f) • f + (w : H)) f₀ =
          (starRingEnd ℂ) (lam f₀) * ‖f₀‖ ^ 2 ∨
        (lam f₀ = 0 ∧ inner ℂ ((lam f) • f + (w : H)) f₀ = 0)
      rw [inner_add_left, inner_smul_left]
      by_cases hfe : f = f₀
      · -- The head term is the `f₀`-term.
        subst f
        rw [inner_self_eq_norm_sq_to_K]
        by_cases hf0rest : f₀ ∈ rest
        · -- `f₀` occurs in the tail too: apply the induction hypothesis to the tail.
          have hIw := ih (fun f' hf' => hSmem f' (List.mem_cons_of_mem _ hf'))
            (fun h => absurd hf0rest h) hsumt
          rcases hIw with hIw | ⟨hlam0, hw0⟩
          · -- `inner ℂ w f₀ = X`: the compatibility condition forces `lam f₀ = 0`.
            have hp0 : inner ℂ ((lam f₀) • f₀) w = 0 := hperp
            rw [inner_smul_left, ← inner_conj_symm, hIw, map_mul,
              starRingEnd_self_apply, map_pow, Complex.conj_ofReal] at hp0
            have hne2 : ((‖f₀‖ : ℂ) ^ 2) ≠ 0 :=
              pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf₀0))
            have hlam0 : lam f₀ = 0 := by
              rcases mul_eq_zero.mp hp0 with h | h
              · rw [starRingEnd_apply] at h
                exact star_eq_zero.mp h
              · rcases mul_eq_zero.mp h with h' | h'
                · exact h'
                · exact absurd h' hne2
            right
            refine ⟨hlam0, ?_⟩
            rw [hIw, hlam0]
            simp
          · right
            refine ⟨hlam0, ?_⟩
            rw [hlam0, hw0]
            simp
        · -- `f₀` does not occur in the tail: the tail contributes `0`.
          have hw0 : inner ℂ w f₀ = 0 := by
            rw [isSumOf_inner hsumt, List.map_map]
            apply List.sum_eq_zero
            intro x hx
            obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hx
            show inner ℂ (lam f' • f') f₀ = 0
            rw [inner_smul_left,
              hS.1 f' (hSmem f' (List.mem_cons_of_mem _ hf')) f₀ hf₀
                (fun h => hf0rest (h ▸ hf'))]
            exact mul_zero _
          left
          simp [hw0]
      · -- The head term is orthogonal to `f₀`; apply the induction hypothesis.
        have hff : inner ℂ f f₀ = 0 :=
          hS.1 f (hSmem f List.mem_cons_self) f₀ hf₀ hfe
        rw [hff, mul_zero, zero_add]
        exact ih (fun f' hf' => hSmem f' (List.mem_cons_of_mem _ hf'))
          (fun h => hlam (fun hmem => by
            rcases List.mem_cons.mp hmem with h' | h'
            · exact hfe h'.symm
            · exact h h')) hsumt

/-- (O8) holds for Hilbert spaces: the coefficients of a frame expansion
are unique. -/
theorem hilbert_o8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    SatisfiesO8 (hilbertOrthoSpace (H := H)) := by
  intro S hS v lam mu hlam hmu f hf hf0
  obtain ⟨suppL, hSuppL, hlam0, hsumL⟩ := hlam
  obtain ⟨suppM, hSuppM, hmu0, hsumM⟩ := hmu
  -- `f` is `O.V`-typed in this context, so its norm and inner products
  -- cannot be written directly; replace it by an `H`-typed copy.
  obtain ⟨fH, hfH⟩ : ∃ g : H, g = f := ⟨f, rfl⟩
  rw [← hfH]
  have hfHS : fH ∈ S := hfH.symm ▸ hf
  have hfH0 : fH ≠ 0 := hfH.symm ▸ hf0
  have hneI : inner ℂ fH fH ≠ 0 := inner_self_ne_zero.mpr hfH0
  have hL := frame_expansion_inner hS hfHS hfH0 suppL
    (fun f' hf' => (hSuppL f' hf').1) (hlam0 fH) hsumL
  have hM := frame_expansion_inner hS hfHS hfH0 suppM
    (fun f' hf' => (hSuppM f' hf').1) (hmu0 fH) hsumM
  -- Turn the `‖fH‖²` factor into `inner ℂ fH fH` (the two coercions
  -- `RCLike.ofReal` and `Complex.ofReal` agree definitionally).
  have hN : (↑‖fH‖ : ℂ) ^ 2 = inner ℂ fH fH :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := fH)).symm
  rw [hN] at hL hM
  rcases hL with hL | ⟨hL0, hLi⟩
  · rcases hM with hM | ⟨hM0, hMi⟩
    · -- Both give the formula: cancel `inner ℂ fH fH` and take conjugates.
      have hEq : (starRingEnd ℂ) (lam fH) * inner ℂ fH fH
          = (starRingEnd ℂ) (mu fH) * inner ℂ fH fH := by rw [← hL, ← hM]
      have hconj := mul_right_cancel₀ hneI hEq
      exact (starRingEnd ℂ).injective hconj
    · -- `mu fH = 0`, so the formula for `lam` forces `lam fH = 0`.
      have hEq : (starRingEnd ℂ) (lam fH) * inner ℂ fH fH = 0 := by
        rw [← hL, hMi]
      rcases mul_eq_zero.mp hEq with h | h
      · rw [starRingEnd_apply] at h
        rw [star_eq_zero.mp h, hM0]
      · exact absurd h hneI
  · rcases hM with hM | ⟨hM0, hMi⟩
    · -- `lam fH = 0`, so the formula for `mu` forces `mu fH = 0`.
      have hEq : (starRingEnd ℂ) (mu fH) * inner ℂ fH fH = 0 := by
        rw [← hM, hLi]
      rcases mul_eq_zero.mp hEq with h | h
      · rw [starRingEnd_apply] at h
        rw [hL0, star_eq_zero.mp h]
      · exact absurd h hneI
    · rw [hL0, hM0]

/-- Inner product with a list sum, as a sum of inner products. -/
theorem inner_list_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) (l : List H) :
    inner ℂ x l.sum = (l.map fun y => inner ℂ x y).sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.sum_cons, inner_add_right, ih, List.map_cons, List.sum_cons]

/-- A pairwise-orthogonal list indexed by a nodup list is a compatible
sum of itself. -/
theorem isSumOf_map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (l : List ι) (f : ι → H) :
    l.Nodup → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → inner ℂ (f i) (f j) = 0) →
    IsSumOf (hilbertOrthoSpace (H := H)) (l.map f) ((l.map f).sum) := by
  induction l with
  | nil => intro _ _; exact IsSumOf.nil
  | cons x xs ih =>
    intro hnodup hpair
    rw [List.nodup_cons] at hnodup
    obtain ⟨hx, hxs⟩ := hnodup
    have hperp : (hilbertOrthoSpace (H := H)).perp (f x) ((xs.map f).sum) := by
      show inner ℂ (f x) ((xs.map f).sum) = 0
      rw [inner_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      show inner ℂ (f x) (f j) = 0
      exact hpair x List.mem_cons_self j (List.mem_cons_of_mem _ hj)
        (fun h => hx (h.symm ▸ hj))
    exact IsSumOf.cons hperp (ih hxs (fun i hi j hj hne =>
      hpair i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hne))

/-- (O7) holds in finite dimensions: the Fourier expansion gives a
finite frame expansion. -/
theorem hilbert_o7_fin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hfin : FiniteDimensional ℂ H) :
    SatisfiesO7 (hilbertOrthoSpace (H := H)) := by
  classical
  intro S hS v
  -- `S` is `O.V`-typed; replace it by a `Set H` copy.
  obtain ⟨SH, hSH⟩ : ∃ T : Set H, T = S := ⟨S, rfl⟩
  rw [← hSH] at hS ⊢
  obtain ⟨E, hnorm, horth, hmax, c, hc, hSeq⟩ := (hilbert_frames SH).mp hS
  -- The maximal orthonormal set, as an orthonormal family.
  have hon : Orthonormal ℂ (Subtype.val : ↥E → H) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hnorm i i.2]
      simp
    · rw [if_neg hij]
      exact horth _ i.2 _ j.2 (fun h => hij (Subtype.ext h))
  have hli : LinearIndependent ℂ (Subtype.val : ↥E → H) := hon.linearIndependent
  have hEfin : E.Finite := hli.setFinite
  letI : Fintype ↥E := hEfin.fintype
  -- The span of `E` has trivial orthogonal complement, by maximality.
  have hsp : (Submodule.span ℂ (Set.range (Subtype.val : ↥E → H)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    apply hmax
    intro e he
    have heS : (e : H) ∈ Submodule.span ℂ (Set.range (Subtype.val : ↥E → H)) :=
      Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
    have h1 : inner ℂ (e : H) x = 0 := hx _ heS
    rw [← inner_conj_symm, h1]
    exact map_zero _
  let b : OrthonormalBasis ↥E ℂ H := OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  have hb : ∀ i : ↥E, b i = (i : H) :=
    fun i => congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon hsp) i
  -- The Fourier expansion of `v`.
  have hfourier : ∑ e : ↥E, (b.repr v).ofLp e • (e : H) = v := by
    have h := b.sum_repr v
    simp only [hb] at h
    exact h
  -- The frame elements are injective in the index.
  have ginj : Function.Injective (fun e : ↥E => (c e) • (e : H)) := by
    intro e₁ e₂ h
    by_contra hne
    have hne12 : (e₁ : H) ≠ (e₂ : H) := fun hh => hne (Subtype.ext hh)
    have h12 : inner ℂ (e₁ : H) (e₂ : H) = 0 := horth _ e₁.2 _ e₂.2 hne12
    have h11 : inner ℂ (e₁ : H) (e₁ : H) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm _ e₁.2]
      simp
    have hA : inner ℂ (e₁ : H) ((c e₁) • (e₁ : H)) = c e₁ := by
      rw [inner_smul_right, h11, mul_one]
    have hB : inner ℂ (e₁ : H) ((c e₂) • (e₂ : H)) = 0 := by
      rw [inner_smul_right, h12, mul_zero]
    have h' : (c e₁) • (e₁ : H) = (c e₂) • (e₂ : H) := h
    have hce : c e₁ = 0 := by rw [← hA, h', hB]
    exact hc e₁ hce
  -- The finite support, the frame elements, and the coefficients.
  set F : Finset ↥E := Finset.univ.filter (fun e => (b.repr v).ofLp e ≠ 0) with hF
  set g : ↥E → H := fun e => (c e) • (e : H) with hg
  set supp : List H := F.toList.map g with hsupp
  set lam : H → ℂ := fun f =>
    if h : ∃ e, f = g e then (b.repr v).ofLp (Classical.choose h) / c (Classical.choose h)
    else 0 with hlam
  -- (P1) The coefficient of a support element.
  have hP1 : ∀ e : ↥E, (b.repr v).ofLp e ≠ 0 → lam (g e) = (b.repr v).ofLp e / c e := by
    intro e he
    have hspec := Classical.choose_spec (show ∃ e', g e = g e' from ⟨e, rfl⟩)
    have hce : Classical.choose (show ∃ e', g e = g e' from ⟨e, rfl⟩) = e :=
      ginj hspec.symm
    show (if h : ∃ e', g e = g e' then
        (b.repr v).ofLp (Classical.choose h) / c (Classical.choose h) else 0)
        = (b.repr v).ofLp e / c e
    rw [dif_pos ⟨e, rfl⟩, hce]
  -- (P2) The coefficients vanish off the support.
  have hP2 : ∀ f, f ∉ supp → lam f = 0 := by
    intro f hf
    by_cases hex : ∃ e, f = g e
    · obtain ⟨e', he'⟩ := hex
      by_cases hae : (b.repr v).ofLp e' ≠ 0
      · exfalso
        apply hf
        rw [hsupp, he']
        exact List.mem_map.mpr ⟨e',
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e', hae⟩),
          rfl⟩
      · have hce' : Classical.choose (show ∃ e, f = g e from ⟨e', he'⟩) = e' :=
          ginj ((Classical.choose_spec
            (show ∃ e, f = g e from ⟨e', he'⟩)).symm.trans he')
        show (if h : ∃ e, f = g e then
            (b.repr v).ofLp (Classical.choose h) / c (Classical.choose h) else 0) = 0
        rw [dif_pos ⟨e', he'⟩, hce', not_not.mp hae, zero_div]
    · show (if h : ∃ e, f = g e then
          (b.repr v).ofLp (Classical.choose h) / c (Classical.choose h) else 0) = 0
      rw [dif_neg hex]
  -- (P3) The support elements lie in the frame and are nonzero.
  have hP3 : ∀ f ∈ supp, f ∈ SH ∧ f ≠ (hilbertOrthoSpace (H := H)).zero := by
    intro f hf
    rw [hsupp] at hf
    obtain ⟨e, heF, rfl⟩ := List.mem_map.mp hf
    have heF' : e ∈ F := Finset.mem_toList.mp heF
    have hae : (b.repr v).ofLp e ≠ 0 := (Finset.mem_filter.mp heF').2
    constructor
    · rw [hSeq]
      right
      exact Set.mem_image_of_mem _ (Set.mem_univ e)
    · intro h0
      have hne : (e : H) ≠ 0 := by
        intro h0'
        have hnorm0 : ‖(e : H)‖ = 0 := by rw [h0']; exact norm_zero
        rw [hnorm e e.2] at hnorm0
        exact one_ne_zero hnorm0
      exact hc e (smul_eq_zero.mp h0 |>.resolve_right hne)
  -- The sum over the support is `v`.
  have hsumF : (F.toList.map (fun e => (b.repr v).ofLp e • (e : H))).sum = v := by
    rw [Finset.sum_map_toList, hF, Finset.sum_filter]
    exact (Finset.sum_congr rfl (fun e _ => by
      by_cases he : (b.repr v).ofLp e ≠ 0
      · rw [if_pos he]
      · rw [if_neg he, not_not.mp he, zero_smul])).trans hfourier
  -- The expansion sum.
  refine ⟨lam, supp, hP3, hP2, ?_⟩
  rw [hsupp]
  have hmap : (F.toList.map g).map
      (fun f : (hilbertOrthoSpace (H := H)).V =>
        (hilbertOrthoSpace (H := H)).smul (lam f) f)
      = F.toList.map (fun e => (b.repr v).ofLp e • (e : H)) := by
    have hcomp : ∀ e ∈ F.toList,
        ((fun f : (hilbertOrthoSpace (H := H)).V =>
          (hilbertOrthoSpace (H := H)).smul (lam f) f) ∘ g) e
          = (b.repr v).ofLp e • (e : H) := by
      intro e he
      have heF : e ∈ F := Finset.mem_toList.mp he
      have hae : (b.repr v).ofLp e ≠ 0 := (Finset.mem_filter.mp heF).2
      show (hilbertOrthoSpace (H := H)).smul (lam (g e)) (g e)
          = (b.repr v).ofLp e • (e : H)
      rw [hP1 e hae]
      show ((b.repr v).ofLp e / c e) • ((c e) • (e : H))
          = (b.repr v).ofLp e • (e : H)
      rw [smul_smul, div_mul_cancel₀ _ (hc e)]
    exact List.map_map.trans (List.map_eq_map_iff.mpr hcomp)
  rw [hmap]
  have hIs := isSumOf_map F.toList (fun e => (b.repr v).ofLp e • (e : H))
    (Finset.nodup_toList F) (by
      intro e₁ _ e₂ _ hne
      rw [inner_smul_left, inner_smul_right]
      have h12 : inner ℂ (e₁ : H) (e₂ : H) = 0 :=
        horth _ e₁.2 _ e₂.2 (fun hh => hne (Subtype.ext hh))
      rw [h12, mul_zero, mul_zero])
  rwa [hsumF] at hIs

/-- A maximal orthonormal set in an infinite-dimensional Hilbert space is
infinite: otherwise it would give a finite orthonormal basis, forcing the
space to be finite-dimensional. -/
theorem hilbert_E_infinite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {E : Set H} (hnorm : ∀ e ∈ E, ‖e‖ = 1)
    (horth : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0)
    (hsp : (Submodule.span ℂ (Set.range (Subtype.val : ↥E → H)))ᗮ = ⊥) :
    E.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  apply hinf
  have hon : Orthonormal ℂ (Subtype.val : ↥E → H) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hnorm i i.2]
      simp
    · rw [ite_eq_right hij]
      exact horth _ i.2 _ j.2 (fun h => hij (Subtype.ext h))
  letI : Fintype ↥E := hfin.fintype
  let b : OrthonormalBasis ↥E ℂ H := OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  haveI : Module.Finite ℂ (PiLp 2 fun _ : ↥E => ℂ) := inferInstance
  exact Module.Finite.of_injective b.repr.toLinearMap b.repr.injective

/-- (O7) fails in infinite dimensions: with `E` a maximal orthonormal set
(which is infinite), the vector `∑' n, (1/2)ⁿ • eₙ` has infinite support,
so it admits no finite frame expansion. -/
theorem hilbert_o7_inf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ SatisfiesO7 (hilbertOrthoSpace (H := H)) := by
  classical
  intro hO7
  -- A maximal orthonormal set, and the frame built from it.
  obtain ⟨E, hnorm, horth, hsp⟩ : ∃ E : Set H, (∀ e ∈ E, ‖e‖ = 1) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0) ∧
      (Submodule.span ℂ (Set.range (Subtype.val : ↥E → H)))ᗮ = ⊥ := by
    obtain ⟨E, -, horthE, hmaxE⟩ :=
      exists_maximal_orthonormal (s := (∅ : Set H)) (orthonormal_empty ℂ H)
    refine ⟨E, fun e he => horthE.1 ⟨e, he⟩,
      fun e₁ he₁ e₂ he₂ hne =>
        horthE.2 (i := ⟨e₁, he₁⟩) (j := ⟨e₂, he₂⟩)
          (fun h => hne (congrArg Subtype.val h)), ?_⟩
    rw [Subtype.range_coe]
    exact (maximal_orthonormal_iff_orthogonalComplement_eq_bot horthE).mp hmaxE
  -- Maximality in the `u ⊥ E → u = 0` form (needed by `hilbert_frames`).
  have hmax : ∀ u : H, (∀ e ∈ E, inner ℂ u e = 0) → u = 0 := by
    intro u hu
    have huorth : u ∈ (Submodule.span ℂ (Set.range (Subtype.val : ↥E → H)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hsub : Submodule.span ℂ (Set.range (Subtype.val : ↥E → H))
          ≤ LinearMap.ker (innerSLFlip ℂ u).toLinearMap := by
        rw [Submodule.span_le]
        rintro y ⟨e, he, rfl⟩
        show inner ℂ (e : H) u = 0
        rw [← inner_conj_symm, hu ↑e e.2, map_zero]
      exact hsub hy
    rw [hsp] at huorth
    exact huorth
  -- The frame: `0` together with the orthonormal set itself (all scalars `1`).
  set S : Set H := {0} ∪ (fun e : ↥E => (1 : ℂ) • (e : H)) '' Set.univ with hSdef
  have hS : IsFrame (hilbertOrthoSpace (H := H)) S :=
    (hilbert_frames S).mpr ⟨E, hnorm, horth, hmax, (fun _ => 1), fun _ => one_ne_zero,
      hSdef⟩
  -- `E` is infinite.
  have hEinf : E.Infinite := hilbert_E_infinite hinf hnorm horth hsp
  -- An injective sequence in `E`, and the vector of infinite support.
  set u : ℕ → H := fun n => ((Set.Infinite.natEmbedding E hEinf n : ↥E) : H) with hu_def
  have hu_inj : Function.Injective u := by
    intro a b hab
    simp only [hu_def] at hab
    exact (Set.Infinite.natEmbedding E hEinf).injective (Subtype.ext hab)
  have hu_mem : ∀ n, u n ∈ E := fun n => (Set.Infinite.natEmbedding E hEinf n).2
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n => hnorm _ (hu_mem n)
  have hu_orth : ∀ m n, m ≠ n → inner ℂ (u m) (u n) = 0 :=
    fun m n hmn => horth _ (hu_mem m) _ (hu_mem n) (fun h => hmn (hu_inj h))
  set w : ℕ → ℂ := fun n => ((1 / 2 : ℝ) : ℂ) ^ n with hw_def
  have hw_ne : ∀ n, w n ≠ 0 := by
    intro n
    show ((1 / 2 : ℝ) : ℂ) ^ n ≠ 0
    exact pow_ne_zero n (Complex.ofReal_ne_zero.mpr (by norm_num))
  have hsum : Summable (fun n => w n • u n) := by
    refine Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n) ?_ ?_
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    · intro n
      have hnormw : ‖w n‖ = (1 / 2 : ℝ) ^ n := by
        show ‖((1 / 2 : ℝ) : ℂ) ^ n‖ = (1 / 2 : ℝ) ^ n
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      rw [norm_smul, hu_norm n, mul_one]
      exact le_of_eq hnormw
  set v : H := ∑' n, w n • u n with hv_def
  have htsum : HasSum (fun n => w n • u n) v := hsum.hasSum
  -- The inner products of `v` with the `u k` are the nonzero coefficients.
  have hval : ∀ k, inner ℂ v (u k) = w k := by
    intro k
    have hinner : HasSum (fun n => inner ℂ (w n • u n) (u k)) (inner ℂ v (u k)) := by
      have h := (innerSLFlip ℂ (u k)).hasSum htsum
      simpa only [innerSLFlip_apply_apply] using h
    rw [← hinner.tsum_eq]
    rw [tsum_eq_single k]
    · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hu_norm k]
      have hwconj : (starRingEnd ℂ) (w k) = w k := by
        show (starRingEnd ℂ) (((1 / 2 : ℝ) : ℂ) ^ k) = ((1 / 2 : ℝ) : ℂ) ^ k
        rw [map_pow, Complex.conj_ofReal]
      rw [hwconj]
      simp
    · intro n hn
      rw [inner_smul_left, hu_orth n k hn, mul_zero]
  -- The putative finite expansion of `v`.
  obtain ⟨lam, supp, hSupp, -, hIs⟩ := hO7 S hS v
  -- The frame map is injective.
  have ginj : Function.Injective (fun e : ↥E => (1 : ℂ) • (e : H)) := by
    intro e₁ e₂ h
    simp only [one_smul] at h
    exact Subtype.ext h
  -- The indices `k` whose `u k` could appear in the support: a finite set.
  have hKfin : ({k : ℕ | ∃ f ∈ supp, ∃ e : ↥E,
      f = (1 : ℂ) • (e : H) ∧ u k = (e : H)} : Set ℕ).Finite := by
    have hsub : {k : ℕ | ∃ f ∈ supp, ∃ e : ↥E,
        f = (1 : ℂ) • (e : H) ∧ u k = (e : H)} ⊆
        ⋃ f ∈ ({x | x ∈ supp} : Set (hilbertOrthoSpace (H := H)).V),
          {k : ℕ | ∃ e : ↥E, f = (1 : ℂ) • (e : H) ∧ u k = (e : H)} := by
      intro k hk
      obtain ⟨f, hf, e, hfe, hku⟩ := hk
      exact Set.mem_biUnion
        (show f ∈ ({x | x ∈ supp} : Set (hilbertOrthoSpace (H := H)).V) from hf)
        ⟨e, hfe, hku⟩
    apply Set.Finite.subset _ hsub
    apply Set.Finite.biUnion (List.finite_toSet supp)
    intro f hf
    apply Set.Subsingleton.finite
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨e₁, hfe₁, hku₁⟩ := hk₁
    obtain ⟨e₂, hfe₂, hku₂⟩ := hk₂
    have he : e₁ = e₂ := ginj (hfe₁.symm.trans hfe₂)
    rw [← he] at hku₂
    exact hu_inj (hku₁.trans hku₂.symm)
  -- Pick an index outside the support; its inner product must vanish and not.
  obtain ⟨k, hkK⟩ := Set.Finite.exists_notMem hKfin
  have hf0 : ∀ f : H, f ∈ supp → inner ℂ f (u k) = 0 := by
    intro f hf
    have hfS := (hSupp f hf).1
    rw [hSdef] at hfS
    rcases (Set.mem_union _ _ _).mp hfS with hf0 | hfim
    · have hf0' : f = 0 := hf0
      rw [hf0', inner_zero_left]
    · obtain ⟨e, -, hfe⟩ := (Set.mem_image _ _ _).mp hfim
      rw [← hfe]
      show inner ℂ ((1 : ℂ) • (e : H)) (u k) = 0
      rw [one_smul]
      apply horth _ e.2 _ (hu_mem k)
      intro hEq
      exact hkK ⟨f, hf, e, hfe.symm, hEq.symm⟩
  have hvan : inner ℂ v (u k) = 0 := by
    have h1 := isSumOf_inner hIs (u k)
    rw [h1]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    obtain ⟨f, hf, hfx⟩ := List.mem_map.mp hx
    obtain ⟨fH, hfH⟩ : ∃ g : H, g = f := ⟨f, rfl⟩
    rw [← hxy, ← hfx, ← hfH]
    show inner ℂ (lam fH • fH) (u k) = 0
    rw [inner_smul_left, hf0 fH (hfH.symm ▸ hf), mul_zero]
  rw [hval k] at hvan
  exact hw_ne k hvan

/-- Proposition 3.3 of the source note: (O7) holds in finite
dimensions and fails in infinite dimensions (for finite sums);
(O8) holds in all dimensions. -/
theorem hilbert_o7_o8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    SatisfiesO8 (hilbertOrthoSpace (H := H)) ∧
      (FiniteDimensional ℂ H → SatisfiesO7 (hilbertOrthoSpace (H := H))) ∧
      (¬ FiniteDimensional ℂ H →
        ¬ SatisfiesO7 (hilbertOrthoSpace (H := H))) :=
  ⟨hilbert_o8, hilbert_o7_fin, hilbert_o7_inf⟩

/-- The bilinear form B(x,y) = x₁y₁ - a·x₂y₂ on (ZMod q)². -/
def bilinB {q : ℕ} (a : ZMod q) (x y : ZMod q × ZMod q) : ZMod q :=
  x.1 * y.1 - a * x.2 * y.2

theorem bilinB_add_left {q : ℕ} (a : ZMod q) (x y z : ZMod q × ZMod q) :
    bilinB a (x + y) z = bilinB a x z + bilinB a y z := by
  simp only [bilinB, Prod.fst_add, Prod.snd_add]; ring

theorem bilinB_add_right {q : ℕ} (a : ZMod q) (x y z : ZMod q × ZMod q) :
    bilinB a x (y + z) = bilinB a x y + bilinB a x z := by
  simp only [bilinB, Prod.fst_add, Prod.snd_add]; ring

theorem bilinB_smul_left {q : ℕ} (a : ZMod q) (k : ZMod q)
    (x y : ZMod q × ZMod q) :
    bilinB a (k • x) y = k * bilinB a x y := by
  simp only [bilinB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem bilinB_smul_right {q : ℕ} (a : ZMod q) (k : ZMod q)
    (x y : ZMod q × ZMod q) :
    bilinB a x (k • y) = k * bilinB a x y := by
  simp only [bilinB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem bilinB_symm {q : ℕ} (a : ZMod q) (x y : ZMod q × ZMod q) :
    bilinB a x y = bilinB a y x := by
  simp only [bilinB]; ring

theorem bilinB_self {q : ℕ} (a : ZMod q) (x : ZMod q × ZMod q) :
    bilinB a x x = x.1 ^ 2 - a * x.2 ^ 2 := by
  simp only [bilinB]; ring

/-- Anisotropy: B(x,x) = 0 forces x = 0 when a is a non-square. -/
theorem bilinB_self_eq_zero {q : ℕ} [Fact (Nat.Prime q)] (a : ZMod q)
    (ha : ¬ IsSquare a) {x : ZMod q × ZMod q} (h : bilinB a x x = 0) :
    x = 0 := by
  rw [bilinB_self] at h
  have ha0 : a ≠ 0 := by
    intro h0; apply ha; rw [h0]; exact ⟨0, by simp⟩
  by_cases h2 : x.2 = 0
  · have h1 : x.1 ^ 2 = 0 := by
      rw [h2] at h; simpa using h
    have h1' : x.1 = 0 := sq_eq_zero_iff.mp h1
    exact Prod.ext h1' h2
  · exfalso
    apply ha
    have h1 : a * x.2 ^ 2 = x.1 ^ 2 := (sub_eq_zero.mp h).symm
    have h2' : x.2 ^ 2 ≠ 0 := pow_ne_zero 2 h2
    have hsq : a = (x.1 * x.2⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, ← div_eq_mul_inv, eq_div_iff h2']
      exact h1
    exact ⟨x.1 * x.2⁻¹, by rw [hsq, pow_two]⟩
/-- The bilinear-form model (B(x,y) = x₁y₁ - a·x₂y₂) as an ortho-space. -/
abbrev bilinModel {q : ℕ} [Fact (Nat.Prime q)] (a : ZMod q)
    (ha : ¬ IsSquare a) : OrthoSpace (ZMod q) where
  V := ZMod q × ZMod q
  zero := 0
  perp := fun x y => bilinB a x y = 0
  add := fun x y => x + y
  smul := fun k x => k • x
  smul_one := by intro x; simp
  smul_mul := by intro k l x; simp [mul_smul]
  smul_zero := by intro x; simp
  smul_zero' := by intro k; simp
  perp_symm := by
    intro x y h
    show bilinB a y x = 0
    rw [bilinB_symm]; exact h
  perp_zero := by
    intro x
    show bilinB a x (0, 0) = 0
    simp [bilinB]
  perp_irrefl := by
    intro x h
    exact bilinB_self_eq_zero a ha h
  add_comm := by
    intro x y _
    exact add_comm x y
  add_zero := by
    intro x
    exact add_zero x
  add_assoc := by
    intro x y z hxy hyz hxz
    refine ⟨?_, ?_, add_assoc x y z⟩
    · show bilinB a (x + y) z = 0
      rw [bilinB_add_left, hxz, hyz]; simp
    · show bilinB a x (y + z) = 0
      rw [bilinB_add_right, hxy, hxz]; simp
  smul_perp := by
    intro k l x y h
    show bilinB a (k • x) (l • y) = 0
    rw [bilinB_smul_left, bilinB_smul_right, h]; simp
  smul_add := by
    intro k x y _
    exact smul_add k x y

/-- Projection unfolding lemmas for the bilinear model (all `rfl`). -/
theorem bilinModel_add {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    (x y : ZMod q × ZMod q) :
    (bilinModel a ha).add x y = x + y := rfl

theorem bilinModel_smul {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    (k : ZMod q) (x : ZMod q × ZMod q) :
    (bilinModel a ha).smul k x = k • x := rfl

theorem bilinModel_zero {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a} :
    (bilinModel a ha).zero = (0 : ZMod q × ZMod q) := rfl

/-- Coordinate extraction: B of a compatible sum against a frame
element picks out the coefficient (up to the count of occurrences). -/
theorem bilin_countB {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    {S : Set (ZMod q × ZMod q)} (hS : IsFrame (bilinModel a ha) S) :
    ∀ (supp : List (ZMod q × ZMod q)) (lam : (ZMod q × ZMod q) → ZMod q)
      (w : ZMod q × ZMod q),
      (∀ g ∈ supp, g ∈ S) →
      IsSumOf (bilinModel a ha)
        (supp.map fun g => (bilinModel a ha).smul (lam g) g) w →
      ∀ u ∈ S, u ≠ 0 →
        bilinB a w u = (supp.count u : ZMod q) * lam u * bilinB a u u := by
  intro supp
  induction supp with
  | nil =>
    intro lam w _ hsum u _ _
    cases hsum
    rw [List.count_nil, Nat.cast_zero, zero_mul, zero_mul, bilinModel_zero]
    simp [bilinB]
  | cons g₀ supp' ih =>
    intro lam w hSsupp hsum u huS hu0
    rw [List.map_cons] at hsum
    cases hsum with
    | cons hperp hsum' =>
      have hS' : ∀ g ∈ supp', g ∈ S := fun g hg => hSsupp g (List.mem_cons_of_mem _ hg)
      have hg₀ : g₀ ∈ S := hSsupp g₀ (List.mem_cons_self ..)
      have ih' := ih lam _ hS' hsum' u huS hu0
      rw [bilinModel_add, bilinModel_smul, bilinB_add_left, bilinB_smul_left, ih']
      by_cases hgu : g₀ = u
      · rw [← hgu, List.count_cons_self]
        push_cast
        ring
      · have hB : bilinB a g₀ u = 0 := hS.1 g₀ hg₀ u huS hgu
        rw [hB, List.count_cons_of_ne hgu]
        simp

/-- In a compatible sum, a frame element with nonzero coefficient
occurs at most once (the `IsSumOf` perp conditions force the
remaining multiplicity to be `0 mod q`, and the second-to-last
copy already forces it to be `0`). -/
theorem bilin_count_le_one {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    {S : Set (ZMod q × ZMod q)} (hS : IsFrame (bilinModel a ha) S) :
    ∀ (supp : List (ZMod q × ZMod q)) (lam : (ZMod q × ZMod q) → ZMod q)
      (w : ZMod q × ZMod q),
      (∀ g ∈ supp, g ∈ S) →
      IsSumOf (bilinModel a ha)
        (supp.map fun g => (bilinModel a ha).smul (lam g) g) w →
      ∀ u ∈ S, u ≠ 0 → lam u ≠ 0 → supp.count u ≤ 1 := by
  intro supp
  induction supp with
  | nil =>
    intro lam w _ _ u _ _ _
    simp
  | cons g₀ supp' ih =>
    intro lam w hSsupp hsum u huS hu0 hlam
    rw [List.map_cons] at hsum
    cases hsum with
    | cons hperp hsum' =>
      rename_i w'
      have hS' : ∀ g ∈ supp', g ∈ S := fun g hg => hSsupp g (List.mem_cons_of_mem _ hg)
      have hg₀ : g₀ ∈ S := hSsupp g₀ (List.mem_cons_self ..)
      by_cases hgu : g₀ = u
      · rw [← hgu, List.count_cons_self]
        have hcount0 : supp'.count g₀ = 0 := by
          rw [hgu]
          by_contra hc
          have hu_mem : u ∈ supp' := by
            by_contra hmem
            exact hc (List.count_eq_zero.mpr hmem)
          have hle : supp'.count u ≤ 1 := ih lam _ hS' hsum' u huS hu0 hlam
          have hpos : 0 < supp'.count u := Nat.pos_of_ne_zero hc
          have hcount1 : supp'.count u = 1 := by omega
          have hBuu : bilinB a u u ≠ 0 := fun h0 => hu0 (bilinB_self_eq_zero a ha h0)
          have hB0 : bilinB a ((bilinModel a ha).smul (lam u) u) w' = 0 := by
            rw [← hgu]; exact hperp
          rw [bilinModel_smul, bilinB_smul_left, bilinB_symm] at hB0
          have hcountB := bilin_countB hS supp' lam _ hS' hsum' u huS hu0
          rw [hcountB, hcount1, Nat.cast_one, one_mul] at hB0
          rcases mul_eq_zero.mp hB0 with h1 | h1
          · exact hlam h1
          · rcases mul_eq_zero.mp h1 with h2 | h2
            · exact hlam h2
            · exact hBuu h2
        omega
      · rw [List.count_cons_of_ne hgu]
        exact ih lam _ hS' hsum' u huS hu0 hlam

/-- (O8) holds in the bilinear model. -/
theorem bilin_satisfies_o8 {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a} :
    SatisfiesO8 (bilinModel a ha) := by
  intro S hS v lam mu hlam hmu f hfS hf0
  have key : ∀ lam : (ZMod q × ZMod q) → ZMod q,
      IsFrameExpansion (bilinModel a ha) S v lam →
      bilinB a v f = lam f * bilinB a f f := by
    intro lam hexp
    obtain ⟨supp, hsupp, hlam0, hsum⟩ := hexp
    have hcountB := bilin_countB hS supp lam v (fun g hg => (hsupp g hg).1) hsum f hfS hf0
    by_cases hlam : lam f = 0
    · rw [hcountB, hlam]; simp
    · have hle : supp.count f ≤ 1 :=
        bilin_count_le_one hS supp lam v (fun g hg => (hsupp g hg).1) hsum f hfS hf0 hlam
      have hcount1 : supp.count f = 1 := by
        by_contra hc
        have h0 : supp.count f = 0 := by omega
        have hfmem : f ∉ supp := by
          rw [← List.count_eq_zero]
          exact h0
        exact hlam (hlam0 f hfmem)
      rw [hcountB, hcount1]
      simp
  have hBff : bilinB a f f ≠ 0 := fun h0 => hf0 (bilinB_self_eq_zero a ha h0)
  have e1 := key lam hlam
  have e2 := key mu hmu
  exact mul_right_cancel₀ hBff (by rw [← e1, ← e2])

/-- Two nonzero orthogonal vectors are linearly independent. -/
theorem bilin_linIndep {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    {u v : ZMod q × ZMod q} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (bilinModel a ha).perp u v) :
    LinearIndependent (ZMod q) ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hBuu : bilinB a u u ≠ 0 := fun h0 => hu (bilinB_self_eq_zero a ha h0)
  have hBvv : bilinB a v v ≠ 0 := fun h0 => hv (bilinB_self_eq_zero a ha h0)
  have huvB : bilinB a u v = 0 := huv
  have hvuB : bilinB a v u = 0 := by rw [bilinB_symm]; exact huvB
  have h1 : bilinB a (s • u + t • v) u = 0 := by rw [h]; simp [bilinB]
  rw [bilinB_add_left, bilinB_smul_left, bilinB_smul_left, hvuB] at h1
  have hs : s = 0 := by
    have h0 : s * bilinB a u u = 0 := by simpa using h1
    exact (mul_eq_zero.mp h0).resolve_right hBuu
  have h2 : bilinB a (s • u + t • v) v = 0 := by rw [h]; simp [bilinB]
  rw [bilinB_add_left, bilinB_smul_left, bilinB_smul_left, huvB] at h2
  have ht : t = 0 := by
    have h0 : t * bilinB a v v = 0 := by simpa using h2
    exact (mul_eq_zero.mp h0).resolve_right hBvv
  exact ⟨hs, ht⟩

/-- Two nonzero orthogonal vectors span the whole plane. -/
theorem bilin_span {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    {u v : ZMod q × ZMod q} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (bilinModel a ha).perp u v) :
    Submodule.span (ZMod q) ({u, v} : Set (ZMod q × ZMod q)) = ⊤ := by
  have hli := bilin_linIndep hu hv huv
  have hfr : Module.finrank (ZMod q) (ZMod q × ZMod q) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have htop := LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp [hfr])
  have hrange : Set.range ![u, v] = ({u, v} : Set (ZMod q × ZMod q)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange] at htop
  exact htop

/-- Every vector is a combination of two nonzero orthogonal vectors. -/
theorem bilin_comb {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a}
    {u v : ZMod q × ZMod q} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (bilinModel a ha).perp u v) (w : ZMod q × ZMod q) :
    ∃ s t : ZMod q, s • u + t • v = w := by
  have htop := bilin_span hu hv huv
  have hw : w ∈ Submodule.span (ZMod q) ({u, v} : Set (ZMod q × ZMod q)) := by
    rw [htop]; exact Submodule.mem_top
  exact (Submodule.mem_span_pair).mp hw

/-- Frame classification: every frame is `{0, u, v}` with `u, v`
nonzero, distinct, and orthogonal. -/
theorem bilin_frame_classify {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q}
    {ha : ¬ IsSquare a} {S : Set (ZMod q × ZMod q)}
    (hS : IsFrame (bilinModel a ha) S) :
    ∃ u v : ZMod q × ZMod q, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ S = {0, u, v} := by
  have ha0 : a ≠ 0 := by
    intro h0; exact ha (h0 ▸ ⟨0, by simp⟩)
  have h0S : (0 : ZMod q × ZMod q) ∈ S := zero_mem_frame _ hS
  have h10 : ((1, 0) : ZMod q × ZMod q) ≠ 0 := by
    intro h10
    have h1 : (1 : ZMod q) = 0 := congrArg Prod.fst h10
    exact one_ne_zero h1
  obtain ⟨u, huS, hu0⟩ : ∃ u ∈ S, u ≠ 0 := by
    by_contra hcon
    have hcon : ∀ u ∈ S, u = 0 := fun u hu => by
      by_contra hu0
      exact hcon ⟨u, hu, hu0⟩
    have hpair : ∀ x ∈ S ∪ {(1, 0)}, ∀ y ∈ S ∪ {(1, 0)}, x ≠ y →
        (bilinModel a ha).perp x y := by
      intro x hx y hy hxy
      simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · have hx0 : x = 0 := hcon x hx
        have hy0 : y = 0 := hcon y hy
        subst hx0; subst hy0
        exact (bilinModel a ha).perp_zero _
      · have hx0 : x = 0 := hcon x hx
        subst hx0
        exact (bilinModel a ha).perp_symm _ _ ((bilinModel a ha).perp_zero _)
      · have hy0 : y = 0 := hcon y hy
        subst hy0
        exact (bilinModel a ha).perp_zero _
      · exact absurd rfl hxy
    have hEq := hS.2 (S ∪ {(1, 0)}) Set.subset_union_left hpair
    have hmem : (1, 0) ∈ S := by
      have hmem' : (1, 0) ∈ S ∪ {(1, 0)} := Set.mem_union_right S (Set.mem_singleton _)
      rw [hEq] at hmem'; exact hmem'
    exact h10 (hcon _ hmem)
  obtain ⟨v, hvS, hv0, hvu⟩ : ∃ v ∈ S, v ≠ 0 ∧ v ≠ u := by
    by_contra hcon
    have hcon : ∀ v ∈ S, v ≠ 0 → v = u := by
      intro v hv hv0
      by_contra hvu
      exact hcon ⟨v, hv, hv0, hvu⟩
    set w : ZMod q × ZMod q := (a * u.2, u.1) with hw
    have hBwu : bilinB a w u = 0 := by
      show a * u.2 * u.1 - a * u.1 * u.2 = 0
      ring
    have hw0 : w ≠ 0 := by
      intro hw0
      have h1 : u.1 = 0 := congrArg Prod.snd hw0
      have h2 : a * u.2 = 0 := congrArg Prod.fst hw0
      have h3 : u.2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h ha0
        · exact h
      exact hu0 (Prod.ext h1 h3)
    have hwS : w ∉ S := by
      intro hwS
      have hwu : w = u := hcon w hwS hw0
      have hBuu : bilinB a u u = 0 := hwu ▸ hBwu
      exact hu0 (bilinB_self_eq_zero a ha hBuu)
    have hpair : ∀ x ∈ S ∪ {w}, ∀ y ∈ S ∪ {w}, x ≠ y →
        (bilinModel a ha).perp x y := by
      intro x hx y hy hxy
      simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact hS.1 x hx y hy hxy
      · by_cases hx0 : x = 0
        · subst hx0
          exact (bilinModel a ha).perp_symm _ _ ((bilinModel a ha).perp_zero _)
        · have hxu : x = u := hcon x hx hx0
          subst hxu
          show bilinB a x w = 0
          rw [bilinB_symm]; exact hBwu
      · by_cases hy0 : y = 0
        · subst hy0
          exact (bilinModel a ha).perp_zero _
        · have hyu : y = u := hcon y hy hy0
          subst hyu
          show bilinB a w y = 0
          exact hBwu
      · exact absurd rfl hxy
    have hEq := hS.2 (S ∪ {w}) Set.subset_union_left hpair
    have hmem : w ∈ S := by
      have hmem' : w ∈ S ∪ {w} := Set.mem_union_right S (Set.mem_singleton _)
      rw [hEq] at hmem'; exact hmem'
    exact hwS hmem
  have hsub : S ⊆ {0, u, v} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hxu : x = u
      · exact Or.inr (Or.inl hxu)
      · by_cases hxv : x = v
        · exact Or.inr (Or.inr hxv)
        · exfalso
          have hxuv : (bilinModel a ha).perp x u := hS.1 x hx u huS hxu
          have hxvv : (bilinModel a ha).perp x v := hS.1 x hx v hvS hxv
          have huv' : (bilinModel a ha).perp u v := hS.1 u huS v hvS hvu.symm
          obtain ⟨s, t, hst⟩ := bilin_comb hu0 hv0 huv' x
          have hBu : bilinB a x u = s * bilinB a u u := by
            rw [← hst, bilinB_add_left, bilinB_smul_left, bilinB_smul_left]
            have hvuB : bilinB a v u = 0 := by rw [bilinB_symm]; exact huv'
            rw [hvuB]; simp
          have hBv : bilinB a x v = t * bilinB a v v := by
            rw [← hst, bilinB_add_left, bilinB_smul_left, bilinB_smul_left]
            have huvB : bilinB a u v = 0 := huv'
            rw [huvB]; simp
          have hBuu : bilinB a u u ≠ 0 := fun h0 => hu0 (bilinB_self_eq_zero a ha h0)
          have hBvv : bilinB a v v ≠ 0 := fun h0 => hv0 (bilinB_self_eq_zero a ha h0)
          have hs : s = 0 := by
            have h0 : s * bilinB a u u = 0 := by rw [← hBu]; exact hxuv
            exact (mul_eq_zero.mp h0).resolve_right hBuu
          have ht : t = 0 := by
            have h0 : t * bilinB a v v = 0 := by rw [← hBv]; exact hxvv
            exact (mul_eq_zero.mp h0).resolve_right hBvv
          rw [hs, ht] at hst
          have hx00 : x = 0 := by simpa using hst.symm
          exact hx0 hx00
  refine ⟨u, v, hu0, hv0, hvu.symm, ?_⟩
  apply Set.Subset.antisymm hsub
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact h0S
  · exact huS
  · exact hvS

/-- (O6) holds in the bilinear model: every frame has card 3. -/
theorem bilin_satisfies_o6 {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a} :
    SatisfiesO6 (bilinModel a ha) := by
  intro S T hS hT
  obtain ⟨u, v, hu0, hv0, huv, hSeq⟩ := bilin_frame_classify hS
  obtain ⟨u', v', hu'0, hv'0, hu'v', hTeq⟩ := bilin_frame_classify hT
  rw [hSeq, hTeq]
  have c1 : Nat.card ({0, u, v} : Set (ZMod q × ZMod q)) = 3 := by
    rw [Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hu0 h.symm, fun h => hv0 h.symm⟩),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_singleton_iff]
        exact huv),
      Set.ncard_singleton]
  have c2 : Nat.card ({0, u', v'} : Set (ZMod q × ZMod q)) = 3 := by
    rw [Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hu'0 h.symm, fun h => hv'0 h.symm⟩),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_singleton_iff]
        exact hu'v'),
      Set.ncard_singleton]
  rw [c1, c2]

/-- (O7) holds in the bilinear model: every vector is a combination
of the two nonzero frame elements. -/
theorem bilin_satisfies_o7 {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} {ha : ¬ IsSquare a} :
    SatisfiesO7 (bilinModel a ha) := by
  intro S hS w
  obtain ⟨u, v, hu0, hv0, huv, hSeq⟩ := bilin_frame_classify hS
  have huS : u ∈ S := by rw [hSeq]; simp
  have hvS : v ∈ S := by rw [hSeq]; simp
  have huv' : (bilinModel a ha).perp u v := hS.1 u huS v hvS huv
  obtain ⟨s, t, hst⟩ := bilin_comb hu0 hv0 huv' w
  refine ⟨fun f => if f = u then s else if f = v then t else 0, [u, v], ?_, ?_, ?_⟩
  · intro f hf
    have hdis : f = u ∨ f = v := by
      have h1 := List.mem_cons.mp hf
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    rcases hdis with rfl | rfl
    · exact ⟨huS, hu0⟩
    · exact ⟨hvS, hv0⟩
  · intro f hf
    have hf1 : f ≠ u := by
      intro h; exact hf (List.mem_cons.mpr (Or.inl h))
    have hf2 : f ≠ v := by
      intro h; exact hf (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h)))
    simp only [hf1, hf2, ite_false]
  · have hlam_u : (fun f => if f = u then s else if f = v then t else 0) u = s := by
      simp
    have hlam_v : (fun f => if f = u then s else if f = v then t else 0) v = t := by
      simp [huv.symm]
    rw [List.map_cons, List.map_cons, List.map_nil, hlam_u, hlam_v]
    have h1 : IsSumOf (bilinModel a ha) [(bilinModel a ha).smul t v]
        ((bilinModel a ha).smul t v) := by
      have h := IsSumOf.cons (O := bilinModel a ha)
        (x := (bilinModel a ha).smul t v) (xs := []) (w := (bilinModel a ha).zero)
        ((bilinModel a ha).perp_zero _) IsSumOf.nil
      rwa [(bilinModel a ha).add_zero] at h
    have h2 := IsSumOf.cons (O := bilinModel a ha)
      (x := (bilinModel a ha).smul s u) (xs := [(bilinModel a ha).smul t v])
      (w := (bilinModel a ha).smul t v)
      ((bilinModel a ha).smul_perp s t u v huv') h1
    have hst' : (bilinModel a ha).add ((bilinModel a ha).smul s u)
        ((bilinModel a ha).smul t v) = w := hst
    rwa [hst'] at h2

/-- Theorem 4.3 of the source note: for every odd prime power `q`
and every non-square `a ∈ 𝔽_q`, `(𝔽_q², B)` with
`B(x,y) = x₁y₁ - a·x₂y₂` is an ortho-space satisfying (O0)-(O8)
with (O2*), finite, non-total, of dimension 2. -/
theorem bilinear_finite_model (q : ℕ) [Fact (Nat.Prime q)] (a : ZMod q)
    (ha : ¬ IsSquare a) :
    ∃ O : OrthoSpace.{0, 0} (ZMod q), SatisfiesO6 O ∧ SatisfiesO7 O ∧ SatisfiesO8 O :=
  -- (The statement is pinned to universe 0: as written, `OrthoSpace (ZMod q)`
  -- elaborated with an auto-bound universe variable, but the model lives in
  -- `Type 0`, so the existential is stated there.)
  ⟨bilinModel a ha, bilin_satisfies_o6, bilin_satisfies_o7, bilin_satisfies_o8⟩

-- Theorem 4.2 of the source note: (O6) is independent. The
-- disjoint-support model on `𝔽₂⁴` satisfies (O1)-(O5), (O2*), (O8)
-- but has maximal pairwise-compatible sets of sizes 1, 2, 3, 4
-- (15 in total), so (O6) fails — and (O7) fails too.

/-- The disjoint-support model on `𝔽₂⁴` (source note §4.1).
  Carrier `Fin 4 → ZMod 2`; `x ⊥ y` iff their supports are
  disjoint; `+` is componentwise XOR; scalars act componentwise. -/
def perp6 (x y : Fin 4 → ZMod 2) : Prop := ∀ i : Fin 4, x i = 0 ∨ y i = 0

instance : ∀ x y : Fin 4 → ZMod 2, Decidable (perp6 x y) :=
  fun _x _y => Fintype.decidableForallFintype

def o6model : OrthoSpace (ZMod 2) where
  V := Fin 4 → ZMod 2
  zero := 0
  perp := perp6
  add := fun x y => x + y
  smul := fun k x => k • x
  smul_one := by decide
  smul_mul := by decide
  smul_zero := by decide
  smul_zero' := by decide
  perp_symm := by decide
  perp_zero := by decide
  perp_irrefl := by decide
  add_comm := by decide
  add_zero := by decide
  add_assoc := by decide
  smul_perp := by decide
  smul_add := by decide

/-- Typeclass instances on the model's carrier (synthesis does not
  see through the `o6model.V` projection on its own). -/
instance : Fintype o6model.V := inferInstanceAs (Fintype (Fin 4 → ZMod 2))
instance : DecidableEq o6model.V := inferInstanceAs (DecidableEq (Fin 4 → ZMod 2))
instance : OfNat o6model.V 0 := ⟨(0 : Fin 4 → ZMod 2)⟩
def supp6 (v : Fin 4 → ZMod 2) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => v i ≠ 0)

theorem mem_supp6_add {x y : Fin 4 → ZMod 2} (h : perp6 x y) (i : Fin 4) :
    i ∈ supp6 (x + y) ↔ i ∈ supp6 x ∨ i ∈ supp6 y := by
  simp only [supp6, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  rcases h i with hxi | hyi
  · simp [hxi]
  · simp [hyi]

/-- `mem_supp6_add` stated for the structure's `add` (so `rw` matches
  syntactically on `o6model.add`). -/
theorem mem_supp6_add' {x y : Fin 4 → ZMod 2} (h : perp6 x y) (i : Fin 4) :
    i ∈ supp6 (o6model.add x y) ↔ i ∈ supp6 x ∨ i ∈ supp6 y := by
  show i ∈ supp6 (x + y) ↔ i ∈ supp6 x ∨ i ∈ supp6 y
  exact mem_supp6_add h i

theorem mem_supp6_smul {k : ZMod 2} {x : Fin 4 → ZMod 2} (i : Fin 4) :
    i ∈ supp6 (o6model.smul k x) ↔ k ≠ 0 ∧ i ∈ supp6 x := by
  show i ∈ supp6 (k • x) ↔ k ≠ 0 ∧ i ∈ supp6 x
  simp only [supp6, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
    smul_eq_mul]
  exact mul_ne_zero_iff

theorem supp6_disjoint_of_perp {x y : Fin 4 → ZMod 2} (h : perp6 x y) :
    Disjoint (supp6 x) (supp6 y) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [supp6, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases h i with hxi | hyi
  · exact hi hxi
  · exact hj hyi

/-- Every element of `ZMod 2` is 0 or 1 (closed finite check). -/
theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- The support of a compatible sum is the union of the supports of
  its nonzero terms (source note §4.1: supports are disjoint, so the
  sum's support sees each term). -/
theorem o6_supp_isSumOf {lam : (Fin 4 → ZMod 2) → ZMod 2}
    {xs : List (Fin 4 → ZMod 2)} {w : Fin 4 → ZMod 2}
    (h : IsSumOf o6model (xs.map fun g => o6model.smul (lam g) g) w) :
    ∀ i : Fin 4, i ∈ supp6 w ↔ ∃ g ∈ xs, lam g ≠ 0 ∧ i ∈ supp6 g := by
  revert h
  induction xs generalizing w with
  | nil =>
    -- (In each branch the generalized vector is already named `w`
    -- in context; only the `IsSumOf` hypothesis and the index need
    -- introducing. No `simp` on `h`: its type mentions
    -- `o6model.smul`, which is only well-typed at default
    -- transparency, and `simp` re-checks at implicit transparency.)
    intro h i
    change IsSumOf o6model [] w at h
    cases h
    change i ∈ supp6 (0 : Fin 4 → ZMod 2) ↔ _
    simp [supp6]
  | cons g₀ xs' ih =>
    intro h i
    change IsSumOf o6model
      (o6model.smul (lam g₀) g₀ :: (xs'.map fun g => o6model.smul (lam g) g)) w at h
    cases h with
    | cons hperp hsum =>
      have hperp6 : perp6 (o6model.smul (lam g₀) g₀) _ := hperp
      rw [mem_supp6_add' hperp6 i, mem_supp6_smul]
      constructor
      · rintro (⟨hlam, hi⟩ | hi)
        · exact ⟨g₀, List.mem_cons_self, hlam, hi⟩
        · rw [ih hsum i] at hi
          obtain ⟨g, hg, hlam, hgi⟩ := hi
          exact ⟨g, List.mem_cons_of_mem _ hg, hlam, hgi⟩
      · rintro ⟨g, hg, hlam, hgi⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact Or.inl ⟨hlam, hgi⟩
        · exact Or.inr ((ih hsum i).mpr ⟨g, hg, hlam, hgi⟩)

/-- (O8) holds in the disjoint-support model: a frame element's
  coefficient is 1 iff its support is contained in the support of
  the vector, since frame elements have pairwise disjoint supports. -/
theorem o6_satisfies_o8 : SatisfiesO8 o6model := by
  intro S hS v lam mu hlam hmu f hfS hf0
  have key : ∀ lam : (Fin 4 → ZMod 2) → ZMod 2,
      IsFrameExpansion o6model S v lam → (lam f ≠ 0 ↔ supp6 f ⊆ supp6 v) := by
    intro lam hexp
    obtain ⟨supp, hsupp, hlam0, hsum⟩ := hexp
    have haux := o6_supp_isSumOf hsum
    constructor
    · intro hne i hi
      have hfmem : f ∈ supp := by
        by_contra hnot
        exact hne (hlam0 f hnot)
      exact (haux i).mpr ⟨f, hfmem, hne, hi⟩
    · intro hsub
      by_cases hlamf : lam f = 0
      · exfalso
        have hne : ∃ i, i ∈ supp6 f := by
          by_contra hnone
          simp only [not_exists] at hnone
          exact hf0 (funext fun i => by
            have hi := hnone i
            simp only [supp6, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact not_not.mp hi)
        obtain ⟨i, hi⟩ := hne
        have hi2 : i ∈ supp6 v := hsub hi
        obtain ⟨g, hg, hglam, hgi⟩ := (haux i).mp hi2
        have hgS : g ∈ S := (hsupp g hg).1
        have hgf : g ≠ f := by
          intro hgf
          subst hgf
          rw [hlamf] at hglam
          exact absurd rfl hglam
        have hperp : perp6 g f := hS.1 g hgS f hfS hgf
        exact Finset.disjoint_left.mp (supp6_disjoint_of_perp hperp) hgi hi
      · exact hlamf
  have h1 := key lam hlam
  have h2 := key mu hmu
  have hiff : (lam f ≠ 0) ↔ (mu f ≠ 0) := h1.trans h2.symm
  rcases zmod2_cases (lam f) with h | h <;> rcases zmod2_cases (mu f) with h' | h'
  · rw [h, h']
  · have hne : lam f ≠ 0 := hiff.mpr (by rw [h']; exact one_ne_zero)
    rw [h] at hne
    exact absurd rfl hne
  · have hne : mu f ≠ 0 := hiff.mp (by rw [h]; exact one_ne_zero)
    rw [h'] at hne
    exact absurd rfl hne
  · rw [h, h']


/-- The four standard basis vectors of `𝔽₂⁴`. -/
def e1 : Fin 4 → ZMod 2 := fun i => if i = 0 then 1 else 0
def e2 : Fin 4 → ZMod 2 := fun i => if i = 1 then 1 else 0
def e3 : Fin 4 → ZMod 2 := fun i => if i = 2 then 1 else 0
def e4 : Fin 4 → ZMod 2 := fun i => if i = 3 then 1 else 0

/-- The two frame elements `e₁+e₂`, `e₃+e₄`, as elements of the
  model's carrier (so set literals over `o6model.V` elaborate). -/
def a2 : o6model.V := e1 + e2
def b2 : o6model.V := e3 + e4

/-- Pairwise compatibility inside the size-2 frame (closed finite check). -/
theorem o6_pairwise2 : ∀ x y : Fin 4 → ZMod 2,
    (x = 0 ∨ x = e1 + e2 ∨ x = e3 + e4) →
    (y = 0 ∨ y = e1 + e2 ∨ y = e3 + e4) →
    x ≠ y → perp6 x y := by decide

/-- Any vector compatible with both `e₁+e₂` and `e₃+e₄` is one of
  `0`, `e₁+e₂`, `e₃+e₄` (closed finite check). -/
theorem o6_frame2_aux : ∀ v : Fin 4 → ZMod 2,
    perp6 v (e1 + e2) → perp6 v (e3 + e4) →
    v = 0 ∨ v = e1 + e2 ∨ v = e3 + e4 := by decide

/-- `{0, e₁+e₂, e₃+e₄}` is a frame of the disjoint-support model. -/
theorem o6_frame2 : IsFrame o6model
    ({0, a2, b2} : Set o6model.V) := by
  constructor
  · intro x hx y hy hxy
    have hx' : x = 0 ∨ x = a2 ∨ x = b2 := by
      simpa using hx
    have hy' : y = 0 ∨ y = a2 ∨ y = b2 := by
      simpa using hy
    have hx'' : (x : Fin 4 → ZMod 2) = 0 ∨ (x : Fin 4 → ZMod 2) = e1 + e2 ∨
        (x : Fin 4 → ZMod 2) = e3 + e4 := hx'
    have hy'' : (y : Fin 4 → ZMod 2) = 0 ∨ (y : Fin 4 → ZMod 2) = e1 + e2 ∨
        (y : Fin 4 → ZMod 2) = e3 + e4 := hy'
    have hxy' : (x : Fin 4 → ZMod 2) ≠ (y : Fin 4 → ZMod 2) := hxy
    exact o6_pairwise2 _ _ hx'' hy'' hxy'
  · intro T hST hpair
    apply Set.Subset.antisymm
    · intro v hv
      by_cases hv2 : v ∈ ({0, a2, b2} : Set o6model.V)
      · exact hv2
      · have haT : a2 ∈ T := hST (by simp)
        have hbT : b2 ∈ T := hST (by simp)
        have hva : v ≠ a2 := fun h => hv2 (h ▸ by simp)
        have hvb : v ≠ b2 := fun h => hv2 (h ▸ by simp)
        have hpa : perp6 (v : Fin 4 → ZMod 2) (e1 + e2) :=
          hpair v hv a2 haT hva
        have hpb : perp6 (v : Fin 4 → ZMod 2) (e3 + e4) :=
          hpair v hv b2 hbT hvb
        rcases o6_frame2_aux _ hpa hpb with h | h | h
        · have hveq : v = 0 := h
          exact absurd (hveq ▸ by simp) hv2
        · have hveq : v = a2 := h
          exact absurd (hveq ▸ by simp) hv2
        · have hveq : v = b2 := h
          exact absurd (hveq ▸ by simp) hv2
    · exact hST

/-- The four standard basis vectors, as elements of the model's
  carrier (so set literals over `o6model.V` elaborate cleanly). -/
def e1o : o6model.V := e1
def e2o : o6model.V := e2
def e3o : o6model.V := e3
def e4o : o6model.V := e4

/-- Pairwise compatibility inside the size-4 frame: case analysis
  over the five frame elements (a bare `decide` over the
  `∀ x y` statement fails to synthesize its `Decidable` instance). -/
theorem o6_pairwise4 : ∀ x y : Fin 4 → ZMod 2,
    (x = 0 ∨ x = e1 ∨ x = e2 ∨ x = e3 ∨ x = e4) →
    (y = 0 ∨ y = e1 ∨ y = e2 ∨ y = e3 ∨ y = e4) →
    x ≠ y → perp6 x y := by
  intro x y hx hy hxy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | decide

/-- Any vector compatible with all four basis vectors is one of
  `0`, `e₁`, `e₂`, `e₃`, `e₄` (closed finite check). -/
theorem o6_frame4_aux : ∀ v : Fin 4 → ZMod 2,
    perp6 v e1 → perp6 v e2 → perp6 v e3 → perp6 v e4 →
    v = 0 ∨ v = e1 ∨ v = e2 ∨ v = e3 ∨ v = e4 := by decide

/-- `{0, e₁, e₂, e₃, e₄}` is a frame of the disjoint-support model. -/
theorem o6_frame4 : IsFrame o6model
    ({0, e1o, e2o, e3o, e4o} : Set o6model.V) := by
  constructor
  · intro x hx y hy hxy
    have hx' : x = 0 ∨ x = e1o ∨ x = e2o ∨ x = e3o ∨ x = e4o := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      exact hx
    have hy' : y = 0 ∨ y = e1o ∨ y = e2o ∨ y = e3o ∨ y = e4o := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      exact hy
    have hx'' : (x : Fin 4 → ZMod 2) = 0 ∨ (x : Fin 4 → ZMod 2) = e1 ∨
        (x : Fin 4 → ZMod 2) = e2 ∨ (x : Fin 4 → ZMod 2) = e3 ∨
        (x : Fin 4 → ZMod 2) = e4 := hx'
    have hy'' : (y : Fin 4 → ZMod 2) = 0 ∨ (y : Fin 4 → ZMod 2) = e1 ∨
        (y : Fin 4 → ZMod 2) = e2 ∨ (y : Fin 4 → ZMod 2) = e3 ∨
        (y : Fin 4 → ZMod 2) = e4 := hy'
    have hxy' : (x : Fin 4 → ZMod 2) ≠ (y : Fin 4 → ZMod 2) := hxy
    exact o6_pairwise4 _ _ hx'' hy'' hxy'
  · intro T hST hpair
    apply Set.Subset.antisymm
    · intro v hv
      by_cases hv4 : v ∈ ({0, e1o, e2o, e3o, e4o} : Set o6model.V)
      · exact hv4
      · have h1T : e1o ∈ T := hST (by simp)
        have h2T : e2o ∈ T := hST (by simp)
        have h3T : e3o ∈ T := hST (by simp)
        have h4T : e4o ∈ T := hST (by simp)
        have hv1 : v ≠ e1o := fun h => hv4 (h ▸ by simp)
        have hv2 : v ≠ e2o := fun h => hv4 (h ▸ by simp)
        have hv3 : v ≠ e3o := fun h => hv4 (h ▸ by simp)
        have hv4' : v ≠ e4o := fun h => hv4 (h ▸ by simp)
        have hp1 : perp6 (v : Fin 4 → ZMod 2) e1 := hpair v hv e1o h1T hv1
        have hp2 : perp6 (v : Fin 4 → ZMod 2) e2 := hpair v hv e2o h2T hv2
        have hp3 : perp6 (v : Fin 4 → ZMod 2) e3 := hpair v hv e3o h3T hv3
        have hp4 : perp6 (v : Fin 4 → ZMod 2) e4 := hpair v hv e4o h4T hv4'
        rcases o6_frame4_aux _ hp1 hp2 hp3 hp4 with h | h | h | h | h
        · have hveq : v = 0 := h
          exact absurd (hveq ▸ by simp) hv4
        · have hveq : v = e1o := h
          exact absurd (hveq ▸ by simp) hv4
        · have hveq : v = e2o := h
          exact absurd (hveq ▸ by simp) hv4
        · have hveq : v = e3o := h
          exact absurd (hveq ▸ by simp) hv4
        · have hveq : v = e4o := h
          exact absurd (hveq ▸ by simp) hv4
    · exact hST

theorem o6_card2 : Nat.card ({0, a2, b2} : Set o6model.V) = 3 := by
  rw [Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide⟩),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_singleton_iff]
      exact by decide),
    Set.ncard_singleton]

theorem o6_card4 :
    Nat.card ({0, e1o, e2o, e3o, e4o} : Set o6model.V) = 5 := by
  rw [Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide, by decide, by decide⟩),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide, by decide⟩),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide⟩),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_singleton_iff]
      exact by decide),
    Set.ncard_singleton]

theorem o6_not_o6 : ¬ SatisfiesO6 o6model := by
  intro h6
  have h := h6 _ _ o6_frame2 o6_frame4
  rw [o6_card2, o6_card4] at h
  exact absurd h (by norm_num)

-- (Step 3, proved: the disjoint-support model of source note §4.1.
-- The statement is pinned to universe 0: as written, `OrthoSpace (ZMod 2)`
-- elaborated with an auto-bound universe variable, but the model lives in
-- `Type 0`.)
theorem o6_independent :
    ∃ O : OrthoSpace.{0, 0} (ZMod 2), SatisfiesO8 O ∧ ¬ SatisfiesO6 O :=
  ⟨o6model, o6_satisfies_o8, o6_not_o6⟩

/-- The two-block model for (O7)-independence (source note §6.1):
two copies of the `𝔽₃²` anisotropic bilinear model (form
`B(x,y) = x₁y₁ - 2x₂y₂`, with `2` a non-square mod 3) identified
at `0`. The carrier is the subtype of pairs of `𝔽₃²`-vectors with
at least one block zero: 9 + 9 - 1 = 17 elements. The first
component is the block-`A` coordinate, the second the block-`B`
coordinate. -/
abbrev TBV : Type := {p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) // p.1 = 0 ∨ p.2 = 0}

theorem tb_nonsquare : ¬ IsSquare (2 : ZMod 3) := by decide

/-- The zero of the two-block model. -/
abbrev tbZero : TBV := ⟨(0, 0), Or.inl rfl⟩

theorem tbZero_val : tbZero.1 = 0 := rfl

theorem tb_eq_zero {x : TBV} (h : x.1 = 0) : x = tbZero := Subtype.ext h

/-- Orthogonality in the two-block model: `0` is orthogonal to
everything, and two nonzero vectors are orthogonal iff they lie
in the same block and are `B`-orthogonal there. -/
abbrev tbPerp (x y : TBV) : Prop :=
  x.1 = 0 ∨ y.1 = 0 ∨
    (x.1.2 = 0 ∧ y.1.2 = 0 ∧ bilinB 2 x.1.1 y.1.1 = 0) ∨
    (x.1.1 = 0 ∧ y.1.1 = 0 ∧ bilinB 2 x.1.2 y.1.2 = 0)

/-- Addition in the two-block model: within a block it is
componentwise; mixed sums are `0` — only `⊥`-pairs are ever added
by `IsSumOf`, and mixed nonzero pairs are never `⊥`. -/
abbrev tbAdd (x y : TBV) : TBV :=
  if x.1.2 = 0 ∧ y.1.2 = 0 then ⟨(x.1.1 + y.1.1, 0), Or.inr rfl⟩
  else if x.1.1 = 0 ∧ y.1.1 = 0 then ⟨(0, x.1.2 + y.1.2), Or.inl rfl⟩
  else tbZero

/-- Scalar multiplication in the two-block model: within the
block containing `x` it is componentwise. -/
abbrev tbSmul (k : ZMod 3) (x : TBV) : TBV :=
  if x.1.2 = 0 then ⟨(k • x.1.1, 0), Or.inr rfl⟩
  else ⟨(0, k • x.1.2), Or.inl rfl⟩

theorem tbAdd_A {x y : TBV} (hx : x.1.2 = 0) (hy : y.1.2 = 0) :
    tbAdd x y = ⟨(x.1.1 + y.1.1, 0), Or.inr rfl⟩ := by
  apply Subtype.ext
  simp [tbAdd, hx, hy]

theorem tbAdd_B {x y : TBV} (hx : x.1.1 = 0) (hy : y.1.1 = 0)
    (h : ¬ (x.1.2 = 0 ∧ y.1.2 = 0)) :
    tbAdd x y = ⟨(0, x.1.2 + y.1.2), Or.inl rfl⟩ := by
  apply Subtype.ext
  simp [tbAdd, hx, hy, h]

theorem tbAdd_mixed {x y : TBV}
    (hA : ¬ (x.1.2 = 0 ∧ y.1.2 = 0)) (hB : ¬ (x.1.1 = 0 ∧ y.1.1 = 0)) :
    tbAdd x y = tbZero := by
  apply Subtype.ext
  simp [tbAdd, hA, hB]

theorem tbSmul_A {k : ZMod 3} {x : TBV} (hx : x.1.2 = 0) :
    tbSmul k x = ⟨(k • x.1.1, 0), Or.inr rfl⟩ := by
  apply Subtype.ext
  simp [tbSmul, hx]

theorem tbSmul_B {k : ZMod 3} {x : TBV} (hx : x.1.2 ≠ 0) :
    tbSmul k x = ⟨(0, k • x.1.2), Or.inl rfl⟩ := by
  apply Subtype.ext
  simp [tbSmul, hx]

theorem tbAdd_zero_left (y : TBV) : tbAdd tbZero y = y := by
  by_cases hy : y.1.2 = 0
  · rw [tbAdd_A (by rfl : (tbZero : TBV).1.2 = 0) hy]
    apply Subtype.ext
    simp [tbZero_val, Prod.ext_iff, hy]
  · have hyA : y.1.1 = 0 := y.2.resolve_right hy
    rw [tbAdd_B (by rfl : (tbZero : TBV).1.1 = 0) hyA (by simp [hy])]
    apply Subtype.ext
    simp [tbZero_val, Prod.ext_iff, hyA]

theorem tbAdd_zero_right (x : TBV) : tbAdd x tbZero = x := by
  by_cases hx : x.1.2 = 0
  · rw [tbAdd_A hx (by rfl : (tbZero : TBV).1.2 = 0)]
    apply Subtype.ext
    simp [tbZero_val, Prod.ext_iff, hx]
  · have hxA : x.1.1 = 0 := x.2.resolve_right hx
    rw [tbAdd_B hxA (by rfl : (tbZero : TBV).1.1 = 0) (by simp [hx])]
    apply Subtype.ext
    simp [tbZero_val, Prod.ext_iff, hxA]

theorem tbSmul_of_zero {a : ZMod 3} {x : TBV} (h : x.1 = 0) :
    tbSmul a x = tbZero := by
  have h2 : x.1.2 = 0 := by rw [h]; rfl
  rw [tbSmul_A h2]
  apply Subtype.ext
  simp [tbZero_val, show x.1.1 = 0 by rw [h]; rfl]

/-- A block-`B` vector with nonzero value is genuinely nonzero. -/
theorem tb_ne_of_B {x : TBV} (h1 : x.1.1 = 0) (h0 : x.1 ≠ 0) : x.1.2 ≠ 0 := by
  intro h2
  exact h0 (Prod.ext h1 h2)

/-- A block-`A` vector with nonzero value is genuinely nonzero. -/
theorem tb_ne_of_A {x : TBV} (h2 : x.1.2 = 0) (h0 : x.1 ≠ 0) : x.1.1 ≠ 0 := by
  intro h1
  exact h0 (Prod.ext h1 h2)

theorem tbSmul_zero (a : ZMod 3) : tbSmul a tbZero = tbZero := by
  rw [tbSmul_A (by rfl : (tbZero : TBV).1.2 = 0)]
  apply Subtype.ext
  show (a • (0 : ZMod 3 × ZMod 3), 0) = (0, 0)
  exact Prod.ext (smul_zero a) rfl

theorem tbSmul_zero_scalar (x : TBV) : tbSmul 0 x = tbZero := by
  by_cases hx : x.1.2 = 0
  · rw [tbSmul_A hx]
    apply Subtype.ext
    show (0 • x.1.1, 0) = (0, 0)
    exact Prod.ext (zero_smul _ _) rfl
  · rw [tbSmul_B hx]
    apply Subtype.ext
    show (0, 0 • x.1.2) = (0, 0)
    exact Prod.ext rfl (zero_smul _ _)

theorem tbPerp_zero_left (y : TBV) : tbPerp tbZero y := Or.inl rfl

theorem tbPerp_zero_right (x : TBV) : tbPerp x tbZero := Or.inr (Or.inl rfl)

/-- The two-block model as an ortho-space. -/
abbrev tbModel : OrthoSpace (ZMod 3) where
  V := TBV
  zero := tbZero
  perp := tbPerp
  add := tbAdd
  smul := tbSmul
  smul_one := by
    intro x
    by_cases hx : x.1.2 = 0
    · rw [tbSmul_A hx]
      apply Subtype.ext
      simp [Prod.ext_iff, hx]
    · have hxA : x.1.1 = 0 := x.2.resolve_right hx
      rw [tbSmul_B hx]
      apply Subtype.ext
      simp [Prod.ext_iff, hxA]
  smul_mul := by
    intro a b x
    by_cases hb : b = 0
    · rw [hb, mul_zero, tbSmul_zero_scalar, tbSmul_zero]
    · by_cases hx : x.1.2 = 0
      · have hbx : (tbSmul b x).1.2 = 0 := by rw [tbSmul_A hx]
        rw [tbSmul_A hx, tbSmul_A hbx, tbSmul_A hx]
        apply Subtype.ext
        simp [mul_smul]
      · have hbx2 : b • x.1.2 ≠ 0 := by simp [smul_eq_zero, hb, hx]
        have hbx : (tbSmul b x).1.2 ≠ 0 := by rw [tbSmul_B hx]; exact hbx2
        rw [tbSmul_B hx, tbSmul_B hbx, tbSmul_B hx]
        apply Subtype.ext
        simp [mul_smul]
  smul_zero := by
    intro x
    by_cases hx : x.1.2 = 0
    · rw [tbSmul_A hx]
      apply Subtype.ext
      show (0 • x.1.1, 0) = (0, 0)
      exact Prod.ext (zero_smul _ _) rfl
    · rw [tbSmul_B hx]
      apply Subtype.ext
      show (0, 0 • x.1.2) = (0, 0)
      exact Prod.ext rfl (zero_smul _ _)
  smul_zero' := by
    intro a
    rw [tbSmul_A (by rfl : (tbZero : TBV).1.2 = 0)]
    apply Subtype.ext
    show (a • (0 : ZMod 3 × ZMod 3), 0) = (0, 0)
    exact Prod.ext (smul_zero a) rfl
  perp_symm := by
    intro x y h
    show tbPerp y x
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, by rw [bilinB_symm]; exact h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, by rw [bilinB_symm]; exact h.2.2⟩))
  perp_zero := by
    intro x
    exact Or.inr (Or.inl rfl)
  perp_irrefl := by
    intro x h
    rcases h with h | h | h | h
    · exact tb_eq_zero h
    · exact tb_eq_zero h
    · have h1 : x.1.1 = 0 := bilinB_self_eq_zero 2 tb_nonsquare h.2.2
      exact tb_eq_zero (Prod.ext h1 h.1)
    · have h2 : x.1.2 = 0 := bilinB_self_eq_zero 2 tb_nonsquare h.2.2
      exact tb_eq_zero (Prod.ext h.1 h2)
  add_comm := by
    intro x y h
    rcases h with h | h | h | h
    · rw [tb_eq_zero h, tbAdd_zero_left, tbAdd_zero_right]
    · rw [tb_eq_zero h, tbAdd_zero_right, tbAdd_zero_left]
    · rw [tbAdd_A h.1 h.2.1, tbAdd_A h.2.1 h.1]
      apply Subtype.ext; simp [add_comm]
    · by_cases hx0 : x.1 = 0
      · rw [tb_eq_zero hx0, tbAdd_zero_left, tbAdd_zero_right]
      · by_cases hy0 : y.1 = 0
        · rw [tb_eq_zero hy0, tbAdd_zero_right, tbAdd_zero_left]
        · have hx2 : x.1.2 ≠ 0 := tb_ne_of_B h.1 hx0
          have hy2 : y.1.2 ≠ 0 := tb_ne_of_B h.2.1 hy0
          rw [tbAdd_B h.1 h.2.1 (fun hc => hx2 hc.1),
            tbAdd_B h.2.1 h.1 (fun hc => hy2 hc.1)]
          apply Subtype.ext; simp [add_comm]
  add_zero := by
    intro x
    exact tbAdd_zero_right x
  add_assoc := by
    intro x y z hxy hyz hxz
    by_cases hx0 : x.1 = 0
    · rw [tb_eq_zero hx0]
      simp only [tbAdd_zero_left]
      exact ⟨hyz, tbPerp_zero_left _, trivial⟩
    · by_cases hy0 : y.1 = 0
      · rw [tb_eq_zero hy0]
        simp only [tbAdd_zero_left, tbAdd_zero_right]
        exact ⟨hxz, hxz, trivial⟩
      · by_cases hz0 : z.1 = 0
        · rw [tb_eq_zero hz0]
          simp only [tbAdd_zero_right]
          exact ⟨tbPerp_zero_right _, hxy, trivial⟩
        · rcases hxy with h | h | hA | hB
          · exact absurd h hx0
          · exact absurd h hy0
          · have hyA : y.1.2 = 0 ∧ z.1.2 = 0 ∧ bilinB 2 y.1.1 z.1.1 = 0 := by
              rcases hyz with h | h | h' | h'
              · exact absurd h hy0
              · exact absurd h hz0
              · exact h'
              · exfalso
                exact tb_ne_of_A hA.2.1 hy0 h'.1
            have hxA : x.1.2 = 0 ∧ z.1.2 = 0 ∧ bilinB 2 x.1.1 z.1.1 = 0 := by
              rcases hxz with h | h | h' | h'
              · exact absurd h hx0
              · exact absurd h hz0
              · exact h'
              · exfalso
                exact tb_ne_of_A hA.1 hx0 h'.1
            have hxyA : tbAdd x y = ⟨(x.1.1 + y.1.1, 0), Or.inr rfl⟩ :=
              tbAdd_A hA.1 hA.2.1
            have hyzA : tbAdd y z = ⟨(y.1.1 + z.1.1, 0), Or.inr rfl⟩ :=
              tbAdd_A hA.2.1 hyA.2.1
            refine ⟨?_, ?_, ?_⟩
            · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
              · rw [hxyA]
              · exact hyA.2.1
              · rw [hxyA]
                show bilinB 2 (x.1.1 + y.1.1) z.1.1 = 0
                rw [bilinB_add_left, hxA.2.2, hyA.2.2]; simp
            · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
              · exact hA.1
              · rw [hyzA]
              · rw [hyzA]
                show bilinB 2 x.1.1 (y.1.1 + z.1.1) = 0
                rw [bilinB_add_right, hA.2.2, hxA.2.2]; simp
            · have hadd1 : (tbAdd x y).1.2 = 0 := by simp [hxyA]
              have hadd2 : (tbAdd y z).1.2 = 0 := by simp [hyzA]
              rw [tbAdd_A hadd1 hyA.2.1, tbAdd_A hA.1 hadd2, hxyA, hyzA]
              apply Subtype.ext
              simp [add_assoc]
          · have hyB : y.1.1 = 0 ∧ z.1.1 = 0 ∧ bilinB 2 y.1.2 z.1.2 = 0 := by
              rcases hyz with h | h | h' | h'
              · exact absurd h hy0
              · exact absurd h hz0
              · exfalso
                exact tb_ne_of_B hB.2.1 hy0 h'.1
              · exact h'
            have hxB : x.1.1 = 0 ∧ z.1.1 = 0 ∧ bilinB 2 x.1.2 z.1.2 = 0 := by
              rcases hxz with h | h | h' | h'
              · exact absurd h hx0
              · exact absurd h hz0
              · exfalso
                exact tb_ne_of_B hB.1 hx0 h'.1
              · exact h'
            have hx2 : x.1.2 ≠ 0 := tb_ne_of_B hB.1 hx0
            have hy2 : y.1.2 ≠ 0 := tb_ne_of_B hB.2.1 hy0
            have hz2 : z.1.2 ≠ 0 := tb_ne_of_B hxB.2.1 hz0
            have hxyB : tbAdd x y = ⟨(0, x.1.2 + y.1.2), Or.inl rfl⟩ :=
              tbAdd_B hB.1 hB.2.1 (fun hc => hx2 hc.1)
            have hyzB : tbAdd y z = ⟨(0, y.1.2 + z.1.2), Or.inl rfl⟩ :=
              tbAdd_B hyB.1 hyB.2.1 (fun hc => hy2 hc.1)
            refine ⟨?_, ?_, ?_⟩
            · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
              · rw [hxyB]
              · exact hyB.2.1
              · rw [hxyB]
                show bilinB 2 (x.1.2 + y.1.2) z.1.2 = 0
                rw [bilinB_add_left, hxB.2.2, hyB.2.2]; simp
            · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
              · exact hB.1
              · rw [hyzB]
              · rw [hyzB]
                show bilinB 2 x.1.2 (y.1.2 + z.1.2) = 0
                rw [bilinB_add_right, hB.2.2, hxB.2.2]; simp
            · have hsum1 : x.1.2 + y.1.2 ≠ 0 := by
                intro hsum
                have hv : y.1.2 = -x.1.2 := eq_neg_of_add_eq_zero_right hsum
                have h2 : bilinB 2 x.1.2 (-x.1.2) = -bilinB 2 x.1.2 x.1.2 := by
                  rw [← neg_one_smul (R := ZMod 3) x.1.2, bilinB_smul_right]
                  simp
                have hB0 : bilinB 2 x.1.2 x.1.2 = 0 := by
                  have h1 := hB.2.2
                  rw [hv, h2] at h1
                  exact neg_eq_zero.mp h1
                exact hx2 (bilinB_self_eq_zero 2 tb_nonsquare hB0)
              have hsum2 : y.1.2 + z.1.2 ≠ 0 := by
                intro hsum
                have hv : z.1.2 = -y.1.2 := eq_neg_of_add_eq_zero_right hsum
                have h2 : bilinB 2 y.1.2 (-y.1.2) = -bilinB 2 y.1.2 y.1.2 := by
                  rw [← neg_one_smul (R := ZMod 3) y.1.2, bilinB_smul_right]
                  simp
                have hB0 : bilinB 2 y.1.2 y.1.2 = 0 := by
                  have h1 := hyB.2.2
                  rw [hv, h2] at h1
                  exact neg_eq_zero.mp h1
                exact hy2 (bilinB_self_eq_zero 2 tb_nonsquare hB0)
              have hadd1 : (tbAdd x y).1.1 = 0 := by simp [hxyB]
              have hadd2 : (tbAdd y z).1.1 = 0 := by simp [hyzB]
              rw [tbAdd_B hadd1 hyB.2.1 (fun hc => by
                  rw [hxyB] at hc; exact hsum1 hc.1),
                tbAdd_B hB.1 hadd2 (fun hc => by
                  rw [hyzB] at hc; exact hsum2 hc.2), hxyB, hyzB]
              apply Subtype.ext
              simp [add_assoc]
  smul_perp := by
    intro a b x y h
    rcases h with h | h | h | h
    · rw [tb_eq_zero h, tbSmul_of_zero (by rfl : (tbZero : TBV).1 = 0)]
      exact Or.inl rfl
    · rw [tb_eq_zero h, tbSmul_of_zero (by rfl : (tbZero : TBV).1 = 0)]
      exact Or.inr (Or.inl rfl)
    · by_cases hx0 : x.1 = 0
      · rw [tbSmul_of_zero hx0]
        exact Or.inl rfl
      · by_cases hy0 : y.1 = 0
        · rw [tbSmul_of_zero hy0]
          exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
          · rw [tbSmul_A h.1]
          · rw [tbSmul_A h.2.1]
          · rw [tbSmul_A h.1, tbSmul_A h.2.1]
            show bilinB 2 (a • x.1.1) (b • y.1.1) = 0
            rw [bilinB_smul_left, bilinB_smul_right, h.2.2]
            simp
    · by_cases hx0 : x.1 = 0
      · rw [tbSmul_of_zero hx0]
        exact Or.inl rfl
      · by_cases hy0 : y.1 = 0
        · rw [tbSmul_of_zero hy0]
          exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
          · by_cases hx : x.1.2 = 0
            · exact absurd (show x.1 = 0 from Prod.ext h.1 hx) hx0
            · rw [tbSmul_B hx]
          · by_cases hy : y.1.2 = 0
            · exact absurd (show y.1 = 0 from Prod.ext h.2.1 hy) hy0
            · rw [tbSmul_B hy]
          · by_cases hx : x.1.2 = 0
            · exact absurd (show x.1 = 0 from Prod.ext h.1 hx) hx0
            · rw [tbSmul_B hx]
              by_cases hy : y.1.2 = 0
              · exact absurd (show y.1 = 0 from Prod.ext h.2.1 hy) hy0
              · rw [tbSmul_B hy]
                show bilinB 2 (a • x.1.2) (b • y.1.2) = 0
                rw [bilinB_smul_left, bilinB_smul_right, h.2.2]
                simp
  smul_add := by
    intro a x y h
    rcases h with h | h | h | h
    · rw [tb_eq_zero h, tbAdd_zero_left, tbSmul_zero, tbAdd_zero_left]
    · rw [tb_eq_zero h, tbAdd_zero_right, tbSmul_zero, tbAdd_zero_right]
    · have hadd : (tbAdd x y).1.2 = 0 := by rw [tbAdd_A h.1 h.2.1]
      rw [tbSmul_A hadd, tbAdd_A h.1 h.2.1, tbSmul_A h.1, tbSmul_A h.2.1]
      apply Subtype.ext
      simp [tbAdd, smul_add]
    · by_cases hx0 : x.1 = 0
      · rw [tb_eq_zero hx0, tbAdd_zero_left, tbSmul_zero, tbAdd_zero_left]
      · by_cases hy0 : y.1 = 0
        · rw [tb_eq_zero hy0, tbAdd_zero_right, tbSmul_zero, tbAdd_zero_right]
        · have hx2 : x.1.2 ≠ 0 := tb_ne_of_B h.1 hx0
          have hy2 : y.1.2 ≠ 0 := tb_ne_of_B h.2.1 hy0
          have hne : ¬ (x.1.2 = 0 ∧ y.1.2 = 0) := fun hc => hx2 hc.1
          have hsum : x.1.2 + y.1.2 ≠ 0 := by
            intro hs
            have hv : y.1.2 = -x.1.2 := eq_neg_of_add_eq_zero_right hs
            have h2 : bilinB 2 x.1.2 (-x.1.2) = -bilinB 2 x.1.2 x.1.2 := by
              rw [← neg_one_smul (R := ZMod 3) x.1.2, bilinB_smul_right]
              simp
            have hB0 : bilinB 2 x.1.2 x.1.2 = 0 := by
              have h1 := h.2.2
              rw [hv, h2] at h1
              exact neg_eq_zero.mp h1
            exact hx2 (bilinB_self_eq_zero 2 tb_nonsquare hB0)
          by_cases ha0 : a = 0
          · rw [ha0, tbSmul_zero_scalar, tbSmul_zero_scalar, tbSmul_zero_scalar,
              tbAdd_zero_left]
          · have hax : a • x.1.2 ≠ 0 := by simp [smul_eq_zero, ha0, hx2]
            have hay : a • y.1.2 ≠ 0 := by simp [smul_eq_zero, ha0, hy2]
            have hadd2 : (tbAdd x y).1.2 ≠ 0 := by
              rw [tbAdd_B h.1 h.2.1 hne]
              exact hsum
            rw [tbSmul_B hadd2, tbAdd_B h.1 h.2.1 hne, tbSmul_B hx2, tbSmul_B hy2]
            apply Subtype.ext
            simp [tbAdd, smul_add, hax, hay]


/-- Projection unfolding lemmas for the two-block model (all `rfl`). -/
theorem tbModel_add (x y : TBV) : tbModel.add x y = tbAdd x y := rfl

theorem tbModel_smul (k : ZMod 3) (x : TBV) : tbModel.smul k x = tbSmul k x := rfl

theorem tbModel_zero : tbModel.zero = tbZero := rfl

/-- A predicate preserved by `O.zero` and by compatible addition is
preserved by every compatible sum. (Follows the `IsSumOf_perp` pattern:
`O` is a variable and the statement is in `∀`-form, so `cases` on
`IsSumOf` works.) -/
theorem IsSumOf_mem_of {F : Type*} [Field F] (O : OrthoSpace F) (P : O.V → Prop)
    (hP0 : P O.zero)
    (hPadd : ∀ {x y : O.V}, O.perp x y → P x → P y → P (O.add x y)) :
    ∀ (l : List O.V) (w : O.V), (∀ g ∈ l, P g) → IsSumOf O l w → P w := by
  intro l
  induction l with
  | nil =>
    intro w _ hsum
    cases hsum
    exact hP0
  | cons x xs ih =>
    intro w hP hsum
    cases hsum with
    | cons hperp hsum' =>
      rename_i w'
      have hx : P x := hP x (List.mem_cons_self ..)
      have hxs : ∀ g ∈ xs, P g := fun g hg => hP g (List.mem_cons_of_mem _ hg)
      exact hPadd hperp hx (ih w' hxs hsum')

/-- Compatible sums of block-`A` elements stay in block `A`. -/
theorem tbSum_mem_A {l : List TBV} {w : TBV} (hA : ∀ g ∈ l, g.1.2 = 0)
    (hsum : IsSumOf tbModel l w) : w.1.2 = 0 := by
  refine IsSumOf_mem_of tbModel (fun g => g.1.2 = 0) ?_ ?_ l w hA hsum
  · rfl
  · intro x y _ hx hy
    have hx' : x.1.2 = 0 := hx
    have hy' : y.1.2 = 0 := hy
    show (tbModel.add x y).1.2 = 0
    rw [tbModel_add, tbAdd_A hx' hy']

/-- Compatible sums of block-`B` elements stay in block `B`. -/
theorem tbSum_mem_B {l : List TBV} {w : TBV} (hB : ∀ g ∈ l, g.1.1 = 0)
    (hsum : IsSumOf tbModel l w) : w.1.1 = 0 := by
  refine IsSumOf_mem_of tbModel (fun g => g.1.1 = 0) ?_ ?_ l w hB hsum
  · rfl
  · intro x y _ hx hy
    have hx' : x.1.1 = 0 := hx
    have hy' : y.1.1 = 0 := hy
    show (tbModel.add x y).1.1 = 0
    by_cases hA : x.1.2 = 0 ∧ y.1.2 = 0
    · rw [tbModel_add, tbAdd_A hA.1 hA.2]
      simp [hx', hy']
    · rw [tbModel_add, tbAdd_B hx' hy' hA]

/-- The block-`A` bilinear form (the `B`-form on first components). -/
def tbBA (x y : TBV) : ZMod 3 := bilinB 2 x.1.1 y.1.1

/-- The block-`B` bilinear form (the `B`-form on second components). -/
def tbBB (x y : TBV) : ZMod 3 := bilinB 2 x.1.2 y.1.2

theorem tbBA_symm (x y : TBV) : tbBA x y = tbBA y x := bilinB_symm 2 x.1.1 y.1.1

theorem tbBB_symm (x y : TBV) : tbBB x y = tbBB y x := bilinB_symm 2 x.1.2 y.1.2

/-- Orthogonality implies vanishing of the block-`A` form. -/
theorem tbPerp_BA {x y : TBV} (h : tbModel.perp x y) : tbBA x y = 0 := by
  show bilinB 2 x.1.1 y.1.1 = 0
  rcases h with h | h | h | h
  · rw [show x.1.1 = 0 by rw [h]; rfl]
    simp [bilinB]
  · rw [show y.1.1 = 0 by rw [h]; rfl]
    simp [bilinB]
  · exact h.2.2
  · rw [h.1]
    simp [bilinB]

/-- Orthogonality implies vanishing of the block-`B` form. -/
theorem tbPerp_BB {x y : TBV} (h : tbModel.perp x y) : tbBB x y = 0 := by
  show bilinB 2 x.1.2 y.1.2 = 0
  rcases h with h | h | h | h
  · rw [show x.1.2 = 0 by rw [h]; rfl]
    simp [bilinB]
  · rw [show y.1.2 = 0 by rw [h]; rfl]
    simp [bilinB]
  · rw [h.2.1]
    simp [bilinB]
  · exact h.2.2

theorem tbBA_add_left {x y z : TBV} (hx : x.1.2 = 0) (hy : y.1.2 = 0) :
    tbBA (tbAdd x y) z = tbBA x z + tbBA y z := by
  rw [tbAdd_A hx hy]
  show bilinB 2 (x.1.1 + y.1.1) z.1.1 = bilinB 2 x.1.1 z.1.1 + bilinB 2 y.1.1 z.1.1
  exact bilinB_add_left 2 x.1.1 y.1.1 z.1.1

theorem tbBA_smul_left (k : ZMod 3) {x y : TBV} (hx : x.1.2 = 0) :
    tbBA (tbSmul k x) y = k * tbBA x y := by
  rw [tbSmul_A hx]
  show bilinB 2 (k • x.1.1) y.1.1 = k * bilinB 2 x.1.1 y.1.1
  exact bilinB_smul_left 2 k x.1.1 y.1.1

theorem tbBB_add_left {x y z : TBV} (hx : x.1.1 = 0) (hy : y.1.1 = 0) :
    tbBB (tbAdd x y) z = tbBB x z + tbBB y z := by
  by_cases hA : x.1.2 = 0 ∧ y.1.2 = 0
  · rw [tbAdd_A hA.1 hA.2]
    show bilinB 2 (0 : ZMod 3 × ZMod 3) z.1.2
        = bilinB 2 x.1.2 z.1.2 + bilinB 2 y.1.2 z.1.2
    rw [hA.1, hA.2]
    simp [bilinB]
  · rw [tbAdd_B hx hy hA]
    show bilinB 2 (x.1.2 + y.1.2) z.1.2
        = bilinB 2 x.1.2 z.1.2 + bilinB 2 y.1.2 z.1.2
    exact bilinB_add_left 2 x.1.2 y.1.2 z.1.2

theorem tbBB_smul_left (k : ZMod 3) {x y : TBV} (hx : x.1.2 ≠ 0) :
    tbBB (tbSmul k x) y = k * tbBB x y := by
  rw [tbSmul_B hx]
  show bilinB 2 (k • x.1.2) y.1.2 = k * bilinB 2 x.1.2 y.1.2
  exact bilinB_smul_left 2 k x.1.2 y.1.2

/-- Coordinate extraction in block `A`: `B` of a compatible sum
against a frame element picks out the coefficient (up to the count
of occurrences). Mirrors `bilin_countB`. -/
theorem tb_countB_A {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0) :
    ∀ (supp : List TBV) (lam : TBV → ZMod 3) (w : TBV),
      (∀ g ∈ supp, g ∈ S) →
      IsSumOf tbModel (supp.map fun g => tbModel.smul (lam g) g) w →
      ∀ u ∈ S, u ≠ tbModel.zero →
        tbBA w u = (supp.count u : ZMod 3) * lam u * tbBA u u := by
  intro supp
  induction supp with
  | nil =>
    intro lam w _ hsum u _ _
    cases hsum
    simp only [List.count_nil, Nat.cast_zero, zero_mul]
    show bilinB 2 (0 : ZMod 3 × ZMod 3) u.1.1 = 0
    simp [bilinB]
  | cons g₀ supp' ih =>
    intro lam w hSsupp hsum u huS hu0
    have hg₀A : g₀.1.2 = 0 := by
      by_cases hg0 : g₀ = tbModel.zero
      · rw [hg0]
      · exact hSA g₀ (hSsupp g₀ (List.mem_cons_self ..)) hg0
    have hsupp'A : ∀ g ∈ supp', g.1.2 = 0 := by
      intro g hg
      by_cases hg0 : g = tbModel.zero
      · rw [hg0]
      · exact hSA g (hSsupp g (List.mem_cons_of_mem _ hg)) hg0
    have htermsA : ∀ g ∈ supp'.map (fun g => tbModel.smul (lam g) g), g.1.2 = 0 := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      rw [tbModel_smul, tbSmul_A (hsupp'A f hf)]
    rw [List.map_cons] at hsum
    cases hsum with
    | cons hperp hsum' =>
      rename_i w'
      have hw'A : w'.1.2 = 0 := tbSum_mem_A htermsA hsum'
      have hg₀smulA : (tbModel.smul (lam g₀) g₀).1.2 = 0 := by
        rw [tbModel_smul, tbSmul_A hg₀A]
      have ih' := ih lam _ (fun g hg => hSsupp g (List.mem_cons_of_mem _ hg)) hsum'
        u huS hu0
      rw [tbModel_add, tbBA_add_left hg₀smulA hw'A, tbModel_smul,
        tbBA_smul_left (lam g₀) hg₀A, ih']
      by_cases hgu : g₀ = u
      · rw [← hgu, List.count_cons_self]
        push_cast
        ring
      · have hB : tbBA g₀ u = 0 :=
          tbPerp_BA (hS.1 g₀ (hSsupp g₀ (List.mem_cons_self ..)) u huS hgu)
        rw [hB, List.count_cons_of_ne hgu]
        simp

/-- Coordinate extraction in block `B`. Mirrors `tb_countB_A`. -/
theorem tb_countB_B {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0) :
    ∀ (supp : List TBV) (lam : TBV → ZMod 3) (w : TBV),
      (∀ g ∈ supp, g ∈ S) →
      IsSumOf tbModel (supp.map fun g => tbModel.smul (lam g) g) w →
      ∀ u ∈ S, u ≠ tbModel.zero →
        tbBB w u = (supp.count u : ZMod 3) * lam u * tbBB u u := by
  intro supp
  induction supp with
  | nil =>
    intro lam w _ hsum u _ _
    cases hsum
    simp only [List.count_nil, Nat.cast_zero, zero_mul]
    show bilinB 2 (0 : ZMod 3 × ZMod 3) u.1.2 = 0
    simp [bilinB]
  | cons g₀ supp' ih =>
    intro lam w hSsupp hsum u huS hu0
    have hg₀B : g₀.1.1 = 0 := by
      by_cases hg0 : g₀ = tbModel.zero
      · rw [hg0]
      · exact hSB g₀ (hSsupp g₀ (List.mem_cons_self ..)) hg0
    have hsupp'B : ∀ g ∈ supp', g.1.1 = 0 := by
      intro g hg
      by_cases hg0 : g = tbModel.zero
      · rw [hg0]
      · exact hSB g (hSsupp g (List.mem_cons_of_mem _ hg)) hg0
    have htermsB : ∀ g ∈ supp'.map (fun g => tbModel.smul (lam g) g), g.1.1 = 0 := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      by_cases hf2 : f.1.2 = 0
      · simp [tbModel_smul, tbSmul_A hf2, hsupp'B f hf]
      · rw [tbModel_smul, tbSmul_B hf2]
    rw [List.map_cons] at hsum
    cases hsum with
    | cons hperp hsum' =>
      rename_i w'
      have hw'B : w'.1.1 = 0 := tbSum_mem_B htermsB hsum'
      have hg₀smulB : (tbModel.smul (lam g₀) g₀).1.1 = 0 := by
        by_cases hf2 : g₀.1.2 = 0
        · simp [tbModel_smul, tbSmul_A hf2, hg₀B]
        · rw [tbModel_smul, tbSmul_B hf2]
      have hsmul : tbBB (tbModel.smul (lam g₀) g₀) u
          = lam g₀ * tbBB g₀ u := by
        by_cases hf2 : g₀.1.2 = 0
        · rw [tbModel_smul, tbSmul_A hf2]
          show bilinB 2 (0 : ZMod 3 × ZMod 3) u.1.2
              = lam g₀ * bilinB 2 g₀.1.2 u.1.2
          rw [hf2]
          simp [bilinB]
        · rw [tbModel_smul, tbSmul_B hf2]
          show bilinB 2 ((lam g₀) • g₀.1.2) u.1.2 = lam g₀ * bilinB 2 g₀.1.2 u.1.2
          exact bilinB_smul_left 2 (lam g₀) g₀.1.2 u.1.2
      have ih' := ih lam _ (fun g hg => hSsupp g (List.mem_cons_of_mem _ hg)) hsum'
        u huS hu0
      rw [tbModel_add, tbBB_add_left hg₀smulB hw'B, hsmul, ih']
      by_cases hgu : g₀ = u
      · rw [← hgu, List.count_cons_self]
        push_cast
        ring
      · have hB : tbBB g₀ u = 0 :=
          tbPerp_BB (hS.1 g₀ (hSsupp g₀ (List.mem_cons_self ..)) u huS hgu)
        rw [hB, List.count_cons_of_ne hgu]
        simp

/-- In a compatible sum over a block-`A` frame, a frame element with
nonzero coefficient occurs at most once. Mirrors `bilin_count_le_one`. -/
theorem tb_count_le_one_A {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0) :
    ∀ (supp : List TBV) (lam : TBV → ZMod 3) (w : TBV),
      (∀ g ∈ supp, g ∈ S) →
      IsSumOf tbModel (supp.map fun g => tbModel.smul (lam g) g) w →
      ∀ u ∈ S, u ≠ tbModel.zero → lam u ≠ 0 → supp.count u ≤ 1 := by
  intro supp
  induction supp with
  | nil =>
    intro lam w _ _ u _ _ _
    simp
  | cons g₀ supp' ih =>
    intro lam w hSsupp hsum u huS hu0 hlam
    have hg₀A : g₀.1.2 = 0 := by
      by_cases hg0 : g₀ = tbModel.zero
      · rw [hg0]
      · exact hSA g₀ (hSsupp g₀ (List.mem_cons_self ..)) hg0
    have hsupp'A : ∀ g ∈ supp', g.1.2 = 0 := by
      intro g hg
      by_cases hg0 : g = tbModel.zero
      · rw [hg0]
      · exact hSA g (hSsupp g (List.mem_cons_of_mem _ hg)) hg0
    have htermsA : ∀ g ∈ supp'.map (fun g => tbModel.smul (lam g) g), g.1.2 = 0 := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      rw [tbModel_smul, tbSmul_A (hsupp'A f hf)]
    rw [List.map_cons] at hsum
    cases hsum with
    | cons hperp hsum' =>
      rename_i w'
      have hw'A : w'.1.2 = 0 := tbSum_mem_A htermsA hsum'
      have hS' : ∀ g ∈ supp', g ∈ S := fun g hg => hSsupp g (List.mem_cons_of_mem _ hg)
      have hg₀ : g₀ ∈ S := hSsupp g₀ (List.mem_cons_self ..)
      by_cases hgu : g₀ = u
      · rw [← hgu, List.count_cons_self]
        have hcount0 : supp'.count g₀ = 0 := by
          rw [hgu]
          by_contra hc
          have hu_mem : u ∈ supp' := by
            by_contra hmem
            exact hc (List.count_eq_zero.mpr hmem)
          have hle : supp'.count u ≤ 1 :=
            ih lam _ hS' hsum' u huS hu0 hlam
          have hpos : 0 < supp'.count u := Nat.pos_of_ne_zero hc
          have hcount1 : supp'.count u = 1 := by omega
          have hBuu : tbBA u u ≠ 0 := by
            intro h0
            apply hu0
            apply tb_eq_zero
            have huA : u.1.2 = 0 := hSA u huS hu0
            have h1 : u.1.1 = 0 := bilinB_self_eq_zero 2 tb_nonsquare (by
              have htb : tbBA u u = bilinB 2 u.1.1 u.1.1 := rfl
              rw [htb] at h0
              exact h0)
            exact Prod.ext h1 huA
          have hB0 : tbBA (tbModel.smul (lam u) u) w' = 0 := by
            rw [← hgu]
            exact tbPerp_BA hperp
          rw [tbModel_smul, tbBA_smul_left (lam u) (hSA u huS hu0), tbBA_symm] at hB0
          have hcountB := tb_countB_A hS hSA supp' lam _ hS' hsum' u huS hu0
          rw [hcountB, hcount1, Nat.cast_one, one_mul] at hB0
          rcases mul_eq_zero.mp hB0 with h1 | h1
          · exact hlam h1
          · rcases mul_eq_zero.mp h1 with h2 | h2
            · exact hlam h2
            · exact hBuu h2
        omega
      · rw [List.count_cons_of_ne hgu]
        exact ih lam _ hS' hsum' u huS hu0 hlam

/-- In a compatible sum over a block-`B` frame, a frame element with
nonzero coefficient occurs at most once. Mirrors `tb_count_le_one_A`. -/
theorem tb_count_le_one_B {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0) :
    ∀ (supp : List TBV) (lam : TBV → ZMod 3) (w : TBV),
      (∀ g ∈ supp, g ∈ S) →
      IsSumOf tbModel (supp.map fun g => tbModel.smul (lam g) g) w →
      ∀ u ∈ S, u ≠ tbModel.zero → lam u ≠ 0 → supp.count u ≤ 1 := by
  intro supp
  induction supp with
  | nil =>
    intro lam w _ _ u _ _ _
    simp
  | cons g₀ supp' ih =>
    intro lam w hSsupp hsum u huS hu0 hlam
    have hg₀B : g₀.1.1 = 0 := by
      by_cases hg0 : g₀ = tbModel.zero
      · rw [hg0]
      · exact hSB g₀ (hSsupp g₀ (List.mem_cons_self ..)) hg0
    have hsupp'B : ∀ g ∈ supp', g.1.1 = 0 := by
      intro g hg
      by_cases hg0 : g = tbModel.zero
      · rw [hg0]
      · exact hSB g (hSsupp g (List.mem_cons_of_mem _ hg)) hg0
    have htermsB : ∀ g ∈ supp'.map (fun g => tbModel.smul (lam g) g), g.1.1 = 0 := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      by_cases hf2 : f.1.2 = 0
      · rw [tbModel_smul, tbSmul_A hf2, hsupp'B f hf]
        simp
      · rw [tbModel_smul, tbSmul_B hf2]
    rw [List.map_cons] at hsum
    cases hsum with
    | cons hperp hsum' =>
      rename_i w'
      have hw'B : w'.1.1 = 0 := tbSum_mem_B htermsB hsum'
      have hS' : ∀ g ∈ supp', g ∈ S := fun g hg => hSsupp g (List.mem_cons_of_mem _ hg)
      have hg₀ : g₀ ∈ S := hSsupp g₀ (List.mem_cons_self ..)
      by_cases hgu : g₀ = u
      · rw [← hgu, List.count_cons_self]
        have hcount0 : supp'.count g₀ = 0 := by
          rw [hgu]
          by_contra hc
          have hu_mem : u ∈ supp' := by
            by_contra hmem
            exact hc (List.count_eq_zero.mpr hmem)
          have hle : supp'.count u ≤ 1 :=
            ih lam _ hS' hsum' u huS hu0 hlam
          have hpos : 0 < supp'.count u := Nat.pos_of_ne_zero hc
          have hcount1 : supp'.count u = 1 := by omega
          have hBuu : tbBB u u ≠ 0 := by
            intro h0
            apply hu0
            apply tb_eq_zero
            have huB : u.1.1 = 0 := hSB u huS hu0
            have h1 : u.1.2 = 0 := bilinB_self_eq_zero 2 tb_nonsquare (by
              have htb : tbBB u u = bilinB 2 u.1.2 u.1.2 := rfl
              rw [htb] at h0
              exact h0)
            exact Prod.ext huB h1
          have hB0 : tbBB (tbModel.smul (lam u) u) w' = 0 := by
            rw [← hgu]
            exact tbPerp_BB hperp
          have hsmul : tbBB (tbModel.smul (lam u) u) w'
              = lam u * tbBB u w' := by
            by_cases hf2 : u.1.2 = 0
            · rw [tbModel_smul, tbSmul_A hf2]
              show bilinB 2 (0 : ZMod 3 × ZMod 3) w'.1.2
                  = lam u * bilinB 2 u.1.2 w'.1.2
              rw [hf2]
              simp [bilinB]
            · rw [tbModel_smul, tbSmul_B hf2]
              show bilinB 2 ((lam u) • u.1.2) w'.1.2
                  = lam u * bilinB 2 u.1.2 w'.1.2
              exact bilinB_smul_left 2 (lam u) u.1.2 w'.1.2
          rw [hsmul, tbBB_symm] at hB0
          have hcountB := tb_countB_B hS hSB supp' lam _ hS' hsum' u huS hu0
          rw [hcountB, hcount1, Nat.cast_one, one_mul] at hB0
          rcases mul_eq_zero.mp hB0 with h1 | h1
          · exact hlam h1
          · rcases mul_eq_zero.mp h1 with h2 | h2
            · exact hlam h2
            · exact hBuu h2
        omega
      · rw [List.count_cons_of_ne hgu]
        exact ih lam _ hS' hsum' u huS hu0 hlam


/-- Lift a pair into block `A` (second component `0`). -/
def tbLiftA (z : ZMod 3 × ZMod 3) : TBV := ⟨(z, 0), Or.inr rfl⟩

/-- Lift a pair into block `B` (first component `0`). -/
def tbLiftB (z : ZMod 3 × ZMod 3) : TBV := ⟨(0, z), Or.inl rfl⟩

theorem tbLiftA_ne_zero {z : ZMod 3 × ZMod 3} (hz : z ≠ 0) :
    tbLiftA z ≠ tbModel.zero := by
  intro h
  exact hz (congrArg (fun f : TBV => f.1.1) h)

theorem tbLiftB_ne_zero {z : ZMod 3 × ZMod 3} (hz : z ≠ 0) :
    tbLiftB z ≠ tbModel.zero := by
  intro h
  exact hz (congrArg (fun f : TBV => f.1.2) h)

theorem tbLiftA_inj {z w : ZMod 3 × ZMod 3} (h : tbLiftA z = tbLiftA w) :
    z = w :=
  congrArg (fun f : TBV => f.1.1) h

theorem tbLiftB_inj {z w : ZMod 3 × ZMod 3} (h : tbLiftB z = tbLiftB w) :
    z = w :=
  congrArg (fun f : TBV => f.1.2) h

/-- A frame's nonzero elements all lie in a single block. -/
theorem tb_frame_block {S : Set TBV} (hS : IsFrame tbModel S) :
    (∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0) ∨
    (∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0) := by
  by_cases hA : ∃ f ∈ S, f ≠ tbModel.zero ∧ f.1.2 = 0
  · left
    obtain ⟨f, hfS, hf0, hfA⟩ := hA
    have hfA1 : f.1.1 ≠ 0 := by
      intro h1
      apply hf0
      apply tb_eq_zero
      exact Prod.ext h1 hfA
    intro g hgS hg0
    by_contra hg2
    have hgB : g.1.1 = 0 := by
      rcases g.2 with h | h
      · exact h
      · exact absurd h hg2
    have hfg : f ≠ g := by
      intro h
      rw [h] at hfA
      exact hg2 hfA
    have hperp : tbModel.perp f g := hS.1 f hfS g hgS hfg
    rcases hperp with h | h | h | h
    · exact hf0 (tb_eq_zero h)
    · exact hg0 (tb_eq_zero h)
    · exact hg2 h.2.1
    · exact hfA1 h.1
  · right
    intro f hfS hf0
    by_contra hf1
    apply hA
    exact ⟨f, hfS, hf0, by
      rcases f.2 with h | h
      · exact absurd h hf1
      · exact h⟩

/-- The block-`A` lift of `z` is orthogonal to a block-`A` frame
element `y` (when `z` is orthogonal to `y.1.1` in the bilinear model). -/
theorem tb_perp_liftA {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0)
    {T : Set (ZMod 3 × ZMod 3)} (hST : (fun f : TBV => f.1.1) '' S ⊆ T)
    (hTpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (bilinModel 2 tb_nonsquare).perp x y)
    {z : ZMod 3 × ZMod 3} (hz : z ∈ T) {y : TBV} (hy : y ∈ S)
    (hwy : tbLiftA z ≠ y) :
    tbModel.perp (tbLiftA z) y := by
  by_cases hy0 : y = tbModel.zero
  · rw [hy0]
    exact tbPerp_zero_right _
  · have hy2 : y.1.2 = 0 := hSA y hy hy0
    have hy1mem : y.1.1 ∈ T := hST ⟨y, hy, rfl⟩
    have hzne : z ≠ y.1.1 := by
      intro h
      apply hwy
      apply Subtype.ext
      exact Prod.ext h hy2.symm
    have hB : bilinB 2 z y.1.1 = 0 := hTpair z hz y.1.1 hy1mem hzne
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hy2, hB⟩))

/-- The block-`A` lift of a vector orthogonal to a frame's image
lies in the frame. -/
theorem tb_liftA_mem {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0)
    {T : Set (ZMod 3 × ZMod 3)} (hST : (fun f : TBV => f.1.1) '' S ⊆ T)
    (hTpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (bilinModel 2 tb_nonsquare).perp x y)
    {z : ZMod 3 × ZMod 3} (hz : z ∈ T) : tbLiftA z ∈ S := by
  have hpair : ∀ x ∈ S ∪ {tbLiftA z}, ∀ y ∈ S ∪ {tbLiftA z}, x ≠ y →
      tbModel.perp x y := by
    intro x hx y hy hxy
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hS.1 x hx y hy hxy
    · exact tbModel.perp_symm _ _
        (tb_perp_liftA hS hSA hST hTpair hz hx (Ne.symm hxy))
    · exact tb_perp_liftA hS hSA hST hTpair hz hy hxy
    · exact absurd rfl hxy
  have hEq : S ∪ {tbLiftA z} = S := hS.2 _ (Set.subset_union_left) hpair
  have hmem : tbLiftA z ∈ S ∪ {tbLiftA z} := Set.mem_union_right S rfl
  rw [hEq] at hmem
  exact hmem

/-- The block-`A` image of a block-`A` frame is a frame of the
bilinear model. -/
theorem tb_image_frame_A {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0) :
    IsFrame (bilinModel 2 tb_nonsquare) ((fun f : TBV => f.1.1) '' S) := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨f, hfS, hfx⟩ := hx
    obtain ⟨g, hgS, hgy⟩ := hy
    have hfg : f ≠ g := by
      intro h
      rw [h] at hfx
      exact hxy (hfx.symm.trans hgy)
    have hperp : tbModel.perp f g := hS.1 f hfS g hgS hfg
    rw [← hfx, ← hgy]
    exact tbPerp_BA hperp
  · intro T hST hTpair
    apply Set.Subset.antisymm _ hST
    intro z hz
    have hwS : tbLiftA z ∈ S := tb_liftA_mem hS hSA hST hTpair hz
    exact ⟨tbLiftA z, hwS, rfl⟩

/-- Classification of block-`A` frames: `S = {0, lift u, lift v}`. -/
theorem tb_frame_classify_A {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0) :
    ∃ u v : ZMod 3 × ZMod 3, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      S = {tbModel.zero, tbLiftA u, tbLiftA v} := by
  obtain ⟨u, v, hu0, hv0, huv, hSeq⟩ := bilin_frame_classify (tb_image_frame_A hS hSA)
  refine ⟨u, v, hu0, hv0, huv, ?_⟩
  apply Set.Subset.antisymm
  · intro f hf
    have hf1 : f.1.1 ∈ ({0, u, v} : Set (ZMod 3 × ZMod 3)) := by
      rw [← hSeq]
      exact ⟨f, hf, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf1
    rcases hf1 with h | h | h
    · have hf0 : f = tbModel.zero := by
        by_contra hf0
        have hf2 : f.1.2 = 0 := hSA f hf hf0
        exact hf0 (tb_eq_zero (Prod.ext h hf2))
      rw [hf0]
      simp
    · have hf0 : f ≠ tbModel.zero := by
        intro h0
        rw [h0] at h
        exact hu0 h.symm
      have hf2 : f.1.2 = 0 := hSA f hf hf0
      have hfu : f = tbLiftA u := by
        apply Subtype.ext
        exact Prod.ext h hf2
      rw [hfu]
      simp
    · have hf0 : f ≠ tbModel.zero := by
        intro h0
        rw [h0] at h
        exact hv0 h.symm
      have hf2 : f.1.2 = 0 := hSA f hf hf0
      have hfv : f = tbLiftA v := by
        apply Subtype.ext
        exact Prod.ext h hf2
      rw [hfv]
      simp
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact zero_mem_frame _ hS
    · exact tb_liftA_mem hS hSA Set.Subset.rfl (tb_image_frame_A hS hSA).1
        (by rw [hSeq]; simp)
    · exact tb_liftA_mem hS hSA Set.Subset.rfl (tb_image_frame_A hS hSA).1
        (by rw [hSeq]; simp)

/-- Every block-`A` frame has cardinality `3`. -/
theorem tb_frame_card_A {S : Set TBV} (hS : IsFrame tbModel S)
    (hSA : ∀ f ∈ S, f ≠ tbModel.zero → f.1.2 = 0) : Nat.card S = 3 := by
  obtain ⟨u, v, hu0, hv0, huv, hSeq⟩ := tb_frame_classify_A hS hSA
  have hu0' : tbLiftA u ≠ tbModel.zero := tbLiftA_ne_zero hu0
  have hv0' : tbLiftA v ≠ tbModel.zero := tbLiftA_ne_zero hv0
  have huv' : tbLiftA u ≠ tbLiftA v := fun h => huv (tbLiftA_inj h)
  rw [hSeq, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hu0' h.symm, fun h => hv0' h.symm⟩),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_singleton_iff]
      exact huv'),
    Set.ncard_singleton]


/-- The block-`B` lift of `z` is orthogonal to a block-`B` frame
element `y`. -/
theorem tb_perp_liftB {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0)
    {T : Set (ZMod 3 × ZMod 3)} (hST : (fun f : TBV => f.1.2) '' S ⊆ T)
    (hTpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (bilinModel 2 tb_nonsquare).perp x y)
    {z : ZMod 3 × ZMod 3} (hz : z ∈ T) {y : TBV} (hy : y ∈ S)
    (hwy : tbLiftB z ≠ y) :
    tbModel.perp (tbLiftB z) y := by
  by_cases hy0 : y = tbModel.zero
  · rw [hy0]
    exact tbPerp_zero_right _
  · have hy1 : y.1.1 = 0 := hSB y hy hy0
    have hy2mem : y.1.2 ∈ T := hST ⟨y, hy, rfl⟩
    have hzne : z ≠ y.1.2 := by
      intro h
      apply hwy
      apply Subtype.ext
      exact Prod.ext hy1.symm h
    have hB : bilinB 2 z y.1.2 = 0 := hTpair z hz y.1.2 hy2mem hzne
    exact Or.inr (Or.inr (Or.inr ⟨rfl, hy1, hB⟩))

/-- The block-`B` lift of a vector orthogonal to a frame's image
lies in the frame. -/
theorem tb_liftB_mem {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0)
    {T : Set (ZMod 3 × ZMod 3)} (hST : (fun f : TBV => f.1.2) '' S ⊆ T)
    (hTpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (bilinModel 2 tb_nonsquare).perp x y)
    {z : ZMod 3 × ZMod 3} (hz : z ∈ T) : tbLiftB z ∈ S := by
  have hpair : ∀ x ∈ S ∪ {tbLiftB z}, ∀ y ∈ S ∪ {tbLiftB z}, x ≠ y →
      tbModel.perp x y := by
    intro x hx y hy hxy
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hS.1 x hx y hy hxy
    · exact tbModel.perp_symm _ _
        (tb_perp_liftB hS hSB hST hTpair hz hx (Ne.symm hxy))
    · exact tb_perp_liftB hS hSB hST hTpair hz hy hxy
    · exact absurd rfl hxy
  have hEq : S ∪ {tbLiftB z} = S := hS.2 _ (Set.subset_union_left) hpair
  have hmem : tbLiftB z ∈ S ∪ {tbLiftB z} := Set.mem_union_right S rfl
  rw [hEq] at hmem
  exact hmem

/-- The block-`B` image of a block-`B` frame is a frame of the
bilinear model. -/
theorem tb_image_frame_B {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0) :
    IsFrame (bilinModel 2 tb_nonsquare) ((fun f : TBV => f.1.2) '' S) := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨f, hfS, hfx⟩ := hx
    obtain ⟨g, hgS, hgy⟩ := hy
    have hfg : f ≠ g := by
      intro h
      rw [h] at hfx
      exact hxy (hfx.symm.trans hgy)
    have hperp : tbModel.perp f g := hS.1 f hfS g hgS hfg
    rw [← hfx, ← hgy]
    exact tbPerp_BB hperp
  · intro T hST hTpair
    apply Set.Subset.antisymm _ hST
    intro z hz
    have hwS : tbLiftB z ∈ S := tb_liftB_mem hS hSB hST hTpair hz
    exact ⟨tbLiftB z, hwS, rfl⟩

/-- Classification of block-`B` frames. -/
theorem tb_frame_classify_B {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0) :
    ∃ u v : ZMod 3 × ZMod 3, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      S = {tbModel.zero, tbLiftB u, tbLiftB v} := by
  obtain ⟨u, v, hu0, hv0, huv, hSeq⟩ := bilin_frame_classify (tb_image_frame_B hS hSB)
  refine ⟨u, v, hu0, hv0, huv, ?_⟩
  apply Set.Subset.antisymm
  · intro f hf
    have hf2 : f.1.2 ∈ ({0, u, v} : Set (ZMod 3 × ZMod 3)) := by
      rw [← hSeq]
      exact ⟨f, hf, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf2
    rcases hf2 with h | h | h
    · have hf0 : f = tbModel.zero := by
        by_contra hf0
        have hf1 : f.1.1 = 0 := hSB f hf hf0
        exact hf0 (tb_eq_zero (Prod.ext hf1 h))
      rw [hf0]
      simp
    · have hf0 : f ≠ tbModel.zero := by
        intro h0
        rw [h0] at h
        exact hu0 h.symm
      have hf1 : f.1.1 = 0 := hSB f hf hf0
      have hfu : f = tbLiftB u := by
        apply Subtype.ext
        exact Prod.ext hf1 h
      rw [hfu]
      simp
    · have hf0 : f ≠ tbModel.zero := by
        intro h0
        rw [h0] at h
        exact hv0 h.symm
      have hf1 : f.1.1 = 0 := hSB f hf hf0
      have hfv : f = tbLiftB v := by
        apply Subtype.ext
        exact Prod.ext hf1 h
      rw [hfv]
      simp
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact zero_mem_frame _ hS
    · exact tb_liftB_mem hS hSB Set.Subset.rfl (tb_image_frame_B hS hSB).1
        (by rw [hSeq]; simp)
    · exact tb_liftB_mem hS hSB Set.Subset.rfl (tb_image_frame_B hS hSB).1
        (by rw [hSeq]; simp)

/-- Every block-`B` frame has cardinality `3`. -/
theorem tb_frame_card_B {S : Set TBV} (hS : IsFrame tbModel S)
    (hSB : ∀ f ∈ S, f ≠ tbModel.zero → f.1.1 = 0) : Nat.card S = 3 := by
  obtain ⟨u, v, hu0, hv0, huv, hSeq⟩ := tb_frame_classify_B hS hSB
  have hu0' : tbLiftB u ≠ tbModel.zero := tbLiftB_ne_zero hu0
  have hv0' : tbLiftB v ≠ tbModel.zero := tbLiftB_ne_zero hv0
  have huv' : tbLiftB u ≠ tbLiftB v := fun h => huv (tbLiftB_inj h)
  rw [hSeq, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hu0' h.symm, fun h => hv0' h.symm⟩),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_singleton_iff]
      exact huv'),
    Set.ncard_singleton]

/-- Every frame of the two-block model has cardinality `3`. -/
theorem tb_frame_card {S : Set TBV} (hS : IsFrame tbModel S) :
    Nat.card S = 3 := by
  rcases tb_frame_block hS with hSA | hSB
  · exact tb_frame_card_A hS hSA
  · exact tb_frame_card_B hS hSB

/-- (O6) holds in the two-block model: all frames have cardinality `3`. -/
theorem tb_satisfies_o6 : SatisfiesO6 tbModel := by
  intro S T hS hT
  rw [tb_frame_card hS, tb_frame_card hT]

/-- (O8) holds in the two-block model: expansion coefficients are
unique, by the counting lemmas in each block. -/
theorem tb_satisfies_o8 : SatisfiesO8 tbModel := by
  intro S hS v lam mu hlam hmu f hfS hf0
  rcases tb_frame_block hS with hSA | hSB
  · have key : ∀ lam : TBV → ZMod 3,
        IsFrameExpansion tbModel S v lam →
        tbBA v f = lam f * tbBA f f := by
      intro lam hexp
      obtain ⟨supp, hsupp, hlam0, hsum⟩ := hexp
      have hcountB := tb_countB_A hS hSA supp lam v
        (fun g hg => (hsupp g hg).1) hsum f hfS hf0
      by_cases hlam : lam f = 0
      · rw [hcountB, hlam]; simp
      · have hle : supp.count f ≤ 1 :=
          tb_count_le_one_A hS hSA supp lam v
            (fun g hg => (hsupp g hg).1) hsum f hfS hf0 hlam
        have hcount1 : supp.count f = 1 := by
          by_contra hc
          have h0 : supp.count f = 0 := by omega
          have hfmem : f ∉ supp := by
            rw [← List.count_eq_zero]
            exact h0
          exact hlam (hlam0 f hfmem)
        rw [hcountB, hcount1]
        simp
    have h1 := key lam hlam
    have h2 := key mu hmu
    rw [h1] at h2
    have hBne : tbBA f f ≠ 0 := by
      intro h0
      apply hf0
      apply tb_eq_zero
      have hfA : f.1.2 = 0 := hSA f hfS hf0
      have h1 : f.1.1 = 0 := bilinB_self_eq_zero 2 tb_nonsquare (by
        have htb : tbBA f f = bilinB 2 f.1.1 f.1.1 := rfl
        rw [htb] at h0
        exact h0)
      exact Prod.ext h1 hfA
    exact mul_right_cancel₀ hBne h2
  · have key : ∀ lam : TBV → ZMod 3,
        IsFrameExpansion tbModel S v lam →
        tbBB v f = lam f * tbBB f f := by
      intro lam hexp
      obtain ⟨supp, hsupp, hlam0, hsum⟩ := hexp
      have hcountB := tb_countB_B hS hSB supp lam v
        (fun g hg => (hsupp g hg).1) hsum f hfS hf0
      by_cases hlam : lam f = 0
      · rw [hcountB, hlam]; simp
      · have hle : supp.count f ≤ 1 :=
          tb_count_le_one_B hS hSB supp lam v
            (fun g hg => (hsupp g hg).1) hsum f hfS hf0 hlam
        have hcount1 : supp.count f = 1 := by
          by_contra hc
          have h0 : supp.count f = 0 := by omega
          have hfmem : f ∉ supp := by
            rw [← List.count_eq_zero]
            exact h0
          exact hlam (hlam0 f hfmem)
        rw [hcountB, hcount1]
        simp
    have h1 := key lam hlam
    have h2 := key mu hmu
    rw [h1] at h2
    have hBne : tbBB f f ≠ 0 := by
      intro h0
      apply hf0
      apply tb_eq_zero
      have hfB : f.1.1 = 0 := hSB f hfS hf0
      have h1 : f.1.2 = 0 := bilinB_self_eq_zero 2 tb_nonsquare (by
        have htb : tbBB f f = bilinB 2 f.1.2 f.1.2 := rfl
        rw [htb] at h0
        exact h0)
      exact Prod.ext hfB h1
    exact mul_right_cancel₀ hBne h2

/-- The two block-`A` frame elements. -/
def tbE1 : TBV := tbLiftA (1, 0)

def tbE2 : TBV := tbLiftA (0, 1)

/-- A block-`B` vector with no expansion over the block-`A` frame. -/
def tbW : TBV := tbLiftB (1, 0)

/-- `{0, e₁, e₂}` is a frame of the two-block model. -/
theorem tb_frameA : IsFrame tbModel {tbModel.zero, tbE1, tbE2} := by
  constructor
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact tbPerp_zero_left _
    · exact tbPerp_zero_left _
    · exact tbPerp_zero_right _
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))
    · exact tbPerp_zero_right _
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))
    · exact absurd rfl hxy
  · intro T hST hTpair
    apply Set.Subset.antisymm _ hST
    intro x hx
    have he1T : tbE1 ∈ T := hST (by simp)
    have he2T : tbE2 ∈ T := hST (by simp)
    by_cases hxe1 : x = tbE1
    · rw [hxe1]; simp
    · by_cases hxe2 : x = tbE2
      · rw [hxe2]; simp
      · have hp1 : tbModel.perp x tbE1 := hTpair x hx tbE1 he1T hxe1
        have hp2 : tbModel.perp x tbE2 := hTpair x hx tbE2 he2T hxe2
        have hx2 : x.1.2 = 0 := by
          rcases hp1 with h | h | h | h
          · rw [h]; rfl
          · exact absurd h (by decide)
          · exact h.1
          · exact absurd h.2.1 (by decide)
        have hx11 : x.1.1.1 = 0 := by
          rcases hp1 with h | h | h | h
          · have h11 : x.1.1 = 0 := by rw [h]; rfl
            rw [h11]; rfl
          · exact absurd h (by decide)
          · have hB : bilinB 2 x.1.1 (1, 0) = 0 := h.2.2
            have hcoord : bilinB 2 x.1.1 (1, 0) = x.1.1.1 := by simp [bilinB]
            rw [hcoord] at hB
            exact hB
          · have h11 : x.1.1 = 0 := h.1
            rw [h11]; rfl
        have hx12 : x.1.1.2 = 0 := by
          rcases hp2 with h | h | h | h
          · have h11 : x.1.1 = 0 := by rw [h]; rfl
            rw [h11]; rfl
          · exact absurd h (by decide)
          · have hB : bilinB 2 x.1.1 (0, 1) = 0 := h.2.2
            have hcoord : bilinB 2 x.1.1 (0, 1) = -(2 * x.1.1.2) := by
              simp [bilinB]
            rw [hcoord] at hB
            have h3 : (2 : ZMod 3) * x.1.1.2 = 0 := neg_eq_zero.mp hB
            rcases mul_eq_zero.mp h3 with h4 | h4
            · exact absurd h4 (by decide)
            · exact h4
          · have h11 : x.1.1 = 0 := h.1
            rw [h11]; rfl
        have hx0 : x = tbModel.zero :=
          tb_eq_zero (Prod.ext (Prod.ext hx11 hx12) hx2)
        rw [hx0]
        simp

/-- (O7) fails in the two-block model: the block-`B` vector `tbW`
has no expansion over the block-`A` frame `{0, e₁, e₂}`, since
every compatible sum of block-`A` terms stays in block `A`. -/
theorem tb_not_o7 : ¬ SatisfiesO7 tbModel := by
  intro h7
  obtain ⟨lam, supp, hsupp, hlam0, hsum⟩ :=
    h7 {tbModel.zero, tbE1, tbE2} tb_frameA tbW
  have htermsA : ∀ g ∈ supp.map (fun f => tbModel.smul (lam f) f), g.1.2 = 0 := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    have hfA : f.1.2 = 0 := by
      have hfm := (hsupp f hf).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfm
      rcases hfm with rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
    rw [tbModel_smul, tbSmul_A hfA]
  have hw2 : tbW.1.2 = 0 := tbSum_mem_A htermsA hsum
  exact (by decide : tbW.1.2 ≠ 0) hw2

-- (Step 3, proved: the two-block model of source note §6.1.
-- The statement is pinned to universe 0: as written, `OrthoSpace (ZMod 3)`
-- elaborated with an auto-bound universe variable, but the model lives in
-- `Type 0`.)
theorem o7_independent :
    ∃ O : OrthoSpace.{0, 0} (ZMod 3), SatisfiesO6 O ∧ SatisfiesO8 O ∧ ¬ SatisfiesO7 O :=
  ⟨tbModel, tb_satisfies_o6, tb_satisfies_o8, tb_not_o7⟩

/- Theorem 5.1 of the source note: (O8) is independent. The
3-element model `V = {0, a, b}` over `𝔽₂` with `a + b = a`
satisfies (O0)-(O7) with (O2*) but `a` has the two frame
expansions `(1, 0)` and `(1, 1)`. -/
/-- Perp of the 3-element model (source note §5): 0 with everything,
  a ⊥ b and b ⊥ a, nothing else among nonzero elements.
  Carrier `Fin 3`: 0 ↦ 0, 1 ↦ a, 2 ↦ b. -/
def perp3B (x y : Fin 3) : Bool :=
  x = 0 || y = 0 || (x = 1 && y = 2) || (x = 2 && y = 1)

def perp3 (x y : Fin 3) : Prop := perp3B x y = true

instance : ∀ x y : Fin 3, Decidable (perp3 x y) :=
  fun x y => inferInstanceAs (Decidable (perp3B x y = true))

/-- Addition of the 3-element model: 0 is the identity, a + b = b + a = a.
  The check script leaves a + a and b + b undefined (only ⊥-pairs are
  queried); the axioms constrain `add` only on ⊥-pairs, so we set
  a + a = a and b + b = b. -/
def add3 (x y : Fin 3) : Fin 3 :=
  if x = 0 then y
  else if y = 0 then x
  else if x = 1 ∧ y = 1 then 1
  else if x = 2 ∧ y = 2 then 2
  else 1

def smul3 (k : ZMod 2) (x : Fin 3) : Fin 3 := if k = 0 then 0 else x

/-- The 3-element model of source note §5 as an ortho-space. -/
def o8model : OrthoSpace (ZMod 2) where
  V := Fin 3
  zero := 0
  perp := perp3
  add := add3
  smul := smul3
  smul_one := by decide
  smul_mul := by decide
  smul_zero := by decide
  smul_zero' := by decide
  perp_symm := by decide
  perp_zero := by decide
  perp_irrefl := by decide
  add_comm := by decide
  add_zero := by decide
  add_assoc := by decide
  smul_perp := by decide
  smul_add := by decide

/-- Typeclass instances on the model's carrier (synthesis does not
  see through the `o8model.V` projection on its own). -/
instance : Fintype o8model.V := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq o8model.V := inferInstanceAs (DecidableEq (Fin 3))
instance : OfNat o8model.V 0 := ⟨(0 : Fin 3)⟩
instance : OfNat o8model.V 1 := ⟨(1 : Fin 3)⟩
instance : OfNat o8model.V 2 := ⟨(2 : Fin 3)⟩

theorem perp3_01 : perp3 0 1 := by decide
theorem perp3_02 : perp3 0 2 := by decide
theorem perp3_10 : perp3 1 0 := by decide
theorem perp3_12 : perp3 1 2 := by decide
theorem perp3_20 : perp3 2 0 := by decide
theorem perp3_21 : perp3 2 1 := by decide

/-- Distinct elements of `Fin 3` are compatible in the 3-element model. -/
theorem perp3_of_ne {x y : Fin 3} (h : x ≠ y) : perp3 x y := by
  -- Any one compatible pair proves any other by defeq: `perp3 x y`
  -- is `perp3B x y = true`, and `perp3B` computes to `true` for
  -- every pair of distinct elements.
  fin_cases x <;> fin_cases y <;>
    first | exact absurd rfl h | exact perp3_01

/-- The unique frame of the 3-element model is the whole space. -/
theorem o8_frame_univ : IsFrame o8model (Set.univ : Set (Fin 3)) := by
  constructor
  · intro x _ y _ hxy
    exact perp3_of_ne hxy
  · intro T hST _
    exact Set.eq_univ_of_univ_subset hST

/-- Every frame of the 3-element model contains a. -/
theorem o8_one_mem_frame {S : Set (Fin 3)} (hS : IsFrame o8model S) :
    (1 : Fin 3) ∈ S := by
  by_contra h1
  have hpair : ∀ x ∈ S ∪ {(1 : Fin 3)}, ∀ y ∈ S ∪ {(1 : Fin 3)},
      x ≠ y → o8model.perp x y := by
    intro x hx y hy hxy
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hS.1 x hx y hy hxy
    · -- x ∈ S, y = 1
      fin_cases x
      · exact perp3_01
      · exact absurd rfl hxy
      · exact perp3_21
    · -- x = 1, y ∈ S
      fin_cases y
      · exact perp3_10
      · exact absurd rfl hxy
      · exact perp3_12
    · exact absurd rfl hxy
  have hEq := hS.2 (S ∪ {(1 : Fin 3)}) Set.subset_union_left hpair
  have hmem : (1 : Fin 3) ∈ S ∪ {(1 : Fin 3)} :=
    Set.mem_union_right S (Set.mem_singleton _)
  have hmemS : (1 : Fin 3) ∈ S := hEq ▸ hmem
  exact h1 hmemS

/-- Every frame of the 3-element model contains b. -/
theorem o8_two_mem_frame {S : Set (Fin 3)} (hS : IsFrame o8model S) :
    (2 : Fin 3) ∈ S := by
  by_contra h2
  have hpair : ∀ x ∈ S ∪ {(2 : Fin 3)}, ∀ y ∈ S ∪ {(2 : Fin 3)},
      x ≠ y → o8model.perp x y := by
    intro x hx y hy hxy
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hS.1 x hx y hy hxy
    · -- x ∈ S, y = 2
      fin_cases x
      · exact perp3_02
      · exact perp3_12
      · exact absurd rfl hxy
    · -- x = 2, y ∈ S
      fin_cases y
      · exact perp3_20
      · exact perp3_21
      · exact absurd rfl hxy
    · exact absurd rfl hxy
  have hEq := hS.2 (S ∪ {(2 : Fin 3)}) Set.subset_union_left hpair
  have hmem : (2 : Fin 3) ∈ S ∪ {(2 : Fin 3)} :=
    Set.mem_union_right S (Set.mem_singleton _)
  have hmemS : (2 : Fin 3) ∈ S := hEq ▸ hmem
  exact h2 hmemS

theorem o8_satisfies_o7 : SatisfiesO7 o8model := by
  intro S hS v
  fin_cases v
  · exact ⟨fun _ => 0, [], by simp, by simp, IsSumOf.nil⟩
  · refine ⟨fun f => if f = 1 then 1 else 0, [1], ?_, ?_, ?_⟩
    · intro f hf
      have : f = 1 := List.mem_singleton.mp hf
      subst this
      exact ⟨o8_one_mem_frame hS, by decide⟩
    · intro f hf
      have : f ≠ 1 := by
        intro h
        exact hf (List.mem_singleton.mpr h)
      simp only [this, ite_false]
    · show IsSumOf o8model [o8model.smul (1 : ZMod 2) (1 : Fin 3)] (1 : Fin 3)
      exact IsSumOf.cons perp3_10 IsSumOf.nil
  · refine ⟨fun f => if f = 2 then 1 else 0, [2], ?_, ?_, ?_⟩
    · intro f hf
      have : f = 2 := List.mem_singleton.mp hf
      subst this
      exact ⟨o8_two_mem_frame hS, by decide⟩
    · intro f hf
      have : f ≠ 2 := by
        intro h
        exact hf (List.mem_singleton.mpr h)
      simp only [this, ite_false]
    · show IsSumOf o8model [o8model.smul (1 : ZMod 2) (2 : Fin 3)] (2 : Fin 3)
      exact IsSumOf.cons perp3_20 IsSumOf.nil

theorem o8_not_o8 : ¬ SatisfiesO8 o8model := by
  intro h8
  -- Two expansions of a = 1 over the frame univ, differing at b = 2.
  have hexp1 : IsFrameExpansion o8model (Set.univ : Set (Fin 3)) 1
      (fun f => if f = 1 then (1 : ZMod 2) else 0) := by
    refine ⟨[1], ?_, ?_, ?_⟩
    · intro f hf
      have : f = 1 := List.mem_singleton.mp hf
      subst this
      exact ⟨Set.mem_univ _, by decide⟩
    · intro f hf
      have : f ≠ 1 := by
        intro h
        exact hf (List.mem_singleton.mpr h)
      simp only [this, ite_false]
    · show IsSumOf o8model [o8model.smul (1 : ZMod 2) (1 : Fin 3)] (1 : Fin 3)
      exact IsSumOf.cons perp3_10 IsSumOf.nil
  have hexp2 : IsFrameExpansion o8model (Set.univ : Set (Fin 3)) 1
      (fun f => if f = 1 then (1 : ZMod 2) else if f = 2 then 1 else 0) := by
    refine ⟨[1, 2], ?_, ?_, ?_⟩
    · intro f hf
      have hdis : f = 1 ∨ f = 2 := by
        have h1 := List.mem_cons.mp hf
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      rcases hdis with rfl | rfl
      · exact ⟨Set.mem_univ _, by decide⟩
      · exact ⟨Set.mem_univ _, by decide⟩
    · intro f hf
      have hf1 : f ≠ 1 := by
        intro h
        exact hf (List.mem_cons.mpr (Or.inl h))
      have hf2 : f ≠ 2 := by
        intro h
        exact hf (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h)))
      simp only [hf1, hf2, ite_false]
    · show IsSumOf o8model [o8model.smul (1 : ZMod 2) (1 : Fin 3), o8model.smul (1 : ZMod 2) (2 : Fin 3)] (1 : Fin 3)
      exact IsSumOf.cons perp3_12 (IsSumOf.cons perp3_20 IsSumOf.nil)
  have heq := h8 Set.univ o8_frame_univ 1 _ _ hexp1 hexp2 2 (Set.mem_univ _)
    (by decide)
  -- lam₁ 2 = 0, lam₂ 2 = 1.
  have hne : (2 : o8model.V) ≠ 1 := by decide
  simp only [hne, ite_false] at heq
  exact zero_ne_one heq

theorem o8_independent :
    ∃ O : OrthoSpace.{0, 0} (ZMod 2), SatisfiesO7 O ∧ ¬ SatisfiesO8 O :=
  -- (Step 3, proved: the 3-element model of source note §5, with
  -- a + b = a. The statement is pinned to universe 0: as written,
  -- `OrthoSpace (ZMod 2)` elaborated with an auto-bound universe
  -- variable, but the model lives in `Type 0`.)
  ⟨o8model, o8_satisfies_o7, o8_not_o8⟩

/-- Definition 10.1 of the source note (corrected): an ortho-linear
map is homogeneous, `⊥`-preserving, and additive on compatible
pairs. Additivity is independent of the first two clauses
(Prop. 10.3, tripling map). -/
def IsOrthoLinear {F : Type*} [Field F] (O P : OrthoSpace F) (f : O.V → P.V) : Prop :=
  (∀ a x, f (O.smul a x) = P.smul a (f x)) ∧
  (∀ x y, O.perp x y → P.perp (f x) (f y)) ∧
  (∀ x y, O.perp x y → f (O.add x y) = P.add (f x) (f y))

/-- Theorem 10.4 of the source note: an ortho-linear map is
determined by its values on any frame — here as the statement
that `f` of a compatible sum is the compatible sum of the `f`-values. -/
theorem ortho_linear_determined {F : Type*} [Field F] {O P : OrthoSpace F}
    {f : O.V → P.V} (hf : IsOrthoLinear O P f) {xs : List O.V} {w : O.V}
    (hsum : IsSumOf O xs w) :
    ∃ ys : List P.V, IsSumOf P ys (f w) ∧ ys = xs.map f := by
  induction hsum with
  | nil =>
    have h0 : f O.zero = P.zero := by
      have h := hf.1 0 O.zero
      rw [O.smul_zero, P.smul_zero] at h
      exact h
    refine ⟨[], ?_, rfl⟩
    rw [h0]
    exact IsSumOf.nil
  | @cons x xs w hperp _ ih =>
    obtain ⟨ys, hys, rys⟩ := ih
    refine ⟨f x :: ys, ?_, by simp [rys]⟩
    rw [hf.2.2 _ _ hperp]
    exact IsSumOf.cons (hf.2.1 _ _ hperp) hys

/-- Proposition 10.5 of the source note: pairwise-orthogonal frame
images do not suffice for an ortho-linear map to exist. In `ℂ²`,
`f(e₁) = e₁`, `f(e₂) = 2e₂` are pairwise orthogonal, yet no
ortho-linear map takes these values (forced values on `e₁+e₂`
and `e₁-e₂` are not orthogonal: their inner product is `1 - 4`). -/
theorem frame_images_insufficient :
    ¬ ∃ f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      IsOrthoLinear (hilbertOrthoSpace (H := EuclideanSpace ℂ (Fin 2)))
        (hilbertOrthoSpace (H := EuclideanSpace ℂ (Fin 2))) f ∧
      f (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      f (EuclideanSpace.single 1 1) = 2 • EuclideanSpace.single 1 1 := by
  -- (Step 2, proved: the forced values on e₁ ± e₂ have inner product
  -- 1 − 4 = −3 ≠ 0, so they are not orthogonal, contradicting
  -- ⊥-preservation. The source note states it over `ℝ²`; the same
  -- computation works over `ℂ²`.)
  rintro ⟨f, hf, hf1, hf2⟩
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1 with he₁
  set e₂ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1 with he₂
  have h12 : inner ℂ e₁ e₂ = 0 := by
    simp [he₁, he₂, EuclideanSpace.single, PiLp.inner_apply]
  have h21 : inner ℂ e₂ e₁ = 0 := by
    simp [he₁, he₂, EuclideanSpace.single, PiLp.inner_apply]
  have h11 : inner ℂ e₁ e₁ = 1 := by
    simp [he₁, EuclideanSpace.single]
  have h22 : inner ℂ e₂ e₂ = 1 := by
    simp [he₂, EuclideanSpace.single]
  have hperp12 : (hilbertOrthoSpace (H := EuclideanSpace ℂ (Fin 2))).perp e₁ e₂ := h12
  have hperp1n : (hilbertOrthoSpace (H := EuclideanSpace ℂ (Fin 2))).perp e₁ (-e₂) := by
    show inner ℂ e₁ (-e₂) = 0
    rw [inner_neg_right, h12]; simp
  have hperp_pm : (hilbertOrthoSpace (H := EuclideanSpace ℂ (Fin 2))).perp
      (e₁ + e₂) (e₁ - e₂) := by
    show inner ℂ (e₁ + e₂) (e₁ - e₂) = 0
    rw [inner_add_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]
    norm_num
  have hsum : f (e₁ + e₂) = e₁ + 2 • e₂ := by
    have h := hf.2.2 e₁ e₂ hperp12
    rw [hf1, hf2] at h
    exact h
  have hdiff : f (e₁ - e₂) = e₁ - 2 • e₂ := by
    have h := hf.2.2 e₁ (-e₂) hperp1n
    have hneg : f (-e₂) = -(2 • e₂) := by
      have hh : f ((-1 : ℂ) • e₂) = (-1 : ℂ) • f e₂ := hf.1 (-1) e₂
      rw [neg_one_smul, hf2, neg_one_smul] at hh
      exact hh
    rw [hf1, hneg] at h
    have h2 : f (e₁ + -e₂) = e₁ + -(2 • e₂) := h
    simp only [← sub_eq_add_neg] at h2
    exact h2
  have hcontra := hf.2.1 (e₁ + e₂) (e₁ - e₂) hperp_pm
  rw [hsum, hdiff] at hcontra
  have hval : inner ℂ (e₁ + 2 • e₂) (e₁ - 2 • e₂) = -3 := by
    -- Note: `2 • e₂` elaborates as ℕ-nsmul, not ℂ-smul; convert first.
    rw [← Nat.cast_smul_eq_nsmul ℂ (2 : ℕ) e₂]
    push_cast
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left,
      h11, h12, h21, h22]
    simp only [Complex.conj_ofNat]
    norm_num
  have hcontra' : inner ℂ (e₁ + 2 • e₂) (e₁ - 2 • e₂) = 0 := hcontra
  rw [hval] at hcontra'
  norm_num at hcontra'

end OrthoSpacesBase
