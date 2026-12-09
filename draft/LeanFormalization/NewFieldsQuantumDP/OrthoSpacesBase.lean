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

/-- Theorem 3.2 of the source note: the frames of a Hilbert space
are exactly `{0} ∪ E'` where `E'` is obtained from a maximal
orthonormal set `E` by replacing each `e ∈ E` by a non-zero scalar
multiple; hence (O6) holds and `dim H` is the Hilbert dimension. -/
theorem hilbert_frames {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set H) :
    IsFrame (hilbertOrthoSpace (H := H)) S ↔
      ∃ E : Set H, (∀ e ∈ E, ‖e‖ = 1) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0) ∧
        (∀ u : H, (∀ e ∈ E, inner ℂ u e = 0) → u = 0) ∧
        S = {0} ∪ {v | ∃ e ∈ E, ∃ c : ℂ, c ≠ 0 ∧ v = c • e} := by
  sorry -- TODO (step 2): needs Mathlib orthonormal-basis theory (all maximal orthonormal sets have the same cardinality, countable-support argument).

/-- Proposition 3.3 of the source note: (O7) holds in finite
dimensions and fails in infinite dimensions (for finite sums);
(O8) holds in all dimensions. -/
theorem hilbert_o7_o8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    SatisfiesO8 (hilbertOrthoSpace (H := H)) ∧
      (FiniteDimensional ℂ H → SatisfiesO7 (hilbertOrthoSpace (H := H))) ∧
      (¬ FiniteDimensional ℂ H →
        ¬ SatisfiesO7 (hilbertOrthoSpace (H := H))) := by
  sorry -- TODO (step 2): (O8) by inner product with a frame element; (O7) finite case by the Fourier expansion, infinite case by a vector of infinite support (e.g. `∑ 2⁻ⁿ eₙ`).

/-- Theorem 4.3 of the source note: for every odd prime power `q`
and every non-square `a ∈ 𝔽_q`, `(𝔽_q², B)` with
`B(x,y) = x₁y₁ - a·x₂y₂` is an ortho-space satisfying (O0)-(O8)
with (O2*), finite, non-total, of dimension 2. -/
theorem bilinear_finite_model (q : ℕ) [Fact (Nat.Prime q)] (a : ZMod q)
    (ha : ¬ IsSquare a) :
    ∃ O : OrthoSpace (ZMod q), SatisfiesO6 O ∧ SatisfiesO7 O ∧ SatisfiesO8 O := by
  sorry -- TODO (step 2): build the bilinear-form model; `B` is anisotropic since `a` is a non-square, so (O1) holds; frames are orthogonal pairs.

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

/-- Theorem 6.1 of the source note: (O7) is independent. The
two-block model (two copies of the `𝔽₃²` bilinear model identified
at `0`) satisfies (O1)-(O6), (O2*), (O8) but not (O7). -/
theorem o7_independent :
    ∃ O : OrthoSpace (ZMod 3), SatisfiesO6 O ∧ SatisfiesO8 O ∧ ¬ SatisfiesO7 O := by
  sorry -- TODO (step 2): the two-block model (17 elements, 16 frames); a block-`B` vector has no expansion w.r.t. a block-`A` frame.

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
