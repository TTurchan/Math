import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Nat.Factorial.Basic
open scoped Nat

/-
  Wigner rigidity for ortho-spaces (BACKLOG rank 11).

  Source: `new-fields/analysis-ortho-wigner-summary.md` (coordinator's
  summary of workstreams W1-W4).
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): Uhlhorn's theorem
  (BACKLOG/ROADMAP rank 15) — a bijection of rays preserving
  orthogonality in both directions in dimension ≥ 3 is induced by a
  unitary or antiunitary — plus the finite-model enumeration
  framework (twin reduction, `PGL`-stabiliser counting) for the
  census parts. No ortho-space material exists in Mathlib; the
  axioms (O0)-(O8) are built here as a local structure (see
  `OrthoSpacesBase.lean` for the full base theory; this file is
  self-contained and does not import it).

  Headline (W1 Thm 3.4): in Hilbert space of dimension ≥ 3, a
  bijective homogeneous `⊥`-automorphism is exactly
  `f(x) = ν([x]) • U(x)` with `U` unitary and `ν` an arbitrary
  raywise scalar, so ortho-linearity holds iff `ν` is constant:
  `⊥` cannot see norms, cannot see addition, cannot distinguish
  twin lines. Rigidity survives at the ray level (Wigner's theorem,
  the ortho-analogue of the fundamental theorem of projective
  geometry). 0 rigid models in all censuses: `𝔽₂⁴` 0/315,
  `𝔽₃³` 0/520, `𝔽₃⁴` 0/72,280; largest Wigner gap ~1.8×10⁸⁶.
-/

namespace WignerRigidity

/-- Minimal ortho-space structure (axioms (O0)-(O4) with (D);
see `OrthoSpacesBase.lean` for the full base theory with
(O6)-(O8) as separate predicates). -/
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

/-- A `⊥`-automorphism: a bijection preserving `⊥` in both directions. -/
def IsPerpAutomorphism {F : Type*} [Field F] (O : OrthoSpace F) (f : O.V → O.V) : Prop :=
  Function.Bijective f ∧ ∀ x y : O.V, O.perp x y ↔ O.perp (f x) (f y)

/-- Homogeneity: `f (λx) = λ f(x)` for all scalars. -/
-- (Step 2: stated for `f : O.V → P.V`, since `IsOrthoLinear` below
-- is between two spaces; the draft's single-space version did not
-- apply there.)
def IsHomogeneous {F : Type*} [Field F] (O P : OrthoSpace F) (f : O.V → P.V) : Prop :=
  ∀ (a : F) (x : O.V), f (O.smul a x) = P.smul a (f x)

/-- Ortho-linearity (Def. 10.1 of the base note): homogeneity,
`⊥`-preservation, and additivity on compatible pairs. -/
def IsOrthoLinear {F : Type*} [Field F] (O P : OrthoSpace F) (f : O.V → P.V) : Prop :=
  IsHomogeneous O P f ∧
  (∀ x y, O.perp x y → P.perp (f x) (f y)) ∧
  (∀ x y, O.perp x y → f (O.add x y) = P.add (f x) (f y))

/-- A model is rigid if every bijective homogeneous `⊥`-automorphism
of it is ortho-linear. -/
def IsRigidModel {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ f : O.V → O.V, IsPerpAutomorphism O f → IsHomogeneous O O f →
    IsOrthoLinear O O f

/-- W1 Theorem 3.4 (main theorem): in Hilbert space of dimension
≥ 3, a bijective homogeneous `⊥`-automorphism is exactly
`f(x) = ν([x]) • U(x)` with `U` unitary and `ν` an arbitrary
raywise scalar (constant on each ray, never zero). So bijectivity
+ homogeneity + `⊥` both ways does NOT force ortho-linearity in
any dimension ≥ 2. -/
theorem wigner_vector_level {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    {f : H → H} (hbij : Function.Bijective f)
    (hhom : ∀ (c : ℂ) (x : H), f (c • x) = c • f x)
    (hperp : ∀ x y : H, inner ℂ x y = 0 ↔ inner ℂ (f x) (f y) = 0) :
    ∃ (U : H ≃ₗᵢ[ℂ] H) (ν : H → ℂ),
      (∀ x, ν x ≠ 0) ∧
      (∀ (c : ℂ) (x : H), c ≠ 0 → ν (c • x) = ν x) ∧
      ∀ x, f x = ν x • U x := by
  sorry -- TODO (step 2): first missing lemma is Uhlhorn's theorem (a ray bijection preserving orthogonality both ways is induced by a unitary/antiunitary); the raywise scalar `ν` is then extracted from `f` against `U`.

/-- The original statement of W1 Theorem 3.4, second half, is
  FALSE as stated: the raywise scalar at `0` is invisible to
  additivity. Take `f = id`, `U = id`, `ν x = 2` at `x = 0` and
  `ν x = 1` elsewhere: every hypothesis holds (`f` is additive
  since it is the identity), but `ν` is not constant
  (`ν 0 = 2 ≠ 1 = ν 1`). -/
theorem wigner_ortho_linear_iff_counterexample :
    ∃ (f : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
      (U : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3))
      (ν : EuclideanSpace ℂ (Fin 3) → ℂ),
      Function.Bijective f ∧
      (∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 3)), f (c • x) = c • f x) ∧
      (∀ x y : EuclideanSpace ℂ (Fin 3),
        inner ℂ x y = 0 ↔ inner ℂ (f x) (f y) = 0) ∧
      (∀ x, ν x ≠ 0) ∧
      (∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 3)), c ≠ 0 → ν (c • x) = ν x) ∧
      (∀ x, f x = ν x • U x) ∧
      (∀ x y : EuclideanSpace ℂ (Fin 3), f (x + y) = f x + f y) ∧
      ¬ (∃ c : ℂ, ∀ x, ν x = c) := by
  refine ⟨id, LinearIsometryEquiv.refl ℂ _,
    fun x => if x = 0 then 2 else 1,
    Function.bijective_id, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c x; rfl
  · intro x y; exact Iff.rfl
  · intro x
    by_cases hx : x = 0 <;> simp [hx]
  · intro c x hc
    by_cases hx : x = 0
    · simp [hx]
    · have hcx : c • x ≠ 0 := smul_ne_zero hc hx
      simp [hx, hcx]
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  · intro x y; rfl
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have hne : EuclideanSpace.single (0 : Fin 3) (1 : ℂ) ≠ 0 := by
      simp [EuclideanSpace.single, PiLp.single_eq_zero_iff]
    have h1 := hc (EuclideanSpace.single 0 1)
    simp [hne] at h1
    simp at h0
    rw [← h0] at h1
    norm_num at h1

/-- W1 Theorem 3.4, second half, repaired: additivity of `f`
  forces the raywise scalar `ν` to be constant on *nonzero*
  vectors (the original conclusion — constant on all vectors —
  is false, see `wigner_ortho_linear_iff_counterexample`). -/
theorem wigner_ortho_linear_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    {f : H → H} (hbij : Function.Bijective f)
    (hhom : ∀ (c : ℂ) (x : H), f (c • x) = c • f x)
    (hperp : ∀ x y : H, inner ℂ x y = 0 ↔ inner ℂ (f x) (f y) = 0)
    (U : H ≃ₗᵢ[ℂ] H) (ν : H → ℂ)
    (hν0 : ∀ x, ν x ≠ 0)
    (hνray : ∀ (c : ℂ) (x : H), c ≠ 0 → ν (c • x) = ν x)
    (hf : ∀ x, f x = ν x • U x) :
    (∀ x y : H, f (x + y) = f x + f y) ↔
      (∃ c : ℂ, ∀ x, x ≠ 0 → ν x = c) := by
  constructor
  · intro hadd
    have hpos : 0 < Module.finrank ℂ H := by omega
    have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    refine ⟨ν z, fun x hx0 => ?_⟩
    by_cases hdep : ∃ c : ℂ, x = c • z
    · obtain ⟨c, hc⟩ := hdep
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hc
        exact hx0 hc
      rw [hc]
      exact hνray c z hc0
    · have hdep' : ∀ a : ℂ, a • x ≠ z := by
        intro a ha
        by_cases ha0 : a = 0
        · subst ha0
          simp at ha
          exact hz ha.symm
        · exact hdep ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
      have hxz : LinearIndependent ℂ ![x, z] :=
        (LinearIndependent.pair_iff' hx0).mpr hdep'
      have hUxz : LinearIndependent ℂ ![U x, U z] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        have h2 : s • x + t • z = 0 := by
          have h3 := congrArg (fun w => U.symm w) hst
          simpa [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply] using h3
        exact (LinearIndependent.pair_iff.mp hxz) s t h2
      have haddxz := hadd x z
      simp only [hf] at haddxz
      rw [map_add, smul_add] at haddxz
      have key : (ν (x + z) - ν x) • U x + (ν (x + z) - ν z) • U z = 0 := by
        rw [sub_smul, sub_smul]
        have hrw : (ν (x + z) • U x - ν x • U x) + (ν (x + z) • U z - ν z • U z)
            = (ν (x + z) • U x + ν (x + z) • U z) - (ν x • U x + ν z • U z) := by
          abel
        rw [hrw, haddxz, sub_self]
      obtain ⟨h1, h2⟩ := (LinearIndependent.pair_iff.mp hUxz) _ _ key
      have e1 : ν (x + z) = ν x := sub_eq_zero.mp h1
      have e2 : ν (x + z) = ν z := sub_eq_zero.mp h2
      rw [← e1, e2]
  · rintro ⟨c, hc⟩
    intro x y
    rw [hf, hf, hf, map_add]
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · by_cases hy0 : y = 0
      · subst hy0
        simp
      · by_cases hxy0 : x + y = 0
        · have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy0
          subst hyx
          have hnu : ν (-x) = ν x := by
            have hneg : (-x : H) = (-1 : ℂ) • x := by rw [neg_one_smul]
            rw [hneg, hνray (-1) x (by norm_num)]
          rw [add_neg_cancel, map_neg, hnu]
          simp
        · rw [smul_add, hc _ hxy0, hc _ hx0, hc _ hy0]

-- W1 Theorem 2.1: dimension 2 has no rigidity. A
-- pairing-preserving line bijection plus an arbitrary bijection per
-- line gives bijective homogeneous `⊥`-automorphisms that are not
-- ortho-linear; the scale-jump map is the minimal example.
/-- The scale-jump map on `ℂ²`: double the `e₁`-axis, fix every
  other ray. It is a bijective homogeneous `⊥`-automorphism that
  is not additive (source note W1 Thm 2.1). -/
noncomputable def scaleJump (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  if x 1 = 0 then (2 : ℂ) • x else x

noncomputable def scaleJumpInv (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  if x 1 = 0 then (1 / 2 : ℂ) • x else x

theorem scaleJump_bijective : Function.Bijective scaleJump := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨scaleJumpInv, ?_, ?_⟩
  · intro x
    by_cases hx : x 1 = 0
    · have h1 : ((2 : ℂ) • x) 1 = 0 := by simp [hx]
      simp only [scaleJump, hx, ite_true, scaleJumpInv, h1, ite_true]
      rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    · simp only [scaleJump, hx, ite_false, scaleJumpInv, hx, ite_false]
  · intro x
    by_cases hx : x 1 = 0
    · have h1 : ((1 / 2 : ℂ) • x) 1 = 0 := by simp [hx]
      simp only [scaleJumpInv, hx, ite_true, scaleJump, h1, ite_true]
      rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    · simp only [scaleJumpInv, hx, ite_false, scaleJump, hx, ite_false]

theorem scaleJump_homogeneous :
    ∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 2)),
      scaleJump (c • x) = c • scaleJump x := by
  intro c x
  by_cases hx : x 1 = 0
  · have h1 : (c • x) 1 = 0 := by simp [hx]
    simp only [scaleJump, h1, ite_true, hx, ite_true]
    rw [smul_smul, smul_smul, mul_comm (2 : ℂ) c]
  · by_cases hc : c = 0
    · subst hc
      simp [scaleJump]
    · have h1 : (c • x) 1 ≠ 0 :=
        mul_ne_zero hc hx
      simp only [scaleJump, h1, ite_false, hx, ite_false]

theorem scaleJump_perp :
    ∀ x y : EuclideanSpace ℂ (Fin 2),
      inner ℂ x y = 0 ↔ inner ℂ (scaleJump x) (scaleJump y) = 0 := by
  intro x y
  by_cases hx : x 1 = 0 <;> by_cases hy : y 1 = 0 <;>
    simp [scaleJump, hx, hy, inner_smul_left, inner_smul_right]

theorem dim_two_no_rigidity :
    ∃ f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      Function.Bijective f ∧
      (∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 2)), f (c • x) = c • f x) ∧
      (∀ x y : EuclideanSpace ℂ (Fin 2),
        inner ℂ x y = 0 ↔ inner ℂ (f x) (f y) = 0) ∧
      ¬ ∀ x y : EuclideanSpace ℂ (Fin 2), f (x + y) = f x + f y := by
  refine ⟨scaleJump, scaleJump_bijective, scaleJump_homogeneous,
    scaleJump_perp, ?_⟩
  intro hadd
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1 with he₁
  set e₂ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1 with he₂
  have h := hadd e₁ e₂
  have he₁1 : e₁ 1 = 0 := by simp [he₁, EuclideanSpace.single]
  have he₂1 : e₂ 1 ≠ 0 := by simp [he₂, EuclideanSpace.single]
  have hsum1 : (e₁ + e₂) 1 ≠ 0 := by
    simp [Pi.add_apply, he₁, he₂, EuclideanSpace.single]
  simp only [scaleJump, hsum1, ite_false, he₁1, ite_true, he₂1, ite_false] at h
  -- h : e₁ + e₂ = 2 • e₁ + e₂, so e₁ = 2 • e₁, contradicting e₁ 0 = 1.
  have hcancel : e₁ = (2 : ℂ) • e₁ := by
    have := add_right_cancel h
    exact this
  have h0 := congrArg (inner ℂ e₁) hcancel
  simp [he₁, EuclideanSpace.single, inner_smul_right] at h0


/-- The ray-doubling map on `ℂ³`: double the `e₁`-ray, fix every
  other vector. It is bijective, homogeneous and `⊥`-preserving,
  but equals no (anti)linear map — the separating example that
  kills the exact-equality form of `wigner_ray_level` (compare
  the `scaleJump` map in dimension 2). -/
noncomputable def rayDouble (x : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  if x 1 = 0 ∧ x 2 = 0 then (2 : ℂ) • x else x

noncomputable def rayHalf (x : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  if x 1 = 0 ∧ x 2 = 0 then (1 / 2 : ℂ) • x else x

theorem rayDouble_of_mem {x : EuclideanSpace ℂ (Fin 3)}
    (hx : x 1 = 0 ∧ x 2 = 0) : rayDouble x = (2 : ℂ) • x := by
  simp [rayDouble, hx]

theorem rayDouble_of_not_mem {x : EuclideanSpace ℂ (Fin 3)}
    (hx : ¬ (x 1 = 0 ∧ x 2 = 0)) : rayDouble x = x := by
  simp [rayDouble, hx]

theorem rayHalf_of_mem {x : EuclideanSpace ℂ (Fin 3)}
    (hx : x 1 = 0 ∧ x 2 = 0) : rayHalf x = (1 / 2 : ℂ) • x := by
  simp [rayHalf, hx]

theorem rayHalf_of_not_mem {x : EuclideanSpace ℂ (Fin 3)}
    (hx : ¬ (x 1 = 0 ∧ x 2 = 0)) : rayHalf x = x := by
  simp [rayHalf, hx]

theorem rayDouble_bijective : Function.Bijective rayDouble := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨rayHalf, ?_, ?_⟩
  · intro x
    by_cases hx : x 1 = 0 ∧ x 2 = 0
    · have h1 : ((2 : ℂ) • x) 1 = 0 ∧ ((2 : ℂ) • x) 2 = 0 := by
        constructor <;> simp [hx.1, hx.2]
      rw [rayDouble_of_mem hx, rayHalf_of_mem h1, smul_smul,
        show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    · rw [rayDouble_of_not_mem hx, rayHalf_of_not_mem hx]
  · intro x
    by_cases hx : x 1 = 0 ∧ x 2 = 0
    · have h1 : ((1 / 2 : ℂ) • x) 1 = 0 ∧ ((1 / 2 : ℂ) • x) 2 = 0 := by
        constructor <;> simp [hx.1, hx.2]
      rw [rayHalf_of_mem hx, rayDouble_of_mem h1, smul_smul,
        show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    · rw [rayHalf_of_not_mem hx, rayDouble_of_not_mem hx]

theorem rayDouble_homogeneous :
    ∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 3)),
      rayDouble (c • x) = c • rayDouble x := by
  intro c x
  by_cases hx : x 1 = 0 ∧ x 2 = 0
  · have h1 : (c • x) 1 = 0 ∧ (c • x) 2 = 0 := by
      constructor <;> simp [hx.1, hx.2]
    rw [rayDouble_of_mem h1, rayDouble_of_mem hx, smul_smul, smul_smul,
      mul_comm (2 : ℂ) c]
  · by_cases hc : c = 0
    · subst hc
      simp [rayDouble]
    · have h1 : ¬ ((c • x) 1 = 0 ∧ (c • x) 2 = 0) := by
        intro h
        apply hx
        have e1 : c * x 1 = 0 := by simpa using h.1
        have e2 : c * x 2 = 0 := by simpa using h.2
        exact ⟨(mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc⟩
      rw [rayDouble_of_not_mem h1, rayDouble_of_not_mem hx]

theorem rayDouble_perp :
    ∀ x y : EuclideanSpace ℂ (Fin 3),
      inner ℂ x y = 0 ↔ inner ℂ (rayDouble x) (rayDouble y) = 0 := by
  intro x y
  by_cases hx : x 1 = 0 ∧ x 2 = 0 <;> by_cases hy : y 1 = 0 ∧ y 2 = 0 <;>
    simp [rayDouble, hx, hy, inner_smul_left, inner_smul_right]

/-- The intended reading of `wigner_ray_level` is FALSE, even
  with homogeneity: the ray-doubling map is a bijective
  homogeneous `⊥`-automorphism of `ℂ³` that equals no unitary
  and no antiunitary. (So a homogeneity hypothesis alone does
  not repair the original statement; the honest restatement
  below allows a raywise scalar.) -/
theorem wigner_ray_level_counterexample :
    ∃ σ : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3),
      Function.Bijective σ ∧
      (∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 3)), σ (c • x) = c • σ x) ∧
      (∀ x y : EuclideanSpace ℂ (Fin 3),
        inner ℂ x y = 0 ↔ inner ℂ (σ x) (σ y) = 0) ∧
      ¬ (∃ U' : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3),
          ∀ x, σ x = U' x) ∧
      ¬ (∃ U' : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 3),
          ∀ x, σ x = U' x) := by
  refine ⟨rayDouble, rayDouble_bijective, rayDouble_homogeneous,
    rayDouble_perp, ?_, ?_⟩
  · rintro ⟨U', hU'⟩
    set e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 with he₁
    set e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1 with he₂
    have he₁1 : e₁ 1 = 0 := by simp [he₁, EuclideanSpace.single]
    have he₁2 : e₁ 2 = 0 := by simp [he₁, EuclideanSpace.single]
    have he₂1 : e₂ 1 ≠ 0 := by simp [he₂, EuclideanSpace.single]
    have hsum1 : (e₁ + e₂) 1 ≠ 0 := by
      simp [he₁, he₂, EuclideanSpace.single]
    have hd1 : rayDouble e₁ = (2 : ℂ) • e₁ :=
      rayDouble_of_mem ⟨he₁1, he₁2⟩
    have hd2 : rayDouble e₂ = e₂ := by
      apply rayDouble_of_not_mem
      intro h
      exact he₂1 h.1
    have hds : rayDouble (e₁ + e₂) = e₁ + e₂ := by
      apply rayDouble_of_not_mem
      intro h
      exact hsum1 h.1
    have hUadd := map_add U' e₁ e₂
    rw [← hU' (e₁ + e₂), hds, ← hU' e₁, hd1, ← hU' e₂, hd2] at hUadd
    have hcancel : e₁ = (2 : ℂ) • e₁ := add_right_cancel hUadd
    have h0 := congrArg (inner ℂ e₁) hcancel
    simp [he₁, EuclideanSpace.single, inner_smul_right] at h0
  · rintro ⟨U', hU'⟩
    set e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 with he₁
    set e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1 with he₂
    have he₁1 : e₁ 1 = 0 := by simp [he₁, EuclideanSpace.single]
    have he₁2 : e₁ 2 = 0 := by simp [he₁, EuclideanSpace.single]
    have he₂1 : e₂ 1 ≠ 0 := by simp [he₂, EuclideanSpace.single]
    have hsum1 : (e₁ + e₂) 1 ≠ 0 := by
      simp [he₁, he₂, EuclideanSpace.single]
    have hd1 : rayDouble e₁ = (2 : ℂ) • e₁ :=
      rayDouble_of_mem ⟨he₁1, he₁2⟩
    have hd2 : rayDouble e₂ = e₂ := by
      apply rayDouble_of_not_mem
      intro h
      exact he₂1 h.1
    have hds : rayDouble (e₁ + e₂) = e₁ + e₂ := by
      apply rayDouble_of_not_mem
      intro h
      exact hsum1 h.1
    have hUadd := map_add U' e₁ e₂
    rw [← hU' (e₁ + e₂), hds, ← hU' e₁, hd1, ← hU' e₂, hd2] at hUadd
    have hcancel : e₁ = (2 : ℂ) • e₁ := add_right_cancel hUadd
    have h0 := congrArg (inner ℂ e₁) hcancel
    simp [he₁, EuclideanSpace.single, inner_smul_right] at h0

/-- W3 Theorem 1.4 / Wigner's theorem at ray level, RESTATED
  (wave 21): the original statement was FALSE as stated, in two
  ways. First, its conclusion did not mention `σ` at all, so it
  was vacuously true (any `U` witnesses it). Second, the intended
  reading — that `σ` itself equals a unitary or antiunitary — is
  false, and adding a homogeneity hypothesis does NOT repair it:
  `wigner_ray_level_counterexample` (the ray-doubling map) is
  bijective, homogeneous and `⊥`-preserving in dimension 3, but
  equals no (anti)linear map. The true ray-level statement is
  that `σ` agrees with a unitary or antiunitary up to a raywise
  scalar `ν`: homogeneity is what makes `σ` descend to rays at
  all, and Uhlhorn's theorem says the induced ray map is induced
  by a unitary/antiunitary. -/
theorem wigner_ray_level {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    {σ : H → H} (hbij : Function.Bijective σ)
    (hhom : ∀ (c : ℂ) (x : H), σ (c • x) = c • σ x)
    (hperp : ∀ x y : H, inner ℂ x y = 0 ↔ inner ℂ (σ x) (σ y) = 0) :
    ∃ (ν : H → ℂ),
      (∀ x, ν x ≠ 0) ∧
      ((∃ U' : H ≃ₗᵢ[ℂ] H, ∀ x, σ x = ν x • U' x) ∨
        (∃ U' : H ≃ₗᵢ⋆[ℂ] H, ∀ x, σ x = ν x • U' x)) := by
  sorry -- TODO (step 2): Uhlhorn's theorem (not in Mathlib): a ⊥-bijection of rays in dimension ≥ 3 is induced by a unitary/antiunitary; the raywise scalar ν is then extracted from σ against U'. The exact-equality form (σ = U') is FALSE — see wigner_ray_level_counterexample.

/-- W2 Theorem 2 (twin reduction): `|Aut(Γ)| = (∏ t_C!) · |Aut_w(Γ~)|`
— the naive wreath formula is wrong. The C₄ blow-up is the
separating example: wreath gives 10,368, the correct count is
`6!·6!·2 = 1,036,800`, because fibres merge into twin classes.
The full reduction theorem needs the line-graph / twin-class
framework for finite ortho-models, which does not exist in
Mathlib; the exact C₄ arithmetic is recorded here. -/
theorem twin_reduction_c4_example : 6 ! * 6 ! * 2 = 1036800 := by
  norm_num

-- W2: largest Wigner gap ~1.8×10⁸⁶ (the `𝔽₃⁴` cone/star gap; the
-- exact integer is quoted in the source summary). Recorded here as a
-- comment-level datum: the gap is the ratio of `|Aut(Γ)|` to the
-- ortho-linear (semilinear) count, and its exact value is a
-- finite-arithmetic identity once the two counts are defined.

/-- Census data (W2): the classified finite models, as enumerated
by the workstream scripts. The lists themselves are external
enumeration data, recorded here as opaque definitions. -/
noncomputable def f24Models : List (OrthoSpace (ZMod 2)) :=
  sorry -- TODO (step 2): the 315 classified models on `𝔽₂⁴` (external enumeration data from `check_ortho_wigner_finite_aut.py`).
noncomputable def f33Models : List (OrthoSpace (ZMod 3)) :=
  sorry -- TODO (step 2): the 520 classified models on `𝔽₃³` (external enumeration data).
noncomputable def f34Models : List (OrthoSpace (ZMod 3)) :=
  sorry -- TODO (step 2): the 72,280 classified models on `𝔽₃⁴` (external enumeration data; exact by type via `PGL` formulas).

/-- W2 census: 0 rigid models in all three censuses. -/
-- (Step 2: stated as "every listed model is non-rigid" rather than
-- "the filtered lists have length 0": `List.filter` takes a `Bool`
-- predicate and there is no `DecidablePred IsRigidModel`, so the
-- length form does not elaborate. The two forms are equivalent.)
theorem census_no_rigid_models :
    (∀ O ∈ f24Models, ¬ IsRigidModel O) ∧
    (∀ O ∈ f33Models, ¬ IsRigidModel O) ∧
    (∀ O ∈ f34Models, ¬ IsRigidModel O) := by
  sorry -- TODO (step 2): the census counts are script-verified enumerations (W2: 88 checks); formalizing them needs the model lists above plus the twin-reduction / `GL`-enumeration framework.

-- W4: (R5) fails in every row of the catalogue; (R4) is the one
-- discriminator with content (it fails exactly where twin lines
-- exist). Only (R1)-(R4) all hold in the `𝔽₂²` path and
-- disjoint-support `𝔽₂⁴` rows (and dim-1 over `𝔽₂`/`𝔽₃`).
-- Formalizing this needs the 20 row models and the (R1)-(R5)
-- predicates, which are not defined here; the verdicts are
-- recorded in the source summary (`analysis-ortho-wigner-summary.md`,
-- W4) and are not restated as theorems in this draft.

end WignerRigidity
