import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-
  Tri-spaces are affine spaces (BACKLOG rank 59).

  Source: `new-fields/analysis-tri-spaces.md`.
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): Mathlib linear algebra
  (modules, bases, `Module.finrank`), affine spaces, and category
  theory (`CategoryTheory.Equivalence`) for the Tri ≃ Aff
  equivalence (Theorem 8.1). The ternary axioms are stated exactly
  as in the source note; the vector-space structure on `V_o` and
  the dual-dimension correction are stated with the module structure
  on `V_o` supplied as sorry'd local structures (step 2 must build them
  from (T1)-(T4) and (D1)-(D5), per Theorem 2.1; they are `def`s, not
  `instance`s, since the origin cannot be inferred).

  Headline: a tri-space is a set with ternary operation `⟨x,y,z⟩`
  and dilations `λ ⊙_o x` satisfying (T1)-(T4) and (D1)-(D5); for
  each origin `o`, `V_o = (T, +_o, ·_o)` with `x +_o y = ⟨x,o,y⟩`
  is a vector space over `F` (Thm 2.1), translations are linear
  isomorphisms so dimension is origin-independent, and the category
  Tri of tri-spaces and tri-linear maps is equivalent to the
  category Aff of affine spaces and affine maps (Thm 8.1). The
  middle para-associativity form follows from (T1)-(T4) (Thm 1.2),
  while the sketch's dual claim (`dim T* = dim T`, `T** ≅ T`) is
  false: `dim T* = n+1` and `dim T** = n+2` (Thms 6.3, 6.4).
-/

namespace TriSpacesAffine

open Classical

/-- The tri-space axioms (source note §1.1). (T1)-(T4) alone are the
axioms of a heap (with symmetry, i.e. an abelian heap); (D1)-(D5)
are the dilation package. No division by 2 and no characteristic
assumption is used anywhere. -/
structure TriSpace (F : Type*) [Field F] where
  T : Type*
  tern : T → T → T → T
  dil : F → T → T → T
  t1 : ∀ x y : T, tern x y y = x
  t2 : ∀ x y : T, tern x x y = y
  t3 : ∀ x y z u v : T, tern (tern x y z) u v = tern x y (tern z u v)
  t4 : ∀ x y z : T, tern x y z = tern z y x
  d1a : ∀ (lam : F) (o : T), dil lam o o = o
  d1b : ∀ (o x : T), dil 1 o x = x
  d1c : ∀ (o x : T), dil 0 o x = o
  d2 : ∀ (lam mu : F) (o x : T), dil lam o (dil mu o x) = dil (lam * mu) o x
  d3 : ∀ (lam : F) (o x y z : T),
    dil lam o (tern x y z) = tern (dil lam o x) (dil lam o y) (dil lam o z)
  d4 : ∀ (lam : F) (o p x : T), dil lam o x = tern (dil lam p x) (dil lam p o) o
  d5 : ∀ (lam mu : F) (o x : T),
    dil (lam + mu) o x = tern (dil lam o x) o (dil mu o x)

/-- The vector-space operations on `V_o`: `x +_o y = ⟨x, o, y⟩`,
`λ ·_o x = λ ⊙_o x` (source note §2). -/
noncomputable def addO {F : Type*} [Field F] (S : TriSpace F) (o : S.T) :
    S.T → S.T → S.T :=
  fun x y => S.tern x o y

noncomputable def smulO {F : Type*} [Field F] (S : TriSpace F) (o : S.T) :
    F → S.T → S.T :=
  fun lam x => S.dil lam o x

/-- Lemma 1.1 of the source note (representation): for every origin
`o`, `⟨x, y, z⟩ = (x +_o (-_o y)) +_o z`, i.e. `⟨x,y,z⟩ = x -_o y +_o z`
in the operations `+_o` defined from `o`. Uses only (T1)-(T3). -/
-- Inner step of Lemma 1.1: `⟨x, o, ⟨o, y, o⟩⟩ = ⟨x, y, o⟩`
-- (by (T3) with `(x, o, o, y, o)` and (T1)).
theorem tern_o_tern {F : Type*} [Field F] (S : TriSpace F) (o : S.T)
    (x y : S.T) : S.tern x o (S.tern o y o) = S.tern x y o := by
  rw [← S.t3 x o o y o, S.t1]

theorem tern_repr {F : Type*} [Field F] (S : TriSpace F) (o : S.T)
    (x y z : S.T) :
    S.tern x y z = addO S o (addO S o x (S.tern o y o)) z := by
  show S.tern x y z = S.tern (S.tern x o (S.tern o y o)) o z
  rw [tern_o_tern, S.t3, S.t2]

/-- Theorem 2.1 of the source note: `V_o = (T, +_o, ·_o)` is a
vector space over `F`, with zero `o` and `-_o x = ⟨o, x, o⟩`.
Stated here as the conjunction of the vector-space axioms for
`addO`/`smulO`. (D4) is not used in this proof; it is used in §3. -/
theorem v_o_vector_space {F : Type*} [Field F] (S : TriSpace F) (o : S.T) :
    (∀ x y z : S.T, addO S o (addO S o x y) z = addO S o x (addO S o y z)) ∧
    (∀ x y : S.T, addO S o x y = addO S o y x) ∧
    (∀ x : S.T, addO S o x o = x ∧ addO S o o x = x) ∧
    (∀ x : S.T, addO S o x (S.tern o x o) = o) ∧
    (∀ (lam : F) (x : S.T), smulO S o 1 x = x ∧ smulO S o 0 x = o) ∧
    (∀ (lam mu : F) (x : S.T),
      smulO S o lam (smulO S o mu x) = smulO S o (lam * mu) x) ∧
    (∀ (lam : F) (x y : S.T),
      smulO S o lam (addO S o x y) = addO S o (smulO S o lam x) (smulO S o lam y)) ∧
    (∀ (lam mu : F) (x : S.T),
      smulO S o (lam + mu) x = addO S o (smulO S o lam x) (smulO S o mu x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact S.t3 x o y o z
  · intro x y
    exact S.t4 x o y
  · intro x
    exact ⟨S.t1 x o, S.t2 o x⟩
  · intro x
    show S.tern x o (S.tern o x o) = o
    rw [tern_o_tern, S.t2]
  · intro lam x
    exact ⟨S.d1b o x, S.d1c o x⟩
  · intro lam mu x
    exact S.d2 lam mu o x
  · intro lam x y
    show S.dil lam o (S.tern x o y) =
      S.tern (S.dil lam o x) o (S.dil lam o y)
    rw [S.d3, S.d1a]
  · intro lam mu x
    exact S.d5 lam mu o x

/-- The `V_o` module structure, to be built in step 2 from
`v_o_vector_space`. -/
-- (Step 2: these are `def`s, not `instance`s: the origin `o` cannot be
-- inferred from the return type `AddCommGroup S.T` / `Module F S.T`,
-- so Lean refuses them as instances. Use sites bring them into scope
-- with `letI`; see `IsTriBasis`.)
@[instance_reducible]
noncomputable def vOAddCommGroup {F : Type*} [Field F] (S : TriSpace F)
    (o : S.T) : AddCommGroup S.T := by
  obtain ⟨hassoc, hcomm, hid, -, -, -, -, -⟩ := v_o_vector_space S o
  have hneg : ∀ x : S.T, addO S o (S.tern o x o) x = o := by
    intro x
    show S.tern (S.tern o x o) o x = o
    rw [S.t3, S.t2, S.t1]
  letI : AddMonoid S.T :=
    { add := addO S o
      add_assoc := hassoc
      zero := o
      zero_add := fun x => (hid x).2
      add_zero := fun x => (hid x).1
      nsmul := @nsmulRec S.T ⟨o⟩ ⟨addO S o⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl }
  letI : SubNegMonoid S.T :=
    { sub := fun a b => addO S o a (S.tern o b o)
      sub_eq_add_neg := fun _ _ => rfl
      neg := fun x => S.tern o x o
      zsmul := @zsmulRec S.T ⟨o⟩ ⟨addO S o⟩ ⟨fun x => S.tern o x o⟩
        (@nsmulRec S.T ⟨o⟩ ⟨addO S o⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  letI : AddGroup S.T := { neg_add_cancel := hneg }
  exact AddCommGroup.mk hcomm
@[instance_reducible]
noncomputable def vOModule {F : Type*} [Field F] (S : TriSpace F)
    (o : S.T) : @Module F S.T _ (vOAddCommGroup S o).toAddCommMonoid := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := v_o_vector_space S o
  letI := vOAddCommGroup S o
  exact { smul := smulO S o
          one_smul := fun x => (h5 1 x).1
          mul_smul := fun lam mu x => (h6 lam mu x).symm
          smul_zero := fun lam => S.d1a lam o
          smul_add := fun lam x y => h7 lam x y
          add_smul := fun lam mu x => h8 lam mu x
          zero_smul := fun x => (h5 0 x).2 }
  -- (Step 2: the `AddCommMonoid S.T` argument is given explicitly, since
  -- the type ascription `Module F S.T` would otherwise need to synthesize
  -- it from the not-an-instance `vOAddCommGroup`.)

/-- Theorem 1.2 of the source note (middle form — PROVED): in any
structure satisfying (T1)-(T4),
`⟨x, ⟨y,z,u⟩, v⟩ = ⟨⟨x,y,z⟩, u, v⟩ = ⟨x, y, ⟨z,u,v⟩⟩`.
The second equality is (T3); the first follows from Lemma 1.1 and
the abelian group laws of `V_o`. -/
theorem middle_para_assoc {F : Type*} [Field F] (S : TriSpace F)
    (x y z u v : S.T) :
    S.tern x (S.tern y z u) v = S.tern (S.tern x y z) u v ∧
    S.tern (S.tern x y z) u v = S.tern x y (S.tern z u v) := by
  refine ⟨?_, S.t3 x y z u v⟩
  -- First equality: expand both sides in `V_z` (origin `z`) via
  -- `tern_repr`; the `V_z` computation is `x - (y - z + u) + v =
  -- x - y + z - u + v`.
  letI := vOAddCommGroup S z
  have hneg : ∀ b : S.T, S.tern z b z = -b := fun b => rfl
  have hadd : ∀ a b : S.T, addO S z a b = a + b := fun a b => rfl
  have h0 : (z : S.T) = 0 := rfl
  rw [tern_repr S z x (S.tern y z u) v, tern_repr S z y z u,
    tern_repr S z (S.tern x y z) u v, tern_repr S z x y z]
  simp only [hneg, hadd]
  simp only [h0]
  abel

/-- Theorem 3.1 of the source note: translations are tri-space
isomorphisms. `τ(x) = ⟨x, o, p⟩` is a bijection with inverse
`σ(y) = ⟨y, p, o⟩`, preserves `⟨·,·,·⟩`, and preserves dilations
about every centre; in particular `τ : V_o → V_p` is a linear
isomorphism, so `dim V_o = dim V_p`: dimension is
origin-independent. -/
theorem translation_is_iso {F : Type*} [Field F] (S : TriSpace F)
    (o p : S.T) :
    Function.Bijective (fun x => S.tern x o p) ∧
    (∀ x y z : S.T, S.tern (S.tern x o p) (S.tern y o p) (S.tern z o p) =
      S.tern (S.tern x y z) o p) ∧
    (∀ (lam : F) (q x : S.T),
      S.tern (S.dil lam q x) o p =
        S.dil lam (S.tern q o p) (S.tern x o p)) := by
  refine ⟨Function.bijective_iff_has_inverse.mpr
    ⟨fun y => S.tern y p o, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    show S.tern (S.tern x o p) p o = x
    rw [S.t3, S.t2, S.t1]
  · intro y
    show S.tern (S.tern y p o) o p = y
    rw [S.t3, S.t2, S.t1]
  · intro x y z
    letI := vOAddCommGroup S o
    have hneg : ∀ b : S.T, S.tern o b o = -b := fun b => rfl
    have hadd : ∀ a b : S.T, addO S o a b = a + b := fun a b => rfl
    have h0 : (o : S.T) = 0 := rfl
    rw [tern_repr S o (S.tern x o p) (S.tern y o p) (S.tern z o p),
      tern_repr S o x y z,
      tern_repr S o (addO S o (addO S o x (S.tern o y o)) z) o p,
      tern_repr S o x o p, tern_repr S o y o p, tern_repr S o z o p]
    simp only [hneg, hadd]
    simp only [h0]
    abel
  · intro lam q x
    letI := vOAddCommGroup S o
    have hneg : ∀ b : S.T, S.tern o b o = -b := fun b => rfl
    have hadd : ∀ a b : S.T, addO S o a b = a + b := fun a b => rfl
    have h0 : (o : S.T) = 0 := rfl
    rw [S.d4 lam (S.tern q o p) q (S.tern x o p), S.d3 lam q x o p,
      S.d3 lam q q o p, S.d1a lam q,
      tern_repr S o (S.dil lam q x) o p,
      tern_repr S o (S.tern (S.dil lam q x) (S.dil lam q o) (S.dil lam q p))
        (S.tern q (S.dil lam q o) (S.dil lam q p)) (S.tern q o p),
      tern_repr S o (S.dil lam q x) (S.dil lam q o) (S.dil lam q p),
      tern_repr S o q (S.dil lam q o) (S.dil lam q p),
      tern_repr S o q o p]
    simp only [hneg, hadd]
    simp only [h0]
    abel

/-- A tri-linear map `f : T → T'` satisfies
`f(⟨x,y,z⟩) = ⟨f(x), f(y), f(z)⟩` and
`f(λ ⊙_o x) = λ ⊙_{f(o)} f(x)` (source note, Conventions). -/
def IsTriLinear {F : Type*} [Field F] (S S' : TriSpace F) (f : S.T → S'.T) : Prop :=
  (∀ x y z, f (S.tern x y z) = S'.tern (f x) (f y) (f z)) ∧
  ∀ (lam : F) (o x : S.T), f (S.dil lam o x) = S'.dil lam (f o) (f x)

/-- An affine map, in the `V_o` picture: for some origin `o`, `f`
is additive and homogeneous `V_o → V_{f(o)}` (source note Def. 5.1;
with the target origin chosen as `f(o)` the constant term vanishes). -/
def IsAffineMap {F : Type*} [Field F] (S S' : TriSpace F) (f : S.T → S'.T) : Prop :=
  ∃ o : S.T, (∀ x y, f (addO S o x y) = addO S' (f o) (f x) (f y)) ∧
    ∀ (lam : F) (x : S.T), f (smulO S o lam x) = smulO S' (f o) lam (f x)

/-- The empty tri-space: `T = Empty`, all axioms vacuous. -/
noncomputable def emptyTriSpace (F : Type*) [Field F] : TriSpace F where
  T := Empty
  tern := fun x _ _ => Empty.elim x
  dil := fun _ _ x => Empty.elim x
  t1 := by intro x; exact Empty.elim x
  t2 := by intro x; exact Empty.elim x
  t3 := by intro x; exact Empty.elim x
  t4 := by intro x; exact Empty.elim x
  d1a := by intro lam o; exact Empty.elim o
  d1b := by intro o x; exact Empty.elim o
  d1c := by intro o x; exact Empty.elim o
  d2 := by intro lam mu o x; exact Empty.elim o
  d3 := by intro lam o x y z; exact Empty.elim o
  d4 := by intro lam o p x; exact Empty.elim o
  d5 := by intro lam mu o x; exact Empty.elim o

/-- Counterexample: `tri_linear_iff_affine` as stated (without a
nonemptiness hypothesis) is FALSE — its `ℚ`-instance already fails.
With `S.T` empty, the empty map is vacuously tri-linear, but
`IsAffineMap` requires an origin `o : S.T`, which does not exist. -/
theorem tri_linear_iff_affine_false :
    ¬ (IsTriLinear (emptyTriSpace ℚ) (emptyTriSpace ℚ) Empty.elim ↔
      IsAffineMap (emptyTriSpace ℚ) (emptyTriSpace ℚ) Empty.elim) := by
  intro hiff
  have htri : IsTriLinear (emptyTriSpace ℚ) (emptyTriSpace ℚ) Empty.elim := by
    refine ⟨?_, ?_⟩
    · intro x; exact Empty.elim x
    · intro lam o x; exact Empty.elim o
  obtain ⟨o, -⟩ := hiff.mp htri
  exact Empty.elim o

/-- Theorem 5.2 of the source note: a map `f : T → T'` is tri-linear
iff it is affine, provided `T` is nonempty (the `Nonempty S.T`
hypothesis is necessary: see `tri_linear_iff_affine_false`).
Tri-linear maps are determined by the image of a tri-basis. -/
theorem tri_linear_iff_affine {F : Type*} [Field F] (S S' : TriSpace F)
    (f : S.T → S'.T) (ho : Nonempty S.T) :
    IsTriLinear S S' f ↔ IsAffineMap S S' f := by
  obtain ⟨o⟩ := ho
  constructor
  · intro hf
    refine ⟨o, ?_, ?_⟩
    · intro x y
      exact hf.1 x o y
    · intro lam x
      exact hf.2 lam o x
  · rintro ⟨o', hadd, hsmul⟩
    have hsmul' : ∀ (lam : F) (x : S.T), f (S.dil lam o' x) =
        S'.dil lam (f o') (f x) := fun lam x => hsmul lam x
    have hneg : ∀ y : S.T, f (S.tern o' y o') =
        S'.tern (f o') (f y) (f o') := by
      intro y
      letI := vOAddCommGroup S' (f o')
      have h1 : f (S.tern o' y o') + f y = f o' := by
        have e : addO S o' (S.tern o' y o') y = o' := by
          show S.tern (S.tern o' y o') o' y = o'
          rw [S.t3, S.t2, S.t1]
        have h := hadd (S.tern o' y o') y
        rw [e] at h
        exact h.symm
      have h2 : S'.tern (f o') (f y) (f o') + f y = f o' := by
        show S'.tern (S'.tern (f o') (f y) (f o')) (f o') (f y) = f o'
        rw [S'.t3, S'.t2, S'.t1]
      exact add_right_cancel (h1.trans h2.symm)
    have htern : ∀ a b c : S.T, f (S.tern a b c) =
        S'.tern (f a) (f b) (f c) := by
      intro a b c
      rw [tern_repr S o' a b c, hadd, hadd, hneg,
        tern_repr S' (f o') (f a) (f b) (f c)]
    refine ⟨?_, ?_⟩
    · exact htern
    · intro lam o x
      rw [S.d4 lam o o' x, htern, hsmul', hsmul']
      exact (S'.d4 lam (f o) (f o') (f x)).symm

/-- The field as a tri-space (Lemma 6.1): `F` with
`⟨a,b,c⟩ = a - b + c` and `λ ⊙_o a = o + λ(a - o)` is a tri-space
of dimension 1; its `V_0` is `F` as a vector space over itself. -/
noncomputable def fieldTriSpace (F : Type*) [Field F] : TriSpace F where
  T := F
  tern := fun a b c => a - b + c
  dil := fun lam o a => o + lam * (a - o)
  t1 := by
    intro x y
    ring
  t2 := by
    intro x y
    ring
  t3 := by
    intro x y z u v
    ring
  t4 := by
    intro x y z
    ring
  d1a := by
    intro lam o
    ring
  d1b := by
    intro o x
    ring
  d1c := by
    intro o x
    ring
  d2 := by
    intro lam mu o x
    ring
  d3 := by
    intro lam o x y z
    ring
  d4 := by
    intro lam o p x
    ring
  d5 := by
    intro lam mu o x
    ring

/-- The dual `T* = Hom_tri(T, F)` (Definition 6.2): tri-linear maps
`T → F` with pointwise operations. -/
def TriDual {F : Type*} [Field F] (S : TriSpace F) : Type _ :=
  { f : S.T → F // IsTriLinear S (fieldTriSpace F) f }

/-- Pointwise combinations of tri-linear maps into the field tri-space
are tri-linear (the operations are pointwise in `F`, Lemma 6.1). The
`have` steps below unfold `(fieldTriSpace F).tern` / `.dil` by `exact`
(definitional unfolding); the identities themselves are `ring`. -/
theorem triLinear_add {F : Type*} [Field F] (S : TriSpace F)
    {f g : S.T → F} (hf : IsTriLinear S (fieldTriSpace F) f)
    (hg : IsTriLinear S (fieldTriSpace F) g) :
    IsTriLinear S (fieldTriSpace F) (fun x => f x + g x) := by
  have hf1 : ∀ x y z : S.T, f (S.tern x y z) = f x - f y + f z := fun x y z => hf.1 x y z
  have hg1 : ∀ x y z : S.T, g (S.tern x y z) = g x - g y + g z := fun x y z => hg.1 x y z
  have hf2 : ∀ (lam : F) (o x : S.T), f (S.dil lam o x) =
      f o + lam * (f x - f o) := fun lam o x => hf.2 lam o x
  have hg2 : ∀ (lam : F) (o x : S.T), g (S.dil lam o x) =
      g o + lam * (g x - g o) := fun lam o x => hg.2 lam o x
  refine ⟨?_, ?_⟩
  · intro x y z
    show f (S.tern x y z) + g (S.tern x y z) =
      (f x + g x) - (f y + g y) + (f z + g z)
    rw [hf1, hg1]; ring
  · intro lam o x
    show f (S.dil lam o x) + g (S.dil lam o x) =
      (f o + g o) + lam * ((f x + g x) - (f o + g o))
    rw [hf2, hg2]; ring

theorem triLinear_neg {F : Type*} [Field F] (S : TriSpace F)
    {f : S.T → F} (hf : IsTriLinear S (fieldTriSpace F) f) :
    IsTriLinear S (fieldTriSpace F) (fun x => -f x) := by
  have hf1 : ∀ x y z : S.T, f (S.tern x y z) = f x - f y + f z := fun x y z => hf.1 x y z
  have hf2 : ∀ (lam : F) (o x : S.T), f (S.dil lam o x) =
      f o + lam * (f x - f o) := fun lam o x => hf.2 lam o x
  refine ⟨?_, ?_⟩
  · intro x y z
    show -f (S.tern x y z) = (-f x) - (-f y) + (-f z)
    rw [hf1]; ring
  · intro lam o x
    show -f (S.dil lam o x) = (-f o) + lam * ((-f x) - (-f o))
    rw [hf2]; ring

theorem triLinear_sub {F : Type*} [Field F] (S : TriSpace F)
    {f g : S.T → F} (hf : IsTriLinear S (fieldTriSpace F) f)
    (hg : IsTriLinear S (fieldTriSpace F) g) :
    IsTriLinear S (fieldTriSpace F) (fun x => f x - g x) := by
  have hf1 : ∀ x y z : S.T, f (S.tern x y z) = f x - f y + f z := fun x y z => hf.1 x y z
  have hg1 : ∀ x y z : S.T, g (S.tern x y z) = g x - g y + g z := fun x y z => hg.1 x y z
  have hf2 : ∀ (lam : F) (o x : S.T), f (S.dil lam o x) =
      f o + lam * (f x - f o) := fun lam o x => hf.2 lam o x
  have hg2 : ∀ (lam : F) (o x : S.T), g (S.dil lam o x) =
      g o + lam * (g x - g o) := fun lam o x => hg.2 lam o x
  refine ⟨?_, ?_⟩
  · intro x y z
    show f (S.tern x y z) - g (S.tern x y z) =
      (f x - g x) - (f y - g y) + (f z - g z)
    rw [hf1, hg1]; ring
  · intro lam o x
    show f (S.dil lam o x) - g (S.dil lam o x) =
      (f o - g o) + lam * ((f x - g x) - (f o - g o))
    rw [hf2, hg2]; ring

theorem triLinear_smul {F : Type*} [Field F] (S : TriSpace F)
    {f : S.T → F} (hf : IsTriLinear S (fieldTriSpace F) f) (c : F) :
    IsTriLinear S (fieldTriSpace F) (fun x => c * f x) := by
  have hf1 : ∀ x y z : S.T, f (S.tern x y z) = f x - f y + f z := fun x y z => hf.1 x y z
  have hf2 : ∀ (lam : F) (o x : S.T), f (S.dil lam o x) =
      f o + lam * (f x - f o) := fun lam o x => hf.2 lam o x
  refine ⟨?_, ?_⟩
  · intro x y z
    show c * f (S.tern x y z) = c * f x - c * f y + c * f z
    rw [hf1]; ring
  · intro lam o x
    show c * f (S.dil lam o x) = c * f o + lam * (c * f x - c * f o)
    rw [hf2]; ring

theorem triLinear_const {F : Type*} [Field F] (S : TriSpace F) (c : F) :
    IsTriLinear S (fieldTriSpace F) (fun _ => c) := by
  refine ⟨?_, ?_⟩
  · intro x y z
    show c = c - c + c
    ring
  · intro lam o x
    show c = c + lam * (c - c)
    ring

/-- The ternary combination used in the dual tri-space. -/
theorem triLinear_tern_comb {F : Type*} [Field F] (S : TriSpace F)
    {f g h : S.T → F} (hf : IsTriLinear S (fieldTriSpace F) f)
    (hg : IsTriLinear S (fieldTriSpace F) g)
    (hh : IsTriLinear S (fieldTriSpace F) h) :
    IsTriLinear S (fieldTriSpace F) (fun x => f x - g x + h x) :=
  triLinear_add S (triLinear_sub S hf hg) hh

/-- The dilation combination used in the dual tri-space. -/
theorem triLinear_dil_comb {F : Type*} [Field F] (S : TriSpace F)
    {f g : S.T → F} (hf : IsTriLinear S (fieldTriSpace F) f)
    (hg : IsTriLinear S (fieldTriSpace F) g) (lam : F) :
    IsTriLinear S (fieldTriSpace F) (fun x => f x + lam * (g x - f x)) := by
  have h1 := triLinear_smul S (triLinear_sub S hg hf) lam
  exact triLinear_add S hf h1

/-- Pointwise additive structure on the dual (needed before the
module structure: `Module` requires an `AddCommMonoid`).
Step 2: sorry'd as a whole, like the module structure below. -/
noncomputable instance triDualAddCommGroup {F : Type*} [Field F] (S : TriSpace F) :
    AddCommGroup (TriDual S) := by
  classical
  let add : TriDual S → TriDual S → TriDual S :=
    fun f g => ⟨fun x => f.1 x + g.1 x, triLinear_add S f.2 g.2⟩
  let zero : TriDual S := ⟨fun _ => 0, triLinear_const S 0⟩
  let neg : TriDual S → TriDual S :=
    fun f => ⟨fun x => -f.1 x, triLinear_neg S f.2⟩
  have hassoc : ∀ a b c : TriDual S, add (add a b) c = add a (add b c) := by
    intro a b c
    apply Subtype.ext
    funext x
    ring
  have hzero : ∀ a : TriDual S, add zero a = a := by
    intro a
    apply Subtype.ext
    funext x
    ring
  have hzero2 : ∀ a : TriDual S, add a zero = a := by
    intro a
    apply Subtype.ext
    funext x
    ring
  have hneg : ∀ a : TriDual S, add (neg a) a = zero := by
    intro a
    apply Subtype.ext
    funext x
    ring
  have hcomm : ∀ a b : TriDual S, add a b = add b a := by
    intro a b
    apply Subtype.ext
    funext x
    ring
  letI : AddMonoid (TriDual S) :=
    { add := add
      add_assoc := hassoc
      zero := zero
      zero_add := hzero
      add_zero := hzero2
      nsmul := @nsmulRec (TriDual S) ⟨zero⟩ ⟨add⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl }
  letI : SubNegMonoid (TriDual S) :=
    { sub := fun a b => add a (neg b)
      sub_eq_add_neg := fun _ _ => rfl
      neg := neg
      zsmul := @zsmulRec (TriDual S) ⟨zero⟩ ⟨add⟩ ⟨neg⟩
        (@nsmulRec (TriDual S) ⟨zero⟩ ⟨add⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  letI : AddGroup (TriDual S) := { neg_add_cancel := hneg }
  exact AddCommGroup.mk hcomm

/-- Pointwise module structure on the dual (the `V_0` structure of
Definition 6.2). -/
noncomputable instance triDualModule {F : Type*} [Field F] (S : TriSpace F) :
    Module F (TriDual S) := by
  exact { smul := fun c f => ⟨fun x => c * f.1 x, triLinear_smul S f.2 c⟩
          one_smul := fun f => by
            apply Subtype.ext
            funext x
            show (1 : F) * f.1 x = f.1 x
            ring
          mul_smul := fun c d f => by
            apply Subtype.ext
            funext x
            show (c * d) * f.1 x = c * (d * f.1 x)
            ring
          smul_zero := fun c => by
            apply Subtype.ext
            funext x
            show c * (0 : F) = 0
            ring
          smul_add := fun c f g => by
            apply Subtype.ext
            funext x
            show c * (f.1 x + g.1 x) = c * f.1 x + c * g.1 x
            ring
          add_smul := fun c d f => by
            apply Subtype.ext
            funext x
            show (c + d) * f.1 x = c * f.1 x + d * f.1 x
            ring
          zero_smul := fun f => by
            apply Subtype.ext
            funext x
            show (0 : F) * f.1 x = 0
            ring }

/-- A tri-basis (Definition 4.1): a set `B` with distinguished
`o ∈ B` such that `B ∖ {o}` is a basis of `V_o`; `dim T = |B| - 1`.
(Spanning is stated via the `V_o` module structure of
`vOModule`.) -/
def IsTriBasis {F : Type*} [Field F] (S : TriSpace F) (o : S.T)
    (B : Finset S.T) : Prop :=
  letI := vOAddCommGroup S o
  letI := vOModule S o
  o ∈ B ∧
    LinearIndependent F (fun e : (B.erase o) => (e : S.T)) ∧
    Submodule.span F (Set.range (fun e : (B.erase o) => (e : S.T))) = ⊤

/-- The dimension predicate used below: `S` has dimension `n` if it
has a tri-basis with `n + 1` elements. -/
def TriDimIs {F : Type*} [Field F] (S : TriSpace F) (n : ℕ) : Prop :=
  ∃ (o : S.T) (B : Finset S.T), IsTriBasis S o B ∧ B.card = n + 1

/-- Theorem 6.3 of the source note (PROVED — corrected dual
dimension): let `dim T = n < ∞`. Then `dim T* = n + 1`, NOT `n`.
Explicitly, `V_0` (pointwise addition and scalar multiplication)
is the vector space of affine functionals `T → F`, of dimension
`n + 1`, with basis `{1, ℓ_1, …, ℓ_n}` where `1` is the constant
functional and the `ℓ_i` are the coordinate functionals of any
tri-basis. The sketch's `dim T* = dim T` is FALSE; the error is
the constant term (Remark 5.4): affine functionals on an
`n`-dimensional affine space form a vector space of dimension
`n + 1`. -/
theorem dual_dim {F : Type*} [Field F] (S : TriSpace F) (n : ℕ)
    (h : TriDimIs S n) : Module.finrank F (TriDual S) = n + 1 := by
  obtain ⟨o, B, ⟨hoB, hli, hspan⟩, hcard⟩ := h
  classical
  letI := vOAddCommGroup S o
  letI := vOModule S o
  -- The `V_o`-basis indexed by `B.erase o`.
  let b : Module.Basis (B.erase o) F S.T := Module.Basis.mk hli hspan.ge
  -- The basis point `o` and the inclusion `B.erase o ↪ B`, as elements
  -- of `B` (needed since the coefficient functions are `B → F`).
  let ob : B := ⟨o, hoB⟩
  let emb : (B.erase o) → B := fun e => ⟨(e : S.T), Finset.mem_of_mem_erase e.2⟩
  -- The coordinate functionals: `ℓ i x = (b.repr x) i`.
  have hrepr_tern : ∀ (i : B.erase o) (x y z : S.T),
      b.repr (S.tern x y z) i = b.repr x i - b.repr y i + b.repr z i := by
    intro i x y z
    rw [tern_repr S o x y z]
    show (b.repr (x + -y + z)) i = b.repr x i - b.repr y i + b.repr z i
    rw [map_add, map_add, map_neg, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.neg_apply]
    ring
  have hrepr_dil : ∀ (i : B.erase o) (lam : F) (o' x : S.T),
      b.repr (S.dil lam o' x) i =
        b.repr o' i + lam * (b.repr x i - b.repr o' i) := by
    intro i lam o' x
    rw [S.d4 lam o' o x, tern_repr S o (S.dil lam o x) (S.dil lam o o') o']
    show (b.repr (lam • x + -(lam • o') + o')) i =
      b.repr o' i + lam * (b.repr x i - b.repr o' i)
    rw [map_add, map_add, map_neg, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.smul_apply]
    simp only [smul_eq_mul]
    ring
  -- The coordinate functionals as elements of the dual.
  let ell : (B.erase o) → TriDual S := fun i =>
    ⟨fun x => b.repr x i, by
      refine ⟨?_, ?_⟩
      · intro x y z
        exact hrepr_tern i x y z
      · intro lam o' x
        exact hrepr_dil i lam o' x⟩
  have hell_o : ∀ i : B.erase o, (ell i).1 o = 0 := by
    intro i
    show b.repr o i = 0
    have hz : b.repr o = 0 := map_zero _
    rw [hz]
    exact Finsupp.zero_apply
  have hell_e : ∀ i j : B.erase o, (ell i).1 (j : S.T) =
      if j = i then 1 else 0 := by
    intro i j
    show b.repr (j : S.T) i = if j = i then 1 else 0
    rw [show (j : S.T) = b j from
      (Module.Basis.mk_apply hli hspan.ge j).symm]
    exact Module.Basis.repr_self_apply b j i
  have hrepr_o : ∀ i : B.erase o, b.repr o i = 0 := fun i => hell_o i
  have hrepr_e : ∀ i j : B.erase o, b.repr (j : S.T) i =
      if j = i then 1 else 0 := fun i j => hell_e i j
  -- Evaluation at the basis points.
  let ev : TriDual S →ₗ[F] (B → F) :=
    { toFun := fun φ b => φ.1 b
      map_add' := by intro φ ψ; funext b; rfl
      map_smul' := by intro c φ; funext b; rfl }
  -- The inverse: coefficients `c : B → F` give the affine functional
  -- `x ↦ c ob + Σ_e (c (emb e) - c ob) * (b.repr x) e`.
  let inv : (B → F) →ₗ[F] TriDual S :=
    { toFun := fun c => ⟨fun x => c ob + ∑ e : B.erase o, (c (emb e) - c ob) * b.repr x e, by
        refine ⟨?_, ?_⟩
        · intro x y z
          show c ob + ∑ e, (c (emb e) - c ob) * b.repr (S.tern x y z) e =
            (c ob + ∑ e, (c (emb e) - c ob) * b.repr x e) -
            (c ob + ∑ e, (c (emb e) - c ob) * b.repr y e) +
            (c ob + ∑ e, (c (emb e) - c ob) * b.repr z e)
          have hsum : ∑ e, (c (emb e) - c ob) * b.repr (S.tern x y z) e =
              ∑ e, (c (emb e) - c ob) * b.repr x e -
              ∑ e, (c (emb e) - c ob) * b.repr y e +
              ∑ e, (c (emb e) - c ob) * b.repr z e := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro e _
            rw [hrepr_tern]
            ring
          rw [hsum]
          ring
        · intro lam o' x
          show c ob + ∑ e, (c (emb e) - c ob) * b.repr (S.dil lam o' x) e =
            (c ob + ∑ e, (c (emb e) - c ob) * b.repr o' e) +
            lam * ((c ob + ∑ e, (c (emb e) - c ob) * b.repr x e) -
              (c ob + ∑ e, (c (emb e) - c ob) * b.repr o' e))
          have hsum : ∑ e, (c (emb e) - c ob) * b.repr (S.dil lam o' x) e =
              ∑ e, (c (emb e) - c ob) * b.repr o' e +
              lam * (∑ e, (c (emb e) - c ob) * b.repr x e -
                ∑ e, (c (emb e) - c ob) * b.repr o' e) := by
            have hcongr : ∑ e, (c (emb e) - c ob) * b.repr (S.dil lam o' x) e =
                ∑ e, ((c (emb e) - c ob) * b.repr o' e +
                  lam * ((c (emb e) - c ob) * b.repr x e -
                    (c (emb e) - c ob) * b.repr o' e)) := by
              apply Finset.sum_congr rfl
              intro e _
              rw [hrepr_dil]
              ring
            rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          rw [hsum]
          ring⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        funext x
        show (c + d) ob + ∑ e, ((c + d) (emb e) - (c + d) ob) * b.repr x e =
          (c ob + ∑ e, (c (emb e) - c ob) * b.repr x e) +
          (d ob + ∑ e, (d (emb e) - d ob) * b.repr x e)
        have hsum : ∑ e, ((c + d) (emb e) - (c + d) ob) * b.repr x e =
            ∑ e, (c (emb e) - c ob) * b.repr x e +
            ∑ e, (d (emb e) - d ob) * b.repr x e := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          simp only [Pi.add_apply]
          ring
        rw [hsum]
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c d
        apply Subtype.ext
        funext x
        show (c • d) ob + ∑ e, ((c • d) (emb e) - (c • d) ob) * b.repr x e =
          c * (d ob + ∑ e, (d (emb e) - d ob) * b.repr x e)
        have hsum : ∑ e, ((c • d) (emb e) - (c • d) ob) * b.repr x e =
            c * ∑ e, (d (emb e) - d ob) * b.repr x e := by
          have hcongr : ∑ e, ((c • d) (emb e) - (c • d) ob) * b.repr x e =
              ∑ e, c * ((d (emb e) - d ob) * b.repr x e) := by
            apply Finset.sum_congr rfl
            intro e _
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hcongr, Finset.mul_sum]
        rw [hsum]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  -- Round trip 1: evaluation after reconstruction is the identity.
  have hev_inv : ∀ c : B → F, ev (inv c) = c := by
    intro c
    funext bb
    show c ob + ∑ e : B.erase o, (c (emb e) - c ob) * b.repr (bb : S.T) e = c bb
    by_cases hb : (bb : S.T) = o
    · have hbb : bb = ob := Subtype.ext hb
      rw [hbb]
      have h0 : ∑ e : B.erase o, (c (emb e) - c ob) * b.repr o e = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        rw [hrepr_o]
        ring
      rw [h0, add_zero]
    · let j : B.erase o := ⟨(bb : S.T), Finset.mem_erase.mpr ⟨hb, bb.2⟩⟩
      have hj : ∀ e : B.erase o, (c (emb e) - c ob) * b.repr (bb : S.T) e =
          if j = e then (c bb - c ob) else 0 := by
        intro e
        rw [show (bb : S.T) = (j : S.T) from rfl, hrepr_e e j]
        by_cases hje : j = e
        · rw [if_pos hje, if_pos hje]
          have hem : emb e = bb := by rw [← hje]
          rw [hem]
          ring
        · rw [if_neg hje, if_neg hje]
          ring
      simp only [hj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
  -- Round trip 2: reconstruction after evaluation is the identity.
  have hinv_ev : ∀ φ : TriDual S, inv (ev φ) = φ := by
    intro φ
    apply Subtype.ext
    funext x
    have hadd' : ∀ a b : S.T, φ.1 (addO S o a b) =
        φ.1 a - φ.1 o + φ.1 b := fun a b => φ.2.1 a o b
    have hsmul' : ∀ (lam : F) (x : S.T), φ.1 (smulO S o lam x) =
        φ.1 o + lam * (φ.1 x - φ.1 o) := fun lam x => φ.2.2 lam o x
    have haffine : ∀ (s : Finset (B.erase o)) (c : (B.erase o) → F),
        φ.1 (∑ e ∈ s, c e • (e : S.T)) =
          φ.1 o + ∑ e ∈ s, c e * (φ.1 e - φ.1 o) := by
      intro s c
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        rw [add_zero]
        rfl
      | @insert e s he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he]
        have hadd'' : φ.1 ((c e • (e : S.T)) + ∑ e' ∈ s, c e' • (e' : S.T)) =
            φ.1 (c e • (e : S.T)) - φ.1 o + φ.1 (∑ e' ∈ s, c e' • (e' : S.T)) :=
          hadd' _ _
        have hsmul'' : φ.1 (c e • (e : S.T)) =
            φ.1 o + c e * (φ.1 e - φ.1 o) := hsmul' (c e) (e : S.T)
        rw [hadd'', hsmul'', ih]
        ring
    have hx : x = ∑ e : B.erase o, b.repr x e • (e : S.T) := by
      calc x = ∑ e : B.erase o, b.repr x e • b e := (Module.Basis.sum_repr b x).symm
        _ = ∑ e : B.erase o, b.repr x e • (e : S.T) := by
          apply Finset.sum_congr rfl
          intro e _
          congr 1
          exact Module.Basis.mk_apply hli hspan.ge e
    show φ.1 o + ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * b.repr x e = φ.1 x
    conv_rhs => rw [hx]
    rw [haffine]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hequiv : TriDual S ≃ₗ[F] (B → F) :=
    { ev with invFun := inv, left_inv := hinv_ev, right_inv := hev_inv }
  rw [LinearEquiv.finrank_eq hequiv, Module.finrank_pi, Fintype.card_coe, hcard]

/-- The dual as a tri-space (Definition 6.2, pointwise operations),
needed to state the double dual. -/
noncomputable def dualTriSpace {F : Type*} [Field F] (S : TriSpace F) :
    TriSpace F where
  T := TriDual S
  tern := fun φ ψ χ =>
    ⟨fun x => φ.1 x - ψ.1 x + χ.1 x, triLinear_tern_comb S φ.2 ψ.2 χ.2⟩
  dil := fun lam Φ Ψ =>
    ⟨fun x => Φ.1 x + lam * (Ψ.1 x - Φ.1 x), triLinear_dil_comb S Φ.2 Ψ.2 lam⟩
  t1 := by
    intro φ ψ
    apply Subtype.ext
    funext x
    ring
  t2 := by
    intro φ ψ
    apply Subtype.ext
    funext x
    ring
  t3 := by
    intro φ ψ χ θ ξ
    apply Subtype.ext
    funext x
    ring
  t4 := by
    intro φ ψ χ
    apply Subtype.ext
    funext x
    ring
  d1a := by
    intro lam Φ
    apply Subtype.ext
    funext x
    ring
  d1b := by
    intro Φ Ψ
    apply Subtype.ext
    funext x
    ring
  d1c := by
    intro Φ Ψ
    apply Subtype.ext
    funext x
    ring
  d2 := by
    intro lam mu Φ Ψ
    apply Subtype.ext
    funext x
    ring
  d3 := by
    intro lam Φ Ψ χ θ
    apply Subtype.ext
    funext x
    ring
  d4 := by
    intro lam Φ Ψ χ
    apply Subtype.ext
    funext x
    ring
  d5 := by
    intro lam mu Φ Ψ
    apply Subtype.ext
    funext x
    ring

/-- Theorem 6.4 of the source note (PROVED — no canonical double
dual): `dim T** = n + 2`. In particular `T** ≄ T` for any `n`
(dimension differs), and the sketch's `T** ≅ T` is false. -/
theorem dual_dual_dim {F : Type*} [Field F] (S : TriSpace F) (n : ℕ)
    (h : TriDimIs S n) : Module.finrank F (TriDual (dualTriSpace S)) = n + 2 := by
  obtain ⟨o, B, ⟨hoB, hli, hspan⟩, hcard⟩ := h
  classical
  letI := vOAddCommGroup S o
  letI := vOModule S o
  -- The `V_o`-basis and its coordinate functionals (as in `dual_dim`).
  let b : Module.Basis (B.erase o) F S.T := Module.Basis.mk hli hspan.ge
  have hrepr_tern : ∀ (i : B.erase o) (x y z : S.T),
      b.repr (S.tern x y z) i = b.repr x i - b.repr y i + b.repr z i := by
    intro i x y z
    rw [tern_repr S o x y z]
    show (b.repr (x + -y + z)) i = b.repr x i - b.repr y i + b.repr z i
    rw [map_add, map_add, map_neg, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.neg_apply]
    ring
  have hrepr_dil : ∀ (i : B.erase o) (lam : F) (o' x : S.T),
      b.repr (S.dil lam o' x) i =
        b.repr o' i + lam * (b.repr x i - b.repr o' i) := by
    intro i lam o' x
    rw [S.d4 lam o' o x, tern_repr S o (S.dil lam o x) (S.dil lam o o') o']
    show (b.repr (lam • x + -(lam • o') + o')) i =
      b.repr o' i + lam * (b.repr x i - b.repr o' i)
    rw [map_add, map_add, map_neg, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.smul_apply]
    simp only [smul_eq_mul]
    ring
  let ell : (B.erase o) → TriDual S := fun i =>
    ⟨fun x => b.repr x i, by
      refine ⟨?_, ?_⟩
      · intro x y z
        exact hrepr_tern i x y z
      · intro lam o' x
        exact hrepr_dil i lam o' x⟩
  have hell_o : ∀ i : B.erase o, (ell i).1 o = 0 := by
    intro i
    show b.repr o i = 0
    have hz : b.repr o = 0 := map_zero _
    rw [hz]
    exact Finsupp.zero_apply
  have hell_e : ∀ i j : B.erase o, (ell i).1 (j : S.T) =
      if j = i then 1 else 0 := by
    intro i j
    show b.repr (j : S.T) i = if j = i then 1 else 0
    rw [show (j : S.T) = b j from
      (Module.Basis.mk_apply hli hspan.ge j).symm]
    exact Module.Basis.repr_self_apply b j i
  have hrepr_o : ∀ i : B.erase o, b.repr o i = 0 := fun i => hell_o i
  have hrepr_e : ∀ i j : B.erase o, b.repr (j : S.T) i =
      if j = i then 1 else 0 := fun i j => hell_e i j
  -- The constant-`1` and zero functionals.
  let one : TriDual S := ⟨fun _ => 1, triLinear_const S 1⟩
  let zero : TriDual S := ⟨fun _ => 0, triLinear_const S 0⟩
  -- The `V_0`-structure on `TriDual S` (origin `0` of the dual space).
  letI := vOAddCommGroup (dualTriSpace S) zero
  letI := vOModule (dualTriSpace S) zero
  -- Pointwise form of the `V_0` operations at the origin `0`.
  have hadd0 : ∀ (x : S.T) (a b : TriDual S),
      (addO (dualTriSpace S) zero a b).1 x = a.1 x + b.1 x := by
    intro x a b
    show a.1 x - 0 + b.1 x = a.1 x + b.1 x
    rw [sub_zero]
  have hsmul0 : ∀ (x : S.T) (lam : F) (a : TriDual S),
      (smulO (dualTriSpace S) zero lam a).1 x = lam * a.1 x := by
    intro x lam a
    show 0 + lam * (a.1 x - 0) = lam * a.1 x
    simp
  have hsum0 : ∀ (x : S.T) (s : Finset (B.erase o)) (c : (B.erase o) → F),
      ((∑ e ∈ s, smulO (dualTriSpace S) zero (c e) (ell e)).1) x =
        ∑ e ∈ s, c e * (ell e).1 x := by
    intro x s c
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rfl
    | @insert e s he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he]
      calc ((smulO (dualTriSpace S) zero (c e) (ell e) +
              ∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e')).1) x
          = (addO (dualTriSpace S) zero (smulO (dualTriSpace S) zero (c e) (ell e))
              (∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e'))).1 x := rfl
        _ = (smulO (dualTriSpace S) zero (c e) (ell e)).1 x +
              ((∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e')).1) x :=
            hadd0 x _ _
        _ = c e * (ell e).1 x + ∑ e' ∈ s, c e' * (ell e').1 x := by
            congr 1
            · exact hsmul0 x (c e) (ell e)
  -- Affine expansion of `φ.1` (as in `dual_dim`).
  have hadd' : ∀ (φ : TriDual S) (a b : S.T), φ.1 (addO S o a b) =
      φ.1 a - φ.1 o + φ.1 b := fun φ a b => φ.2.1 a o b
  have hsmul' : ∀ (φ : TriDual S) (lam : F) (x : S.T), φ.1 (smulO S o lam x) =
      φ.1 o + lam * (φ.1 x - φ.1 o) := fun φ lam x => φ.2.2 lam o x
  have haffine : ∀ (φ : TriDual S) (s : Finset (B.erase o)) (c : (B.erase o) → F),
      φ.1 (∑ e ∈ s, c e • (e : S.T)) =
        φ.1 o + ∑ e ∈ s, c e * (φ.1 e - φ.1 o) := by
    intro φ s c
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [add_zero]
      rfl
    | @insert e s he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he]
      have hadd'' : φ.1 ((c e • (e : S.T)) + ∑ e' ∈ s, c e' • (e' : S.T)) =
          φ.1 (c e • (e : S.T)) - φ.1 o + φ.1 (∑ e' ∈ s, c e' • (e' : S.T)) :=
        hadd' φ _ _
      have hsmul'' : φ.1 (c e • (e : S.T)) =
          φ.1 o + c e * (φ.1 e - φ.1 o) := hsmul' φ (c e) (e : S.T)
      rw [hadd'', hsmul'', ih]
      ring
  have hx : ∀ x : S.T, x = ∑ e : B.erase o, b.repr x e • (e : S.T) := by
    intro x
    calc x = ∑ e : B.erase o, b.repr x e • b e := (Module.Basis.sum_repr b x).symm
      _ = ∑ e : B.erase o, b.repr x e • (e : S.T) := by
        apply Finset.sum_congr rfl
        intro e _
        congr 1
        exact Module.Basis.mk_apply hli hspan.ge e
  -- Expansion of `φ` in the `V_0`-basis `{one, ell e}` of `TriDual S`.
  have hphi : ∀ φ : TriDual S,
      φ = addO (dualTriSpace S) zero
        (smulO (dualTriSpace S) zero (φ.1 o) one)
        (∑ e : B.erase o, smulO (dualTriSpace S) zero (φ.1 (e : S.T) - φ.1 o) (ell e)) := by
    intro φ
    apply Subtype.ext
    funext x
    have step1 : (addO (dualTriSpace S) zero (smulO (dualTriSpace S) zero (φ.1 o) one)
          (∑ e : B.erase o, smulO (dualTriSpace S) zero (φ.1 (e : S.T) - φ.1 o) (ell e))).1 x
        = φ.1 o * 1 + ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * b.repr x e := by
      calc _ = (smulO (dualTriSpace S) zero (φ.1 o) one).1 x +
            ((∑ e : B.erase o, smulO (dualTriSpace S) zero (φ.1 (e : S.T) - φ.1 o) (ell e)).1) x :=
          hadd0 x _ _
        _ = φ.1 o * (one : TriDual S).1 x +
              ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (ell e).1 x := by
            congr 1
            · exact hsmul0 x (φ.1 o) one
            · exact hsum0 x Finset.univ _
        _ = φ.1 o * 1 + ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * b.repr x e := rfl
    rw [step1, mul_one]
    conv_lhs => rw [hx x]
    rw [haffine]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  -- Affine expansion of `Ψ.1` in the `V_0`-basis `{one, ell e}`.
  have hPsiSum : ∀ (Ψ : TriDual (dualTriSpace S)) (s : Finset (B.erase o))
      (c : (B.erase o) → F),
      Ψ.1 (∑ e ∈ s, smulO (dualTriSpace S) zero (c e) (ell e)) =
        Ψ.1 zero + ∑ e ∈ s, c e * (Ψ.1 (ell e) - Ψ.1 zero) := by
    intro Ψ s c
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [add_zero]
      rfl
    | @insert e s he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he]
      have h1 : Ψ.1 (addO (dualTriSpace S) zero
            (smulO (dualTriSpace S) zero (c e) (ell e))
            (∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e'))) =
          Ψ.1 (smulO (dualTriSpace S) zero (c e) (ell e)) - Ψ.1 zero +
            Ψ.1 (∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e')) :=
        Ψ.2.1 _ _ _
      have h2 : Ψ.1 (smulO (dualTriSpace S) zero (c e) (ell e)) =
          Ψ.1 zero + c e * (Ψ.1 (ell e) - Ψ.1 zero) := Ψ.2.2 _ _ _
      show Ψ.1 (smulO (dualTriSpace S) zero (c e) (ell e) +
          ∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e')) = _
      have h3 : Ψ.1 (smulO (dualTriSpace S) zero (c e) (ell e) +
            ∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e')) =
          Ψ.1 (smulO (dualTriSpace S) zero (c e) (ell e)) - Ψ.1 zero +
            Ψ.1 (∑ e' ∈ s, smulO (dualTriSpace S) zero (c e') (ell e')) := h1
      rw [h3, h2, ih]
      ring
  have hPsi : ∀ (Ψ : TriDual (dualTriSpace S)) (φ : TriDual S),
      Ψ.1 φ = Ψ.1 zero + (φ.1 o) * (Ψ.1 one - Ψ.1 zero) +
        ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (Ψ.1 (ell e) - Ψ.1 zero) := by
    intro Ψ φ
    conv_lhs => rw [hphi φ]
    have h1 : Ψ.1 (addO (dualTriSpace S) zero
          (smulO (dualTriSpace S) zero (φ.1 o) one)
          (∑ e : B.erase o, smulO (dualTriSpace S) zero (φ.1 (e : S.T) - φ.1 o) (ell e))) =
        Ψ.1 (smulO (dualTriSpace S) zero (φ.1 o) one) - Ψ.1 zero +
          Ψ.1 (∑ e : B.erase o, smulO (dualTriSpace S) zero (φ.1 (e : S.T) - φ.1 o) (ell e)) :=
      Ψ.2.1 _ _ _
    have h2 : Ψ.1 (smulO (dualTriSpace S) zero (φ.1 o) one) =
        Ψ.1 zero + (φ.1 o) * (Ψ.1 one - Ψ.1 zero) := Ψ.2.2 _ _ _
    rw [h1, h2, hPsiSum]
    ring
  -- The evaluation map and its inverse, indexed by `{0, 1} ∪ {ℓ_e}`.
  let pt : (B.erase o) ⊕ Bool → TriDual S
    | Sum.inl e => ell e
    | Sum.inr true => one
    | Sum.inr false => zero
  let ev2 : TriDual (dualTriSpace S) →ₗ[F] ((B.erase o) ⊕ Bool → F) :=
    { toFun := fun Ψ i => Ψ.1 (pt i)
      map_add' := by
        intro Ψ Φ
        funext i
        rfl
      map_smul' := by
        intro lam Ψ
        funext i
        rfl }
  let inv2 : ((B.erase o) ⊕ Bool → F) →ₗ[F] TriDual (dualTriSpace S) :=
    { toFun := fun c =>
        ⟨fun φ => c (Sum.inr false) + (φ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
          ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (c (Sum.inl e) - c (Sum.inr false)),
        by
          refine ⟨?_, ?_⟩
          · intro φ ψ χ
            have hsum : ∑ e : B.erase o,
                  ((φ.1 (e : S.T) - ψ.1 (e : S.T) + χ.1 (e : S.T)) -
                    (φ.1 o - ψ.1 o + χ.1 o)) * (c (Sum.inl e) - c (Sum.inr false)) =
                (∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) -
                (∑ e : B.erase o, (ψ.1 (e : S.T) - ψ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) +
                (∑ e : B.erase o, (χ.1 (e : S.T) - χ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro e _
              ring
            show c (Sum.inr false) + (φ.1 o - ψ.1 o + χ.1 o) *
                (c (Sum.inr true) - c (Sum.inr false)) +
              ∑ e : B.erase o, ((φ.1 (e : S.T) - ψ.1 (e : S.T) + χ.1 (e : S.T)) -
                  (φ.1 o - ψ.1 o + χ.1 o)) * (c (Sum.inl e) - c (Sum.inr false)) =
              (c (Sum.inr false) + (φ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
                ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) -
              (c (Sum.inr false) + (ψ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
                ∑ e : B.erase o, (ψ.1 (e : S.T) - ψ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) +
              (c (Sum.inr false) + (χ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
                ∑ e : B.erase o, (χ.1 (e : S.T) - χ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false)))
            rw [hsum]
            ring
          · intro lam Φ Ψ
            have hsum2 : ∑ e : B.erase o,
                  ((Φ.1 (e : S.T) + lam * (Ψ.1 (e : S.T) - Φ.1 (e : S.T))) -
                    (Φ.1 o + lam * (Ψ.1 o - Φ.1 o))) * (c (Sum.inl e) - c (Sum.inr false)) =
                (∑ e : B.erase o, (Φ.1 (e : S.T) - Φ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) +
                lam * ((∑ e : B.erase o, (Ψ.1 (e : S.T) - Ψ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) -
                (∑ e : B.erase o, (Φ.1 (e : S.T) - Φ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false)))) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro e _
              ring
            show c (Sum.inr false) + (Φ.1 o + lam * (Ψ.1 o - Φ.1 o)) *
                (c (Sum.inr true) - c (Sum.inr false)) +
              ∑ e : B.erase o, ((Φ.1 (e : S.T) + lam * (Ψ.1 (e : S.T) - Φ.1 (e : S.T))) -
                  (Φ.1 o + lam * (Ψ.1 o - Φ.1 o))) * (c (Sum.inl e) - c (Sum.inr false)) =
              (c (Sum.inr false) + (Φ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
                ∑ e : B.erase o, (Φ.1 (e : S.T) - Φ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) +
              lam * ((c (Sum.inr false) + (Ψ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
                ∑ e : B.erase o, (Ψ.1 (e : S.T) - Ψ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))) -
              (c (Sum.inr false) + (Φ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
                ∑ e : B.erase o, (Φ.1 (e : S.T) - Φ.1 o) *
                  (c (Sum.inl e) - c (Sum.inr false))))
            rw [hsum2]
            ring⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        funext φ
        have hsum3 : ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
              ((c (Sum.inl e) + d (Sum.inl e)) - (c (Sum.inr false) + d (Sum.inr false))) =
            (∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (c (Sum.inl e) - c (Sum.inr false))) +
            (∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (d (Sum.inl e) - d (Sum.inr false))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          ring
        show (c (Sum.inr false) + d (Sum.inr false)) + (φ.1 o) *
            ((c (Sum.inr true) + d (Sum.inr true)) - (c (Sum.inr false) + d (Sum.inr false))) +
          ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
            ((c (Sum.inl e) + d (Sum.inl e)) - (c (Sum.inr false) + d (Sum.inr false))) =
          (c (Sum.inr false) + (φ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
            ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (c (Sum.inl e) - c (Sum.inr false))) +
          (d (Sum.inr false) + (φ.1 o) * (d (Sum.inr true) - d (Sum.inr false)) +
            ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (d (Sum.inl e) - d (Sum.inr false)))
        rw [hsum3]
        ring
      map_smul' := by
        intro lam c
        apply Subtype.ext
        funext φ
        have hsum4 : ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
              ((lam * c (Sum.inl e)) - (lam * c (Sum.inr false))) =
            lam * (∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
              (c (Sum.inl e) - c (Sum.inr false))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          ring
        show (lam * c (Sum.inr false)) + (φ.1 o) *
            ((lam * c (Sum.inr true)) - (lam * c (Sum.inr false))) +
          ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) *
            ((lam * c (Sum.inl e)) - (lam * c (Sum.inr false))) =
          lam * (c (Sum.inr false) + (φ.1 o) * (c (Sum.inr true) - c (Sum.inr false)) +
            ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (c (Sum.inl e) - c (Sum.inr false)))
        rw [hsum4]
        ring }
  -- Round trip 1: evaluation after reconstruction is the identity.
  have hev2_inv : ∀ c : (B.erase o) ⊕ Bool → F, ev2 (inv2 c) = c := by
    intro c
    funext i
    cases i with
    | inl e =>
      show c (Sum.inr false) + (ell e).1 o * (c (Sum.inr true) - c (Sum.inr false)) +
        ∑ j : B.erase o, ((ell e).1 (j : S.T) - (ell e).1 o) *
          (c (Sum.inl j) - c (Sum.inr false)) = c (Sum.inl e)
      have hj : ∀ j : B.erase o, ((ell e).1 (j : S.T) - (ell e).1 o) *
            (c (Sum.inl j) - c (Sum.inr false)) =
          if j = e then (c (Sum.inl e) - c (Sum.inr false)) else 0 := by
        intro j
        rw [hell_e e j, hell_o e]
        by_cases hje : j = e
        · rw [if_pos hje, if_pos hje, hje, sub_zero, one_mul]
        · rw [if_neg hje, if_neg hje, sub_self, zero_mul]
      simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hell_o e]
      ring
    | inr b =>
      cases b with
      | true =>
        show c (Sum.inr false) + 1 * (c (Sum.inr true) - c (Sum.inr false)) +
          ∑ e : B.erase o, (1 - 1 : F) * (c (Sum.inl e) - c (Sum.inr false)) =
          c (Sum.inr true)
        rw [show (∑ e : B.erase o, (1 - 1 : F) * (c (Sum.inl e) - c (Sum.inr false))) = 0 from
          Finset.sum_eq_zero (fun e _ => by simp)]
        ring
      | false =>
        show c (Sum.inr false) + 0 * (c (Sum.inr true) - c (Sum.inr false)) +
          ∑ e : B.erase o, (0 - 0 : F) * (c (Sum.inl e) - c (Sum.inr false)) =
          c (Sum.inr false)
        rw [show (∑ e : B.erase o, (0 - 0 : F) * (c (Sum.inl e) - c (Sum.inr false))) = 0 from
          Finset.sum_eq_zero (fun e _ => by simp)]
        ring
  -- Round trip 2: reconstruction after evaluation is the identity.
  have hinv2_ev : ∀ Ψ : TriDual (dualTriSpace S), inv2 (ev2 Ψ) = Ψ := by
    intro Ψ
    apply Subtype.ext
    funext φ
    show Ψ.1 zero + (φ.1 o) * (Ψ.1 one - Ψ.1 zero) +
      ∑ e : B.erase o, (φ.1 (e : S.T) - φ.1 o) * (Ψ.1 (ell e) - Ψ.1 zero) = Ψ.1 φ
    exact (hPsi Ψ φ).symm
  have hequiv : TriDual (dualTriSpace S) ≃ₗ[F] ((B.erase o) ⊕ Bool → F) :=
    { ev2 with invFun := inv2, left_inv := hinv2_ev, right_inv := hev2_inv }
  rw [LinearEquiv.finrank_eq hequiv, Module.finrank_pi, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_bool]
  rw [Finset.card_erase_of_mem hoB, hcard]
  omega

/-- The dimension count behind Theorems 7.3/7.5 of the source note:
tri-bilinear maps `T × T' → F` (affine in each variable separately)
have `(m+1)(n+1)` free coefficients — `Σ x_i y_j B_{ij} + Σ x_i A_i
+ Σ y_j C_j + c` — while `Hom_tri(S, F) = S*` has dimension `d + 1`
(Theorem 6.3), so a universal object for ALL tri-bilinear maps
would need `d + 1 = (m+1)(n+1)`, i.e. `d = mn + m + n`, not `mn`
(Theorem 7.3, impossibility of the sketch's `dim(T ⊗ T') = mn`
formula; Theorem 7.5, the affine tensor product `⊠` of dimension
`mn + m + n`). The full universal-property statements are not
formalized here; the count is the load-bearing arithmetic. -/
theorem tensor_dim_count (m n : ℕ) : (m + 1) * (n + 1) = m * n + m + n + 1 := by
  ring

/-- An affine space (source note §8): a triple `(A, V, ⊞)` with `V`
a vector space over `F` and `⊞ : V × A → A` a free transitive
action. -/
structure AffSpace (F : Type*) [Field F] where
  A : Type*
  V : Type*
  [instAdd : AddCommGroup V]
  [instMod : Module F V]
  act : V → A → A
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ v w x, act (v + w) x = act v (act w x)
  act_free : ∀ v x, act v x = x → v = 0
  act_trans : ∀ x y, ∃ v, act v x = y

/-- An isomorphism of affine spaces: a bijection of points with a
linear isomorphism of direction spaces, intertwining the actions. -/
def IsAffIso {F : Type*} [Field F] (A B : AffSpace F) (e : A.A ≃ B.A) : Prop :=
  -- (Step 2: the `AffSpace` structure's instance fields are not found by
  -- typeclass synthesis from `A`/`B` alone, so they are brought into scope.)
  letI := A.instAdd
  letI := A.instMod
  letI := B.instAdd
  letI := B.instMod
  ∃ L : A.V ≃ₗ[F] B.V, ∀ (v : A.V) (x : A.A), e (A.act v x) = B.act (L v) (e x)

/-- Theorem 8.1 of the source note (PROVED): `Tri` is equivalent to
`Aff`. The functor `F : Tri → Aff` uses a choice of origin `o_T`
for each tri-space (AC); `G ∘ F` is the identity on `Tri` (for the
chosen origins) and `F ∘ G` is naturally isomorphic to the identity
on `Aff`. Stated here on objects (the morphism part is the identity
on underlying maps in both directions). -/
theorem tri_equiv_aff (F : Type*) [Field F] :
    ∃ (toAff : TriSpace F → AffSpace F) (toTri : AffSpace F → TriSpace F),
      (∀ T, toTri (toAff T) = T) ∧
      ∀ A, ∃ e : (toAff (toTri A)).A ≃ A.A, IsAffIso (toAff (toTri A)) A e := by
  sorry -- TODO (step 2): first missing framework is Mathlib category theory (`CategoryTheory.Equivalence`); the object maps are `F(T) = (T, V_{o_T}, ⊞)` with `v ⊞ x = ⟨v, o_T, x⟩` and `G(A, V, ⊞) = (A, ⟨·,·,·⟩, ⊙)` with `⟨x,y,z⟩ = (x - y) ⊞ z`, `λ ⊙_o x = o ⊞ λ • (x - o)`; the natural isomorphism is `ι(v) = v ⊞ o_A`.

end TriSpacesAffine
