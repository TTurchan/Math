import Mathlib.Tactic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-
  Twisted 𝔽₂³ ortho-linear group is D₈ (BACKLOG rank 107, ROADMAP rank 3).

  Source: `new-fields/analysis-twisted-f2-3-ortho-linear.md`.
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): there is no ortho-space
  material in Mathlib, so the definitions below (`twistedAdd`, the
  `⊥` relation on `Fin 8`, `IsOrthoLinear`) have to be built from
  scratch; the first lemma after them is frame-image determination
  (`ortho_linear_determined_by_frame`). The count (exactly 8
  ortho-linear automorphisms) is proved in the source note by brute
  force over all 40,320 bijections.
-/

namespace TwistedF23

/-- The note's labelling swaps labels 3 and 4 relative to the plain
binary reading of `x.val`: in the note, `3 = (0,0,1)` and `4 = (1,1,0)`,
while the plain binary reading gives `3 = (1,1,0)` and `4 = (0,0,1)`.
`toStd` is the transposition `(3 4)`, converting a note label to the
plain binary label with the same coordinates. (Step 2: the step-1
definitions below used the plain binary reading, so `frame_expansion`
was false as stated — `decide` proved its negation — and `2 ⊥ 3`
failed, since the plain reading gives `height 2 = height 3 = 2`.) -/
def toStd (x : Fin 8) : Fin 8 :=
  if x = 3 then 4 else if x = 4 then 3 else x

/-- Second-coordinate functional `φ`: `φ x = 1` iff `x ∈ {2, 4, 6, 7}`. -/
def phi (x : Fin 8) : ℕ := (toStd x).val / 2 % 2

/-- Height = index of the last 1-coordinate: `0 ↦ 0`, `1 ↦ 1`,
`{2, 4} ↦ 2`, `{3, 5, 6, 7} ↦ 3` (source note §1). -/
def height (x : Fin 8) : ℕ :=
  if (toStd x).val / 4 % 2 = 1 then 3 else if (toStd x).val / 2 % 2 = 1 then 2
    else if (toStd x).val % 2 = 1 then 1 else 0

/-- `x ⊥ y` (nonzero) iff the heights differ; `0 ⊥` everything. -/
def TwistedPerp (x y : Fin 8) : Prop :=
  x = 0 ∨ y = 0 ∨ height x ≠ height y

/-- Decidability of `TwistedPerp`, for the `decide` proofs below
(step 2: the plain `def` does not unfold during instance synthesis). -/
instance (x y : Fin 8) : Decidable (TwistedPerp x y) := by
  unfold TwistedPerp
  infer_instance

/-- Plain coordinate XOR (the untwisted addition): XOR the
coordinates (plain binary labels), then convert back to note labels. -/
def xorAdd (x y : Fin 8) : Fin 8 :=
  toStd ⟨(toStd x).val ^^^ (toStd y).val,
    Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)⟩

/-- Twisted addition (source note §1): `x +' y = x + y + φ x * φ y * e₁`,
i.e. XOR, with the first coordinate toggled when both `x, y` have
second coordinate 1. The twisted pairs are `(2,6) ↦ 5`, `(2,7) ↦ 3`,
`(4,6) ↦ 3`, `(4,7) ↦ 5`. -/
def twistedAdd (x y : Fin 8) : Fin 8 :=
  xorAdd (xorAdd x y) (if phi x = 1 ∧ phi y = 1 then 1 else 0)

/-- Def 10.1 of the main ortho-space note, specialised to the twisted
𝔽₂³ model: `f 0 = 0` (homogeneity over 𝔽₂), `⊥`-preserving, and
additive on `⊥`-pairs, with sums in `twistedAdd`. -/
def IsOrthoLinear (f : Fin 8 → Fin 8) : Prop :=
  f 0 = 0 ∧
  (∀ x y, TwistedPerp x y → TwistedPerp (f x) (f y)) ∧
  (∀ x y, TwistedPerp x y → f (twistedAdd x y) = twistedAdd (f x) (f y))

/-- An ortho-linear automorphism: bijective, ortho-linear, with
ortho-linear inverse (source note §1). -/
def IsOrthoLinearAut (f : Equiv.Perm (Fin 8)) : Prop :=
  IsOrthoLinear f ∧ IsOrthoLinear f.symm

/-- Decidability of ortho-linearity, for the `decide` proofs below
(step 2: the plain `def`s do not unfold during instance synthesis). -/
instance (f : Fin 8 → Fin 8) : Decidable (IsOrthoLinear f) := by
  unfold IsOrthoLinear
  infer_instance

instance (f : Equiv.Perm (Fin 8)) : Decidable (IsOrthoLinearAut f) := by
  unfold IsOrthoLinearAut
  infer_instance

/-- Every label is a twisted sum of a subcollection of the frame
`{1, 2, 3}`: `4 = 1 +' 2`, `5 = 1 +' 3`, `6 = 2 +' 3`,
`7 = (1 +' 2) +' 3`. -/
theorem frame_expansion (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = twistedAdd 1 2 ∨
      x = twistedAdd 1 3 ∨ x = twistedAdd 2 3 ∨
      x = twistedAdd (twistedAdd 1 2) 3 := by
  revert x
  decide

/-- An ortho-linear map is determined by its frame images
(first missing lemma after the definitions, per BACKLOG rank 107). -/
theorem ortho_linear_determined_by_frame {f g : Fin 8 → Fin 8}
    (hf : IsOrthoLinear f) (hg : IsOrthoLinear g)
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext x
  rcases frame_expansion x with rfl | rfl | rfl | rfl | h | h | h | h
  · rw [hf.1, hg.1]
  · exact h1
  · exact h2
  · exact h3
  · rw [h, hf.2.2 1 2 (by decide), hg.2.2 1 2 (by decide), h1, h2]
  · rw [h, hf.2.2 1 3 (by decide), hg.2.2 1 3 (by decide), h1, h3]
  · rw [h, hf.2.2 2 3 (by decide), hg.2.2 2 3 (by decide), h2, h3]
  · rw [h, hf.2.2 (twistedAdd 1 2) 3 (by decide),
      hg.2.2 (twistedAdd 1 2) 3 (by decide),
      hf.2.2 1 2 (by decide), hg.2.2 1 2 (by decide), h1, h2, h3]

/-- Wrap a bijective table as a permutation, computably: the inverse
table is supplied explicitly. (Step 2: `Equiv.ofBijective` is
noncomputable — it uses `Classical.choose` for the inverse — so the
kernel `decide` proofs below could not evaluate the permutations.) -/
def permOf (v w : Fin 8 → Fin 8) (h1 : ∀ i, w (v i) = i) (h2 : ∀ i, v (w i) = i) :
    Equiv.Perm (Fin 8) where
  toFun := v
  invFun := w
  left_inv := h1
  right_inv := h2

/-- `r = [0,1,2,6,4,7,5,3]`, of order 4 (source note §2). -/
def rPerm : Equiv.Perm (Fin 8) :=
  permOf ![0, 1, 2, 6, 4, 7, 5, 3] ![0, 1, 2, 7, 4, 6, 3, 5] (by decide) (by decide)

/-- `s = [0,1,4,3,2,5,7,6]`, of order 2 (source note §2). -/
def sPerm : Equiv.Perm (Fin 8) :=
  permOf ![0, 1, 4, 3, 2, 5, 7, 6] ![0, 1, 4, 3, 2, 5, 7, 6] (by decide) (by decide)

theorem r_is_ortho_linear : IsOrthoLinearAut rPerm := by decide

theorem s_is_ortho_linear : IsOrthoLinearAut sPerm := by decide

theorem r_order_four : rPerm ^ 4 = 1 := by decide

theorem s_order_two : sPerm ^ 2 = 1 := by decide

theorem srs : sPerm * rPerm * sPerm = rPerm⁻¹ := by decide

/-- Composition of ortho-linear maps is ortho-linear. -/
theorem isOrthoLinear_comp {f g : Fin 8 → Fin 8}
    (hf : IsOrthoLinear f) (hg : IsOrthoLinear g) :
    IsOrthoLinear (f ∘ g) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Function.comp_apply, hg.1, hf.1]
  · intro x y hxy
    exact hf.2.1 _ _ (hg.2.1 _ _ hxy)
  · intro x y hxy
    simp only [Function.comp_apply]
    rw [hg.2.2 _ _ hxy, hf.2.2 _ _ (hg.2.1 _ _ hxy)]

theorem one_is_ortho_linear_aut : IsOrthoLinearAut 1 :=
  ⟨⟨rfl, fun _ _ h => h, fun _ _ _ => rfl⟩,
   ⟨rfl, fun _ _ h => h, fun _ _ _ => rfl⟩⟩

theorem inv_is_ortho_linear_aut {f : Equiv.Perm (Fin 8)}
    (hf : IsOrthoLinearAut f) : IsOrthoLinearAut f⁻¹ :=
  ⟨hf.2, hf.1⟩

theorem mul_is_ortho_linear_aut {f g : Equiv.Perm (Fin 8)}
    (hf : IsOrthoLinearAut f) (hg : IsOrthoLinearAut g) :
    IsOrthoLinearAut (f * g) := by
  refine ⟨?_, ?_⟩
  · show IsOrthoLinear (⇑f ∘ ⇑g)
    exact isOrthoLinear_comp hf.1 hg.1
  · show IsOrthoLinear (⇑g.symm ∘ ⇑f.symm)
    exact isOrthoLinear_comp hg.2 hf.2

/-- The number of `⊥`-partners determines the height (checked by
`decide` over `Fin 8`: heights 1, 2, 3 have 7, 6, 4 partners). -/
theorem height_eq_of_card_perp_eq {x y : Fin 8}
    (h : Fintype.card {z // TwistedPerp x z} =
      Fintype.card {z // TwistedPerp y z}) : height x = height y := by
  revert x y
  decide

/-- A `⊥`-automorphism preserves the number of `⊥`-partners, hence the height. -/
theorem height_preserving {f : Equiv.Perm (Fin 8)} (hf : IsOrthoLinearAut f)
    (x : Fin 8) : height (f x) = height x := by
  apply height_eq_of_card_perp_eq
  have e : {z // TwistedPerp (f x) z} ≃ {w // TwistedPerp x w} := {
    toFun := fun z => ⟨f.symm z, by
      have h' := hf.2.2.1 _ _ z.2
      rwa [Equiv.symm_apply_apply] at h'⟩
    invFun := fun w => ⟨f w, hf.1.2.1 _ _ w.2⟩
    left_inv := fun w => by
      apply Subtype.ext
      show f ((Equiv.symm f) (w : Fin 8)) = (w : Fin 8)
      exact Equiv.apply_symm_apply f _
    right_inv := fun z => by
      apply Subtype.ext
      show (Equiv.symm f) (f (z : Fin 8)) = (z : Fin 8)
      exact Equiv.symm_apply_apply f _ }
  exact Fintype.card_congr e

/-- Frame images of an ortho-linear automorphism: `f 1 = 1`,
`f 2 ∈ {2, 4}`, `f 3 ∈ {3, 5, 6, 7}`. -/
theorem frame_images (f : Equiv.Perm (Fin 8)) (hf : IsOrthoLinearAut f) :
    f 1 = 1 ∧ (f 2 = 2 ∨ f 2 = 4) ∧
      (f 3 = 3 ∨ f 3 = 5 ∨ f 3 = 6 ∨ f 3 = 7) := by
  have h1 := height_preserving hf 1
  have h2 := height_preserving hf 2
  have h3 := height_preserving hf 3
  have e1 : height (f 1) = 1 := by rw [h1]; decide
  have e2 : height (f 2) = 2 := by rw [h2]; decide
  have e3 : height (f 3) = 3 := by rw [h3]; decide
  have h1' : ∀ y : Fin 8, height y = 1 → y = 1 := by decide
  have h2' : ∀ y : Fin 8, height y = 2 → y = 2 ∨ y = 4 := by decide
  have h3' : ∀ y : Fin 8, height y = 3 → y = 3 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by
    decide
  exact ⟨h1' _ e1, h2' _ e2, h3' _ e3⟩


theorem rPerm_pow_ortho_linear (k : ℕ) : IsOrthoLinearAut (rPerm ^ k) := by
  induction k with
  | zero => simpa using one_is_ortho_linear_aut
  | succ k ih =>
    rw [pow_succ]
    exact mul_is_ortho_linear_aut ih r_is_ortho_linear

theorem sPerm_mul_rPerm_pow_ortho_linear (k : ℕ) :
    IsOrthoLinearAut (sPerm * rPerm ^ k) :=
  mul_is_ortho_linear_aut s_is_ortho_linear (rPerm_pow_ortho_linear k)

/-- The ortho-linear automorphism group, as a subgroup of `Sym(8)`. -/
def OrthoLinearAutGroup : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := {f | IsOrthoLinearAut f}
  mul_mem' := fun hf hg => mul_is_ortho_linear_aut hf hg
  one_mem' := one_is_ortho_linear_aut
  inv_mem' := fun hf => inv_is_ortho_linear_aut hf

/-- Two ortho-linear maps agreeing on the frame `{1, 2, 3}` agree as
permutations. -/
theorem perm_eq_of_frame_eq {f g : Equiv.Perm (Fin 8)}
    (hf : IsOrthoLinear f) (hg : IsOrthoLinear g)
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g :=
  DFunLike.coe_injective (ortho_linear_determined_by_frame hf hg h1 h2 h3)

/-- The 8 ortho-linear automorphisms, listed (source note §2). -/
theorem ortho_linear_auts_listed (f : Equiv.Perm (Fin 8))
    (hf : IsOrthoLinearAut f) :
    f = 1 ∨ f = permOf ![0, 1, 2, 5, 4, 3, 7, 6] ![0, 1, 2, 5, 4, 3, 7, 6] (by decide) (by decide) ∨ f = rPerm ∨
      f = permOf ![0, 1, 2, 7, 4, 6, 3, 5] ![0, 1, 2, 6, 4, 7, 5, 3] (by decide) (by decide) ∨ f = sPerm ∨
      f = permOf ![0, 1, 4, 5, 2, 3, 6, 7] ![0, 1, 4, 5, 2, 3, 6, 7] (by decide) (by decide) ∨
      f = permOf ![0, 1, 4, 6, 2, 7, 3, 5] ![0, 1, 4, 6, 2, 7, 3, 5] (by decide) (by decide) ∨
      f = permOf ![0, 1, 4, 7, 2, 6, 5, 3] ![0, 1, 4, 7, 2, 6, 5, 3] (by decide) (by decide) := by
  obtain ⟨h1, h2, h3⟩ := frame_images f hf
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 | h3 | h3
  · exact Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide))
  · exact Or.inr (Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide)))
  · exact Or.inr (Or.inr (Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (perm_eq_of_frame_eq hf.1 (by decide)
      (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide))))))))

/-- The 8 listed automorphisms, as a table indexed by `Fin 8`. -/
def listedOfFin : Fin 8 → Equiv.Perm (Fin 8) :=
  ![1,
    permOf ![0, 1, 2, 5, 4, 3, 7, 6] ![0, 1, 2, 5, 4, 3, 7, 6] (by decide) (by decide),
    rPerm,
    permOf ![0, 1, 2, 7, 4, 6, 3, 5] ![0, 1, 2, 6, 4, 7, 5, 3] (by decide) (by decide),
    sPerm,
    permOf ![0, 1, 4, 5, 2, 3, 6, 7] ![0, 1, 4, 5, 2, 3, 6, 7] (by decide) (by decide),
    permOf ![0, 1, 4, 6, 2, 7, 3, 5] ![0, 1, 4, 6, 2, 7, 3, 5] (by decide) (by decide),
    permOf ![0, 1, 4, 7, 2, 6, 5, 3] ![0, 1, 4, 7, 2, 6, 5, 3] (by decide) (by decide)]

/-- Index of an ortho-linear automorphism in the list of 8. -/
def autToFin (a : {f : Equiv.Perm (Fin 8) // IsOrthoLinearAut f}) : Fin 8 :=
  if a.1 = 1 then 0
  else if a.1 = listedOfFin 1 then 1
  else if a.1 = rPerm then 2
  else if a.1 = listedOfFin 3 then 3
  else if a.1 = sPerm then 4
  else if a.1 = listedOfFin 5 then 5
  else if a.1 = listedOfFin 6 then 6
  else 7

/-- Every ortho-linear automorphism is the listed one at its index. -/
theorem autToFin_listed (a : {f : Equiv.Perm (Fin 8) // IsOrthoLinearAut f}) :
    a.1 = listedOfFin (autToFin a) := by
  obtain ⟨f, hf⟩ := a
  rcases ortho_linear_auts_listed f hf with h | h | h | h | h | h | h | h <;>
    subst h <;> rfl

theorem card_ortho_linear_auts :
    Fintype.card {f : Equiv.Perm (Fin 8) // IsOrthoLinearAut f} = 8 := by
  have hinj : Function.Injective autToFin := by
    intro a b hab
    have ha := autToFin_listed a
    have hb := autToFin_listed b
    rw [hab] at ha
    exact Subtype.ext (ha.trans hb.symm)
  have hsurj : Function.Surjective autToFin := by
    intro k
    fin_cases k
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨listedOfFin 1, by decide⟩, by decide⟩
    · exact ⟨⟨rPerm, r_is_ortho_linear⟩, by decide⟩
    · exact ⟨⟨listedOfFin 3, by decide⟩, by decide⟩
    · exact ⟨⟨sPerm, s_is_ortho_linear⟩, by decide⟩
    · exact ⟨⟨listedOfFin 5, by decide⟩, by decide⟩
    · exact ⟨⟨listedOfFin 6, by decide⟩, by decide⟩
    · exact ⟨⟨listedOfFin 7, by decide⟩, by decide⟩
  calc Fintype.card {f : Equiv.Perm (Fin 8) // IsOrthoLinearAut f}
      = Fintype.card (Fin 8) :=
        Fintype.card_congr (Equiv.ofBijective autToFin ⟨hinj, hsurj⟩)
    _ = 8 := Fintype.card_fin 8

/-- Linearity in ambient coordinates: `𝔽₂`-linear w.r.t. plain XOR. -/
def IsAmbientLinear (f : Fin 8 → Fin 8) : Prop :=
  ∀ x y, f (xorAdd x y) = xorAdd (f x) (f y)


/-- Decidability of ambient linearity, for the `decide` proofs below. -/
instance (f : Fin 8 → Fin 8) : Decidable (IsAmbientLinear f) := by
  unfold IsAmbientLinear
  infer_instance

theorem ambient_linear_split (f : Equiv.Perm (Fin 8)) (hf : IsOrthoLinearAut f) :
    IsAmbientLinear f ↔ f = 1 ∨
      f = permOf ![0, 1, 2, 5, 4, 3, 7, 6] ![0, 1, 2, 5, 4, 3, 7, 6] (by decide) (by decide) ∨ f = sPerm ∨
      f = permOf ![0, 1, 4, 5, 2, 3, 6, 7] ![0, 1, 4, 5, 2, 3, 6, 7] (by decide) (by decide) := by
  rcases ortho_linear_auts_listed f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The isomorphism `DihedralGroup 4 → OrthoLinearAutGroup`:
`r i ↦ r^i`, `sr i ↦ s * r^i`. -/
def dihedralToOrtho : DihedralGroup 4 → {x : Equiv.Perm (Fin 8) // x ∈ OrthoLinearAutGroup}
  | .r i => ⟨rPerm ^ i.val, rPerm_pow_ortho_linear i.val⟩
  | .sr i => ⟨sPerm * rPerm ^ i.val, sPerm_mul_rPerm_pow_ortho_linear i.val⟩

theorem dihedralToOrtho_one : dihedralToOrtho 1 = 1 := by decide

theorem dihedralToOrtho_mul (a b : DihedralGroup 4) :
    dihedralToOrtho (a * b) = dihedralToOrtho a * dihedralToOrtho b := by
  revert a b
  decide

/-- The 8 ortho-linear automorphisms as a finset of the subtype. -/
def orthoAutFinset : Finset {f : Equiv.Perm (Fin 8) // IsOrthoLinearAut f} :=
  {⟨1, by decide⟩,
   ⟨permOf ![0, 1, 2, 5, 4, 3, 7, 6] ![0, 1, 2, 5, 4, 3, 7, 6] (by decide) (by decide), by decide⟩,
   ⟨rPerm, r_is_ortho_linear⟩,
   ⟨permOf ![0, 1, 2, 7, 4, 6, 3, 5] ![0, 1, 2, 6, 4, 7, 5, 3] (by decide) (by decide), by decide⟩,
   ⟨sPerm, s_is_ortho_linear⟩,
   ⟨permOf ![0, 1, 4, 5, 2, 3, 6, 7] ![0, 1, 4, 5, 2, 3, 6, 7] (by decide) (by decide), by decide⟩,
   ⟨permOf ![0, 1, 4, 6, 2, 7, 3, 5] ![0, 1, 4, 6, 2, 7, 3, 5] (by decide) (by decide), by decide⟩,
   ⟨permOf ![0, 1, 4, 7, 2, 6, 5, 3] ![0, 1, 4, 7, 2, 6, 5, 3] (by decide) (by decide), by decide⟩}

theorem mem_orthoAutFinset (a : {f : Equiv.Perm (Fin 8) // IsOrthoLinearAut f}) :
    a ∈ orthoAutFinset := by
  obtain ⟨f, hf⟩ := a
  rcases ortho_linear_auts_listed f hf with h | h | h | h | h | h | h | h <;>
    subst h <;> simp [orthoAutFinset, Subtype.ext_iff]

theorem dihedralToOrtho_surjective : Function.Surjective dihedralToOrtho := by
  intro y
  obtain ⟨f, hf⟩ := y
  rcases ortho_linear_auts_listed f hf with h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨DihedralGroup.r 0, by
      apply Subtype.ext
      show (rPerm ^ (0 : ZMod 4).val : Equiv.Perm (Fin 8)) = 1
      decide⟩
  · exact ⟨DihedralGroup.r 2, by
      apply Subtype.ext
      show (rPerm ^ (2 : ZMod 4).val : Equiv.Perm (Fin 8)) =
        permOf ![0, 1, 2, 5, 4, 3, 7, 6] ![0, 1, 2, 5, 4, 3, 7, 6] (by decide) (by decide)
      decide⟩
  · exact ⟨DihedralGroup.r 1, by
      apply Subtype.ext
      show (rPerm ^ (1 : ZMod 4).val : Equiv.Perm (Fin 8)) = rPerm
      decide⟩
  · exact ⟨DihedralGroup.r 3, by
      apply Subtype.ext
      show (rPerm ^ (3 : ZMod 4).val : Equiv.Perm (Fin 8)) =
        permOf ![0, 1, 2, 7, 4, 6, 3, 5] ![0, 1, 2, 6, 4, 7, 5, 3] (by decide) (by decide)
      decide⟩
  · exact ⟨DihedralGroup.sr 0, by
      apply Subtype.ext
      show (sPerm * rPerm ^ (0 : ZMod 4).val : Equiv.Perm (Fin 8)) = sPerm
      decide⟩
  · exact ⟨DihedralGroup.sr 2, by
      apply Subtype.ext
      show (sPerm * rPerm ^ (2 : ZMod 4).val : Equiv.Perm (Fin 8)) =
        permOf ![0, 1, 4, 5, 2, 3, 6, 7] ![0, 1, 4, 5, 2, 3, 6, 7] (by decide) (by decide)
      decide⟩
  · exact ⟨DihedralGroup.sr 3, by
      apply Subtype.ext
      show (sPerm * rPerm ^ (3 : ZMod 4).val : Equiv.Perm (Fin 8)) =
        permOf ![0, 1, 4, 6, 2, 7, 3, 5] ![0, 1, 4, 6, 2, 7, 3, 5] (by decide) (by decide)
      decide⟩
  · exact ⟨DihedralGroup.sr 1, by
      apply Subtype.ext
      show (sPerm * rPerm ^ (1 : ZMod 4).val : Equiv.Perm (Fin 8)) =
        permOf ![0, 1, 4, 7, 2, 6, 5, 3] ![0, 1, 4, 7, 2, 6, 5, 3] (by decide) (by decide)
      decide⟩

theorem dihedralToOrtho_bijective : Function.Bijective dihedralToOrtho :=
  ⟨by decide, dihedralToOrtho_surjective⟩

noncomputable def dihedralToOrtho_mulEquiv :
    DihedralGroup 4 ≃* {x : Equiv.Perm (Fin 8) // x ∈ OrthoLinearAutGroup} :=
  MulEquiv.ofBijective
    ({ toFun := dihedralToOrtho
       map_one' := dihedralToOrtho_one
       map_mul' := dihedralToOrtho_mul } :
      DihedralGroup 4 →* {x : Equiv.Perm (Fin 8) // x ∈ OrthoLinearAutGroup})
    dihedralToOrtho_bijective

theorem ortho_linear_group_is_dihedral :
    Nonempty (OrthoLinearAutGroup ≃* DihedralGroup 4) :=
  ⟨dihedralToOrtho_mulEquiv.symm⟩

/-- A `⊥`-automorphism preserves heights (same partner-count argument
as `height_preserving`, using the `↔` both ways). -/
theorem height_preserving_of_perp_aut {f : Equiv.Perm (Fin 8)}
    (hf : ∀ x y, TwistedPerp x y ↔ TwistedPerp (f x) (f y)) (x : Fin 8) :
    height (f x) = height x := by
  apply height_eq_of_card_perp_eq
  have e : {z // TwistedPerp (f x) z} ≃ {w // TwistedPerp x w} := {
    toFun := fun z => ⟨f.symm z, by
      have h' := (hf x (f.symm z)).mpr (by rw [Equiv.apply_symm_apply]; exact z.2)
      exact h'⟩
    invFun := fun w => ⟨f w, (hf x w).mp w.2⟩
    left_inv := fun w => by
      apply Subtype.ext
      show f ((Equiv.symm f) (w : Fin 8)) = (w : Fin 8)
      exact Equiv.apply_symm_apply f _
    right_inv := fun z => by
      apply Subtype.ext
      show (Equiv.symm f) (f (z : Fin 8)) = (z : Fin 8)
      exact Equiv.symm_apply_apply f _ }
  exact Fintype.card_congr e

/-- Conversely, a height-preserving permutation is a `⊥`-automorphism. -/
theorem perp_aut_of_height_preserving {f : Equiv.Perm (Fin 8)}
    (hf : ∀ x, height (f x) = height x) (x y : Fin 8) :
    TwistedPerp x y ↔ TwistedPerp (f x) (f y) := by
  have h0 : ∀ z : Fin 8, height z = 0 → z = 0 := by decide
  have hfs : ∀ z, height (f.symm z) = height z := by
    intro z
    have hh := hf (f.symm z)
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hf0 : f 0 = 0 := h0 _ (by rw [hf]; decide)
  have hfs0 : f.symm 0 = 0 := h0 _ (by rw [hfs]; decide)
  unfold TwistedPerp
  constructor
  · rintro (rfl | rfl | hne)
    · exact Or.inl hf0
    · exact Or.inr (Or.inl hf0)
    · exact Or.inr (Or.inr (by rw [hf, hf]; exact hne))
  · rintro (hx | hy | hne)
    · left
      calc x = f.symm (f x) := (Equiv.symm_apply_apply f x).symm
        _ = f.symm 0 := by rw [hx]
        _ = 0 := hfs0
    · right; left
      calc y = f.symm (f y) := (Equiv.symm_apply_apply f y).symm
        _ = f.symm 0 := by rw [hy]
        _ = 0 := hfs0
    · right; right
      rw [← hf x, ← hf y]
      exact hne

/-- Restriction of a height-preserving permutation to a height fibre. -/
noncomputable def restrictPerm {k : ℕ} (f : Equiv.Perm (Fin 8))
    (hf : ∀ x, height (f x) = height x) : Equiv.Perm {x // height x = k} :=
  Equiv.ofBijective (fun x => ⟨f x, by rw [hf]; exact x.2⟩)
    ⟨fun a b hab => Subtype.ext (f.injective (Subtype.ext_iff.mp hab)),
     fun b => ⟨⟨f.symm b, by
       have hh := hf (f.symm b)
       rw [Equiv.apply_symm_apply] at hh
       rw [← hh]; exact b.2⟩, Subtype.ext (Equiv.apply_symm_apply f b)⟩⟩

/-- Extension of a pair of fibre permutations to a height-preserving
permutation of `Fin 8`. -/
noncomputable def extendPerm (σ₂ : Equiv.Perm {x // height x = 2})
    (σ₃ : Equiv.Perm {x // height x = 3}) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective
    (fun x => if h2 : height x = 2 then (σ₂ ⟨x, h2⟩ : Fin 8)
      else if h3 : height x = 3 then (σ₃ ⟨x, h3⟩ : Fin 8) else x)
    ⟨by
      intro a b hab
      simp only [Equiv.ofBijective_apply] at hab
      have ha : height ((fun x => if h2 : height x = 2 then (σ₂ ⟨x, h2⟩ : Fin 8)
          else if h3 : height x = 3 then (σ₃ ⟨x, h3⟩ : Fin 8) else x) a) = height a := by
        show height (if h2 : height a = 2 then (σ₂ ⟨a, h2⟩ : Fin 8)
          else if h3 : height a = 3 then (σ₃ ⟨a, h3⟩ : Fin 8) else a) = height a
        by_cases h2 : height a = 2
        · rw [dif_pos h2, h2]; exact (σ₂ ⟨a, h2⟩).2
        · by_cases h3 : height a = 3
          · rw [dif_neg h2, dif_pos h3, h3]; exact (σ₃ ⟨a, h3⟩).2
          · rw [dif_neg h2, dif_neg h3]
      have hb : height ((fun x => if h2 : height x = 2 then (σ₂ ⟨x, h2⟩ : Fin 8)
          else if h3 : height x = 3 then (σ₃ ⟨x, h3⟩ : Fin 8) else x) b) = height b := by
        show height (if h2 : height b = 2 then (σ₂ ⟨b, h2⟩ : Fin 8)
          else if h3 : height b = 3 then (σ₃ ⟨b, h3⟩ : Fin 8) else b) = height b
        by_cases h2 : height b = 2
        · rw [dif_pos h2, h2]; exact (σ₂ ⟨b, h2⟩).2
        · by_cases h3 : height b = 3
          · rw [dif_neg h2, dif_pos h3, h3]; exact (σ₃ ⟨b, h3⟩).2
          · rw [dif_neg h2, dif_neg h3]
      have hab2 : height a = height b := by
        rw [← ha, ← hb]
        exact congrArg height hab
      by_cases h2 : height a = 2
      · have hb2 : height b = 2 := by rw [← hab2]; exact h2
        simp only [dif_pos h2, dif_pos hb2] at hab
        exact Subtype.ext_iff.mp (σ₂.injective (Subtype.ext_iff.mpr hab))
      · by_cases h3 : height a = 3
        · have hb3 : height b = 3 := by rw [← hab2]; exact h3
          simp only [dif_neg h2, dif_neg (fun hb2 => h2 (hab2.symm ▸ hb2)), dif_pos h3,
            dif_pos hb3] at hab
          exact Subtype.ext_iff.mp (σ₃.injective (Subtype.ext_iff.mpr hab))
        · simp only [dif_neg h2, dif_neg (fun hb2 => h2 (hab2.symm ▸ hb2)), dif_neg h3,
            dif_neg (fun hb3 => h3 (hab2.symm ▸ hb3))] at hab
          exact hab,
     fun y => by
      by_cases hy2 : height y = 2
      · refine ⟨(σ₂.symm ⟨y, hy2⟩ : Fin 8), ?_⟩
        simp only [Equiv.ofBijective_apply, dif_pos ((σ₂.symm ⟨y, hy2⟩).2)]
        exact congrArg Subtype.val (Equiv.apply_symm_apply σ₂ ⟨y, hy2⟩)
      · by_cases hy3 : height y = 3
        · refine ⟨(σ₃.symm ⟨y, hy3⟩ : Fin 8), ?_⟩
          have hne2 : height (σ₃.symm ⟨y, hy3⟩ : Fin 8) ≠ 2 := by
            intro hc
            have hh := (σ₃.symm ⟨y, hy3⟩).2
            omega
          simp only [Equiv.ofBijective_apply, dif_neg hne2,
            dif_pos ((σ₃.symm ⟨y, hy3⟩).2)]
          exact congrArg Subtype.val (Equiv.apply_symm_apply σ₃ ⟨y, hy3⟩)
        · refine ⟨y, ?_⟩
          simp only [Equiv.ofBijective_apply, dif_neg hy2, dif_neg hy3]
⟩

/-- The height-preserving permutations are exactly the products of
fibre permutations: `1! * 2! * 4! = 48`. -/
theorem card_height_preserving :
    Fintype.card {f : Equiv.Perm (Fin 8) // ∀ x, height (f x) = height x} = 48 := by
  have e : {f : Equiv.Perm (Fin 8) // ∀ x, height (f x) = height x} ≃
      Equiv.Perm {x // height x = 2} × Equiv.Perm {x // height x = 3} := {
    toFun := fun f => (restrictPerm f.1 f.2, restrictPerm f.1 f.2)
    invFun := fun p => ⟨extendPerm p.1 p.2, by
      intro x
      show height (if h2 : height x = 2 then (p.1 ⟨x, h2⟩ : Fin 8)
        else if h3 : height x = 3 then (p.2 ⟨x, h3⟩ : Fin 8) else x) = height x
      by_cases h2 : height x = 2
      · rw [dif_pos h2, h2]; exact (p.1 ⟨x, h2⟩).2
      · by_cases h3 : height x = 3
        · rw [dif_neg h2, dif_pos h3, h3]; exact (p.2 ⟨x, h3⟩).2
        · rw [dif_neg h2, dif_neg h3]⟩
    left_inv := fun f => by
      apply Subtype.ext
      show extendPerm (restrictPerm f.1 f.2) (restrictPerm f.1 f.2) = f.1
      apply Equiv.ext
      intro x
      show (if h2 : height x = 2 then
          ((restrictPerm f.1 f.2 ⟨x, h2⟩ : {x // height x = 2}) : Fin 8)
        else if h3 : height x = 3 then
          ((restrictPerm f.1 f.2 ⟨x, h3⟩ : {x // height x = 3}) : Fin 8)
        else x) = f.1 x
      by_cases h2 : height x = 2
      · rw [dif_pos h2]
        rfl
      · by_cases h3 : height x = 3
        · rw [dif_neg h2, dif_pos h3]
          rfl
        · rw [dif_neg h2, dif_neg h3]
          have hall : ∀ y : Fin 8, height y = 0 ∨ height y = 1 ∨ height y = 2 ∨
              height y = 3 := by decide
          have h0 : ∀ z : Fin 8, height z = 0 → z = 0 := by decide
          have h1 : ∀ z : Fin 8, height z = 1 → z = 1 := by decide
          rcases hall x with h | h | h | h
          · have hx0 : x = 0 := h0 x h
            have hfx : f.1 x = 0 := h0 _ (by rw [f.2]; exact h)
            subst hx0
            exact hfx.symm
          · have hx1 : x = 1 := h1 x h
            have hfx : f.1 x = 1 := h1 _ (by rw [f.2]; exact h)
            subst hx1
            exact hfx.symm
          · exact absurd h h2
          · exact absurd h h3
    right_inv := fun p => by
      apply Prod.ext
      · apply Equiv.ext
        intro x
        apply Subtype.ext
        show extendPerm p.1 p.2 (x : Fin 8) = (p.1 x : Fin 8)
        show (if h2 : height (x : Fin 8) = 2 then (p.1 ⟨(x : Fin 8), h2⟩ : Fin 8)
          else if h3 : height (x : Fin 8) = 3 then (p.2 ⟨(x : Fin 8), h3⟩ : Fin 8)
          else (x : Fin 8)) = (p.1 x : Fin 8)
        rw [dif_pos x.2]
      · apply Equiv.ext
        intro x
        apply Subtype.ext
        show extendPerm p.1 p.2 (x : Fin 8) = (p.2 x : Fin 8)
        show (if h2 : height (x : Fin 8) = 2 then (p.1 ⟨(x : Fin 8), h2⟩ : Fin 8)
          else if h3 : height (x : Fin 8) = 3 then (p.2 ⟨(x : Fin 8), h3⟩ : Fin 8)
          else (x : Fin 8)) = (p.2 x : Fin 8)
        rw [dif_neg (by
          intro hc
          have hh : height (x : Fin 8) = 3 := x.2
          omega), dif_pos x.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
  have h2 : Fintype.card {x // height x = 2} = 2 := by decide
  have h3 : Fintype.card {x // height x = 3} = 4 := by decide
  rw [h2, h3]
  decide

/-- `|Aut_⊥| = 48`, the height-preserving permutations `1!·2!·4!`
(source note §2). -/
theorem card_perp_auts :
    Fintype.card {f : Equiv.Perm (Fin 8) //
      ∀ x y, TwistedPerp x y ↔ TwistedPerp (f x) (f y)} = 48 := by
  have e : {f : Equiv.Perm (Fin 8) //
      ∀ x y, TwistedPerp x y ↔ TwistedPerp (f x) (f y)} ≃
      {f : Equiv.Perm (Fin 8) // ∀ x, height (f x) = height x} := {
    toFun := fun f => ⟨f.1, height_preserving_of_perp_aut f.2⟩
    invFun := fun f => ⟨f.1, fun x y => perp_aut_of_height_preserving f.2 x y⟩
    left_inv := fun f => Subtype.ext rfl
    right_inv := fun f => Subtype.ext rfl }
  rw [Fintype.card_congr e, card_height_preserving]

end TwistedF23
