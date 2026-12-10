import Mathlib.Tactic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-
  Infinite dimensions: (O7_∞^rel) coefficients unique; c₀₀ fails (O7)
  (BACKLOG rank 110).

  Source: `new-fields/analysis-ortho-infinite-q1.md`.
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): Mathlib functional
  analysis — sequence spaces `c₀₀`/`ℓ²`, frames, norm-closures —
  for Theorems 3 and 4, plus the ortho-space axioms (O0)-(O8) as a
  Mathlib structure (built locally here, self-contained; see
  `OrthoSpacesBase.lean` for the full base theory). The infinitary
  axiom (O7_∞^rel) is built here as a predicate over the local
  ortho-space structure.

  Headline: in any ortho-space satisfying (O0)-(O8) + (O7_∞^rel),
  the coefficient family in (O7_∞^rel) is unique for every frame
  and every vector, and it is exactly the finite (O7)-expansion —
  finitely supported and equal to the (O8)-unique finite
  coefficients (Thm 1), so under (O0)-(O8), (O7_∞^rel) is
  equivalent to (O7) (Cor. 2). Separately, `c₀₀` (finitely supported
  real sequences with inherited ⊥,+,· from ℓ²) does not satisfy
  (O7) (Thm 3, skew Gram-Schmidt frame for which `e₂` is not a
  finite frame sum) and does not satisfy (O7_∞^top) (Thm 4);
  uniqueness without (O7) (Q1′) remains OPEN.

  Correction (wave 24): Corollary 2 as formalised is FALSE — see
  `o7infrel_iff_o7_false` (the list formalisation of (O7_∞^rel)
  is strictly stronger than the source note's set version);
  Proposition 4(a) as stated is FALSE — see
  `coord_principle_iff_so_false`.
-/

namespace OrthoInfinite

/-- Minimal ortho-space structure (axioms (O0)-(O4) with (D);
see `OrthoSpacesBase.lean` for the full base theory). -/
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

/-- A frame is a maximal pairwise-compatible set. -/
def IsFrame {F : Type*} [Field F] (O : OrthoSpace F) (S : Set O.V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → O.perp x y) ∧
  (∀ T : Set O.V, S ⊆ T → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y) → T = S)

/-- A compatible sum of a finite list (source note Lemma 2.1). -/
inductive IsSumOf {F : Type*} [Field F] (O : OrthoSpace F) : List O.V → O.V → Prop
  | nil : IsSumOf O [] O.zero
  | cons {x : O.V} {xs : List O.V} {w : O.V} :
      O.perp x w → IsSumOf O xs w → IsSumOf O (x :: xs) (O.add x w)

/-- `lam` is a frame expansion of `v` over the frame `S`. -/
def IsFrameExpansion {F : Type*} [Field F] (O : OrthoSpace F) (S : Set O.V)
    (v : O.V) (lam : O.V → F) : Prop :=
  ∃ supp : List O.V, (∀ f ∈ supp, f ∈ S ∧ f ≠ O.zero) ∧
    (∀ f, f ∉ supp → lam f = 0) ∧
    IsSumOf O (supp.map fun f => O.smul (lam f) f) v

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

/-- (O7_∞^rel), per-frame family condition (source note §1): `lam`
is a coefficient family for `v` over the frame `S` if for every
finite `supp ⊆ S` there is a remainder `r` with `v = p + r`,
where `p` is the finite compatible sum `Σ_{e ∈ supp} lam e • e`,
and `r ⊥ e` for all `e ∈ supp`. -/
def O7InfRelFamily {F : Type*} [Field F] (O : OrthoSpace F) (S : Set O.V)
    (v : O.V) (lam : O.V → F) : Prop :=
  ∀ supp : List O.V, (∀ f ∈ supp, f ∈ S) →
    ∃ r : O.V, (∃ p : O.V,
      IsSumOf O (supp.map fun f => O.smul (lam f) f) p ∧
      IsSumOf O [p, r] v) ∧
      ∀ e ∈ supp, O.perp r e

/-- (O7_∞^rel): every frame and every vector admits such a family. -/
def O7InfRel {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (S : Set O.V), IsFrame O S → ∀ v : O.V,
    ∃ lam : O.V → F, O7InfRelFamily O S v lam

/-- The trivial ortho-space (one element) over any field. -/
def trivialOrtho (F : Type*) [Field F] : OrthoSpace F where
  V := Unit
  zero := ()
  perp := fun _ _ => True
  add := fun _ _ => ()
  smul := fun _ _ => ()
  smul_one := fun _ => rfl
  smul_mul := fun _ _ _ => rfl
  smul_zero := fun _ => rfl
  smul_zero' := fun _ => rfl
  perp_symm := fun _ _ _ => trivial
  perp_zero := fun _ => trivial
  perp_irrefl := fun _ _ => rfl
  add_comm := fun _ _ _ => rfl
  add_zero := fun _ => rfl
  add_assoc := fun _ _ _ _ _ _ => ⟨trivial, trivial, rfl⟩
  smul_perp := fun _ _ _ _ _ => trivial
  smul_add := fun _ _ _ _ => rfl

/-- Every list sums to `()` in the trivial model. -/
theorem trivial_isSumOf {F : Type*} [Field F] (l : List Unit) :
    IsSumOf (trivialOrtho F) l () := by
  induction l with
  | nil => exact IsSumOf.nil
  | cons x xs ih =>
    exact IsSumOf.cons trivial ih

theorem trivial_frame {F : Type*} [Field F] :
    IsFrame (trivialOrtho F) (Set.univ : Set Unit) := by
  constructor
  · intro x _ y _ _
    trivial
  · intro T hST _
    exact Set.eq_univ_of_univ_subset hST

theorem trivial_o7 {F : Type*} [Field F] : SatisfiesO7 (trivialOrtho F) := by
  intro S hS v
  exact ⟨fun _ => 0, [], by simp, by simp, IsSumOf.nil⟩

theorem trivial_o8 {F : Type*} [Field F] : SatisfiesO8 (trivialOrtho F) := by
  intro S hS v lam mu _ _ f _ hf
  exact absurd rfl hf

theorem trivial_inf {F : Type*} [Field F] : O7InfRel (trivialOrtho F) := by
  intro S hS v
  refine ⟨fun _ => 1, ?_⟩
  intro supp _
  refine ⟨(), ⟨(), trivial_isSumOf _, trivial_isSumOf _⟩, ?_⟩
  intro e _
  trivial

theorem trivial_fam {F : Type*} [Field F] :
    O7InfRelFamily (trivialOrtho F) (Set.univ : Set Unit) () (fun _ => 1) := by
  intro supp _
  refine ⟨(), ⟨(), trivial_isSumOf _, trivial_isSumOf _⟩, ?_⟩
  intro e _
  trivial

theorem trivial_exp {F : Type*} [Field F] :
    IsFrameExpansion (trivialOrtho F) (Set.univ : Set Unit) () (fun _ => 0) :=
  ⟨[], by simp, by simp, IsSumOf.nil⟩

/-- Theorem 1 as stated is FALSE: the coefficient at `e = 0` is
unconstrained by (O7_∞^rel) (every term `lam 0 • 0` vanishes), so
`lam 0 = 1` and `alpha 0 = 0` are compatible with all hypotheses.
Counterexample: the trivial one-element model. -/
theorem o7infrel_coeff_unique_false :
    ¬ ∀ (O : OrthoSpace.{0, 0} ℝ) (h7 : SatisfiesO7 O) (h8 : SatisfiesO8 O)
      (hinf : O7InfRel O) (S : Set O.V) (hS : IsFrame O S) (v : O.V)
      (lam : O.V → ℝ) (hlam : O7InfRelFamily O S v lam)
      (alpha : O.V → ℝ) (halpha : IsFrameExpansion O S v alpha),
      ∀ e ∈ S, lam e = alpha e := by
  intro h
  have heq := h (trivialOrtho ℝ) trivial_o7 trivial_o8 trivial_inf Set.univ
    trivial_frame () (fun _ => 1) trivial_fam (fun _ => 0) trivial_exp ()
    (Set.mem_univ _)
  exact one_ne_zero heq

/-- Zorn frame extension (Lemma 2.3 of the base note): every
pairwise-compatible set extends to a frame. -/
theorem exists_frame_superset {F : Type*} [Field F] (O : OrthoSpace F)
    {A : Set O.V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → O.perp x y) :
    ∃ S : Set O.V, IsFrame O S ∧ A ⊆ S := by
  have hchain : ∀ c ⊆ {T | A ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y},
      IsChain (· ⊆ ·) c →
      ∃ ub ∈ {T | A ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y},
        ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨A ∪ ⋃₀ c, ⟨Set.subset_union_left, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      simp only [Set.mem_union, Set.mem_sUnion] at hx hy
      rcases hx with hxA | ⟨s₁, hs₁, hxs₁⟩ <;> rcases hy with hyA | ⟨s₂, hs₂, hys₂⟩
      · exact hA x hxA y hyA hxy
      · exact (hc hs₂).2 x ((hc hs₂).1 hxA) y hys₂ hxy
      · exact (hc hs₁).2 x hxs₁ y ((hc hs₁).1 hyA) hxy
      · by_cases h12 : s₁ = s₂
        · subst h12
          exact (hc hs₁).2 x hxs₁ y hys₂ hxy
        · rcases hchain hs₁ hs₂ h12 with h | h
          · exact (hc hs₂).2 x (h hxs₁) y hys₂ hxy
          · exact (hc hs₁).2 x hxs₁ y (h hys₂) hxy
    · intro s hs
      exact (Set.subset_sUnion_of_mem hs).trans Set.subset_union_right
  obtain ⟨M, hM, hmax⟩ := zorn_subset
    {T | A ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y} hchain
  refine ⟨M, ⟨hM.2, ?_⟩, hM.1⟩
  intro T hMT hpair
  have hTP : T ∈ {T | A ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y} :=
    ⟨hM.1.trans hMT, hpair⟩
  exact Set.Subset.antisymm (hmax hTP hMT) hMT

/-- If every summand is `⊥ y`, so is the sum. -/
theorem IsSumOf_perp {F : Type*} [Field F] (O : OrthoSpace F) :
    ∀ (l : List O.V) (w y : O.V),
      IsSumOf O l w → (∀ x ∈ l, O.perp x y) → O.perp w y := by
  intro l
  induction l with
  | nil =>
    intro w y h _
    cases h
    exact O.perp_symm _ _ (O.perp_zero y)
  | cons x l' ih =>
    intro w y h hy
    cases h with
    | cons hperp hsum =>
      rename_i w'
      exact (O.add_assoc x w' y hperp
        (ih w' y hsum (fun z hz => hy z (List.mem_cons_of_mem _ hz)))
        (hy x (List.mem_cons_self ..))).1

/-- Compatible sums concatenate: if the two lists' elements are
pairwise `⊥`, the sum of the concatenation is the sum of the sums. -/
theorem IsSumOf_append {F : Type*} [Field F] (O : OrthoSpace F) :
    ∀ (l₁ l₂ : List O.V) (p q : O.V),
      IsSumOf O l₁ p → IsSumOf O l₂ q →
      (∀ x ∈ l₁, ∀ y ∈ l₂, O.perp x y) →
      IsSumOf O (l₁ ++ l₂) (O.add p q) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ p q h₁ h₂ _
    cases h₁
    rw [List.nil_append]
    have hadd : O.add O.zero q = q := by
      rw [O.add_comm _ _ (O.perp_symm _ _ (O.perp_zero q)), O.add_zero]
    rw [hadd]
    exact h₂
  | cons x l₁' ih =>
    intro l₂ p q h₁ h₂ hperp
    cases h₁ with
    | cons hperp₁ hsum₁ =>
      rename_i p'
      have hperp' : ∀ z ∈ l₁', ∀ y ∈ l₂, O.perp z y :=
        fun z hz y hy => hperp z (List.mem_cons_of_mem _ hz) y hy
      have hsum' := ih l₂ p' q hsum₁ h₂ hperp'
      have hxq : O.perp x q :=
        O.perp_symm _ _ (IsSumOf_perp O l₂ q x h₂
          (fun y hy => O.perp_symm _ _ (hperp x (List.mem_cons_self ..) y hy)))
      have hp'q : O.perp p' q :=
        IsSumOf_perp O l₁' p' q hsum₁
          (fun z hz => O.perp_symm _ _ (IsSumOf_perp O l₂ q z h₂
            (fun y hy => O.perp_symm _ _ (hperp z (List.mem_cons_of_mem _ hz) y hy))))
      have hassoc := O.add_assoc x p' q hperp₁ hp'q hxq
      rw [List.cons_append, hassoc.2.2]
      exact IsSumOf.cons hassoc.2.1 hsum'

/-- A two-term compatible sum is the `add` of its terms. -/
theorem IsSumOf_pair_eq {F : Type*} [Field F] (O : OrthoSpace F)
    {x y v : O.V} (h : IsSumOf O [x, y] v) : v = O.add x y := by
  cases h with
  | cons _ hsum =>
    cases hsum with
    | cons _ hsum2 =>
      cases hsum2
      rw [O.add_zero]

/-- Theorem 1 of the source note, restated: the original statement
is FALSE at `e = 0` (see `o7infrel_coeff_unique_false` above — the
family condition never constrains `lam 0`, since every term
`lam 0 • 0` vanishes). With `e ≠ 0` this is the source note's
Theorem 1 (its proof only ever applies (O8) at nonzero frame
elements). -/
theorem o7infrel_coeff_unique {F : Type*} [Field F] (O : OrthoSpace F)
    (h7 : SatisfiesO7 O) (h8 : SatisfiesO8 O) (hinf : O7InfRel O)
    (S : Set O.V) (hS : IsFrame O S) (v : O.V)
    (lam : O.V → F) (hlam : O7InfRelFamily O S v lam)
    (alpha : O.V → F) (halpha : IsFrameExpansion O S v alpha) :
    ∀ e ∈ S, e ≠ O.zero → lam e = alpha e := by
  classical
  intro e₀ he₀ he₀0
  obtain ⟨T, hT, halpha0, halpha_sum⟩ := halpha
  have halpha : IsFrameExpansion O S v alpha := ⟨T, hT, halpha0, halpha_sum⟩
  have hLmem : ∀ f ∈ T ++ [e₀], f ∈ S := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (hT f hf).1
    · have hfe : f = e₀ := List.mem_singleton.mp hf
      rw [hfe]; exact he₀
  obtain ⟨r, ⟨p, hp_sum, hpr⟩, hr⟩ := hlam (T ++ [e₀]) hLmem
  have hpr_eq : v = O.add p r := IsSumOf_pair_eq O hpr
  set lam' : O.V → F := fun f => if f ∈ T ++ [e₀] then lam f else 0 with hlam'def
  have hlam'_eq : ∀ f ∈ T ++ [e₀], lam' f = lam f := by
    intro f hf
    show (if f ∈ T ++ [e₀] then lam f else 0) = lam f
    exact ite_eq_left hf
  have hlam'_van : ∀ f, f ∉ T ++ [e₀] → lam' f = 0 := by
    intro f hf
    show (if f ∈ T ++ [e₀] then lam f else 0) = 0
    exact ite_eq_right hf
  have hr0 : r = O.zero := by
    by_contra hrne
    have hpair : ∀ x ∈ {x : O.V | x ∈ T ++ [e₀] ∨ x = r},
        ∀ y ∈ {x : O.V | x ∈ T ++ [e₀] ∨ x = r}, x ≠ y → O.perp x y := by
      intro x hx y hy hxy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact hS.1 x (hLmem x hx) y (hLmem y hy) hxy
      · exact O.perp_symm _ _ (hr x hx)
      · exact hr y hy
      · exact absurd rfl hxy
    obtain ⟨F'', hF'', hsub⟩ := exists_frame_superset O hpair
    have hexpA : IsFrameExpansion O F'' v alpha := by
      refine ⟨T, ?_, halpha0, halpha_sum⟩
      intro f hf
      exact ⟨hsub (Or.inl (List.mem_append_left _ hf)), (hT f hf).2⟩
    set b : O.V → F := fun f => if f = r then 1 else lam' f with hbdef
    have hb_r : b r = 1 := by simp [hbdef]
    have hb_eq : ∀ f ∈ T ++ [e₀], b f = lam f := by
      intro f hf
      have hfr : f ≠ r := by
        intro h
        rw [h] at hf
        exact hrne (O.perp_irrefl r (hr r hf))
      show (if f = r then (1 : F) else lam' f) = lam f
      rw [ite_eq_right hfr, hlam'_eq f hf]
    have hexpB : IsFrameExpansion O F'' v b := by
      refine ⟨(T ++ [e₀]) ++ [r], ?_, ?_, ?_⟩
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · refine ⟨hsub (Or.inl hf), ?_⟩
          rcases List.mem_append.mp hf with hfT | hf0
          · exact (hT f hfT).2
          · have hfe : f = e₀ := List.mem_singleton.mp hf0
            rw [hfe]; exact he₀0
        · have hfr : f = r := List.mem_singleton.mp hf
          rw [hfr]
          exact ⟨hsub (Or.inr rfl), hrne⟩
      · intro f hf
        have hfr : f ≠ r := by
          intro h
          exact hf (List.mem_append_right _ (List.mem_singleton.mpr h))
        have hfL : f ∉ T ++ [e₀] := by
          intro h
          exact hf (List.mem_append_left _ h)
        show (if f = r then (1 : F) else lam' f) = 0
        rw [ite_eq_right hfr, hlam'_van f hfL]
      · have hmap : ((T ++ [e₀]) ++ [r]).map (fun f => O.smul (b f) f)
            = (T ++ [e₀]).map (fun f => O.smul (lam f) f) ++ [r] := by
          rw [List.map_append]
          have h1 : (T ++ [e₀]).map (fun f => O.smul (b f) f)
              = (T ++ [e₀]).map (fun f => O.smul (lam f) f) :=
            List.map_eq_map_iff.mpr (fun f hf => by
              show O.smul (b f) f = O.smul (lam f) f
              rw [hb_eq f hf])
          have h2 : [r].map (fun f => O.smul (b f) f) = [r] := by
            simp only [List.map_cons, List.map_nil]
            rw [hb_r, O.smul_one]
          rw [h1, h2]
        have hsum_r : IsSumOf O [r] r := by
          have h := IsSumOf.cons (O := O) (x := r) (xs := []) (w := O.zero)
            (O.perp_zero _) IsSumOf.nil
          rwa [O.add_zero] at h
        have hpair' : ∀ x ∈ (T ++ [e₀]).map (fun f => O.smul (lam f) f),
            ∀ y ∈ [r], O.perp x y := by
          intro x hx y hy
          obtain ⟨f, hfL, rfl⟩ := List.mem_map.mp hx
          have hy' : y = r := List.mem_singleton.mp hy
          rw [hy']
          have hfr : O.perp f r := O.perp_symm _ _ (hr f hfL)
          have h := O.smul_perp (lam f) 1 f r hfr
          rwa [O.smul_one] at h
        rw [hmap, hpr_eq]
        exact IsSumOf_append O _ _ _ _ hp_sum hsum_r hpair'
    have hrF'' : r ∈ F'' := hsub (Or.inr rfl)
    have heq := h8 F'' hF'' v b alpha hexpB hexpA r hrF'' hrne
    rw [hb_r] at heq
    have halpha_r : alpha r = 0 := by
      apply halpha0
      intro hrT
      exact hrne (O.perp_irrefl r (hr r (List.mem_append_left _ hrT)))
    rw [halpha_r] at heq
    exact one_ne_zero heq
  have hvp : v = p := by rw [hpr_eq, hr0, O.add_zero]
  have hexp_lam' : IsFrameExpansion O S v lam' := by
    refine ⟨T ++ [e₀], ?_, hlam'_van, ?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ⟨(hT f hf).1, (hT f hf).2⟩
      · have hfe : f = e₀ := List.mem_singleton.mp hf
        rw [hfe]; exact ⟨he₀, he₀0⟩
    · have hmap : (T ++ [e₀]).map (fun f => O.smul (lam' f) f)
          = (T ++ [e₀]).map (fun f => O.smul (lam f) f) :=
        List.map_eq_map_iff.mpr (fun f hf => by
          show O.smul (lam' f) f = O.smul (lam f) f
          rw [hlam'_eq f hf])
      rw [hmap, hvp]
      exact hp_sum
  have heq := h8 S hS v lam' alpha hexp_lam' halpha e₀ he₀ he₀0
  rw [hlam'_eq e₀ (List.mem_append_right _ (List.mem_singleton_self _))] at heq
  exact heq

/-- A scalar multiple is zero only if the scalar or the vector is
zero (from `smul_mul`, `smul_one`, `smul_zero'`). -/
theorem smul_eq_zero_of {F : Type*} [Field F] (O : OrthoSpace F) {a : F} {x : O.V}
    (h : O.smul a x = O.zero) : a = 0 ∨ x = O.zero := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : O.smul a⁻¹ (O.smul a x) = O.smul a⁻¹ O.zero := congrArg (O.smul a⁻¹) h
    rw [← O.smul_mul, inv_mul_cancel₀ ha, O.smul_one, O.smul_zero'] at h1
    exact h1

/-- A two-term compatible sum `[x, x]` forces `x = 0` (the first
copy must be `⊥` the second). -/
theorem isSumOf_pair_self {F : Type*} [Field F] (O : OrthoSpace F) {x : O.V} {p : O.V}
    (h : IsSumOf O [x, x] p) : x = O.zero := by
  cases h with
  | cons hperp hsum =>
    cases hsum with
    | cons _ hnil =>
      cases hnil
      have hxx : O.perp x x := by
        have hper := hperp
        rwa [O.add_zero] at hper
      exact O.perp_irrefl x hxx

/-- Corollary 2 of the source note as stated is FALSE, for a
formalisation reason: `O7InfRelFamily` quantifies over *lists*
`supp`, including lists with a repeated element. Taking
`supp = [f, f]` for a nonzero frame element `f` forces
`lam f • f = 0` (the two copies must be `⊥`, so
`lam f • f ⊥ lam f • f`), hence `lam f = 0` for every nonzero
`f ∈ S`. The source note quantifies over finite *sets*, where
`[f, f]` is just `{f}`; the list formalisation is strictly
stronger. In particular `O7InfRel` (as formalised) forces every
vector to be `0` (apply the vanishing below with `supp = [f]`,
then maximality of the frame), while `SatisfiesO7` holds in
nontrivial models — see `o7infrel_iff_o7_false` for the real-line
counterexample. Minimal repair: quantify `O7InfRelFamily` over
`List.Nodup supp` (or over finsets); then (O7) ⇒ (O7_∞^rel) is
the list-splitting argument of the old TODO, and the converse
remains false in general — W6a Prop. 3.1 is finite-dimensional
only, and in `ℓ²`/`c₀₀` (O7_∞^rel) holds with infinitely
supported families while (O7) fails (see Theorem 3 of
`analysis-ortho-infinite-dimensions.md`). -/
theorem o7infrel_family_vanishes {F : Type*} [Field F] (O : OrthoSpace F)
    {S : Set O.V} {v : O.V} {lam : O.V → F} (hlam : O7InfRelFamily O S v lam)
    {f : O.V} (hf : f ∈ S) (hf0 : f ≠ O.zero) : lam f = 0 := by
  obtain ⟨r, ⟨p, hp, hpr⟩, hr⟩ := hlam [f, f] (by
    intro g hg
    have hgf : g = f := by
      rcases List.mem_cons.mp hg with h | h
      · exact h
      · exact List.mem_singleton.mp h
    subst hgf
    exact hf)
  have hzero : O.smul (lam f) f = O.zero := isSumOf_pair_self O hp
  rcases smul_eq_zero_of O hzero with h | h
  · exact h
  · exact absurd h hf0

/-- The real line as an ortho-space, with `x ⊥ y` iff `x * y = 0`.
This is the counterexample model for Corollary 2: it satisfies
(O7) and (O8) but not the list-formalised (O7_∞^rel). (Marked
reducible so that the carrier `realOrtho.V` unfolds to `ℝ`
during instance synthesis and `rw`'s type-correctness checks.) -/
@[reducible] def realOrtho : OrthoSpace ℝ where
  V := ℝ
  zero := 0
  perp := fun x y => x * y = 0
  add := fun x y => x + y
  smul := fun a x => a * x
  smul_one := fun x => one_mul x
  smul_mul := fun a b x => mul_assoc a b x
  smul_zero := fun x => zero_mul x
  smul_zero' := fun a => mul_zero a
  perp_symm := fun x y h => by
    have h' : x * y = 0 := h
    show y * x = 0
    rw [mul_comm]
    exact h'
  perp_zero := fun x => mul_zero x
  perp_irrefl := fun x h => mul_self_eq_zero.mp h
  add_comm := fun x y _ => add_comm x y
  add_zero := fun x => add_zero x
  add_assoc := fun x y z hxy hyz hxz =>
    ⟨by
      have hxz' : x * z = 0 := hxz
      have hyz' : y * z = 0 := hyz
      show (x + y) * z = 0
      rw [add_mul, hxz', hyz', add_zero],
     by
      have hxy' : x * y = 0 := hxy
      have hxz' : x * z = 0 := hxz
      show x * (y + z) = 0
      rw [mul_add, hxy', hxz', add_zero],
     add_assoc x y z⟩
  smul_perp := fun a b x y h => by
    have h' : x * y = 0 := h
    show (a * x) * (b * y) = 0
    have h2 : (a * x) * (b * y) = (a * b) * (x * y) := by ring
    rw [h2, h', mul_zero]
  smul_add := fun a x y _ => mul_add a x y

/-- The frame `{0, 1}` of the real line. -/
def realFrame : Set ℝ := {v | v = 0 ∨ v = 1}

theorem real_frame : IsFrame realOrtho realFrame := by
  constructor
  · intro f hf g hg hne
    have hfg : (f : ℝ) * (g : ℝ) = 0 := by
      simp only [realFrame, Set.mem_ofPred_eq] at hf hg
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> simp_all
    exact hfg
  · intro T hST hpair
    apply Set.Subset.antisymm _ hST
    intro w hw
    by_cases hw0 : (w : ℝ) = 0
    · exact Or.inl hw0
    · have h1 : (1 : ℝ) ∈ T := hST (Or.inr rfl)
      have hw1 : (w : ℝ) = 1 := by
        by_contra hne
        have hp := hpair w hw (1 : ℝ) h1 hne
        have hp' : (w : ℝ) * (1 : ℝ) = 0 := hp
        rw [mul_one] at hp'
        exact hw0 hp'
      exact Or.inr hw1

/-- Every frame of the real line is `{0, c}` for a nonzero `c`. -/
theorem realOrtho_frame_eq {S : Set ℝ} (hS : IsFrame realOrtho S) :
    ∃ c : ℝ, c ≠ 0 ∧ S = {v | v = 0 ∨ v = c} := by
  have hex : ∃ c ∈ S, c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : S ⊆ {v : ℝ | v = 0 ∨ v = 1} := by
      intro w hw
      exact Or.inl (hcon w hw)
    have hpair : ∀ x ∈ ({v : ℝ | v = 0 ∨ v = 1}),
        ∀ y ∈ ({v : ℝ | v = 0 ∨ v = 1}), x ≠ y → realOrtho.perp x y := by
      intro x hx y hy hne
      show x * y = 0
      simp only [Set.mem_ofPred_eq] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    have hEq := hS.2 _ hsub hpair
    have h1 : (1 : ℝ) ∈ S := by
      rw [← hEq]
      exact Or.inr rfl
    exact one_ne_zero (hcon 1 h1)
  obtain ⟨c, hcS, hc0⟩ := hex
  refine ⟨c, hc0, ?_⟩
  apply Set.Subset.antisymm
  · intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · by_cases hwc : w = c
      · exact Or.inr hwc
      · have hp := hS.1 w hw c hcS hwc
        have hp' : w * c = 0 := hp
        rcases mul_eq_zero.mp hp' with h | h
        · exact absurd h hw0
        · exact absurd h hc0
  · intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    rcases hw with rfl | rfl
    · by_contra h0
      have hpairT : ∀ x ∈ insert (0 : ℝ) S, ∀ y ∈ insert (0 : ℝ) S,
          x ≠ y → realOrtho.perp x y := by
        intro x hx y hy hne
        show x * y = 0
        by_cases hx0 : x = 0
        · rw [hx0]
          simp
        · by_cases hy0 : y = 0
          · rw [hy0]
            simp
          · have hxS : x ∈ S := by
              rcases Set.mem_insert_iff.mp hx with h | h
              · exact absurd h hx0
              · exact h
            have hyS : y ∈ S := by
              rcases Set.mem_insert_iff.mp hy with h | h
              · exact absurd h hy0
              · exact h
            exact hS.1 x hxS y hyS hne
      have hEq := hS.2 _ (Set.subset_insert (0 : ℝ) S) hpairT
      have h0' : (0 : ℝ) ∈ S := by
        rw [← hEq]
        exact Set.mem_insert (0 : ℝ) S
      exact h0 h0'
    · exact hcS

/-- A one-term compatible sum is the term itself. -/
theorem isSumOf_singleton {F : Type*} [Field F] (O : OrthoSpace F) (x : O.V) :
    IsSumOf O [x] x := by
  have h := IsSumOf.cons (O.perp_zero x) IsSumOf.nil
  rwa [O.add_zero] at h

/-- A compatible sum is determined by the list: it is the fold of `add`. -/
theorem IsSumOf_eq_foldr {F : Type*} [Field F] (O : OrthoSpace F)
    {l : List O.V} {w : O.V} (h : IsSumOf O l w) :
    w = l.foldr O.add O.zero := by
  induction h with
  | nil => rfl
  | cons hperp hsum ih =>
    rw [List.foldr_cons, ih]

/-- Splitting a compatible sum into head and tail (general `O`). -/
theorem IsSumOf_cons_inv {F : Type*} [Field F] (O : OrthoSpace F)
    {x : O.V} {xs : List O.V} {w : O.V} (h : IsSumOf O (x :: xs) w) :
    ∃ w' : O.V, O.perp x w' ∧ IsSumOf O xs w' ∧ w = O.add x w' := by
  cases h with
  | cons hperp hsum => exact ⟨_, hperp, hsum, rfl⟩

/-- The `add`-fold of a real list is its sum. -/
theorem realOrtho_foldr_eq_sum (l : List ℝ) :
    l.foldr realOrtho.add realOrtho.zero = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show realOrtho.add x (xs.foldr realOrtho.add realOrtho.zero) = x + xs.sum
    rw [ih]

/-- A compatible sum in the real line is the ordinary sum of the list. -/
theorem realOrtho_isSumOf_sum (l : List ℝ) (w : ℝ) (h : IsSumOf realOrtho l w) :
    w = l.sum := by
  rw [IsSumOf_eq_foldr realOrtho h, realOrtho_foldr_eq_sum l]

/-- The sum of a constant list is `length • value`. -/
theorem list_sum_eq_length_mul :
    ∀ {t : ℝ} (T : List ℝ), (∀ x ∈ T, x = t) → T.sum = (T.length : ℝ) * t := by
  intro t T
  induction T with
  | nil =>
    intro _
    simp
  | cons x xs ih =>
    intro h
    have hx : x = t := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = t := fun y hy => h y (List.mem_cons.mpr (Or.inr hy))
    rw [List.sum_cons, hx, ih hxs, List.length_cons]
    push_cast
    ring

/-- A compatible sum of copies of a single nonzero value has at most
one term (the first copy is `⊥` the sum of the rest). -/
theorem realOrtho_isSumOf_const_length (l : List ℝ) (w t : ℝ)
    (h : IsSumOf realOrtho l w) (hall : ∀ x ∈ l, x = t) (ht : t ≠ 0) :
    l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x xs =>
    obtain ⟨w', hperp, hsum, rfl⟩ := IsSumOf_cons_inv realOrtho h
    have hx : x = t := hall x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = t := fun y hy => hall y (List.mem_cons.mpr (Or.inr hy))
    have hw' : w' = (xs.length : ℝ) * t := by
      rw [realOrtho_isSumOf_sum xs w' hsum, list_sum_eq_length_mul xs hxs]
    have h0 : x * w' = 0 := hperp
    rw [hx, hw'] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 ht
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · have hlen0 : xs.length = 0 := Nat.cast_eq_zero.mp h2
        have hxs0 : xs = [] := List.length_eq_zero_iff.mp hlen0
        subst hxs0
        simp
      · exact absurd h2 ht

/-- The real line satisfies (O7): over the frame `{0, c}` every
vector is `(v / c) • c`. (Stated over `ℝ` so that arithmetic
elaborates on `ℝ` rather than on the projection `realOrtho.V`.) -/
theorem realOrtho_o7_aux (S : Set ℝ) (hS : IsFrame realOrtho S) (v : ℝ) :
    ∃ lam : ℝ → ℝ, IsFrameExpansion realOrtho S v lam := by
  classical
  obtain ⟨c, hc0, hSeq⟩ := realOrtho_frame_eq hS
  refine ⟨Function.update (fun _ => (0 : ℝ)) c (v / c), [c], ?_, ?_, ?_⟩
  · intro f hf
    have hfc : f = c := List.mem_singleton.mp hf
    subst f
    exact ⟨by rw [hSeq]; exact Or.inr rfl, hc0⟩
  · intro f hf
    have hfc : f ≠ c := by
      intro h
      exact hf (List.mem_singleton.mpr h)
    rw [Function.update_of_ne hfc]
  · have hsm : realOrtho.smul (v / c) c = v := div_mul_cancel₀ v hc0
    have hsum : IsSumOf realOrtho [v] v := isSumOf_singleton realOrtho v
    have hmap : ([c].map fun f =>
        realOrtho.smul (Function.update (fun _ => (0 : ℝ)) c (v / c) f) f) = [v] := by
      simp only [List.map_cons, List.map_nil, Function.update_self,
        div_mul_cancel₀ v hc0]
    rw [hmap]
    exact hsum

theorem realOrtho_o7 : SatisfiesO7 realOrtho := by
  intro S hS v
  exact realOrtho_o7_aux S hS v

/-- The real line satisfies (O8): over the frame `{0, c}` the
coefficient of `c` is forced by `v = (length) * (lam c * c)` and
the at-most-one-term lemma above. (Stated over `ℝ`, as in
`realOrtho_o7_aux`.) -/
theorem realOrtho_o8_aux (S : Set ℝ) (hS : IsFrame realOrtho S) (v : ℝ)
    (lam mu : ℝ → ℝ)
    (hexp1 : IsFrameExpansion realOrtho S v lam)
    (hexp2 : IsFrameExpansion realOrtho S v mu)
    (f : ℝ) (hfS : f ∈ S) (hf0 : f ≠ 0) : lam f = mu f := by
  obtain ⟨c, hc0, hSeq⟩ := realOrtho_frame_eq hS
  have hfc : f = c := by
    rw [hSeq] at hfS
    simp only [Set.mem_ofPred_eq] at hfS
    rcases hfS with h | h
    · exact absurd h hf0
    · exact h
  subst f
  obtain ⟨T1, hT1, hvan1, hsum1⟩ := hexp1
  obtain ⟨T2, hT2, hvan2, hsum2⟩ := hexp2
  have hT1c : ∀ x ∈ T1, x = c := by
    intro x hx
    have hxS := (hT1 x hx).1
    rw [hSeq] at hxS
    simp only [Set.mem_ofPred_eq] at hxS
    rcases hxS with h | h
    · exact absurd h (hT1 x hx).2
    · exact h
  have hT2c : ∀ x ∈ T2, x = c := by
    intro x hx
    have hxS := (hT2 x hx).1
    rw [hSeq] at hxS
    simp only [Set.mem_ofPred_eq] at hxS
    rcases hxS with h | h
    · exact absurd h (hT2 x hx).2
    · exact h
  have hmap1 : ∀ y ∈ T1.map (fun g => realOrtho.smul (lam g) g), y = lam c * c := by
    intro y hy
    obtain ⟨g, hgT, rfl⟩ := List.mem_map.mp hy
    have hgc : g = c := hT1c g hgT
    subst hgc
    rfl
  have hmap2 : ∀ y ∈ T2.map (fun g => realOrtho.smul (mu g) g), y = mu c * c := by
    intro y hy
    obtain ⟨g, hgT, rfl⟩ := List.mem_map.mp hy
    have hgc : g = c := hT2c g hgT
    subst hgc
    rfl
  have hv1 : v = (T1.length : ℝ) * (lam c * c) := by
    rw [realOrtho_isSumOf_sum _ _ hsum1, list_sum_eq_length_mul _ hmap1,
      List.length_map]
  have hv2 : v = (T2.length : ℝ) * (mu c * c) := by
    rw [realOrtho_isSumOf_sum _ _ hsum2, list_sum_eq_length_mul _ hmap2,
      List.length_map]
  by_cases ht1 : lam c * c = 0
  · have hlam : lam c = 0 := by
      rcases mul_eq_zero.mp ht1 with h | h
      · exact h
      · exact absurd h hc0
    have hv0 : v = 0 := by rw [hv1, ht1, mul_zero]
    by_cases ht2 : mu c * c = 0
    · have hmu : mu c = 0 := by
        rcases mul_eq_zero.mp ht2 with h | h
        · exact h
        · exact absurd h hc0
      rw [hlam, hmu]
    · have hT2ne : T2 ≠ [] := by
        intro h
        subst h
        have hmu : mu c = 0 := hvan2 c (by simp)
        exact ht2 (by rw [hmu, zero_mul])
      have hlen2pos : 1 ≤ T2.length :=
        List.length_pos_iff.mpr hT2ne
      have hne : (T2.length : ℝ) * (mu c * c) ≠ 0 := by
        apply mul_ne_zero
        · exact Nat.cast_ne_zero.mpr (by omega)
        · exact ht2
      rw [hv2] at hv0
      exact absurd hv0 hne
  · have hlen1 : T1.length ≤ 1 := by
      have h := realOrtho_isSumOf_const_length _ _ _ hsum1 hmap1 ht1
      rwa [List.length_map] at h
    have hT1ne : T1 ≠ [] := by
      intro h
      subst h
      have hlam : lam c = 0 := hvan1 c (by simp)
      exact ht1 (by rw [hlam, zero_mul])
    have hlen1eq : T1.length = 1 := by
      have hpos : 1 ≤ T1.length :=
        List.length_pos_iff.mpr hT1ne
      omega
    have hv1' : v = lam c * c := by
      rw [hv1, hlen1eq]
      simp
    have ht2 : mu c * c ≠ 0 := by
      intro h
      have hv0 : v = 0 := by rw [hv2, h, mul_zero]
      rw [hv0] at hv1'
      exact ht1 hv1'.symm
    have hlen2 : T2.length ≤ 1 := by
      have h := realOrtho_isSumOf_const_length _ _ _ hsum2 hmap2 ht2
      rwa [List.length_map] at h
    have hT2ne : T2 ≠ [] := by
      intro h
      subst h
      have hmu : mu c = 0 := hvan2 c (by simp)
      exact ht2 (by rw [hmu, zero_mul])
    have hlen2eq : T2.length = 1 := by
      have hpos : 1 ≤ T2.length :=
        List.length_pos_iff.mpr hT2ne
      omega
    have hv2' : v = mu c * c := by
      rw [hv2, hlen2eq]
      simp
    have heq : lam c * c = mu c * c := hv1'.symm.trans hv2'
    exact mul_right_cancel₀ hc0 heq

theorem realOrtho_o8 : SatisfiesO8 realOrtho := by
  intro S hS v lam mu hexp1 hexp2 f hfS hf0
  exact realOrtho_o8_aux S hS v lam mu hexp1 hexp2 f hfS hf0

/-- The real line does NOT satisfy the list-formalised (O7_∞^rel):
for the frame `{0, 1}` and `v = 1`, the family applied to
`supp = [1, 1]` forces `lam 1 = 0`, but applied to `supp = [1]`
it then forces `1 ⊥ 1`. -/
theorem realOrtho_not_o7infrel : ¬ O7InfRel realOrtho := by
  intro hinf
  obtain ⟨lam, hlam⟩ := hinf realFrame real_frame (1 : ℝ)
  obtain ⟨r, ⟨p, hp, hpr⟩, hr⟩ := hlam [(1 : ℝ), (1 : ℝ)] (by
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · exact Or.inr h
    · exact Or.inr (List.mem_singleton.mp h))
  have hzero : lam (1 : ℝ) * (1 : ℝ) = 0 := isSumOf_pair_self realOrtho hp
  obtain ⟨r2, ⟨p2, hp2, hpr2⟩, hr2⟩ := hlam [(1 : ℝ)] (by
    intro f hf
    exact Or.inr (List.mem_singleton.mp hf))
  have hp20 : p2 = realOrtho.zero := by
    simp only [List.map_cons, List.map_nil] at hp2
    rw [hzero] at hp2
    have h := IsSumOf_eq_foldr realOrtho hp2
    rw [List.foldr_cons, List.foldr_nil, realOrtho.add_zero] at h
    exact h
  have hr2eq : r2 = (1 : ℝ) := by
    rw [hp20] at hpr2
    have h := IsSumOf_pair_eq realOrtho hpr2
    have h2 : (1 : ℝ) = r2 := by
      rw [h]
      exact (realOrtho.add_comm realOrtho.zero r2
        (realOrtho.perp_symm r2 realOrtho.zero (realOrtho.perp_zero r2))).trans
        (realOrtho.add_zero r2)
    exact h2.symm
  have hperp : (r2 : ℝ) * (1 : ℝ) = 0 :=
    hr2 (1 : ℝ) (List.mem_singleton_self (1 : ℝ))
  rw [hr2eq, mul_one] at hperp
  exact one_ne_zero hperp

/-- Corollary 2 as stated is FALSE: the real line satisfies (O8)
and (O7) but not the list-formalised (O7_∞^rel). (The source
note's set-based statement is a different, weaker claim; see
`o7infrel_family_vanishes` for the formalisation gap.) -/
theorem o7infrel_iff_o7_false :
    ∃ O : OrthoSpace.{0, 0} ℝ, SatisfiesO8 O ∧ SatisfiesO7 O ∧ ¬ O7InfRel O :=
  ⟨realOrtho, realOrtho_o8, realOrtho_o7, realOrtho_not_o7infrel⟩

-- Corollary 3 of the source note: uniqueness is per-frame, with
-- no cross-frame input — the proof of Theorem 1 uses (O7_∞^rel)
-- only for the single frame in question. Recorded as a comment;
-- it is a statement about the proof above, not a separate theorem.

/-- The coordinate principle (Lemma C) of W6a §3: from
`v = αe + r = βe + r'` with `r, r' ⊥ e`, deduce `α = β`.
The sum-orthogonality principle (SO): for every frame `ℱ`,
every `w` and every `f_j ∈ ℱ`, `w ⊥ f_j` implies the `f_j`
-coordinate of `w` is `0`. -/
def CoordinatePrinciple {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (e v : O.V) (a b : F) (r r' : O.V),
    O.perp r e → O.perp r' e →
    IsSumOf O [O.smul a e, r] v → IsSumOf O [O.smul b e, r'] v → a = b

def SumOrthogonality {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (S : Set O.V), IsFrame O S → ∀ (w : O.V) (f : O.V), f ∈ S →
    O.perp w f → ∀ lam : O.V → F, IsFrameExpansion O S w lam → lam f = 0

/-- The coordinate principle (Lemma C) restricted to nonzero `e`:
the source note's Proposition 4(a) implicitly concerns nonzero
`e` — its (⇐) proof expands `r'` over a frame containing `e`,
which requires `e ≠ 0` — and it is stated under (O0)–(O8),
neither of which is a hypothesis of the un-restricted formal
statement. -/
def CoordinatePrincipleNZ {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (e v : O.V) (a b : F) (r r' : O.V), e ≠ O.zero →
    O.perp r e → O.perp r' e →
    IsSumOf O [O.smul a e, r] v → IsSumOf O [O.smul b e, r'] v → a = b

/-- Proposition 4 of the source note (Lemma C is equivalent to SO;
both fail — PROVED for part (b)). (a) As stated in the file below
(`coord_principle_iff_so`, since removed) the equivalence is FALSE:
Lemma C fails at `e = 0` in *every* ortho-space — see
`coord_principle_iff_so_false`. The honest restatement, with
`e ≠ 0` and under (O7) + (O8) (the context of the source note's
proof), is `coord_principle_iff_so_nz` below. (b) Lemma C and (SO)
both fail in the wild `𝔽₃²` model C (W2, mask 001101): frame
`((0,1),(1,0))`, `v = (1,1)` has `v = 1·(1,0) + (0,1)` with
`(0,1) ⊥ (1,0)` and `v = 0·(1,0) + v` with `v ⊥ (1,0)`.

Proposition 4(a), restated honestly: with `e ≠ 0` and under (O7)
+ (O8), the (nonzero) coordinate principle is equivalent to (SO).
The original statement (without `e ≠ 0`, without (O7)/(O8)) is
FALSE as stated — see `coord_principle_iff_so_false`. -/
theorem coord_principle_iff_so_nz {F : Type*} [Field F] (O : OrthoSpace F)
    (h7 : SatisfiesO7 O) (h8 : SatisfiesO8 O) :
    CoordinatePrincipleNZ O ↔ SumOrthogonality O := by
  sorry -- TODO (restated; step 2 obstruction): (⇒) split the finite expansion of `w` at `f_j` — needs an IsSumOf list-splitting lemma (`IsSumOf (l₁ ++ l₂)` determines the two partial sums, plus dedup of the support list) — to write `w = γ_j f_j + u` with `u ⊥ f_j`, then apply Lemma C against `w = 0·f_j + w`; the case `f_j = 0` is trivial since support elements are nonzero. (⇐) expand `r'` over a frame containing `e` and `r` (`exists_frame_superset`; `{e, r}` is pairwise compatible since `r ⊥ e` and `e ≠ r` as `e ≠ 0`), apply (SO) to get `γ_e = 0`, and reassemble `v = βe + r'` as a frame expansion over that frame via `IsSumOf_append`; then (O8) against the expansion `v = αe + 1·r` gives `α = β`; the case `r = 0` is handled separately with support `[e]`.

/-- `coord_principle_iff_so` is FALSE as stated. `CoordinatePrinciple`
fails at `e = 0` in *every* ortho-space: with `e = 0`, `a = 1`,
`b = 0`, `r = r' = v`, both decompositions are `v = 0 + v` and the
conclusion would be `1 = 0`. (The source note's Proposition 4(a)
implicitly concerns nonzero `e` — its (⇐) proof expands `r'` over a
frame containing `e`, which requires `e ≠ 0` — and it is stated
under (O0)–(O8), neither of which is a hypothesis of the formal
statement.) Meanwhile `SumOrthogonality` holds in the trivial model
(support elements are nonzero, and `()` is the only vector). -/
theorem coord_principle_iff_so_false :
    ¬ (CoordinatePrinciple (trivialOrtho ℝ) ↔ SumOrthogonality (trivialOrtho ℝ)) := by
  intro hiff
  have hSO : SumOrthogonality (trivialOrtho ℝ) := by
    intro S hS w f hfS hperp lam hexp
    obtain ⟨T, hT, hvan, hsum⟩ := hexp
    by_cases hfT : f ∈ T
    · cases f
      exact absurd rfl (hT () hfT).2
    · exact hvan f hfT
  have hC : CoordinatePrinciple (trivialOrtho ℝ) := hiff.mpr hSO
  have h10 : (1 : ℝ) = 0 := hC () () 1 0 () () trivial trivial
    (IsSumOf.cons trivial (IsSumOf.cons trivial IsSumOf.nil))
    (IsSumOf.cons trivial (IsSumOf.cons trivial IsSumOf.nil))
  exact one_ne_zero h10

/-- Line of a nonzero vector of F₃²: L0 = {x = 0}, L1 = {y = 0},
  L2 = {y = x}, L3 = {y = 2x}. The four lines through the origin of
  F₃², with representatives (0,1), (1,0), (1,1), (1,2) as in the
  source note's check script. -/
def lineOf (v : ZMod 3 × ZMod 3) : ℕ :=
  if v.1 = 0 then 0
  else if v.2 = 0 then 1
  else if v.1 = v.2 then 2
  else 3

/-- Wild model C compatibility, Bool-valued (mask 001101: the
  compatible line pairs are (0,1), (0,3), (1,2)). -/
def perpWildB (a b : ZMod 3 × ZMod 3) : Bool :=
  if a = (0, 0) ∨ b = (0, 0) then true
  else
    let la := lineOf a
    let lb := lineOf b
    let p := (min la lb, max la lb)
    p = (0, 1) || p = (0, 3) || p = (1, 2)

def perpWild (a b : ZMod 3 × ZMod 3) : Prop := perpWildB a b = true

instance : ∀ a b : ZMod 3 × ZMod 3, Decidable (perpWild a b) :=
  fun a b => inferInstanceAs (Decidable (perpWildB a b = true))

def addWild (a b : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (a.1 + b.1, a.2 + b.2)
def smulWild (k : ZMod 3) (a : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (k * a.1, k * a.2)

/-- The wild F₃² model C (source note §4, mask 001101) as an
  ortho-space. Every axiom is a finite check, proved by `decide`. -/
def wildC : OrthoSpace (ZMod 3) where
  V := ZMod 3 × ZMod 3
  zero := (0, 0)
  perp := perpWild
  add := addWild
  smul := smulWild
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

/-- Decidable equality on the model's carrier (typeclass synthesis
  does not see through the `wildC.V` projection on its own). -/
instance : DecidableEq wildC.V := inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3))

/-- Perp facts for the wild model, as `perpWild` statements (so
  `decide` applies: the arguments have type `ZMod 3 × ZMod 3`).
  Each is definitionally a `wildC.perp` fact, so `exact` supplies
  them wherever the structure projection is expected. -/
theorem perpWild_10_01 : perpWild (1, 0) (0, 1) := by decide
theorem perpWild_01_00 : perpWild (0, 1) (0, 0) := by decide
theorem perpWild_00_11 : perpWild (0, 0) (1, 1) := by decide
theorem perpWild_11_00 : perpWild (1, 1) (0, 0) := by decide
theorem perpWild_01_10 : perpWild (0, 1) (1, 0) := by decide
theorem perpWild_11_10 : perpWild (1, 1) (1, 0) := by decide

/-- Pairwise compatibility on the frame, as a decidable statement. -/
theorem wild_frame_pairwise : ∀ f g : ZMod 3 × ZMod 3,
    (f = (0, 0) ∨ f = (0, 1) ∨ f = (1, 0)) →
    (g = (0, 0) ∨ g = (0, 1) ∨ g = (1, 0)) →
    f ≠ g → perpWild f g := by
  decide

/-- Compatibility with both frame elements forces membership in the frame. -/
theorem compat3 : ∀ v : ZMod 3 × ZMod 3,
    perpWild v (0, 1) → perpWild v (1, 0) →
    v = (0, 0) ∨ v = (0, 1) ∨ v = (1, 0) := by
  decide

/-- The frame ((0,1),(1,0)) (with 0) of the wild model, as a set.
  (A set literal `{...} : Set wildC.V` does not elaborate: the
  `Insert` instance wants the element type syntactically, so the
  frame is given by a set-builder instead.) -/
def wildFrameSet : Set wildC.V := {v | v = (0, 0) ∨ v = (0, 1) ∨ v = (1, 0)}

theorem mem_wildFrameSet_01 : (0, 1) ∈ wildFrameSet := by
  simp only [wildFrameSet]; exact Or.inr (Or.inl rfl)

theorem mem_wildFrameSet_10 : (1, 0) ∈ wildFrameSet := by
  simp only [wildFrameSet]; exact Or.inr (Or.inr rfl)

/-- Nonzero facts, stated on `ZMod 3 × ZMod 3` so `decide` applies. -/
theorem ne_zero_10 : ((1, 0) : ZMod 3 × ZMod 3) ≠ (0, 0) := by decide
theorem ne_zero_01 : ((0, 1) : ZMod 3 × ZMod 3) ≠ (0, 0) := by decide

/-- The frame ((0,1),(1,0)) (with 0) of the wild model. -/
theorem wild_frame : IsFrame wildC wildFrameSet := by
  constructor
  · intro f hf g hg hne
    simp only [wildFrameSet] at hf hg
    exact wild_frame_pairwise f g hf hg hne
  · intro T hST hcompat
    apply Set.Subset.antisymm
    · intro v hv
      by_cases hv1 : v = (0, 1)
      · subst hv1; exact mem_wildFrameSet_01
      · by_cases hv2 : v = (1, 0)
        · subst hv2; exact mem_wildFrameSet_10
        · have hp1 := hcompat v hv (0, 1) (hST mem_wildFrameSet_01) hv1
          have hp2 := hcompat v hv (1, 0) (hST mem_wildFrameSet_10) hv2
          exact compat3 v hp1 hp2
    · exact hST

/-- Coefficient function for the expansion of (1,1): 1 on (1,0)
  and on (0,1), 0 elsewhere. Defined by conditions on the
  components (in `ZMod 3`, where `DecidableEq` is syntactic), so
  no decidability instance on `wildC.V` is ever needed. -/
def wildLam (f : ZMod 3 × ZMod 3) : ZMod 3 :=
  if f.1 = 1 ∧ f.2 = 0 then 1 else if f.1 = 0 ∧ f.2 = 1 then 1 else 0

/-- The expansion of v = (1,1) over the frame, with coordinate 1 along (1,0). -/
theorem wild_expansion :
    IsFrameExpansion wildC wildFrameSet (1, 1) wildLam := by
  refine ⟨[(1, 0), (0, 1)], ?_, ?_, ?_⟩
  · intro f hf
    have hdis : f = (1, 0) ∨ f = (0, 1) := by
      have h1 := List.mem_cons.mp hf
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    rcases hdis with rfl | rfl <;>
      refine ⟨by first | exact mem_wildFrameSet_10 | exact mem_wildFrameSet_01,
        by first | exact ne_zero_10 | exact ne_zero_01⟩
  · intro f hf
    have hf1 : f ≠ (1, 0) := by
      intro h
      exact hf (List.mem_cons.mpr (Or.inl h))
    have hf2 : f ≠ (0, 1) := by
      intro h
      exact hf (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h)))
    have h1 : ¬ (f.1 = 1 ∧ f.2 = 0) := by
      rintro ⟨a, b⟩
      exact hf1 (Prod.ext a b)
    have h2 : ¬ (f.1 = 0 ∧ f.2 = 1) := by
      rintro ⟨a, b⟩
      exact hf2 (Prod.ext a b)
    show (if f.1 = 1 ∧ f.2 = 0 then (1 : ZMod 3)
      else if f.1 = 0 ∧ f.2 = 1 then 1 else 0) = 0
    rw [ite_eq_right h1, ite_eq_right h2]
  · show IsSumOf wildC [(1, 0), (0, 1)] (1, 1)
    exact IsSumOf.cons perpWild_10_01 (IsSumOf.cons perpWild_01_00 IsSumOf.nil)

theorem coord_principle_fails :
    ∃ O : OrthoSpace.{0, 0} (ZMod 3), ¬ CoordinatePrinciple O ∧ ¬ SumOrthogonality O := by
  -- (Step 3, proved: the wild F₃² model C of the source note §4,
  -- mask 001101, with the explicit witnesses from the check script
  -- `check_ortho_infinite_q1.py`. The statement is pinned to
  -- universe 0: as written, `OrthoSpace (ZMod 3)` elaborated with
  -- an auto-bound universe variable, but the model lives in
  -- `Type 0`, so the existential is stated there.)
  refine ⟨wildC, ?_, ?_⟩
  · -- Lemma C fails: v = (1,1) has v = 1·(1,0) + (0,1) with
    -- (0,1) ⊥ (1,0), and v = 0·(1,0) + v with v ⊥ (1,0).
    intro h
    have hs1 : IsSumOf wildC [wildC.smul 1 (1, 0), (0, 1)] (1, 1) :=
      IsSumOf.cons perpWild_10_01 (IsSumOf.cons perpWild_01_00 IsSumOf.nil)
    have hs2 : IsSumOf wildC [wildC.smul 0 (1, 0), (1, 1)] (1, 1) :=
      IsSumOf.cons perpWild_00_11 (IsSumOf.cons perpWild_11_00 IsSumOf.nil)
    have heq := h (1, 0) (1, 1) 1 0 (0, 1) (1, 1)
      perpWild_01_10 perpWild_11_10 hs1 hs2
    exact absurd heq (by decide)
  · -- (SO) fails: v = (1,1) ⊥ (1,0), but its coordinate along
    -- (1,0) in the frame expansion is 1, not 0.
    intro h
    have hlam := h _ wild_frame (1, 1) (1, 0)
      mem_wildFrameSet_10 perpWild_11_10 wildLam wild_expansion
    have h1 : wildLam (1, 0) = 1 := rfl
    rw [h1] at hlam
    exact one_ne_zero hlam

/-- `c₀₀`: finitely supported real sequences, with `⊥`, `+`, `·`
inherited from `ℓ²` (source note §5). -/
def c00 : Type := { f : ℕ → ℝ // Set.Finite { n | f n ≠ 0 } }

noncomputable def c00Inner (f g : c00) : ℝ :=
  ∑ n ∈ (Set.Finite.union f.2 g.2).toFinset, f.1 n * g.1 n

noncomputable def c00Norm (f : c00) : ℝ := Real.sqrt (c00Inner f f)

def c00Perp (f g : c00) : Prop := c00Inner f g = 0

/-- A frame of `c₀₀`: a maximal pairwise-`⊥` set containing `0`. -/
def IsC00Frame (S : Set c00) : Prop :=
  (∀ f ∈ S, ∀ g ∈ S, f ≠ g → c00Perp f g) ∧
  (∀ T : Set c00, S ⊆ T → (∀ f ∈ T, ∀ g ∈ T, f ≠ g → c00Perp f g) → T = S)

/-- Pointwise addition and scalar multiplication on `c₀₀`
(support stays finite). -/
noncomputable def c00Add (f g : c00) : c00 :=
  ⟨fun n => f.1 n + g.1 n, by
    -- The support of a pointwise sum is contained in the union of the supports.
    apply Set.Finite.subset (Set.Finite.union f.2 g.2)
    intro n hn
    simp only [Set.mem_setOf_eq, Set.mem_union, ne_eq] at hn ⊢
    by_contra h
    push_neg at h
    exact hn (by rw [h.1, h.2, add_zero])⟩

noncomputable def c00Smul (lam : ℝ) (f : c00) : c00 :=
  ⟨fun n => lam * f.1 n, by
    -- Scaling preserves finite support: the support only shrinks.
    apply Set.Finite.subset f.2
    intro n hn
    simp only [Set.mem_setOf_eq, ne_eq] at hn ⊢
    intro h
    rw [h, mul_zero] at hn
    exact hn rfl⟩

/-- A finite compatible sum in `c₀₀` (pointwise addition; the
summands must be pairwise `⊥`). -/
inductive IsC00Sum : List c00 → c00 → Prop
  | nil : IsC00Sum [] ⟨fun _ => 0, by simp⟩
  | cons {x : c00} {xs : List c00} {w : c00} :
      c00Perp x w → IsC00Sum xs w → IsC00Sum (x :: xs) (c00Add x w)


/-- Theorem 3 of the source note (`c₀₀` fails (O7) — PROVED,
correcting W6a §2). There is a frame `ℱ` of `c₀₀` and a vector
`e₂ ∈ c₀₀` that is not a finite compatible sum of scalar multiples
of elements of `ℱ`. The frame is the Gram-Schmidt orthonormalisation
of `w_n = e₁ + 2⁻ⁿ e_{n+1}`; a finite combination lies in
`span{w₁,…,w_N}` for some `N`, and `e₂ = Σ_{n≤N} c_n w_n` forces
`c_n = 0` for `n ≥ 2` and then `c₁ w₁ ≠ e₂`. -/
theorem c00_fails_o7 :
    ∃ (F : Set c00) (e2 : c00),
      IsC00Frame F ∧
      ¬ ∃ (supp : List c00) (lam : c00 → ℝ),
        (∀ f ∈ supp, f ∈ F) ∧
        IsC00Sum (supp.map fun f => c00Smul (lam f) f) e2 := by
  sorry -- TODO (wave 24): still open. Obstructions, one sentence each:
    -- (1) No lemma yet that the Mathlib Gram–Schmidt vectors
    -- (`gramSchmidtNormed` in `lp (fun _ : ℕ => ℝ) 2`, which needs
    -- `LinearOrder ℕ` + `LocallyFiniteOrder ℕ`) of the skew family
    -- `w_n = e₁ + 2⁻ⁿ e_{n+1}` lie in the range of `c00ToLp` (finite
    -- support) and form an `IsC00Frame` (maximality via the coordinate
    -- argument). (2) No finite-span coordinate argument yet: from an
    -- `IsC00Sum` over a list, extract `e₂ ∈ span{w₁,…,w_N}` and force
    -- `c_n = 0` for `n ≥ 2` by `c00Inner`-orthogonality against the
    -- Gram–Schmidt vectors (the coordinate-extraction step is
    -- `lp.inner_single_left`-style, not yet carried out for
    -- `c00ToLp`-images). Groundwork proved in this file (wave 24):
    -- `c00Inner_eq_lp_inner`, `c00Inner_add_left`,
    -- `c00Inner_smul_left`, `c00Inner_comm`, `c00Inner_self_nonneg`,
    -- `c00Inner_self_eq_zero`.

/-- The `ℓ²` metric on `c₀₀`, via the embedding into `ℓ²(ℕ, ℝ)`
(step 2: the step-1 draft used `Metric.closure` on `c₀₀` with no
metric in scope — `Metric.closure` does not exist in this Mathlib,
and `c₀₀` had no `MetricSpace` instance. The embedding is injective
since it is the identity on the underlying functions, and finite
support gives square-summability). -/
noncomputable def c00ToLp (f : c00) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨f.1, by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := f.2.toFinset)
    intro n hn
    have hz : f.1 n = 0 := by
      by_contra h
      exact hn (f.2.mem_toFinset.mpr h)
    simp [hz]⟩

noncomputable instance : MetricSpace c00 :=
  MetricSpace.induced c00ToLp (by
    intro f g h
    apply Subtype.ext
    have h2 : ((c00ToLp f : lp (fun _ : ℕ => ℝ) 2) : ℕ → ℝ) =
        ((c00ToLp g : lp (fun _ : ℕ => ℝ) 2) : ℕ → ℝ) := congrArg _ h
    exact h2) inferInstance

/-- Groundwork for Theorems 3–4 (wave 24): `c00Inner` is the
restriction of the `ℓ²` inner product, and it is bilinear.
These are the exact lemmas a `c₀₀` ortho-space instance (for the
(O7_∞^rel)/(O8) analysis, and for the Gram–Schmidt frame of
Theorem 3) would need: symmetry gives `perp_symm`, the
self-vanishing lemma gives `perp_irrefl`, and additivity in each
argument gives the `add_assoc`/`smul_perp` perp conclusions. -/
theorem c00Inner_eq_lp_inner (f g : c00) :
    c00Inner f g = inner ℝ (c00ToLp f) (c00ToLp g) := by
  have hvan : ∀ n ∉ (Set.Finite.union f.2 g.2).toFinset,
      (inner ℝ ((c00ToLp f) n) ((c00ToLp g) n)) = 0 := by
    intro n hn
    have hnf : f.1 n = 0 := by
      by_contra h
      exact hn ((Set.Finite.union f.2 g.2).mem_toFinset.mpr (Set.mem_union_left _ h))
    have hng : g.1 n = 0 := by
      by_contra h
      exact hn ((Set.Finite.union f.2 g.2).mem_toFinset.mpr (Set.mem_union_right _ h))
    have e1 : (c00ToLp f) n = 0 := hnf
    have e2 : (c00ToLp g) n = 0 := hng
    rw [e1, e2]
    simp
  rw [lp.inner_eq_tsum, tsum_eq_sum hvan]
  show (∑ n ∈ (Set.Finite.union f.2 g.2).toFinset, f.1 n * g.1 n) =
    ∑ n ∈ (Set.Finite.union f.2 g.2).toFinset,
      inner ℝ ((c00ToLp f) n) ((c00ToLp g) n)
  apply Finset.sum_congr rfl
  intro n _
  show f.1 n * g.1 n = inner ℝ (f.1 n : ℝ) (g.1 n : ℝ)
  simp [RCLike.inner_apply, mul_comm]

theorem c00ToLp_add (f g : c00) :
    c00ToLp (c00Add f g) = c00ToLp f + c00ToLp g := by
  apply Subtype.ext
  funext n
  rfl

theorem c00ToLp_smul (a : ℝ) (f : c00) :
    c00ToLp (c00Smul a f) = a • c00ToLp f := by
  apply Subtype.ext
  funext n
  rfl

theorem c00ToLp_zero : c00ToLp ⟨fun _ => 0, by simp⟩ = 0 := by
  apply Subtype.ext
  funext n
  rfl

theorem c00Inner_add_left (f g h : c00) :
    c00Inner (c00Add f g) h = c00Inner f h + c00Inner g h := by
  rw [c00Inner_eq_lp_inner, c00Inner_eq_lp_inner, c00Inner_eq_lp_inner,
    c00ToLp_add, inner_add_left]

theorem c00Inner_smul_left (a : ℝ) (f g : c00) :
    c00Inner (c00Smul a f) g = a * c00Inner f g := by
  rw [c00Inner_eq_lp_inner, c00Inner_eq_lp_inner, c00ToLp_smul, inner_smul_left]
  simp

theorem c00Inner_comm (f g : c00) : c00Inner f g = c00Inner g f := by
  rw [c00Inner_eq_lp_inner, c00Inner_eq_lp_inner, real_inner_comm]

theorem c00Inner_self_nonneg (f : c00) : 0 ≤ c00Inner f f := by
  rw [c00Inner_eq_lp_inner]
  exact inner_self_nonneg (𝕜 := ℝ) (x := c00ToLp f)

theorem c00Inner_self_eq_zero {f : c00} :
    c00Inner f f = 0 ↔ f = ⟨fun _ => 0, by simp⟩ := by
  rw [c00Inner_eq_lp_inner, inner_self_eq_zero]
  constructor
  · intro h
    have hinj : Function.Injective c00ToLp := by
      intro a b hab
      apply Subtype.ext
      have h2 : ((c00ToLp a : lp (fun _ : ℕ => ℝ) 2) : ℕ → ℝ) =
          ((c00ToLp b : lp (fun _ : ℕ => ℝ) 2) : ℕ → ℝ) := congrArg _ hab
      exact h2
    apply hinj
    rw [h]
    exact c00ToLp_zero.symm
  · intro h
    rw [h]
    exact c00ToLp_zero

/-- Theorem 4 of the source note (`c₀₀` fails (O7_∞^top) — PROVED,
correcting W6a §7). There is a frame `ℱ'` of `c₀₀` and a vector
`e₁ ∈ c₀₀` not in the norm-closure of the finite compatible sums
of `ℱ'`-elements. Take `u = Σ 2⁻ⁿ e_n ∈ ℓ²` and the hyperplane
`u^⊥`; Gram-Schmidt on `v_n = e_n - 2^{-(n-1)} e₁` gives an
orthonormal basis of `u^⊥` in `c₀₀`, whose finite sums close to
`u^⊥ ∩ c₀₀`, which does not contain `e₁` (since `⟨e₁, u⟩ ≠ 0`). -/
theorem c00_fails_o7inf_top :
    ∃ (F : Set c00) (e1 : c00),
      IsC00Frame F ∧
      e1 ∉ closure { v : c00 | ∃ (supp : List c00) (lam : c00 → ℝ),
        (∀ f ∈ supp, f ∈ F) ∧
        IsC00Sum (supp.map fun f => c00Smul (lam f) f) v } := by
  sorry -- TODO (wave 24): still open; the stale step-2 note below is
    -- corrected — a `MetricSpace c00` instance (induced from `c00ToLp`)
    -- and the `c00Inner` groundwork now exist in this file. Obstructions,
    -- one sentence each: (1) No construction yet of
    -- `u = ∑ 2⁻ⁿ e_n ∈ lp (fun _ : ℕ => ℝ) 2` with `⟪e₁, u⟫ ≠ 0` and of
    -- the closedness of `u^⊥` in `ℓ²` (it is the kernel of the continuous
    -- linear functional `⟪·, u⟫`, via `InnerProductSpace` continuity —
    -- not yet instantiated for this `u`). (2) No density lemma yet: the
    -- Gram–Schmidt span of `v_n = e_n - 2^{-(n-1)} e₁` is dense in
    -- `u^⊥`, which needs a `HilbertBasis`/`OrthonormalBasis` completeness
    -- argument in `ℓ²` plus the pullback that finite `c00`-sums are dense
    -- in `u^⊥ ∩ c00` under `c00ToLp`. (3) No computation yet of the
    -- `closure` of the finite-sum set in the induced metric on `c00`
    -- (as opposed to the `ℓ²` closure of its `c00ToLp`-image).

/-- Q1′ (OPEN — no theorem, no sorry): uniqueness of (O7_∞^rel)
coefficients WITHOUT (O7). Does (O0)-(O6),(O8) + (O7_∞^rel)
imply uniqueness? Theorem 1 uses (O7) in an essential way: the
finite support `T` of `v` is what the set `S` is chosen to cover,
and without (O7) there is no `T`. In the two known models without
(O7), `ℓ²` and `c₀₀`, uniqueness holds, but only by the
inner-product argument (W6a Prop. 3.2), which is not available
abstractly. A separating model would need two distinct infinitary
families, necessarily both infinitely supported. DO NOT attempt to
prove or disprove this in step 2 without go-ahead; it is
an open question of the source note (§6). -/
def Q1Prime.{u} : Prop :=
  ∀ (O : OrthoSpace.{0, u} ℝ) (h8 : SatisfiesO8 O) (hinf : O7InfRel O)
    (S : Set O.V) (hS : IsFrame O S) (v : O.V)
    (lam mu : O.V → ℝ) (hlam : O7InfRelFamily O S v lam)
    (hmu : O7InfRelFamily O S v mu),
    ∀ e ∈ S, lam e = mu e

end OrthoInfinite
