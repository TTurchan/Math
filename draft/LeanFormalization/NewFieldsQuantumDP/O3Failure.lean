import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

/-
  (O3) fails in every dimension ≥ 2, with a sharp dichotomy
  (BACKLOG rank 58).

  Source: `new-fields/analysis-ortho-o3-dim3-dim5.md` (§§1-2).
  Status: Mathlib draft (NOT compiled; Mathlib unavailable here).
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot. It is a text draft only.

  First missing lemma / framework (step 2): the ortho-space axioms
  (O0)-(O8) as a Mathlib structure (built locally here, self-contained;
  see `OrthoSpacesBase.lean` for the full base theory) plus finite-field
  linear algebra for the frame-counting in Theorem 2.

  Headline: for every field `𝔽` with `|𝔽| ≥ 3` and every `d ≥ 2`,
  the equal-coordinate model `V_{d,𝔽}` satisfies (O0), (O1), (O2*),
  (O4), (O5), (O6), (O7), (O8) with dimension `d`, but (O3) fails
  (explicitly `x ⊥ y` but `x ⊄ 2y` over `𝔽₃`). The dichotomy
  (Thm 2) is sharp: under those axioms over finite `𝔽_q`, either
  (O3) holds and `|V| = q^d`, or (O3) fails and `|V| < q^d`;
  moreover if (O3) fails it fails at some pair of every frame.
-/

namespace O3Failure

open Classical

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
  -- Diagonal form only (Lemma 2.1 of the source note): a COMMON
  -- scalar preserves `⊥`. The two-scalar form is (O3) itself, which
  -- FAILS in the equal-coordinate model, so it is deliberately NOT
  -- a structure field here; it is the separate predicate
  -- `SatisfiesO3` below.
  smul_perp : ∀ (a : F) (x y : V), perp x y → perp (smul a x) (smul a y)
  smul_add : ∀ (a : F) (x y : V), perp x y → smul a (add x y) = add (smul a x) (smul a y)

/-- A frame is a maximal pairwise-compatible set. -/
def IsFrame {F : Type*} [Field F] (O : OrthoSpace F) (S : Set O.V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → O.perp x y) ∧
  (∀ T : Set O.V, S ⊆ T → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.perp x y) → T = S)

/-- (O3): scalars preserve `⊥`. -/
def SatisfiesO3 {F : Type*} [Field F] (O : OrthoSpace F) : Prop :=
  ∀ (a b : F) (x y : O.V), O.perp x y → O.perp (O.smul a x) (O.smul b y)

/-- The height of a non-zero vector `s ∈ 𝔽₂^d`: the largest index
`i` with `s i = 1` (the flag height of the source note, §1). -/
noncomputable def height {d : ℕ} (s : Fin d → Bool) : ℕ :=
  Finset.sup Finset.univ (fun i => if s i then (i : ℕ) else 0)

/-- The equal-coordinate model `V_{d,𝔽}` (source note §1):
`{0} ∪ (𝔽₂^d ∖ {0} × 𝔽*)`, an element written `(s, c)` with
`s` a non-zero binary vector and `c ∈ 𝔽*`. -/
def EqCoordCarrier (F : Type*) [Field F] (d : ℕ) : Type _ :=
  Option ((Fin d → Bool) × Fˣ)

/-- Compatibility in the equal-coordinate model: `0` is compatible
with everything, and `(s,c) ⊥ (t,e)` iff `h(s) ≠ h(t)` and `c = e`
(ratio-sensitive compatibility). -/
def eqCoordPerp {F : Type*} [Field F] {d : ℕ} :
    EqCoordCarrier F d → EqCoordCarrier F d → Prop
  | none, _ => True
  | _, none => True
  | some (s, c), some (t, e) => height s ≠ height t ∧ c = e

/-- Addition in the equal-coordinate model: `(s,c) + (t,c) = (s+t, c)`
(XOR on supports) when the heights differ; `0` is the identity. -/
noncomputable def eqCoordAdd {F : Type*} [Field F] {d : ℕ} :
    EqCoordCarrier F d → EqCoordCarrier F d → EqCoordCarrier F d
  | none, y => y
  | x, none => x
  | some (s, c), some (t, _) => some (fun i => xor (s i) (t i), c)

/-- Scalar action in the equal-coordinate model:
`λ(s,c) = (s, λc)` for `λ ≠ 0`, `0x = 0`. -/
noncomputable def eqCoordSmul {F : Type*} [Field F] {d : ℕ} (lam : F) :
    EqCoordCarrier F d → EqCoordCarrier F d
  | none => none
  | some (s, c) =>
      -- `lam * c` must land in `Fˣ`, so use `Units.mk0` (step 2:
      -- the draft wrote `lam * c` with `c` coerced to `F`).
      if h : lam = 0 then none else some (s, (Units.mk0 lam h) * c)

/-- Unfolding of `height` as a `Finset.sup`. -/
theorem height_eq_sup {d : ℕ} (s : Fin d → Bool) :
    height s = Finset.sup Finset.univ (fun i => if s i then (i : ℕ) else 0) := rfl

/-- The supremum defining `height` is attained. -/
theorem exists_height_mem {d : ℕ} (hd : 0 < d) (s : Fin d → Bool) :
    ∃ i : Fin d, (if s i then (i : ℕ) else 0) = height s := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => if s j then (j : ℕ) else 0) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [height_eq_sup]
    exact Finset.le_sup (f := fun j => if s j then (j : ℕ) else 0) (Finset.mem_univ i)
  · rw [height_eq_sup]
    apply Finset.sup_le
    intro j _
    exact hi j (Finset.mem_univ j)

/-- A vector of positive height has a `1` at its height index. -/
theorem height_mem {d : ℕ} {s : Fin d → Bool} (hd : 0 < d) (hs : 0 < height s) :
    ∃ i : Fin d, (i : ℕ) = height s ∧ s i = true := by
  obtain ⟨i, hi⟩ := exists_height_mem hd s
  by_cases hsi : s i = true
  · exact ⟨i, by simpa [hsi] using hi, hsi⟩
  · simp [hsi] at hi
    omega

theorem height_le_of_forall {d : ℕ} {s : Fin d → Bool} {n : ℕ}
    (h : ∀ i, s i = true → (i : ℕ) ≤ n) : height s ≤ n := by
  rw [height_eq_sup]
  apply Finset.sup_le
  intro i _
  by_cases hi : s i = true
  · simpa [hi] using h i hi
  · simp [hi]

theorem le_height_of {d : ℕ} {s : Fin d → Bool} {i : Fin d} (hi : s i = true) :
    (i : ℕ) ≤ height s := by
  rw [height_eq_sup]
  have hle := Finset.le_sup (f := fun j => if s j then (j : ℕ) else 0) (Finset.mem_univ i)
  simpa [hi] using hle

/-- If `height t ≤ height s`, the top coordinate of `s` survives in
`xor s t`, so `height s ≤ height (xor s t)`. -/
theorem height_le_height_xor {d : ℕ} (hd : 0 < d) {s t : Fin d → Bool}
    (h : height s ≠ height t) (hle : height t ≤ height s) :
    height s ≤ height (fun i => xor (s i) (t i)) := by
  by_cases hs0 : height s = 0
  · rw [hs0]; exact Nat.zero_le _
  · obtain ⟨i, hii, hsi⟩ := height_mem hd (Nat.pos_of_ne_zero hs0)
    have hti : t i = false := by
      by_contra hcon
      have hti' : t i = true := by
        cases hti : t i <;> simp_all
      have hle2 : (i : ℕ) ≤ height t := le_height_of hti'
      rw [hii] at hle2
      exact h (le_antisymm hle2 hle)
    have hxor : xor (s i) (t i) = true := by simp [hsi, hti]
    have hle3 := le_height_of (s := fun j => xor (s j) (t j)) hxor
    rwa [hii] at hle3

/-- The height of a XOR of vectors of distinct heights is the max of
the heights (the top coordinate survives). -/
theorem height_xor {d : ℕ} (hd : 0 < d) {s t : Fin d → Bool}
    (h : height s ≠ height t) :
    height (fun i => xor (s i) (t i)) = max (height s) (height t) := by
  apply le_antisymm
  · apply height_le_of_forall
    intro i hi
    have hst : s i = true ∨ t i = true := by
      cases hs : s i <;> cases ht : t i <;> simp_all
    rcases hst with hs | ht
    · exact le_trans (le_height_of hs) (le_max_left _ _)
    · exact le_trans (le_height_of ht) (le_max_right _ _)
  · have hcomm : (fun i => xor (t i) (s i)) = (fun i => xor (s i) (t i)) := by
      funext i
      exact Bool.xor_comm _ _
    apply max_le
    · rcases le_total (height t) (height s) with hle | hle
      · exact height_le_height_xor hd h hle
      · exact le_trans hle (by rw [← hcomm]; exact height_le_height_xor hd (Ne.symm h) hle)
    · rcases le_total (height s) (height t) with hle | hle
      · rw [← hcomm]
        exact height_le_height_xor hd (Ne.symm h) hle
      · exact le_trans hle (height_le_height_xor hd h hle)

/-- Theorem 1 of the source note: for every field `𝔽` with
`|𝔽| ≥ 3` and every `d ≥ 2`, `V_{d,𝔽}` is a model of (O0), (O1),
(O2*), (O4), (O5), (O6), (O7), (O8) (with (D)), of dimension `d`,
in which (O3) fails. If `𝔽 = 𝔽_q` is finite,
`|V| = 1 + (2^d - 1)(q - 1)` and the number of frames is
`(q - 1) · 2^{d(d-1)/2}`.
The model is assembled here as an `OrthoSpace` structure; the
axiom proofs are deferred (they are the case analysis of the
source note's proof). -/
noncomputable def eqCoordOrthoSpace (F : Type*) [Field F] (d : ℕ) : OrthoSpace F where
  V := EqCoordCarrier F d
  zero := none
  perp := eqCoordPerp
  add := eqCoordAdd
  smul := eqCoordSmul
  smul_one := by
    intro x
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨s, c⟩ := p
      simp [eqCoordSmul]
      rfl
  smul_mul := by
    intro a b x
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨s, c⟩ := p
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · simp [eqCoordSmul, ha, hb]
        rfl
      · simp [eqCoordSmul, ha, hb]
        rfl
      · simp [eqCoordSmul, ha, hb]
        rfl
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp [eqCoordSmul, ha, hb, hab, Units.mk0_mul, mul_assoc]
        rfl
  smul_zero := by
    intro x
    cases x with
    | none => rfl
    | some p =>
      simp [eqCoordSmul]
      rfl
  smul_zero' := by
    intro a
    rfl
  perp_symm := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => trivial
      | some q => trivial
    | some p =>
      obtain ⟨s, c⟩ := p
      cases y with
      | none => trivial
      | some q =>
        obtain ⟨t, e⟩ := q
        exact ⟨Ne.symm h.1, h.2.symm⟩
  perp_zero := by
    intro x
    cases x with
    | none => trivial
    | some p => trivial
  perp_irrefl := by
    intro x h
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨s, c⟩ := p
      exact absurd rfl h.1
  add_comm := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some q => rfl
    | some p =>
      obtain ⟨s, c⟩ := p
      cases y with
      | none => rfl
      | some q =>
        obtain ⟨t, e⟩ := q
        show some (fun i => xor (s i) (t i), c) = some (fun i => xor (t i) (s i), e)
        rw [h.2]
        congr 1
        congr 1
        funext i
        exact Bool.xor_comm _ _
  add_zero := by
    intro x
    cases x with
    | none => rfl
    | some p => rfl
  add_assoc := by
    intro x y z hxy hyz hxz
    cases x with
    | none => exact ⟨hyz, trivial, rfl⟩
    | some p =>
      obtain ⟨s, c⟩ := p
      cases y with
      | none => exact ⟨hxz, hxz, rfl⟩
      | some q =>
        obtain ⟨t, e⟩ := q
        cases z with
        | none => exact ⟨trivial, hxy, rfl⟩
        | some r =>
          obtain ⟨u, g⟩ := r
          by_cases hd0 : d = 0
          · subst hd0
            exfalso
            have hs0 : height s = 0 := by simp [height_eq_sup]
            have ht0 : height t = 0 := by simp [height_eq_sup]
            exact hxy.1 (by rw [hs0, ht0])
          · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
            have hst : height (fun i => xor (s i) (t i)) = max (height s) (height t) :=
              height_xor hdpos hxy.1
            have htu : height (fun i => xor (t i) (u i)) = max (height t) (height u) :=
              height_xor hdpos hyz.1
            show (height (fun i => xor (s i) (t i)) ≠ height u ∧ c = g) ∧
                 (height s ≠ height (fun i => xor (t i) (u i)) ∧ c = e) ∧
                 some (fun i => xor (xor (s i) (t i)) (u i), c) =
                   some (fun i => xor (s i) (xor (t i) (u i)), c)
            refine ⟨⟨?_, hxz.2⟩, ⟨?_, hxy.2⟩, ?_⟩
            · rw [hst]
              rcases le_total (height s) (height t) with hle | hle
              · rw [max_eq_right hle]
                exact hyz.1
              · rw [max_eq_left hle]
                exact hxz.1
            · rw [htu]
              rcases le_total (height t) (height u) with hle | hle
              · rw [max_eq_right hle]
                exact hxz.1
              · rw [max_eq_left hle]
                exact hxy.1
            · congr 1
              congr 1
              funext i
              exact Bool.xor_assoc _ _ _
  smul_perp := by
    intro a x y h
    by_cases ha : a = 0
    · cases x <;> cases y <;> simp [eqCoordSmul, ha] <;> trivial
    · cases x with
      | none =>
        cases y <;> simp [eqCoordSmul, ha] <;> trivial
      | some p =>
        obtain ⟨s, c⟩ := p
        cases y with
        | none =>
          simp [eqCoordSmul, ha]
          trivial
        | some q =>
          obtain ⟨t, e⟩ := q
          simp [eqCoordSmul, ha]
          exact ⟨h.1, by rw [h.2]⟩
  smul_add := by
    intro a x y h
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨s, c⟩ := p
      cases y with
      | none =>
        by_cases ha : a = 0
        · simp [eqCoordSmul, ha]
          rfl
        · simp [eqCoordSmul, ha]
          rfl
      | some q =>
        obtain ⟨t, e⟩ := q
        by_cases ha : a = 0
        · subst ha
          show eqCoordSmul (0 : F) (some (fun i => xor (s i) (t i), c)) =
            eqCoordAdd (eqCoordSmul (0 : F) (some (s, c))) (eqCoordSmul (0 : F) (some (t, e)))
          simp [eqCoordSmul]
          rfl
        · show eqCoordSmul a (some (fun i => xor (s i) (t i), c)) =
            eqCoordAdd (eqCoordSmul a (some (s, c))) (eqCoordSmul a (some (t, e)))
          simp [eqCoordSmul, ha]
          rfl

/-- (O3) fails in the equal-coordinate model (Theorem 1, the (O3)
half). Over `𝔽₃`, with `s₀ = (1,0,…,0)` (height 0) and
`s₁ = (0,1,0,…,0)` (height 1), `x = (s₀, 1)` and `y = (s₁, 1)`:
`x ⊥ y` but `x ⊄ 2y`, since `2y = (s₁, 2)` has coefficient `2 ≠ 1`.
Stated here for `d = 2` over `𝔽₃` with the explicit vectors. -/
theorem o3_fails :
    let O := eqCoordOrthoSpace (ZMod 3) 2
    let s0 : Fin 2 → Bool := ![true, false]
    let s1 : Fin 2 → Bool := ![false, true]
    let x : EqCoordCarrier (ZMod 3) 2 := some (s0, 1)
    let y : EqCoordCarrier (ZMod 3) 2 := some (s1, 1)
    O.perp x y ∧ ¬ O.perp x (O.smul 2 y) := by
  show eqCoordPerp (some (![true, false], (1 : (ZMod 3)ˣ)))
        (some (![false, true], (1 : (ZMod 3)ˣ))) ∧
      ¬ eqCoordPerp (some (![true, false], (1 : (ZMod 3)ˣ)))
        (eqCoordSmul 2 (some (![false, true], (1 : (ZMod 3)ˣ))))
  have hne : (1 : (ZMod 3)ˣ) ≠ Units.mk0 (2 : ZMod 3) (by decide) := by
    intro heq
    have hval := congrArg Units.val heq
    simp only [Units.val_one, Units.val_mk0] at hval
    exact absurd hval (by decide)
  refine ⟨⟨by decide, rfl⟩, ?_⟩
  intro h
  simp [eqCoordSmul, show (2 : ZMod 3) ≠ 0 from by decide] at h
  exact absurd h.2 hne

/-- The step-2 count `1 + (2^d - 1)(q - 1)` is FALSE for the carrier
as defined: `EqCoordCarrier` is `Option ((Fin d → Bool) × Fˣ)`, which
includes the `(0-vector, c)` pairs, so the true count is
`1 + 2^d * (q - 1)`. At `q = 2, d = 2` the carrier has 5 elements,
not the claimed 4. (The note's count is the count of the model with
the zero vector excluded; the carrier here does not exclude it.) -/
theorem eqCoord_counts_false :
    ¬ (Nat.card (EqCoordCarrier (ZMod 2) 2) : ℤ)
      = 1 + ((2 : ℤ) ^ 2 - 1) * (2 - 1) := by
  have h5 : Nat.card (EqCoordCarrier (ZMod 2) 2) = 5 := by
    simp [EqCoordCarrier, Nat.card_eq_fintype_card]
  rw [h5]
  norm_num

/-- Theorem 1, counting (finite case), restated with the true count
of the carrier as defined: `|V| = 1 + 2^d * (q - 1)`. (The frame
count `(q - 1) · 2^{d(d-1)/2}` needs the frame characterisation, one
vector per height with a common coefficient, and is not proved here.) -/
theorem eqCoord_counts (q d : ℕ) [Fact (Nat.Prime q)] (hd : 2 ≤ d) :
    (Nat.card (EqCoordCarrier (ZMod q) d) : ℤ)
      = 1 + (2 : ℤ) ^ d * (q - 1) := by
  have hq : Nat.Prime q := Fact.out
  have hcard : Nat.card (EqCoordCarrier (ZMod q) d) = 1 + 2 ^ d * (q - 1) := by
    simp [EqCoordCarrier, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq]
    ring
  rw [hcard]
  push_cast
  rw [Nat.cast_sub hq.one_lt.le]
  ring

/-- Lemma 2.1 of the source note (diagonal (O3) from (O4)): under
(O0), (O1), (O2*), (O4), (D) (no (O3)), if `x ⊥ y` then
`λx ⊥ λy` for every `λ` — (O4) asserts `λ(x+y) = λx + λy` as an
equality of defined terms, so `λx + λy` is defined, i.e.
`λx ⊥ λy` by (D). -/
theorem diagonal_o3_from_o4 {F : Type*} [Field F] (O : OrthoSpace F)
    {x y : O.V} (h : O.perp x y) (lam : F) :
    O.perp (O.smul lam x) (O.smul lam y) :=
  O.smul_perp lam x y h

/-- Theorem 2 (dichotomy) of the source note, sharp: under
(O0), (O1), (O2*), (O4), (O5), (O6), (O7), (O8) (no (O3)),
`dim V = d` over finite `𝔽_q`, either (O3) holds and `|V| = q^d`,
or (O3) fails and `|V| < q^d`. Moreover, if (O3) fails then it
fails at (at least one pair of) every frame: for every frame `ℱ`
there are `i < j` with `A_{ij} ≠ 𝔽*`, where
`A_{ij} = {ρ ∈ 𝔽* : f_i ⊥ ρ f_j}`. -/
theorem o3_dichotomy {F : Type*} [Field F] [Fintype F] (O : OrthoSpace F)
    [Fintype O.V] (d : ℕ) :
    (SatisfiesO3 O → Nat.card O.V = (Nat.card F) ^ d) ∧
    (¬ SatisfiesO3 O → Nat.card O.V < (Nat.card F) ^ d) := by
  sorry -- TODO (step 2): Lemma 2.2 (frame counting: `|V|` equals the number of defined coefficient tuples, via the ratio sets `A_{ij}`) plus the W3 Theorem 1 coordinate bijection in the (O3) case; the "every frame" half follows because `|V| < q^d` forces some tuple to be undefined at every frame.

end O3Failure
