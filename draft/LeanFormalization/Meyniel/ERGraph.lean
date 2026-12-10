import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import LeanFormalization.Meyniel.RobberBound

/-
# The ER(q) polarity graph — Mathlib DRAFT (step 4, framework-building project 1)

Source: `~/workspace/meyniel/analysis-meyniel-secant-generalization.md` and the
WS2/WS3 polarity work; design in `~/workspace/lean-formalization/step4-progress.md`,
"Framework-building — Project 1: ER(q) polarity-graph + copNumber bridge (DESIGN)".

Points of `PG(2, F)` are canonical representatives
`{v : Fin 3 → F // v ≠ 0 ∧ first-nonzero-coordinate = 1}` over a finite field `F`;
adjacency `u ~ v` iff `u ≠ v ∧ u • v = 0` (dot product). This is well-defined on
the quotient because `(c • u) ⬝ᵥ (d • v) = c * d * (u ⬝ᵥ v)` and `c * d ≠ 0`.

Dot product: `dotProduct` (`v ⬝ᵥ w = ∑ i, v i * w i`); for `Fin 3` it
unfolds by `Fin.sum_univ_three` to `v 0 * w 0 + v 1 * w 1 + v 2 * w 2`.

Enumeration convention (verified against
`~/workspace/meyniel/polarity_ws3/graphs/er7.graph` by the Python check
`/tmp/check_er7.py`, 2026-12-10): canonical reps in lex order of
`product(range(q), repeat=3)` — the `polarity_prime` convention in
`~/workspace/meyniel/expander_ws3/build_expander_ws3.py`. The check confirms:
`polarity_prime(7)` adjacency matches `er7.graph` exactly; vertex 0 = `(0,0,1)`,
`N(0) = {1,8,15,22,29,36,43,50}`; vertex 8 = `(1,0,0)`, `N(8) = {0,..,7}`;
the closed-form enumeration (index 0 ↦ `(0,0,1)`, indices 1–7 ↦ `(0,1,i-1)`,
index `8+7a+b` ↦ `(1,a,b)`) reproduces the `polarity_prime` order exactly.
Degrees are 7 or 8; there are 8 absolute points (self-orthogonal).

Limitation: prime `q` first (`F = ZMod q`). Prime powers `q = 8, 9` need a `GF(q)`
type (not `ZMod q`, which is not a field for composite `q`); the construction
here is stated for an arbitrary finite field `F`, so it applies as soon as such
a type is supplied — but the `Fin 57` enumeration is specific to `ZMod 7`.

Results proved here: canonical-scaling existence/uniqueness, the
`PGPoint F ≃ (F × F) ⊕ F ⊕ Unit` enumeration and order `q^2+q+1`, the
`erGraph F` simple graph, polar lines of card `q+1`, the degree dichotomy
(`q+1` off the conic, `q` on it), and `IsERGraph (erGraph F) q` (the shadow
from `RobberBound.lean`, so `SecantBounds` applies to `erGraph`).
-/

open Classical

variable {F : Type} [Field F]

/-- A vector `v : Fin 3 → F` is in canonical form when its first nonzero
coordinate is `1`: either `v 0 = 1`, or `v 0 = 0` and `v 1 = 1`, or
`v 0 = v 1 = 0` and `v 2 = 1`. (Each case forces some coordinate to be `1`,
so a canonical vector is automatically nonzero.) -/
def IsCanon (v : Fin 3 → F) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

/-- Points of `PG(2, F)`: canonical representatives of nonzero vectors
modulo scalar multiples. -/
def PGPoint (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  {v : Fin 3 → F // IsCanon v}

/-- A canonical vector is nonzero. -/
theorem isCanon_ne_zero {v : Fin 3 → F} (h : IsCanon v) : v ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩ <;> simp at h

/-- Existence of a canonical scalar multiple: every nonzero vector can be
scaled (by the inverse of its first nonzero coordinate) into canonical form. -/
theorem canon_smul_exists (v : Fin 3 → F) (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ IsCanon (c • v) := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        funext i
        fin_cases i <;> simp_all
      refine ⟨(v 2)⁻¹, inv_ne_zero h2, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩ <;>
        simp [Pi.smul_apply, smul_eq_mul, h0, h1, inv_mul_cancel₀ h2]
    · refine ⟨(v 1)⁻¹, inv_ne_zero h1, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;>
        simp [Pi.smul_apply, smul_eq_mul, h0, inv_mul_cancel₀ h1]
  · refine ⟨(v 0)⁻¹, inv_ne_zero h0, Or.inl ?_⟩
    simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0]

/-- Helper: if `c • v` is canonical and `i` is the first index where `v` is
nonzero, then `(c • v) i = 1`. (Scaling by a nonzero `c` does not change
which coordinates vanish, so the first nonzero coordinate of `c • v` is
still `i`, and canonical form forces it to be `1`.) -/
lemma isCanon_smul_apply {v : Fin 3 → F} {c : F} (hc : c ≠ 0)
    (h : IsCanon (c • v)) (i : Fin 3)
    (hpre : ∀ j, j < i → v j = 0) (hvi : v i ≠ 0) : (c • v) i = 1 := by
  have hmul : ∀ j : Fin 3, (c • v) j = c * v j := fun j => by
    simp [Pi.smul_apply, smul_eq_mul]
  have hne : ∀ j : Fin 3, (c • v) j ≠ 0 ↔ v j ≠ 0 := by
    intro j
    rw [hmul j, mul_ne_zero_iff]
    exact ⟨fun ⟨_, b⟩ => b, fun b => ⟨hc, b⟩⟩
  fin_cases i
  · rcases h with h | ⟨h0, -⟩ | ⟨h0, -, -⟩
    · exact h
    · exact absurd h0 ((hne 0).mpr hvi)
    · exact absurd h0 ((hne 0).mpr hvi)
  · have h0 : v 0 = 0 := hpre 0 (by decide)
    rcases h with h | ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [hmul 0, h0, mul_zero] at h
      exact absurd h zero_ne_one
    · exact h
    · exact absurd h ((hne 1).mpr hvi)
  · have h0 : v 0 = 0 := hpre 0 (by decide)
    have h1 : v 1 = 0 := hpre 1 (by decide)
    rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩
    · rw [hmul 0, h0, mul_zero] at h
      exact absurd h zero_ne_one
    · rw [hmul 1, h1, mul_zero] at h
      exact absurd h zero_ne_one
    · exact h

/-- Uniqueness of the canonical scalar multiple: two nonzero scalars putting
the same nonzero vector into canonical form are equal (both must be the
inverse of the first nonzero coordinate). -/
theorem canon_smul_unique (v : Fin 3 → F) (hv : v ≠ 0)
    {c d : F} (hc : c ≠ 0) (hd : d ≠ 0)
    (hc' : IsCanon (c • v)) (hd' : IsCanon (d • v)) : c = d := by
  have key : ∀ {e : F} (he : e ≠ 0) (he' : IsCanon (e • v)) (i : Fin 3)
      (hpre : ∀ j, j < i → v j = 0) (hvi : v i ≠ 0), e * v i = 1 := by
    intro e he he' i hpre hvi
    have := isCanon_smul_apply he he' i hpre hvi
    simpa [Pi.smul_apply, smul_eq_mul] using this
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        funext i
        fin_cases i <;> simp_all
      have hc2 := key hc hc' 2 (fun j hj => by fin_cases j <;> simp_all) h2
      have hd2 := key hd hd' 2 (fun j hj => by fin_cases j <;> simp_all) h2
      exact mul_right_cancel₀ h2 (by rw [hc2, hd2])
    · have hc1 := key hc hc' 1 (fun j hj => by
        have : j = 0 := by fin_cases j <;> simp_all
        rw [this]; exact h0) h1
      have hd1 := key hd hd' 1 (fun j hj => by
        have : j = 0 := by fin_cases j <;> simp_all
        rw [this]; exact h0) h1
      exact mul_right_cancel₀ h1 (by rw [hc1, hd1])
  · have hc0 := key hc hc' 0 (fun j hj => by simp at hj) h0
    have hd0 := key hd hd' 0 (fun j hj => by simp at hj) h0
    exact mul_right_cancel₀ h0 (by rw [hc0, hd0])

variable [Fintype F] [DecidableEq F]

/-- Decidable equality on `PGPoint F`: two points are equal iff their
representative vectors are equal. (Provided explicitly: typeclass search does
not unfold the `PGPoint` definition to find the `Subtype` instance.) -/
instance : DecidableEq (PGPoint F) := fun ⟨u, _⟩ ⟨v, _⟩ =>
  if h : u = v then isTrue (Subtype.ext h)
  else isFalse (fun he => h (Subtype.ext_iff.mp he))


/-- Every nonzero vector has a *unique* canonical representative: there is
exactly one point of `PG(2, F)` that is a nonzero scalar multiple of `v`. -/
theorem exists_unique_canon (v : Fin 3 → F) (hv : v ≠ 0) :
    ∃! w : PGPoint F, ∃ c : F, c ≠ 0 ∧ c • v = w.val := by
  obtain ⟨c, hc, hcan⟩ := canon_smul_exists v hv
  refine ⟨⟨c • v, hcan⟩, ⟨c, hc, rfl⟩, ?_⟩
  rintro y ⟨d, hd, hd'⟩
  have hdcan : IsCanon (d • v) := hd' ▸ y.2
  have hcd : d = c := canon_smul_unique v hv hd hc hdcan hcan
  apply Subtype.ext
  show y.val = c • v
  rw [← hd', hcd]

/-- Forward map of the enumeration: a canonical point is sent to its last
two coordinates (first coordinate `1`), its last coordinate (first
coordinate `0`, second `1`), or `()` (the point `(0, 0, 1)`). Defined with
`if` on the (decidable) coordinates, not by matching on the `IsCanon` proof
— `IsCanon` is a `Prop`, and matching on it cannot produce data. -/
def pgPointToSum (p : PGPoint F) : (F × F) ⊕ F ⊕ Unit :=
  if p.val 0 = 1 then Sum.inl (p.val 1, p.val 2)
  else if p.val 1 = 1 then Sum.inr (Sum.inl (p.val 2))
  else Sum.inr (Sum.inr ())

/-- Backward map of the enumeration. -/
def pgSumToPoint (x : (F × F) ⊕ F ⊕ Unit) : PGPoint F :=
  match x with
  | Sum.inl (a, b) => ⟨![1, a, b], Or.inl (by simp)⟩
  | Sum.inr (Sum.inl a) => ⟨![0, 1, a], Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
  | Sum.inr (Sum.inr ()) => ⟨![0, 0, 1], Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)⟩

/-- The enumeration of `PG(2, F)`: points with first coordinate `1` (indexed
by the last two coordinates), points with first coordinate `0` and second `1`
(indexed by the last coordinate), and the single point `(0, 0, 1)`. -/
def pgEquiv : PGPoint F ≃ (F × F) ⊕ F ⊕ Unit where
  toFun := pgPointToSum
  invFun := pgSumToPoint
  left_inv p := by
    obtain ⟨v, h⟩ := p
    by_cases h0 : v 0 = 1
    · simp only [pgPointToSum, ite_eq_left h0, pgSumToPoint]
      apply Subtype.ext
      show ![1, v 1, v 2] = v
      funext i
      fin_cases i <;> simp_all
    · have hv0 : v 0 = 0 := by
        rcases h with h' | ⟨h', -⟩ | ⟨h', -, -⟩
        · exact absurd h' h0
        · exact h'
        · exact h'
      by_cases h1 : v 1 = 1
      · simp only [pgPointToSum, ite_eq_right h0, ite_eq_left h1, pgSumToPoint]
        apply Subtype.ext
        show ![0, 1, v 2] = v
        funext i
        fin_cases i <;> simp_all
      · have hv1 : v 1 = 0 := by
          rcases h with h' | ⟨-, h'⟩ | ⟨-, h', -⟩
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        have hv2 : v 2 = 1 := by
          rcases h with h' | ⟨-, h'⟩ | ⟨-, -, h'⟩
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        simp only [pgPointToSum, ite_eq_right h0, ite_eq_right h1, pgSumToPoint]
        apply Subtype.ext
        show ![0, 0, 1] = v
        funext i
        fin_cases i <;> simp_all
  right_inv x := by
    cases x with
    | inl p =>
      obtain ⟨a, b⟩ := p
      simp [pgSumToPoint, pgPointToSum]
    | inr x =>
      cases x with
      | inl a => simp [pgSumToPoint, pgPointToSum]
      | inr u =>
        cases u
        simp [pgSumToPoint, pgPointToSum]

/-- `PG(2, F)` is a finite type, via the enumeration. -/
noncomputable instance : Fintype (PGPoint F) :=
  Fintype.ofEquiv ((F × F) ⊕ F ⊕ Unit) pgEquiv.symm

/-- Order of `PG(2, F)`: `q^2 + q + 1` points (`q^2` with `v 0 = 1`, `q` with
`v 0 = 0, v 1 = 1`, one with `v 0 = v 1 = 0, v 2 = 1`). -/
theorem card_pgPoint : Fintype.card (PGPoint F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Fintype.card_congr pgEquiv]
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

omit [Fintype F] [DecidableEq F] in
/-- The dot product against a literal vector unfolds to the three-term sum. -/
lemma dotProduct_cons (u : Fin 3 → F) (a b c : F) :
    u ⬝ᵥ ![a, b, c] = u 0 * a + u 1 * b + u 2 * c := by
  show (∑ i, u i * ![a, b, c] i) = u 0 * a + u 1 * b + u 2 * c
  rw [Fin.sum_univ_three]
  simp

/-- Number of solutions of a one-variable affine equation over `F`: a unique
solution if the coefficient is nonzero; everything or nothing if it is zero. -/
lemma card_affine_one (a c : F) :
    Fintype.card {x : F // c + a * x = 0} =
      if a = 0 then (if c = 0 then Fintype.card F else 0) else 1 := by
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl]
    simp only [zero_mul, add_zero]
    by_cases hc : c = 0
    · subst hc
      rw [ite_eq_left rfl, Fintype.card_subtype]
      simp
    · rw [ite_eq_right hc, Fintype.card_subtype]
      simp [hc]
  · rw [ite_eq_right ha]
    have e : {x : F // c + a * x = 0} ≃ Unit := {
      toFun := fun _ => (),
      invFun := fun _ => ⟨-c / a, by
        have h2 : a * (-c / a) = -c := by rw [mul_comm a, div_mul_cancel₀ _ ha]
        rw [h2]
        exact add_neg_cancel c⟩,
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have h1 : a * x = -c := by linear_combination hx
        have h2 : x = -c / a := by
          rw [eq_div_iff_mul_eq ha, mul_comm x a]
          exact h1
        exact h2.symm,
      right_inv := fun ⟨⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]

/-- Number of solutions of a two-variable affine equation over `F`: a line
(`q` points) if some coefficient is nonzero; everything or nothing if both
are zero. -/
lemma card_affine_two (a b c : F) :
    Fintype.card {p : F × F // c + a * p.1 + b * p.2 = 0} =
      if a = 0 ∧ b = 0 then (if c = 0 then Fintype.card F ^ 2 else 0)
      else Fintype.card F := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨ha, hb⟩ := hab
    subst ha
    subst hb
    rw [ite_eq_left ⟨rfl, rfl⟩]
    simp only [zero_mul, add_zero]
    by_cases hc : c = 0
    · subst hc
      rw [ite_eq_left rfl, Fintype.card_subtype]
      simp [Fintype.card_prod, pow_two]
    · rw [ite_eq_right hc, Fintype.card_subtype]
      simp [hc]
  · rw [ite_eq_right hab]
    by_cases ha : a ≠ 0
    · have e : {p : F × F // c + a * p.1 + b * p.2 = 0} ≃ F := {
        toFun := fun p => p.val.2,
        invFun := fun y => ⟨((-c - b * y) / a, y), by
          have h2 : a * ((-c - b * y) / a) = -c - b * y := by
            rw [mul_comm a, div_mul_cancel₀ _ ha]
          show c + a * ((-c - b * y) / a) + b * y = 0
          rw [h2]
          ring⟩,
        left_inv := fun ⟨⟨x, y⟩, h⟩ => by
          apply Subtype.ext
          apply Prod.ext
          · have h1 : a * x = -c - b * y := by linear_combination h
            have h2 : x = (-c - b * y) / a := by
              rw [eq_div_iff_mul_eq ha, mul_comm x a]
              exact h1
            exact h2.symm
          · rfl,
        right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
    · have ha0 : a = 0 := not_not.mp ha
      have hb : b ≠ 0 := by
        intro hb0
        exact hab ⟨ha0, hb0⟩
      have e : {p : F × F // c + a * p.1 + b * p.2 = 0} ≃ F := {
        toFun := fun p => p.val.1,
        invFun := fun x => ⟨(x, (-c - a * x) / b), by
          have h2 : b * ((-c - a * x) / b) = -c - a * x := by
            rw [mul_comm b, div_mul_cancel₀ _ hb]
          show c + a * x + b * ((-c - a * x) / b) = 0
          rw [h2]
          ring⟩,
        left_inv := fun ⟨⟨x, y⟩, h⟩ => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · have h1 : b * y = -c - a * x := by linear_combination h
            have h2 : y = (-c - a * x) / b := by
              rw [eq_div_iff_mul_eq hb, mul_comm y b]
              exact h1
            exact h2.symm,
        right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]

/-- Card of a subtype of `Unit`: `1` if the predicate holds at `()`, else `0`. -/
lemma card_unit_subtype (P : Unit → Prop) [DecidablePred P] :
    Fintype.card {z : Unit // P z} = if P () then 1 else 0 := by
  by_cases h : P ()
  · rw [ite_eq_left h, Fintype.card_subtype, Finset.filter_true_of_mem]
    · simp
    · intro z _
      cases z
      exact h
  · rw [ite_eq_right h, Fintype.card_subtype, Finset.filter_false_of_mem]
    · simp
    · intro z _
      cases z
      exact h

/-- Splitting a subtype over a sum type into the two subtypes over the parts. -/
def sumSubtypeEquiv {α β : Type*} (Q : α ⊕ β → Prop) :
    {x : α ⊕ β // Q x} ≃ {a : α // Q (Sum.inl a)} ⊕ {b : β // Q (Sum.inr b)} where
  toFun x := match x with
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  invFun x := match x with
    | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩
    | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
  left_inv := fun ⟨x, h⟩ => by cases x <;> rfl
  right_inv := fun x => by cases x <;> rfl

/-- Card of a subtype over a sum type is the sum of the cards over the parts. -/
lemma card_subtype_sum {α β : Type*} [Fintype α] [Fintype β] (Q : α ⊕ β → Prop)
    [DecidablePred Q] :
    Fintype.card {x : α ⊕ β // Q x} =
      Fintype.card {a : α // Q (Sum.inl a)} + Fintype.card {b : β // Q (Sum.inr b)} := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (sumSubtypeEquiv Q)

/-- Three-way version, for `(F × F) ⊕ F ⊕ Unit`. -/
lemma card_subtype_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : α ⊕ β ⊕ γ → Prop) [DecidablePred Q] :
    Fintype.card {x : α ⊕ β ⊕ γ // Q x} =
      Fintype.card {a : α // Q (Sum.inl a)} +
      (Fintype.card {b : β // Q (Sum.inr (Sum.inl b))} +
       Fintype.card {c : γ // Q (Sum.inr (Sum.inr c))}) := by
  rw [card_subtype_sum Q, card_subtype_sum (fun b : β ⊕ γ => Q (Sum.inr b))]

/-- The polar line of `u`: the points `v` with `u ⬝ᵥ v = 0`. -/
noncomputable def polarLine (u : PGPoint F) : Finset (PGPoint F) :=
  Finset.univ.filter (fun v => u.val ⬝ᵥ v.val = 0)

/-- Every polar line has `q + 1` points. Proved by direct counting through the
enumeration: the points with first coordinate `1` on the line are the
solutions of `u 0 + u 1 * x + u 2 * y = 0` (a line in `F²`, `q` points unless
`u 1 = u 2 = 0`, in which case `u 0 = 1` forces none); the points `(0, 1, y)`
are the solutions of `u 1 + u 2 * y = 0`; the point `(0, 0, 1)` is on the
line iff `u 2 = 0`. In every case the three counts sum to `q + 1`. -/
theorem card_polarLine (u : PGPoint F) :
    (polarLine u).card = Fintype.card F + 1 := by
  have hleft : ∀ v : PGPoint F, pgSumToPoint (pgPointToSum v) = v :=
    fun v => pgEquiv.left_inv v
  have hsum : Fintype.card {v : PGPoint F // u.val ⬝ᵥ v.val = 0} =
      Fintype.card {p : F × F // u.val 0 + u.val 1 * p.1 + u.val 2 * p.2 = 0} +
      (Fintype.card {y : F // u.val 1 + u.val 2 * y = 0} +
       Fintype.card {z : Unit // u.val 2 = 0}) := by
    have e1 : {v : PGPoint F // u.val ⬝ᵥ v.val = 0} ≃
        {x : (F × F) ⊕ F ⊕ Unit // u.val ⬝ᵥ (pgSumToPoint x).val = 0} :=
      Equiv.subtypeEquiv pgEquiv (fun v => by
        show u.val ⬝ᵥ v.val = 0 ↔
          u.val ⬝ᵥ (pgSumToPoint (pgPointToSum v)).val = 0
        rw [hleft v])
    have hA : Fintype.card
        {p : F × F // u.val ⬝ᵥ (pgSumToPoint (Sum.inl p)).val = 0} =
        Fintype.card {p : F × F // u.val 0 + u.val 1 * p.1 + u.val 2 * p.2 = 0} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _) (fun p => ?_)
      show u.val ⬝ᵥ ![1, p.1, p.2] = 0 ↔ u.val 0 + u.val 1 * p.1 + u.val 2 * p.2 = 0
      rw [dotProduct_cons]
      simp
    have hB : Fintype.card
        {y : F // u.val ⬝ᵥ (pgSumToPoint (Sum.inr (Sum.inl y))).val = 0} =
        Fintype.card {y : F // u.val 1 + u.val 2 * y = 0} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _) (fun y => ?_)
      show u.val ⬝ᵥ ![0, 1, y] = 0 ↔ u.val 1 + u.val 2 * y = 0
      rw [dotProduct_cons]
      simp
    have hC : Fintype.card
        {z : Unit // u.val ⬝ᵥ (pgSumToPoint (Sum.inr (Sum.inr z))).val = 0} =
        Fintype.card {z : Unit // u.val 2 = 0} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _) (fun z => ?_)
      show u.val ⬝ᵥ ![0, 0, 1] = 0 ↔ u.val 2 = 0
      rw [dotProduct_cons]
      simp
    rw [Fintype.card_congr e1,
      card_subtype_sum3 (fun x : (F × F) ⊕ F ⊕ Unit =>
        u.val ⬝ᵥ (pgSumToPoint x).val = 0), hA, hB, hC]
  rw [polarLine, ← Fintype.card_subtype, hsum,
    card_affine_two (u.val 1) (u.val 2) (u.val 0),
    card_affine_one (u.val 2) (u.val 1), card_unit_subtype]
  rcases u.2 with hu0 | ⟨hu0, hu1⟩ | ⟨hu0, hu1, hu2⟩
  -- Note: the linter flags some of the hypotheses below as unused simp
  -- arguments, but they are needed: simp uses them to discharge the side
  -- conditions of the `ite`s (e.g. `¬ u.val 0 = 0` from `hu0 : u.val 0 = 1`);
  -- removing them leaves unsolved side goals.
  · by_cases hab : u.val 1 = 0 ∧ u.val 2 = 0
    · obtain ⟨ha, hb⟩ := hab
      simp [hu0, ha, hb]
    · by_cases hb : u.val 2 = 0
      · have ha : u.val 1 ≠ 0 := fun h => hab ⟨h, hb⟩
        simp [hu0, ha, hb]
      · simp [hu0, hb, hab]
  · have h1 : u.val 1 ≠ 0 := by rw [hu1]; exact one_ne_zero
    by_cases hb : u.val 2 = 0
    · simp [hu0, hu1, h1, hb]
    · simp [hu0, hu1, h1, hb]
  · have h2 : u.val 2 ≠ 0 := by rw [hu2]; exact one_ne_zero
    simp [hu0, hu1, hu2, h2]

/-- The ER(q) polarity graph: vertices are the points of `PG(2, F)`, and
`u ~ v` iff `u ≠ v` and `u ⬝ᵥ v = 0`. -/
def erGraph : SimpleGraph (PGPoint F) where
  Adj := fun u v => u ≠ v ∧ u.val ⬝ᵥ v.val = 0
  symm := Std.Symm.mk (fun u v h => by
    refine ⟨fun h' => h.1 h'.symm, ?_⟩
    rw [dotProduct_comm]
    exact h.2)
  loopless := Std.Irrefl.mk (fun v h => h.1 rfl)

/-- Adjacency in `erGraph` is decidable (equality in `F` is decidable). -/
instance : DecidableRel (erGraph (F := F)).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.val ⬝ᵥ v.val = 0))

/-- Adjacency in `erGraph`, unfolded. -/
theorem erGraph_adj {u v : PGPoint F} :
    erGraph.Adj u v ↔ u ≠ v ∧ u.val ⬝ᵥ v.val = 0 := Iff.rfl

/-- `u` is absolute (lies on the conic) iff it is self-orthogonal. -/
def IsAbsolutePoint (u : PGPoint F) : Prop := u.val ⬝ᵥ u.val = 0

/-- Degree dichotomy: a point has degree `q + 1`, except the absolute points
(self-orthogonal, on the conic), which have degree `q` — the point itself is
on its own polar line, so it is excluded from its own neighbourhood. -/
theorem erGraph_degree (u : PGPoint F) :
    erGraph.degree u =
      if IsAbsolutePoint u then Fintype.card F else Fintype.card F + 1 := by
  have hdeg : erGraph.degree u = (erGraph.neighborFinset u).card := rfl
  rw [hdeg, SimpleGraph.neighborFinset_eq_filter]
  by_cases h : IsAbsolutePoint u
  · rw [ite_eq_left h]
    have hset : Finset.univ.filter (fun v => erGraph.Adj u v) = (polarLine u).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, polarLine,
        erGraph_adj]
      constructor
      · rintro ⟨hne, hdot⟩
        exact ⟨fun h' => hne h'.symm, hdot⟩
      · rintro ⟨hne, hdot⟩
        exact ⟨fun h' => hne h'.symm, hdot⟩
    rw [hset, Finset.card_erase_of_mem]
    · rw [card_polarLine]
      omega
    · simp only [polarLine, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  · rw [ite_eq_right h]
    have hset : Finset.univ.filter (fun v => erGraph.Adj u v) = polarLine u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, polarLine, erGraph_adj]
      constructor
      · rintro ⟨-, hdot⟩
        exact hdot
      · intro hdot
        refine ⟨?_, hdot⟩
        intro heq
        subst heq
        exact h hdot
    rw [hset, card_polarLine]

/-- `SimpleGraph.degree` does not depend on the chosen `Fintype` instance
for the neighbourhood: both instances give the same `toFinset`, hence the
same card (via `Set.ncard_eq_toFinset_card'`, whose `ncard` is
instance-independent). Needed because `IsERGraph` in `RobberBound.lean`
was elaborated with `open Classical`, so its `degree` carries a
`propDecidable`-based instance, while `erGraph_degree` uses the computable
`DecidableRel` instance; the two terms are not syntactically equal, so `rw`
cannot transport between them. -/
lemma degree_independent {V : Type*} (G : SimpleGraph V) (v : V)
    (i1 i2 : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i1 = @SimpleGraph.degree V G v i2 := by
  have h1 : @SimpleGraph.degree V G v i1 = (G.neighborSet v).ncard :=
    (@Set.ncard_eq_toFinset_card' _ (G.neighborSet v) i1).symm
  have h2 : @SimpleGraph.degree V G v i2 = (G.neighborSet v).ncard :=
    (@Set.ncard_eq_toFinset_card' _ (G.neighborSet v) i2).symm
  rw [h1, h2]

/-- `erGraph F` satisfies the order/degree shadow `IsERGraph` from
`RobberBound.lean`, so the secant bounds there apply to it. -/
theorem erGraph_isERGraph : IsERGraph (erGraph (F := F)) (Fintype.card F) := by
  refine ⟨?_, ?_⟩
  · rw [card_pgPoint]
  · intro v
    -- Note: the `degree` in the goal is the one elaborated inside `IsERGraph`
    -- (RobberBound.lean, `open Classical`), whose `Fintype (neighborSet)`
    -- instance differs syntactically from the one in `erGraph_degree`, so
    -- `rw [erGraph_degree]` fails to match; the two terms are defeq, so
    -- `exact` with a transitivity chain works instead.
    have hd := erGraph_degree v
    by_cases h : IsAbsolutePoint v
    · exact Or.inl ((degree_independent erGraph v _ _).trans (hd.trans (ite_eq_left h)))
    · exact Or.inr ((degree_independent erGraph v _ _).trans (hd.trans (ite_eq_right h)))

/-- The graph-theoretic absolute points (degree `q`, in `RobberBound`'s sense)
are exactly the self-orthogonal points. -/
theorem isAbsolute_iff_isAbsolutePoint (u : PGPoint F) :
    IsAbsolute (erGraph (F := F)) (Fintype.card F) u ↔ IsAbsolutePoint u := by
  unfold IsAbsolute
  have hd := erGraph_degree u
  constructor
  · intro hdeg
    by_contra hcon
    have h2 : Fintype.card F = Fintype.card F + 1 :=
      hdeg.symm.trans ((degree_independent erGraph u _ _).trans
        (hd.trans (ite_eq_right hcon)))
    omega
  · intro h
    exact (degree_independent erGraph u _ _).trans (hd.trans (ite_eq_left h))

/-- `7` is prime, so `ZMod 7` is a field (needed for `PGPoint (ZMod 7)`). -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The lex-order enumeration of `PG(2, ZMod 7)` (see the file header): index
0 is `(0,0,1)`, indices 1–7 are `(0,1,i-1)`, and index `8+7a+b` is `(1,a,b)`.
This reproduces the `polarity_prime` order, verified against `er7.graph`
by the Python check `/tmp/check_er7.py`. -/
def enum7Pt (i : Fin 57) : PGPoint (ZMod 7) :=
  if i = 0 then ⟨![0, 0, 1], Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)⟩
  else if i < 8 then
    ⟨![0, 1, ((i.val - 1 : ℕ) : ZMod 7)], Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
  else
    ⟨![1, (((i.val - 8) / 7 : ℕ) : ZMod 7), (((i.val - 8) % 7 : ℕ) : ZMod 7)],
      Or.inl (by simp)⟩

/-- The inverse enumeration: `(0,0,1)` ↦ 0, `(0,1,y)` ↦ `1 + y`, and
`(1,a,b)` ↦ `8 + 7a + b`. -/
def enum7Inv (p : PGPoint (ZMod 7)) : Fin 57 :=
  if p.val 0 = 1 then
    ⟨8 + 7 * (p.val 1).val + (p.val 2).val, by
      have h1 : (p.val 1).val < 7 := ZMod.val_lt _
      have h2 : (p.val 2).val < 7 := ZMod.val_lt _
      omega⟩
  else if p.val 1 = 1 then
    ⟨1 + (p.val 2).val, by
      have h2 : (p.val 2).val < 7 := ZMod.val_lt _
      omega⟩
  else ⟨0, by norm_num⟩

/-- The `Fin 57 ≃ PGPoint (ZMod 7)` enumeration, in the `polarity_prime`
lex order. -/
def enum7 : Fin 57 ≃ PGPoint (ZMod 7) where
  toFun := enum7Pt
  invFun := enum7Inv
  left_inv := by
    intro i
    revert i
    decide
  right_inv := by
    intro p
    revert p
    decide

/-- Sanity checks against the design doc: vertex 0 is `(0,0,1)` and
vertex 8 is `(1,0,0)`. -/
example : enum7Pt 0 = ⟨![0, 0, 1], Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩ := rfl

example : enum7Pt 8 = ⟨![1, 0, 0], Or.inl rfl⟩ := rfl
