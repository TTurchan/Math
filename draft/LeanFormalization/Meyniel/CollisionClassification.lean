import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

/- Degenerate A–A collision classification (Meyniel programme, rank 66).
   Source: `meyniel/analysis-meyniel-oneshort-mechanism.md` §2.
   Lemma 6: if z = π(t₁) ∩ π(t₂) is absolute, the two cops hit the same
   pair of N(w) at every w ∈ π(r). Completed by the converse (Thm B1),
   the A–A trichotomy (0, 1, or all (q−1)/2 internal w's; "all" iff
   α₁α₂ = −1 iff z absolute; Thm B2), and the bound that every non-A–A
   pair collides at ≤ 3 internal w's, with identically-zero quadratics
   exactly the degenerate A–A pairs (Thm B3).
   Note: the mechanism note left the converse computational; the converse
   as stated here is the later missing-step WS-B proof (per BACKLOG §1C,
   rank 66).
   First missing lemma / framework: the finite-field polarity geometry
   of ER(q) — orthogonal polarity π on PG(2,q), absolute points, the
   collision quadratics — none of which exists in Mathlib; it is
   abstracted here as a section structure with the geometric content
   carried by predicates and hypotheses.
   Status: Mathlib DRAFT — the six theorems below were FALSE as stated
   (step 3, counterexamples kept at the end of the file) and are now
   restated and proved CONDITIONALLY on the `GoodPolarity` package: the
   WS-B geometric identities (Lemma F2 collision formula, Lemma F3,
   Lemma B0) as hypotheses, proved in the note
   (`meyniel/analysis-meyniel-oneshort-ms-wsB-degenerate.md` §2) by
   coordinate expansion but NOT yet formalized from coordinates. The
   0/1/all trichotomy, the `α₁α₂ = −1` equivalences and the `≤ 3` bound
   are DERIVED from the package by finite-field root-counting, not
   assumed. -/

namespace Meyniel

open Classical Finset

/- Minimal abstract polarity setup over a finite field F (the field of
   the projective plane PG(2,q), q = |F|). `Pt` is the set of points;
   `π` is the orthogonal polarity; `Line p` is the set of points on the
   polar line π(p); `IsAbsolute` marks the points on the conic;
   `collideAt t₁ t₂ w` says the two singleton landings t₁, t₂ hit the
   same pair of N(w); `α` is the parameter of a landing on π(z);
   `IsAA` marks A–A pairs (both landings covering absolute vertices);
   `QuadIdenticallyZero` marks pairs whose collision quadratic is
   identically zero. -/
structure PolaritySetup (F : Type*) [Field F] [Fintype F] where
  Pt : Type*
  instFintype : Fintype Pt
  π : Pt → Pt
  Line : Pt → Finset Pt
  IsAbsolute : Pt → Prop
  internalW : Pt → Finset Pt
  collideAt : Pt → Pt → Pt → Prop
  α : Pt → F
  IsAA : Pt → Pt → Prop
  QuadIdenticallyZero : Pt → Pt → Prop

attribute [instance] PolaritySetup.instFintype

variable {F : Type*} [Field F] [Fintype F]

/-- Number of internal w's at which the pair (t₁, t₂) collides. -/
noncomputable def collideCount (S : PolaritySetup F) (r t₁ t₂ : S.Pt) : ℕ :=
  (S.internalW r |>.filter (fun w => S.collideAt t₁ t₂ w)).card

/- The WS-B geometric package (proved in the note
   `meyniel/analysis-meyniel-oneshort-ms-wsB-degenerate.md` §2 by coordinate
   expansion; NOT yet formalized from coordinates). Every field below is a
   proved geometric identity of the ER(q) polarity geometry, stated here as
   a hypothesis: the six theorems are conditional on it. The package states
   the collision FORMULA only (Lemma F2 + Lemma F3) and the B0 identities;
   the trichotomy, the `α₁α₂ = −1` equivalences and the `≤ 3` bound are
   derived from it by root-counting, never assumed.
   The `collide_iff` field is the finite–finite case: it asserts the F2
   formula uniformly, which excludes the `g∞` case (Lemma F4), whose own
   quadratic has the same `≤ 2` root bound — see the note §2. -/
class GoodPolarity (S : PolaritySetup F) where
  /-- Internal coordinate `s` of a point `w ∈ π(r)` (Lemma F1/F2 setup). -/
  σ : S.Pt → F
  /-- Good-vertex parameter `sⱼ` of a singleton landing `tⱼ`. -/
  s : S.Pt → F
  /-- The unique same-point collision `w⋆` (Lemma F3). -/
  wstar : S.Pt → S.Pt → S.Pt
  /-- Characteristic ≠ 2 (the programme has `q` odd). -/
  two_ne_zero : (2 : F) ≠ 0
  /-- At least two internal `w`'s: the trichotomy needs `(q−1)/2 ≥ 2`. -/
  card_ge_two : 2 ≤ (Fintype.card F - 1) / 2
  /-- `σ` is injective on internal `w`'s. -/
  σ_inj : ∀ (r w₁ w₂ : S.Pt), w₁ ∈ S.internalW r → w₂ ∈ S.internalW r →
    σ w₁ = σ w₂ → w₁ = w₂
  /-- Internal `w`'s are not absolute: `σ w ≠ ±1`. -/
  σ_sq_ne_one : ∀ (r w : S.Pt), w ∈ S.internalW r → σ w ^ 2 ≠ 1
  /-- Lemmas F2 + F3: collision iff adjacency (root of the F2 quadratic
      with coefficients `(α₁α₂ − s₁s₂, s₁+s₂, −(1+α₁α₂))`) or the
      same-point collision `w⋆`. -/
  collide_iff : ∀ (t₁ t₂ r w : S.Pt), w ∈ S.internalW r →
    (S.collideAt t₁ t₂ w ↔
      (S.α t₁ * S.α t₂ - s t₁ * s t₂) * σ w ^ 2 + (s t₁ + s t₂) * σ w -
        (1 + S.α t₁ * S.α t₂) = 0 ∨ w = wstar t₁ t₂)
  /-- Lemma F3, disjointness: the same-point collision is never an
      adjacency root. -/
  wstar_disjoint : ∀ (t₁ t₂ r w : S.Pt), w ∈ S.internalW r → w = wstar t₁ t₂ →
    (S.α t₁ * S.α t₂ - s t₁ * s t₂) * σ w ^ 2 + (s t₁ + s t₂) * σ w -
      (1 + S.α t₁ * S.α t₂) ≠ 0
  /-- Lemma B0, second half: for an A–A pair, `z` absolute iff `α₁α₂ = −1`. -/
  abs_iff_AA : ∀ (t₁ t₂ z _r : S.Pt), S.IsAA t₁ t₂ →
    (z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) →
    (S.IsAbsolute z ↔ S.α t₁ * S.α t₂ = -1)
  /-- Lemma B0, first half: for an A–A pair the goods are `a₁, a₂`, i.e.
      `s₁s₂ = −1` and `s₁ + s₂ = 0`; hence `F(s) = (α₁α₂+1)(s²−1)`. -/
  AA_s : ∀ (t₁ t₂ : S.Pt), S.IsAA t₁ t₂ → s t₁ * s t₂ = -1 ∧ s t₁ + s t₂ = 0
  /-- Converse coefficient step (Theorem B3): `s₁ + s₂ = 0` and `s₁s₂ = −1`
      force `{s₁, s₂} = {1, −1}`, i.e. both goods absolute. -/
  AA_of_s : ∀ (t₁ t₂ : S.Pt), s t₁ + s t₂ = 0 → s t₁ * s t₂ = -1 → S.IsAA t₁ t₂
  /-- The identically-zero predicate is exactly the vanishing of all three
      F2 coefficients (this links the abstract predicate to the formula). -/
  quad_iff : ∀ (t₁ t₂ : S.Pt), S.QuadIdenticallyZero t₁ t₂ ↔
    (S.α t₁ * S.α t₂ - s t₁ * s t₂ = 0 ∧ s t₁ + s t₂ = 0 ∧
      1 + S.α t₁ * S.α t₂ = 0)

/-- The F2 collision quadratic (Lemma F2) evaluated at `x`, for the pair
    `(t₁, t₂)`. -/
def F2val (S : PolaritySetup F) (hG : GoodPolarity S) (t₁ t₂ : S.Pt) (x : F) : F :=
  (S.α t₁ * S.α t₂ - hG.s t₁ * hG.s t₂) * x ^ 2 + (hG.s t₁ + hG.s t₂) * x -
    (1 + S.α t₁ * S.α t₂)

omit [Fintype F] in
/-- A nonzero quadratic over a field has at most two roots in any finset. -/
lemma quad_filter_card_le_two {A B D : F} (h : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (t : Finset F) :
    (t.filter (fun x => A * x ^ 2 + B * x - D = 0)).card ≤ 2 := by
  classical
  set p : Polynomial F := Polynomial.C A * Polynomial.X ^ 2 +
    Polynomial.C B * Polynomial.X - Polynomial.C D with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have hA : A = 0 := by
      have h2 := congrArg (fun q : Polynomial F => q.coeff 2) h0
      simpa [hp] using h2
    have hB : B = 0 := by
      have h1 := congrArg (fun q : Polynomial F => q.coeff 1) h0
      simpa [hp] using h1
    have hD : D = 0 := by
      have h0' := congrArg (fun q : Polynomial F => q.coeff 0) h0
      simpa [hp] using h0'
    rcases h with h | h | h <;> contradiction
  have hdeg : p.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hm1 : (1 : ℕ) ≠ m := by omega
    have hm2 : m ≠ 2 := by omega
    simp [hp, Polynomial.coeff_X, Polynomial.coeff_C, hm0, hm1, hm2]
  have hsub : t.filter (fun x => A * x ^ 2 + B * x - D = 0) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    show p.IsRoot x
    simp only [hp, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    exact hx.2
  calc (t.filter (fun x => A * x ^ 2 + B * x - D = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hdeg

/-- The collision count splits into adjacency roots of the F2 quadratic
    plus at most one same-point collision (Lemmas F2 + F3). -/
lemma collideCount_eq_add (S : PolaritySetup F) (hG : GoodPolarity S)
    (r t₁ t₂ : S.Pt) :
    collideCount S r t₁ t₂ =
      ((S.internalW r).filter (fun w => F2val S hG t₁ t₂ (hG.σ w) = 0)).card +
        (if hG.wstar t₁ t₂ ∈ S.internalW r then 1 else 0) := by
  unfold collideCount
  have hfilter : (S.internalW r).filter (fun w => S.collideAt t₁ t₂ w)
      = (S.internalW r).filter
        (fun w => F2val S hG t₁ t₂ (hG.σ w) = 0 ∨ w = hG.wstar t₁ t₂) := by
    apply Finset.filter_congr
    intro w hw
    exact hG.collide_iff t₁ t₂ r w hw
  have hdisj : Disjoint
      ((S.internalW r).filter (fun w => F2val S hG t₁ t₂ (hG.σ w) = 0))
      ((S.internalW r).filter (fun w => w = hG.wstar t₁ t₂)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hG.wstar_disjoint t₁ t₂ r w hw1.1 hw2.2 hw1.2
  have hcard : ((S.internalW r).filter (fun w => w = hG.wstar t₁ t₂)).card =
      (if hG.wstar t₁ t₂ ∈ S.internalW r then 1 else 0) := by
    by_cases hw : hG.wstar t₁ t₂ ∈ S.internalW r
    · rw [ite_eq_left hw]
      have hset : (S.internalW r).filter (fun w => w = hG.wstar t₁ t₂)
          = {hG.wstar t₁ t₂} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨Finset.mem_filter.mpr ⟨hw, rfl⟩,
          fun w hw' => (Finset.mem_filter.mp hw').2⟩
      rw [hset]
      simp
    · rw [ite_eq_right hw]
      rw [Finset.filter_false_of_mem]
      · simp
      · intro w hw' hweq
        exact hw (hweq ▸ hw')
  rw [hfilter, Finset.filter_or, Finset.card_union_of_disjoint hdisj, hcard]

/-- The A–A trichotomy and the "all" equivalence (Theorem B2), proved by
    factoring the F2 quadratic as `(α₁α₂+1)(s²−1)` (Lemma B0) and counting
    roots: if `α₁α₂ ≠ −1` there are no internal roots (internal `w`'s have
    `σ w ^ 2 ≠ 1`), so the count is 0 or 1 (the `w⋆` term); if
    `α₁α₂ = −1` the quadratic is identically zero and every internal `w`
    collides. -/
lemma AA_collideCount (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (_hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hinternal : (S.internalW r).card = (Fintype.card F - 1) / 2) :
    (collideCount S r t₁ t₂ = 0 ∨ collideCount S r t₁ t₂ = 1 ∨
      collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2) ∧
    (collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 ↔
      S.α t₁ * S.α t₂ = -1) := by
  obtain ⟨hs1, hs2⟩ := hG.AA_s t₁ t₂ hAA
  have hge := hG.card_ge_two
  have hfac : ∀ w : S.Pt, F2val S hG t₁ t₂ (hG.σ w)
      = (S.α t₁ * S.α t₂ + 1) * (hG.σ w ^ 2 - 1) := by
    intro w
    simp only [F2val]
    rw [hs1, hs2]
    ring
  by_cases hα : S.α t₁ * S.α t₂ = -1
  · -- Degenerate case: `F ≡ 0`, every internal `w` collides.
    have hF0 : ∀ w ∈ S.internalW r, F2val S hG t₁ t₂ (hG.σ w) = 0 := by
      intro w _
      rw [hfac, hα]
      simp
    have hwstar_not : hG.wstar t₁ t₂ ∉ S.internalW r := by
      intro hw
      exact hG.wstar_disjoint t₁ t₂ r (hG.wstar t₁ t₂) hw rfl (hF0 _ hw)
    have hcount : collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 := by
      rw [collideCount_eq_add, Finset.filter_true_of_mem hF0, hinternal]
      simp [hwstar_not]
    exact ⟨Or.inr (Or.inr hcount), ⟨fun _ => hα, fun _ => hcount⟩⟩
  · -- Non-degenerate case: no internal root, so the count is 0 or 1.
    have hA : S.α t₁ * S.α t₂ + 1 ≠ 0 := by
      intro h
      exact hα (by linear_combination h)
    have hroot0 : ((S.internalW r).filter
        (fun w => F2val S hG t₁ t₂ (hG.σ w) = 0)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw
      rw [hfac]
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hA h1
      · exact hG.σ_sq_ne_one r w hw (sub_eq_zero.mp h2)
    rw [collideCount_eq_add, hroot0]
    simp only [Finset.card_empty, zero_add]
    by_cases hw : hG.wstar t₁ t₂ ∈ S.internalW r
    · rw [ite_eq_left hw]
      exact ⟨Or.inr (Or.inl rfl),
        ⟨fun hc => absurd hα (by omega), fun hcon => absurd hcon hα⟩⟩
    · rw [ite_eq_right hw]
      exact ⟨Or.inl rfl,
        ⟨fun hc => absurd hα (by omega), fun hcon => absurd hcon hα⟩⟩

/- Lemma 6 (degenerate A–A collision; proved in the note, generic case):
   if z = π(t₁) ∩ π(t₂) is absolute, the two cops hit the same pair of
   N(w) at every w ∈ π(r) (in particular at every safe w).
   RESTATED (step 3 repair): the domain is now the internal w's
   (`internalW r` — the pair of N(w) is only defined there, per the
   note's remark on Thm B1), and the pair is required to be A–A
   (`hAA`); both the original domain and the missing `hAA` were part of
   why the original statement was false. Proved under `GoodPolarity`:
   `z` absolute gives `α₁α₂ = −1` (B0), hence `F ≡ 0`, hence collision
   at every internal `w`. -/
theorem lemma6_degenerate_AA_collision (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (hz : S.IsAbsolute z)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) :
    ∀ w ∈ S.internalW r, S.collideAt t₁ t₂ w := by
  have hα : S.α t₁ * S.α t₂ = -1 :=
    (hG.abs_iff_AA t₁ t₂ z r hAA hz_inter).mp hz
  obtain ⟨hs1, hs2⟩ := hG.AA_s t₁ t₂ hAA
  intro w hw
  rw [hG.collide_iff t₁ t₂ r w hw]
  left
  rw [hα, hs1, hs2]
  ring

/- Theorem B1 (converse of Lemma 6): collide-everywhere implies z
   absolute. In the mechanism note this was computational only
   (251/251 A–A pairs at q = 19; 231/231 at q = 23); the converse as
   stated is the later missing-step WS-B proof.
   RESTATED (step 3 repair): domain changed to the internal w's and the
   pair is required to be A–A (`hAA`), as in Lemma 6; the internal count
   `(q−1)/2` is supplied by `hinternal`. Proved under `GoodPolarity` via
   the trichotomy: colliding everywhere gives count `(q−1)/2 ≥ 2`, which
   forces the "all" case, hence `α₁α₂ = −1`, hence `z` absolute (B0). -/
theorem thmB1_converse (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hinternal : (S.internalW r).card = (Fintype.card F - 1) / 2)
    (hcoll : ∀ w ∈ S.internalW r, S.collideAt t₁ t₂ w) :
    S.IsAbsolute z := by
  have hcount : collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 := by
    unfold collideCount
    rw [Finset.filter_true_of_mem hcoll, hinternal]
  have hα := (AA_collideCount S hG t₁ t₂ z r hAA hz_inter hinternal).2.mp hcount
  exact (hG.abs_iff_AA t₁ t₂ z r hAA hz_inter).mpr hα

/- Theorem B2 (A–A trichotomy): an A–A pair collides at 0, 1, or all
   (q−1)/2 internal w's; "all" iff α₁α₂ = −1 iff z is absolute.
   RESTATED (step 3 repair): proved under `GoodPolarity` (the original
   statement was false without the geometric package); the count is the
   number of roots of the F2 quadratic plus at most one `w⋆`. -/
theorem thmB2_AA_trichotomy (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hinternal : (S.internalW r).card = (Fintype.card F - 1) / 2) :
    collideCount S r t₁ t₂ = 0 ∨ collideCount S r t₁ t₂ = 1 ∨
      collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 :=
  (AA_collideCount S hG t₁ t₂ z r hAA hz_inter hinternal).1

theorem thmB2_all_iff (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hinternal : (S.internalW r).card = (Fintype.card F - 1) / 2) :
    (collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 ↔
      S.α t₁ * S.α t₂ = -1) ∧
    (S.α t₁ * S.α t₂ = -1 ↔ S.IsAbsolute z) :=
  ⟨(AA_collideCount S hG t₁ t₂ z r hAA hz_inter hinternal).2,
    (hG.abs_iff_AA t₁ t₂ z r hAA hz_inter).symm⟩

/- Theorem B3: every non-A–A pair collides at ≤ 3 internal w's, and the
   identically-zero quadratics are exactly the degenerate A–A pairs.
   RESTATED (step 3 repair): proved under `GoodPolarity`. The `≤ 3` bound
   is derived: if the F2 quadratic vanished identically, its coefficients
   would force `s₁ + s₂ = 0` and `s₁s₂ = −1`, i.e. an A–A pair,
   contradicting `hAA`; so the quadratic is nonzero, has `≤ 2` roots, and
   there is at most one same-point collision `w⋆`. The characterisation
   follows from the same coefficient computation plus B0. -/
theorem thmB3_nonAA_bound (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ r : S.Pt)
    (hAA : ¬ S.IsAA t₁ t₂) :
    collideCount S r t₁ t₂ ≤ 3 := by
  have hne : S.α t₁ * S.α t₂ - hG.s t₁ * hG.s t₂ ≠ 0 ∨
      hG.s t₁ + hG.s t₂ ≠ 0 ∨ (1 + S.α t₁ * S.α t₂) ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨hA, hB, hC⟩ := h
    have hα : S.α t₁ * S.α t₂ = -1 := by linear_combination hC
    have hs1 : hG.s t₁ * hG.s t₂ = -1 := by
      rw [← hα]
      exact (sub_eq_zero.mp hA).symm
    exact hAA (hG.AA_of_s t₁ t₂ hB hs1)
  have hinj : Set.InjOn hG.σ
      ↑((S.internalW r).filter (fun w => F2val S hG t₁ t₂ (hG.σ w) = 0)) := by
    intro w₁ hw₁ w₂ hw₂ h
    exact hG.σ_inj r w₁ w₂ (Finset.mem_filter.mp hw₁).1
      (Finset.mem_filter.mp hw₂).1 h
  have hroot : ((S.internalW r).filter
      (fun w => F2val S hG t₁ t₂ (hG.σ w) = 0)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn hG.σ ?_ hinj)
      (quad_filter_card_le_two hne Finset.univ)
    intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, hw.2⟩
  rw [collideCount_eq_add]
  have hif : (if hG.wstar t₁ t₂ ∈ S.internalW r then 1 else 0) ≤ 1 := by
    split <;> simp
  exact Nat.add_le_add hroot hif

theorem thmB3_degenerate_characterisation (S : PolaritySetup F) (hG : GoodPolarity S)
    (t₁ t₂ z r : S.Pt)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) :
    S.QuadIdenticallyZero t₁ t₂ ↔
      (S.IsAA t₁ t₂ ∧ S.IsAbsolute z) := by
  rw [hG.quad_iff]
  constructor
  · rintro ⟨hA, hB, hC⟩
    have hα : S.α t₁ * S.α t₂ = -1 := by linear_combination hC
    have hs1 : hG.s t₁ * hG.s t₂ = -1 := by
      rw [← hα]
      exact (sub_eq_zero.mp hA).symm
    have hAA : S.IsAA t₁ t₂ := hG.AA_of_s t₁ t₂ hB hs1
    exact ⟨hAA, (hG.abs_iff_AA t₁ t₂ z r hAA hz_inter).mpr hα⟩
  · rintro ⟨hAA, hz⟩
    have hα : S.α t₁ * S.α t₂ = -1 :=
      (hG.abs_iff_AA t₁ t₂ z r hAA hz_inter).mp hz
    obtain ⟨hs1, hs2⟩ := hG.AA_s t₁ t₂ hAA
    refine ⟨?_, hs2, ?_⟩
    · rw [hα, hs1]
      ring
    · rw [hα]
      ring

/- FALSE as stated (step 3): the abstract `PolaritySetup` structure
   carries no axioms linking `IsAbsolute` / `Line` / `collideAt` /
   `IsAA` / `QuadIdenticallyZero`, so the six theorems above, in their
   ORIGINAL form (no `GoodPolarity` hypothesis, `Line (π r)` domain, no
   `hAA`), are falsifiable by trivial instances. The machine-checked
   counterexamples below use three such instances (`badSetupA1`,
   `badSetupA2` over `ZMod 2`, `badSetupB` over `ZMod 7`) and are kept
   as the record that the original statements were false. The six
   theorems are now restated above under the `GoodPolarity` package and
   proved there; the restatement repairs are documented at each theorem. -/

/-- Trivial polarity setup falsifying Lemma 6: every point is absolute,
    no pair ever collides. (Marked `@[reducible]` so that `S.Pt` unfolds
    to `Fin 5` at reducible transparency — otherwise the `Fin 5` literals
    used at `S.Pt` break `rw`/`simp` matching.) -/
@[reducible]
def badSetupA1 : PolaritySetup (ZMod 2) where
  Pt := Fin 5
  instFintype := inferInstance
  π := id
  Line := fun _ => Finset.univ
  IsAbsolute := fun _ => True
  internalW := fun _ => Finset.univ
  collideAt := fun _ _ _ => False
  α := fun _ => 1
  IsAA := fun _ _ => False
  QuadIdenticallyZero := fun _ _ => True

/-- Trivial polarity setup falsifying Thm B1, Thm B3's bound and Thm B3's
    characterisation: no point is absolute, every pair collides at
    every internal `w`, no pair is A–A. -/
@[reducible]
def badSetupA2 : PolaritySetup (ZMod 2) where
  Pt := Fin 5
  instFintype := inferInstance
  π := id
  Line := fun _ => Finset.univ
  IsAbsolute := fun _ => False
  internalW := fun _ => Finset.univ
  collideAt := fun _ _ _ => True
  α := fun _ => 1
  IsAA := fun _ _ => False
  QuadIdenticallyZero := fun _ _ => True

/-- `ZMod 7` is a field (needed for `badSetupB`). -/
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Trivial polarity setup falsifying Thm B2 and its `all` iff: over
    `ZMod 7`, three internal `w`'s, collisions at exactly two of them,
    `α₀ * α₁ = -1` but no point absolute. -/
@[reducible]
def badSetupB : PolaritySetup (ZMod 7) where
  Pt := Fin 5
  instFintype := inferInstance
  π := id
  Line := fun _ => Finset.univ
  IsAbsolute := fun _ => False
  internalW := fun _ => {0, 1, 2}
  collideAt := fun _ _ w => w ≠ 2
  α := fun w => if w = 0 then -1 else 1
  IsAA := fun _ _ => True
  QuadIdenticallyZero := fun _ _ => False

theorem lemma6_degenerate_AA_collision_false :
    ¬ ∀ (S : PolaritySetup.{0, 0} (ZMod 2)) (t₁ t₂ z r : S.Pt),
      S.IsAbsolute z → (z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) →
      ∀ w ∈ S.Line (S.π r), S.collideAt t₁ t₂ w := by
  intro h
  have hcon := h badSetupA1 (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) trivial
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  exact hcon (0 : Fin 5) (Finset.mem_univ _)

theorem thmB1_converse_false :
    ¬ ∀ (S : PolaritySetup.{0, 0} (ZMod 2)) (t₁ t₂ z r : S.Pt),
      (z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) →
      (∀ w ∈ S.Line (S.π r), S.collideAt t₁ t₂ w) → S.IsAbsolute z := by
  intro h
  have hcon := h badSetupA2 (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5)
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    (by intro w _; trivial)
  exact hcon

theorem thmB2_AA_trichotomy_false :
    ¬ ∀ (S : PolaritySetup.{0, 0} (ZMod 7)) (t₁ t₂ z r : S.Pt),
      S.IsAA t₁ t₂ →
      (z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) →
      (S.internalW r).card = (Fintype.card (ZMod 7) - 1) / 2 →
      collideCount S r t₁ t₂ = 0 ∨ collideCount S r t₁ t₂ = 1 ∨
        collideCount S r t₁ t₂ = (Fintype.card (ZMod 7) - 1) / 2 := by
  intro h
  have hcard7 : Fintype.card (ZMod 7) = 7 := by decide
  have hcon := h badSetupB (0 : Fin 5) (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) trivial
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    (by rw [hcard7]; decide)
  have hcount : collideCount badSetupB (0 : Fin 5) (0 : Fin 5) (1 : Fin 5) = 2 := by
    -- Swap the filter's `Classical.propDecidable` instance for the
    -- computable one *before* unfolding the setup (so predicate and
    -- instance still agree), then `decide` evaluates the count.
    unfold collideCount
    rw [Finset.filter_congr_decidable _ _
      (fun w => Classical.propDecidable (badSetupB.collideAt (0 : Fin 5) (1 : Fin 5) w))]
    decide
  rw [hcount, hcard7] at hcon
  rcases hcon with h0 | h1 | h3 <;> omega

theorem thmB2_all_iff_false :
    ¬ ∀ (S : PolaritySetup.{0, 0} (ZMod 7)) (t₁ t₂ z r : S.Pt),
      S.IsAA t₁ t₂ →
      (z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) →
      (S.internalW r).card = (Fintype.card (ZMod 7) - 1) / 2 →
      (collideCount S r t₁ t₂ = (Fintype.card (ZMod 7) - 1) / 2 ↔
        S.α t₁ * S.α t₂ = -1) ∧
      (S.α t₁ * S.α t₂ = -1 ↔ S.IsAbsolute z) := by
  intro h
  have hcard7 : Fintype.card (ZMod 7) = 7 := by decide
  have hcon := h badSetupB (0 : Fin 5) (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) trivial
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    (by rw [hcard7]; decide)
  have hα : badSetupB.α (0 : Fin 5) * badSetupB.α (1 : Fin 5) = -1 := by decide
  have hAbs : ¬ badSetupB.IsAbsolute (0 : Fin 5) := by simp [badSetupB]
  exact hAbs (hcon.2.mp hα)

theorem thmB3_nonAA_bound_false :
    ¬ ∀ (S : PolaritySetup.{0, 0} (ZMod 2)) (t₁ t₂ r : S.Pt),
      ¬ S.IsAA t₁ t₂ → collideCount S r t₁ t₂ ≤ 3 := by
  intro h
  have hcon := h badSetupA2 (0 : Fin 5) (0 : Fin 5) (0 : Fin 5)
    (by simp [badSetupA2])
  have hcount : collideCount badSetupA2 (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) = 5 := by
    simp [collideCount, badSetupA2]
  rw [hcount] at hcon
  omega

theorem thmB3_degenerate_characterisation_false :
    ¬ ∀ (S : PolaritySetup.{0, 0} (ZMod 2)) (t₁ t₂ z r : S.Pt),
      (z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) →
      (S.QuadIdenticallyZero t₁ t₂ ↔ (S.IsAA t₁ t₂ ∧ S.IsAbsolute z)) := by
  intro h
  have hcon := h badSetupA2 (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5)
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hQ : badSetupA2.QuadIdenticallyZero (0 : Fin 5) (0 : Fin 5) := by trivial
  exact (hcon.mp hQ).1

end Meyniel
