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
   Status: Mathlib DRAFT — written, NOT compiled. Bug-fixing is step 2. -/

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

/- Lemma 6 (degenerate A–A collision; proved in the note, generic case):
   if z = π(t₁) ∩ π(t₂) is absolute, the two cops hit the same pair of
   N(w) at every w ∈ π(r) (in particular at every safe w). -/
theorem lemma6_degenerate_AA_collision (S : PolaritySetup F)
    (t₁ t₂ z r : S.Pt)
    (hz : S.IsAbsolute z)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) :
    ∀ w ∈ S.Line (S.π r), S.collideAt t₁ t₂ w := by
  -- TODO (step 2): the note's proof moves z to [0:0:1] by a collineation
  -- preserving the conic and computes y₁ ~ y₂ directly; needs the
  -- projective-plane coordinate model and the polarity equations, none
  -- of which is in this abstract setup yet.
  sorry

/- Theorem B1 (converse of Lemma 6): collide-everywhere implies z
   absolute. In the mechanism note this was computational only
   (251/251 A–A pairs at q = 19; 231/231 at q = 23); the converse as
   stated is the later missing-step WS-B proof. -/
theorem thmB1_converse (S : PolaritySetup F)
    (t₁ t₂ z r : S.Pt)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hcoll : ∀ w ∈ S.Line (S.π r), S.collideAt t₁ t₂ w) :
    S.IsAbsolute z := by
  -- TODO (step 2): the WS-B proof; needs the collision-quadratics
  -- machinery and the coordinate computation of Lemma 6 run backwards.
  sorry

/- Theorem B2 (A–A trichotomy): an A–A pair collides at 0, 1, or all
   (q−1)/2 internal w's; "all" iff α₁α₂ = −1 iff z is absolute. -/
theorem thmB2_AA_trichotomy (S : PolaritySetup F)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hinternal : (S.internalW r).card = (Fintype.card F - 1) / 2) :
    collideCount S r t₁ t₂ = 0 ∨ collideCount S r t₁ t₂ = 1 ∨
      collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 := by
  -- TODO (step 2): needs the collision quadratic: the count is the
  -- number of roots in the internal set of a quadratic over F, hence
  -- 0, 1, or all — the "all" case being the identically-zero quadratic.
  sorry

theorem thmB2_all_iff (S : PolaritySetup F)
    (t₁ t₂ z r : S.Pt)
    (hAA : S.IsAA t₁ t₂)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂))
    (hinternal : (S.internalW r).card = (Fintype.card F - 1) / 2) :
    (collideCount S r t₁ t₂ = (Fintype.card F - 1) / 2 ↔
      S.α t₁ * S.α t₂ = -1) ∧
    (S.α t₁ * S.α t₂ = -1 ↔ S.IsAbsolute z) := by
  -- TODO (step 2): the "all" case is exactly the identically-zero
  -- collision quadratic, whose coefficient condition is α₁α₂ = −1,
  -- which is exactly z absolute (Lemma 6 + Thm B1).
  sorry

/- Theorem B3: every non-A–A pair collides at ≤ 3 internal w's, and the
   identically-zero quadratics are exactly the degenerate A–A pairs. -/
theorem thmB3_nonAA_bound (S : PolaritySetup F)
    (t₁ t₂ r : S.Pt)
    (hAA : ¬ S.IsAA t₁ t₂) :
    collideCount S r t₁ t₂ ≤ 3 := by
  -- TODO (step 2): a non-degenerate collision quadratic over F has at
  -- most 2 roots; the ≤ 3 bound accounts for the boundary/degenerate
  -- bookkeeping in the note — check the exact constant against the
  -- note's statement before finalising.
  sorry

theorem thmB3_degenerate_characterisation (S : PolaritySetup F)
    (t₁ t₂ z r : S.Pt)
    (hz_inter : z ∈ S.Line (S.π t₁) ∧ z ∈ S.Line (S.π t₂)) :
    S.QuadIdenticallyZero t₁ t₂ ↔
      (S.IsAA t₁ t₂ ∧ S.IsAbsolute z) := by
  -- TODO (step 2): needs the collision quadratic made explicit in the
  -- setup (currently only the predicate `QuadIdenticallyZero`); the
  -- forward direction is Thm B2's "all" case, the reverse is Lemma 6.
  sorry

/- FALSE as stated (step 3): the abstract `PolaritySetup` structure
   carries no axioms linking `IsAbsolute` / `Line` / `collideAt` /
   `IsAA` / `QuadIdenticallyZero`, so all six theorems above are
   falsifiable by trivial instances. The machine-checked counterexamples
   below use three such instances (`badSetupA1`, `badSetupA2` over
   `ZMod 2`, `badSetupB` over `ZMod 7`); the six `sorry`s are left in
   place. Restoring these theorems needs the polarity geometry (and the
   collision quadratics) as axioms or definitions in the setup. -/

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
