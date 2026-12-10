import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Basic
import LeanFormalization.Meyniel.TheoremQ

open Classical

/-
# Robber bound B′(q) for ER(q) — Mathlib DRAFT (step 1)

Source: `~/workspace/meyniel/analysis-meyniel-secant-generalization.md` §2
(WS2 robber schema; BACKLOG.md §1C, rank 26).

Theorem (as stated in the source). For every prime power q, c(ER(q)) ≥ B′(q),
where B′(q) = (q+3)/2 for q ≡ 3 (mod 4), (q+1)/2 for q ≡ 1 (mod 4), q/2+1
for q even — exactly the conjectured value. Cover/goodcover numbers proved at
general q (Thm A, ψ-pairing t ↦ −d/t, character sum Σχ(t²+d) = −1); the H_k
refuge survives for exactly k < B′(q) and collapses for k ≥ B′(q) (Thm B3).

Status: DRAFT. Mathlib assumed available; NOT compiled (step 1: write, do not
compile). Every `sorry` carries a `-- TODO (step 2)` comment. The three
concrete values B′(7) = 5, B′(11) = 7, B′(13) = 7 are proved by `decide`.

First missing lemma / framework: the finite-field polarity construction of
ER(q) (points of PG(2,q), u ~ v iff u·v = 0) — `IsERGraph` below is only the
order/degree shadow of it — and the character-sum machinery behind Thm A.
The cop-number game framework is imported from `TheoremQ`.

Correction (step 4): Thm A as formalised (`cover_numbers`) turned out to be
FALSE as stated — the shadow does not pin down the polarity adjacency — and
is replaced below by the proved counterexample `cover_numbers_counterexample`.
-/

-- B′(q): the proved robber lower bound, by cases on q mod 4 (q odd) / parity.
-- q ≡ 3 (mod 4) ↦ (q+3)/2; q ≡ 1 (mod 4) ↦ (q+1)/2; q even ↦ q/2+1.
def B' (q : ℕ) : ℕ :=
  if q % 2 = 0 then q / 2 + 1
  else if q % 4 = 3 then (q + 3) / 2
  else (q + 1) / 2

-- Concrete values (7 ≡ 3 mod 4 ↦ (7+3)/2 = 5; 11 ≡ 3 mod 4 ↦ 7;
-- 13 ≡ 1 mod 4 ↦ (13+1)/2 = 7).
theorem B'_seven : B' 7 = 5 := by decide

theorem B'_eleven : B' 11 = 7 := by decide

theorem B'_thirteen : B' 13 = 7 := by decide

-- `IsERGraph G q`: `G` is the orthogonal polarity graph ER(q), as far as this
-- draft pins it down — order q²+q+1, every vertex of degree q or q+1. The
-- polarity construction itself, C₄-freeness, and diameter 2 are part of the
-- first missing lemma (see the file header).
def IsERGraph {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ) : Prop :=
  Fintype.card V = q ^ 2 + q + 1 ∧
  ∀ v : V, G.degree v = q ∨ G.degree v = q + 1

-- Absolute vertices of ER(q): in the polarity picture, the points on the
-- conic. Graph-theoretically they are the vertices of degree q (the others
-- have degree q+1).
def IsAbsolute {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ) (v : V) : Prop :=
  G.degree v = q

-- The one-step covering number at `v`: the fewest cops whose closed
-- neighbourhoods cover all of N(v). (The blocking number b(r) of the source
-- note is the closed-neighbourhood analogue; `coverNumber` is the open
-- version used by Thm A.)
noncomputable def coverNumber {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧
    ∀ w : V, G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w}

-- CORRECTION (step 4): Thm A (`cover_numbers`) as formalised below is FALSE,
-- so it is removed and replaced by the explicit counterexample
-- `cover_numbers_counterexample`. The flaw is `IsERGraph`: it is only the
-- order/degree shadow of ER(q), and the ψ-pairing / character-sum argument
-- needs the actual polarity adjacency (u ~ v iff u·v = 0), which no hypothesis
-- here pins down. The true version of Thm A must be stated for the polarity
-- graph itself, once that construction exists. Counterexample at q = 3
-- (F = ZMod 3, χ the Legendre symbol, so `hCharSum` holds): the 13-vertex
-- graph below has order 3²+3+1 and every degree 3 or 4, hence satisfies
-- `IsERGraph G 3`, but vertex 0 has coverNumber ≤ 1 — the single vertex 4 is
-- adjacent to all of N(0) = {1, 2, 3} — while the claimed bound is (3+1)/2 = 2.

/-- Edge list of the counterexample graph (both orientations listed). Degrees:
    vertices 0–7 and 9–12 have degree 3; vertex 8 has degree 4. -/
def coverCounterEdges : List (Fin 13 × Fin 13) :=
  [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0),
   (4, 1), (1, 4), (4, 2), (2, 4), (4, 3), (3, 4),
   (1, 5), (5, 1), (2, 6), (6, 2), (3, 7), (7, 3),
   (5, 6), (6, 5), (6, 7), (7, 6), (7, 8), (8, 7), (8, 9), (9, 8),
   (9, 10), (10, 9), (10, 11), (11, 10), (11, 12), (12, 11), (12, 5), (5, 12),
   (8, 10), (10, 8), (8, 11), (11, 8), (9, 12), (12, 9)]

/-- The counterexample graph: 13 vertices, degrees 3 or 4, with N(0) = {1, 2, 3}
    covered by the single vertex 4. -/
def coverCounterGraph : SimpleGraph (Fin 13) :=
  SimpleGraph.fromRel (fun a b => (a, b) ∈ coverCounterEdges)

/-- Decidability of adjacency in the counterexample graph, by unfolding the
    `fromRel` definition (needed for `decide` on the degrees and the cover). -/
instance : DecidableRel coverCounterGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ coverCounterEdges ∨ (b, a) ∈ coverCounterEdges)))

/-- The Legendre symbol mod 3: χ(0) = 0, χ(1) = 1, χ(2) = -1. -/
def counterChar : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1

/-- Adjacency in the counterexample graph, unfolded. -/
lemma coverCounter_adj (a b : Fin 13) :
    coverCounterGraph.Adj a b ↔ a ≠ b ∧ ((a, b) ∈ coverCounterEdges ∨ (b, a) ∈ coverCounterEdges) :=
  SimpleGraph.fromRel_adj _ a b

/-- The edge list has no loops. -/
lemma coverCounter_diag : ∀ a : Fin 13, (a, a) ∉ coverCounterEdges := by
  intro a
  fin_cases a <;> decide

/-- Neighbourhoods of the counterexample graph, as an explicit filter over the
    edge list (no `degree`/`neighborFinset` instance is evaluated here, so the
    computation stays with the list-membership predicate). -/
lemma coverCounter_neighborSet (v : Fin 13) :
    coverCounterGraph.neighborSet v =
      ↑(Finset.univ.filter (fun w => (v, w) ∈ coverCounterEdges ∨ (w, v) ∈ coverCounterEdges)) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, coverCounter_adj, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    intro hvw
    subst hvw
    rcases h with h | h <;> exact absurd h (coverCounter_diag v)

/-- Thm A is false as stated: at q = 3 the character-sum hypothesis holds for
    the Legendre symbol, `coverCounterGraph` satisfies the `IsERGraph` shadow,
    but the claimed bound (3+1)/2 = 2 fails at vertex 0, whose neighbourhood is
    covered by the single vertex 4. -/
theorem cover_numbers_counterexample :
    ∃ (χ : ZMod 3 → ℤ),
      (∀ d : ZMod 3, d ≠ 0 → ∑ t : ZMod 3, χ (t ^ 2 + d) = -1) ∧
      ∃ (G : SimpleGraph (Fin 13)), IsERGraph G (Fintype.card (ZMod 3)) ∧
        ¬ (∀ v : Fin 13, (Fintype.card (ZMod 3) + 1) / 2 ≤ coverNumber G v) := by
  refine ⟨counterChar, ?_, coverCounterGraph, ?_, ?_⟩
  · decide
  · rw [ZMod.card]
    refine ⟨?_, ?_⟩
    · simp
    · intro v
      rw [← SimpleGraph.ncard_neighborSet, coverCounter_neighborSet]
      simp only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Finset.coe_sort_coe,
        Fintype.card_coe]
      fin_cases v <;> decide
  · intro h
    rw [ZMod.card] at h
    have hle : coverNumber coverCounterGraph 0 ≤ 1 := by
      apply Nat.sInf_le
      exact ⟨{4}, by decide, by decide⟩
    have h0 := h 0
    omega

-- Thm B3 (the H_k refuge). The rule "stay inside H_k = {r : b(r) > k}"
-- survives for exactly k < B′(q) — H_k is nonempty — and collapses for every
-- k ≥ B′(q): at collapse H_k is contained in the absolute points, dominated
-- by (q+3)/2 cops via an explicit p-construction, or by a single cop at the
-- nucleus (even q).
theorem hk_refuge {F : Type} [Field F] [Fintype F] (χ : F → ℤ)
    (hCharSum : ∀ d : F, d ≠ 0 → ∑ t : F, χ (t ^ 2 + d) = -1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F)) :
    (∀ k : ℕ, k < B' (Fintype.card F) →
      (Finset.univ.filter (fun r => k < coverNumber G r)).Nonempty) ∧
    (∀ k : ℕ, B' (Fintype.card F) ≤ k → ∀ r : V,
      k < coverNumber G r → IsAbsolute G (Fintype.card F) r) := by
  -- TODO (step 2): BLOCKED — the source proof goes through Thm A
  -- (`cover_numbers`), which is FALSE as stated (see
  -- `cover_numbers_counterexample`); the refuge argument needs the true,
  -- polarity-graph version of Thm A, i.e. the ER(q) construction (first
  -- missing framework), plus the p-construction / nucleus domination.
  sorry

-- Main robber bound: c(ER(q)) ≥ B′(q) for every prime power q (q = |F| for a
-- finite field F). The character sum Σχ(t²+d) = −1 is hypothesis `hCharSum`.
theorem robber_bound {F : Type} [Field F] [Fintype F] (χ : F → ℤ)
    (hCharSum : ∀ d : F, d ≠ 0 → ∑ t : F, χ (t ^ 2 + d) = -1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F)) :
    B' (Fintype.card F) ≤ copNumber G := by
  -- TODO (step 2): BLOCKED — assembles Thm A (`cover_numbers`, false as
  -- stated; see `cover_numbers_counterexample`) and Thm B3 (`hk_refuge`):
  -- for k < B′(q) the robber stays inside H_k forever, so k cops lose.
  -- Needs the polarity-graph version of Thm A and the H_k strategy argument
  -- in the `CopsWin` framework of `TheoremQ`.
  sorry

-- Corollary at q = 7: c(ER(7)) ≥ 5 (the lower half of c(ER(7)) = 5).
theorem robber_bound_seven (χ : ZMod 7 → ℤ)
    (hCharSum : ∀ d : ZMod 7, d ≠ 0 → ∑ t : ZMod 7, χ (t ^ 2 + d) = -1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G 7) :
    5 ≤ copNumber G := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := robber_bound χ hCharSum G (by rw [ZMod.card]; exact hER)
  rw [ZMod.card, B'_seven] at h
  exact h

-- Corollary at q = 11: c(ER(11)) ≥ 7 (the lower half of c(ER(11)) = 7).
theorem robber_bound_eleven (χ : ZMod 11 → ℤ)
    (hCharSum : ∀ d : ZMod 11, d ≠ 0 → ∑ t : ZMod 11, χ (t ^ 2 + d) = -1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G 11) :
    7 ≤ copNumber G := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h := robber_bound χ hCharSum G (by rw [ZMod.card]; exact hER)
  rw [ZMod.card, B'_eleven] at h
  exact h

-- Corollary at q = 13: c(ER(13)) ≥ 7 (the lower half of c(ER(13)) ∈ [7, 8]).
theorem robber_bound_thirteen (χ : ZMod 13 → ℤ)
    (hCharSum : ∀ d : ZMod 13, d ≠ 0 → ∑ t : ZMod 13, χ (t ^ 2 + d) = -1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G 13) :
    7 ≤ copNumber G := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h := robber_bound χ hCharSum G (by rw [ZMod.card]; exact hER)
  rw [ZMod.card, B'_thirteen] at h
  exact h

