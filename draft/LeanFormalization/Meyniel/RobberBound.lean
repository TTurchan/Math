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

Status: step 4 — compiles; no `sorry` remains. The three concrete values
B′(7) = 5, B′(11) = 7, B′(13) = 7 are proved by `decide`.

First missing lemma / framework: the finite-field polarity construction of
ER(q) (points of PG(2,q), u ~ v iff u·v = 0) — `IsERGraph` below is only the
order/degree shadow of it — and the character-sum machinery behind Thm A.
The cop-number game framework is imported from `TheoremQ`.

Correction (step 4): Thm A as formalised (`cover_numbers`) turned out to be
FALSE as stated — the shadow does not pin down the polarity adjacency — and
is replaced below by the proved counterexample `cover_numbers_counterexample`.

Correction (step 4, wave 24): the two remaining step-2 sorries are also FALSE
as stated, and are replaced below by proved counterexamples. `hk_refuge`
fails for every graph: `coverNumber` as formalised is degenerate
(`coverNumber_le_one` — the singleton `{v}` always covers `N(v)`), so its
first conjunct is impossible; see `hk_refuge_counterexample`. `robber_bound`
fails at q = 3: two cops win on `coverCounterGraph`
(`copsWin_coverCounterGraph_two`), so `copNumber ≤ 2 < 3 = B'(3)`; see
`robber_bound_counterexample`. The q = 7 / 11 / 13 corollaries depended on
`robber_bound` and are removed. The honest restatement of both results needs
the polarity-graph ER(q) (u ~ v iff u·v = 0), not the order/degree shadow,
and a corrected `coverNumber` with the covering cops `≠ r` (the source's
`b(r)`); the minimal restatements are recorded in the counterexample doc
comments.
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

/-- The character-sum hypothesis holds for the Legendre symbol mod 3
    (shared by the counterexamples below). -/
lemma counterChar_sum :
    ∀ d : ZMod 3, d ≠ 0 → ∑ t : ZMod 3, counterChar (t ^ 2 + d) = -1 := by
  decide

/-- The counterexample graph satisfies the `IsERGraph` shadow at q = 3
    (shared by the counterexamples below). -/
lemma coverCounterGraph_isER : IsERGraph coverCounterGraph (Fintype.card (ZMod 3)) := by
  rw [ZMod.card]
  refine ⟨?_, ?_⟩
  · simp
  · intro v
    rw [← SimpleGraph.ncard_neighborSet, coverCounter_neighborSet]
    simp only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Finset.coe_sort_coe,
      Fintype.card_coe]
    fin_cases v <;> decide

/-- Thm A is false as stated: at q = 3 the character-sum hypothesis holds for
    the Legendre symbol, `coverCounterGraph` satisfies the `IsERGraph` shadow,
    but the claimed bound (3+1)/2 = 2 fails at vertex 0, whose neighbourhood is
    covered by the single vertex 4. -/
theorem cover_numbers_counterexample :
    ∃ (χ : ZMod 3 → ℤ),
      (∀ d : ZMod 3, d ≠ 0 → ∑ t : ZMod 3, χ (t ^ 2 + d) = -1) ∧
      ∃ (G : SimpleGraph (Fin 13)), IsERGraph G (Fintype.card (ZMod 3)) ∧
        ¬ (∀ v : Fin 13, (Fintype.card (ZMod 3) + 1) / 2 ≤ coverNumber G v) := by
  refine ⟨counterChar, counterChar_sum, coverCounterGraph, coverCounterGraph_isER, ?_⟩
  · intro h
    rw [ZMod.card] at h
    have hle : coverNumber coverCounterGraph 0 ≤ 1 := by
      apply Nat.sInf_le
      exact ⟨{4}, by decide, by decide⟩
    have h0 := h 0
    omega

/-- `coverNumber` as formalised is degenerate: the singleton `{v}` always
    covers `N(v)`, since every neighbour of `v` is adjacent to `v` itself.
    So `coverNumber G v ≤ 1` for every `G` and `v`. (The source's blocking
    number `b(r)` avoids this by requiring the cops to be `≠ r`; see the
    doc comment on `hk_refuge_counterexample`.) -/
lemma coverNumber_le_one {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    coverNumber G v ≤ 1 := by
  apply Nat.sInf_le
  exact ⟨{v}, Finset.card_singleton v, fun w hw => ⟨v, Finset.mem_singleton_self v, Or.inr hw⟩⟩

/-- CORRECTION (step 4): Thm B3 (`hk_refuge`) as formalised is FALSE, and the
    flaw is worse than Thm A's: it fails for every graph, not just for the
    shadow. By `coverNumber_le_one`, `coverNumber G r ≤ 1` for all `r`, so the
    first conjunct — which needs some `r` with `1 < coverNumber G r` whenever
    `1 < B'(q)` — is impossible. Counterexample at q = 3 (B'(3) = 3): the
    character-sum hypothesis holds for the Legendre symbol and
    `coverCounterGraph` satisfies the shadow, but no vertex has
    `coverNumber > 1`.
    Minimal honest restatement: `coverNumber` must exclude `v` from the
    covering set (cops `≠ r`, as in the source's `b(r)` — WS2: "minimum cops
    (≠ r) whose closed neighbourhoods cover N[r]"; with that fix, Thm B1
    `b(r) = cover(r)` is the statement to formalise). Even with the fix, the
    refuge argument still needs the true, polarity-graph version of Thm A
    (the ER(q) construction — first missing framework), plus the
    p-construction / nucleus domination for the collapse half. -/
theorem hk_refuge_counterexample :
    ∃ (χ : ZMod 3 → ℤ),
      (∀ d : ZMod 3, d ≠ 0 → ∑ t : ZMod 3, χ (t ^ 2 + d) = -1) ∧
      ∃ (G : SimpleGraph (Fin 13)), IsERGraph G (Fintype.card (ZMod 3)) ∧
        ¬ ((∀ k : ℕ, k < B' (Fintype.card (ZMod 3)) →
              (Finset.univ.filter (fun r => k < coverNumber G r)).Nonempty) ∧
           (∀ k : ℕ, B' (Fintype.card (ZMod 3)) ≤ k → ∀ r : Fin 13,
              k < coverNumber G r → IsAbsolute G (Fintype.card (ZMod 3)) r)) := by
  refine ⟨counterChar, counterChar_sum, coverCounterGraph, coverCounterGraph_isER, ?_⟩
  rintro ⟨h1, -⟩
  have hB : B' (Fintype.card (ZMod 3)) = 3 := by rw [ZMod.card]; decide
  obtain ⟨r, hr⟩ := h1 1 (by rw [hB]; norm_num)
  rw [Finset.mem_filter] at hr
  have hle := coverNumber_le_one coverCounterGraph r
  omega

/-- Two cops win on the counterexample graph: from the initial placement
    `(1, 7)` the cops force a capture in at most 2 rounds against every
    robber start. The strategy (verified by exhaustive game solving over
    the 13-vertex game tree): the first move depends on the robber start `r`;
    five starts are captured on the first move, and the other six leave
    three replies each, all captured on the second move:
    `r = 0, 3, 5, 6, 8` captured at once; `r = 2` via `(1, 6)`, `r = 4` via
    `(0, 3)`, `r = 9, 11, 12` via `(5, 8)`, `r = 10` via `(0, 8)`.
    This is what kills `robber_bound` (see `robber_bound_counterexample`):
    `copNumber coverCounterGraph ≤ 2 < 3 = B'(3)`. -/
theorem copsWin_coverCounterGraph_two : CopsWin coverCounterGraph 2 := by
  refine ⟨![1, 7], 2, ?_⟩
  intro r hr
  fin_cases r
  · refine CopsWinFrom.stepCapture ![0, 3] ?_ ?_ <;> decide
  · exact absurd hr (by decide)
  · refine CopsWinFrom.stepReply ![1, 6] (by decide) ?_
    intro r' h1 h2
    fin_cases r'
    · refine CopsWinFrom.stepCapture ![0, 2] ?_ ?_ <;> decide
    · exact absurd h2 (by decide)
    · refine CopsWinFrom.stepCapture ![0, 2] ?_ ?_ <;> decide
    · exact absurd h1 (by decide)
    · refine CopsWinFrom.stepCapture ![4, 2] ?_ ?_ <;> decide
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · refine CopsWinFrom.stepCapture ![0, 3] ?_ ?_ <;> decide
  · refine CopsWinFrom.stepReply ![0, 3] (by decide) ?_
    intro r' h1 h2
    fin_cases r'
    · exact absurd h2 (by decide)
    · refine CopsWinFrom.stepCapture ![1, 0] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![2, 0] ?_ ?_ <;> decide
    · exact absurd h2 (by decide)
    · refine CopsWinFrom.stepCapture ![0, 4] ?_ ?_ <;> decide
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · refine CopsWinFrom.stepCapture ![5, 3] ?_ ?_ <;> decide
  · refine CopsWinFrom.stepCapture ![0, 6] ?_ ?_ <;> decide
  · exact absurd hr (by decide)
  · refine CopsWinFrom.stepCapture ![0, 8] ?_ ?_ <;> decide
  · refine CopsWinFrom.stepReply ![5, 8] (by decide) ?_
    intro r' h1 h2
    fin_cases r'
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · refine CopsWinFrom.stepCapture ![1, 9] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![1, 10] ?_ ?_ <;> decide
    · exact absurd h1 (by decide)
    · refine CopsWinFrom.stepCapture ![12, 7] ?_ ?_ <;> decide
  · refine CopsWinFrom.stepReply ![0, 8] (by decide) ?_
    intro r' h1 h2
    fin_cases r'
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · refine CopsWinFrom.stepCapture ![0, 9] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![0, 10] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![0, 11] ?_ ?_ <;> decide
    · exact absurd h1 (by decide)
  · refine CopsWinFrom.stepReply ![5, 8] (by decide) ?_
    intro r' h1 h2
    fin_cases r'
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · refine CopsWinFrom.stepCapture ![1, 10] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![1, 11] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![12, 7] ?_ ?_ <;> decide
  · refine CopsWinFrom.stepReply ![5, 8] (by decide) ?_
    intro r' h1 h2
    fin_cases r'
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · refine CopsWinFrom.stepCapture ![1, 9] ?_ ?_ <;> decide
    · exact absurd h1 (by decide)
    · refine CopsWinFrom.stepCapture ![1, 11] ?_ ?_ <;> decide
    · refine CopsWinFrom.stepCapture ![12, 7] ?_ ?_ <;> decide

/-- CORRECTION (step 4): `robber_bound` as formalised is FALSE. At q = 3 the
    character-sum hypothesis holds for the Legendre symbol and
    `coverCounterGraph` satisfies the `IsERGraph` shadow, but two cops win on
    it (`copsWin_coverCounterGraph_two`), so `copNumber ≤ 2 < 3 = B'(3)`.
    The shadow's order/degree conditions do not control the cop number at
    all: a 2-cop win on a 13-vertex degree-3/4 graph already kills the
    claimed bound.
    Minimal honest restatement: the bound must be stated for the polarity
    graph ER(q) itself (u ~ v iff u·v = 0), not for the order/degree shadow
    `IsERGraph`; its proof needs the ER(q) construction (first missing
    framework) and the H_k strategy argument in the `CopsWin` framework of
    `TheoremQ`, with the corrected `coverNumber` (cops `≠ r`, see
    `hk_refuge_counterexample`). -/
theorem robber_bound_counterexample :
    ∃ (χ : ZMod 3 → ℤ),
      (∀ d : ZMod 3, d ≠ 0 → ∑ t : ZMod 3, χ (t ^ 2 + d) = -1) ∧
      ∃ (G : SimpleGraph (Fin 13)), IsERGraph G (Fintype.card (ZMod 3)) ∧
        ¬ (B' (Fintype.card (ZMod 3)) ≤ copNumber G) := by
  refine ⟨counterChar, counterChar_sum, coverCounterGraph, coverCounterGraph_isER, ?_⟩
  intro hle
  have hB : B' (Fintype.card (ZMod 3)) = 3 := by rw [ZMod.card]; decide
  have h2 : copNumber coverCounterGraph ≤ 2 := Nat.sInf_le copsWin_coverCounterGraph_two
  omega

-- REMOVED (step 4): the q = 7 / 11 / 13 corollaries (`robber_bound_seven`,
-- `robber_bound_eleven`, `robber_bound_thirteen`) were proved only via
-- `robber_bound`, which is FALSE as stated (see
-- `robber_bound_counterexample`), so they are deleted rather than left
-- unproved. Their true versions — the lower halves of c(ER(7)) = 5,
-- c(ER(11)) = 7, c(ER(13)) ∈ [7, 8] — must be stated for the polarity graph
-- ER(q) itself, not for the order/degree shadow, and proved from the
-- polarity-graph version of the robber bound once that framework exists.
-- (The `B'_seven` / `B'_eleven` / `B'_thirteen` value computations above are
-- unaffected; they are about `B'` alone.)

