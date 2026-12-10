import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import LeanFormalization.Meyniel.TheoremQ
import LeanFormalization.Meyniel.RobberBound

open Classical

/-
# Blocking numbers for ER(q) — Mathlib DRAFT (step 4, framework-building)

Source: `~/workspace/meyniel/analysis-meyniel-secant-ws2-robber-schema.md`
(WS2; BACKLOG.md §1C). This file is Worker B's deliverable for the ER(q)
polarity-graph framework project: the corrected cover/block numbers, the
character-sum identity behind Thm A, the proved lower half of Thm A, and
the true Thm A / H_k-refuge statements as honest open statements.

## Why this file exists: the old `coverNumber` is degenerate

`RobberBound.lean` proved `coverNumber_le_one`: the singleton `{v}` always
covers `N(v)`, so the old `coverNumber G v ≤ 1` for every `G` and `v`, and
both `cover_numbers` (Thm A) and `hk_refuge` (Thm B3) as formalised there
are FALSE (proved counterexamples in `RobberBound.lean`). The source's
blocking number avoids the degeneracy by requiring the cops to be `≠ r`:
`b(r)` = minimum cops (`≠ r`) whose closed neighbourhoods cover `N[r]`
(WS2 §0, conventions). This file formalises `b(r)` as `blockNumber`
(the open-neighbourhood form, which is what the ψ-pairing counts) and
`closedBlockNumber` (the closed-neighbourhood form), proves the generic
facts, proves the easy direction of Thm B1 (`blockNumber ≤
closedBlockNumber`), and proves by an explicit 4-vertex counterexample that
the reverse direction is FALSE in general — so Thm B1's `(≤)` direction
needs the matching structure of `N(r)` (the ψ-pairing), not just the
definitions.

## What is proved here

- `blockNumber_le_of`, `blockNumber_attained`, `blockNumber_eq_zero_iff`,
  `one_le_blockNumber_of_adj`, `blockNumber_le_degree`,
  `blockNumber_ge_of_indep` (an independent set in `N(v)` with the
  at-most-one-neighbour property forces that many cops),
  `blockNumber_eq_degree_of_edgeless` (Thm A at absolute vertices, once
  `N(v)` is shown edgeless).
- `closedBlockNumber_le_of`, `blockNumber_le_closedBlockNumber` (easy
  direction of Thm B1), `closedBlockNumber_le_of_subset` (the reverse
  direction under the extra hypothesis that the covering set lies in
  `N(v)`), and `closedBlockNumber_ne_blockNumber_counterexample` (the
  reverse direction fails in general: `blockNumber = 1` but
  `closedBlockNumber = 2` on an explicit 4-vertex graph).
- `charSum_sq_add`: the character-sum identity `∑ χ(t² + d) = -1`
  (WS2 §1.4, Lemma 2) for `p` an odd prime and `d ≠ 0`, PROVED here
  (fiber count `#{y : y² = a} = 1 + χ(a)` plus the `(u, v)`-substitution
  `u = y - t`, `v = y + t`, `uv = d`).
- `blockNumber_ge_of_matching`: the lower half of Thm A, proved for any
  graph satisfying the two ψ-pairing geometric inputs (matching structure
  of `N(v)` + two-lines-meet-in-one-point): `(q+1)/2 ≤ blockNumber G v`
  when `G.degree v = q + 1`. The character sum is NOT needed for this
  lower bound; it is needed only for the exact values.

## What stays open (documented in-file at each statement)

- `blockNumber_er_exact_open`: the exact Thm A values `(q+1)/2` / `(q+3)/2`
  at a non-absolute vertex. Obstruction: the matching decomposition
  (choosing one endpoint per ψ-orbit) plus deriving the absolute-point
  count `a(v) ∈ {0, 2}` from `charSum_sq_add` and the type criterion,
  both of which need the polarity coordinatization (Worker A).
- `hk_refuge_open`: the H_k refuge survives for exactly `k < B′(q)`
  (WS2 Thm B3). Obstruction: the START/STEP counting lemmas, the
  p-construction / EE-edge bad sets, and the game-framework induction
  linking the refuge to `¬ CopsWin G k`; the character-sum input is
  discharged in-file by `charSum_sq_add`.

The polarity graph itself (`PGPoint`, `erGraph`) is NOT defined here
(another worker owns it); every polarity-graph application below takes the
graph as a hypothesis.
-/

-- ============================================================================
-- §1. The blocking number `blockNumber` (the source's `b(r)`, open form)
-- ============================================================================

/-- The blocking number at `v`: the fewest cops `≠ v` whose (open)
    neighbourhoods cover `N(v)`. This is the source's `b(r)` in its
    open-neighbourhood form — the form the ψ-pairing counts (WS2 §1.1:
    `cover(v) = #edges + #isolates` of the induced subgraph on `N(v)`).
    The `s ≠ v` condition is what saves this from the degeneracy of the
    old `coverNumber` (whose singleton `{v}` always covers `N(v)`). -/
noncomputable def blockNumber {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ (∀ s ∈ S, s ≠ v) ∧
    ∀ w, G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w}

/-- Upper bound from an explicit covering set. -/
theorem blockNumber_le_of {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    {S : Finset V} (hS : ∀ s ∈ S, s ≠ v)
    (hcover : ∀ w, G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w) :
    blockNumber G v ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS, hcover⟩

/-- The defining set is nonempty (`N(v)` itself covers `N(v)`), so the
    infimum is attained. -/
theorem blockNumber_attained {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ S : Finset V, S.card = blockNumber G v ∧ (∀ s ∈ S, s ≠ v) ∧
      ∀ w, G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w := by
  have hne : ({k | ∃ S : Finset V, S.card = k ∧ (∀ s ∈ S, s ≠ v) ∧
      ∀ w, G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w} : Set ℕ).Nonempty := by
    refine ⟨(G.neighborFinset v).card, G.neighborFinset v, rfl, ?_, ?_⟩
    · intro s hs
      exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v s).mp hs)).symm
    · intro w hw
      exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hw, Or.inl rfl⟩
  have hmem := Nat.sInf_mem hne
  exact hmem

/-- `blockNumber G v = 0` iff `v` is isolated. -/
theorem blockNumber_eq_zero_iff {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    blockNumber G v = 0 ↔ ∀ w, ¬ G.Adj v w := by
  constructor
  · intro h0 w hw
    obtain ⟨S, hScard, -, hcover⟩ := blockNumber_attained G v
    rw [h0] at hScard
    have hS : S = ∅ := Finset.card_eq_zero.mp hScard
    obtain ⟨s, hsS, -⟩ := hcover w hw
    rw [hS] at hsS
    exact Finset.notMem_empty s hsS
  · intro hno
    have hle : blockNumber G v ≤ 0 := by
      have hS : ∀ s ∈ (∅ : Finset V), s ≠ v :=
        fun s hs => (Finset.notMem_empty s hs).elim
      have hcov : ∀ w, G.Adj v w → ∃ s ∈ (∅ : Finset V), s = w ∨ G.Adj s w := by
        intro w hw
        exact absurd hw (hno w)
      have h := blockNumber_le_of G v (S := (∅ : Finset V)) hS hcov
      rwa [Finset.card_empty] at h
    exact Nat.le_antisymm hle (Nat.zero_le _)

/-- If `v` has a neighbour, at least one cop is needed. -/
theorem one_le_blockNumber_of_adj {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (h : ∃ w, G.Adj v w) : 1 ≤ blockNumber G v := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [blockNumber_eq_zero_iff] at h0
  obtain ⟨w, hw⟩ := h
  exact h0 w hw

/-- The whole neighbourhood is a covering set, so `blockNumber ≤ degree`. -/
theorem blockNumber_le_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    blockNumber G v ≤ G.degree v := by
  have h := blockNumber_le_of G v (S := G.neighborFinset v)
    (by intro s hs
        exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v s).mp hs)).symm)
    (by intro w hw
        exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hw, Or.inl rfl⟩)
  rwa [SimpleGraph.card_neighborFinset_eq_degree] at h

/-- Lower bound from an independent set in `N(v)` with the at-most-one
    property: if `T ⊆ N(v)` is pairwise non-adjacent, and no single cop
    `s ≠ v` is adjacent to two distinct members of `T`, then `|T|` cops
    are needed. Proof: choose a covering cop for each `t ∈ T`; the choice
    is injective, since one cop cannot cover two distinct members of `T`
    (if it equals one of them, adjacency to the other contradicts
    independence; if it equals neither, the at-most-one property is
    contradicted). This is the engine for the exact Thm A values once the
    matching decomposition supplies such a `T` (one endpoint per ψ-orbit
    plus the isolates). -/
theorem blockNumber_ge_of_indep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {T : Finset V}
    (hT : ∀ t ∈ T, G.Adj v t)
    (hindep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ¬ G.Adj t₁ t₂)
    (hatmost : ∀ s, s ≠ v → ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      G.Adj s t₁ → ¬ G.Adj s t₂) :
    T.card ≤ blockNumber G v := by
  obtain ⟨S, hScard, hSne, hcover⟩ := blockNumber_attained G v
  rw [← hScard]
  have hex : ∀ t : V, ∃ s : V, (t ∈ T → s ∈ S ∧ (s = t ∨ G.Adj s t)) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨s, hsS, hs⟩ := hcover t (hT t ht)
      exact ⟨s, fun _ => ⟨hsS, hs⟩⟩
    · exact ⟨t, fun h => (ht h).elim⟩
  choose f hf using hex
  apply Finset.card_le_card_of_injOn f (fun t ht => (hf t ht).1)
  intro t₁ ht₁ t₂ ht₂ hEq
  by_contra hne
  obtain ⟨hs₁, hc₁⟩ := hf t₁ ht₁
  obtain ⟨hs₂, hc₂⟩ := hf t₂ ht₂
  rcases hc₁ with h₁ | h₁
  · rcases hc₂ with h₂ | h₂
    · rw [h₁, h₂] at hEq
      exact hne hEq
    · rw [← hEq, h₁] at h₂
      exact hindep t₁ ht₁ t₂ ht₂ hne h₂
  · rcases hc₂ with h₂ | h₂
    · rw [hEq, h₂] at h₁
      exact hindep t₁ ht₁ t₂ ht₂ hne (G.adj_symm h₁)
    · have hsne : f t₁ ≠ v := hSne (f t₁) hs₁
      rw [← hEq] at h₂
      exact hatmost (f t₁) hsne t₁ ht₁ t₂ ht₂ hne h₁ h₂

/-- Thm A at absolute vertices, conditionally: if `N(v)` is edgeless and
    outside cops meet `N(v)` in at most one vertex, then
    `blockNumber G v = G.degree v`. (In ER(q) the absolute vertices have
    degree `q` and edgeless neighbourhoods by WS2 §1.1, so this gives
    `b = q` on `A` once the polarity graph discharges the hypotheses.) -/
theorem blockNumber_eq_degree_of_edgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (hedge : ∀ w₁ ∈ G.neighborFinset v, ∀ w₂ ∈ G.neighborFinset v, w₁ ≠ w₂ →
      ¬ G.Adj w₁ w₂)
    (hout : ∀ s, s ≠ v → s ∉ G.neighborFinset v →
      (G.neighborFinset v ∩ G.neighborFinset s).card ≤ 1) :
    blockNumber G v = G.degree v := by
  apply le_antisymm (blockNumber_le_degree G v)
  have hT : (G.neighborFinset v).card ≤ blockNumber G v := by
    apply blockNumber_ge_of_indep G v (T := G.neighborFinset v)
    · intro t ht
      exact (SimpleGraph.mem_neighborFinset G v t).mp ht
    · intro t₁ ht₁ t₂ ht₂ hne
      exact hedge t₁ ht₁ t₂ ht₂ hne
    · intro s hsne t₁ ht₁ t₂ ht₂ hne h₁ h₂
      by_cases hsN : s ∈ G.neighborFinset v
      · exact hedge s hsN t₁ ht₁ (G.ne_of_adj h₁) h₁
      · have hmem1 : t₁ ∈ G.neighborFinset v ∩ G.neighborFinset s :=
          Finset.mem_inter.mpr ⟨ht₁, (SimpleGraph.mem_neighborFinset G s t₁).mpr h₁⟩
        have hmem2 : t₂ ∈ G.neighborFinset v ∩ G.neighborFinset s :=
          Finset.mem_inter.mpr ⟨ht₂, (SimpleGraph.mem_neighborFinset G s t₂).mpr h₂⟩
        have hcard := hout s hsne hsN
        have hle := Finset.card_le_one.mp hcard t₁ hmem1 t₂ hmem2
        exact hne hle
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hT
  exact hT

-- ============================================================================
-- §2. The closed-neighbourhood version `closedBlockNumber` (Thm B1)
-- ============================================================================

/-- The closed blocking number at `v`: the fewest cops `≠ v` whose *closed*
    neighbourhoods cover `N[v] = {v} ∪ N(v)`. This is the source's `b(r)`
    as literally stated in WS2 §0 ("minimum cops (≠ r) whose closed
    neighbourhoods cover N[r]"). Note the extra requirement over
    `blockNumber`: covering `v` itself needs a cop adjacent to `v`, since
    no cop equals `v`. If `N(v)` is empty the defining set is empty and
    `closedBlockNumber G v = sInf ∅ = 0`. -/
noncomputable def closedBlockNumber {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ (∀ s ∈ S, s ≠ v) ∧
    ∀ w, w = v ∨ G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w}

/-- Upper bound from an explicit closed-covering set. -/
theorem closedBlockNumber_le_of {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    {S : Finset V} (hS : ∀ s ∈ S, s ≠ v)
    (hcover : ∀ w, w = v ∨ G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w) :
    closedBlockNumber G v ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS, hcover⟩

/-- The defining set is nonempty when `v` has a neighbour (`N(v)` itself
    closed-covers `N[v]`), so the infimum is attained. -/
theorem closedBlockNumber_attained {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hne : (G.neighborFinset v).Nonempty) :
    ∃ S : Finset V, S.card = closedBlockNumber G v ∧ (∀ s ∈ S, s ≠ v) ∧
      ∀ w, w = v ∨ G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w := by
  have hne' : ({k | ∃ S : Finset V, S.card = k ∧ (∀ s ∈ S, s ≠ v) ∧
      ∀ w, w = v ∨ G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w} : Set ℕ).Nonempty := by
    refine ⟨(G.neighborFinset v).card, G.neighborFinset v, rfl, ?_, ?_⟩
    · intro s hs
      exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v s).mp hs)).symm
    · intro w hw
      rcases hw with hweq | hvw
      · obtain ⟨s, hs⟩ := hne
        refine ⟨s, hs, Or.inr ?_⟩
        rw [hweq]
        exact G.adj_symm ((SimpleGraph.mem_neighborFinset G v s).mp hs)
      · exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw, Or.inl rfl⟩
  have hmem := Nat.sInf_mem hne'
  exact hmem

/-- Easy direction of Thm B1 (WS2 §2, `(≥)`): every closed cover of `N[v]`
    is a cover of `N(v)`, so `blockNumber ≤ closedBlockNumber`. -/
theorem blockNumber_le_closedBlockNumber {V : Type} [Fintype V] (G : SimpleGraph V)
    (v : V) : blockNumber G v ≤ closedBlockNumber G v := by
  by_cases hne : (G.neighborFinset v).Nonempty
  · obtain ⟨S, hScard, hSne, hScov⟩ := closedBlockNumber_attained G v hne
    rw [← hScard]
    apply blockNumber_le_of G v hSne
    intro w hw
    exact hScov w (Or.inr hw)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdeg : ∀ w, ¬ G.Adj v w := by
      intro w hw
      have hmem : w ∈ G.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset G v w).mpr hw
      rw [hne] at hmem
      exact Finset.notMem_empty w hmem
    have h0 : blockNumber G v = 0 := by
      have hle : blockNumber G v ≤ 0 := by
        have hS : ∀ s ∈ (∅ : Finset V), s ≠ v :=
          fun s hs => (Finset.notMem_empty s hs).elim
        have hcov : ∀ w, G.Adj v w → ∃ s ∈ (∅ : Finset V), s = w ∨ G.Adj s w := by
          intro w hw
          exact absurd hw (hdeg w)
        have h := blockNumber_le_of G v (S := (∅ : Finset V)) hS hcov
        rwa [Finset.card_empty] at h
      exact Nat.le_antisymm hle (Nat.zero_le _)
    rw [h0]
    exact Nat.zero_le _

/-- Conditional reverse direction of Thm B1: if a covering set of `N(v)`
    lies entirely inside `N(v)` (every cop adjacent to `v`), then it also
    closed-covers `N[v]`, since each cop covers `v` itself. The source's
    proof of Thm B1 `(≤)` produces exactly such a set — the canonical
    shadow cover, one cop per edge-endpoint plus one per isolate — but
    constructing it needs the matching structure of `N(v)` (the ψ-pairing),
    which is why the unconditional reverse direction is false in general
    (see `closedBlockNumber_ne_blockNumber_counterexample` below). -/
theorem closedBlockNumber_le_of_subset {V : Type} [Fintype V] (G : SimpleGraph V)
    (v : V) {S : Finset V} (hS : ∀ s ∈ S, s ≠ v) (hsub : ∀ s ∈ S, G.Adj v s)
    (hne : S.Nonempty)
    (hcover : ∀ w, G.Adj v w → ∃ s ∈ S, s = w ∨ G.Adj s w) :
    closedBlockNumber G v ≤ S.card := by
  apply closedBlockNumber_le_of G v hS
  intro w hw
  rcases hw with rfl | hvw
  · obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, Or.inr (G.adj_symm (hsub s hs))⟩
  · exact hcover w hvw

-- ============================================================================
-- §2b. The reverse direction of Thm B1 is FALSE in general
-- ============================================================================

/-- Edge list of the counterexample graph (both orientations listed):
    `0` adjacent to `1, 2`; `3` adjacent to `1, 2`; no edge `0-3`, no edge
    `1-2`. So `N(0) = {1, 2}` and the single cop `3` covers all of `N(0)`,
    but no single cop covers `N[0] = {0, 1, 2}`: a cop covering `0` must be
    `1` or `2`, and neither of those covers the other neighbour. -/
def blockCounterEdges : List (Fin 4 × Fin 4) :=
  [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (3, 1), (2, 3), (3, 2)]

/-- The counterexample graph: a 4-vertex graph with `blockNumber = 1` but
    `closedBlockNumber = 2` at vertex `0`. -/
def blockCounterGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun a b => (a, b) ∈ blockCounterEdges)

/-- Decidability of adjacency in the counterexample graph. -/
instance : DecidableRel blockCounterGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ blockCounterEdges ∨ (b, a) ∈ blockCounterEdges)))

/-- Adjacency in the counterexample graph, unfolded. -/
lemma blockCounter_adj (a b : Fin 4) :
    blockCounterGraph.Adj a b ↔
      a ≠ b ∧ ((a, b) ∈ blockCounterEdges ∨ (b, a) ∈ blockCounterEdges) :=
  SimpleGraph.fromRel_adj _ a b

/-- `blockNumber = 1` at vertex `0`: the single cop `3` covers `N(0)`. -/
theorem blockNumber_blockCounter : blockNumber blockCounterGraph 0 = 1 := by
  apply le_antisymm
  · have hle := blockNumber_le_of blockCounterGraph 0 (S := {3})
      (by intro s hs
          simp only [Finset.mem_singleton] at hs
          rw [hs]
          decide)
      (by intro w hw
          fin_cases w
          · exact absurd hw (by decide)
          · exact ⟨3, Finset.mem_singleton_self 3, Or.inr (by decide)⟩
          · exact ⟨3, Finset.mem_singleton_self 3, Or.inr (by decide)⟩
          · exact absurd hw (by decide))
    have hcard : (({3} : Finset (Fin 4)).card) = 1 := Finset.card_singleton 3
    rwa [hcard] at hle
  · apply one_le_blockNumber_of_adj
    exact ⟨1, by decide⟩

/-- `closedBlockNumber = 2` at vertex `0`: `{1, 2}` closed-covers `N[0]`,
    but no single cop does (a case check on the attaining set). -/
theorem closedBlockNumber_blockCounter : closedBlockNumber blockCounterGraph 0 = 2 := by
  apply le_antisymm
  · have hle := closedBlockNumber_le_of blockCounterGraph 0 (S := ({1, 2} : Finset (Fin 4)))
      (by intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> decide)
      (by intro w hw
          fin_cases w
          · exact ⟨1, by decide, Or.inr (by decide)⟩
          · exact ⟨1, by decide, Or.inl rfl⟩
          · exact ⟨2, by decide, Or.inl rfl⟩
          · exact absurd hw (by decide))
    have hcard : (({1, 2} : Finset (Fin 4)).card) = 2 := by decide
    rwa [hcard] at hle
  · by_contra hlt
    have hlt2 : closedBlockNumber blockCounterGraph 0 < 2 := not_le.mp hlt
    have h01 : blockCounterGraph.Adj 0 1 := by decide
    obtain ⟨S, hScard, hSne, hScov⟩ := closedBlockNumber_attained blockCounterGraph 0
      (by
        refine ⟨1, ?_⟩
        rw [← Finset.mem_coe, SimpleGraph.coe_neighborFinset]
        exact h01)
    have hcard : S.card ≤ 1 := by
      rw [hScard]
      exact Nat.lt_succ_iff.mp hlt2
    obtain ⟨s, hsS, hs⟩ := hScov 0 (Or.inl rfl)
    have hsne : s ≠ 0 := hSne s hsS
    have hadj : blockCounterGraph.Adj s 0 := by
      rcases hs with h | h
      · exact absurd h hsne
      · exact h
    fin_cases s
    · exact absurd hadj (by decide)
    · obtain ⟨s', hs'S, hs'⟩ := hScov 2 (Or.inr (by decide))
      have hs'eq : s' = 1 :=
        ((Finset.card_le_one.mp hcard) 1 hsS s' hs'S).symm
      rcases hs' with h | h
      · exact absurd (hs'eq.symm.trans h) (by decide)
      · rw [hs'eq] at h
        exact absurd h (by decide)
    · obtain ⟨s', hs'S, hs'⟩ := hScov 1 (Or.inr (by decide))
      have hs'eq : s' = 2 :=
        ((Finset.card_le_one.mp hcard) 2 hsS s' hs'S).symm
      rcases hs' with h | h
      · exact absurd (hs'eq.symm.trans h) (by decide)
      · rw [hs'eq] at h
        exact absurd h (by decide)
    · exact absurd hadj (by decide)

/-- The reverse direction of Thm B1 (`closedBlockNumber ≤ blockNumber`) is
    FALSE for general graphs: on `blockCounterGraph` at vertex `0`,
    `closedBlockNumber = 2 > 1 = blockNumber`. The source's proof of
    `b(r) = cover(r)` therefore genuinely needs the matching structure of
    `N(r)` (the ψ-pairing): the canonical shadow cover it builds lies
    inside `N(r)`, so `closedBlockNumber_le_of_subset` applies to it, but
    an arbitrary block-cover need not. -/
theorem closedBlockNumber_ne_blockNumber_counterexample :
    ¬ (∀ {V : Type} [Fintype V] (G : SimpleGraph V) (v : V),
      closedBlockNumber G v ≤ blockNumber G v) := by
  intro h
  have h1 := h blockCounterGraph 0
  rw [closedBlockNumber_blockCounter, blockNumber_blockCounter] at h1
  omega

-- ============================================================================
-- §3. The lower half of Thm A (proved)
-- ============================================================================

/-- The vertices of `N(v)` covered by a single cop `s`: `s` itself (if it
    lies in `N(v)`) and its neighbours inside `N(v)`. -/
noncomputable def coveredBy {V : Type} [Fintype V] (G : SimpleGraph V) (v s : V) :
    Finset V :=
  (G.neighborFinset v).filter (fun w => s = w ∨ G.Adj s w)

theorem mem_coveredBy {V : Type} [Fintype V] (G : SimpleGraph V) (v s w : V) :
    w ∈ coveredBy G v s ↔ G.Adj v w ∧ (s = w ∨ G.Adj s w) := by
  simp [coveredBy, SimpleGraph.mem_neighborFinset]

/-- A cop inside `N(v)` covers at most two vertices of `N(v)` (itself and
    its unique partner), under the matching hypothesis. -/
theorem coveredBy_card_le_two_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v s : V)
    (hmatch : (G.neighborFinset v ∩ G.neighborFinset s).card ≤ 1) :
    (coveredBy G v s).card ≤ 2 := by
  have hsub : coveredBy G v s ⊆ insert s (G.neighborFinset v ∩ G.neighborFinset s) := by
    intro w hw
    rw [mem_coveredBy] at hw
    obtain ⟨hwN, hwcov⟩ := hw
    rcases hwcov with h | h
    · exact Finset.mem_insert.mpr (Or.inl h.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hwN,
          (SimpleGraph.mem_neighborFinset G s w).mpr h⟩))
  calc (coveredBy G v s).card
      ≤ (insert s (G.neighborFinset v ∩ G.neighborFinset s)).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := by
        have h1 := Finset.card_insert_le s (G.neighborFinset v ∩ G.neighborFinset s)
        omega

/-- A cop outside `N(v)` covers at most one vertex of `N(v)`, under the
    two-lines-meet-in-one-point hypothesis. -/
theorem coveredBy_card_le_one_of_not_mem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v s : V) (hs : s ∉ G.neighborFinset v)
    (hout : (G.neighborFinset v ∩ G.neighborFinset s).card ≤ 1) :
    (coveredBy G v s).card ≤ 1 := by
  have hsub : coveredBy G v s ⊆ G.neighborFinset v ∩ G.neighborFinset s := by
    intro w hw
    rw [mem_coveredBy] at hw
    obtain ⟨hwN, hwcov⟩ := hw
    have hwne : w ≠ s := by
      intro hEq
      rw [hEq] at hwN
      exact hs ((SimpleGraph.mem_neighborFinset G v s).mpr hwN)
    rcases hwcov with h | h
    · exact (hwne h.symm).elim
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hwN,
        (SimpleGraph.mem_neighborFinset G s w).mpr h⟩
  exact le_trans (Finset.card_le_card hsub) hout

/-- The lower half of Thm A (WS2 §1), proved for any graph satisfying the
    two ψ-pairing geometric inputs: if `v` has degree `q + 1`, every
    neighbour of `v` has at most one neighbour inside `N(v)` (the induced
    subgraph on `N(v)` is a matching plus isolates, WS2 §1.1), and every
    vertex outside `{v} ∪ N(v)` is adjacent to at most one vertex of `N(v)`
    (two distinct lines meet in one point), then `(q+1)/2 ≤ blockNumber G v`.
    Proof: count. Each cop covers at most 2 vertices of `N(v)` (at most 1
    if it lies outside `N(v)`), and the cops must cover all `q + 1`
    vertices of `N(v)`, so `q + 1 ≤ 2 · blockNumber G v`.
    Note the character sum is NOT needed for this lower bound — it is
    needed only for the exact values (`a(v) ∈ {0, 2}`), which stay open
    below (`blockNumber_er_exact_open`). -/
theorem blockNumber_ge_of_matching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (q : ℕ)
    (hdeg : G.degree v = q + 1)
    (hmatch : ∀ w ∈ G.neighborFinset v,
      (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 1)
    (hout : ∀ s, s ≠ v → s ∉ G.neighborFinset v →
      (G.neighborFinset v ∩ G.neighborFinset s).card ≤ 1) :
    (q + 1) / 2 ≤ blockNumber G v := by
  obtain ⟨S, hScard, hSne, hcover⟩ := blockNumber_attained G v
  have hsub : G.neighborFinset v ⊆ S.biUnion (coveredBy G v) := by
    intro w hw
    have hwN : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    obtain ⟨s, hsS, hs⟩ := hcover w hwN
    exact Finset.mem_biUnion.mpr ⟨s, hsS, (mem_coveredBy G v s w).mpr ⟨hwN, hs⟩⟩
  have hcard1 : (G.neighborFinset v).card ≤ ∑ s ∈ S, (coveredBy G v s).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hCbound : ∀ s ∈ S, (coveredBy G v s).card ≤ 2 := by
    intro s hsS
    by_cases hsN : s ∈ G.neighborFinset v
    · exact coveredBy_card_le_two_of_mem G v s (hmatch s hsN)
    · exact le_trans
        (coveredBy_card_le_one_of_not_mem G v s hsN (hout s (hSne s hsS) hsN))
        (by omega)
  have hsum : ∑ s ∈ S, (coveredBy G v s).card ≤ 2 * S.card := by
    calc ∑ s ∈ S, (coveredBy G v s).card ≤ ∑ _s ∈ S, 2 :=
          Finset.sum_le_sum (fun s hs => hCbound s hs)
      _ = 2 * S.card := by simp [Finset.sum_const, Nat.mul_comm]
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg] at hcard1
  rw [hScard] at hsum
  have hle : q + 1 ≤ 2 * blockNumber G v := le_trans hcard1 hsum
  exact Nat.div_le_of_le_mul hle

-- ============================================================================
-- §4. The character-sum identity (WS2 §1.4, Lemma 2) — PROVED
-- ============================================================================

/-- The `(u, v)`-substitution for the character-sum count (WS2 §1.4,
    Lemma 2): pairs `(t, y)` with `y^2 = t^2 + d` correspond to nonzero
    `u = y - t`, with `v = d / u = y + t`. Needs `2 ≠ 0` (odd
    characteristic) for the halving in the inverse. -/
def charSumPairEquiv (p : ℕ) [Fact p.Prime] (d : ZMod p) (hd : d ≠ 0)
    (h2 : (2 : ZMod p) ≠ 0) :
    {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 2 + d} ≃ {u : ZMod p // u ≠ 0} where
  toFun q := ⟨q.1.2 - q.1.1, by
    have hq := q.2
    intro hsub
    have hy : q.1.2 = q.1.1 := sub_eq_zero.mp hsub
    rw [hy] at hq
    exact hd (by linear_combination hq.symm)⟩
  invFun u := ⟨((d / u.1 - u.1) / 2, (d / u.1 + u.1) / 2), by
    have hyt : (d / u.1 + u.1) / 2 - (d / u.1 - u.1) / 2 = u.1 := by
      have key : ∀ v : ZMod p, (v + u.1) / 2 - (v - u.1) / 2 = u.1 := by
        intro v
        rw [div_sub_div_same]
        have hsub : v + u.1 - (v - u.1) = 2 * u.1 := by ring
        rw [hsub]
        exact mul_div_cancel_left₀ u.1 h2
      exact key (d / u.1)
    have hys : (d / u.1 + u.1) / 2 + (d / u.1 - u.1) / 2 = d / u.1 := by
      have key : ∀ v : ZMod p, (v + u.1) / 2 + (v - u.1) / 2 = v := by
        intro v
        rw [← add_div]
        have hadd : v + u.1 + (v - u.1) = 2 * v := by ring
        rw [hadd]
        exact mul_div_cancel_left₀ v h2
      exact key (d / u.1)
    have hsq : ((d / u.1 + u.1) / 2) ^ 2 - ((d / u.1 - u.1) / 2) ^ 2 = d := by
      have hfac : ((d / u.1 + u.1) / 2) ^ 2 - ((d / u.1 - u.1) / 2) ^ 2
          = ((d / u.1 + u.1) / 2 - (d / u.1 - u.1) / 2)
            * ((d / u.1 + u.1) / 2 + (d / u.1 - u.1) / 2) := by ring
      rw [hfac, hyt, hys]
      exact mul_div_cancel₀ d u.2
    have h : ((d / u.1 + u.1) / 2) ^ 2 = ((d / u.1 - u.1) / 2) ^ 2 + d := by
      linear_combination hsq
    exact h⟩
  left_inv q := by
    obtain ⟨⟨t, y⟩, hq⟩ := q
    have hu : y - t ≠ 0 := by
      intro hsub
      have hyt : y = t := sub_eq_zero.mp hsub
      rw [hyt] at hq
      exact hd (by linear_combination hq.symm)
    have hdiv : d / (y - t) = y + t := by
      rw [div_eq_iff hu]
      have hfac : (y + t) * (y - t) = y ^ 2 - t ^ 2 := by ring
      rw [hfac, hq]
      ring
    apply Subtype.ext
    apply Prod.ext
    · show (d / (y - t) - (y - t)) / 2 = t
      rw [hdiv]
      have hsub : (y + t) - (y - t) = 2 * t := by ring
      rw [hsub]
      exact mul_div_cancel_left₀ t h2
    · show (d / (y - t) + (y - t)) / 2 = y
      rw [hdiv]
      have hadd : (y + t) + (y - t) = 2 * y := by ring
      rw [hadd]
      exact mul_div_cancel_left₀ y h2
  right_inv u := by
    apply Subtype.ext
    show (d / u.1 + u.1) / 2 - (d / u.1 - u.1) / 2 = u.1
    have key : ∀ v : ZMod p, (v + u.1) / 2 - (v - u.1) / 2 = u.1 := by
      intro v
      rw [div_sub_div_same]
      have hsub : v + u.1 - (v - u.1) = 2 * u.1 := by ring
      rw [hsub]
      exact mul_div_cancel_left₀ u.1 h2
    exact key (d / u.1)

/-- WS2 §1.4, Lemma 2: the character-sum identity `∑ χ(t^2 + d) = -1` for
    `d ≠ 0` over `ZMod p`, `p` an odd prime. (False at `p = 2`: there the
    sum is `1`, since `χ(1) + χ(0) = 1`; the counting proof uses division
    by 2.) Proof: count `N = #{(t, y) : y^2 = t^2 + d}` two ways. By the
    fiber count `#{y : y^2 = a} = 1 + χ(a)` (Mathlib
    `quadraticChar_card_sqrts`), `N = q + ∑ χ(t^2 + d)`; by the
    `(u, v)`-substitution, `N = q - 1`. -/
theorem charSum_sq_add (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ZMod p)
    (hd : d ≠ 0) :
    ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 2 + d) = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p 2]
      intro hdiv
      rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
      · exact (Fact.out : p.Prime).ne_one h
      · exact hp2 h
    exact_mod_cast h
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  -- Fiber count: `#{y : y^2 = a} = 1 + χ(a)` as an integer identity.
  have hfiber : ∀ a : ZMod p, ((Finset.univ.filter (fun y => y ^ 2 = a)).card : ℤ)
      = quadraticChar (ZMod p) a + 1 := by
    intro a
    have h := quadraticChar_card_sqrts hchar a
    rw [← h]
    congr 1
    rw [Set.toFinset_ofPred]
  -- The pair count, as a finset of pairs.
  set S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun q => q.2 ^ 2 = q.1 ^ 2 + d) with hSdef
  -- The same count, as a sigma finset (so `Finset.card_sigma` applies;
  -- `Prod` and `Sigma` are different structures, so the sigma finset cannot
  -- be ascribed the product type directly).
  set S' : Finset (Σ _ : ZMod p, ZMod p) :=
    Finset.univ.sigma (fun t => Finset.univ.filter (fun y => y ^ 2 = t ^ 2 + d))
    with hS'def
  have hSeq : S = S'.map (Equiv.sigmaEquivProd (ZMod p) (ZMod p)).toEmbedding := by
    ext ⟨t, y⟩
    simp [hSdef, hS'def, Finset.mem_sigma]
  have hScard : S.card
      = ∑ t : ZMod p, (Finset.univ.filter (fun y => y ^ 2 = t ^ 2 + d)).card := by
    rw [hSeq, Finset.card_map, hS'def, Finset.card_sigma]
  have hSval : S.card = p - 1 := by
    have hcard1 : Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 2 + d}
        = S.card := by
      have h := Fintype.card_ofFinset
        (p := {q : ZMod p × ZMod p | q.2 ^ 2 = q.1 ^ 2 + d}) S
        (by intro ⟨t, y⟩; simp [hSdef])
      exact h
    have hcard2 : Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 2 + d}
        = Fintype.card {u : ZMod p // u ≠ 0} :=
      Fintype.card_congr (charSumPairEquiv p d hd h2)
    have hcard3 : Fintype.card {u : ZMod p // u ≠ 0} = p - 1 := by
      have h := Fintype.card_subtype_compl (fun u : ZMod p => u = 0)
      have h1 : Fintype.card {x : ZMod p // x = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
      rw [ZMod.card, h1] at h
      exact h
    rw [← hcard1, hcard2, hcard3]
  -- Assemble: `∑ (χ + 1) = N = p - 1` and `∑ (χ + 1) = ∑ χ + p`.
  have hsum_int : (∑ t : ZMod p, (quadraticChar (ZMod p) (t ^ 2 + d) + 1))
      = ((S.card : ℕ) : ℤ) := by
    rw [hScard, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => (hfiber (t ^ 2 + d)).symm)
  have hsum2 : (∑ t : ZMod p, (quadraticChar (ZMod p) (t ^ 2 + d) + 1))
      = (∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 2 + d)) + (p : ℤ) := by
    rw [Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [hSval] at hsum_int
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [Nat.cast_sub hp1, Nat.cast_one] at hsum_int
  rw [hsum2] at hsum_int
  linarith

-- ============================================================================
-- §5. The exact Thm A values and the H_k refuge — OPEN statements
-- ============================================================================

/-- `w` is isolated in the induced subgraph on `N(v)`: it has no neighbour
    inside `N(v)`. In the polarity graph, the isolates of `N(v)` are the
    absolute points of `N(v)` (WS2 §1.1): `cover(v) = (|N(v)| + a(v)) / 2`,
    where `a(v)` is the number of such isolates. -/
def isolatedInNeighborhood {V : Type} [Fintype V] (G : SimpleGraph V) (v w : V) :
    Prop :=
  ∀ x ∈ G.neighborFinset v, ¬ G.Adj w x

/-- The blocking number relative to a set `Good` of good vertices: the
    minimum number of cops (all `≠ v`) whose closed neighbourhoods cover
    `N(v) ∩ Good`. This is the quantity the refuge analysis actually
    counts: cops on good vertices are what the robber needs to avoid
    (WS2 §2, START/STEP). -/
noncomputable def goodBlockNumber {V : Type} [Fintype V] (G : SimpleGraph V)
    (v : V) (Good : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ (∀ s ∈ S, s ≠ v) ∧
    ∀ w, G.Adj v w → w ∈ Good → ∃ s ∈ S, s = w ∨ G.Adj s w}

/-- Upper bound for the relative blocking number from an explicit covering
    set, as for `blockNumber_le_of`. -/
theorem goodBlockNumber_le_of {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (Good : Finset V) {S : Finset V} (hS : ∀ s ∈ S, s ≠ v)
    (hcover : ∀ w, G.Adj v w → w ∈ Good → ∃ s ∈ S, s = w ∨ G.Adj s w) :
    goodBlockNumber G v Good ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS, hcover⟩

/-- The good vertices of the polarity graph, read off from the blocking
    numbers: absolute vertices (`b = q`) and external vertices
    (`b = (q+3)/2`). In the source's language, `Good = A ∪ E` (WS2 §0):
    `|Good| = (q+1)(q+2)/2`, and the largest closed neighbourhood meets
    `Good` in `q + 1` vertices (attained at an absolute vertex). -/
noncomputable def polarityGood {V : Type} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) : Finset V :=
  Finset.univ.filter (fun v => blockNumber G v = q ∨ blockNumber G v = (q + 3) / 2)

/-- Thm A, exact form (WS2 §1) — OPEN. For a non-absolute vertex of the
    polarity graph (`deg v = q + 1`), the blocking number is exactly
    `(q+1)/2` or `(q+3)/2`, decided by the number `a(v)` of isolates of
    `N(v)`: `blockNumber G v = (q + 1 + a(v)) / 2`. The lower bound
    `(q+1)/2` is already proved (`blockNumber_ge_of_matching`); the
    absolute case `b = q` is already proved
    (`blockNumber_eq_degree_of_edgeless`, given that `N(v)` is edgeless
    and the two-lines-meet-in-one-point input holds). What is open here
    is the matching decomposition: pairing the non-isolated vertices of
    `N(v)` via the ψ-pairing `t ↦ -d/t` (one endpoint per ψ-orbit, for
    BOTH the lower bound, by the T-lemma, and the canonical-cover upper
    bound), plus the input `hAbs` that `a(v) ∈ {0, 2}`. The `a(v)` count
    itself follows from `charSum_sq_add` (proved above in §4) together
    with the type criterion (a vertex is external iff `χ(-Q(w)) = 1`,
    WS2 §1.4) and the polarity coordinatization (Worker A) — none of
    which is in Lean yet, hence the hypothesis `hAbs` here. -/
theorem blockNumber_er_exact_open {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) [Fact q.Prime] (hq2 : 2 < q) (v : V)
    (hdeg : G.degree v = q + 1)
    (hmatch : ∀ w ∈ G.neighborFinset v,
      (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 1)
    (hout : ∀ s, s ≠ v → s ∉ G.neighborFinset v →
      (G.neighborFinset v ∩ G.neighborFinset s).card ≤ 1)
    (hAbs : ((G.neighborFinset v).filter (isolatedInNeighborhood G v)).card = 0 ∨
      ((G.neighborFinset v).filter (isolatedInNeighborhood G v)).card = 2) :
    blockNumber G v = (q + 1) / 2 ∨ blockNumber G v = (q + 3) / 2 := by
  -- OPEN. Obstruction (see the doc comment above): the ψ-pairing
  -- matching decomposition of N(v) and the derivation of `hAbs` from
  -- `charSum_sq_add` + the type criterion + the polarity
  -- coordinatization (Worker A) are not formalised.
  sorry

/-- The H_k refuge set: vertices whose blocking number exceeds `k`
    (WS2 §2). -/
noncomputable def refugeSet {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k < blockNumber G v)

/-- START (WS2 §2): from a position where the cops do not cover the
    refuge, the robber can enter it — i.e. every cop set `C` of size `k`
    leaves some refuge vertex uncovered: either already caught
    (`r ∈ C`) or some `w ∈ N[r]` adjacent to no cop. (The `r ∈ C`
    disjunct is the corrected form: without it the statement is FALSE,
    since a cop on `r` makes every `w ∈ N[r]` adjacent to it.) -/
def refugeStart {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : Finset V, C.card = k →
    ∃ r ∈ refugeSet G k, r ∈ C ∨
      ∃ w, (w = r ∨ G.Adj r w) ∧ ∀ c ∈ C, c ≠ w ∧ ¬ G.Adj c w

/-- STEP (WS2 §2): the refuge is closed under one robber move — from a
    refuge vertex `r` uncovered by `C`, there is a move to a refuge
    vertex still uncovered by `C`. -/
def refugeStep {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : Finset V, C.card = k →
    ∀ r ∈ refugeSet G k, (r ∈ C ∨
      ∃ w, (w = r ∨ G.Adj r w) ∧ ∀ c ∈ C, c ≠ w ∧ ¬ G.Adj c w) →
    ∃ r' ∈ refugeSet G k, (r' = r ∨ G.Adj r r') ∧
      (r' ∈ C ∨
        ∃ w, (w = r' ∨ G.Adj r' w) ∧ ∀ c ∈ C, c ≠ w ∧ ¬ G.Adj c w)

/-- Thm B3 / the H_k refuge theorem (WS2 §2) — OPEN. The refuge
    `H_k = {r : b(r) > k}` survives for exactly `k < B'(q)` and collapses
    for `k ≥ B'(q)`, where `B'` is `RobberBound.B'`. The hypotheses are
    the counting inputs of the source's proof: the order/degree of the
    polarity graph, the Thm A table (absolute `b = q`, external
    `b = (q+3)/2`, internal `b = (q+1)/2`, and the even-q variants),
    the size of `Good` and the bound on how much of `Good` one closed
    neighbourhood can meet, the independence of the absolute vertices and
    their domination by `(q+3)/2` cops, and the EE-edge bad sets
    (`(q+7)/4` cops at E vertices, `q ≡ 1 mod 4`).
    What is open: (i) the START/STEP counting lemmas (the p-construction
    dominating `A` with `(q+3)/2` cops; the EE-edge bad sets); (ii) the
    even-q case, whose nucleus replaces the absolute structure and is a
    separate open item; (iii) the game-framework induction linking
    `refugeStart ∧ refugeStep` to `¬ CopsWin G k` (and its converse for
    the collapse direction) — that induction is not formalised, so the
    statement is about the refuge predicates, not `CopsWin`, directly.
    The character-sum input is discharged in-file: `charSum_sq_add`
    (§4) is proved, and it feeds the Thm A table through
    `blockNumber_er_exact_open` above. -/
theorem hk_refuge_open {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) [Fact q.Prime] (hq2 : 2 < q)
    (hOrder : Fintype.card V = q ^ 2 + q + 1)
    (hDeg : ∀ v : V, G.degree v = q ∨ G.degree v = q + 1)
    (hTable : ∀ v : V, blockNumber G v = q ∨ blockNumber G v = (q + 3) / 2 ∨
      blockNumber G v = (q + 1) / 2)
    (hGoodCard : (polarityGood G q).card = (q + 1) * (q + 2) / 2)
    (hGoodNbh : ∀ v : V,
      ((insert v (G.neighborFinset v)).filter (· ∈ polarityGood G q)).card ≤ q + 1)
    (hAbsIndep : ∀ u v : V, blockNumber G u = q → blockNumber G v = q →
      u ≠ v → ¬ G.Adj u v)
    (hAbsDom : ∀ v : V, blockNumber G v = q →
      goodBlockNumber G v (polarityGood G q) ≤ (q + 3) / 2)
    (hEEBad : q % 4 = 1 → ∀ v : V, blockNumber G v = (q + 3) / 2 →
      goodBlockNumber G v (polarityGood G q) ≤ (q + 7) / 4) :
    (∀ k, k < B' q → refugeStart G k ∧ refugeStep G k) ∧
      (∀ k, B' q ≤ k → ¬ (refugeStart G k ∧ refugeStep G k)) := by
  -- OPEN. Obstruction (see the doc comment above): the START/STEP
  -- counting lemmas (p-construction, EE-edge bad sets), the even-q
  -- nucleus, and the game-framework induction linking the refuge
  -- predicates to `CopsWin` are not formalised.
  sorry
