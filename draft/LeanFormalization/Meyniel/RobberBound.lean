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

-- Thm A (cover/goodcover numbers at general q, odd q). The ψ-pairing is
-- completed as t ↦ −d/t with χ(d) = χ(Q(v)); the character sum
-- Σχ(t²+d) = −1 is hypothesis `hCharSum`. Stated consequences: every vertex
-- needs at least (q+1)/2 cops to cover its neighbourhood (attained at internal
-- vertices), and absolute vertices need exactly q.
theorem cover_numbers {F : Type} [Field F] [Fintype F] (χ : F → ℤ)
    (hCharSum : ∀ d : F, d ≠ 0 → ∑ t : F, χ (t ^ 2 + d) = -1)
    (hq : Fintype.card F % 2 = 1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F)) :
    (∀ v : V, (Fintype.card F + 1) / 2 ≤ coverNumber G v) ∧
    (∀ v : V, IsAbsolute G (Fintype.card F) v →
      coverNumber G v = Fintype.card F) := by
  -- TODO (step 2): the ψ-pairing t ↦ −d/t and the character sum Σχ(t²+d) = −1
  -- (hypothesis `hCharSum`), giving the E-count lemma and b(r) = cover(r)
  -- (Thm B1); the q mod 4 pattern in goodcover comes from the pairing.
  sorry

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
  -- TODO (step 2): from Thm A (`cover_numbers`) — the refuge survives below
  -- B′(q) by the cover-number table, and collapses at B′(q) to the absolute
  -- points (p-construction domination, resp. the nucleus cop for even q).
  sorry

-- Main robber bound: c(ER(q)) ≥ B′(q) for every prime power q (q = |F| for a
-- finite field F). The character sum Σχ(t²+d) = −1 is hypothesis `hCharSum`.
theorem robber_bound {F : Type} [Field F] [Fintype F] (χ : F → ℤ)
    (hCharSum : ∀ d : F, d ≠ 0 → ∑ t : F, χ (t ^ 2 + d) = -1)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F)) :
    B' (Fintype.card F) ≤ copNumber G := by
  -- TODO (step 2): assemble Thm A (`cover_numbers`) and Thm B3 (`hk_refuge`):
  -- for k < B′(q) the robber stays inside H_k forever, so k cops lose; hence
  -- no k < B′(q) is in `{k | CopsWin G k}` and `B′(q) ≤ sInf` of that set.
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
