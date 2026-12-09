import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import LeanFormalization.Meyniel.TheoremQ
import LeanFormalization.Meyniel.RobberBound

open Classical

/-
# Domination γ(ER(q)) = q — Mathlib DRAFT (step 1)

Source: `~/workspace/meyniel/analysis-meyniel-polarity.md` §2.3 (WS1 theory;
BACKLOG.md §1C, rank 70).

Theorem (as stated in the source). For every prime power q, γ(ER(q)) = q:
lower bound by counting (every closed neighbourhood has at most q+2 vertices,
so γ ≥ ⌈(q²+q+1)/(q+2)⌉ = q); upper bound by the tangent-line construction
(S = L ∖ {p}, q points, dominates). Hence c(ER(q)) ≤ q, improving
Bonato–Burgess's q+1 by exactly 1.

Status: DRAFT. Mathlib assumed available; NOT compiled (step 1: write, do not
compile). Every `sorry` carries a `-- TODO (step 2)` comment. The counting
identity ⌈(q²+q+1)/(q+2)⌉ = q is attempted as a real proof (`ceil_count`); the
counting lower bound and the cop-number corollary are `sorry` + TODO.

First missing lemma / framework: the tangent-line construction itself (a
tangent line L with absolute pole p, S = L ∖ {p} dominating — taken as
hypothesis `hTangent` below) and the counting argument for the lower bound
(the vertex set is covered by the closed neighbourhoods of a dominating set).
The cop-number game framework is imported from `TheoremQ` and the ER-graph
shadow from `RobberBound`.
-/

-- The closed neighbourhood of `v`, as a finset.
noncomputable def closedNbhd {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset V :=
  Finset.univ.filter (fun w => w = v ∨ G.Adj v w)

-- `Dominating G S`: every vertex is in `S` or adjacent to a vertex of `S`.
def Dominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ s ∈ S, G.Adj s v

-- The domination number: the least size of a dominating set.
noncomputable def dominationNumber {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ Dominating G S}

-- Counting identity for the lower bound: ⌈(q²+q+1)/(q+2)⌉ = q, with the
-- ceiling written as the explicit Nat expression (a + (b − 1)) / b.
-- Proof: q²+q+1+(q+1) = 2 + q·(q+2), and 2 < q+2 for q ≥ 1, so the quotient
-- is q with remainder 2.
theorem ceil_count (q : ℕ) (hq : 1 ≤ q) :
    (q ^ 2 + q + 1 + (q + 1)) / (q + 2) = q := by
  have h1 : q ^ 2 + q + 1 + (q + 1) = 2 + (q + 2) * q := by
    rw [pow_two, Nat.add_mul]
    omega
  rw [h1, Nat.add_mul_div_left _ _ (show 0 < q + 2 by omega),
    Nat.div_eq_of_lt (show 2 < q + 2 by omega), Nat.zero_add]

-- Upper bound for the domination number from an exhibited dominating set.
theorem domination_upper {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (h : ∃ S : Finset V, S.card = k ∧ Dominating G S) :
    dominationNumber G ≤ k :=
  Nat.sInf_le h

-- Lower bound: every dominating set has at least q vertices, since the
-- q²+q+1 vertices are covered by the closed neighbourhoods of the set, each
-- of size at most q+2 — so |S| ≥ ⌈(q²+q+1)/(q+2)⌉ = q by `ceil_count`.
theorem domination_lower {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F))
    (hNbhd : ∀ v : V, (closedNbhd G v).card ≤ Fintype.card F + 2) :
    Fintype.card F ≤ dominationNumber G := by
  -- Step-3 proof: counting over the closed neighbourhoods of a
  -- dominating set. The vertices are covered by the closed
  -- neighbourhoods of `S`, each of size at most `q + 2`, so
  -- `q ^ 2 + q + 1 ≤ |S| * (q + 2)`; `ceil_count` then gives `q ≤ |S|`.
  classical
  set q := Fintype.card F with hqdef
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧ Dominating G S}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨S, hScard, hSdom⟩ := hmem
  show q ≤ sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ Dominating G S}
  rw [← hScard]
  -- Every vertex lies in the closed neighbourhood of some `s ∈ S`.
  have hcover : Finset.univ ⊆ S.biUnion (closedNbhd G) := by
    intro v _
    simp only [Finset.mem_biUnion]
    rcases hSdom v with hv | ⟨s, hs, hadj⟩
    · exact ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩⟩
    · exact ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr hadj⟩⟩
  have hle := Finset.card_le_card hcover
  rw [Finset.card_univ, hER.1] at hle
  have hle2 := Finset.card_biUnion_le (s := S) (t := closedNbhd G)
  have hle3 : ∑ s ∈ S, (closedNbhd G s).card ≤ S.card * (q + 2) := by
    calc ∑ s ∈ S, (closedNbhd G s).card ≤ ∑ _s ∈ S, (q + 2) :=
          Finset.sum_le_sum (fun s _ => hNbhd s)
      _ = S.card * (q + 2) := by simp [Finset.sum_const, smul_eq_mul]
  have hmul : q ^ 2 + q + 1 ≤ S.card * (q + 2) := le_trans hle (le_trans hle2 hle3)
  have hdiv : (q ^ 2 + q + 1 + (q + 1)) / (q + 2) ≤ S.card := by
    rw [Nat.div_le_iff_le_mul_add_pred (show 0 < q + 2 by omega)]
    have hcomm : (q + 2) * S.card = S.card * (q + 2) := Nat.mul_comm _ _
    omega
  rw [ceil_count q hq1] at hdiv
  exact hdiv

-- Main theorem: γ(ER(q)) = q for every prime power q (q = |F| for a finite
-- field F). The neighbourhood bound is hypothesis `hNbhd`; the tangent-line
-- construction (S = L ∖ {p}, q points, dominates) is hypothesis `hTangent`.
theorem domination_er {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F))
    (hNbhd : ∀ v : V, (closedNbhd G v).card ≤ Fintype.card F + 2)
    (hTangent : ∃ S : Finset V, S.card = Fintype.card F ∧ Dominating G S) :
    dominationNumber G = Fintype.card F :=
  le_antisymm (domination_upper G hTangent)
    (domination_lower G hER hNbhd)

-- General fact: the cop number is at most the domination number — place the
-- cops on a dominating set, and the robber's start is dominated, so a cop
-- moves onto it in round 1.
theorem copNumber_le_domination {V : Type} [Fintype V] (G : SimpleGraph V) :
    copNumber G ≤ dominationNumber G := by
  -- Step-3 proof: from a dominating set `S` of size `k`, build the
  -- placement `Fin k → V` via `Finset.equivFin`, and show `CopsWin G k`
  -- by a 1-round `CopsWinFrom` step (the cop at the dominating vertex
  -- steps onto the robber's start).
  classical
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧ Dominating G S}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨S, hScard, hSdom⟩ := hmem
  show copNumber G ≤ sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ Dominating G S}
  rw [← hScard]
  set C₀ : Fin S.card → V := fun i => (S.equivFin.symm i : V) with hC₀def
  have hrange : Set.range C₀ = ↑S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, by simp [hC₀def]⟩
  have hwin : CopsWin G S.card := by
    refine ⟨C₀, 1, fun r hr => ?_⟩
    rcases hSdom r with hrS | ⟨s, hs, hadj⟩
    · exfalso
      apply hr
      rw [hrange]
      exact Finset.mem_coe.mpr hrS
    · obtain ⟨i, hi⟩ : s ∈ Set.range C₀ := by
        rw [hrange]
        exact Finset.mem_coe.mpr hs
      refine CopsWinFrom.stepCapture (Function.update C₀ i r) ?_ ⟨i, ?_⟩
      · intro j
        by_cases hji : j = i
        · subst hji
          refine Or.inr ?_
          rw [Function.update_self]
          show G.Adj (C₀ j) r
          rw [hi]
          exact hadj
        · exact Or.inl (Function.update_of_ne hji r C₀)
      · exact Function.update_self i r C₀
  exact Nat.sInf_le hwin

-- Corollary: c(ER(q)) ≤ q, improving Bonato–Burgess's q+1 by exactly 1.
theorem copNumber_er_le {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F))
    (hNbhd : ∀ v : V, (closedNbhd G v).card ≤ Fintype.card F + 2)
    (hTangent : ∃ S : Finset V, S.card = Fintype.card F ∧ Dominating G S) :
    copNumber G ≤ Fintype.card F := by
  rw [← domination_er G hER hNbhd hTangent]
  exact copNumber_le_domination G
