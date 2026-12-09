import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import LeanFormalization.Meyniel.TheoremQ
import LeanFormalization.Meyniel.RobberBound

open Classical

/-
# Secant-line cop bounds B(q) for ER(q) — Mathlib DRAFT (step 1)

Source: `~/workspace/meyniel/analysis-meyniel-secant-generalization.md` §1
(WS1 construction; BACKLOG.md §1C, rank 36).

Theorems (as stated in the source). c(ER(q)) ≤ (3q+5)/4 for q ≡ 1 (mod 4)
(exact smallest secant-line one-move counts 5, 8, 11, 14, 20, 23 at
q = 5, 9, 13, 17, 25, 29) and c(ER(q)) ≤ (q+3)/2 + ⌈(q−1)/6⌉ for
q ≡ 3 (mod 4) (exact smallest counts 3, 5, 8, 13, 16, 18, 20 at
q = 3, 7, 11, 19, 23, 27, 31). For even q every line placement needs
k ≥ q for a one-move win (proved); tangent lines give B_tan = q.

Status: DRAFT. Mathlib assumed available; NOT compiled (step 1: write, do not
compile). Every `sorry` carries a `-- TODO (step 2)` comment. The bound-value
tables are proved by `decide`; the exact-count table is proved from explicit
upper witnesses + lower-bound hypotheses via `Bsec_eq_of_witnesses`.

First missing lemma / framework: the PG(2,q) line geometry — what a "line
placement" is, the secant-line transversal (Thm 2/Thm 3 constructions), and
the characteristic-2 picture behind Thm 4. Line placements are carried here
as an abstract predicate `Line`, and the one-move-winning placements as
hypotheses. The cop-number game framework is imported from `TheoremQ` and
the ER-graph shadow from `RobberBound`.
-/

-- The proved secant-line bound for q ≡ 1 (mod 4): (3q+5)/4.
def secantBound1 (q : ℕ) : ℕ := (3 * q + 5) / 4

-- The proved secant-line bound for q ≡ 3 (mod 4): (q+3)/2 + ⌈(q−1)/6⌉,
-- with the ceiling written as the explicit Nat expression ((q−1) + 5) / 6.
def secantBound3 (q : ℕ) : ℕ := (q + 3) / 2 + (q - 1 + 5) / 6

-- Bound values for q ≡ 1 (mod 4): (3q+5)/4 = 5, 8, 11, 14, 20, 23 at
-- q = 5, 9, 13, 17, 25, 29. (All divisions are exact.)
theorem secant_counts_q1 :
    secantBound1 5 = 5 ∧ secantBound1 9 = 8 ∧ secantBound1 13 = 11 ∧
    secantBound1 17 = 14 ∧ secantBound1 25 = 20 ∧ secantBound1 29 = 23 := by
  decide

-- Bound values for q ≡ 3 (mod 4): (q+3)/2 + ⌈(q−1)/6⌉ = 4, 6, 9, 14, 17, 20, 22
-- at q = 3, 7, 11, 19, 23, 27, 31. These are the proved upper bounds; the
-- exact smallest counts (3, 5, 8, 13, 16, 18, 20) are one less, except at
-- q = 27, 31 where the gap is 2 — see `secant_exact_counts` below.
theorem secant_counts_q3 :
    secantBound3 3 = 4 ∧ secantBound3 7 = 6 ∧ secantBound3 11 = 9 ∧
    secantBound3 19 = 14 ∧ secantBound3 23 = 17 ∧ secantBound3 27 = 20 ∧
    secantBound3 31 = 22 := by
  decide

-- A placement `C₀` wins in one move if, from every robber start, the cops
-- have a reply after which every robber move lands on a cop — i.e. the
-- trap closes on the next cop move.
def OneMoveWin {V : Type} (G : SimpleGraph V) {k : ℕ} (C₀ : Fin k → V) : Prop :=
  ∀ r : V, r ∉ Set.range C₀ → ∃ C' : Fin k → V,
    (∀ i, C' i = C₀ i ∨ G.Adj (C₀ i) (C' i)) ∧
    ∀ r' : V, (r' = r ∨ G.Adj r r') → r' ∈ Set.range C'

-- A one-move win is a win: the reply move traps the robber, so the cops force
-- capture within 2 further moves from any start.
theorem oneMoveWin_copsWin {V : Type} (G : SimpleGraph V) {k : ℕ}
    (C₀ : Fin k → V) (h : OneMoveWin G C₀) : CopsWin G k := by
  refine ⟨C₀, 2, fun r hr => ?_⟩
  obtain ⟨C', hmove, hcover⟩ := h r hr
  -- The reply `C'` traps every robber move (`hcover`), so `stepReply`
  -- applies directly; the capture case is subsumed since a reply outside
  -- `range C'` cannot exist.
  exact CopsWinFrom.stepReply C' hmove
    (fun r' hr' hnot => absurd (hcover r' hr') hnot)

-- Any winning placement bounds the cop number.
theorem copNumber_le_of_copsWin {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (h : CopsWin G k) : copNumber G ≤ k :=
  Nat.sInf_le h

-- Thm 2 (WS1): for q ≡ 1 (mod 4), a secant-line one-move-winning placement of
-- size (3q+5)/4 exists (the extra (q−1)/4 cops over the conjectured (q+1)/2
-- are a transversal of t ↦ −t on the internal points of the line), hence
-- c(ER(q)) ≤ (3q+5)/4.
theorem secant_bound_q1 {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F))
    (hq : Fintype.card F % 4 = 1)
    (hPlace : ∃ C₀ : Fin (secantBound1 (Fintype.card F)) → V, OneMoveWin G C₀) :
    copNumber G ≤ secantBound1 (Fintype.card F) := by
  obtain ⟨C₀, hWin⟩ := hPlace
  exact copNumber_le_of_copsWin G (oneMoveWin_copsWin G C₀ hWin)

-- Thm 3 (WS1): for q ≡ 3 (mod 4), a secant-line one-move-winning placement of
-- size (q+3)/2 + ⌈(q−1)/6⌉ exists, hence c(ER(q)) ≤ (q+3)/2 + ⌈(q−1)/6⌉.
theorem secant_bound_q3 {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F))
    (hq : Fintype.card F % 4 = 3)
    (hPlace : ∃ C₀ : Fin (secantBound3 (Fintype.card F)) → V, OneMoveWin G C₀) :
    copNumber G ≤ secantBound3 (Fintype.card F) := by
  obtain ⟨C₀, hWin⟩ := hPlace
  exact copNumber_le_of_copsWin G (oneMoveWin_copsWin G C₀ hWin)

-- Thm 5 (WS1): tangent lines give B_tan = q — a tangent-line placement of q
-- cops wins in one move, for every (odd) q.
theorem tangent_bound {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hER : IsERGraph G (Fintype.card F))
    (hTan : ∃ C₀ : Fin (Fintype.card F) → V, OneMoveWin G C₀) :
    copNumber G ≤ Fintype.card F := by
  obtain ⟨C₀, hWin⟩ := hTan
  exact copNumber_le_of_copsWin G (oneMoveWin_copsWin G C₀ hWin)

-- Thm 4 (WS1): for even q, every line placement needs k ≥ q for a one-move
-- win. In characteristic 2 the absolute points form a line, not a conic, so
-- the secant construction does not survive; k = q is attained (q = 4, 8).
-- `Line` is the abstract line-placement predicate (first missing lemma: the
-- PG(2,q) line geometry).
theorem even_line_lower {F : Type} [Field F] [Fintype F]
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (Line : ∀ {k : ℕ}, (Fin k → V) → Prop)
    (hER : IsERGraph G (Fintype.card F))
    (hq : Fintype.card F % 2 = 0) :
    ∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ →
      Fintype.card F ≤ k := by
  -- Step-3 proof: this is pure degree counting, not characteristic-2
  -- geometry. From a one-move win, every vertex `r` off the cops and
  -- all its neighbours must lie in the reply's range, so
  -- `1 + degree r ≤ k`; the degree shadow in `hER` gives `degree r ≥ q`.
  -- (The hypothesis `hq` is not needed; the bound holds for every q.)
  intro k C₀ _hLine hWin
  by_cases hk : Fintype.card F ≤ k
  · exact hk
  · push_neg at hk
    have hcardV : Fintype.card V = (Fintype.card F) ^ 2 + Fintype.card F + 1 :=
      hER.1
    -- Some robber start lies off the cops: otherwise `|V| ≤ k < q`.
    have hex : ∃ r : V, r ∉ Set.range C₀ := by
      by_contra hcon
      push_neg at hcon
      have hsub : Finset.univ ⊆ Finset.univ.image C₀ := by
        intro v _
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        obtain ⟨i, hi⟩ := hcon v
        exact ⟨i, hi⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcardV] at hle
      have himg : (Finset.univ.image C₀).card ≤ k := by
        calc (Finset.univ.image C₀).card ≤ Finset.univ.card := Finset.card_image_le
          _ = k := by simp
      -- `q ^ 2 + q + 1 ≤ k < q` is impossible (`q ^ 2` as an atom).
      omega
    obtain ⟨r, hr⟩ := hex
    obtain ⟨C', _hmove, hcover⟩ := hWin r hr
    -- `{r} ∪ N(r)` is contained in the reply's range.
    have hsub : insert r (G.neighborFinset r) ⊆ Finset.univ.image C' := by
      intro w hw
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases hw with hwr | hadj
      · obtain ⟨i, hi⟩ := hcover w (Or.inl hwr)
        exact ⟨i, hi⟩
      · obtain ⟨i, hi⟩ := hcover w (Or.inr hadj)
        exact ⟨i, hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self G r)]
      at hcard
    have himg : (Finset.univ.image C').card ≤ k := by
      calc (Finset.univ.image C').card ≤ Finset.univ.card := Finset.card_image_le
        _ = k := by simp
    -- `(neighborFinset r).card = degree r ≥ q`, so `q ≤ k`.
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    rcases hER.2 r with hdeg | hdeg <;> omega

-- Smallest size of a line placement winning in one move on `G`.
noncomputable def Bsec {V : Type} [Fintype V] (G : SimpleGraph V)
    (Line : ∀ {k : ℕ}, (Fin k → V) → Prop) : ℕ :=
  sInf {k | ∃ C₀ : Fin k → V, Line C₀ ∧ OneMoveWin G C₀}

-- The sInf is pinned by an upper witness and a matching lower bound.
theorem Bsec_eq_of_witnesses {V : Type} [Fintype V] (G : SimpleGraph V)
    (Line : ∀ {k : ℕ}, (Fin k → V) → Prop) {m : ℕ}
    (hUpper : ∃ C₀ : Fin m → V, Line C₀ ∧ OneMoveWin G C₀)
    (hLower : ∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → m ≤ k) :
    Bsec G Line = m := by
  apply le_antisymm
  · exact Nat.sInf_le hUpper
  · have hne : {k | ∃ C₀ : Fin k → V, Line C₀ ∧ OneMoveWin G C₀}.Nonempty :=
      ⟨m, hUpper⟩
    have hmem := Nat.sInf_mem hne
    obtain ⟨C₀, hL, hW⟩ := hmem
    exact hLower C₀ hL hW

-- Exact smallest secant-line one-move counts (WS1, computed): 3, 5, 8, 13, 16,
-- 18, 20 at q = 3, 7, 11, 19, 23, 27, 31. Each conjunct takes the computed
-- facts as hypotheses — an attaining placement of the exact size, and no
-- smaller line placement winning in one move — and concludes `Bsec` equals
-- the exact count.
theorem secant_exact_counts :
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 3 →
        (∃ C₀ : Fin 3 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 3 ≤ k) →
        Bsec G Line = 3) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 7 →
        (∃ C₀ : Fin 5 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 5 ≤ k) →
        Bsec G Line = 5) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 11 →
        (∃ C₀ : Fin 8 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 8 ≤ k) →
        Bsec G Line = 8) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 19 →
        (∃ C₀ : Fin 13 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 13 ≤ k) →
        Bsec G Line = 13) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 23 →
        (∃ C₀ : Fin 16 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 16 ≤ k) →
        Bsec G Line = 16) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 27 →
        (∃ C₀ : Fin 18 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 18 ≤ k) →
        Bsec G Line = 18) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V)
        (Line : ∀ {k : ℕ}, (Fin k → V) → Prop),
        IsERGraph G 31 →
        (∃ C₀ : Fin 20 → V, Line C₀ ∧ OneMoveWin G C₀) →
        (∀ {k : ℕ} (C₀ : Fin k → V), Line C₀ → OneMoveWin G C₀ → 20 ≤ k) →
        Bsec G Line = 20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
  · intro V _ G Line _ hUp hLow
    exact Bsec_eq_of_witnesses G Line hUp hLow
