import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

open Classical

/-
# Theorem Q: cop number of BIBD incidence graphs — Mathlib DRAFT (step 1)

Source: `~/workspace/meyniel/analysis-meyniel-q.md` (Question Q, PROVED 2026-11-30;
BACKLOG.md §1C, rank 3).

Theorem (as stated in the source). Let G be the incidence graph of a BIBD(v,k,1)
with 2 ≤ k < v. Then c(G) = k. Lower bound via Aigner–Fromme (girth 6,
δ = min(k,r)) + Fisher's inequality r ≥ k; upper bound by placing k cops on
the points of one block and winning in ≤ 3 rounds, holding k−1 in reserve
(moving all cops fails, proved by an explicit STS(9) escape). Corollaries:
every STS(v) has c = 3; every AG(2,q) has c = q. Novelty scoped: Bonato–Burgess
Thm 4.5 already contains the reserve mechanism for transversal designs; the
new part is the generalisation to all BIBDs via λ = 1.

Status: DRAFT. Mathlib assumed available; NOT compiled (step 1: write, do not
compile). Every `sorry` carries a `-- TODO (step 2)` comment.

First missing lemma / framework: the Aigner–Fromme theorem itself (its
conclusion for this graph is taken as hypothesis `hAF` below) and the
formalization of the ≤ 3-round block-placement strategy (the upper-bound half
of `theoremQ`).
-/

-- A balanced incomplete block design with parameters v, k, r and λ = 1:
-- v points, every block has k points, every point lies in r blocks, and every
-- pair of distinct points lies in exactly one block.
structure BIBD (v k r : ℕ) where
  Point : Type
  Block : Type
  cardPoint : Nat.card Point = v
  inc : Point → Block → Prop
  blockCard : ∀ B : Block, Set.ncard {p : Point | inc p B} = k
  pointCard : ∀ p : Point, Set.ncard {B : Block | inc p B} = r
  lambdaOne : ∀ p q : Point, p ≠ q → ∃! B : Block, inc p B ∧ inc q B

-- The incidence (Levi) graph: bipartite on points ⊕ blocks, adjacency = incidence.
def incidenceGraph {v k r : ℕ} (D : BIBD v k r) :
    SimpleGraph (D.Point ⊕ D.Block) where
  Adj := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inr B => D.inc p B
    | Sum.inr B, Sum.inl p => D.inc p B
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl p =>
      cases y with
      | inl q => exact False.elim h
      | inr B => exact h
    | inr B =>
      cases y with
      | inl p => exact h
      | inr C => exact False.elim h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl p => exact h
    | inr B => exact h⟩

-- A game state: cop positions (as a function from `Fin k`) and the robber's vertex.
structure GameState (V : Type) (k : ℕ) where
  cops : Fin k → V
  robber : V

-- `CopsWinFrom G s n`: from state `s`, the cops force a capture within `n`
-- further cop moves. At `n = 0` the robber must already be caught; at `n + 1`
-- the cops move to `C'` (each cop stays or steps along an edge) and either
-- capture the robber on the move (`stepCapture`) or leave the robber no reply
-- that avoids capture within `n` further moves (`stepReply`). The two cases
-- are separate constructors (step 2): a single constructor with the
-- disjunction `∈ range C' ∨ ∀ r', ...` is rejected by the kernel
-- ("nested inductive datatypes parameters cannot contain local variables").
inductive CopsWinFrom {V : Type} (G : SimpleGraph V) {k : ℕ} :
    GameState V k → ℕ → Prop
  | captured {s : GameState V k} (h : s.robber ∈ Set.range s.cops) :
      CopsWinFrom G s 0
  | stepCapture {s : GameState V k} {n : ℕ} (C' : Fin k → V)
      (hMove : ∀ i, C' i = s.cops i ∨ G.Adj (s.cops i) (C' i))
      (hCap : s.robber ∈ Set.range C') :
      CopsWinFrom G s (n + 1)
  | stepReply {s : GameState V k} {n : ℕ} (C' : Fin k → V)
      (hMove : ∀ i, C' i = s.cops i ∨ G.Adj (s.cops i) (C' i))
      (hWin : ∀ r', (r' = s.robber ∨ G.Adj s.robber r') →
        r' ∉ Set.range C' → CopsWinFrom G ⟨C', r'⟩ n) :
      CopsWinFrom G s (n + 1)

-- `CopsWin G k`: k cops have a winning strategy on `G` — some initial
-- placement wins against every robber start (the robber chooses after seeing
-- the placement, and starts off the cops).
def CopsWin {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C₀ : Fin k → V, ∃ n : ℕ, ∀ r : V, r ∉ Set.range C₀ →
    CopsWinFrom G ⟨C₀, r⟩ n

-- The cop number: the least k such that k cops win.
noncomputable def copNumber {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | CopsWin G k}

-- Theorem Q. The Aigner–Fromme conclusion (girth 6, δ = min(k,r), so
-- c ≥ min(k,r)) is taken as hypothesis `hAF`; Fisher's inequality r ≥ k is
-- hypothesis `hFisher`. The lower bound below is proved from them; the upper
-- bound (the ≤ 3-round strategy) is the missing formalization.
theorem theoremQ {v k r : ℕ} (D : BIBD v k r) [Fintype D.Point] [Fintype D.Block]
    (hk : 2 ≤ k) (hkv : k < v)
    (hAF : min k r ≤ copNumber (incidenceGraph D))
    (hFisher : k ≤ r) :
    copNumber (incidenceGraph D) = k := by
  have hLower : k ≤ copNumber (incidenceGraph D) := by
    have hmin : min k r = k := min_eq_left hFisher
    rw [hmin] at hAF
    exact hAF
  -- Upper bound: the ≤ 3-round block-placement strategy (WS1 §4).
  -- Place the `k` cops on the points of one block `B₀`; cases on the
  -- robber's start: on a block meeting `B₀` (capture round 1), on a
  -- block disjoint from `B₀` (round 2 captures a fleeing point, round 3
  -- captures a staying robber), on a point outside `B₀` (one cop moves,
  -- `k−1` held in reserve; round 2 the reserve covers the robber's
  -- block, round 3 captures).
  have hUpper : copNumber (incidenceGraph D) ≤ k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    -- A point exists, hence a block `B₀` exists.
    have hPt : Nonempty D.Point := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have h0 : Nat.card D.Point = 0 := Nat.card_eq_zero.mpr (Or.inl hcon)
      rw [D.cardPoint] at h0
      omega
    obtain ⟨p₀⟩ := hPt
    have hneB : ({B : D.Block | D.inc p₀ B}).Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      have hpc := D.pointCard p₀
      rw [hcon, Set.ncard_empty] at hpc
      omega
    obtain ⟨B₀, hB₀⟩ := hneB
    -- Enumerate the points of `B₀`: `z : Fin (k'+1) → D.Point`.
    set P₀ : Finset D.Point := Set.toFinset {p : D.Point | D.inc p B₀} with hP₀def
    have hP₀card : P₀.card = k' + 1 := by
      rw [hP₀def, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact D.blockCard B₀
    have hcardPt : Fintype.card ↥P₀ = k' + 1 := by
      rw [Fintype.card_coe, hP₀card]
    set e : Fin (k' + 1) ≃ ↥P₀ := (Fintype.equivFinOfCardEq hcardPt).symm with hedef
    set z : Fin (k' + 1) → D.Point := fun i => ((e i : ↥P₀) : D.Point) with hzdef
    have hz_inc : ∀ i, D.inc (z i) B₀ := by
      intro i
      have hi : z i ∈ P₀ := (e i).2
      rw [hP₀def] at hi
      exact Set.mem_toFinset.mp hi
    have hz_inj : Function.Injective z := by
      intro a b hab
      exact (Equiv.injective e) (Subtype.val_injective hab)
    have hz_range : ∀ p : D.Point, D.inc p B₀ → ∃ i, z i = p := by
      intro p hp
      refine ⟨e.symm ⟨p, ?_⟩, ?_⟩
      · rw [hP₀def]
        exact Set.mem_toFinset.mpr hp
      · show ((e (e.symm ⟨p, _⟩) : ↥P₀) : D.Point) = p
        rw [Equiv.apply_symm_apply]
    -- The initial placement: the cops on the points of `B₀`.
    set C₀ : Fin (k' + 1) → D.Point ⊕ D.Block := fun i => Sum.inl (z i) with hC₀def
    refine Nat.sInf_le ⟨C₀, 3, fun r hr => ?_⟩
    cases r with
    | inl y =>
      -- `y ∉ B₀` (else `inl y ∈ range C₀`).
      have hyB : ¬ D.inc y B₀ := by
        intro hy
        apply hr
        obtain ⟨i, hi⟩ := hz_range y hy
        exact ⟨i, congrArg Sum.inl hi⟩
      -- The mover is the last cop; it goes to the block through `y` and `z last`.
      obtain ⟨blk0, hblk0, _huniq⟩ := D.lambdaOne y (z (Fin.last k'))
        (by intro hEq; exact hyB (hEq ▸ hz_inc _))
      set C' : Fin (k' + 1) → D.Point ⊕ D.Block :=
        Function.update C₀ (Fin.last k') (Sum.inr blk0) with hC'def
      have hC'move : ∀ i, C' i = C₀ i ∨ (incidenceGraph D).Adj (C₀ i) (C' i) := by
        intro i
        by_cases hij : i = Fin.last k'
        · rw [hij, hC'def, Function.update_self]
          exact Or.inr hblk0.2
        · exact Or.inl (by rw [hC'def]; exact Function.update_of_ne hij _ _)
      refine CopsWinFrom.stepReply C' hC'move ?_
      intro r' hr' hr'nr
      change r' = Sum.inl y ∨ (incidenceGraph D).Adj (Sum.inl y) r' at hr'
      rcases hr' with rfl | hadj
      · -- Robber stays at `y`: round 2, the last cop moves onto `y`.
        refine CopsWinFrom.stepCapture
          (Function.update C' (Fin.last k') (Sum.inl y)) ?_ ⟨Fin.last k', ?_⟩
        · intro i
          show Function.update C' (Fin.last k') (Sum.inl y) i = C' i ∨
            (incidenceGraph D).Adj (C' i)
              (Function.update C' (Fin.last k') (Sum.inl y) i)
          by_cases hij : i = Fin.last k'
          · rw [hij, Function.update_self]
            exact Or.inr (by
              have h1 : C' (Fin.last k') = Sum.inr blk0 := by
                rw [hC'def]; exact Function.update_self _ _ _
              rw [h1]
              exact hblk0.1)
          · exact Or.inl (Function.update_of_ne hij _ _)
        · exact Function.update_self _ _ _
      · cases r' with
        | inl p => exact False.elim hadj
        | inr B'' =>
          -- `B''` is a block through `y`; `B'' ≠ blk0`.
          have hB''y : D.inc y B'' := hadj
          have hB''ne : B'' ≠ blk0 := by
            intro hEq
            apply hr'nr
            rw [hEq]
            exact ⟨Fin.last k', by rw [hC'def]; exact Function.update_self _ _ _⟩
          -- Enumerate `B'' ∖ {y}`: `t : Fin k' → D.Point`.
          set TB : Finset D.Point :=
            Set.toFinset {p : D.Point | D.inc p B'' ∧ p ≠ y} with hTBdef
          have hTBcard : TB.card = k' := by
            have h1 : (Set.toFinset {p : D.Point | D.inc p B''}).card = k' + 1 := by
              rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
              exact D.blockCard B''
            have hmem : y ∈ Set.toFinset {p : D.Point | D.inc p B''} := by
              rw [Set.mem_toFinset]
              exact hB''y
            have h2 : Set.toFinset {p : D.Point | D.inc p B'' ∧ p ≠ y}
                = (Set.toFinset {p : D.Point | D.inc p B''}).erase y := by
              ext p
              simp only [Set.mem_toFinset, Finset.mem_erase, Set.mem_setOf_eq]
              tauto
            rw [hTBdef, h2, Finset.card_erase_of_mem hmem, h1]
            omega
          have hcardTB : Fintype.card ↥TB = k' := by
            rw [Fintype.card_coe, hTBcard]
          set eT : Fin k' ≃ ↥TB := (Fintype.equivFinOfCardEq hcardTB).symm with heTdef
          set t : Fin k' → D.Point := fun a => ((eT a : ↥TB) : D.Point) with htdef
          have ht_inc : ∀ a, D.inc (t a) B'' ∧ t a ≠ y := by
            intro a
            have ha : t a ∈ TB := (eT a).2
            rw [hTBdef] at ha
            exact Set.mem_toFinset.mp ha
          have ht_range : ∀ p : D.Point, D.inc p B'' → p ≠ y → ∃ a, t a = p := by
            intro p hp hpy
            refine ⟨eT.symm ⟨p, ?_⟩, ?_⟩
            · rw [hTBdef]
              exact Set.mem_toFinset.mpr ⟨hp, hpy⟩
            · show ((eT (eT.symm ⟨p, _⟩) : ↥TB) : D.Point) = p
              rw [Equiv.apply_symm_apply]
          -- The round-2 move for a reserve cop `i`: onto `B''` if
          -- `z i ∈ B''`, else to the unique block through `z i` and
          -- `t (castPred i)`. Choose the blocks once, via `choose`.
          have hex : ∀ i : Fin (k' + 1), ∀ hi : i ≠ Fin.last k',
              ¬ D.inc (z i) B'' → ∃ B : D.Block,
                D.inc (z i) B ∧ D.inc (t (Fin.castPred i hi)) B := by
            intro i hi hzB
            obtain ⟨B, hB, _⟩ := D.lambdaOne (z i) (t (Fin.castPred i hi)) (by
              intro hEq
              apply hzB
              rw [hEq]
              exact (ht_inc _).1)
            exact ⟨B, hB⟩
          choose blk2 hblk2 using hex
          set C'' : Fin (k' + 1) → D.Point ⊕ D.Block := fun i =>
            if h : i = Fin.last k' then Sum.inl y
            else if hzB : D.inc (z i) B'' then Sum.inr B''
            else Sum.inr (blk2 i h hzB) with hC''def
          have hC''move : ∀ i, C'' i = C' i ∨ (incidenceGraph D).Adj (C' i) (C'' i) := by
            intro i
            by_cases hi : i = Fin.last k'
            · rw [hi]
              exact Or.inr (by
                have h1 : C'' (Fin.last k') = Sum.inl y := dif_pos rfl
                have h2 : C' (Fin.last k') = Sum.inr blk0 := by
                  rw [hC'def]; exact Function.update_self _ _ _
                rw [h1, h2]
                exact hblk0.1)
            · have hCi : C' i = C₀ i := by
                rw [hC'def]; exact Function.update_of_ne hi _ _
              by_cases hzB : D.inc (z i) B''
              · exact Or.inr (by
                  have h1 : C'' i = Sum.inr B'' := by
                    show (if h : i = Fin.last k' then Sum.inl y else
                      if hzB' : D.inc (z i) B'' then Sum.inr B'' else
                        Sum.inr (blk2 i h hzB')) = Sum.inr B''
                    rw [dif_neg hi, dif_pos hzB]
                  rw [hCi, h1]
                  exact hzB)
              · exact Or.inr (by
                  have h1 : C'' i = Sum.inr (blk2 i hi hzB) := by
                    show (if h : i = Fin.last k' then Sum.inl y else
                      if hzB' : D.inc (z i) B'' then Sum.inr B'' else
                        Sum.inr (blk2 i h hzB')) = Sum.inr (blk2 i hi hzB)
                    rw [dif_neg hi, dif_neg hzB]
                  rw [hCi, h1]
                  exact (hblk2 i hi hzB).1)
          refine CopsWinFrom.stepReply C'' hC''move ?_
          intro r'' hr'' hr''nr
          change r'' = Sum.inr B'' ∨ (incidenceGraph D).Adj (Sum.inr B'') r'' at hr''
          rcases hr'' with rfl | hadj2
          · -- Robber stays at `B''`: round 3, the cop at `y` moves onto `B''`.
            refine CopsWinFrom.stepCapture
              (Function.update C'' (Fin.last k') (Sum.inr B'')) ?_ ⟨Fin.last k', ?_⟩
            · intro i
              show Function.update C'' (Fin.last k') (Sum.inr B'') i = C'' i ∨
                (incidenceGraph D).Adj (C'' i)
                  (Function.update C'' (Fin.last k') (Sum.inr B'') i)
              by_cases hij : i = Fin.last k'
              · rw [hij, Function.update_self]
                exact Or.inr (by
                  have h1 : C'' (Fin.last k') = Sum.inl y := dif_pos rfl
                  rw [h1]
                  exact hB''y)
              · exact Or.inl (Function.update_of_ne hij _ _)
            · exact Function.update_self _ _ _
          · cases r'' with
            | inl p =>
              -- `p ∈ B''`. If `p = y`, `inl p ∈ range C''`; else `p = t a`
              -- and the cop at `castSucc a` is adjacent to `p`.
              by_cases hpy : p = y
              · exfalso
                apply hr''nr
                rw [hpy]
                exact ⟨Fin.last k', dif_pos rfl⟩
              · obtain ⟨a, ha⟩ := ht_range p hadj2 hpy
                refine CopsWinFrom.stepCapture
                  (Function.update C'' (Fin.castSucc a) (Sum.inl p)) ?_
                  ⟨Fin.castSucc a, ?_⟩
                · intro i
                  show Function.update C'' (Fin.castSucc a) (Sum.inl p) i = C'' i ∨
                    (incidenceGraph D).Adj (C'' i)
                      (Function.update C'' (Fin.castSucc a) (Sum.inl p) i)
                  by_cases hij : i = Fin.castSucc a
                  · rw [hij, Function.update_self]
                    exact Or.inr (by
                      have hca : Fin.castSucc a ≠ Fin.last k' := by
                        intro hEq
                        have hv := congrArg Fin.val hEq
                        simp only [Fin.val_castSucc, Fin.val_last] at hv
                        omega
                      by_cases hzB : D.inc (z (Fin.castSucc a)) B''
                      · have h1 : C'' (Fin.castSucc a) = Sum.inr B'' := by
                          show (if h : Fin.castSucc a = Fin.last k' then Sum.inl y else
                            if hzB' : D.inc (z (Fin.castSucc a)) B'' then Sum.inr B''
                            else Sum.inr (blk2 (Fin.castSucc a) h hzB')) = Sum.inr B''
                          rw [dif_neg hca, dif_pos hzB]
                        rw [h1]
                        exact hadj2
                      · have h1 : C'' (Fin.castSucc a)
                          = Sum.inr (blk2 (Fin.castSucc a) hca hzB) := by
                          show (if h : Fin.castSucc a = Fin.last k' then Sum.inl y else
                            if hzB' : D.inc (z (Fin.castSucc a)) B'' then Sum.inr B''
                            else Sum.inr (blk2 (Fin.castSucc a) h hzB')) =
                            Sum.inr (blk2 (Fin.castSucc a) hca hzB)
                          rw [dif_neg hca, dif_neg hzB]
                        rw [h1]
                        have h2 := (hblk2 (Fin.castSucc a) hca hzB).2
                        rw [Fin.castPred_castSucc (h' := hca)] at h2
                        show D.inc p (blk2 (Fin.castSucc a) hca hzB)
                        rw [← ha]
                        exact h2)
                  · exact Or.inl (Function.update_of_ne hij _ _)
                · exact Function.update_self _ _ _
            | inr B' => exact False.elim hadj2
    | inr B =>
      by_cases hmeet : ∃ p : D.Point, D.inc p B ∧ D.inc p B₀
      · -- `B` meets `B₀`: the cop on the common point moves onto `B`.
        obtain ⟨p, hpB, hpB₀⟩ := hmeet
        obtain ⟨j, hj⟩ := hz_range p hpB₀
        refine CopsWinFrom.stepCapture (Function.update C₀ j (Sum.inr B)) ?_ ⟨j, ?_⟩
        · intro i
          show Function.update C₀ j (Sum.inr B) i = C₀ i ∨
            (incidenceGraph D).Adj (C₀ i) (Function.update C₀ j (Sum.inr B) i)
          by_cases hij : i = j
          · rw [hij, Function.update_self]
            exact Or.inr (by
              show D.inc (z j) B
              rw [hj]; exact hpB)
          · exact Or.inl (Function.update_of_ne hij _ _)
        · exact Function.update_self j _ _
      · -- `B` is disjoint from `B₀`: every cop moves to the unique block
        -- through its point and the matching point of `B`.
        push_neg at hmeet
        set PB : Finset D.Point := Set.toFinset {p : D.Point | D.inc p B} with hPBdef
        have hPBcard : PB.card = k' + 1 := by
          rw [hPBdef, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          exact D.blockCard B
        have hcardPB : Fintype.card ↥PB = k' + 1 := by
          rw [Fintype.card_coe, hPBcard]
        set eB : Fin (k' + 1) ≃ ↥PB := (Fintype.equivFinOfCardEq hcardPB).symm with heBdef
        set q : Fin (k' + 1) → D.Point := fun i => ((eB i : ↥PB) : D.Point) with hqdef
        have hq_inc : ∀ i, D.inc (q i) B := by
          intro i
          have hi : q i ∈ PB := (eB i).2
          rw [hPBdef] at hi
          exact Set.mem_toFinset.mp hi
        have hq_range : ∀ p : D.Point, D.inc p B → ∃ i, q i = p := by
          intro p hp
          refine ⟨eB.symm ⟨p, ?_⟩, ?_⟩
          · rw [hPBdef]
            exact Set.mem_toFinset.mpr hp
          · show ((eB (eB.symm ⟨p, _⟩) : ↥PB) : D.Point) = p
            rw [Equiv.apply_symm_apply]
        have hne : ∀ i, z i ≠ q i := by
          intro i hEq
          exact hmeet (q i) (hq_inc i) (hEq ▸ hz_inc i)
        set blk : Fin (k' + 1) → D.Block :=
          fun i => Classical.choose (D.lambdaOne (z i) (q i) (hne i)) with hblkdef
        have hblk : ∀ i, D.inc (z i) (blk i) ∧ D.inc (q i) (blk i) := by
          intro i
          exact (Classical.choose_spec (D.lambdaOne (z i) (q i) (hne i))).1
        set C' : Fin (k' + 1) → D.Point ⊕ D.Block := fun i => Sum.inr (blk i) with hC'def
        have hC'move : ∀ i, C' i = C₀ i ∨ (incidenceGraph D).Adj (C₀ i) (C' i) := by
          intro i
          exact Or.inr (by
            show D.inc (z i) (blk i)
            exact (hblk i).1)
        refine CopsWinFrom.stepReply C' hC'move ?_
        intro r' hr' hr'nr
        change r' = Sum.inr B ∨ (incidenceGraph D).Adj (Sum.inr B) r' at hr'
        rcases hr' with rfl | hadj
        · -- Robber stays at `B`: round 2, all cops move onto the points of `B`.
          set C'' : Fin (k' + 1) → D.Point ⊕ D.Block := fun i => Sum.inl (q i) with hC''def
          have hC''move : ∀ i, C'' i = C' i ∨ (incidenceGraph D).Adj (C' i) (C'' i) := by
            intro i
            exact Or.inr (by
              show D.inc (q i) (blk i)
              exact (hblk i).2)
          refine CopsWinFrom.stepReply C'' hC''move ?_
          intro r'' hr'' hr''nr
          change r'' = Sum.inr B ∨ (incidenceGraph D).Adj (Sum.inr B) r'' at hr''
          rcases hr'' with rfl | hadj2
          · -- Robber stays at `B`: round 3, a cop moves onto `B`.
            set i0 : Fin (k' + 1) := ⟨0, by omega⟩ with hi0def
            refine CopsWinFrom.stepCapture (Function.update C'' i0 (Sum.inr B)) ?_ ⟨i0, ?_⟩
            · intro i
              show Function.update C'' i0 (Sum.inr B) i = C'' i ∨
                (incidenceGraph D).Adj (C'' i)
                  (Function.update C'' i0 (Sum.inr B) i)
              by_cases hij : i = i0
              · rw [hij, Function.update_self]
                exact Or.inr (by
                  show D.inc (q i0) B
                  exact hq_inc i0)
              · exact Or.inl (Function.update_of_ne hij _ _)
            · exact Function.update_self _ _ _
          · cases r'' with
            | inl p =>
              -- `p ∈ B`, so `p = q i` for some `i`, and `inl p ∈ range C''`.
              exfalso
              apply hr''nr
              obtain ⟨i, hi⟩ := hq_range p hadj2
              exact ⟨i, congrArg Sum.inl hi⟩
            | inr B' => exact False.elim hadj2
        · cases r' with
          | inl p =>
            -- `p ∈ B`, so `p = q j`; round 2, the cop at `blk j` moves onto `p`.
            obtain ⟨j, hj⟩ := hq_range p hadj
            refine CopsWinFrom.stepCapture (Function.update C' j (Sum.inl p)) ?_ ⟨j, ?_⟩
            · intro i
              show Function.update C' j (Sum.inl p) i = C' i ∨
                (incidenceGraph D).Adj (C' i) (Function.update C' j (Sum.inl p) i)
              by_cases hij : i = j
              · rw [hij, Function.update_self]
                exact Or.inr (by
                  show D.inc p (blk j)
                  rw [← hj]; exact (hblk j).2)
              · exact Or.inl (Function.update_of_ne hij _ _)
            · exact Function.update_self j _ _
          | inr B' => exact False.elim hadj
  exact le_antisymm hUpper hLower

-- Corollary: every Steiner triple system STS(v) (a BIBD(v,3,1)) has cop number 3.
theorem copNumber_sts {v r : ℕ} (D : BIBD v 3 r) [Fintype D.Point] [Fintype D.Block]
    (hv : 3 < v)
    (hAF : min 3 r ≤ copNumber (incidenceGraph D)) (hFisher : 3 ≤ r) :
    copNumber (incidenceGraph D) = 3 :=
  theoremQ D (by omega) hv hAF hFisher

-- Corollary: every affine plane AG(2,q) (a BIBD(q²,q,1), point degree q+1)
-- has cop number q.
theorem copNumber_ag {q : ℕ} (D : BIBD (q ^ 2) q (q + 1))
    [Fintype D.Point] [Fintype D.Block] (hq : 2 ≤ q) (hqv : q < q ^ 2)
    (hAF : min q (q + 1) ≤ copNumber (incidenceGraph D))
    (hFisher : q ≤ q + 1) :
    copNumber (incidenceGraph D) = q :=
  theoremQ D hq hqv hAF hFisher

-- The reserve is necessary: moving ALL cops in round 1 fails. On STS(9), with
-- the cops placed on the points of a block B₀ and the robber at a point y
-- outside B₀ (adjacent to no cop), every all-move round-1 reply C' leaves a
-- robber reply y' (stay, or step along an edge) from which the cops cannot
-- force capture in one further round. The source note proves this generally
-- (at a point the robber has r − k ≥ 1 safe blocks) with an explicit STS(9)
-- escape (B₀ = line x = 0, y = (1,0), robber flees to line x = 1 then (1,1),
-- safe against all 64 round-2 cop replies).
theorem sts9_reserveNecessary (D : BIBD 9 3 4)
    [Fintype D.Point] [Fintype D.Block]
    (C₀ : Fin 3 → D.Point ⊕ D.Block)
    (hBlock : ∃ B₀ : D.Block, ∀ i, ∃ p : D.Point, C₀ i = Sum.inl p ∧ D.inc p B₀)
    (y : D.Point ⊕ D.Block)
    (hy : ∀ i, ¬ (incidenceGraph D).Adj (C₀ i) y)
    (C' : Fin 3 → D.Point ⊕ D.Block)
    (hMove : ∀ i, C' i = C₀ i ∨ (incidenceGraph D).Adj (C₀ i) (C' i))
    (hAll : ∀ i, C' i ≠ C₀ i) :
    ∃ y' : D.Point ⊕ D.Block,
      (y' = y ∨ (incidenceGraph D).Adj y y') ∧
      ¬ CopsWinFrom (incidenceGraph D) ⟨C', y'⟩ 1 := by
  -- Step-3 proof: the escape is a block `B` off the cops' range.
  -- Every cop of `C'` sits on a block (all cops moved from points),
  -- so no cop can move onto a block off the range; and a block's
  -- closed neighbourhood has `1 + 3 = 4` vertices, more than the
  -- 3 cops, so some vertex of it is off every cop reply. For a point
  -- robber `p`, such a block exists because the 4 blocks through `p`
  -- outnumber the 3 cops; for a block robber `B` itself, `B` is off
  -- the range by `hy`.
  classical
  have hAdj : ∀ i, (incidenceGraph D).Adj (C₀ i) (C' i) := by
    intro i
    rcases hMove i with hEq | hA
    · exact absurd hEq (hAll i)
    · exact hA
  -- Every cop of `C'` sits on a block: a cop at a point of `B₀` can
  -- only move to an adjacent block, and it did move.
  have hBlocks : ∀ i, ∃ B : D.Block, C' i = Sum.inr B := by
    intro i
    obtain ⟨B₀, hB₀⟩ := hBlock
    obtain ⟨p, hpC, _hpB⟩ := hB₀ i
    have hAi := hAdj i
    rw [hpC] at hAi
    cases hCi : C' i with
    | inl q =>
      have hAi' : (incidenceGraph D).Adj (Sum.inl p) (Sum.inl q) := hCi ▸ hAi
      exact False.elim hAi'
    | inr B => exact ⟨B, rfl⟩
  -- The neighbourhood of a block has exactly its 3 points.
  have hnb_card : ∀ B : D.Block,
      ((incidenceGraph D).neighborFinset (Sum.inr B)).card = 3 := by
    intro B
    have hset : (incidenceGraph D).neighborFinset (Sum.inr B) =
        (Set.toFinset {p : D.Point | D.inc p B}).image Sum.inl := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Set.mem_toFinset]
      constructor
      · intro hadj
        cases w with
        | inl p => exact ⟨p, hadj, rfl⟩
        | inr C => exact False.elim hadj
      · rintro ⟨p, hp, rfl⟩
        exact hp
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective,
      Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact D.blockCard B
  -- Key lemma: from a block off the cops' range, the cops cannot
  -- force capture in one more round.
  have hnotwin : ∀ B : D.Block, Sum.inr B ∉ Set.range C' →
      ¬ CopsWinFrom (incidenceGraph D) ⟨C', Sum.inr B⟩ 1 := by
    intro B hBnr hwin
    cases hwin with
    | stepCapture C'' hMove'' hCap =>
      obtain ⟨j, hj⟩ := hCap
      rcases hMove'' j with hEq | hA
      · -- `C'' j = C' j` and `C'' j = inr B`, so `C' j = inr B`.
        exact hBnr ⟨j, hEq.symm.trans hj⟩
      · obtain ⟨Bj, hBj⟩ := hBlocks j
        have hA' : (incidenceGraph D).Adj (C' j) (C'' j) := hA
        have hCj : C'' j = Sum.inr B := hj
        rw [hBj, hCj] at hA'
        exact hA'
    | stepReply C'' _hMove'' hWin'' =>
      -- Some vertex of `{B} ∪ N(B)` (4 vertices) is off the reply.
      have hex : ∃ r', (r' = Sum.inr B ∨ (incidenceGraph D).Adj (Sum.inr B) r') ∧
          r' ∉ Set.range C'' := by
        by_contra hcon
        push_neg at hcon
        have hsub : insert (Sum.inr B)
            ((incidenceGraph D).neighborFinset (Sum.inr B))
            ⊆ Finset.univ.image C'' := by
          intro w hw
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rcases hw with hwr | hadj
          · obtain ⟨i, hi⟩ := hcon w (Or.inl hwr)
            exact ⟨i, hi⟩
          · obtain ⟨i, hi⟩ := hcon w (Or.inr hadj)
            exact ⟨i, hi⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem
          (SimpleGraph.notMem_neighborFinset_self _ _), hnb_card B] at hcard
        have himg : (Finset.univ.image C'').card ≤ 3 := by
          calc (Finset.univ.image C'').card ≤ Finset.univ.card :=
                Finset.card_image_le
            _ = 3 := by simp
        omega
      obtain ⟨r', hr'mem, hr'nr⟩ := hex
      have h0 := hWin'' r' hr'mem hr'nr
      cases h0 with
      | captured hcap => exact hr'nr hcap
  -- Choose the fleeing vertex according to `y`.
  cases y with
  | inl p =>
    -- A block through `p` off the cops' range exists: 4 blocks, ≤ 3 cops.
    have hfin : (Set.toFinset {B : D.Block | D.inc p B}).card = 4 := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact D.pointCard p
    have hexB : ∃ B : D.Block, D.inc p B ∧ Sum.inr B ∉ Set.range C' := by
      by_contra hcon
      push_neg at hcon
      have hsub : (Set.toFinset {B : D.Block | D.inc p B}).image Sum.inr
          ⊆ Finset.univ.image C' := by
        intro w hw
        simp only [Finset.mem_image] at hw
        obtain ⟨B, hB, rfl⟩ := hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        obtain ⟨i, hi⟩ := hcon B (Set.mem_toFinset.mp hB)
        exact ⟨i, hi⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inr_injective, hfin] at hcard
      have himg : (Finset.univ.image C').card ≤ 3 := by
        calc (Finset.univ.image C').card ≤ Finset.univ.card :=
              Finset.card_image_le
          _ = 3 := by simp
      omega
    obtain ⟨B, hBp, hBnr⟩ := hexB
    exact ⟨Sum.inr B, Or.inr hBp, hnotwin B hBnr⟩
  | inr B =>
    have hBnr : Sum.inr B ∉ Set.range C' := by
      rintro ⟨i, hi⟩
      obtain ⟨B₀, hB₀⟩ := hBlock
      obtain ⟨p, hpC, _hpB⟩ := hB₀ i
      have hAi := hAdj i
      rw [hpC, hi] at hAi
      exact hy i (by rw [hpC]; exact hAi)
    exact ⟨Sum.inr B, Or.inl rfl, hnotwin B hBnr⟩
