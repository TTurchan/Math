import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

/- Blow-up lemma (Meyniel programme, rank 68).
   Source: `meyniel/analysis-meyniel-expander.md` §§2.6, 5.2 (lemma proved
   in WS4 §3b; c(G[K_t]) = c(G) is WS2 §5.3).
   For every graph G and t ≥ 1, β(G[K_t]) = β(G) and β(G[K̄_t]) = β(G),
   and c(G[K_t]) = c(G) and c(G[K̄_t]) = c(G); since n multiplies by t
   while c is unchanged, c/√n falls by √t under any blow-up.
   First missing lemma / framework: a cop-number game framework in
   Mathlib (c is carried here as an opaque quantity whose game definition
   is step-2 work); the expansion β is defined concretely below via
   ball ratios. The lexicographic product itself is defined here.
   Status: Mathlib DRAFT — written, NOT compiled. Bug-fixing is step 2. -/

open Classical

namespace Meyniel

open Finset

/- A finite simple graph, minimally: a vertex type with a Fintype
   instance, a symmetric irreflexive adjacency relation. -/
structure FinGraph where
  V : Type*
  Adj : V → V → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  irrefl : ∀ v, ¬ Adj v v
  fintypeV : Fintype V

attribute [instance] FinGraph.fintypeV

/- Number of vertices. -/
noncomputable def card (G : FinGraph) : ℕ := Fintype.card G.V

/- The 1-ball of S: S together with all neighbours of points of S. -/
noncomputable def ball (G : FinGraph) (S : Finset G.V) : Finset G.V :=
  S.filter (fun _ => True) ∪
    Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

/-- The vertex expansion β(G): the infimum, over nonempty S with
    |S| ≤ n/2, of |B(S,1)|/|S| − 1. (The set of ratios is finite, so the
    infimum is attained; the sInf form is the direct transcription.) -/
noncomputable def expansion (G : FinGraph) : ℝ :=
  sInf { r : ℝ | ∃ S : Finset G.V, S.Nonempty ∧ S.card ≤ card G / 2 ∧
    r = ((ball G S).card : ℝ) / S.card - 1 }

/-- The cop number c(G). The cops-and-robbers game definition is step-2
    work; `copNumber` is carried as an opaque quantity here so the four
    equalities can be stated now. -/
opaque copNumber : FinGraph → ℕ

/- The lexicographic product G[H]: vertices are pairs (u, x); (u, x) is
   adjacent to (v, y) iff u is adjacent to v in G, or u = v and x is
   adjacent to y in H. (Each vertex of G is replaced by a copy of H;
   copies of adjacent vertices are fully joined.) -/
def lexProd (G H : FinGraph) : FinGraph where
  V := G.V × H.V
  Adj := fun p q => G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := by
    intro u v h
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨h1.symm, H.symm h2⟩
  irrefl := by
    intro v h
    rcases h with h | ⟨_, h2⟩
    · exact G.irrefl v.1 h
    · exact H.irrefl v.2 h2
  fintypeV := inferInstance

/- The t-clique K_t and the t-independent set K̄_t, as finite graphs on
   `Fin t`. -/
def completeGraph (t : ℕ) : FinGraph where
  V := Fin t
  Adj := fun u v => u ≠ v
  symm := by intro u v h; exact Ne.symm h
  irrefl := by intro v h; exact h rfl
  fintypeV := inferInstance

def emptyGraph (t : ℕ) : FinGraph where
  V := Fin t
  Adj := fun _ _ => False
  symm := by intro u v h; exact h.elim
  irrefl := by intro v h; exact h
  fintypeV := inferInstance

/- Blow-up by a clique / by an independent set. -/
abbrev blowUpClique (G : FinGraph) (t : ℕ) : FinGraph := lexProd G (completeGraph t)
abbrev blowUpIndep (G : FinGraph) (t : ℕ) : FinGraph := lexProd G (emptyGraph t)

/-- Vertex count multiplies by t under blow-up. -/
theorem card_lexProd (G H : FinGraph) :
    card (lexProd G H) = card G * card H := by
  -- Step-3 proof: the vertex type of the product is the product type.
  show Fintype.card (G.V × H.V) = Fintype.card G.V * Fintype.card H.V
  exact Fintype.card_prod G.V H.V

/- β is invariant under clique blow-up (WS4 §3b: |B(S,1)| = t·|B(T,1)|
   with T the projection, |S| ≤ t|T|, equality for full fibres).
   FALSE as stated (step 3): for `G = K₁`, `t = 2`, `card G / 2 = 0`,
   so no `S` is admissible and `expansion K₁ = sInf ∅ = 0`; but
   `K₁[K₂] = K₂`, whose only admissible sets are singletons with
   `|B(S,1)| = 2`, so the ratio set is `{1}` and
   `expansion (K₁[K₂]) = 1 ≠ 0`. See the machine-checked
   `expansion_blowUpClique_counterexample` below; the `sorry` here is
   left in place. -/
theorem expansion_blowUpClique (G : FinGraph) (t : ℕ) (ht : 1 ≤ t) :
    expansion (blowUpClique G t) = expansion G := by
  -- TODO (step 2): the note's proof: fibres are either entirely in
  -- B(S,1) or entirely out; formalise via the projection T and the
  -- fibre-counting identities for `ball`.
  -- NOTE (step 3): FALSE as stated — see
  -- `expansion_blowUpClique_counterexample` below. (The note's claim
  -- needs an extra hypothesis, e.g. `2 ≤ card G`, or a different
  -- expansion convention for the empty ratio set.)
  sorry

/- Machine-checked counterexample to `expansion_blowUpClique`:
   `expansion (K₁[K₂]) = 1` while `expansion K₁ = 0`. -/
theorem expansion_blowUpClique_counterexample :
    ¬ ∀ (G : FinGraph.{0}) (t : ℕ), 1 ≤ t →
      expansion (blowUpClique G t) = expansion G := by
  -- Adjacency in `K₁[K₂] = K₂`: two vertices are adjacent iff distinct.
  have hadj : ∀ x y : Fin 1 × Fin 2,
      (blowUpClique (completeGraph 1) 2).Adj x y ↔ x ≠ y := by
    intro ⟨a, b⟩ ⟨c, d⟩
    have hac : a = c := Subsingleton.elim a c
    constructor
    · intro h
      rcases h with h | ⟨-, h2⟩
      · exact absurd hac h
      · intro hEq
        rw [Prod.mk.injEq] at hEq
        exact h2 hEq.2
    · intro h
      refine Or.inr ⟨hac, ?_⟩
      intro hbd
      apply h
      exact Prod.ext hac hbd
  -- Every 1-ball in `K₁[K₂]` is the whole vertex set.
  have hball : ∀ x : Fin 1 × Fin 2,
      ball (blowUpClique (completeGraph 1) 2) {x} = Finset.univ := by
    intro x
    ext v
    simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      by_cases h : v = x
      · exact Or.inl ⟨Finset.mem_singleton.mpr h, trivial⟩
      · refine Or.inr ⟨x, Finset.mem_singleton_self x, ?_⟩
        exact (hadj x v).mpr (fun hEq => h hEq.symm)
  -- The same, stated over the graph's own vertex type (needed so that
  -- `rw` can match the singleton's element type syntactically).
  have hballV : ∀ x : (blowUpClique (completeGraph 1) 2).V,
      ball (blowUpClique (completeGraph 1) 2) {x} = Finset.univ :=
    fun x => hball x
  have hcard2 : card (blowUpClique (completeGraph 1) 2) = 2 := by
    show Fintype.card (Fin 1 × Fin 2) = 2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have huc : (Finset.univ : Finset (Fin 1 × Fin 2)).card = 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hucV : (Finset.univ : Finset (blowUpClique (completeGraph 1) 2).V).card = 2 :=
    huc
  -- `expansion K₁ = 0`: the ratio set is empty (`card K₁ / 2 = 0`).
  have hexp1 : expansion (completeGraph 1) = 0 := by
    have hset : {r : ℝ | ∃ S : Finset (completeGraph 1).V, S.Nonempty ∧
        S.card ≤ card (completeGraph 1) / 2 ∧
        r = ((ball (completeGraph 1) S).card : ℝ) / S.card - 1} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨S, hSne, hScard, -⟩ := hr
      have h1 : card (completeGraph 1) = 1 := Fintype.card_fin 1
      rw [h1] at hScard
      have h2 : 0 < S.card := Finset.card_pos.mpr hSne
      omega
    unfold expansion
    rw [hset, Real.sInf_empty]
  -- `expansion (K₁[K₂]) = 1`: the ratio set is `{1}`.
  have hexp2 : expansion (blowUpClique (completeGraph 1) 2) = 1 := by
    have hset : {r : ℝ | ∃ S : Finset (blowUpClique (completeGraph 1) 2).V,
        S.Nonempty ∧ S.card ≤ card (blowUpClique (completeGraph 1) 2) / 2 ∧
        r = ((ball (blowUpClique (completeGraph 1) 2) S).card : ℝ) / S.card - 1}
        = {1} := by
      ext r
      constructor
      · intro hr
        obtain ⟨S, hSne, hScard, hrEq⟩ := hr
        rw [hcard2] at hScard
        have hS1 : S.card = 1 := by
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS1
        rw [hx, hballV, Finset.card_singleton, hucV] at hrEq
        rw [Set.mem_singleton_iff, hrEq]
        norm_num
      · intro hr
        rw [Set.mem_singleton_iff] at hr
        subst hr
        -- The witness point, typed as a vertex of the blow-up graph
        -- (a bare `(0, 0)` would elaborate its numerals at the
        -- unfolded vertex type and break `rw` matching).
        set x0 : (blowUpClique (completeGraph 1) 2).V :=
          ((0 : Fin 1), (0 : Fin 2)) with hx0def
        refine ⟨{x0}, ⟨x0, by simp⟩, ?_, ?_⟩
        · rw [hcard2]
          simp
        · rw [hballV, Finset.card_singleton, hucV]
          norm_num
    unfold expansion
    rw [hset, csInf_singleton]
  intro h
  have h2 := h (completeGraph 1) 2 (by norm_num)
  rw [hexp2, hexp1] at h2
  exact one_ne_zero h2

/- β is invariant under independent blow-up (WS4 §3b: |B(S,1)| =
   t|B_G(T,1)| − D₀, |S| = t|T| − D, D₀ ≤ D). -/
theorem expansion_blowUpIndep (G : FinGraph) (t : ℕ) (ht : 1 ≤ t) :
    expansion (blowUpIndep G t) = expansion G := by
  -- TODO (step 2): the note's proof with the missing-copy counts D, D₀;
  -- needs the `ball` identities for the independent blow-up.
  sorry

/- c is invariant under clique blow-up (WS2 §5.3). -/
theorem copNumber_blowUpClique (G : FinGraph) (t : ℕ) (ht : 1 ≤ t) :
    copNumber (blowUpClique G t) = copNumber G := by
  -- TODO (step 2): needs the cop-number game definition (the opaque
  -- `copNumber` must be replaced by the game) and the strategy
  -- transfer between G and G[K_t] in both directions.
  sorry

/- c is invariant under independent blow-up (measured in WS4 §3b:
   C₅ ×2: c = 2; Petersen ×2: c = 3; PG(2,2) ×2: c = 3). -/
theorem copNumber_blowUpIndep (G : FinGraph) (t : ℕ) (ht : 1 ≤ t) :
    copNumber (blowUpIndep G t) = copNumber G := by
  -- TODO (step 2): as above; the strategy transfer for the independent
  -- blow-up (cops on distinct copies of the same vertex are
  -- interchangeable).
  sorry

/- Corollary: since n multiplies by t while c is unchanged, c/√n falls
   by √t under any blow-up. Stated as a real identity, from the two
   equalities and the vertex-count multiplication. -/
theorem copRatio_blowUp (G : FinGraph) (t : ℕ) (ht : 1 ≤ t)
    (hc : copNumber (blowUpClique G t) = copNumber G)
    (hn : card (blowUpClique G t) = t * card G)
    (hG : 0 < card G) :
    (copNumber (blowUpClique G t) : ℝ) /
        Real.sqrt (card (blowUpClique G t) : ℝ)
      = ((copNumber G : ℝ) / Real.sqrt (card G : ℝ)) / Real.sqrt t := by
  -- Step-3 proof: rewrite with `hc` and `hn`, then `Real.sqrt_mul`
  -- (needs `(t : ℝ) ≥ 0`) and division algebra.
  rw [hc, hn, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg t), div_div,
    mul_comm (Real.sqrt (t : ℝ))]

/- OPEN (not a theorem): whether β(G[H]) ≥ β(G) holds for a general
   fibre graph H. The note leaves this open (Heawood[C₅], n = 70, has
   c = 3 and β ≥ 4/7 by case split, but no general claim). Do NOT state
   it as a theorem until it is proved. -/

end Meyniel
