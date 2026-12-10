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
   copies of adjacent vertices are fully joined.)
   Marked `@[reducible]` so that `(lexProd G H).V` unfolds to `G.V × H.V`
   at reducible transparency: without this, terms mixing the vertex type
   `(blowUpClique G t).V` with `G.V × Fin t` are only well-typed at
   default transparency, and `rw`/`simp` matching fails on them. -/
@[reducible]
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
   `Fin t`. `completeGraph` is `@[reducible]` for the same reason as
   `lexProd` above: `(completeGraph t).V` must unfold to `Fin t`. -/
@[reducible]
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

/- Adjacency in the clique blow-up, unfolded: pairs are adjacent iff
   their G-coordinates are adjacent, or they share a G-coordinate and
   differ in the fibre (the fibre is a clique). -/
theorem adj_blowUpClique (G : FinGraph) (t : ℕ) (p q : (blowUpClique G t).V) :
    (blowUpClique G t).Adj p q ↔ G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) :=
  Iff.rfl

/- The 1-ball in the clique blow-up: fibres are either entirely in or
   entirely out, so `B(S,1)` is the product of the projected ball with
   the full fibre. -/
theorem ball_blowUpClique (G : FinGraph) (t : ℕ)
    (S : Finset (blowUpClique G t).V) :
    ball (blowUpClique G t) S =
      ball G (S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin t)) := by
  -- Keep the test point opaque: destructuring it as a pair would
  -- ascribe it the product type `G.V × Fin t`, while the finsets live
  -- over `(blowUpClique G t).V`, and `simp`'s membership lemmas then
  -- fail to match. The product membership on the right is handled by
  -- the term-level `Finset.mem_product` for the same reason.
  apply Finset.ext
  intro p
  have hL : p ∈ ball (blowUpClique G t) S ↔
      p ∈ S ∨ ∃ w ∈ S, (blowUpClique G t).Adj w p := by
    simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true]
  have hR : p ∈ ball G (S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin t)) ↔
      p.1 ∈ ball G (S.image Prod.fst) := by
    constructor
    · intro h
      exact (Finset.mem_product.mp h).1
    · intro h
      exact Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩
  rw [hL, hR]
  -- NOTE: the `rw` above needs the reducible `lexProd`/`completeGraph`
  -- (see their doc comments); without it the mixed vertex types break
  -- matching. If this `rw` ever fails again, replace it by
  -- `refine hL.trans (hR.symm.trans ?_)`.
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    and_true, Finset.mem_image]
  constructor
  · rintro (hS | ⟨w, hS, hadj⟩)
    · exact Or.inl ⟨p, hS, rfl⟩
    · rcases (adj_blowUpClique G t w p).mp hadj with h | ⟨h1, -⟩
      · exact Or.inr ⟨w.1, ⟨w, hS, rfl⟩, h⟩
      · exact Or.inl ⟨w, hS, h1⟩
  · rintro (⟨w, hS, hwu⟩ | ⟨v, ⟨w, hS, hvw⟩, hadj⟩)
    · by_cases hij : p.2 = w.2
      · have hpw : p = w := Prod.ext hwu.symm hij
        rw [hpw]; exact Or.inl hS
      · exact Or.inr ⟨w, hS,
          (adj_blowUpClique G t w p).mpr
            (Or.inr ⟨hwu, fun h => hij h.symm⟩)⟩
    · have hadj' : G.Adj w.1 p.1 := by rw [hvw]; exact hadj
      exact Or.inr ⟨w, hS,
        (adj_blowUpClique G t w p).mpr (Or.inl hadj')⟩

/- Every set is contained in its own 1-ball. -/
theorem subset_ball (G : FinGraph) (S : Finset G.V) : S ⊆ ball G S :=
  fun v hv => Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨hv, trivial⟩)

/- The 1-ball is monotone in the set. -/
theorem ball_mono (G : FinGraph) {A B : Finset G.V} (hAB : A ⊆ B) :
    (ball G A).card ≤ (ball G B).card := by
  apply Finset.card_le_card
  intro v hv
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    and_true] at hv ⊢
  rcases hv with hv | ⟨u, huA, hadj⟩
  · exact Or.inl (hAB hv)
  · exact Or.inr ⟨u, hAB huA, hadj⟩

/- β is invariant under clique blow-up (WS4 §3b: |B(S,1)| = t·|B(T,1)|
   with T the projection, |S| ≤ t|T|, equality for full fibres).
   REPAIRED (step 4): the claim as originally stated (only `1 ≤ t`) is
   FALSE — see `expansion_blowUpClique_counterexample` below (G = K₁,
   t = 2: `expansion K₁ = sInf ∅ = 0` but `expansion (K₁[K₂]) = 1`).
   Moreover `2 ≤ card G` alone does NOT repair it: for G = K₃, t = 2,
   `expansion K₃ = 2` (only singletons admissible, |B| = 3) while
   `K₃[K₂] = K₆` has `expansion = 1` (admissible |S| ≤ 3, ratio
   `6/3 − 1 = 1`). In general the largest full-fibre set has size
   `t·(n/2)`, but admissible sets in the blow-up may have size up to
   `(tn)/2`, and `(tn)/2 > t·(n/2)` exactly when `n` is odd and `t ≥ 2`
   (for complete graphs this gap is sharp). The repair is therefore the
   parity hypothesis `Even (card G)` (together with `2 ≤ card G`, so the
   ratio sets are nonempty): then `t·(n/2) = (tn)/2`, and the proof
   below goes through. Proof outline: for S in the blow-up with
   projection T, the 1-ball of S is the full fibre product of the 1-ball
   of T, so |B(S,1)| = t·|B(T,1)| and |S| ≤ t·|T|. If |T| ≤ n/2, the
   ratio of S is at least the ratio of T. If |T| > n/2, take
   T₀ ⊆ T with |T₀| = n/2 (possible since n/2 ≥ 1); then
   |B(T₀,1)| ≤ |B(T,1)| and |S| ≤ (tn)/2 = t·(n/2), so the ratio of
   T₀ is at most the ratio of S. Hence the two ratio sets have the
   same infimum, via `csInf_le_csInf` and `le_csInf`. -/

theorem mem_ball {G : FinGraph} {S : Finset G.V} {v : G.V} :
    v ∈ ball G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; rcases h with ⟨h, -⟩ | h; exact Or.inl h; exact Or.inr h
  · intro h; rcases h with h | h; exact Or.inl ⟨h, trivial⟩; exact Or.inr h

theorem ball_subset {G : FinGraph} {S T : Finset G.V} (h : S ⊆ T) :
    ball G S ⊆ ball G T := by
  intro v hv
  rw [mem_ball] at hv ⊢
  rcases hv with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hadj⟩

theorem self_subset_ball {G : FinGraph} (S : Finset G.V) : S ⊆ ball G S := by
  intro v hv; rw [mem_ball]; exact Or.inl hv

theorem ball_blowUp (G : FinGraph) (t : ℕ) (S : Finset (blowUpClique G t).V) :
    ball (blowUpClique G t) S = (ball G (S.image Prod.fst)) ×ˢ Finset.univ := by
  ext x
  constructor
  · intro hx
    rw [mem_ball] at hx
    apply Finset.mem_product.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_ball]
    rcases hx with h | ⟨u, hmem, hadj⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    · have hadj' : G.Adj (Prod.fst u) (Prod.fst x) ∨
          (Prod.fst u = Prod.fst x ∧ (completeGraph t).Adj (Prod.snd u) (Prod.snd x)) := hadj
      rcases hadj' with hadj1 | ⟨huv, hij⟩
      · exact Or.inr ⟨Prod.fst u, Finset.mem_image.mpr ⟨u, hmem, rfl⟩, hadj1⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨u, hmem, huv⟩)
  · intro hx
    obtain ⟨hx1, -⟩ := Finset.mem_product.mp hx
    rw [mem_ball] at hx1
    rw [mem_ball]
    rcases hx1 with h | ⟨u, hu, hadj⟩
    · obtain ⟨w, hmem, huv⟩ := Finset.mem_image.mp h
      have hw1 : Prod.fst w = Prod.fst x := huv
      by_cases hji : Prod.snd x = Prod.snd w
      · have hxw : x = w := Prod.ext hw1.symm hji
        exact Or.inl (hxw ▸ hmem)
      · exact Or.inr ⟨w, hmem, Or.inr ⟨hw1, fun h => hji h.symm⟩⟩
    · obtain ⟨w, hmem, huv⟩ := Finset.mem_image.mp hu
      have hadj' : G.Adj (Prod.fst w) (Prod.fst x) := by rw [huv]; exact hadj
      exact Or.inr ⟨w, hmem, Or.inl hadj'⟩


theorem card_completeGraph (t : ℕ) : card (completeGraph t) = t := by
  show Fintype.card (Fin t) = t
  exact Fintype.card_fin t

theorem card_blowUpClique (G : FinGraph) (t : ℕ) :
    card (blowUpClique G t) = card G * t := by
  rw [blowUpClique, card_lexProd, card_completeGraph]

theorem card_ball_blowUp (G : FinGraph) (t : ℕ) (S : Finset (blowUpClique G t).V) :
    (ball (blowUpClique G t) S).card = t * (ball G (S.image Prod.fst)).card := by
  calc (ball (blowUpClique G t) S).card
      = ((ball G (S.image Prod.fst)) ×ˢ Finset.univ).card :=
        congrArg Finset.card (ball_blowUp G t S)
    _ = (ball G (S.image Prod.fst)).card * (Finset.univ : Finset (Fin t)).card :=
        Finset.card_product _ _
    _ = (ball G (S.image Prod.fst)).card * t :=
        congrArg _ (by rw [Finset.card_univ, Fintype.card_fin])
    _ = t * (ball G (S.image Prod.fst)).card := mul_comm _ _

theorem card_le_of_image (G : FinGraph) (t : ℕ) (S : Finset (blowUpClique G t).V) :
    S.card ≤ t * (S.image Prod.fst).card := by
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ Finset.univ := by
    intro x hx
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_univ _⟩
  calc S.card ≤ ((S.image Prod.fst) ×ˢ Finset.univ).card := Finset.card_le_card hsub
    _ = (S.image Prod.fst).card * (Finset.univ : Finset (Fin t)).card :=
        Finset.card_product _ _
    _ = (S.image Prod.fst).card * t :=
        congrArg _ (by rw [Finset.card_univ, Fintype.card_fin])
    _ = t * (S.image Prod.fst).card := mul_comm _ _

/-- The set of ball ratios whose infimum is the expansion `β(G)`. -/
noncomputable def ratioSet (G : FinGraph) : Set ℝ :=
  {r : ℝ | ∃ S : Finset G.V, S.Nonempty ∧ S.card ≤ card G / 2 ∧
    r = ((ball G S).card : ℝ) / S.card - 1}

theorem div_ratio_le {b1 b2 s1 s2 t : ℕ} (h1 : b1 ≤ b2) (h2 : s1 ≤ t * s2)
    (hs1 : 0 < s1) (hs2 : 0 < s2) :
    (b1 : ℝ) / s2 ≤ (t * b2 : ℝ) / s1 := by
  have hs1' : (0 : ℝ) < s1 := by exact_mod_cast hs1
  have hs2' : (0 : ℝ) < s2 := by exact_mod_cast hs2
  rw [div_le_iff₀ hs2', div_mul_eq_mul_div, le_div_iff₀ hs1']
  have h2' : (s1 : ℝ) ≤ t * s2 := by exact_mod_cast h2
  have h1' : (b1 : ℝ) ≤ b2 := by exact_mod_cast h1
  calc (b1 : ℝ) * s1 ≤ (b2 : ℝ) * (t * s2) :=
        mul_le_mul h1' h2' (by positivity) (by exact_mod_cast Nat.zero_le b2)
    _ = (t * b2 : ℝ) * s2 := by ring

theorem ratio_nonneg {G : FinGraph} {S : Finset G.V} (hne : S.Nonempty) :
    0 ≤ ((ball G S).card : ℝ) / S.card - 1 := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have hle : S.card ≤ (ball G S).card := Finset.card_le_card (self_subset_ball S)
  have h1 : (1 : ℝ) ≤ ((ball G S).card : ℝ) / S.card := by
    rw [one_le_div (by exact_mod_cast hpos)]
    exact_mod_cast hle
  linarith

theorem ratioSet_bddBelow_expansion (G : FinGraph) : BddBelow (ratioSet G) := by
  refine ⟨0, ?_⟩
  intro r hr
  obtain ⟨S, hSne, -, hrEq⟩ := hr
  rw [hrEq]
  exact ratio_nonneg hSne

theorem ratioSet_nonempty_expansion (G : FinGraph) (h2 : 2 ≤ card G) :
    (ratioSet G).Nonempty := by
  have hneV : Nonempty G.V := by
    have hpos : 0 < card G := by omega
    exact Fintype.card_pos_iff.mp hpos
  obtain ⟨v0⟩ := hneV
  refine ⟨((ball G {v0}).card : ℝ) - 1, ?_⟩
  refine ⟨{v0}, ⟨v0, Finset.mem_singleton_self v0⟩, ?_, ?_⟩
  · rw [Finset.card_singleton]
    omega
  · rw [Finset.card_singleton]
    simp only [Nat.cast_one, div_one]

theorem expansion_blowUpClique_subset (G : FinGraph) (t : ℕ) (ht : 1 ≤ t)
    (h2 : 2 ≤ card G) (hEven : Even (card G)) :
    ratioSet G ⊆ ratioSet (blowUpClique G t) := by
  intro r hr
  obtain ⟨T, hTne, hTle, hrEq⟩ := hr
  obtain ⟨m, hm⟩ := hEven
  have hm1 : 1 ≤ m := by omega
  have hdiv : card G / 2 = m := by omega
  have hcard' : card (blowUpClique G t) = t * card G := by
    rw [card_blowUpClique, mul_comm]
  have hcard'div : card (blowUpClique G t) / 2 = t * m := by
    rw [hcard', hm, show t * (m + m) = (t * m) * 2 by ring]
    exact Nat.mul_div_left (t * m) (by norm_num)
  have hTm : T.card ≤ m := by rw [hdiv] at hTle; exact hTle
  have hTpos : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hTne).ne'
  have ht' : (t : ℝ) ≠ 0 := by
    have h0 : (0 : ℝ) < t := by exact_mod_cast ht
    exact ne_of_gt h0
  have huniv : (Finset.univ : Finset (completeGraph t).V).Nonempty :=
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  have hcardS : (T ×ˢ (Finset.univ : Finset (completeGraph t).V)).card = t * T.card := by
    calc (T ×ˢ (Finset.univ : Finset (completeGraph t).V)).card
        = T.card * (Finset.univ : Finset (completeGraph t).V).card :=
          Finset.card_product _ _
      _ = T.card * t :=
        congrArg _ (by rw [Finset.card_univ]; exact Fintype.card_fin t)
      _ = t * T.card := mul_comm _ _
  have hballc : (ball (blowUpClique G t) (T ×ˢ Finset.univ)).card
      = t * (ball G T).card :=
    (card_ball_blowUp G t (T ×ˢ Finset.univ)).trans
      (congrArg (fun B => t * (ball G B).card) (Finset.product_image_fst huniv))
  have hratio : ((ball (blowUpClique G t) (T ×ˢ Finset.univ)).card : ℝ)
      / (T ×ˢ (Finset.univ : Finset (completeGraph t).V)).card - 1 = ((ball G T).card : ℝ) / T.card - 1 := by
    have h1 : ((ball (blowUpClique G t) (T ×ˢ Finset.univ)).card : ℝ)
        = (t : ℝ) * ((ball G T).card : ℝ) := by exact_mod_cast hballc
    have h2 : ((T ×ˢ (Finset.univ : Finset (completeGraph t).V)).card : ℝ)
        = (t : ℝ) * (T.card : ℝ) := by exact_mod_cast hcardS
    rw [h1, h2, mul_div_mul_left _ _ ht']
  refine ⟨T ×ˢ Finset.univ, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hTne
    exact ⟨(v, ⟨0, ht⟩), Finset.mk_mem_product hv (Finset.mem_univ _)⟩
  · calc (T ×ˢ Finset.univ).card = t * T.card := hcardS
      _ ≤ t * m := Nat.mul_le_mul_left t hTm
      _ = card (blowUpClique G t) / 2 := hcard'div.symm
  · exact hrEq.trans hratio.symm

theorem expansion_blowUpClique_sInf_le (G : FinGraph) (t : ℕ)
    (h2 : 2 ≤ card G) (hEven : Even (card G)) :
    ∀ r ∈ ratioSet (blowUpClique G t), sInf (ratioSet G) ≤ r := by
  intro r hr
  obtain ⟨S, hSne, hSle, hrEq⟩ := hr
  obtain ⟨m, hm⟩ := hEven
  have hm1 : 1 ≤ m := by omega
  have hdiv : card G / 2 = m := by omega
  have hcard'div : card (blowUpClique G t) / 2 = t * m := by
    have hcard' : card (blowUpClique G t) = t * card G := by
      rw [card_blowUpClique, mul_comm]
    rw [hcard', hm, show t * (m + m) = (t * m) * 2 by ring]
    exact Nat.mul_div_left (t * m) (by norm_num)
  obtain ⟨T, hTdef⟩ : ∃ T : Finset G.V, T = S.image Prod.fst := ⟨_, rfl⟩
  have hTne : T.Nonempty := by
    rw [hTdef]
    exact hSne.image Prod.fst
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
  have hballc : (ball (blowUpClique G t) S).card = t * (ball G T).card := by
    rw [hTdef]
    exact card_ball_blowUp G t S
  have hballcR : ((ball (blowUpClique G t) S).card : ℝ)
      = (t : ℝ) * ((ball G T).card : ℝ) := by exact_mod_cast hballc
  have hSc : S.card ≤ t * T.card := by
    rw [hTdef]
    exact card_le_of_image G t S
  have hSle' : S.card ≤ t * m := by
    rw [hcard'div] at hSle
    exact hSle
  by_cases hTle : T.card ≤ m
  · have hTle' : T.card ≤ card G / 2 := by omega
    have hrT : ((ball G T).card : ℝ) / T.card - 1 ∈ ratioSet G := by
      show ∃ S : Finset G.V, S.Nonempty ∧ S.card ≤ card G / 2 ∧
        ((ball G T).card : ℝ) / T.card - 1 = ((ball G S).card : ℝ) / S.card - 1
      exact ⟨T, hTne, hTle', rfl⟩
    have hle1 : sInf (ratioSet G) ≤ ((ball G T).card : ℝ) / T.card - 1 :=
      csInf_le (ratioSet_bddBelow_expansion G) hrT
    have hle2 : ((ball G T).card : ℝ) / T.card - 1 ≤ r := by
      rw [hrEq, hballcR]
      have hdivle : ((ball G T).card : ℝ) / T.card
          ≤ (t * (ball G T).card : ℝ) / S.card :=
        div_ratio_le (le_refl (ball G T).card) hSc hSpos hTpos
      exact sub_le_sub_right hdivle 1
    exact hle1.trans hle2
  · push Not at hTle
    obtain ⟨T0, hT0sub, hT0card⟩ :=
      exists_subset_card_eq (show m ≤ T.card by omega)
    have hT0ne : T0.Nonempty := by
      rw [← Finset.card_pos, hT0card]
      omega
    have hT0le' : T0.card ≤ card G / 2 := by omega
    have hrT0 : ((ball G T0).card : ℝ) / T0.card - 1 ∈ ratioSet G := by
      show ∃ S : Finset G.V, S.Nonempty ∧ S.card ≤ card G / 2 ∧
        ((ball G T0).card : ℝ) / T0.card - 1 = ((ball G S).card : ℝ) / S.card - 1
      exact ⟨T0, hT0ne, hT0le', rfl⟩
    have hle1 : sInf (ratioSet G) ≤ ((ball G T0).card : ℝ) / T0.card - 1 :=
      csInf_le (ratioSet_bddBelow_expansion G) hrT0
    have hle2 : ((ball G T0).card : ℝ) / T0.card - 1 ≤ r := by
      rw [hrEq, hT0card, hballcR]
      have hballle : (ball G T0).card ≤ (ball G T).card :=
        Finset.card_le_card (ball_subset hT0sub)
      have hdivle : ((ball G T0).card : ℝ) / m
          ≤ (t * (ball G T).card : ℝ) / S.card :=
        div_ratio_le hballle hSle' hSpos (show 0 < m by omega)
      exact sub_le_sub_right hdivle 1
    exact hle1.trans hle2

theorem expansion_blowUpClique (G : FinGraph) (t : ℕ) (ht : 1 ≤ t)
    (h2 : 2 ≤ card G) (hEven : Even (card G)) :
    expansion (blowUpClique G t) = expansion G := by
  show sInf (ratioSet (blowUpClique G t)) = sInf (ratioSet G)
  apply le_antisymm
  · exact csInf_le_csInf (ratioSet_bddBelow_expansion (blowUpClique G t))
      (ratioSet_nonempty_expansion G h2)
      (expansion_blowUpClique_subset G t ht h2 hEven)
  · exact le_csInf
      (Set.Nonempty.mono (expansion_blowUpClique_subset G t ht h2 hEven)
        (ratioSet_nonempty_expansion G h2))
      (expansion_blowUpClique_sInf_le G t h2 hEven)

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
