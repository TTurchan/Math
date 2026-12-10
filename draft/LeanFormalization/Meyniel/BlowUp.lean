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
   t|B_G(T,1)| − D₀, |S| = t|T| − D, D₀ ≤ D).
   REPAIRED (step 4): the claim as originally stated (only `1 ≤ t`) is
   FALSE — see `expansion_blowUpIndep_counterexample` below (G = K₃,
   t = 2: `expansion K₃ = 2` but `expansion (K₃[K̄₂]) = 1`). As in the
   clique case, the repair is the parity hypothesis `Even (card G)`
   (together with `2 ≤ card G`). -/

theorem card_emptyGraph (t : ℕ) : card (emptyGraph t) = t := by
  show Fintype.card (Fin t) = t
  exact Fintype.card_fin t

theorem card_blowUpIndep (G : FinGraph) (t : ℕ) :
    card (blowUpIndep G t) = card G * t := by
  rw [blowUpIndep, card_lexProd, card_emptyGraph]

/- Adjacency in the independent blow-up: pairs are adjacent iff their
   G-coordinates are adjacent (the fibre is independent, so the
   same-coordinate case never contributes). -/
theorem adj_blowUpIndep (G : FinGraph) (t : ℕ) (p q : (blowUpIndep G t).V) :
    (blowUpIndep G t).Adj p q ↔ G.Adj p.1 q.1 := by
  constructor
  · intro h
    rcases h with h | ⟨-, h⟩
    · exact h
    · exact h.elim
  · intro h
    exact Or.inl h

/- Machine-checked counterexample to `expansion_blowUpIndep` as
   originally stated: `expansion (K₃[K̄₂]) = 1` while `expansion K₃ = 2`
   (`K₃[K̄₂] = K_{2,2,2}`; the 3-set with one vertex from each part has
   1-ball the whole graph, ratio `6/3 − 1 = 1`, while in `K₃` only
   singletons are admissible, ratio `3/1 − 1 = 2`). -/
theorem expansion_blowUpIndep_counterexample :
    ¬ ∀ (G : FinGraph.{0}) (t : ℕ), 1 ≤ t →
      expansion (blowUpIndep G t) = expansion G := by
  -- In `K₃`, every singleton's 1-ball is the whole graph.
  have hball3 : ∀ x : (completeGraph 3).V,
      ball (completeGraph 3) {x} = Finset.univ := by
    intro x
    ext v
    simp only [Finset.mem_univ, iff_true]
    rw [mem_ball]
    by_cases h : v = x
    · exact Or.inl (Finset.mem_singleton.mpr h)
    · exact Or.inr ⟨x, Finset.mem_singleton_self x,
        (show x ≠ v from fun hEq => h hEq.symm)⟩
  have hcard3 : card (completeGraph 3) = 3 := Fintype.card_fin 3
  have huc3 : (Finset.univ : Finset (completeGraph 3).V).card = 3 := by
    rw [Finset.card_univ]; exact Fintype.card_fin 3
  -- `expansion K₃ = 2`: the ratio set is `{2}`.
  have hexp3 : expansion (completeGraph 3) = 2 := by
    have hset : {r : ℝ | ∃ S : Finset (completeGraph 3).V, S.Nonempty ∧
        S.card ≤ card (completeGraph 3) / 2 ∧
        r = ((ball (completeGraph 3) S).card : ℝ) / S.card - 1} = {2} := by
      ext r
      constructor
      · intro hr
        obtain ⟨S, hSne, hScard, hrEq⟩ := hr
        rw [hcard3] at hScard
        have hS1 : S.card = 1 := by
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS1
        rw [hx, hball3, Finset.card_singleton, huc3] at hrEq
        rw [Set.mem_singleton_iff, hrEq]
        norm_num
      · intro hr
        rw [Set.mem_singleton_iff] at hr
        subst hr
        refine ⟨{⟨0, by norm_num⟩}, ⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩
        · rw [Finset.card_singleton, hcard3]
        · rw [hball3, Finset.card_singleton, huc3]
          norm_num
    unfold expansion
    rw [hset, csInf_singleton]
  -- `1 ∈ ratioSet (K₃[K̄₂])`, witnessed by one copy of each vertex.
  have hmem1 : (1 : ℝ) ∈ ratioSet (blowUpIndep (completeGraph 3) 2) := by
    set f : Fin 3 → (blowUpIndep (completeGraph 3) 2).V :=
      fun u => (u, (0 : Fin 2)) with hf
    set S : Finset (blowUpIndep (completeGraph 3) 2).V :=
      Finset.univ.image f with hS
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact congrArg Prod.fst hab
    have hScard : S.card = 3 := by
      rw [hS, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
        Fintype.card_fin]
    have hSne : S.Nonempty := by
      rw [hS]
      exact Finset.image_nonempty.mpr Finset.univ_nonempty
    have hcardBU : card (blowUpIndep (completeGraph 3) 2) = 6 := by
      rw [card_blowUpIndep, hcard3]
    have hballS : ball (blowUpIndep (completeGraph 3) 2) S = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      rw [mem_ball]
      by_cases hi : v.2 = (0 : Fin 2)
      · left
        have hv : v = (v.1, (0 : Fin 2)) := by
          rw [← hi]
          exact (Prod.mk.eta).symm
        rw [hv, hS]
        exact Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, rfl⟩
      · right
        by_cases hv1 : v.1 = (0 : Fin 3)
        · refine ⟨f 1, ?_, ?_⟩
          · rw [hS]
            exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
          · rw [adj_blowUpIndep]
            show (completeGraph 3).Adj (1 : Fin 3) v.1
            rw [hv1]
            exact one_ne_zero
        · refine ⟨f 0, ?_, ?_⟩
          · rw [hS]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          · rw [adj_blowUpIndep]
            show (completeGraph 3).Adj (0 : Fin 3) v.1
            exact Ne.symm hv1
    refine ⟨S, hSne, ?_, ?_⟩
    · rw [hScard, hcardBU]
    · rw [hballS, hScard]
      have huc : (Finset.univ : Finset (blowUpIndep (completeGraph 3) 2).V).card
          = 6 := by
        rw [Finset.card_univ]
        exact hcardBU
      rw [huc]
      norm_num
  intro h
  have h2 := h (completeGraph 3) 2 (by norm_num)
  rw [hexp3] at h2
  have hle : expansion (blowUpIndep (completeGraph 3) 2) ≤ 1 := by
    show sInf (ratioSet (blowUpIndep (completeGraph 3) 2)) ≤ 1
    exact csInf_le (ratioSet_bddBelow_expansion _) hmem1
  rw [h2] at hle
  norm_num at hle

/- Fibre-counting infrastructure for the independent blow-up. For `S`
   in the blow-up with projection `T`, write `s_u` for the number of
   copies of `u` in `S`; then `|S| = ∑_{u∈T} s_u`, and the defect
   `D = ∑_{u∈T} (t − s_u)` satisfies `|S| + D = t|T|`. The 1-ball of
   `S` is the full-fibre product of the 1-ball of `T`, except in the
   fibres of vertices of `T` with no neighbour in `T`, where only the
   copies present in `S` appear; so `|B(S)| + D₀ = t|B(T)|` with
   `D₀ = ∑_{u∈N} (t − s_u) ≤ D`, where `N` is the set of vertices of
   `T` with no neighbour in `T`. -/

/-- Number of copies of `u` present in `S`. -/
noncomputable def fibreCard (G : FinGraph) (t : ℕ) (S : Finset (blowUpIndep G t).V)
    (u : G.V) : ℕ :=
  (S.filter (fun p => p.1 = u)).card

/-- Vertices of `T` with no neighbour in `T`. -/
noncomputable def noNbrIn (G : FinGraph) (T : Finset G.V) : Finset G.V :=
  T.filter (fun u => ∀ v ∈ T, ¬ G.Adj v u)

theorem mem_noNbrIn {G : FinGraph} {T : Finset G.V} {u : G.V} :
    u ∈ noNbrIn G T ↔ u ∈ T ∧ ∀ v ∈ T, ¬ G.Adj v u :=
  Finset.mem_filter

/-- The missing-copy count `∑_{u∈U} (t − s_u)`. -/
noncomputable def defect (G : FinGraph) (t : ℕ) (S : Finset (blowUpIndep G t).V)
    (U : Finset G.V) : ℕ :=
  ∑ u ∈ U, (t - fibreCard G t S u)

theorem fibreCard_le (G : FinGraph) (t : ℕ) (S : Finset (blowUpIndep G t).V)
    (u : G.V) : fibreCard G t S u ≤ t := by
  have hsub : S.filter (fun p => p.1 = u) ⊆
      ({u} ×ˢ (Finset.univ : Finset (Fin t))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp.2, Finset.mem_univ _⟩
  calc fibreCard G t S u = (S.filter (fun p => p.1 = u)).card := rfl
    _ ≤ (({u} : Finset G.V) ×ˢ (Finset.univ : Finset (Fin t))).card :=
        Finset.card_le_card hsub
    _ = t := by
        rw [Finset.card_product, Finset.card_singleton, Finset.card_univ,
          Fintype.card_fin, one_mul]

theorem card_eq_sum_fibreCard (G : FinGraph) (t : ℕ)
    (S : Finset (blowUpIndep G t).V) :
    S.card = ∑ u ∈ S.image Prod.fst, fibreCard G t S u := by
  show S.card = ∑ u ∈ S.image Prod.fst, (S.filter (fun p => p.1 = u)).card
  rw [Finset.card_eq_sum_card_fiberwise
    (fun x hx => Finset.mem_image_of_mem Prod.fst hx)]

theorem card_add_defect (G : FinGraph) (t : ℕ)
    (S : Finset (blowUpIndep G t).V) :
    S.card + defect G t S (S.image Prod.fst) = t * (S.image Prod.fst).card := by
  have hsum : ∑ u ∈ S.image Prod.fst,
      (fibreCard G t S u + (t - fibreCard G t S u))
      = t * (S.image Prod.fst).card := by
    rw [Finset.sum_congr rfl
      (fun u _ => Nat.add_sub_cancel' (fibreCard_le G t S u)),
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  rw [card_eq_sum_fibreCard, defect, ← Finset.sum_add_distrib]
  exact hsum

theorem defect_mono (G : FinGraph) (t : ℕ) (S : Finset (blowUpIndep G t).V)
    {U V : Finset G.V} (hUV : U ⊆ V) :
    defect G t S U ≤ defect G t S V :=
  Finset.sum_le_sum_of_subset_of_nonneg hUV (fun _ _ _ => Nat.zero_le _)

theorem card_filter_fst_mem (G : FinGraph) (t : ℕ)
    (S : Finset (blowUpIndep G t).V) (U : Finset G.V)
    (_hU : U ⊆ S.image Prod.fst) :
    (S.filter (fun p => p.1 ∈ U)).card = ∑ u ∈ U, fibreCard G t S u := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := S.filter (fun p => p.1 ∈ U)) (t := U)
    (fun x hx => (Finset.mem_filter.mp hx).2)]
  apply Finset.sum_congr rfl
  intro u hu
  have hfil : (S.filter (fun p => p.1 ∈ U)).filter (fun p => p.1 = u)
      = S.filter (fun p => p.1 = u) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, -⟩, hpu⟩
      exact ⟨hp, hpu⟩
    · rintro ⟨hp, hpu⟩
      refine ⟨⟨hp, ?_⟩, hpu⟩
      rw [hpu]
      exact hu
  rw [hfil]
  rfl

/- The 1-ball in the independent blow-up: full fibres over the ball of
   the projection, except in the fibres of neighbourless vertices of
   the projection, where only the copies present in `S` appear. -/
theorem ball_blowUpIndep (G : FinGraph) (t : ℕ)
    (S : Finset (blowUpIndep G t).V) :
    ball (blowUpIndep G t) S =
      ((ball G (S.image Prod.fst)) \ noNbrIn G (S.image Prod.fst)) ×ˢ
          (Finset.univ : Finset (emptyGraph t).V)
        ∪ S.filter (fun p => p.1 ∈ noNbrIn G (S.image Prod.fst)) := by
  have hmem : ∀ v : (blowUpIndep G t).V,
      v ∈ ball (blowUpIndep G t) S ↔ v ∈ S ∨ ∃ w ∈ S, G.Adj w.1 v.1 := by
    intro v
    rw [mem_ball]
    constructor
    · rintro (h | ⟨w, hw, hadj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (adj_blowUpIndep G t w v).mp hadj⟩
    · rintro (h | ⟨w, hw, hadj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (adj_blowUpIndep G t w v).mpr hadj⟩
  ext v
  rw [hmem]
  constructor
  · rintro (h | ⟨w, hw, hadj⟩)
    · by_cases hvN : v.1 ∈ noNbrIn G (S.image Prod.fst)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨h, hvN⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
            ⟨by rw [mem_ball]; exact Or.inl (Finset.mem_image.mpr ⟨v, h, rfl⟩),
              hvN⟩, Finset.mem_univ _⟩)
    · by_cases hvN : v.1 ∈ noNbrIn G (S.image Prod.fst)
      · exfalso
        have hN := (mem_noNbrIn.mp hvN).2
        exact hN w.1 (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hadj
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
            ⟨by rw [mem_ball]; exact Or.inr ⟨w.1, Finset.mem_image.mpr ⟨w, hw, rfl⟩,
              hadj⟩, hvN⟩, Finset.mem_univ _⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨hball, -⟩ := Finset.mem_product.mp h
      have hball' : v.1 ∈ ball G (S.image Prod.fst) :=
        (Finset.mem_sdiff.mp hball).1
      have hvN : v.1 ∉ noNbrIn G (S.image Prod.fst) :=
        (Finset.mem_sdiff.mp hball).2
      rw [mem_ball] at hball'
      rcases hball' with hT' | ⟨u, huT, hadj⟩
      · have hex : ∃ w ∈ S.image Prod.fst, G.Adj w v.1 := by
          by_contra hcon
          push Not at hcon
          exact hvN (Finset.mem_filter.mpr ⟨hT', hcon⟩)
        obtain ⟨u, huT, hadj⟩ := hex
        obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp huT
        exact Or.inr ⟨w, hw, by rw [hwu]; exact hadj⟩
      · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp huT
        exact Or.inr ⟨w, hw, by rw [hwu]; exact hadj⟩
    · exact Or.inl (Finset.mem_filter.mp h).1

theorem card_ball_blowUpIndep (G : FinGraph) (t : ℕ)
    (S : Finset (blowUpIndep G t).V) :
    (ball (blowUpIndep G t) S).card + defect G t S (noNbrIn G (S.image Prod.fst))
      = t * (ball G (S.image Prod.fst)).card := by
  have hNsub : noNbrIn G (S.image Prod.fst) ⊆ ball G (S.image Prod.fst) := by
    intro u hu
    exact self_subset_ball _ (mem_noNbrIn.mp hu).1
  have hdisj : Disjoint
      (((ball G (S.image Prod.fst)) \ noNbrIn G (S.image Prod.fst)) ×ˢ
        (Finset.univ : Finset (emptyGraph t).V))
      (S.filter (fun p => p.1 ∈ noNbrIn G (S.image Prod.fst))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hp1', -⟩ := Finset.mem_product.mp hp1
    have hp1N : p.1 ∉ noNbrIn G (S.image Prod.fst) := (Finset.mem_sdiff.mp hp1').2
    exact hp1N (Finset.mem_filter.mp hp2).2
  have hcardB : (S.filter (fun p => p.1 ∈ noNbrIn G (S.image Prod.fst))).card
      = ∑ u ∈ noNbrIn G (S.image Prod.fst), fibreCard G t S u :=
    card_filter_fst_mem G t S _ (fun u hu => (mem_noNbrIn.mp hu).1)
  have hcardE : Fintype.card (emptyGraph t).V = t := card_emptyGraph t
  rw [ball_blowUpIndep, Finset.card_union_of_disjoint hdisj, Finset.card_product,
    Finset.card_sdiff_of_subset hNsub, Finset.card_univ, hcardE, hcardB,
    defect]
  have hsum : ∑ u ∈ noNbrIn G (S.image Prod.fst), fibreCard G t S u
      + ∑ u ∈ noNbrIn G (S.image Prod.fst), (t - fibreCard G t S u)
      = (noNbrIn G (S.image Prod.fst)).card * t := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl
      (fun u _ => Nat.add_sub_cancel' (fibreCard_le G t S u)),
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hle : (noNbrIn G (S.image Prod.fst)).card
      ≤ (ball G (S.image Prod.fst)).card :=
    Finset.card_le_card hNsub
  calc ((ball G (S.image Prod.fst)).card - (noNbrIn G (S.image Prod.fst)).card) * t
        + ∑ u ∈ noNbrIn G (S.image Prod.fst), fibreCard G t S u
        + ∑ u ∈ noNbrIn G (S.image Prod.fst), (t - fibreCard G t S u)
      = ((ball G (S.image Prod.fst)).card - (noNbrIn G (S.image Prod.fst)).card) * t
        + (noNbrIn G (S.image Prod.fst)).card * t := by
        rw [add_assoc, hsum]
    _ = t * (ball G (S.image Prod.fst)).card := by
        rw [Nat.sub_mul,
          Nat.sub_add_cancel (mul_le_mul_of_nonneg_right hle (Nat.zero_le t))]
        exact mul_comm _ _

/- Greedy removal: from a set `T` with `|T| ≥ m`, either some `m`-subset
   already has its 1-ball shrunk by the full excess `|T| − m`, or we can
   remove vertices one at a time (each removal shrinking the 1-ball by
   at least one, since the removed vertex is isolated in the current
   set) until the remaining set is neighbour-rich. -/
theorem exists_subset_card_ball_le (G : FinGraph) (m : ℕ) (hm : 1 ≤ m)
    (T : Finset G.V) :
    m ≤ T.card →
      (∃ T₀ ⊆ T, T₀.card = m ∧
        (ball G T₀).card + (T.card - m) ≤ (ball G T).card) ∨
      (∃ k < T.card - m, ∃ T' ⊆ T, T'.card = T.card - k ∧
        (ball G T').card + k ≤ (ball G T).card ∧
        ∀ v ∈ T', ∃ w ∈ T', G.Adj v w) := by
  intro hmT
  revert hmT
  refine Finset.strongInductionOn T ?_
  intro T ih hmT
  by_cases hTm : T.card = m
  · left
    exact ⟨T, Finset.Subset.refl T, hTm, by omega⟩
  · have hlt : m < T.card := by omega
    by_cases hrich : ∀ v ∈ T, ∃ w ∈ T, G.Adj v w
    · right
      exact ⟨0, by omega, T, Finset.Subset.refl T, by simp, by simp, hrich⟩
    · push Not at hrich
      obtain ⟨v, hvT, hviso⟩ := hrich
      set T₁ := T.erase v with hT₁
      have hvT₁ : v ∉ T₁ := Finset.notMem_erase v T
      have hT₁sub : T₁ ⊆ T := Finset.erase_subset v T
      have hT₁card : T₁.card = T.card - 1 := Finset.card_erase_of_mem hvT
      have hT₁ssub : T₁ ⊂ T := Finset.erase_ssubset hvT
      have hmT₁ : m ≤ T₁.card := by omega
      obtain hcase := ih T₁ hT₁ssub hmT₁
      have hballv : v ∈ ball G T := self_subset_ball T hvT
      have hballv1 : v ∉ ball G T₁ := by
        rw [mem_ball]
        rintro (h | ⟨u, hu, hadj⟩)
        · exact hvT₁ h
        · exact hviso u (hT₁sub hu) (G.symm hadj)
      have hballsub : ball G T₁ ⊆ ball G T := ball_subset hT₁sub
      have hballdrop : (ball G T₁).card + 1 ≤ (ball G T).card := by
        have hlt2 : (ball G T₁).card < (ball G T).card :=
          Finset.card_lt_card ⟨hballsub, fun h => hballv1 (h hballv)⟩
        omega
      rcases hcase with ⟨T₀, hT₀sub, hT₀card, hB⟩ | ⟨k, hk, T', hT'sub, hT'card, hB, hrich'⟩
      · left
        refine ⟨T₀, hT₀sub.trans hT₁sub, hT₀card, ?_⟩
        omega
      · right
        refine ⟨k + 1, by omega, T', hT'sub.trans hT₁sub, by omega, by omega, hrich'⟩

/- Pure real-arithmetic helpers for the ratio comparisons below. -/
theorem div_ratio_le_indep {a b m t D D₀ B₀ : ℝ} (hTB : b ≤ a) (hD0 : D₀ ≤ D)
    (hDet : t * (b - m) ≤ D) (hB0 : B₀ ≤ a - (b - m))
    (hSnn : 0 ≤ t * b - D) (hm : 0 ≤ m) :
    B₀ * (t * b - D) ≤ (t * a - D₀) * m := by
  have hprod : (0 : ℝ) ≤ (a - b) * (D - t * (b - m)) :=
    mul_nonneg (sub_nonneg.mpr hTB) (sub_nonneg.mpr hDet)
  have step1 : B₀ * (t * b - D) ≤ (a - (b - m)) * (t * b - D) :=
    mul_le_mul_of_nonneg_right hB0 hSnn
  have step2 : (a - (b - m)) * (t * b - D) ≤ (t * a - D) * m := by
    nlinarith [hprod]
  have step3 : (t * a - D) * m ≤ (t * a - D₀) * m :=
    mul_le_mul_of_nonneg_right (by linarith) hm
  exact step1.trans (step2.trans step3)

theorem div_ratio_le_indep_stuck {a b m t D D₀ B₀ k : ℝ} (hB0 : B₀ ≤ a - k)
    (hak : 0 ≤ a - k) (hD0 : D₀ ≤ k * t) (hDet : t * (b - m) ≤ D)
    (hSnn : 0 ≤ t * b - D) (hm : 0 ≤ m) :
    B₀ * (t * b - D) ≤ (t * a - D₀) * m := by
  have step1 : B₀ * (t * b - D) ≤ (a - k) * (t * b - D) :=
    mul_le_mul_of_nonneg_right hB0 hSnn
  have step2 : (a - k) * (t * b - D) ≤ (a - k) * (t * b - t * (b - m)) :=
    mul_le_mul_of_nonneg_left (by linarith) hak
  have step3 : (a - k) * (t * b - t * (b - m)) = (t * (a - k)) * m := by ring
  have step4 : (t * (a - k)) * m ≤ (t * a - D₀) * m :=
    mul_le_mul_of_nonneg_right (by
      have h1 : t * (a - k) = t * a - k * t := by ring
      linarith) hm
  exact step1.trans (step2.trans (step3 ▸ step4))

theorem expansion_blowUpIndep_subset (G : FinGraph) (t : ℕ) (ht : 1 ≤ t)
    (h2 : 2 ≤ card G) (hEven : Even (card G)) :
    ratioSet G ⊆ ratioSet (blowUpIndep G t) := by
  intro r hr
  obtain ⟨T, hTne, hTle, hrEq⟩ := hr
  obtain ⟨m, hm⟩ := hEven
  have hm1 : 1 ≤ m := by omega
  have hdiv : card G / 2 = m := by omega
  have hcard' : card (blowUpIndep G t) = t * card G := by
    rw [card_blowUpIndep, mul_comm]
  have hcard'div : card (blowUpIndep G t) / 2 = t * m := by
    rw [hcard', hm, show t * (m + m) = (t * m) * 2 by ring]
    exact Nat.mul_div_left (t * m) (by norm_num)
  have hTm : T.card ≤ m := by rw [hdiv] at hTle; exact hTle
  have hTpos : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hTne).ne'
  have ht' : (t : ℝ) ≠ 0 := by
    have h0 : (0 : ℝ) < t := by exact_mod_cast ht
    exact ne_of_gt h0
  have huniv : (Finset.univ : Finset (emptyGraph t).V).Nonempty :=
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  have hcardS : (T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).card = t * T.card := by
    calc (T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).card
        = T.card * (Finset.univ : Finset (emptyGraph t).V).card :=
          Finset.card_product _ _
      _ = T.card * t :=
        congrArg _ (by rw [Finset.card_univ]; exact card_emptyGraph t)
      _ = t * T.card := mul_comm _ _
  have himage : (T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).image Prod.fst = T := by
    ext u
    constructor
    · intro hu
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
      obtain ⟨hxT, -⟩ := Finset.mem_product.mp hx
      rw [← hxu]; exact hxT
    · intro hu
      exact Finset.mem_image.mpr ⟨(u, ⟨0, ht⟩), Finset.mem_product.mpr
        ⟨hu, Finset.mem_univ _⟩, rfl⟩
  have hdefect : defect G t (T ×ˢ Finset.univ) (noNbrIn G T) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have huT : u ∈ T := (mem_noNbrIn.mp hu).1
    have hfib : fibreCard G t (T ×ˢ (Finset.univ : Finset (emptyGraph t).V)) u = t := by
      have hcardE : Fintype.card (emptyGraph t).V = t := card_emptyGraph t
      have hfil : ((T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).filter
          (fun p => p.1 = u))
          = ({u} ×ˢ (Finset.univ : Finset (emptyGraph t).V)) := by
        ext p
        constructor
        · intro hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpprod, hpu⟩ := hp
          exact Finset.mem_product.mpr
            ⟨Finset.mem_singleton.mpr hpu, Finset.mem_univ _⟩
        · intro hp
          have hpu : p.1 = u := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hpu⟩
          rw [hpu]; exact huT
      show ((T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).filter
        (fun p => p.1 = u)).card = t
      rw [hfil, Finset.card_product, Finset.card_singleton, Finset.card_univ,
        hcardE, one_mul]
    rw [hfib, Nat.sub_self]
  have hballc : (ball (blowUpIndep G t) (T ×ˢ Finset.univ)).card
      = t * (ball G T).card := by
    have h := card_ball_blowUpIndep G t (T ×ˢ Finset.univ)
    rw [himage, hdefect] at h
    simpa using h
  have hratio : ((ball (blowUpIndep G t) (T ×ˢ Finset.univ)).card : ℝ)
      / (T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).card - 1
      = ((ball G T).card : ℝ) / T.card - 1 := by
    have h1 : ((ball (blowUpIndep G t) (T ×ˢ Finset.univ)).card : ℝ)
        = (t : ℝ) * ((ball G T).card : ℝ) := by exact_mod_cast hballc
    have h2' : ((T ×ˢ (Finset.univ : Finset (emptyGraph t).V)).card : ℝ)
        = (t : ℝ) * (T.card : ℝ) := by exact_mod_cast hcardS
    rw [h1, h2', mul_div_mul_left _ _ ht']
  refine ⟨T ×ˢ Finset.univ, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hTne
    exact ⟨(v, ⟨0, ht⟩), Finset.mk_mem_product hv (Finset.mem_univ _)⟩
  · calc (T ×ˢ Finset.univ).card = t * T.card := hcardS
      _ ≤ t * m := Nat.mul_le_mul_left t hTm
      _ = card (blowUpIndep G t) / 2 := hcard'div.symm
  · exact hrEq.trans hratio.symm

theorem expansion_blowUpIndep_sInf_le (G : FinGraph) (t : ℕ)
    (h2 : 2 ≤ card G) (hEven : Even (card G)) :
    ∀ r ∈ ratioSet (blowUpIndep G t), sInf (ratioSet G) ≤ r := by
  intro r hr
  obtain ⟨S, hSne, hSle, hrEq⟩ := hr
  obtain ⟨m, hm⟩ := hEven
  have hm1 : 1 ≤ m := by omega
  have hdiv : card G / 2 = m := by omega
  have hcard'div : card (blowUpIndep G t) / 2 = t * m := by
    have hcard' : card (blowUpIndep G t) = t * card G := by
      rw [card_blowUpIndep, mul_comm]
    rw [hcard', hm, show t * (m + m) = (t * m) * 2 by ring]
    exact Nat.mul_div_left (t * m) (by norm_num)
  have hTne : (S.image Prod.fst).Nonempty := hSne.image Prod.fst
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hTpos : 0 < (S.image Prod.fst).card := Finset.card_pos.mpr hTne
  have hballc : (ball (blowUpIndep G t) S).card
      + defect G t S (noNbrIn G (S.image Prod.fst))
      = t * (ball G (S.image Prod.fst)).card :=
    card_ball_blowUpIndep G t S
  have hcardc : S.card + defect G t S (S.image Prod.fst)
      = t * (S.image Prod.fst).card :=
    card_add_defect G t S
  have hD0le : defect G t S (noNbrIn G (S.image Prod.fst))
      ≤ defect G t S (S.image Prod.fst) :=
    defect_mono G t S (fun u hu => (mem_noNbrIn.mp hu).1)
  have hSle' : S.card ≤ t * m := by
    rw [hcard'div] at hSle; exact hSle
  have hcast1 : ((ball (blowUpIndep G t) S).card : ℝ)
      = (t : ℝ) * ((ball G (S.image Prod.fst)).card : ℝ)
        - (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ) := by
    have h' : ((ball (blowUpIndep G t) S).card : ℝ)
        + (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ)
        = (t : ℝ) * ((ball G (S.image Prod.fst)).card : ℝ) := by
      exact_mod_cast hballc
    linarith
  have hcast2 : (S.card : ℝ)
      = (t : ℝ) * ((S.image Prod.fst).card : ℝ)
        - (defect G t S (S.image Prod.fst) : ℝ) := by
    have h' : (S.card : ℝ) + (defect G t S (S.image Prod.fst) : ℝ)
        = (t : ℝ) * ((S.image Prod.fst).card : ℝ) := by
      exact_mod_cast hcardc
    linarith
  have hTB : ((S.image Prod.fst).card : ℝ)
      ≤ ((ball G (S.image Prod.fst)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (self_subset_ball _)
  have hSnn : (0 : ℝ) ≤ (t : ℝ) * ((S.image Prod.fst).card : ℝ)
      - (defect G t S (S.image Prod.fst) : ℝ) := by
    rw [← hcast2]; exact_mod_cast Nat.zero_le S.card
  have hD0 : (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ)
      ≤ (defect G t S (S.image Prod.fst) : ℝ) := by exact_mod_cast hD0le
  by_cases hTle : (S.image Prod.fst).card ≤ m
  · have hTle' : (S.image Prod.fst).card ≤ card G / 2 := by omega
    have hrT : ((ball G (S.image Prod.fst)).card : ℝ) / (S.image Prod.fst).card - 1
        ∈ ratioSet G :=
      ⟨S.image Prod.fst, hTne, hTle', rfl⟩
    have hle1 : sInf (ratioSet G)
        ≤ ((ball G (S.image Prod.fst)).card : ℝ) / (S.image Prod.fst).card - 1 :=
      csInf_le (ratioSet_bddBelow_expansion G) hrT
    have hle2 : ((ball G (S.image Prod.fst)).card : ℝ) / (S.image Prod.fst).card - 1
        ≤ r := by
      rw [hrEq, hcast1, hcast2]
      have hdiv : ((ball G (S.image Prod.fst)).card : ℝ) / (S.image Prod.fst).card
          ≤ ((t : ℝ) * ((ball G (S.image Prod.fst)).card : ℝ)
              - (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ))
            / ((t : ℝ) * ((S.image Prod.fst).card : ℝ)
              - (defect G t S (S.image Prod.fst) : ℝ)) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hTpos)
          (by rw [← hcast2]; exact_mod_cast hSpos)]
        nlinarith [mul_le_mul hD0 hTB
          (by exact_mod_cast Nat.zero_le (S.image Prod.fst).card)
          (by exact_mod_cast Nat.zero_le (defect G t S (S.image Prod.fst)))]
      exact sub_le_sub_right hdiv 1
    exact hle1.trans hle2
  · push Not at hTle
    have hDge : t * ((S.image Prod.fst).card - m)
        ≤ defect G t S (S.image Prod.fst) := by
      have h2 : t * ((S.image Prod.fst).card - m) + S.card
          ≤ t * (S.image Prod.fst).card := by
        have h3 : t * ((S.image Prod.fst).card - m) + t * m
            = t * (S.image Prod.fst).card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : m ≤ (S.image Prod.fst).card)]
        calc t * ((S.image Prod.fst).card - m) + S.card
            ≤ t * ((S.image Prod.fst).card - m) + t * m :=
              Nat.add_le_add_left hSle' _
          _ = t * (S.image Prod.fst).card := h3
      omega
    have hDet : (t : ℝ) * (((S.image Prod.fst).card : ℝ) - m)
        ≤ (defect G t S (S.image Prod.fst) : ℝ) := by
      have hcast : ((t * ((S.image Prod.fst).card - m) : ℕ) : ℝ)
          = (t : ℝ) * (((S.image Prod.fst).card : ℝ) - m) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ (S.image Prod.fst).card)]
      rw [← hcast]
      exact_mod_cast hDge
    obtain hgreedy := exists_subset_card_ball_le G m hm1 (S.image Prod.fst) (by omega)
    rcases hgreedy with ⟨T₀, hT₀sub, hT₀card, hB⟩ | ⟨k, hk, T', hT'sub, hT'card, hB, hrich⟩
    · have hT₀ne : T₀.Nonempty := by
        rw [← Finset.card_pos, hT₀card]; omega
      have hT₀le : T₀.card ≤ card G / 2 := by omega
      have hrT₀ : ((ball G T₀).card : ℝ) / T₀.card - 1 ∈ ratioSet G :=
        ⟨T₀, hT₀ne, hT₀le, rfl⟩
      have hle1 : sInf (ratioSet G) ≤ ((ball G T₀).card : ℝ) / T₀.card - 1 :=
        csInf_le (ratioSet_bddBelow_expansion G) hrT₀
      have hle2 : ((ball G T₀).card : ℝ) / T₀.card - 1 ≤ r := by
        rw [hrEq, hcast1, hcast2, hT₀card]
        have hdiv : ((ball G T₀).card : ℝ) / (m : ℝ)
            ≤ ((t : ℝ) * ((ball G (S.image Prod.fst)).card : ℝ)
                - (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ))
              / ((t : ℝ) * ((S.image Prod.fst).card : ℝ)
                - (defect G t S (S.image Prod.fst) : ℝ)) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hm1)
            (by rw [← hcast2]; exact_mod_cast hSpos)]
          have hB0 : ((ball G T₀).card : ℝ)
              ≤ ((ball G (S.image Prod.fst)).card : ℝ)
                - (((S.image Prod.fst).card : ℝ) - m) := by
            have h' : ((ball G T₀).card : ℝ)
                + (((S.image Prod.fst).card - m : ℕ) : ℝ)
                ≤ ((ball G (S.image Prod.fst)).card : ℝ) := by exact_mod_cast hB
            have hcast : (((S.image Prod.fst).card - m : ℕ) : ℝ)
                = ((S.image Prod.fst).card : ℝ) - m := by
              rw [Nat.cast_sub (by omega : m ≤ (S.image Prod.fst).card)]
            rw [hcast] at h'
            linarith
          exact div_ratio_le_indep hTB hD0 hDet hB0 hSnn
            (by exact_mod_cast Nat.zero_le m)
        exact sub_le_sub_right hdiv 1
      exact hle1.trans hle2
    · have hmT' : m ≤ T'.card := by omega
      obtain ⟨T₀, hT₀sub, hT₀card⟩ := exists_subset_card_eq hmT'
      have hD0k : defect G t S (noNbrIn G (S.image Prod.fst)) ≤ k * t := by
        have hNsub : noNbrIn G (S.image Prod.fst) ⊆ (S.image Prod.fst) \ T' := by
          intro u hu
          rw [Finset.mem_sdiff]
          refine ⟨(mem_noNbrIn.mp hu).1, ?_⟩
          intro huT'
          obtain ⟨w, hw, hadj⟩ := hrich u huT'
          exact (mem_noNbrIn.mp hu).2 w (hT'sub hw) (G.symm hadj)
        calc defect G t S (noNbrIn G (S.image Prod.fst))
            ≤ defect G t S ((S.image Prod.fst) \ T') := defect_mono G t S hNsub
          _ ≤ ((S.image Prod.fst) \ T').card * t := by
              have hsum : ∑ u ∈ (S.image Prod.fst) \ T', (t - fibreCard G t S u)
                  ≤ ∑ u ∈ (S.image Prod.fst) \ T', t :=
                Finset.sum_le_sum (fun u _ => Nat.sub_le t _)
              have hconst : ∑ u ∈ (S.image Prod.fst) \ T', t
                  = ((S.image Prod.fst) \ T').card * t := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
              exact hsum.trans_eq hconst
          _ = k * t := by
              congr 1
              rw [Finset.card_sdiff_of_subset hT'sub, hT'card]
              omega
      have hT₀ne : T₀.Nonempty := by
        rw [← Finset.card_pos, hT₀card]; omega
      have hT₀le : T₀.card ≤ card G / 2 := by omega
      have hrT₀ : ((ball G T₀).card : ℝ) / T₀.card - 1 ∈ ratioSet G :=
        ⟨T₀, hT₀ne, hT₀le, rfl⟩
      have hle1 : sInf (ratioSet G) ≤ ((ball G T₀).card : ℝ) / T₀.card - 1 :=
        csInf_le (ratioSet_bddBelow_expansion G) hrT₀
      have hle2 : ((ball G T₀).card : ℝ) / T₀.card - 1 ≤ r := by
        rw [hrEq, hcast1, hcast2, hT₀card]
        have hdiv : ((ball G T₀).card : ℝ) / (m : ℝ)
            ≤ ((t : ℝ) * ((ball G (S.image Prod.fst)).card : ℝ)
                - (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ))
              / ((t : ℝ) * ((S.image Prod.fst).card : ℝ)
                - (defect G t S (S.image Prod.fst) : ℝ)) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hm1)
            (by rw [← hcast2]; exact_mod_cast hSpos)]
          have hB0 : ((ball G T₀).card : ℝ)
              ≤ ((ball G (S.image Prod.fst)).card : ℝ) - k := by
            have h1 : (ball G T₀).card ≤ (ball G T').card :=
              Finset.card_le_card (ball_subset hT₀sub)
            have h1' : ((ball G T₀).card : ℝ) ≤ ((ball G T').card : ℝ) := by
              exact_mod_cast h1
            have h2' : ((ball G T').card : ℝ) + k
                ≤ ((ball G (S.image Prod.fst)).card : ℝ) := by exact_mod_cast hB
            linarith
          have hak : (0 : ℝ) ≤ ((ball G (S.image Prod.fst)).card : ℝ) - k := by
            have h2' : ((ball G T').card : ℝ) + k
                ≤ ((ball G (S.image Prod.fst)).card : ℝ) := by exact_mod_cast hB
            have hnn : (0 : ℝ) ≤ ((ball G T').card : ℝ) := by
              exact_mod_cast Nat.zero_le (ball G T').card
            linarith
          have hD0' : (defect G t S (noNbrIn G (S.image Prod.fst)) : ℝ) ≤ k * t := by
            exact_mod_cast hD0k
          exact div_ratio_le_indep_stuck hB0 hak hD0' hDet hSnn
            (by exact_mod_cast Nat.zero_le m)
        exact sub_le_sub_right hdiv 1
      exact hle1.trans hle2

theorem expansion_blowUpIndep (G : FinGraph) (t : ℕ) (ht : 1 ≤ t)
    (h2 : 2 ≤ card G) (hEven : Even (card G)) :
    expansion (blowUpIndep G t) = expansion G := by
  show sInf (ratioSet (blowUpIndep G t)) = sInf (ratioSet G)
  apply le_antisymm
  · exact csInf_le_csInf (ratioSet_bddBelow_expansion (blowUpIndep G t))
      (ratioSet_nonempty_expansion G h2)
      (expansion_blowUpIndep_subset G t ht h2 hEven)
  · exact le_csInf
      (Set.Nonempty.mono (expansion_blowUpIndep_subset G t ht h2 hEven)
        (ratioSet_nonempty_expansion G h2))
      (expansion_blowUpIndep_sInf_le G t h2 hEven)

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
