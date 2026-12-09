/-
  Cone pattern in dimension 5 over F2 (BACKLOG rank 109, Thm 6).

  Status: CORE LEAN, NO IMPORTS. Written 2026-12-06 as a writing step only.
  NOT compiled: no Lean process has touched this file (compilation is a
  later step, by instruction). Every `decide` proof below is therefore
  UNVERIFIED against the kernel.

  Source: `new-fields/analysis-ortho-o3-dim3-dim5.md` (§§3-7, Thm 6, Thm 7).

  The cone conditions (Thm 3, general d): (C1) maximal cliques of G have
  size d-2; (C2) every maximal clique {U} ∪ C of H' is linearly
  independent; (C3) for every edge (a,b) of G, every point P on line Ua
  (P ≠ U,a) is ⊥ b, and symmetrically; (C4) for every triangle {a,b,c}
  of G, every point P on line ab (P ≠ a,b) is ⊥ c, cyclically. For d = 5
  the blow-up reduction (Thm 4) turns these into (H-a,b,c) on the base
  graph H0 on the pencil PG(2,q): (H-a) no K4, every vertex and every
  edge in a triangle; (H-b) every triangle of H0 is non-collinear;
  (H-c) for every triangle {L1,L2,L3}, every point P of line L1L2
  (P ≠ L1,L2) is adjacent to L3, cyclically. `IsConeBase` is exactly
  (H-a,b,c) on PG(2,2), with the 7 Fano lines explicit (points by
  "last non-zero coordinate = 1": 0=(0,0,1), 1=(0,1,0), 2=(0,1,1),
  3=(1,0,0), 4=(1,0,1), 5=(1,1,0), 6=(1,1,1); lines 012, 034, 056,
  135, 146, 236, 245).

  Thm 6: exactly 21 cone graphs on F2^5, all flags, so no non-flag cone
  model in dimension 5 over F2 — by two enumerations: Z3 blocking to
  UNSAT over the 91 edge variables of G on 14 points, and exhaustive C
  search over all 2^21 graphs on PG(2,2). The census theorem states
  that count as an explicit 21-element list; it is NOT proved here
  (see the TODO). Thm 7 (q = 3, exactly 520 base graphs: 286 pencil +
  234 line-twists) is stated as the closed-form count identities.

  NOT formalized here: the general-G predicate (G-a)-(G-d) on the 14
  points of P(Lambda) ∖ {U} (needs F2^4 linear algebra), the
  pencil-graph construction (Thm 5) and Cor. 5.2 for q ≥ 3 (needs
  general q), and the flag-mask identification of W3 Thm 4 (a flag
  base graph is recorded here by its universal vertex; the full
  complete-tripartite remainder is step 2).
-/

namespace ConePatternF25

/-- The 7 Fano lines of PG(2,2), as triples of points. -/
def fanoLines : List (Fin 7 × Fin 7 × Fin 7) := [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]

/-- Three distinct points are collinear iff they form a Fano line. -/
def collinear (a b c : Fin 7) : Prop :=
  ∃ t ∈ fanoLines,
    (a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) ∧
    (b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) ∧
    (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- The 21 unordered pairs of distinct points of PG(2,2). -/
def edgePairs : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

/-- All Boolean lists of length n (all 2^n edge-assignments). -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

/-- Index of {a, b} in `edgePairs`. -/
def pairIndex (a b : Fin 7) : Nat :=
  edgePairs.idxOf (if a < b then (a, b) else (b, a))

/-- Adjacency of a, b in the graph coded by `as`. -/
def adjOf (as : List Bool) (a b : Fin 7) : Bool :=
  if a = b then false else as.getD (pairIndex a b) false

/-- Three distinct pairwise-adjacent vertices. -/
def IsTriangle (as : List Bool) (a b c : Fin 7) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ adjOf as a b = true ∧ adjOf as b c = true ∧ adjOf as a c = true

/-- (H-a), part 1: no K4. -/
def HasNoK4 (as : List Bool) : Prop :=
  ∀ a b c d : Fin 7, a < b → b < c → c < d →
    ¬ (adjOf as a b = true ∧ adjOf as a c = true ∧ adjOf as a d = true ∧ adjOf as b c = true ∧
       adjOf as b d = true ∧ adjOf as c d = true)

/-- (H-a), part 2: every vertex in a triangle. -/
def EveryVertexInTriangle (as : List Bool) : Prop :=
  ∀ a : Fin 7, ∃ b c : Fin 7, IsTriangle as a b c

/-- (H-a), part 3: every edge in a triangle. -/
def EveryEdgeInTriangle (as : List Bool) : Prop :=
  ∀ a b : Fin 7, adjOf as a b = true → ∃ c : Fin 7, IsTriangle as a b c

/-- (H-b): every triangle is non-collinear in PG(2,2). -/
def TrianglesNonCollinear (as : List Bool) : Prop :=
  ∀ a b c : Fin 7, IsTriangle as a b c → ¬ collinear a b c

/-- (H-c): line-closure (see header). -/
def LineClosure (as : List Bool) : Prop :=
  ∀ a b c : Fin 7, IsTriangle as a b c →
    (∀ p : Fin 7, p ≠ a → p ≠ b → collinear a b p → adjOf as p c = true) ∧
    (∀ p : Fin 7, p ≠ a → p ≠ c → collinear a c p → adjOf as p b = true) ∧
    (∀ p : Fin 7, p ≠ b → p ≠ c → collinear b c p → adjOf as p a = true)

/-- The cone-base predicate (H-a,b,c) of Thm 4, for d = 5. -/
def IsConeBase (as : List Bool) : Prop :=
  HasNoK4 as ∧ EveryVertexInTriangle as ∧ EveryEdgeInTriangle as ∧
  TrianglesNonCollinear as ∧ LineClosure as

/-- A flag base graph: it has a universal vertex p (flag signature;
  the 21 flag H0 are the W3 Thm 4 masks — see header). -/
def IsFlagBase (as : List Bool) : Prop :=
  ∃ p : Fin 7, ∀ x : Fin 7, x ≠ p → adjOf as p x = true

-- Thm 6, §6(2) arithmetic: PG(2,2) has 7 points, 21 pairs.
theorem pg22_point_count : (2 ^ 3 - 1) / (2 - 1) = 7 := by decide
theorem pg22_pair_count : 7 * 6 / 2 = 21 := by decide

-- The exhaustive C search runs over all 2^21 graphs on PG(2,2).
theorem pg22_graph_total : 2 ^ 21 = 2097152 := by decide
-- General-G enumeration (Thm 6, §6(1)): graphs on the 14 points of
-- P(Lambda) ∖ {U} (15 points minus U), C(14,2) = 91 Z3 edge variables.
theorem cone_graph_vertex_count : 2 ^ 4 - 1 - 1 = 14 := by decide
theorem cone_graph_edge_count : 14 * 13 / 2 = 91 := by decide

/-- Thm 6: there are exactly 21 cone graphs on F2^5, and all 21 give
  flag models. Stated as an explicit census list: 21 edge-assignments,
  every cone base graph occurs in it, every entry is a cone base graph,
  and every entry is a flag. -/
theorem cone_base_census :
    ∃ census : List (List Bool),
      census.length = 21 ∧
      (∀ as, IsConeBase as → as ∈ census) ∧
      (∀ as ∈ census, IsConeBase as) ∧
      (∀ as ∈ census, IsFlagBase as) := by
  -- TODO (step 2): the census is the 21 flag masks of W3 Thm 4, listed
  -- in `check_ortho_o3_dim3_dim5.py` as `expected_masks`
  -- (32703, 32765, 32766, 989631, 1009215, 1022391, 1022395, 1486805,
  -- 1497065, 1551829, 1552213, 1702746, 1703142, 1817830, 1832166,
  -- 1956698, 1960794, 2020329, 2021097, 2057759, 2057775; bit e =
  -- edgePairs[e], the same order as `search_h0_fano.c`).
  -- FEASIBILITY (assessed 2026-12-07, step 2): NOT provable by a
  -- direct kernel `decide`/`native_decide` over all 2^21 assignments:
  -- (1) core Lean cannot even synthesize `Decidable (IsConeBase as)`
  -- for one concrete 21-Bool list (no `Decidable (∀ a : Fin 7, _)` in
  -- core) -- a Bool-valued checker plus a correctness lemma
  -- (`isConeBaseB as = true ↔ IsConeBase as`) would have to be built
  -- first; (2) completeness then needs a 2,097,152-graph sweep
  -- (kernel `decide` hopeless; `native_decide` would need the Bool
  -- checker and would materialise `boolLists 21`, ~42M cons cells);
  -- (3) the statement as written is FALSE: `IsConeBase as` uses
  -- `getD`, so a census entry with an extra element appended still
  -- satisfies it but is not in the census -- completeness needs an
  -- `as.length = 21` hypothesis (or a bounded `∀ as ∈ boolLists 21`).
  -- So the census needs a restatement plus the Bool checker plus the
  -- sweep; left as a sorry.
  sorry

-- Thm 7 (q = 3): pencil models = 13 choices of p x 22 graphs P.
theorem pencil_total : 13 * 22 = 286 := by decide
-- Thm 7 pencil breakdown: star 52, matching 39, P4 156, C4 39.
theorem pencil_breakdown : 52 + 39 + 156 + 39 = 286 := by decide
-- Thm 7 line-twists: P4 52*6/2 = 156, 2K2 52*3/4 = 39, K(2,2) 52*3/4 = 39.
theorem twist_p4_count : 52 * 6 / 2 = 156 := by decide
theorem twist_2k2_count : 52 * 3 / 4 = 39 := by decide
theorem twist_k22_count : 52 * 3 / 4 = 39 := by decide
theorem twist_total : 156 + 39 + 39 = 234 := by decide
-- Thm 7: exactly 520 blow-up base graphs H0 on PG(2,3): 286 + 234.
theorem h0_q3_total : 286 + 234 = 520 := by decide

end ConePatternF25
