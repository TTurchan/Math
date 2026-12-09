/-
  F3^4 ortho-space classification census (BACKLOG rank 17).

  Status: CORE LEAN, NO IMPORTS. Written 2026-12-06 as a writing step only.
  NOT compiled: no Lean process has touched this file (compilation is a
  later step, by instruction). Every `decide` / `omega` proof below is
  therefore UNVERIFIED against the kernel.

  Source: `new-fields/analysis-ortho-f34-classification.md`
  (Thm 5 completeness, Cor. 5.3 total 72,280; Thm 1 hyperplane models;
  Cor. 2.2 cones 11,440; Cor. 3.1 shape-B lifts 11,440; Cor. 4.1
  generalised line models 62,920; Prop. 5.1 flags 2,080; Prop. 5.2
  overlap 11,440).

  What is formalized here: ONLY the exact-integer census shadows — the
  projective-point counts (40 points, 13 per hyperplane, 27 complement,
  130 lines), the factor counts (40*520, 40*13*22, 130*22*22,
  130*22*4), and the inclusion-exclusion identity
  20,800 + 62,920 - 11,440 = 72,280.

  What is NOT formalized here: the classification itself. The model,
  hyperplane-model and generalised-line-model predicates are taken as
  parameters in `classification_from_families` (their full definitions
  need the ortho-space axioms (O0)-(O8) plus F3^4 linear algebra, which
  do not exist in core Lean), the family counts are hypotheses (external
  enumeration data from the source note), and the completeness proof —
  two CEGIS searches run to UNSAT (Stage A, Stage B') — is NOT a
  core-Lean statement and is not claimed here.

  Scale flag (honest): a `decide` over all graphs on the 40 projective
  points is 2^780 cases (780 = C(40,2) unordered pairs). Do NOT pretend
  kernel `decide` can do that enumeration; the counts below are proved
  as Nat identities only, never as a graph enumeration.
-/

namespace F34ClassificationCount

/-- A graph on the 40 projective points of F3^4: adjacency as a Bool matrix. -/
abbrev Graph40 := Fin 40 → Fin 40 → Bool

-- Projective geometry of F3^4 (source note §1): (3^4-1)/(3-1) = 40 points.
theorem projective_point_count : (3 ^ 4 - 1) / (3 - 1) = 40 := by decide

-- A hyperplane of F3^4 has (3^3-1)/(3-1) = 13 projective points (Thm 1).
theorem hyperplane_point_count : (3 ^ 3 - 1) / (3 - 1) = 13 := by decide

-- The complement T of a hyperplane has 27 points (Thm 1).
theorem hyperplane_complement_count : 40 - 13 = 27 := by decide

-- Number of 2-dimensional subspaces (lines) of F3^4: Gaussian binomial
-- [4 2]_3 = (3^4-1)(3^4-3)/((3^2-1)(3^2-3)) = 130 (Cor. 4.1).
theorem line_count :
    (3 ^ 4 - 1) * (3 ^ 4 - 3) / ((3 ^ 2 - 1) * (3 ^ 2 - 3)) = 130 := by decide

-- Unordered point pairs: C(40,2) = 780 edge variables (cf. scale flag above).
theorem graph_pair_count : 40 * 39 / 2 = 780 := by decide

-- Cor. 5.3: the census identity itself.
theorem census_identity : 20800 + 62920 - 11440 = 72280 := by decide

-- Thm 1: hyperplane models = 40 hyperplanes x 520 models on F3^3.
theorem hyperplane_factor : 40 * 520 = 20800 := by decide

-- Cor. 2.2: cone models = 40 x 13 choices of U x 22 graphs H0.
theorem cone_count : 40 * 13 * 22 = 11440 := by decide

-- Cor. 3.1: shape-B lifts = 40 x 13 choices of Pi x 22 graphs H'.
theorem shapeB_count : 40 * 13 * 22 = 11440 := by decide

-- Cor. 4.1: generalised line models = 130 lines x 22 graphs G_Pi x 22 graphs H.
theorem genline_factor : 130 * 22 * 22 = 62920 := by decide

-- Prop. 5.2: overlap = 130 x 22 x 4 (line, G_Pi, star centre direction).
theorem overlap_factor : 130 * 22 * 4 = 11440 := by decide

-- Prop. 5.1: flags = 40 x 13 x 4 (one per maximal flag).
theorem flag_count : 40 * 13 * 4 = 2080 := by decide

-- Cor. 2.2 / Cor. 3.1 type breakdown: matching 1,560, P4 6,240, C4 1,560, star 2,080.
theorem cone_matching_count : 40 * 13 * 3 = 1560 := by decide

theorem cone_p4_count : 40 * 13 * 12 = 6240 := by decide

theorem cone_star_count : 40 * 13 * 4 = 2080 := by decide

theorem cone_type_total : 1560 + 6240 + 1560 + 2080 = 11440 := by decide

-- Thm 1, count on F3^3 (W3 Thm 7): 286 shape (A) + 286 shape (B) - 52 flags = 520.
theorem f33_shape_split : 286 + 286 - 52 = 520 := by decide

/-- The classification as stated in the source note (Thm 5 + Cor. 5.3),
  conditional on its external inputs: the two-family decomposition
  (every model is a hyperplane model or a generalised line model — the
  CEGIS completeness, Stage A + Stage B' UNSAT) and the three census
  counts (hyperplane 20,800; generalised line 62,920; overlap 11,440),
  with the total related to them by inclusion-exclusion. The conclusion
  is then the exact total 72,280. -/
theorem classification_from_families
    (IsModel IsHyperplane IsGenLine : Graph40 → Prop)
    (hDecomp : ∀ G, IsModel G → IsHyperplane G ∨ IsGenLine G)
    (nModels nHyp nGen nOverlap : Nat)
    (hIncl : nModels = nHyp + nGen - nOverlap)
    (hHyp : nHyp = 20800) (hGen : nGen = 62920) (hOverlap : nOverlap = 11440) :
    nModels = 72280 ∧ ∀ G, IsModel G → IsHyperplane G ∨ IsGenLine G := by
  constructor
  · omega
  · exact hDecomp

end F34ClassificationCount
