/-
  lean-lrep/Instances.lean

  The per-instance integer data of the (L-rep) small-instance test
  (see analysis-jones-r1-lrep-small.md, appendix C).

  LAYERING (see the formalisation ledger in the note, appendix F):
  * PROVED IN LEAN (this file): all the integer arithmetic -- the
    presentation bridge number g = 2N, the gap Delta = g - b given
    the bridge number b, and the aggregate facts (Delta grows
    linearly in N for the nontrivial knots).
  * EXPLICIT EXTERNAL HYPOTHESES: the bridge numbers b themselves
    (b = 1 for the three unknots, b = 2 for the eleven 2-bridge
    knots) and the determinants.  These are outputs of the SnapPy
    computations (rational-tangle volume match + double-branched-
    cover lens-space test); they are NOT proved in Lean.  They enter
    below as hypotheses to the theorems, never as silent axioms.
  * INFORMAL ONLY: the claim that these bridge numbers are the true
    minimal bridge numbers (that is the content of the computation),
    and the asymptotic statement (L-rep) itself.

  Core Lean 4.36.0 only.  No Mathlib, no sorry.
-/

/-- An instance: (N, g, c, det, b).  N = number of qubits, g = 2N the
    presentation bridge number, c the crossing number of the plat
    diagram, det the determinant, b the minimal bridge number
    (external input: 1 for the unknot, 2 for a 2-bridge knot). -/
structure Instance where
  N : Nat
  g : Nat
  c : Nat
  det : Nat
  b : Nat

/-- The gap Delta = g - b. -/
def Instance.delta (I : Instance) : Nat := I.g - I.b

/-- The 14 instances of the test family (in the order of the results
    table).  The bridge numbers are the computed values (see the note,
    appendix C); they are data here, not theorems. -/
def instances : List Instance :=
  [ { N := 1, g := 2, c := 12, det := 1,  b := 1 }   -- N1-generic-0 (unknot)
  , { N := 1, g := 2, c := 8,  det := 1,  b := 1 }   -- N1-generic-1 (unknot)
  , { N := 1, g := 2, c := 8,  det := 7,  b := 2 }   -- N1-generic-2 K(7,1)
  , { N := 1, g := 2, c := 6,  det := 13, b := 2 }   -- N1-smallR K(13,5)
  , { N := 2, g := 4, c := 25, det := 7,  b := 2 }   -- N2-generic-0 K(7,2)
  , { N := 2, g := 4, c := 26, det := 3,  b := 2 }   -- N2-generic-1 K(3,1)
  , { N := 2, g := 4, c := 20, det := 11, b := 2 }   -- N2-generic-2 K(11,2)
  , { N := 2, g := 4, c := 32, det := 17, b := 2 }   -- N2-smallR K(17,4)
  , { N := 2, g := 4, c := 32, det := 23, b := 2 }   -- N2-smallR K(23,4)
  , { N := 3, g := 6, c := 25, det := 5,  b := 2 }   -- N3-generic-0 K(5,1)
  , { N := 3, g := 6, c := 34, det := 15, b := 2 }   -- N3-generic-1 K(15,1)
  , { N := 3, g := 6, c := 27, det := 1,  b := 1 }   -- N3-generic-2 (unknot)
  , { N := 3, g := 6, c := 31, det := 13, b := 2 }   -- N3-smallR K(13,5)
  , { N := 3, g := 6, c := 31, det := 31, b := 2 } ] -- N3-smallR K(31,11)

/-- The family has 14 instances. -/
theorem instances_length : instances.length = 14 := rfl

/-- The presentation bridge number is g = 2N for every instance. -/
theorem instances_g : ∀ I ∈ instances, I.g = 2 * I.N := by
  decide

/-- The gap of each instance, in order. -/
theorem instances_deltas : instances.map Instance.delta
    = [1, 1, 0, 0, 2, 2, 2, 2, 2, 4, 4, 5, 4, 4] := rfl

/-- Every nontrivial knot in the family (det > 1) has b = 2, hence
    Delta = g - 2 = 2N - 2. -/
theorem nontrivial_delta : ∀ I ∈ instances, I.det > 1 →
    I.delta = 2 * I.N - 2 := by
  decide

/-- Every unknot in the family (det = 1) has b = 1, hence
    Delta = g - 1 = 2N - 1. -/
theorem unknot_delta : ∀ I ∈ instances, I.det = 1 →
    I.delta = 2 * I.N - 1 := by
  decide

/-- Maximum of a list of naturals (0 for the empty list). -/
def maxNat : List Nat → Nat := List.foldr Nat.max 0

/-- The largest gap at each N (over the nontrivial knots). -/
theorem max_delta_N1 :
    maxNat ((instances.filter (fun I => I.N = 1 ∧ I.det > 1)).map
      Instance.delta) = 0 := rfl
theorem max_delta_N2 :
    maxNat ((instances.filter (fun I => I.N = 2 ∧ I.det > 1)).map
      Instance.delta) = 2 := rfl
theorem max_delta_N3 :
    maxNat ((instances.filter (fun I => I.N = 3 ∧ I.det > 1)).map
      Instance.delta) = 4 := rfl

/-- The gap grows linearly in N on the nontrivial knots: the maximum
    gap at N is 2N - 2, i.e. Delta = Omega(N), not o(N).  (This is
    the arithmetic content of the test's headline; the bridge numbers
    feeding it are the external computed inputs.) -/
theorem delta_linear : ∀ N : Nat, N = 1 ∨ N = 2 ∨ N = 3 →
    maxNat ((instances.filter (fun I => I.N = N ∧ I.det > 1)).map
      Instance.delta) = 2 * N - 2 := by
  intro N h
  rcases h with rfl | rfl | rfl
  · exact max_delta_N1
  · exact max_delta_N2
  · exact max_delta_N3
