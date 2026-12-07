/-
  lean-lrep/Assessment.lean

  What the (L-rep) small-instance test concludes, and what it does not.

  (L-rep) (informal statement -- NOT formalised here, and not
  formalisable in core Lean without the MAJ circuit, the Kuperberg
  encoding, and real asymptotic analysis): for the Kuperberg links
  L(x) of the majority instances x of length n, with presentation
  bridge number g = 2N = Theta(n^2), the gap Delta = g - b(L(x))
  satisfies Delta = o(n); i.e. no polynomial-time re-presentation
  cuts Omega(n) bridges.

  What IS proved here (from the instance data in Instances.lean,
  whose bridge numbers are the external computed inputs): on the
  toy family the gap is NOT o(N).  For the nontrivial knots the
  maximum gap at N is exactly 2N - 2, so Delta / N = 0, 1, 4/3 at
  N = 1, 2, 3 -- increasing, not tending to 0.  The toy family
  therefore exhibits Delta = Omega(N), the negation of the (L-rep)
  shape.  The assessment in the note (appendix D) explains why this
  does not refute (L-rep) for the true L(x) family: the toy circuits
  are random layered circuits, not the MAJ/tableau circuit, and
  random short plats are generically 2-bridge.

  Core Lean 4.36.0 only.  No Mathlib, no sorry.
-/

import Instances

/-- The maximum gap over the nontrivial knots at N, as a function of
    N (proved in Instances.lean). -/
theorem max_gap_is_linear : ∀ N : Nat, N = 1 ∨ N = 2 ∨ N = 3 →
    maxNat ((instances.filter (fun I => I.N = N ∧ I.det > 1)).map
      Instance.delta) = 2 * N - 2 :=
  delta_linear

/-- The gap is at least N - 1 at N = 2 and N = 3 (so it is not
    bounded by any constant, and in particular it is not 0). -/
theorem gap_at_least_N_minus_1 : ∀ N : Nat, N = 2 ∨ N = 3 →
    maxNat ((instances.filter (fun I => I.N = N ∧ I.det > 1)).map
      Instance.delta) ≥ N - 1 := by
  intro N h
  rcases h with rfl | rfl
  · rw [max_delta_N2]; decide
  · rw [max_delta_N3]; decide

/-- The gap strictly increases with N on the nontrivial knots
    (0 at N = 1, 2 at N = 2, 4 at N = 3). -/
theorem gap_strictly_increasing :
    maxNat ((instances.filter (fun I => I.N = 1 ∧ I.det > 1)).map
      Instance.delta)
    < maxNat ((instances.filter (fun I => I.N = 2 ∧ I.det > 1)).map
      Instance.delta)
    ∧ maxNat ((instances.filter (fun I => I.N = 2 ∧ I.det > 1)).map
      Instance.delta)
    < maxNat ((instances.filter (fun I => I.N = 3 ∧ I.det > 1)).map
      Instance.delta) := by
  rw [max_delta_N1, max_delta_N2, max_delta_N3]
  exact ⟨by decide, by decide⟩

/-- Count of unknots vs nontrivial knots in the family. -/
theorem count_unknots :
    (instances.filter (fun I => I.det = 1)).length = 3 := rfl
theorem count_nontrivial :
    (instances.filter (fun I => I.det > 1)).length = 11 := rfl

/-- Every instance's bridge number is 1 or 2 (no instance has
    b >= 3): the whole family is 2-bridge or the unknot. -/
theorem all_b_le_2 : ∀ I ∈ instances, I.b ≤ 2 := by
  decide
