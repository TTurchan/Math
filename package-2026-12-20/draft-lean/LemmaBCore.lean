import Mathlib.Tactic

/-!
# LemmaBCore.lean

Abstract cores for Lemma B (arbitrary-flag rigidity for `T_coupled`),
see `~/workspace/quantum-lifting/lemma-b-algebra.md`.

Scope, honestly: dimension-profile arithmetic from a slice-rank defect
bound, projection/intersection dimension bounds, the pin-rank
contrapositive forcing a threshold subspace into `ker L₀ ∩ ker L₁`,
and the balanced/unbalanced arithmetic dichotomy.  These do not prove
Lemma B: the missing steps are a `T_coupled`-specific slice-rank defect
bound and a projection lemma isolating pin/reciprocal/squaring
equations despite cross-gadget cancellation.
-/

namespace Research.LemmaBCore

/-- Dimension profile from slice-rank defect: if generic slice rank
`ρ(U) ≥ dim U - r` and isotropy gives `dim V + dim W ≤ 2n - ρ(U)`,
then `dim U + dim V + dim W ≤ 2n + r`. -/
theorem profile_of_slice_defect
    {n dU dV dW rho r : ℤ}
    (hdefect : dU - r ≤ rho)
    (hiso : dV + dW ≤ 2 * n - rho) :
    dU + dV + dW ≤ 2 * n + r := by
  linarith

/-- Cyclic profile: the same bound from any one mode's defect. -/
theorem profile_cyclic
    {n dU dV dW rhoU rhoV rhoW r : ℤ}
    (hU : dU - r ≤ rhoU) (_hV : dV - r ≤ rhoV) (_hW : dW - r ≤ rhoW)
    (hisoU : dV + dW ≤ 2 * n - rhoU)
    (_hisoV : dU + dW ≤ 2 * n - rhoV)
    (_hisoW : dU + dV ≤ 2 * n - rhoW) :
    dU + dV + dW ≤ 2 * n + r ∧
    dU + dV + dW ≤ 2 * n + r ∧
    dU + dV + dW ≤ 2 * n + r := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Intersection dimension bound, arithmetic form: a subspace `U` of
dimension `d` in an `n`-dimensional space meets a coordinate block
`W` of dimension `w` in dimension at least `d + w - n`. -/
theorem intersection_dim_ge
    {n d w dinter dsup : ℤ}
    (hformula : dinter + dsup = d + w)
    (hsup : dsup ≤ n) :
    d + w - n ≤ dinter := by
  linarith

/-- Projection dimension bound, arithmetic form: the projection of
`U` (dimension `d`) to a coordinate block has dimension at least
`d - (n - w)`, where `w` is the block dimension, since the kernel of
the projection is `U ∩ Wᶜ` of dimension at most `n - w`. -/
theorem projection_dim_ge
    {n d w dproj dker : ℤ}
    (hranknullity : dproj + dker = d)
    (hker : dker ≤ n - w) :
    d - (n - w) ≤ dproj := by
  linarith

/-- Concrete projection bounds at the optimal scale `d = 4m`,
`n = 7m + 4`, blocks `P` (paired heads/tails, dim `4m`), `A` (aux,
dim `2m`), `B` (Block-2, dim `m + 4`): paired projection and
`P`-intersection are at least `m - 4`, `P ⊕ A`-intersection at least
`3m - 4`, while aux and Block-2 projections have no positive bound
from dimension alone. -/
theorem optimal_scale_projections
    {m d projP interP interPA : ℤ}
    (hd : d = 4 * m)
    (hprojP : d - (3 * m + 4) ≤ projP)
    (hinterP : d + 4 * m - (7 * m + 4) ≤ interP)
    (hinterPA : d + 6 * m - (7 * m + 4) ≤ interPA) :
    m - 4 ≤ projP ∧ m - 4 ≤ interP ∧ 3 * m - 4 ≤ interPA := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Pin-rank contrapositive for one vector: if slice rank below
`2m - 2` forces `L₀ = L₁ = 0` (the pin aux-aux block has rank at
least `2m - 2` unless both pin forms vanish), then any vector of
rank at most `K < 2m - 2` lies in `ker L₀ ∩ ker L₁`. -/
theorem mem_ker_of_rank_lt
    {m K rank L0 L1 : ℤ}
    (hpin : L0 ≠ 0 ∨ L1 ≠ 0 → 2 * m - 2 ≤ rank)
    (hrank : rank ≤ K)
    (hK : K < 2 * m - 2) :
    L0 = 0 ∧ L1 = 0 := by
  by_contra h
  push Not at h
  have hne : L0 ≠ 0 ∨ L1 ≠ 0 := by
    by_cases h0 : L0 = 0
    · right
      exact fun h1 => h h0 h1
    · left
      exact h0
  have := hpin hne
  linarith

/-- Threshold subspace forced into `ker L₀ ∩ ker L₁`: if every vector
of `U` has slice rank at most `2n - dim V - dim W` (isotropy) and
that bound is below `2m - 2`, then every vector of `U` satisfies
`L₀ = L₁ = 0`.  Abstract form over a predicate `memU`. -/
theorem threshold_subset_ker
    {m n dV dW : ℤ} {ι : Type*}
    (rank L0 L1 : ι → ℤ) (memU : ι → Prop)
    (hpin : ∀ u, memU u → (L0 u ≠ 0 ∨ L1 u ≠ 0) → 2 * m - 2 ≤ rank u)
    (hiso : ∀ u, memU u → rank u ≤ 2 * n - dV - dW)
    (hsmall : 2 * n - dV - dW < 2 * m - 2) :
    ∀ u, memU u → L0 u = 0 ∧ L1 u = 0 := by
  intro u hu
  exact mem_ker_of_rank_lt (hpin u hu) (hiso u hu) hsmall

/-- When the ker-forcing applies at `n = 7m + 4`: it needs
`dim V + dim W > 12m + 10`, i.e. average threshold dimension above
`6m + 5` in the other two modes.  At the balanced optimal scale
`dim V = dim W = 4m` it does not apply; the rank bound there is
`6m + 8`, far above `2m - 2`. -/
theorem ker_forcing_threshold
    {m dV dW : ℤ}
    (h : 2 * (7 * m + 4) - dV - dW < 2 * m - 2) :
    12 * m + 10 < dV + dW := by
  linarith

theorem balanced_rank_bound
    {m : ℤ} :
    2 * (7 * m + 4) - 4 * m - 4 * m = 6 * m + 8 := by
  ring

/-- Balanced/unbalanced dichotomy, arithmetic form: either all three
threshold dimensions are at least `4m` (balanced, optimal scale) or
one is below `4m`. -/
theorem balanced_or_unbalanced
    {m dU dV dW : ℤ} :
    (4 * m ≤ dU ∧ 4 * m ≤ dV ∧ 4 * m ≤ dW) ∨
    dU < 4 * m ∨ dV < 4 * m ∨ dW < 4 * m := by
  by_cases hU : 4 * m ≤ dU <;> by_cases hV : 4 * m ≤ dV <;>
    by_cases hW : 4 * m ≤ dW <;> simp_all

/-- Support-size lower bound for a generic vector: if a subspace of
dimension `d` is supported on a coordinate set of size `s`
(coordinate functionals outside the set vanish on it), then
`d ≤ s`.  Arithmetic form via injectivity of projection to the
support. -/
theorem dim_le_support
    {d s dproj : ℤ}
    (hinj : d ≤ dproj)
    (hproj : dproj ≤ s) :
    d ≤ s := by
  linarith

/-- Transversal rank bound, arithmetic form: a transversal of size
`t` in the support with an isolated minor gives slice rank at least
`t`; combined with transversal deficiency at most `1` on a support
of size `s ≥ d`, generic slice rank is at least `d - 1`, i.e.
defect `r = 1`.  The isolation/cancellation step is the missing
mathematics; this records only the arithmetic. -/
theorem defect_one_of_transversal
    {d s t rho : ℤ}
    (hds : d ≤ s)
    (htrans : s - 1 ≤ t)
    (hrank : t ≤ rho) :
    d - 1 ≤ rho := by
  linarith

end Research.LemmaBCore
