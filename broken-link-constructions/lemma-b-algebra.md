# Lemma B: algebra / projection angle

Date: 2026-12-14. Status: **Lemma B not proved.** This note proves the
block decomposition and the projection/intersection bounds available
from dimension alone, isolates exactly where they are too weak, and
records computational evidence for a slice-rank defect `r = 1`.
Lean cores: `Research/LemmaBCore.lean`. Script:
`lemma_b_algebra_check.py`. Nothing public.

## 0. Bottom line

Arbitrary-flag rigidity remains open. What is proved here:

1. With `V = P ⊕ A ⊕ B` (paired heads/tails `P`, dim `4m`; aux `A`,
   dim `2m`; Block-2 `B`, dim `m+4`; `n = 7m+4`), the tensor has only
   five component types: `PPP` squaring, `PPA` reciprocal/top,
   `PAA` pin, `PBB` coupling, `BBB` Block-2.
2. At balanced threshold dimension `4m`, dimension alone gives
   `dim π_P(U) ≥ m-4`, `dim(U∩P) ≥ m-4`, `dim(U∩(P⊕A)) ≥ 3m-4`,
   but **no** positive lower bound on aux or Block-2 projections.
   This is the precise weakness: aux is what forces the tower
   (squaring alone has the short solution `v_s = 1`), and dimension
   cannot force aux into the low step.
3. If the other two threshold dimensions sum to more than `12m+10`,
   every vector of `U` lies in `ker L₀ ∩ ker L₁` (pin rank
   contrapositive). At balanced scale `4m+4m` this does not apply:
   the rank bound is `6m+8`, far above `2m-2`.
4. Computationally, transversal deficiency is at most `1` for random
   supports (original and optimal support, `m=3,4,5`), and generic
   slice rank is at least support size for independent coefficients
   (`m=3..6`). This supports defect `ρ(U) ≥ dim U - 1`, but the
   minor-determinant cancellation step is not proved.

Missing: a `T_coupled`-specific slice-rank defect bound plus a
projection lemma using isotropy (not dimension alone) to force aux
projections large enough that pin/reciprocal equations isolate
despite cross-gadget cancellation, or a classification of the
low-slice-rank locus in the unbalanced case.

## 1. Block decomposition

Coordinates per mode: heads `h_s`, tails `τ_s` (`s<2m`, together
`P`), aux `a_j` (`j<2m`, block `A`), Block-2 `b_i` (`i<m+4`,
block `B`). From the generator (`audit_t_coupled.py`):

- `PPP`: squaring gadgets only. Reciprocal/top need an aux
  coordinate, pin needs two, coupling needs two Block-2.
- `PPA` and cyclic rotations: reciprocal gadgets
  `(h_x,h_y,a_{2t})`, `(τ_x,τ_y,a_{2t})` with signs, and top
  gadgets `(h_s,τ_s,a_k)`, `s` top slot, `k` kind.
- `PAA` and rotations: pin gadgets, `L₀(x)P₀(y,z)+cyc` and
  `L₁(x)P₁(y,z)+cyc`, `L₀=h₀+2τ₀`, `L₁=2h₁+τ₁`.
- `PBB` and rotations: coupling, `L₀` against specific Block-2
  pairs `(b_{m+2},b_{m+3})`, `(b_{m+1},b_{m+3})`,
  `(b_{m+1},b_{m+2})` by mode.
- `BBB`: Block-2 doubling chain.
- No `AAA`, `AAB`, `ABB`, `PPB`, `PAB` components.

Consequences for isotropic triples `T(U,V,W)=0`:

- `U∩P, V∩P, W∩P` is squaring-isotropic.
- If `U,V,W ⊆ ker L₀∩ker L₁`, pin and coupling vanish identically;
  only squaring/reciprocal/top/Block-2 remain.
- If `U ⊆ A`, then `T(U,V,W)` involves only reciprocal/top
  (`A,P,P`) and pin (`A,A,P` rotations) terms.
- Squaring alone does **not** force the tower: paired values
  `v_s=1` satisfy `v_{s+2}=v_s²`. Reciprocal (`v_x v_y=1`) and pin
  (`v₀=2`, `v₁=1/2`) are the load-bearing gadgets, and both need
  aux. Any Lemma B proof must therefore force aux participation
  through isotropy/weights, not merely paired-slot projections.

## 2. Projection and intersection bounds at balanced scale

For `dim U = d`, `n=7m+4`:

- `dim(U∩P) ≥ d-(3m+4)`, `dim π_P(U) ≥ d-(3m+4)`;
- `dim(U∩(P⊕A)) ≥ d-(m+4)`, `dim π_{P⊕A}(U) ≥ d-(m+4)`;
- `dim π_A(U) ≥ d-(5m+4)`, `dim π_B(U) ≥ d-6m`: vacuous at
  `d=4m`.

At `d=4m`: paired projection/intersection at least `m-4`,
`P⊕A` intersection at least `3m-4`, aux projection possibly `0`
(`U ⊆ P⊕B` has dimension capacity `5m+4`). Formalized arithmetic:
`optimal_scale_projections` in `LemmaBCore.lean`.

So a balanced threshold triple gives large `P⊕A` intersections
(`≥3m-4` each) on which coupling/Block-2 vanish, leaving
squaring/reciprocal/top/pin. But within `P⊕A`, aux projection can
still be small: `(U∩(P⊕A)) ⊆ P` is dimensionally possible since
`dim P=4m ≥ 3m-4`. Isolating pin/reciprocal equations needs an
isotropy argument: if aux projections of `V,W` are large while
`U∩P` contains a vector with `(L₀,L₁)≠0`, pin terms
`L₀(x)P₀(y_A,z_A)+L₁(x)P₁(y_A,z_A)` must cancel
squaring/reciprocal terms in
`T(x,y,z)=sq(x,y_P,z_P)+rec(x,y_P,z_A)+rec(x,y_A,z_P)
+pin(x,y_A,z_A)+coup(x,y_B,z_B)`.
No dimension count separates these five terms; that separation is
the missing projection lemma.

## 3. Slice-rank defect and dimension profile

If `ρ(U) ≥ dim U - r` for threshold subspaces, isotropy gives
`dim U+dim V+dim W ≤ 2n+r` (`profile_of_slice_defect`, Lean).
Optimal threshold sum is `12m+7`; `2n=14m+8`, so even `r=1`
leaves slack `2m+2`. Dimension profile alone cannot force the
optimal profile; it must be combined with weights/margin or
projection structure.

Evidence for `r=1` (`lemma_b_algebra_check.py`):

- Max transversal (entries distinct in all three coordinates,
  first coordinate in support `S`) has size at least `|S|-1` in
  random tests, original and optimal support, `m=3,4,5`. Worst
  deficiency exactly `1`, e.g. `S=B` block.
- Generic slice rank with independent coefficients on support `S`
  is at least `|S|` in random tests, `m=3..6`, equality at
  `S=` all coordinates.
- Generic vector in `eta⊕Aux` (dim `4m`) has rank exactly `4m`,
  block ranks `PP=4m`, `PA=AP=2m`, `AA=0`, `m=3,4,5`. Since
  `AA=0`, rank `≥ rank PA + rank AP = 4m` by the off-diagonal
  block argument; equality holds.

Gap: transversal size `|S|-1` does not immediately give a nonzero
minor on an arbitrary subspace `U` with support `S`: determinant
terms can cancel, and coefficients of generic `u∈U` are correlated
(e.g. `eta⊕Aux`: support size `6m`, rank `4m`). The needed statement
is that some `(dim U -1)`-minor determinant polynomial does not
vanish identically on `U`. This is a matroid/transversal statement
about coordinate functionals on `U`, not just support size.

## 4. Unbalanced case: ker forcing and its limit

Pin aux-aux block rank is at least `2m-2` unless `L₀(u)=L₁(u)=0`.
Isotropy gives `rank M_u ≤ 2n-dim V-dim W` for `u∈U`. Hence if
`dim V+dim W > 12m+10`, then `U ⊆ ker L₀∩ker L₁`
(`threshold_subset_ker`, `ker_forcing_threshold`, Lean). Pin and
coupling then vanish on `U`, and the problem restricts to
squaring/reciprocal/top/Block-2.

At balanced scale the rank bound is `6m+8`, so no ker forcing.
The unbalanced alternative therefore only controls very unbalanced
thresholds (average other-mode dimension above `6m+5`). Between
balanced `4m` and ker-forcing `6m+5` there is a wide middle regime
where neither projection bounds nor pin rank suffice. Closing it
needs either a stronger slice-rank lower bound in terms of
projections (e.g. `rank PA + rank AP` when `AA` is small) or a
classification of vectors of rank up to `6m+8` — much weaker than
the `2m-2` pin threshold.

Coordinate isotropic triples show unbalanced isotropy is cheap:
max coordinate isotropic sum is `36,50,64,78,92` for `m=2..6`
(ILP), dims e.g. `(46,46,0)` at `m=6`, exceeding optimal sum
`12m+7`. Isotropy of one triple is far from destabilization; nested
thresholds and weights are essential.

## 5. Precise remaining lemmas

Lemma B would follow from either:

**(B1) Slice defect + aux projection.** `ρ(U) ≥ dim U - 1` for
threshold subspaces, plus: at some balanced threshold triple, aux
projections of at least two modes are large enough (dimension
`≥2m-2`?) that pin bilinear forms `P₀,P₁` on the projections
cannot cancel reciprocal/squaring terms, forcing
`L₀=L₁=0` on `U∩P` and reciprocal relations on paired slots.

**(B2) Low-rank classification in the middle regime.** Classify
subspaces `U` with `ρ(U) ≤ 6m+8` and `dim U ≈ 4m`: show either
`U` is close to `eta⊕Aux` form (paired slots with tower ratios)
or aux projection is large. Equality case `eta⊕Aux` has
`PA=AP=2m`, `AA=0`; a stability version of the off-diagonal block
rank bound is the natural target.

**(B3) Weight/margin input.** Use margin `δ ≤ δ_opt ~ 2^{-m}/m²`
and zero-sum weights to exclude the middle regime: thresholds with
dims between `4m` and `6m+5` in two modes force a very negative
weight in the third, whose lowest vector has rank below the pin
threshold or lies in a classified locus.

None of B1–B3 is proved here. B1's defect part has computational
support; B2's equality case is computed; B3 is untouched.

## 6. Verification

- Block decomposition: from generator entry types, checked by
  type-count script during drafting.
- `lemma_b_algebra_check.py`: block ranks and coordinate isotropic
  ILP run exact/numerical as tabulated; transversal and support-rank
  sections are randomized ILP/numerical evidence, `m=3..6`.
- Lean `Research/LemmaBCore.lean`: 12 theorems, abstract arithmetic
  cores (profile, projection/intersection, ker forcing, dichotomy,
  transversal defect arithmetic). Compiles clean exit 0, no
  warnings, zero sorry/admit/custom axioms; `#print axioms` on
  profile/projection/ker/transversal theorems: standard only
  (`propext`, `Classical.choice`, `Quot.sound`).

## 7. Integrated sub-angles (2026-12-14)

Three parallel angles completed; details in their own notes.

**Profile (`lemma-b-profile.md`).** Dimension profile alone does not
force balanced `4m` thresholds or large projections. Countermodel
profiles satisfy extremal/mass/pin/`r=0` defect bounds with balanced
level only `3m`, or with `d_M(0)=1` forcing a rank-`≤1` lowest
vector in `ker L₀∩ker L₁`. Optimal calibration: lowest eigenspaces
`(4m+1,4m+3,4m+3)`, zero thresholds `(4m+1,5m+2,5m+2)`. Large
intersections with block complements are the usable isolation route,
but restricted isotropic triples there are large/asymmetric
computationally. Missing: classification of short balanced
flag-compatible isotropic triples with dims in `[2m,4m)`, critical
case `3m`. Slice defect `r=O(1)` alone would not suffice.

**Slice defect (`lemma-b-slice-rank.md`).** `ρ(U)≥dim U-1` not
proved; no counterexample found, evidence points to `r=0`.
Proved: entry-label structure (unique label except pin/coupling
`L₀/L₁` pairs), valuation/dominance minor lemma making cancellation
precise, block inequality `rank ≥ PA+AP-AA+BB`, equality upper
bounds for `eta⊕Aux`, `eta⊕Aux⊕B`, tangent isotropic triple from a
defect subspace. Transversal deficiency `≤1` does not imply rank
bound (`eta⊕Aux`: support `6m`, transversal `6m`, rank `4m`).
Equality cases isolated; perturbations jump to full rank.

**Low rank (`lemma-b-low-rank.md`, mode 1).** Classification through
rank 4 proved. Improved pin bound: `(L₀,L₁)≠0 ⇒ rank ≥2m`
(`L₀`-only `≥2m+1`), so rank `<2m ⇒ u∈ker L₀∩ker L₁`.
`p(u)≠0 ⇒ rank ≥5`; `a(u)≠0 ⇒ rank ≥4`, equality only
`a₂`/`a_{2m-1}` lines. Minimum nonzero rank `2`, exactly `b₀` line,
`b₁` line, `span{b_{m+2},b_{m+3}}\{0}`. Rank 3 ⇒ pure Block-2;
rank 4 ⇒ pure Block-2 or `a₂/a_{2m-1}` line. Subspace corollaries:
`ρ(U)≤2 ⇒ dim U≤2`; `ρ(U)≤4 ⇒ U⊆B` or aux line. Rank 5/6
classification and middle-slot mixing bound remain open; modes 2/3
not classified.

Net: unbalanced end is now classified through rank 4 and ker-forced
below `2m`; balanced/middle regime (`3m`–`4m` thresholds, defect
bound, aux projection isolation) is the remaining core of Lemma B.
