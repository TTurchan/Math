# Null-cone B-pair statements (2026-12-23)

Full notes/scripts in private archive; manifest SHA-256:
6791f0bd06a1d7135d3d3c6c2f6faadc5b2bb88c6ca2351ba4222132c7f9fd7a

Setting: T_coupled on (C^n)^3, n=7m+4. Slotwise pairwise vanishing:
T(U,V,.)=T(.,V,W)=T(U,.,W)=0.

Proved:
- Coordinate subspaces: dimU+dimV+dimW <= n for all m>=1 (explicit
  triangle partition of the pair graph into n triangles). Balanced
  coordinate maximum is 7m/3+O(1), not 2m (17,19,21,23,26 at
  m=8..12, exact ILP; segment construction lower bound).
- Arbitrary subspaces, pair bound: dimU+dimV <= n (and slot
  permutations), via an explicit invertible slice; balanced
  <= floor(7m/2)+2. Also sum of PA-projection dimensions <= 9m+1.
- Literal-cyclic reading: augmentation reduction to Block-1/Block-2
  gates with corrected constants (gates as first stated false by +1
  each); triple <= 41m/4+18 in that reading only.

Open: arbitrary-subspace B-pair sum <= n (slotwise); slotwise
Block-2 bound; Gate B1' augmented Block-1 triple <= 6m+3; Chain gate.
No counterexample found: balanced d=2m+1 residual >=1.18 (m=3..6),
sum=n+1 generic shapes >=2.45 (numerical, not certificates).
