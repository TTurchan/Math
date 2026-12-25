# B-pair total bound — statements (2026-12-25, run B)

Statements only. Full notes, check scripts and independent audit
are in a private archive; PRIVATE-MANIFEST.sha256 hashes them.
No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; S_t level-t increment
sum in the PA one-extra formulation; border = level-0 plus extra
functionals, f_M its per-mode rank; c_M in {0,1,2} the per-mode
border pin rank, C = sum c_M. Total means dim U + dim V + dim W;
C* is the optimal constant in total <= 7m + C*. Slack is defined
by total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms (S-deficit, border deficit, pi_B deficit, overlap excess).

## Proved
- Total bound improved by one unit: total <= 7m + 11 for
  m >= 5, total <= 40 = 7m + 12 for m = 4, total <= 35 for
  m = 3 (unchanged). Hence C* in [4, 11] for m >= 5 and
  C* in [4, 12] for m = 4 (lower end from the coordinate total
  7m + 4); gap to n is 7 for m >= 5.
- Level-1 pricing: S_1 <= 4 whenever C >= 3 (m >= 3),
  improving S_1 <= 5. Key step: a mode with nonzero level-1
  even-aux class forces its predecessor mode to have c = 0.
  Hence slack >= 3 at C >= 3 (m >= 4), total <= 7m + 7 + C
  there: 7m + 10 at C = 3, 7m + 11 at C = 4. Independently,
  slack >= 3 at C = 4 also follows by joint S_1/border
  pin-counting (S_1 = 5 forces border deficit >= 2).
- C = 2 pricing: slack >= 1 at C = 2 (m >= 4), both patterns
  (1,1,0) and (2,0,0); the latter by a new pin lemma (border
  maximality in the two c = 0 modes forces S_1 <= 5). So
  total <= 7m + 11 at C = 2. C <= 1 gives the same directly.
- C = 5, m = 5: slack >= 4, total <= 46 = 7m + 11, closing
  the last small-m case at that level (C = 5, m >= 6 and
  C = 6 were already stronger). At m = 4, C = 5 and C = 6
  each give total <= 40, which is what leaves 7m + 12 there.
- Audit: the (1,1,0) case already followed from earlier
  bracket pricing (needs only two modes with c >= 1); the
  earlier S_1 <= 5 proof was audited sound, with its form
  projections now checked in full.

## Computationally verified
- S_1, C = 2, border and audit check scripts rerun exact
  (exit 0): projected forms m = 3..12, case enumerations,
  slack arithmetic m = 4..200.
- Search (scoped): 18225 screened stages at m = 4, 5, 6 in
  families wider than the previous run; max S_1 at C >= 3
  was 4 (0 stages with S_1 >= 5), min slack 8 at C = 2 and
  2m + 11 at C = 4; coordinate ILP exact m = 4..8. Empirical
  C* = 4, scoped to the families searched. No sparse (1,1,1)
  example found (scoped negative).

## Open
- Optimal total constant C* in [4, 11] for m >= 5
  ([4, 12] for m = 4); empirical value 4. Next unit
  total <= 7m + 10 needs slack >= C at every C, in
  particular slack >= 2 at C = 2 and slack >= 4 at C = 4.
- Sharpness of S_1 = 4 at C >= 3; (1,1,1) exact existence;
  m = 3 total below 35; slotwise B-pair itself (total <= n)
  and Profile I.
