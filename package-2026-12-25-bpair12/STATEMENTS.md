# B-pair total bound — statements (2026-12-25, run D)

Statements only. Full notes, check scripts and independent
assembly audit are in a private archive; PRIVATE-MANIFEST.sha256
hashes them. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; c_M in {0,1,2} the
per-mode border pin rank, C = sum c_M. Total means
dim U + dim V + dim W; C* is the optimal constant in
total <= 7m + C*. Slack is defined by
total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms (S-deficit, border deficit, pi_B deficit, overlap excess).

## Proved
- Total bound improved by one unit: slack >= C + 1 for every
  c-pattern, m >= 4, hence total <= 7m + 9 for m >= 4
  (in particular <= 37 at m = 4). Hence C* in [4, 9] for
  m >= 5 (lower end from the exact attainer total 7m + 4);
  gap to n is 5.
- C <= 2 branch: slack >= 2 at C = 0 and C = 1, slack >= 3
  at C = 2 (m >= 4). Mechanism: even pins — a maximal mode
  kills the whole level-1 p in the next mode, not just its
  odd part, so per-mode level-1 increments are priced by the
  previous mode's border deficit.
- C = 3, orientation (2,1,0): slack >= 4 (m >= 4), pricing
  the one non-exact mode through pin equations the previous
  joint bound did not charge. Other C = 3 patterns were
  already at slack >= 4 ((2,0,1)) and >= 5 ((1,1,1)).
- C = 4, pattern (2,2,0): slack >= 5 (m >= 4); all three
  previous slack-4 equality shapes killed at level 1 /
  border by pin-left projections. (2,1,1) was already >= 5.
- C = 5, 6: slack >= 2m - 2 at (2,2,1) and >= 2m - 1 at
  (2,2,2), m >= 4, by combining the aux-support S-profile
  bound jointly in s_1 with exact pin-charge minima.
- m = 3: total <= 32 stands (headline unimproved), but the
  blockers narrow to the two no-zero patterns (2,2,1) and
  (2,2,2); every other pattern gives total <= 31 at m = 3.
- Independent assembly audit: slack >= C + 1 for every
  pattern, m >= 4, stands modulo previously audited inputs
  (slack identity and component nonnegativity including
  pi_B <= m + 4 extras-free, profile inputs, square pivot,
  S_1 <= 4 at C >= 3, bracket >= 1 when at least two modes
  have c >= 1, script-verified form projections). Two
  wording-level corrections, neither load-bearing: there
  are 11 cyclic c-patterns, not 10 ((2,1,0) splits into two
  orientations); one listed slack-5 shape at (2,2,0) in fact
  has slack >= 6 via bracket >= 1.

## Computationally verified
- C <= 2, C = 3, C = 4 and C = 5/6 check scripts rerun exact
  (exit 0), independently rerun in the assembly audit:
  projected forms m = 3..12, case enumerations, slack and
  profile arithmetic.
- Search (scoped): 30840 screened stages at m = 4, 5, 6 plus
  38 coordinate-ILP stages at m = 7, 8; smallest margin
  slack - C = 6 (max total 7m + 4, type (2,0,0)), margin
  <= 5 in 0 stages; exact concentrated attainers give
  slack 8 at each of C = 0, 1, 2 (totals 7m + 2, 7m + 3,
  7m + 4); 36 headline attainers replayed over Q. Empirical
  C* = 4, scoped to the families searched. No (1,1,1)
  example found (scoped).

## Open
- Optimal total constant C* in [4, 9] for m >= 5; empirical
  value 4. Next unit total <= 7m + 8 needs slack >= C + 2
  at every pattern (already known at (0,0,0), (1,1,1), and
  (2,2,1)/(2,2,2) for m >= 5).
- m = 3 total below 32 (blocked only by (2,2,1), (2,2,2));
  (1,1,1) exact existence; slotwise B-pair itself
  (total <= n) and Profile I.
