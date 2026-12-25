# B-pair total bound — statements (2026-12-25, run C)

Statements only. Full notes, check scripts and independent
assembly audit are in a private archive; PRIVATE-MANIFEST.sha256
hashes them. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; S_t level-t increment
sum in the PA one-extra formulation; border = level-0 plus extra
functionals, f_M its per-mode rank; c_M in {0,1,2} the per-mode
border pin rank, C = sum c_M. Total means dim U + dim V + dim W;
C* is the optimal constant in total <= 7m + C*. Slack is defined
by total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms (S-deficit, border deficit, pi_B deficit, overlap excess).

## Proved
- Total bound improved by one unit: total <= 7m + 10 for
  m >= 4 (in particular <= 38 at m = 4), total <= 32 at m = 3.
  Equivalently slack >= C for every c-pattern, m >= 4.
  Hence C* in [4, 10] for m >= 4 (lower end from the
  coordinate total 7m + 4); gap to n is 6. Slack = C equality
  is nowhere excluded; empirically min slack - C = 6.
- C <= 2 branch: slack >= 2 at C = 2 and slack >= 1 at C = 1
  (m >= 4; the C = 1 case was missing from the previous
  run's next-gate shorthand). Mechanism: odd pin pricing —
  border maximality in a mode forces the next mode's odd
  level-1 aux class and odd level-1 coordinates to vanish.
  Consequences: border maximal everywhere forces S_1 <= 4 at
  (2,0,0) and (1,0,0), S_1 <= 3 at (1,1,0); S_1 >= 6 forces
  border deficit >= 2 at (2,0,0); S_1 <= 5 unconditionally
  at (1,1,0).
- C >= 3 branch: joint bound slack >= max(0, 6 - S_1) +
  max(bracket, pin deficit), where pin charges come only
  from modes whose odd aux class vanishes exactly. Pattern
  minima: slack >= 3,4,5 at C = 3 patterns (2,1,0),(2,0,1),
  (1,1,1); >= 4,5 at C = 4 patterns (2,2,0),(2,1,1);
  >= 5 at C = 5; >= 6 at C = 6. In particular slack >= 4
  at C = 4 (the previous run's named gate) and slack >= 5
  at C = 5 for all m >= 4, including m = 5, 6.
- Bonuses: pin lemma f_def >= ceil(s_1/2) whenever the odd
  aux class vanishes exactly (C = 4, 5), s_1 the level-1
  P-rank; C = 5 slack >= m + 1 for m >= 5. Aux-support
  lemma: a_t^M >= 1 at interior level 1 <= t <= m - 2 forces
  c_prev(M) = 0, so sum a_t <= 2 * #{c_M = 0}; no-zero
  patterns have S-deficit >= 2m - 5.
- Independent assembly audit: total <= 7m + 10 for m >= 4
  stands modulo previously audited inputs (slack identity
  and component nonnegativity including pi_B <= m + 4
  extras-free, profile inputs, square pivot, S_1 <= 4 at
  C >= 3, bracket >= 1 when at least two modes have c >= 1,
  script-verified form projections). Corrections recorded:
  a prior "S_{m-2} <= 4" parenthetical is false in the rigid
  case (only <= 5; not load-bearing); the joint bound's pin
  deficit must be defined with charges only from
  odd-aux-exact modes.

## Computationally verified
- Audit, C = 2, C = 4 and level-2 check scripts rerun exact
  (exit 0), independently rerun in the assembly audit:
  projected forms m = 3..12, case enumerations, slack and
  profile arithmetic.
- Search (scoped): 16030 screened stages at m = 4, 5, 6;
  0 stages with slack < C, 0 with slack = C, minimum margin
  slack - C = 6 (at C = 2); min slack 9 at C = 1, 2m + 11
  at C = 3, 4, 24/27/29 at C = 5 (m = 4, 5, 6); coordinate
  ILP exact m = 4..8. Empirical C* = 4, scoped to the
  families searched. No (1,1,1) example found (scoped).

## Open
- Optimal total constant C* in [4, 10] for m >= 4;
  empirical value 4. Next unit total <= 7m + 9 needs
  slack >= C + 1 at every C; equality shapes for slack = C
  are isolated at C = 4 (three shapes) and C = 2, none
  excluded or attained.
- Sharpness of S_1 = 4 at C >= 3; (1,1,1) exact existence;
  m = 3 total below 32; slotwise B-pair itself (total <= n)
  and Profile I.
