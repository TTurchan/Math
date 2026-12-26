# B-pair total bound — statements (2026-12-26, run A)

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
- Total bound improved by one unit: slack >= C + 2 for every
  c-pattern, m >= 4, hence total <= 7m + 8 for m >= 4
  (in particular <= 36 at m = 4). Hence C* in [4, 8] for
  m >= 5 (lower end from the exact attainer total 7m + 4);
  gap to n is 4.
- Mechanism (new): pin-left pricing. A present level-1
  coordinate, or an independent coordinate pair in a mode
  whose odd pin vanishes, forces matching border functionals
  in the next mode to vanish, so coordinates price in both
  neighbouring modes, escaping only via rank/border collapse.
  No charge is taken from a mode whose odd pin is not known
  to vanish.
- C <= 2: slack >= 3 at (1,0,0), >= 4 at (1,1,0) and
  (2,0,0), m >= 4 ((0,0,0) already >= 2). The (2,0,0)
  branch was the last blocker: six explicit equality shapes
  survived level-1 pricing and were killed by pin-left
  pricing into a maximal neighbouring mode.
- C = 3, 4: slack >= 5 at (2,1,0) and (2,0,1), >= 6 at
  (2,1,1) and (2,2,0), m >= 4 ((1,1,1) already >= 5).
  Joint-bound equality data classified (19 and 32 abstract
  data) and killed by pin-left union pricing.
- C = 5, 6, uniform extra unit: slack >= 2m - 1 at
  (2,2,1) and >= 2m at (2,2,2) for all m >= 3, by
  near-maximal core pricing (no f-maximality needed);
  total <= 5m + 16 in both patterns.
- m = 3 closed at the previous headline: total <= 31 in
  all 11 c-patterns (the two no-zero patterns (2,2,1),
  (2,2,2) were the blockers; slack >= C there at m = 3).
- Independent assembly audit: the combined claim stands
  modulo previously audited inputs (slack identity and
  component nonnegativity including pi_B <= m + 4
  extras-free, profile inputs, square pivot, S_1 <= 4 at
  C >= 3, bracket >= 1 when at least two modes have
  c >= 1, chain bound p <= m + 2, script-verified form
  projections). Corrections, none load-bearing: pin-left
  lemma hypothesis is actual odd-pin vanishing, not
  pattern-exactness; a flagged core-pricing adaptation in
  one front is bypassed by a pin-left kill and is not
  load-bearing.

## Computationally verified
- Five front check scripts rerun exact (exit 0),
  independently rerun in the assembly audit: projected
  forms m = 3..12, abstract superset enumerations of
  equality data, pricing minima, slack arithmetic. Scripts
  do not verify the analytic lemmas or cited inputs.
- Search (scoped, new seed): 32576 screened stages at
  m = 4, 5, 6 and 13974 at m = 3; smallest margin
  slack - C = 6 (max total 7m + 4, type (2,0,0)), margin
  <= 5 in 0 stages; no blocker stage has border deficit
  <= 5, while every previous equality profile needed
  <= 3; m = 3 max total 25 in scope; 33 headline attainers
  replayed over Q. Empirical C* = 4, scoped to the
  families searched. No (1,1,1) example found (scoped).

## Open
- Optimal total constant C* in [4, 8] for m >= 5; empirical
  value 4. Next unit total <= 7m + 7 needs slack >= C + 3
  at every pattern; equality shapes classified only at
  (2,2,0) and at (2,2,1)/(2,2,2) for m = 4 (m >= 5 there
  already exceeds C + 3), unclassified elsewhere.
- Slotwise B-pair itself (total <= n), Profile I, and
  (1,1,1) exact existence.
