# B-pair total bound — statements (2026-12-26, run B)

Statements only. Full notes, check scripts and independent
assembly audit are in a private archive; PRIVATE-MANIFEST.sha256
hashes them. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; c_M in {0,1,2} the
per-mode border pin rank, C = sum c_M. Total means
dim U + dim V + dim W; C* is the optimal constant in
total <= 7m + C*. Slack is defined by
total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms. Prior state: slack >= C + 2 every pattern, m >= 4,
total <= 7m + 8, C* in [4, 8] for m >= 5.

## Proved (this run, modulo previously audited inputs)
- Slack >= C + 3 on 8 of 11 cyclic c-patterns, m >= 4:
  (0,0,0) >= 3, (1,0,0) >= 4, (1,1,0) >= 5, (2,1,0) >= 6,
  (2,0,1) >= 6, (2,1,1) >= 7, and (1,1,1) >= 7 = C + 4.
  (2,2,1) improves uniformly to slack >= 2m for m >= 3
  (total <= 5m + 15); (2,2,2) slack >= 2m stands, so it
  exceeds C + 3 for m >= 5. Global bound unchanged:
  total <= 7m + 8, m >= 4; C* in [4, 8], m >= 5.
- Pair forcing needs no odd-pin hypothesis, in both
  directions: an independent coordinate pair in a mode
  forces both matching border functionals in each
  neighbouring mode to vanish (elimination between the
  pin equations, coefficients 1 vs 2, cancels the pin
  terms). This supersedes the previous odd-pin-vanishing
  hypothesis. It does not license single-coordinate charges
  or active forcing from a non-exact mode; substitutes are
  span pricing (a coordinate outside the pin span forces
  its matching border functional to vanish) and
  bar-odd-pin pricing, both proved this run.
- Near-maximal core pricing adapted beyond the no-zero
  patterns: priced equality in every lambda-nonzero mode
  plus overlap equality there and at least two
  lambda-nonzero modes forces a pi_B deficit unit.
- Blockers at C + 2, exactly classified: (2,0,0) every
  m >= 4 — 26 abstract level-1 data / 16 types, pi and
  overlap deficits 0, maximal profile beyond level 1,
  (core, chain rank) = (3, m + 1) forced; (2,2,0) every
  m >= 4 — two configurations (sparse active shape with
  bracket unit in a specified mode or pi deficit, and an
  even-pair shape), maximal tail; (2,2,2) at m = 4 only —
  one source class, level-1 support <= 1 per mode,
  two core patterns, abstract border-system examples show
  border pricing alone cannot kill it.
- m = 3: total <= 31 stands; (2,2,1) improves to <= 30.
- Independent assembly audit (including a cross-front
  import note): combined claim stands with strengthening
  corrections, modulo previously audited inputs (slack
  identity, pi_B <= m + 4 extras-free, profile inputs,
  square pivot, chain bound p <= m + 2, script-verified
  form projections). No double-counting, no circularity.

## Computationally verified
- Front and cross check scripts rerun exact (exit 0) in
  the audit: projected forms m = 3..12, special forms
  m = 3..8, abstract superset enumerations of equality
  data with exact survivor counts, pricing arithmetic.
  Scripts do not verify the analytic lemmas or cited inputs.
- Search (scoped, new seed): 91,277 screened stages
  (67,323 at m = 4, 5, 6; 23,954 at m = 3), roughly
  double the previous run with widened families. Smallest
  margin slack - C = 6 (max total 7m + 4, type (2,0,0));
  margin <= 5 in 0 stages; m = 3 max total 25 in scope;
  40 headline attainers replayed over Q. Empirical
  C* = 4, scoped to the families searched; absence is
  evidence, not proof.

## Open
- Next unit total <= 7m + 7 (m >= 5) needs slack >= C + 3
  at (2,0,0) and (2,2,0); m = 4 also needs (2,2,2).
  Missing in each case is a descent/core/top coupling
  against maximal profile plus forced core equality;
  level-1 and border pricing alone are saturated.
- Optimal constant C* in [4, 8] for m >= 5; empirical 4.
  Slotwise B-pair itself (total <= n) remains open.
