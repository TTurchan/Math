# B-pair / Level Increment progress — statements (2026-12-24, run C)

Statements only. Full notes, check scripts and independent audit
are in a private archive; PRIVATE-MANIFEST.sha256 hashes them.
Audit corrections incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise = arbitrary subspaces per slot,
S_t = level-t increment sum over the three modes in the PA
one-extra formulation, s_t its P-rank part, a_t^M per-mode aux
ranks, S_t = s_t + sum_M a_t^M. Excess means S_t = 7 (baseline 6).

## Proved / realised
- Rigid s_t = 2 excess is REALISED for every 3 <= t <= m-1:
  explicit rational triple, S_t = 7, s_t = 2,
  (a_t^M) a permutation of (2,2,1), inc_t = (3,1,3),
  inc_s = 0 for s != t, s_{t-1} = 0. So both interior excess
  shapes (concentrated s_t = 4, t >= 4; rigid s_t = 2, t >= 3)
  occur, and neither occurs at t = 2.
- Downward deficit: concentrated excess (s_t = 4, S_t = 7)
  forces S_{t-1} <= 4; rigid excess (s_t = 2, S_t = 7) forces
  S_{t-1} <= 5; both for 3 <= t <= m-1. Hence no adjacent
  interior excess, interior pair S_{t-1} + S_t <= 13, and
  prefix sum_{ell <= t} S_ell <= 6t for t <= m-2.
- Top level: S_{m-1} <= 7 for all s_{m-1}; s_{m-1} = 3 gives
  S_{m-1} <= 6; s_{m-1} = 5 excess impossible. Top excess
  shapes are exactly: s = 2 rigid, s = 4 concentrated,
  s = 4 non-concentrated (unique bar pattern), s = 6.
  Top non-concentrated excess forces S_{m-2} <= 4.
- Averaged Level Increment CLOSED for m >= 4:
  sum_{t=1}^{m-1} S_t <= 6(m-1). Pair sum <= 13 everywhere;
  pair 14 excluded. (m = 3 retains a +1 gap.)

## Computationally verified
- Rigid triple exact over Q, m = 4..10, all equations/pairs.
- Deficit/top form identities exact, m = 4..9.
- Search (screened families, exact attainers): no downward-
  deficit counterexample m = 5..8 (max S_{t-1} = 2 over 727
  excess levels); top max S_{m-1} = 7, m = 5..8. Search
  families missed the rigid example; absence claims are
  scoped to the families searched.

## Open
- Exact existence of top s = 4 non-concentrated / s = 6 excess
  (abstract data only); sharpness of deficit bounds 4/5 and of
  total 6(m-1); m = 3 averaged gap; slotwise B-pair itself
  (dim U + dim V + dim W <= n) and Profile I.
