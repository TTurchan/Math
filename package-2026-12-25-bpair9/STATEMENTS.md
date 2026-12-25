# B-pair total bound — statements (2026-12-25, run A)

Statements only. Full notes, check scripts and independent audit
are in a private archive; PRIVATE-MANIFEST.sha256 hashes them.
Audit corrections incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; S_t level-t increment
sum in the PA one-extra formulation; pi_PA, pi_B projections
to the PA (6m) and B (m+4) coordinate blocks; border = level-0
plus extra functionals, f_M its per-mode rank; c_M in {0,1,2}
the per-mode border pin rank, C = sum c_M. Total means
dim U + dim V + dim W; C* is the optimal constant in
total <= 7m + C*.

## Proved
- Total bound: total <= 7m + 13 for m = 4, total <= 7m + 12
  for m >= 5, and total <= 35 for m = 3. Hence C* in [4, 13]
  for m = 4 and C* in [4, 12] for m >= 5 (lower end from the
  coordinate total 7m + 4). This combines the audit repair
  (total <= 7m + 13 for m >= 4, tight configuration impossible)
  with pattern pricing: slack >= 2 whenever C >= 3, i.e.
  total <= 7m + 8 + C for C >= 3, with stronger S-deficit
  pricing at C = 5 (total <= 6m + 17) and C = 6
  (total <= 5m + 20); C <= 2 gives total <= 7m + 12 directly.
  The m = 4 case C = 5 is what leaves 7m + 13 there.
- pi_B bound extras-free: sum dim pi_B <= m + 4 now holds for
  actual triples, m >= 3, without the abstract "extras"
  equations, and is sharp (attained at (p, core) = (m, 4) and
  (m+1, 3) in the chain/core decomposition). This makes the
  earlier total <= 7m + 14 unconditional; the tight
  configuration (C = 4, S-sum maximal, sum pi_B = m + 4,
  border maximal) is impossible, giving the unit above.
- Pattern lemma false: C <= 4 is false — C = 6 is attained
  for every m >= 3, as are the patterns (2,1,1) and (2,2,1)
  (1-dimensional witnesses; maximal enlargement keeps C = 5
  resp. 6 at total far below 7m + 4). C alone carries no
  near-tightness; high C is priced by deficit (slack >= 2 at
  C >= 3), not excluded. Coordinate infeasibility of these
  patterns is a coordinate-only fact. Exact existence of
  (1,1,1) remains open.
- Correction: sum dim tilde <= m + 6, core <= 3 and inc <= 5
  (and the (p, core) equality classification) are statements
  about the abstract extras system only, not actual triples;
  the derived sum contrib <= 21 is replaced by <= 22 via
  core <= 4. Earlier uses are superseded by the extras-free
  pi_B bound and core pricing above.

## Computationally verified
- Front and audit check scripts rerun exact (exit 0), except
  the long search script, whose claims are scoped as below.
  Pattern witnesses contracted exact m = 3..12 (finite entry
  inspection, all m >= 3).
- Search (scoped): coordinate ILP exact for m = 3..10 gives
  coordinate total max exactly 7m + 4; 16468 screened stages
  across the searched families found nothing above 7m + 4,
  so empirically C* = 4 — scoped to those families, which
  missed the low-total C = 5, 6 examples above.

## Open
- Optimal total constant C* in [4, 12] for m >= 5 ([4, 13]
  for m = 4); empirical value 4.
- Max border b, sharp b + S_1, (1,1,1) exact existence,
  m = 3 total below 35; slotwise B-pair itself (total <= n)
  and Profile I.
