# B-pair total bound — statements (2026-12-24, run D)

Statements only. Full notes, check scripts and independent audit
are in a private archive; PRIVATE-MANIFEST.sha256 hashes them.
Audit corrections incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; S_t level-t increment
sum in the PA one-extra formulation; pi_PA, pi_B projections
to the PA (6m) and B (m+4) coordinate blocks; border = level-0
plus extra functionals, f_M its per-mode rank, b = sum f_M.

## Proved
- Total bound: dim U + dim V + dim W <= 7m + 14 for m >= 4
  (gap 10 above n = 7m + 4), and <= 36 for m = 3. This uses
  the averaged bound sum_{t=1}^{m-1} S_t <= 6(m-1) (run C)
  with joint border/Block-2 accounting, not the crude
  decomposition (which gave 7m + 30).
- Block-2 constants exact (m >= 2): augmented sum
  sum dim tilde <= m + 6 and sum dim pi_B <= m + 4, both
  attained by coordinate triples. The earlier m + 15 is
  superseded; the Block-2 constant is closed.
- Border: b = 8 is attained for every m >= 4 (explicit
  rational triple, border ranks (7,1,0), S_1 = 6, total
  S-deficit 4 at the top two levels), so b <= 7 and
  b + S_1 <= 13 are both false; b + S_1 = 14 occurs.
  Tradeoff: b <= 15 + C and S_t <= 10 - C (t <= m-2) where
  C is the summed border pin rank; b = 21 would force
  S_t <= 4. One-extra PA total sum dim hat <= 6m + 13 (m >= 4).
- Correction: "at most one hat extra e_X is nonzero" is
  false (pin terms can cancel the defect monomial); the
  border-8 triple has two nonzero extras. Earlier
  intermediate totals 7m+15..7m+19 from that claim are
  superseded by 7m+14 above.

## Computationally verified
- All front scripts and independent audit rerun exact
  (exit 0): border-8 contraction m = 4..8; Block-2 forms
  m = 3..8, coordinate maxima m = 3..10; search coordinate
  ILP exact m = 3..7 (total max 7m+4 coordinate; 6610
  screened stages, 61 exact attainers, none above n).
  Search absence claims are scoped to the families searched;
  they missed the border-8 example.

## Open
- Optimal total constant C* in [4, 14]; one extra unit at
  the tight configuration (C = 4, S-sum maximal,
  sum pi_B = m+4, border maximal) would give 7m+13.
- Max border b in [8, 21]; sharp b + S_1 in [14, 25];
  m = 3 total in [25, 36], S_2 = 7 attainment;
  slotwise B-pair itself (total <= n) and Profile I.
