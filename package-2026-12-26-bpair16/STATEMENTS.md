# B-pair total bound — statements (2026-12-26, run D)

Statements only. Full notes, check scripts and independent
assembly audit are in a private archive; PRIVATE-MANIFEST.sha256
hashes them. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; c_M in {0,1,2} the
per-mode border pin rank, C = sum c_M. Total means
dim U + dim V + dim W; C* is the optimal constant in
total <= 7m + C*. Slack is defined by
total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms. Prior state: slack >= C + 3 on 10 of 11 cyclic
c-patterns for m >= 5 and 9 of 11 at m = 4,
total <= 7m + 8 (m >= 4), C* in [4, 8] for m >= 5;
blockers (2,0,0) every m >= 4 and (2,2,0) at m = 4.

## Proved (this run, modulo previously audited inputs)
- (2,0,0) for m >= 5: slack >= 5 = C + 3 (also at m = 4 in
  the all-6 profile). All 26 classified slack-4 equality
  shapes are impossible at the forced level-2 profile.
  This corrects prior carrier language: in the 16 shapes
  with a_1^D = 1 there is no pi^D carrier modulo the level-2
  span; the level-1 increment there is carried by the even
  auxiliary class, which the level-2 pin tensor contradicts.
  A genuine pi^D carrier exists only in the 10 conditional
  shapes, and those die by shield pricing of that carrier
  together with exact odd level-2 rows and a cross row.
  The 14 full shapes in fact die in every profile at every
  m >= 4, with no level-2 profile hypothesis.
- (2,2,0) at m = 4: slack >= 7 = C + 3. With the prior
  m >= 5 result, (2,2,0) is at C + 3 for every m >= 4.
  Mechanism: level 2 is adjacent to the top at m = 4, so a
  level-2 coordinate present in one mode vanishes exactly
  in the other two; top auxiliary bars then force the
  level-2 pair modes, and a border argument excludes every
  forced placement in both pinned configurations.
- Hence slack >= C + 3 on 11 of 11 patterns for m >= 5,
  and total <= 7m + 7 for m >= 5; C* in [4, 7] for m >= 5
  (lower end the previously cited exact attainer with
  total 7m + 4; gap to slotwise B-pair total <= 7m + 4
  is now 3, with no sharpness witness for C + 3).
- At m = 4, slack >= C + 3 on 10 of 11 patterns and
  total <= 36; total <= 35 at m = 4 if and only if the
  sole remaining residue below closes. Every other m = 4
  pattern already has total <= 35.
- Sole remaining residue at m >= 4: (2,0,0), m = 4,
  slack 4 in the profile (S2, S3) = (5, 7), narrowed to
  12 shapes — 10 conditional shapes with the auxiliary
  classes pinned as stated in the private audit, plus
  2 alpha_e-only shapes pinned at level-2 data (4,0,1)
  and (4,1,0). The 14 full shapes are dead at m = 4 too.
  No equality triple is exhibited anywhere.
- m = 3 unchanged: total <= 31 all patterns, (2,2,1)
  slack >= 6 / total <= 30, (2,2,0) slack-5 narrowed to
  two configurations, slack >= 6 there not claimed.
- Independent assembly audit: both closure claims stand,
  modulo the cited-input stacks named there (slack-4 /
  slack-6 shape and configuration classifications,
  two-profile and top classifications, separation,
  level-2 collapse, shield lemma, square pivot and
  pairs-together, priced equality, script-verified form
  projections). No double-counting, no circularity.

## Computationally verified
- All five check scripts rerun exact (exit 0) in the audit,
  search included in full: projected pin / level-2 / cross
  forms (m = 4..12 where stated, m = 4 exact for the
  (2,2,0) top forms), equality-shape enumerations and
  flags, shield and forcing tables, profile arithmetic,
  abstract barrier models. Scripts do not verify the
  analytic lemmas or cited inputs.
- Residue-constrained exact construction search (scoped):
  abstract profile/pricing minima saturate at exactly the
  old slack values (4 at (2,0,0), 6 at (2,2,0) m = 4),
  explained by the non-profile inputs the closures consume;
  no equality shape realised, best exact examples remain
  far from equality. Absence is evidence, not proof.

## Open
- (2,0,0) slack >= 5 at m = 4, profile (5, 7) only,
  12 shapes as above; closing it gives total <= 35
  at m = 4 and C + 3 on 11 of 11 patterns for all m >= 4.
- Optimal constant C* in [4, 7] for m >= 5; empirical 4.
  Slotwise B-pair itself (total <= n) remains open.
