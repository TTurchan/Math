# B-pair total bound — statements (2026-12-26, run C)

Statements only. Full notes, check scripts and independent
assembly audit are in a private archive; PRIVATE-MANIFEST.sha256
hashes them. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; c_M in {0,1,2} the
per-mode border pin rank, C = sum c_M. Total means
dim U + dim V + dim W; C* is the optimal constant in
total <= 7m + C*. Slack is defined by
total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms. Prior state: slack >= C + 3 on 8 of 11 cyclic
c-patterns (m >= 4), total <= 7m + 8, C* in [4, 8] for m >= 5;
blockers (2,0,0) and (2,2,0) every m >= 4, (2,2,2) at m = 4.

## Proved (this run, modulo previously audited inputs)
- (2,2,2) at m = 4: slack >= 9 = C + 3, total <= 35. The
  sole surviving equality source class is impossible:
  priced equality plus pair-split level 1 makes the two
  border combinations lambda = h0 + 2 tau0 and
  B1 = 2 h1 + tau1 linearly independent in every mode, and
  the end pin equations then force both top auxiliary bars
  to vanish in every mode, contradicting the forced top
  profile. With the prior slack >= 2m, (2,2,2) is at C + 3
  for every m >= 4; no residue remains.
- (2,2,0) for m >= 5: slack >= 7 = C + 3. Both classified
  slack-6 survivors die by level-2-to-border descent: pin
  equations projected to level 1 / level 2 force the
  level-2 total S2 <= 5 in each survivor, against the
  maximal-tail profile S2 = 6 forced for m >= 5. At m = 4
  slack >= 7 remains open only in the rigid tail profile
  (S2, S3) = (5, 7), narrowed to two pinned configurations
  with top coordinate count s3 in {4, 5, 6} (s3 = 2 dead).
- Hence slack >= C + 3 on 10 of 11 patterns for m >= 5 and
  9 of 11 at m = 4. Global bound unchanged:
  total <= 7m + 8, m >= 4; C* in [4, 8], m >= 5.
  Total <= 7m + 7 for m >= 5 now follows from the single
  remaining pattern (2,0,0); at m = 4 also (2,2,0) rigid.
- (2,0,0) narrowing (slack >= 5 still open): the 26
  abstract equality shapes / 16 types now jointly carry a
  two-profile maximal tail (rigid interior excess
  impossible), S2 = 6 for m >= 5 with level-2 data collapsed
  to (s2, a2^A, a2^D) = (4,1,1), or a pinned (4,2,0) in the
  conditional subclass, an auxiliary cap a_t^D <= 1 at every
  level, priced equality in all modes in 25 of 26 shapes,
  and rigid top s in {4, 5, 6}. Mechanism: a general
  separation lemma — an auxiliary bar vanishes whenever
  lambda is outside the span of B1 in the neighbouring
  mode; at both remaining blockers exactly one mode
  satisfies this, which is the precise barrier to closing
  them by this route.
- Barrier results: the suggested floor "S-deficit <= 2
  forces f-deficit >= 4" would not close the remaining
  unit (hypothesis vacuous at the residues); endpoint
  (core, chain rank) = (3, m + 1) plus maximal tail plus
  zero pi/overlap deficits is realised by an exact attainer
  with large f-deficit, so any closing lemma must consume
  small f-deficit / priced equality / sparse level 1.
- m = 3 unchanged: total <= 31.
- Independent assembly audit: combined claim stands with
  one exact-span correction not affecting any bar
  conclusion, modulo previously audited inputs (slack
  identity, pi_B <= m + 4 extras-free, profile/top
  classification, square pivot, chain bound p <= m + 2,
  script-verified form projections). No double-counting,
  no circularity.

## Computationally verified
- All front, cross and search check scripts rerun exact
  (exit 0) in the audit, search included in full:
  projected pin forms m = 4..12, equality-shape
  enumerations with exact counts, profile arithmetic,
  separation case logic. Scripts do not verify the
  analytic lemmas or cited inputs.
- Residue-constrained exact construction search (scoped):
  no blocker equality shape realised; best exact
  (2,2,2) m = 4 example improves to slack 26 / total 18,
  still 18 units from equality; support-<=2 seed triples
  for that pattern number exactly 0 within the stated
  ansatz. Absence is evidence, not proof; empirical
  margin slack - C = 6 and C* = 4 stand from prior runs.

## Open
- (2,0,0) slack >= 5, every m >= 4 (26 shapes / 16 types
  as narrowed above); closing it alone gives
  total <= 7m + 7 for m >= 5.
- (2,2,0) slack >= 7 at m = 4, rigid profile only.
- Optimal constant C* in [4, 8] for m >= 5; empirical 4.
  Slotwise B-pair itself (total <= n) remains open.
