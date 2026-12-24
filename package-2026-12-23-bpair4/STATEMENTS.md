# Level Increment Lemma progress — statements (2026-12-23, run D)

Statements only. Full notes, check scripts and audit are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them. Audit
corrections are incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise = arbitrary subspaces per slot,
inc_t = level-t increment sum over the three modes in the
PA one-extra formulation, pi_PA the PA profile quantity.

## Proved
- Concentrated leakage excess impossible at t = 2: if one mode
  carries all four level-2 P-functionals, inc_2 <= 6, all
  m >= 3 including the top case m = 3, all four leakage types.
  (Previously: inc_t <= 7 concentrated, t >= 2; t = 1 lemma
  inc_1 <= 6 all m >= 3.)
- Pair bound inc_1 + inc_2 <= 12 for m >= 4. For m = 3 the
  pair bound is reduced to two explicit necessary obstruction
  pattern types (non-concentrated); not proved there.
- For t >= 3, concentrated excess inc_t = 7 is equivalent to
  a named kernel-projection condition (Leakage Kernel
  Projection Lemma, LKPL): a certain level-t projection of a
  kernel is all of C^6. LKPL (projection dimension <= 5) is
  open; a dimension count is favourable to counterexamples
  for t >= 8, so it may fail at large t.
- Slice algebra: primal cyclicity holds for general m >= 5
  with no determinant hypothesis. Sum pi_PA <= 9m extended
  to 3 <= m <= 60 via an explicit dual determinant nonzero
  mod a prime in that range (sufficient condition only).
  General-m 9m is reduced exactly to dual cyclicity, an
  explicit band system; open.

## Open / not claimed
- Level Increment Lemma for t >= 3 in general (concentrated
  case = LKPL; non-concentrated distributions open), pair
  bound for t >= 3, averaged form, and hence
  sum pi_PA <= 6m + 15 and total <= n + 26: open.
- Exact inc_2 = 7 for m >= 4, if it exists, must be
  non-concentrated. No exact counterexample found.
- B-pair and Profile I: open. Total bound remains
  10m + 16 slotwise in general.
- Numeric residuals are best-found values for tested profiles
  with a singular-value floor, not proofs or floors.
