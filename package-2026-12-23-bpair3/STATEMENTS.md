# Level Increment Lemma progress — statements (2026-12-23)

Statements only. Full notes, check scripts and audit are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them. Audit
corrections are incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise = arbitrary subspaces per slot,
inc_t = level-t increment sum over the three modes in the
PA one-extra formulation, pi_PA the PA profile quantity.

## Proved
- Level Increment Lemma at t = 1, all m >= 3: inc_1 <= 6.
  Single interior level (support in one level t <= m-2):
  total dimension <= 6.
- Concentrated case (one mode carrying all four level-t
  P-functionals, t >= 2): inc_t <= 7, equality only via a
  single leakage aux component. An explicit leakage family
  realizes inc_t = 7 in the level-local system with residual
  only in the forward equations one level down, tending to
  0; it is not a counterexample to the lemma.
- Sum pi_PA <= 9m for 3 <= m <= 16 (extending m = 3,4,5),
  via slice-algebra determinants nonzero mod a prime in
  that range. General-m 9m is conditional on those
  determinants (a sufficient condition; failure would not
  refute 9m).

## Open / not claimed
- Level Increment Lemma for t >= 2, averaged form, and
  hence sum pi_PA <= 6m + 15 and total <= n + 26: open,
  conditional as before.
- B-pair and Profile I: open. Total bound remains
  10m + 16 slotwise in general.
- Numeric residuals are best-found upper-bound evidence for
  tested profiles only, not proofs; the leakage family is a
  near-miss outside the searched profile class.
