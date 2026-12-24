# B-pair / Level Increment progress — statements (2026-12-24, run A)

Statements only. Full notes, check scripts and independent audit
are in a private archive; PRIVATE-MANIFEST.sha256 hashes them.
Audit corrections incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise = arbitrary subspaces per slot,
inc_t = level-t increment sum over the three modes in the
PA one-extra formulation, pi_PA the PA profile quantity,
LKPL = Leakage Kernel Projection Lemma (concentrated excess
at level t iff a level-t kernel projection is all of C^6).

## Proved / refuted
- LKPL threshold is t = 4. At t = 3 LKPL holds: concentrated
  excess sum inc_3 = 7 is impossible, all four leakage types.
  (With t = 1, 2 earlier, concentrated excess is impossible
  for t <= 3.)
- At every t >= 4, all four leakage types, LKPL fails:
  explicit rational leakage patterns realise concentrated
  excess inc_t = (6,1,0) or (6,0,1) with inc_{<t} = 0,
  including top level t = m-1. Hence the per-level Level
  Increment Lemma sum inc_t <= 6 is FALSE for t >= 4.
  Concentrated case is now closed completely.
- Non-concentrated s_t = 4: for m >= 4, 2 <= t <= m-2, the
  only distributions are concentrated (4,0,0) and the h/tau
  split (2,2,0); shapes (3,1,0), (2,1,1) cannot occur. The
  split has sum inc_t <= 6. Exact sum inc_2 = 7 (m >= 4), if
  it exists, now requires s_2 = 3, sum a_2 = 4 or s_2 = 2,
  sum a_2 = 5.
- Dual cyclicity for general m: det M_{w_h} != 0 for all
  m >= 4 (computer-assisted finite step: degree-60 annihilator,
  exact values, explicit dominance tail bound; independently
  audited). Slice algebra A = End(C^{6m}) for m >= 5, and
  sum dim pi_PA <= 9m for all m >= 3. The 9m cap is unchanged.

## Open / not claimed
- Averaged Level Increment form (counterexamples have
  single-level excess 1, zero below, so averaging is
  untouched), pair bound inc_{t-1} + inc_t <= 12 for t >= 3,
  non-concentrated s_t = 3 / s_t <= 2 excess, top level
  t = m-1 non-concentrated: open.
- B-pair and Profile I: open. Total slotwise bound remains
  10m + 16 in general; sum pi_PA <= 9m does not close it.
