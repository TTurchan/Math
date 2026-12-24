# B-pair / Level Increment progress — statements (2026-12-24, run B)

Statements only. Full notes, check scripts and independent audit
are in a private archive; PRIVATE-MANIFEST.sha256 hashes them.
Audit corrections incorporated. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise = arbitrary subspaces per slot,
inc_t = level-t increment sum over the three modes in the
PA one-extra formulation, S_t = sum inc_t, s_t the P-rank part
of S_t and a_t^M the per-mode aux ranks, so S_t = s_t + sum_M
a_t^M. Excess at level t means S_t = 7 (baseline 6).

## Proved / refuted
- The symmetric pair bound S_{T-1} + S_T <= 12 is FALSE for
  T >= 5: explicit triples realise pair sum 13 at levels
  (t, t+1), t >= 4 (excess S_t = 7 at the lower level,
  saturation S_{t+1} = 6 above). Upward free extension is
  proved in general for leakage types A/B; for types C/D the
  pure extension fails and maximal saturation S_{t+1} = 6 is
  exact computation for m <= 8 only. Excess forces no deficit
  above.
- s_t = 3 excess is impossible in the interior: for
  2 <= t <= m-2, s_t = 3 implies sum_M a_t^M <= 3, so
  S_t <= 6.
- s_t <= 1 excess is impossible including the top level:
  for 2 <= t <= m-1, s_t <= 1 implies S_t <= 6.
- s_t = 2 excess is rigid: S_t = 7 forces
  (a_t^M) = (2,2,1) with a parity split across modes.
  At t = 2 this case is killed (pin chain), all m >= 3;
  s_t = 2 excess also forces s_{t-1} <= 1.
- Combined: sum inc_2 <= 6 for all m >= 4 (no exact S_2 = 7
  triple), so S_1 + S_2 <= 12 holds per-level. Interior
  classification (m >= 4, 2 <= t <= m-2): S_t <= 7 always,
  and excess S_t = 7 occurs only as concentrated s_t = 4
  (impossible t = 2, 3; realised t >= 4) or rigid s_t = 2,
  (2,2,1) parity-split (impossible t = 2; open t >= 3).
- Correction to an interior border claim: c_M = 0 for all
  modes is false as stated in the alpha_e pattern, where
  c_P <= 1 (c_E = c_N = 0); in the alpha_o pattern all
  c_M = 0. Headline bounds above are unaffected.

## Computationally verified (scoped)
- Search over screened families, m = 4..8: 7036 valid
  screened trials (8832 attempted including skipped invalid
  combinations). Maxima: pair sum 13, total 6(m-1),
  S_max = 7, upper-excess pair <= 9, no adjacent excess
  levels. Attainers exact. Scoped to the screened families;
  not a general proof.

## Open / not claimed
- Downward deficit salvage: S_t = 7 implies S_{t-1} <= 5
  (searched form <= 2) — open in general; verified only for
  explicit families / computational ranges.
- Rigid s_t = 2 excess at t >= 3: open (abstract data exist).
- Top level t = m-1 with s_t >= 3 non-concentrated: open.
- Averaged Level Increment form and prefix bounds: open
  (pair-13 counterexamples have zero excess below the pair
  in the searched form, so averaging is untouched).
- B-pair and Profile I: open. Total slotwise bound remains
  10m + 16 in general; sum pi_PA <= 9m does not close it.
