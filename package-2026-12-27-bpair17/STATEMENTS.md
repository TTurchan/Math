# B-pair total bound — statements (2026-12-27, run A)

Statements only. Full notes, check scripts and independent
assembly audit are in a private archive; PRIVATE-MANIFEST.sha256
hashes them. No Lean formalization claimed.
Notation as in prior B-pair packages: m block parameter,
n = 7m + 4, slotwise subspaces U, V, W; c_M in {0,1,2} the
per-mode border pin rank, C = sum c_M. Total means
dim U + dim V + dim W; C* is the optimal constant in
total <= 7m + C*. Slack is defined by
total = 7m + 10 + C - slack, a sum of four nonnegative deficit
terms. Prior state (2026-12-26): slack >= C + 3 on 11 of 11
cyclic c-patterns for m >= 5 and 10 of 11 at m = 4,
total <= 7m + 7 (m >= 5), total <= 36 at m = 4, C* in [4, 7]
for m >= 5; sole remaining m >= 4 residue (2,0,0) at m = 4,
slack 4 in the profile (S2, S3) = (5, 7).

## Proved (this run, modulo previously audited inputs)
- (2,0,0) at m = 4, profile (5, 7): slack >= 5 = C + 3.
  All 26 classified slack-4 shapes die there: at s2 = 4,
  present-exact level-2 P (Lemma P) makes every top-level
  R3 trigger impossible, since a trigger would force a
  neighbouring level-2 coordinate nonzero in Q3 where it
  vanishes exactly; at s2 = 3, the 16 a1^D = 1 shapes die
  by the previously audited pin tensor, and the conditional
  shapes die by separation (U = 0 exact) and a border-row
  projection forcing beta_e^D nonzero in Q2^D, hence
  alpha_e^{A,2} = 0 in Q2^A by the pin. No deficit is
  charged; every step is a contradiction against cited
  equality data. The alpha_e-only shapes also die by an
  independent exact-vanishing argument.
- Hence slack >= C + 3 on 11 of 11 patterns for all m >= 4,
  total <= 7m + 7 for all m >= 4, and total <= 35 at m = 4.
  C* in [4, 7] for m >= 4 (lower end the previously cited
  exact attainer with total 7m + 4; gap to slotwise B-pair
  total <= 7m + 4 is 3, with no sharpness witness for C + 3).
  No equality triple is exhibited anywhere.
- m = 3 unchanged: total <= 31 all patterns, (2,2,1)
  slack >= 6 / total <= 30, (2,2,0) slack-5 narrowed to
  two configurations, slack >= 6 there not claimed.
- Independent assembly audit: the closure stands, modulo
  the cited-input stack named there (slack-4 shape
  classification, two-profile tail, level-2 case lists,
  separation, top classification, square pivot and
  pairs-together, assign/be/bo semantics with az exact,
  script-verified forms). No double-counting, no circularity.

## Correction to the 2026-12-26 record
- The shape flag az is exact vanishing of alpha_o^M = a3^M,
  not Q1 vanishing (primary enumeration definitions).
  The prior inference from az_A = False to
  alpha_o^{A,1} != 0 in Q1^A is unsupported. With it fall,
  as proved there: conditional beta_e^D = 0 in Q2^D
  unconditional (hence beta^D = 0), the conditional
  U tensor V = 0 pins, and "full 14 shapes dead at every
  m >= 4, every profile" for the 4 bo^A-false full shapes
  (valid for the 10 bo^A shapes in that argument).
  The quotient-pin lemma itself stands; only its shape-flag
  inputs were wrong. All 14 full shapes are nevertheless
  dead in assembly: prior S2 = 6 closure plus this run's
  (5, 7) closure.
- This run's shield note falls with the same correction
  (both load-bearing inputs are the disputed ones) and is
  not part of the proof; its odd cross row, correctly read,
  gives the opposite relation used above. The top-forcing
  note stands as forcing combinatorics but is superseded;
  the search note's conditional encoding inherits the
  disputed pins, so its conditional models are not a
  barrier for the actual residue. The alpha_e-only note
  stands; its az use is the exact direction.
- The m >= 5 closure and the m = 4 all-6 closure do not use
  the disputed inference anywhere (checked line by line in
  the audit) and are unaffected.

## Computationally verified
- All five check scripts rerun exact (exit 0) in the audit:
  trigger/top-pattern enumerations, exact form term sets,
  shield and forcing tables, profile arithmetic, discrete
  constraint ladder counts. Scripts do not verify the
  analytic lemmas or cited inputs, and the search ladder's
  conditional half encodes the disputed pins above, so its
  conditional counts/models carry no barrier meaning.

## Open
- Optimal constant C* in [4, 7] for m >= 4; empirical 4.
  Slotwise B-pair itself (total <= n = 7m + 4) remains open.
