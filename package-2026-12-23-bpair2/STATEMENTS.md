# Slotwise B-pair / augmented Block-2 and PA one-extra bounds — statements (2026-12-23)

Statements only. Full notes, check scripts and audit are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them. All
statements below incorporate the audit corrections in §4.
No Lean formalization is claimed.

Notation follows the prior B-pair packages: m is the block
parameter, n = 7m + 4, "slotwise" means the bound is for
arbitrary subspaces in each slot (not only coordinate
subspaces), Σdim \tilde is the sum of the augmented
(Block-2) dimensions, and π_PA is the PA profile quantity
of §3.

## 1. Augmented Block-2 bound (slotwise)

For B-indexed forms only:

  Σdim \tilde ≤ m + 15   (slotwise).

The defect extras are NOT inherited by the augmented
dimensions: there are explicit counterexamples to that
inheritance, so no statement of the form "augmented bound
plus defect extras" is claimed.

In the coordinate case the maximum is exactly m + 6.
The sharp slotwise bound is conjectured to be m + 6;
the proved/conjectured gap is the additive interval
[6, 15] above m.

## 2. Total triple bound; B-pair still open

Slotwise, the total triple dimension satisfies

  total ≤ 10m + 16,

with the refinement total ≤ 10m + 15 for m = 3, 4, 5.
This ties the pair bound at m = 20, 21 and beats it for
m ≥ 22, but remains far above n = 7m + 4. Accordingly
the B-pair statement and Profile I remain OPEN; nothing
here closes them.

## 3. PA one-extra reformulation

In the PA one-extra reformulation, the coordinate maximum
is 6m + 1. The Level Increment Lemma is OPEN; if it holds,
then

  Σπ_PA ≤ 6m + 15,   hence   total ≤ 7m + 30 = n + 26.

Unconditionally, Σπ_PA ≤ 9m for m = 3, 4, 5.

## 4. Audit corrections incorporated

- G1 has no y0z0 term.
- The PA defect is α_U γ_W. An earlier example for the
  PA defect (prior audit §3.3) is invalid and is corrected
  by the α_U γ_W form; it should not be cited.
- Numeric residuals are upper-bound evidence only; they
  are not lower bounds and not proofs of sharpness.
- One ordering per profile: statements are for a single
  fixed ordering of each profile, not simultaneously over
  all orderings.

## 5. What is NOT claimed / still open

- B-pair and Profile I: open (see §2).
- Sharp slotwise augmented Block-2 bound m + 6: conjectured,
  gap [6, 15] (see §1).
- Level Increment Lemma: open; the n + 26 total bound of
  §3 is conditional on it.
- Defect-extra inheritance for augmented dimensions: false
  in general (explicit counterexamples); not claimed.
- No Lean formalization claimed.
