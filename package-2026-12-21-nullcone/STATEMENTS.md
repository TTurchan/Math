# Rank-3 tensor null cone in NP — statements (2026-12-21, five fronts)

Balanced action SL_n x SL_n x SL_n on C^n (x) C^n (x) C^n, dense
rational/integer input, bit model. Question: polynomial-size NP
certificate for null-cone membership (0 in closure of the orbit)?
Full notes (5), check scripts (4) and Lean cores (2) are in the
private archive; PRIVATE-MANIFEST.sha256 hashes them. Nothing here
proves or refutes null cone in NP.

## 1. Kempf row-span / missing lemma ML (front 1)

ML is neither proved nor refuted; it is sharpened to an exact
selection-identity gate (SEL), and two proposed routes are killed
as stated. (a) Quantifier repair: ML over every ordering/stepwise
presentation is ill-posed and, conditional on standard PIT/tau
hardness, false; the correct form ML-exists asks for some
within-mode weight-nondecreasing order, normalizations and row
subsystems with polynomial P_c proofs of all bordered determinants.
(b) Selection compression + equivalence: at a step with f earlier
same-mode vectors, vanishing-row rank rho, kernel dimension
d = n - rho, excess e = d - f - 1 >= 0, some coordinate
normalization has RHS with at most e+1 nontrivial entries, and ML
for an extra row is equivalent, modulo determinant-identity
derivations and earlier vanishing equations, to a short P_c proof
of one scalar selection identity sum_{t=1}^{e+1} gamma_t delta_t = 0.
(c) Graded/Levi-alone generation is false: an explicit 2x2x2
perturbation preserving all graded entries, weights, Levi matching
data and previous stepwise vectors moves a bordered determinant
from 0 to -epsilon. (d) Excess is not hardness: T_coupled m = 2,3
has excess up to 17, 24 yet ML holds by gadget recurrence; a
direct-sum family has excess Theta(n) with ML trivial by support.

## 2. Lemma B balanced rigidity (front 2)

Lemma B (every destabilizing flag of T_coupled has an
exponential-height step) is neither proved nor refuted, but its
lowest-step form is false, exactly and rationally. Broken-link
theorem: for every m >= 12 there are rational subspaces
U_0,U_1,U_2 in Q^n, n = 7m+4, each of dimension 4m, with
T_coupled(U_0,U_1,U_2) = 0, basis entries in
{0, +-1, +-1/2, +-2, +-3, 3/4}, and height
H(U_r) = log2 det(U_r cap Z^n) = O(m). So a balanced 4m isotropic
threshold triple can be completely short; any proof of Lemma B
must use extension data across steps. Live obstruction: the
pairwise-bilinear regime. Coordinate triples max out at balanced
dimension 2m (ILP-exact, m = 3..6); conjecture balanced pairwise
dimension <= 2m + O(1), ideally dim U + dim V + dim W <= n for any
pairwise triple, plus an extension/matching lemma for multi-step
flags. Both open.

## 3. Derivation-DAG / IPS and algebraic-tower certificate (front 3)

(DAG) completeness is not proved and not refuted. (a) Exact
positioning: P_c-boundedness for point SLP identities + cited
exp(poly) height bound => (DAG) => null cone in NP; PIT in NP =>
null cone in NP by a different certificate, not known to give
(DAG); (DAG) + a rigid circuit-encoding tensor family (RCE, stated
as a falsifiable property) => P_c-boundedness for point identities.
(b) A strictly more general NP certificate, algebraic-tower
derivation (TOWER): flag entries built from roots alpha_i with
P_i(alpha_i) = 0 over previous nodes, residue/Hensel data
certifying consistency and nonzero denominators; sound,
deterministic polynomial verifier; (DAG) => (TOWER) => null cone
in NP. (c) Polynomial geometric degree => (TOWER), conditional on
the standard Kronecker-parametrization height input, labelled as
such. (d) Mayr-Meyer / binary-value collapse formalized:
specialization never increases derivation size; both hard formal
instances have O(n) point derivations; neither obstructs (TOWER).
Remaining obstruction: triangular presentation complexity of
Kempf flags. Open.

## 4. Monomial certificates, T_add mixing, torsion (front 4)

Three objects called "monomial certificate" separated. (a) Formal
monomial (entries c*gamma in Q[Gamma], torsion allowed):
equivalent to a short explicit destabilising flag (specialise
gamma -> 1); torsion/formal variables/mixing add no power;
formal-monomial Lemma B for T_add is exactly explicit Lemma B,
open; this format does not capture T_coupled. (b) Hybrid valued
monomial (entries c*B^e*y^f, one integer base B >= 2): no
polynomial-size optimal-flag certificate for T_add, with arbitrary
mixing inside the optimal step and torsion/cyclotomic coefficients
allowed (prime p | B cannot divide both a_t and a_{t+1} = a_t^2+1);
paired hybrid certificates also killed. (c) Componentwise
torsion/cyclotomic Plucker grouping loophole closed by a
norm-ratio bound X <= D*L*A with log(DLA) polynomial. (d) Arbitrary
non-optimal hybrid mixing still open, strictly stronger than
explicit Lemma B; exact evasion dichotomy proved (threshold
subspace in the optimal step must miss the tail projection at one
of each consecutive pair of large levels). (e) Multi-generator
numeric/fewnomial optimal case reduced to a precise necessary
condition: a powerful primitive prime power p^E || a_t with p of
polynomial bit-length and E log p exponential in t. Not ruled out.

## 5. Literature primary-source check (front 5)

No missed polynomial height/certificate found (targeted
primary-source search, not a proof of absence). Polynomial-time
null-cone results for tensors are fixed-parameter or two-factor;
balanced n x n x n exact membership is not known in P.
Hilbert-Mumford/Kempf gives NP cap coNP only ignoring bit-size;
polynomial height for the canonical parabolic is exactly what is
missing (and false for the canonical flag in general, per
T_coupled). Moment-polytope NP cap coNP concerns the polytope of
the whole representation, not 0 in closure(G.v) for a given v.
Generic effective Nullstellensatz degree bounds are exponential;
no theorem gives polynomial IPS size for balanced null-cone
instances. Newer unconditional upper bound: null-cone membership
is in the counting hierarchy CH, far from NP.

## Lean (draft/, algebraic cores only, not the headline theorems)

- draft/NullConeRowSpanCore.lean: 3 theorems (annihilator_block,
  selection_identity_iff, graded_perturbation_det). Compiles clean
  per the private note; standard axioms only
  (propext, Classical.choice, Quot.sound); 0 sorry/admit/custom
  axioms.
- draft/NullConeDagTowerCore.lean: derivation soundness/
  specialization/tower soundness (Derives.sound), sqrt2 tower
  target, BVP point collapse, division vanishing, extraction
  implication. Algebraic/semantic core only; 0 sorry in file.

Full notes, scripts and proofs are private; this file, the
manifests and draft/ Lean are the public record.
