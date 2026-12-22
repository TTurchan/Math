# Weighted channel lemma and safe-bank fronts — statements (2026-12-21b to 2026-12-22)

Statements only. Full notes, check scripts and results are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them.

Setup for the weighted channel lemma (WCL): alpha_x >= 0 on
F_2^2 with sum alpha_x = 4, K a channel x -> K_x, D ranges over
the three pair partitions P|Q of {0,1,2,3}, S_P = sum_{x in P}
alpha_x, beta_D = (1/2) sqrt(S_P S_Q), Kbar_P the alpha-weighted
average of K_x over P,
c_D = (1/4) sum_x alpha_x D(K_x || Kbar_{pair(x)}),
q_D = sum_P (S_P/4)(1 - h2(alpha_{x_P}/S_P)),
T_D = (1/2) beta_D [1 - BC(Kbar_P, Kbar_Q)] - c_D,
s_D = (1/2)(q_D + beta_D - 1). The two forms are
(exp) sum_D 2^{T_D - s_D} <= 3 and
(log) log2((1/3) sum_D 2^{T_D}) <= (1/3) sum_D s_D.

## 1. Exp WCL proved; log WCL open (2026-12-22)

The exp form of WCL is proved for all alpha, K. Equality holds
for alpha concentrated (any K) and for alpha identically 1 with
K trivial. The log form is not proved and not refuted; it is
reduced exactly to alpha-only inequalities (five vertex types
T0-T4 of an entropy constraint polytope), depending on alpha
only through h_D = H(L_D), H = H(X) and r_D = sqrt(p_D(1-p_D))
for X ~ alpha/4 and pair labels L_D. Numerically the log form
is clean with maximum 3 on the symmetric tight manifold.
Initial-cut safe CL with constant K = 1/2 for copy-retained
unlocks remains conditional on the log form (or on (W*) below).

## 2. Alpha-only inequality proved (2026-12-22)

For all alpha >= 0 with sum alpha_x = 4, sum_D 2^{-s_D} <= 3,
with equality iff s_D = 0 for all D (in particular alpha
uniform and alpha concentrated). Pairwise s_D + s_E >= 0 for
D != E; at most one s_D is negative.

## 3. Label-t excess claim is false, even injectively (2026-12-22)

In the initial-cut safe model (b = 2, p = 1/2, X uniform on
F_2^2, Y uniform nonzero, W uniform bit, Z = <X,Y> xor W;
E the label-t excess, q_B = I(Y;N|X,Z,M),
q_A = I(X;M|Y,W,Z), I_t = I(X;t|Y,W,Z)), the claim E <= q_B
is false in both readings. Literal reading: E = 1/2, q_B = 0.
Injective reading ((t,N) a permutation of (M,R_B) given (Y,W),
including copy-retained): an exact deterministic strategy with
binary alphabets gives E = 1/6, q_B = I_t = 0, q_A = 2/3.
The correct general gate is E - q_B <= (1/2)(q_A - I_t),
equivalent to initial-cut CL itself; E <= q_B is its
copy-retained special case I_t = q_A. This does not refute CL.

## 4. Weighted Gram inequality (W*): partial, not proved (2026-12-22)

(W*) is WCL with T_D replaced by an explicit Gram upper bound
t_D^star(alpha, G), G PSD with diagonal 1 and entries in [0,1].
(W*) is neither proved nor refuted. A Taylor branch-and-bound
prototype empties specified subregions away from the tight
manifolds (e.g. alpha_i in [0.7,1.3], gamma <= 0.85: exp form
in 294,031 boxes, log form in 1,848,949 boxes); this is a
partial prototype, not a proof of (W*). Explicit analytic
local regions at the tight manifolds remain the missing piece.

## 5. Earlier fronts in this package (2026-12-21b to 2026-12-21d)

- Safe potential: with charges on the message only and the
  candidate value conditioned on the full retained register
  (no discards), the Bob step telescopes exactly for every
  C >= 0, quantum included. The naive joint-charge variant
  (charging newly created retained registers) is refuted.
- Stochastic classical initial-cut CL at K = 1/2 under repaired
  joint charges was claimed, but a later audit found two
  identities in that proof false as written; the theorem
  statement may still be true and is not claimed proved here.
- Base channel lemma (unweighted) reduced to a Gram
  inequality (star) over 4x4 PSD Gram matrices with diagonal 1
  and entries in [0,1]; (star) is proved modulo an explicit
  finite interval branch-and-bound check, equality at the
  all-ones Gram matrix. Counterexample searches found none.
- Initial-cut safe CL (C >= 1, K = 1/2, classical, p = 1/2)
  reduced to WCL for copy-retained unlocks; K < 1/2 is false.
  General-cut K = 1/2 is the wrong constant (bank-transfer
  ratio exactly 1, conditional on an open pre-cut value);
  K = 1 conjectured, not proved. Quantum open.
- WCL adversarial search: no counterexample to either form
  over ~11.9M batch evaluations; maxima at known equality
  points. WCL reduced to (W*) and to the entropy form (E*)
  above; several routes refuted with exact counterexamples.
- B_N-copy monotonicity is false even under injectivity:
  an explicit instance has Psi_t >= 0.055081 > 0 = Psi_copy,
  the copy value being exactly 0 for every candidate. The
  label-t gate proposed there is the claim refuted in §3.
