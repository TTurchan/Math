# Transport DM / discounted stock, t=0 boundary — statements (2026-12-20)

Masked inner product: X_i uniform in F_2^b, Y_i uniform nonzero,
V_i = <X_i, Y_i>, M = 2^b - 1. Defect of a register T:
Delta(T) = sum_i [I(V_i:T|Y,W,V_-i) - E_{a!=0} I(<X_i,a>:T|Y,W,V_-i)].
Discounted stock Lambda^alpha = sup over local post-processing
A' (Alice, depends X,W), B' (Bob, depends Y,W) of
[Delta(A'B') - alpha * log2 dim A'].

## Proved

1. Classical t=0: A' = f(X,R), B' = g(Y,R), R shared independent:
   Delta(A'B') <= [(1 - 1/M)/(b - 1)] * log2|A'|, no O(1) term.
   alpha_2 <= 2/3, alpha_3 <= 3/7. Hence Lambda^alpha_0 <= 0 for
   alpha >= (1 - 1/M)/(b - 1), classical.
2. Quantum t=0: arbitrary input-independent shared state, A' by
   Alice-local channel (dim 2^q), B' by Bob-local channel:
   Delta(A'B') <= [2(1 - 1/M)/(b - 1)] * q; alpha_2 <= 4/3.
   Lambda^alpha_0 <= 0 for alpha >= 4/3 at b = 2.
3. Lower bound: alpha_2 >= 28/81 necessary (shared-xor-bit pad,
   n = 2, |A'| = 8, Delta = 28/27; tensor powers). alpha_2 = 1/3 is
   false. Exhaustive over the linear pad family (n = 1..4,
   |A'| = 2,4,8), 28/81 is optimal within that family.
4. Refuted: Delta <= c * I(X:A'B'|Y,W) for every constant c
   (pad-hash family, ratio s(1 - 1/M) unbounded in support s);
   Delta <= (1 - 1/M) * I(X:R|A'B',Y) (correlated pad, ratio n).

## Still open

- alpha_2 = 1/2 at t=0 (consistent with all search; proved range
  28/81 <= alpha_2^classical <= 2/3, quantum <= 4/3).
- Deferred-message transfer creation (DM): compressing a candidate
  tuple so a q-bit message unlocks the selected core while
  counterfactuals reveal O(q) functional information (label
  stripping). DM + t=0 would give Lambda^alpha creation with 2*alpha*q
  and hence the level invariant; DM alone is unproved, classical and
  quantum. Level invariant itself remains open; kappa_2 = 1.262
  unbeaten.

Lean: draft/TransportDMt0Core.lean is the algebraic chaining core only
(entropy steps as hypotheses; compiles, standard axioms). It is
scaffolding, not a formalization of the entropy proof.

Full material: private repository, results-2026-12-20-transport-dm/,
hashes in PRIVATE-MANIFEST.sha256.
