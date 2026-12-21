# Transport DM history run — statements only, 2026-12-20

Full material is private; SHA-256 manifest of the private package is
in PRIVATE-MANIFEST.sha256. Lean in draft/ is algebraic chaining
scaffolding only (9 theorems, standard axioms), not the theorems
below.

Setting: b=2 masked inner product, Delta(T) the per-coordinate
defect sum, Lambda^alpha(A,B) = sup over local post-processing of
[Delta(A'B') - alpha log2|A'|], DM the deferred-message lemma.

1. Classical t=0 alpha_2 = 2/3 exactly. For every n,s>=1 some binary
   (n+s)x2n matrix L gives local A'=L(X xor k), B'=(<k_i,Y_i>)_i
   (shared key k, zero communication) with log2|A'|<=n+s and
   Delta(A'B') >= (2n/3)(1-2^{-s}). Hence Lambda^alpha_0 = Theta(n)
   for every alpha<2/3; Lambda^{1/2} creation is refuted at Q=0.
   Upper bound Delta <= (2/3)log2|A'| was proved earlier same day.
2. DM with Y-independent message forces alpha>=2/3 (M=LX random
   linear, B=parity, all compressions simultaneously); the B=parity
   family optimum is exactly 2/3 for arbitrary M.
3. DM with arbitrary fixed Alice register A' is false for every
   absolute slack (A'-locking, deficit 2n/3 at q=1). Surviving forms:
   DM-noA, charged-A', sup-level creation.
4. Restricted DM at 2/3, tight: tuple deficit
   <= (2/3)(q + log|A'| + Phi(U)), Phi(U) Bob-side fake leakage;
   Phi(U) <= Q_{A->B}^{hist} in a protocol. Phi(A',U) and Psi are
   NOT bounded by history communication (counterexamples).
5. Open: DM_{2/3} pointwise / Lambda^{2/3} creation coefficient;
   secure Slepian-Wolf converse for an asymmetric-selector family
   (Theta(n) DM-noA deficit conjectured, not proved); quantum
   alpha in [2/3,4/3]; spread-family deficit for p in (1/3,0.471695]
   (fronts disagree, flagged).
