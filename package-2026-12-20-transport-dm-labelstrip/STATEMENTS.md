# Transport DM label-stripping — statements (2026-12-20, third run)

Masked inner product: X_i uniform in F_2^b, Y_i uniform nonzero,
V_i = <X_i, Y_i>, M_0 = 2^b - 1, P = xor_i V_i. Defect of a register
T: Delta(T) = sum_i [I(V_i:T|Y,W,V_-i)
- E_{a!=0} I(<X_i,a>:T|Y,W,V_-i)]. Deferred-message lemma DM_alpha:
for B' = E_Y(B,M), |M| <= 2^q, some B'' = F_Y(B) has
Delta(A'MB'') >= Delta(A'B') - alpha q (arbitrary joint law).

## Proved / refuted

1. DM_alpha is FALSE for alpha < (1-1/M_0)/(b-1) (alpha_2 < 2/3,
   alpha_3 < 3/7): adapted gauge B = P + phi(Y),
   M = (<X_i,c(Y_i)>)_i, c(y) != y, q = (b-1)n, E ignores M,
   Delta(B') = n(1-1/M_0), but every B'' = F_Y(B) has
   Delta(MB'') <= 0 (per-coordinate
   Delta_i = (2^{b-1}-1)(I_i-1)/M_0 <= 0). This constant equals the
   t=0 upper-bound constant; gauge family B = P optimum is exactly
   this ratio. With M Y-independent, alpha_2 >= 4/9 still forced.
   Scope: instance spends expensive history; Lambda^alpha creation
   at alpha = 1/2 and the level invariant are not refuted.
2. Destruction Delta(TM) >= Delta(T) - alpha q and creation-by-adding
   are false for every absolute alpha (1-bit locking:
   T = (P,(U_i+K)_i), Delta(T) = 2n/3, Delta(TK) = 0, b = 2).
   DM with M removed from the left side is false for every alpha
   (encrypted parity). DM is equivalent to tuple label-stripping and
   implies Lambda^alpha creation with factor 2.
3. Restricted DM: tuple deficit <= (1-1/M_0) Psi, Psi = conditional
   fake leakage beyond the selected candidate,
   Psi <= q + Phi(A',U), Phi(T) = I(X:T|Y,W,V). Hence DM with finite
   alpha_b when Phi(A',U) = O(q), and alpha = 0 exactly when all
   candidates are V-measurable.
4. Spread good/bad family (good candidate selector = Y w.p. p < 1,
   bad = fake functional, 1-bit orientation message,
   Delta(B') = n c_good) has no Theta(n) deficit: hash quotient
   B'' = (H(C_0),H(C_1)) at rate h((1-p)/2) < R < h((1+p)/4)
   achieves Delta/n -> c_good, deficit o(n). Window nonempty iff
   c_good > 0. Exact deterministic max over all compressions at
   n = 1,2 (p = 0.9, n = 2: max 0.725565 vs Delta(B') 0.949065).

## Still open

- DM_alpha for alpha >= 2/3 (b = 2); any family forcing alpha above
  (1-1/M_0)/(b-1); O(1) deficit for the spread family (optimal
  growth between O(1) and o(n) unknown).
- Lambda^{1/2} creation at sup level / history-restricted DM;
  level invariant; kappa_2 = 1.262 unbeaten; quantum DM.

Lean: draft/TransportDMLabelStripCore.lean is the algebraic chaining
core only (6 theorems, entropy steps as hypotheses; scaffolding, not
DM or its refutation). Compiles clean, standard axioms only
(propext, Classical.choice, Quot.sound). Full notes and check scripts
are in the private archive; PRIVATE-MANIFEST.sha256 hashes them.
