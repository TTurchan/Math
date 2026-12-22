# General injective retained register: folded initial-cut inequality false — statements (2026-12-22)

Statements only. Full notes, check scripts and audit are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them. This
qualifies the downstream status in
package-2026-12-22-logwcl/STATEMENTS.md §2: the copy-retained
restriction there is load-bearing, as shown below.

Setup: initial-cut safe model, b = 2, p = 1/2, X uniform on
F_2^2, Y uniform nonzero, W uniform bit, Z = <X,Y> xor W.
Alice kernel P_{MA'|X}, Bob coin R_B independent, unlock
(t,N) injective in (M,R_B) given (Y,W) (t the retained
register, N the unlock), candidate U ~ P_{U|XA'N},
q_A = I(X;M|Y,W,Z), q_B = I(Y;N|X,Z,M),
c = I(X;U|t,Y,W,Z), delta the expected Bhattacharyya defect
E[1 - BC] of the candidate states, Psi_t = delta/2 - c,
I_t = I(X;t|Y,W,Z), E and ent the label-t excess and its
entropy form as in package-2026-12-22-safebank/STATEMENTS.md
§3. Phi_C^safe is the safe potential with Bob charge C.

## 1. Folded inequality false for general injective t (2026-12-22)

The general injective retained-register initial-cut folded
inequality Psi_t - q_B <= (1/2) q_A is FALSE. There is an
exact counterexample (a Y-selective retained key: t reveals
a key only in one direction) with

  Psi_t = E = ent = 1/6, delta = 1/3,
  c = q_A = q_B = I_t = 0,

so the inequality fails by 1/6. Consequently no finite K
repairs the folded form Psi_t - q_B <= K q_A, and
Base^safe(C) is false for every C: Phi_C^safe(pre) >= 1/6
already before any Alice message, at q_B = 0.

## 2. What this does not refute

The increment form of initial-cut CL,
Phi_C^safe(post) - Phi_C^safe(pre) <= K q_A, is NOT refuted
by this example, since Phi_C^safe(pre) >= 1/6 as well;
whether sup post exceeds sup pre at q_A = 0 is open. The
copy-retained log-WCL theorem (package-2026-12-22-logwcl)
is unaffected: the counterexample's t is a Y-dependent
collapse, not the copy (M,R_B), and the copy-retained
version of the same strategy satisfies the bound. The
copy-retained restriction is load-bearing.

## 3. Dead routes and conjecture

Weighted log/exp WCL generalizations and per-t Gibbs/pricing
routes to the general injective-t statement are dead (they
would prove a false statement). It is conjectured, unproved,
that sup V = 1/6 for V = Psi_t - q_B - (1/2) q_A over this
model; numerical search (~1700 starts) found no value above
1/6. That is search evidence, not a proof. No Lean
formalization claimed.
