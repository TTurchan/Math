# Log weighted channel lemma proved — statements (2026-12-22)

Statements only. Full notes, check scripts and audit are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them. This
supersedes the "log WCL open" status in
package-2026-12-22-safebank/STATEMENTS.md §1.

Setup as there: alpha_x >= 0 on F_2^2, sum alpha_x = 4, K a
channel, D over the three pair partitions, T_D, s_D as defined
there. The two forms are (exp) sum_D 2^{T_D - s_D} <= 3 and
(log) log2((1/3) sum_D 2^{T_D}) <= (1/3) sum_D s_D.

## 1. Log WCL proved (2026-12-22)

Both forms of WCL are now proved for all alpha, K. The log form
is proved via the entropy reduction (E*) over its stated
constraint polytope: the maximum over the polytope is attained
at five vertex types T0-T4 depending on alpha only through
h_D = H(L_D), H = H(X), r_D = sqrt(p_D(1-p_D)) (X ~ alpha/4,
L_D pair labels), and each type is <= 3 in the stronger h-only
form (all h in [0,1]^3, max h <= H <= min pair sums), with
equality iff h_1 = h_2 = h_3. In particular T0 <= T2, T3 <= T2,
T4 <= max(T1, T2), and T1, T2 <= 3 outright. Equality in WCL
holds for alpha concentrated (any K) and alpha identically 1
with K trivial. Analytic proof, independently audited; no Lean
formalization claimed. The Gram route (W*) is no longer needed
for WCL.

## 2. Downstream status

Initial-cut safe CL with C >= 1, K = 1/2, and Base^safe(C >= 1),
for copy-retained unlocks, now follow. Full initial-cut
CL^safe remains conditional on the B_N-copy monotonicity lemma,
the sole remaining gate there. C < 1, general cut, quantum,
p != 1/2 remain open/untouched.
