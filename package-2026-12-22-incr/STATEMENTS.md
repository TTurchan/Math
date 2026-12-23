# Safe potential is maximal (Phi_C^safe = L identically): increment CL vacuous, Base/folded maximal failure, history-aware pricing no-go — statements (2026-12-22)

Statements only. Full notes, check scripts and audit are in a
private archive; PRIVATE-MANIFEST.sha256 hashes them. This
supersedes the downstream status in
package-2026-12-22-clgen/STATEMENTS.md §2–§3: the increment
form there left open is settled below, vacuously, and the
conjectured sup V = 1/6 there is false in the unrestricted
safe semantics defined below (it remains, at most, a
restricted-alphabet question; see §4).

Setup: masked inner product, x in F_2^b, y != 0 uniform,
M = 2^b - 1, w a uniform bit, z = <x,y> xor w, p in (0,1),
L = lambda sqrt(pq) with q = 1-p (lambda = 1 in numbers, so
L = 1/2 at p = 1/2). Phi_C^safe is the safe potential of the
prior packages (package-2026-12-22-safebank,
package-2026-12-22-logwcl, package-2026-12-22-clgen) with Bob
charge coefficient C >= 0: supremum over unlocks and
candidates of Psi - C q_B, where Psi = L delta - (p c_0 +
q c_1), delta is the Bhattacharyya defect of the candidate
states, c_z the fibre candidate charge, and q_A, q_B the
fibre turn charges. Crucially, unlock/candidate alphabets
and register dimensions are UNRESTRICTED in this definition
(supremum over isometries, fresh ancillas in fixed states
may be appended, retained register injective in the
pre-register given (y,w); injective maps pad to
permutations/isometries with dummy registers, values
unchanged). All statements below are in that semantics
unless explicitly labelled otherwise.

## 1. Covering construction and maximality (2026-12-22)

For every b >= 2, p in (0,1), C >= 0, classical and quantum,
at every cut (pre-cut, post-cut, and general cuts with
arbitrary prior registers, including entangled priors):

  Phi_C^safe = L identically (the supremum is attained).

The attaining strategy is a k-flag / multi-flag covering:
with k = M flags (at b = 2: delta = 1, c = q_A = q_B = 0,
V = 1/2), and more generally for 1 <= k <= M flags,
delta = k/M with c_z = q_{B,z} = q_A = 0 on both fibres and
Psi = L k/M. The construction is also an actual two-message
protocol (Bob sends an unlock independent of everything,
Alice replies, Bob's final register determines z exactly,
delta_R = 1, all turn charges 0), and has a coherent quantum
embedding (density-matrix verified at b = 2 covering and
b = 3 single flag). The upper bound Psi <= L is immediate
from delta <= 1 and c_z, q_B >= 0.

## 2. Consequences: increment vacuous, Base/folded maximal

- Increment CL holds vacuously at K = 0:
  Phi_C^safe(post) - Phi_C^safe(pre) = 0 <= K q_A, and the
  Bob step holds with equality. This is not a usable lifting
  step: the potential is already saturated before any
  message.
- Base^safe(C) and the folded inequality V <= K q_A fail
  maximally for every finite K and every C >= 0 (at the
  covering point V = L with q_A = q_B = 0; folded form would
  require L <= 0).
- Base-offset telescoping is weaker than the trivial bound
  delta_R <= 1 at every charge scale, including after
  optimising p (min_p (p Q_0 + q Q_1)/sqrt(pq) =
  2 sqrt(Q_0 Q_1)); sharpest form: C = K = 0 is allowed and
  telescoping returns exactly delta_R <= 1.
- History-aware pricing no-go, exact: there is no function
  F(history, cut), arbitrary in the history and cut, with
  (i) initial value <= 0, (ii)/(iii) increments on Bob/Alice
  turns bounded by C q_B / K q_A respectively for finite
  K, C, and (iv) final value >= L delta_R, where (ii)/(iii)
  govern every turn including local operations, dummy rounds
  and the arrival of the final message. The covering
  protocol has all charges 0 and delta_R = 1, contradiction.
  Classical and quantum.

## 3. Charge accounting remark

The covering protocol's Z-unconditioned but receiver-memory
(t)-conditioned Alice charge is I(X;U | t,Y,W) = k/M (= 1
for covering), with Bob side 0; dropping the t conditioning
as well gives 0. So fibre (Z-)conditioning is exactly what
the covering exploits. Copy-retained covering instead pays
c = b - 1 and attains only L - (b - 1); the copy-retained
log-WCL theorem (package-2026-12-22-logwcl) is unaffected.

## 4. What is NOT claimed / still open

- Restricted alphabets: exact suprema under an alphabet or
  dimension budget (including binary-alphabet values and
  any sup V = 1/6 statement) are NOT proved here; existing
  numbers there are search evidence only. An alphabet-budget
  exact sup is open.
- An unconditioned-QIC potential, copy-retained telescoping
  repair, and increment-charge (q^inc) Gate 1 are open, not
  settled by this result. The next gate is a semantics
  change (charge, erasure, or alphabet budget).
- Per-coordinate covering arithmetic (delta_i = 1 each,
  total fibre charges 0) is verified as arithmetic; an
  n-copy fibre-QIC/direct-sum theorem is not claimed.
- Single-key reuse fails (delta = 1, c = 2/3, V = -1/6 at
  b = 2); multi-flag covering is essential.
- No Lean formalization claimed.

Audit status: independent audit PASS on both fronts
(construction/optimisation and history/pricing), including
legality at every cut, the quantum embedding, and the
history no-go scope above; wording corrections (injective
+ padding rather than literal permutation; embedding size
requirements |t| >= 2, |N| >= 4, |U| >= 4 in the b = 2
two-key form; "Z-unconditioned, t-conditioned" charge) are
incorporated in the statements above.
