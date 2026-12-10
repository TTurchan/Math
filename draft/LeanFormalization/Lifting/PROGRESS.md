# Lifting — progress log (agent #3, rungs 1–2)

## Status 2026-12-09: rung 1 assembled in Lean; rung 2 STOPPED at the literature pin-down (early exit)

Cluster: `LeanFormalization/Lifting/` — 5 files, 17 theorems, 0 code `sorry` /
`admit` / `axiom`, every file fresh-recompiled exit 0 (verified by the
coordinator). Local commit only; nothing pushed (pushing routes through the
main agent).

## The finding that stops rung 2

Rung 2 as briefed — "one-way IP-gadget quantum lifting
Q^{cc,→}(f∘IP) ≥ Ω(Q(f)) is known; pin down the statement, formalize its
simulation" — is NOT a known theorem. The pin-down, verified against the
arXiv abstracts:

- Mande–Sanyal–Sherif, arXiv:2105.01963, Thm 1.1 (STACS 2022): for total f
  depending on all n bits, bounded-error one-way quantum CC of f∘IP is
  Ω(n(b−1)) — it lifts n, not Q(f), via VC-dimension + Klauck. No
  simulation. Useless for b = 1 (f∘IP₁ = AND_{2n} has one-way CC 1).
- Anshu–Ben-David–Kundu, arXiv:2012.03415: full quantum adversary lifting
  is CONDITIONAL on QICZ(G) > 0 (impossibility of honest-but-curious secure
  2-party quantum computation), possibly vacuous; unconditional only for
  bounded-round protocols, lifting CAdv with the VER gadget (Thm 15), not
  Q(f) with IP.
- Sherstov / Lee–Zhang: approximate-degree lifting, two-way, deg not Q.
- arXiv:1703.07521 (randomized IP lifting claim) was WITHDRAWN 2018-01-21
  for an incorrigible error. Do not cite it as proved.

So there is no known simulation to formalize. The brief's early exit
applies: stop and report the precise gap. Do NOT build rung 3 on a
Q(f)-lifting simulation.

## What is proved in Lean (rung 1, honestly re-scoped)

- `Basic.lean`: definitions (QueryInput, adversary weights, admissibility,
  adversaryValue, γ₂ surrogate via sSup — unused by proved theorems, see
  header — ipGadget). No theorems.
- `AdversaryCore.lean` (8 thm): ported ABDK core, γ₂ weak duality, QSZK→QD
  margin, telescope lemmas; plus proved assembly `abdk_gamma2_assembly`:
  (Σ√(p q))² ≤ 4 Σ min(p,q)·P for sub-probabilities with P ∈ [1/2, 1].
- `LandsbergCore.lean` (3 thm): the three Landsberg theorems ported with
  CORRECTED glosses — Paulsen dilation is a genuine γ₂-route identity
  (‖G‖₁ = trace norm); phase-preservation is populations-only, NOT "QIC is
  blind to signed amplitudes" (|+⟩ vs |−⟩ counterexample); the Grover
  inequality is an elementary scaling fact, NOT a proved no-go.
- `EntropyFactor.lean` (4 thm): binEntropy defined; binEntropy(1/3) =
  log 3 / log 2 − 2/3; 0 < 1 − binEntropy(1/3) proved directly.
- `Shattering.lean` (2 thm): per-block IP reduction `ipGadget_succ` and
  single-block pattern realization `singleBlock_pattern` (Mande's shattering
  construction, one block; full n-block version not done).

## Open (precise gaps)

- Klauck's bound (Holevo / quantum random-access-code bound): the missing
  link from VC-dimension to one-way quantum CC. Not formalized anywhere here.
- Full n-block shattering (single block done); dual-polynomial LP duality
  (Lee–Zhang L2); QIC chain rules / HQIC sandwich (Anshu L4).
- The lifting theorem itself: OPEN. Conditional structure (QICZ(G) > 0) is
  the known obstruction, not a technical gap.
- `LandsbergRigidityAndGroverNoGo.lean` (20th quantum-lifting module) now
  compiles exit 0 in ~/workspace/quantum-lifting/ but is NOT in
  compiled-push/quantum-lifting/ — push awaits Trevor's go-ahead.

## Status 2026-12-09 (rung 3): pin-down done; VER + abstract assembly proved; QIC instantiation blocked

Cluster: `LeanFormalization/Lifting/` — 7 Lean files + `QICGap.md`, **33 theorems, 0 code `sorry` / `admit` / `axiom`**, every file fresh-recompiled exit 0 by the coordinator, `#print axioms` on the five main new theorems shows only standard axioms. Local commit only; nothing pushed (pushing routes through the main agent).

### Pin-down (read from arXiv:2012.03415, HTML full text)

Theorem numbering differs between the paper's introduction and body: intro Thm 1 = body Thm 13 (classical CAdv lifting, §3); intro Thm 5 = body Thm 17 (conditional Adv₁ lifting, §5); the bounded-round theorem is body **Theorem 15** (§4).

- **Theorem 15 is UNCONDITIONAL**: for constant-sized versatile G, `QCC^r(f∘G) = Ω̃(CAdv(f)/r²)`; at r=1, `QCC¹(f∘G) = Ω̃(CAdv(f))`. The `QICZ(G) > 0` condition belongs only to Thm 17 (Adv₁, unbounded rounds) and may be vacuous — it does not touch this rung. The QICZ early exit does NOT trigger.
- **Weight scheme** (Thm 15 proof): `q'(z,i) = Σ_{t odd} I(X_i : B_t C_t | X_{<i} Y D U) + Σ_{t even} I(Y_i : A_t C_t | Y_{<i} X D U)` (HQIC terms), with `(1/r)Σ_i q'(z,i) = (1/r)·HQIC ≤ QIC ≤ QCC(Π)` and feasibility (paper's (2)) `Σ_{i:z_i≠w_i} min{q'(z,i),q'(w,i)} = Ω̃(1/r)`.
- **CAdv** (§2.2.2): min over weight schemes `q ≥ 0` of `max_x Σ_i q(x,i)` subject to `Σ_{i:x_i≠y_i} min{q(x,i),q(y,i)} ≥ 1` for `f(x) ≠ f(y)` (relations: `f(x) ∩ f(y) = ∅`).
- **VER** (§3.1): `VER(x,y) = 1` iff `x+y ≡ 2,3 (mod 4)`; versatile = flippability + random self-reducibility + AND₂/OR₂ non-triviality.
- **Lemma 14**: r-round quantum protocol for G (containing AND₂, OR₂) has `QIC(Π,μ₀), QIC(Π,μ₁) = Ω̃(1/r)`, via [BGK+18]. **HQIC/QIC sandwich** [LT17 = Laurière–Touchette, arXiv:1701.02062, not Touchette alone]: `QIC ≥ (1/r)HQIC ≥ (1/2r)QIC`.

### What is proved in Lean (rung 3)

- `VerGadget.lean` (11 thm): `verGadget`, `ver_flippable`, `ver_contains_and`, `ver_contains_or`, `ver_perm_preserves`, `ver_random_self_reducible` (8-pair family hits each fibre exactly once, both cards 8), `IsVersatile`, `ver_versatile`. Note: `decide` cannot prove the Finset image=fibre equality directly (Quot-based `Finset.decidableEq`); proved via subset + both cards 8 + `Finset.eq_of_subset_of_card_le`.
- `CAdvLifting.lean` (5 thm): paper's CAdv primal (`CAdvWeight`, `CAdvFeasible`, `cadvCost` via `Finset.max'`, `cadv` as sInf, `cadv_le_of_feasible`), and the **abstract assembly** `cadv_lifting_assembly` (given (hsum) `Σᵢ q' ≤ r·C` and (hfeas) `c/r ≤ Σ min q'`, conclude `cadv f ≤ (r²/c)·C` by normalizing `q := q'·(r/c)`) plus `cadv_lifting_r1` (`cadv f ≤ (1/c)·C`). Total-function case only; the paper states Thm 15 for relations. The assembly is conditional on the two information bounds as hypotheses — it does NOT prove Theorem 15.
- `QICGap.md`: exact Mathlib survey + citation verification + gap list. Honest finitary form of feasibility carries the BGK+18 factor: `c/(r·log⁸ r)` (AND QIC `Ω(1/(r·log⁸ r))`, Cor 7.2); the assembly's `c` absorbs it.

### The gap (why the assembly is conditional)

Mathlib has no von Neumann entropy, density operator, partial trace, quantum/classical mutual information, QIC/HQIC, Holevo/Klauck bounds, or strong subadditivity — only `Real.binEntropy` (nats), classical KL divergence (chain rule + data processing), Hoeffding's inequality, `Matrix.trace`/`PosSemidef`/`kronecker`, and a spectral theorem. **Single biggest blocker: strong subadditivity (Lieb–Ruskai)** — it underwrites nonnegativity of every QIC/HQIC term and the data-processing steps; formalizing it is a research-level project. The assembly itself needs no SSA; Hoeffding is the one step Mathlib already supplies. [LT17] and [BGK+18] both verified as proved, peer-reviewed theorems. QICZ(G) > 0 and full Adv lifting remain open mathematics.

## Status 2026-12-10 (approximate-degree core): literature pin-down done from primary sources; FourierCube worker launched

Direction picked by Trevor 2026-12-10 08:35:53 PST: Lee–Zhang/Sherstov
approximate-degree core. Pin-down verified against the primary sources
(coordinator, this turn):

- **Sherstov, "The Pattern Matrix Method", ECCC TR07-100 (2007)**
  (read from `https://eccc.weizmann.ac.il/report/2007/100/download/`):
  Thm 5.1/1.2 — pattern matrix F for f: {0,1}^t → {0,1} with
  d = deg_{1/3}(f): Q_{1/5}(F) ≥ Q*(F) ≥ (d/4)·log₂(n/t) − 2.
  Thm 2.4 — discrepancy method (Razborov): Q*_{1/2−ε} ≥
  (1/2)·log₂((⟨K,M⟩ − 2ε)/(‖K‖·√{|X||Y|})) − O(1) for ‖K‖₁ = 1.
  Thm 3.3 (Approximation/Orthogonality Principle) — best uniform error
  ε*(f,Φ) = modulus of orthogonality γ*(f,Φ), by LP duality.
  Cor 3.3.1 (dual polynomial) — deg_ε(f) = d implies ∃ ψ with
  ψ̂(S) = 0 for |S| < d, Σ|ψ| = 1, Σ ψ(z)f(z) > ε.
  Thm 4.3 — pattern-matrix singular values:
  2^{(n+t)/2}·(n/t)^{(t−|S|)/2}·|φ̂(S)|, multiplicity (n/t)^{|S|}.
  Def 2.6 — deg_ε(f) via span{χ_S : |S| ≤ d}; Thm 2.8 (Paturi) —
  symmetric f has deg_{1/3}(f) = Θ(√{n(ℓ₀+ℓ₁)}).
- **Lee–Zhang, arXiv:1003.1443 (2010)** (read from arXiv PDF):
  Lemma 1 (dual polynomial, Sherstov/Shi–Zhu) — d = deg_ε(f) implies
  ∃ v with ⟨v,χ_T⟩ = 0 (|T| < d), ‖v‖₁ = 1, ⟨v,f⟩ ≥ ε.
  Thm 7 (rank formula) — rk(M_{f∘g^n}) =
  Σ_{T : f̂_T ≠ 0} rk(M_g)^{|T|} for strongly balanced g.
  Thm 8 (main, generalizes Sherstov Thm 5.1) — for strongly balanced
  g (every row and column of the sign matrix M_g sums to zero):
  Q*_ε(f∘g^n) ≥ deg_{ε₀}(f)·log₂(√{|X||Y|}/‖M_g‖) − O(1),
  any ε > 0, ε₀ > 2ε. Cor 3 — same with log(1/disc_U(M_g)).
  Thm 9 (Shi–Zhu) — Q_ε(f∘g^n) ≥ Ω(deg_{ε₀}(f)) provided
  spectral discrepancy ρ(M_g) ≤ deg_{ε₀}(f)/(2en).
  Thm 10 — Q*_ε(f∘g^n) ≥ deg_{ε₀}(f) − O(1) provided a balanced μ
  with γ₂*(M_g • μ) ≤ deg_{ε₀}(f)/(2en).
  Key lemma (Thm 7/8 proofs): strongly balanced ⟹
  M_{χ_T∘g^n}·M_{χ_S∘g^n}† = 0 for S ≠ T, so by Fact 1
  ‖Σ B_i‖ = max_i ‖B_i‖ (orthogonality, not triangle inequality).
- **Mathlib availability (coordinator, this turn):** no Farkas lemma
  found. Separation theorems exist in
  `Mathlib/Analysis/LocallyConvex/Separation.lean`:
  `geometric_hahn_banach_point_closed`, `..._closed_point`,
  `..._compact_closed`, `..._open`, `..._of_nonempty_interior`,
  `..._point_point`. `Metric.isCompact_of_isClosed_isBounded` exists
  (proper spaces). `Finset.sum_univ_pi` exists
  (`Mathlib/Algebra/BigOperators/Ring/Finset.lean`).
  So the hard direction of Sherstov Thm 3.3 is attackable via strict
  separation of f from W + B (W = span{χ_S : |S| < d} finite-dim hence
  closed; B = closed L∞ ball radius ε, compact in finite dimensions;
  W + B closed as closed + compact), with Riesz representation via
  `InnerProductSpace.toDual` on EuclideanSpace ℝ X. If separation
  proves unusable, that is the precisely-named gap (finite-dimensional
  separation / Farkas), not a routing-around.

### Formalization plan (this rung)

Coordinates avoiding Finset-subset pain: n = t·m (t blocks of size m).
Rows x: Fin t → Fin m → Bool; columns (V, w), V: Fin t → Fin m,
w: Fin t → Bool; entry φ(x|_V ⊕ w).

- `FourierCube.lean` (worker launched 2026-12-10): characters,
  orthogonality, Fourier coefficients, inversion, Parseval, degree,
  approximate degree.
- `DualPolynomial.lean` (next): dual polynomial; easy direction of
  Thm 3.3 proved; hard direction via Hahn–Banach separation.
- `PatternMatrix.lean` (next): pattern matrix as a plain function;
  spectral-norm lemma via A_S^T A_T = 0 for S ≠ T.
- `ApproxDegreeLifting.lean` (last): assembly — dual ψ + spectral
  bound ⟹ ‖K‖₁ = 1, ⟨K,M⟩ > 2/3, ‖K‖ ≤ 2^{−(n+t)/2}m^{−(t+d)/2};
  discrepancy bound for rectangles; final disc→QCC step (Thm 2.4) as
  a hypothesis, rung-3 style: a protocol of cost C computing F with
  error ≤ 1/5 gives C ≥ (d/4)log₂ m − 2, taking the factorization
  bound (Thm 2.3's conclusion) as hypothesis.

## Status 2026-12-10 (approximate-degree core): Fourier + dual polynomial + pattern matrix all PROVED in Lean; assembly running

Cluster now **92 theorems** (33 from rungs 1–3 + 59 new), 0 sorry/admit/axiom,
every new file fresh-recompiled exit 0 by the coordinator personally
(`lake env lean`, plus declaration recounts and sorry-greps).

- **`FourierCube.lean`** (347 lines, 19 thm + 4 def): characters, `char_mul`,
  `sum_char`, `char_orth`, `fourier_inversion`, `fourierCoeff_bound`
  (Sherstov Prop 2.1 form), `parseval`, `degLE`, `ApproxDegLE`, monotonicity.
- **`DualPolynomial.lean`** (579 lines, 24 thm + 3 def): `DualPoly` definition;
  easy direction `dualPoly_implies_not_approxDegLE` PROVED; bridge lemma
  `approxDegLE_flip` (Sherstov (2.6), factor 2) PROVED; **hard direction
  `dualPoly_exists_of_not_approxDegLE` PROVED** — no stall. Route: strict
  Hahn–Banach separation (`geometric_hahn_banach_closed_point`) of f from
  W + B (W = span{χ_S : |S| < d}, finite-dim hence closed; B = L∞ ball,
  compact; W + B closed via sequential argument), functional vanishes on W,
  explicit Riesz representation ψ z = ℓ (Pi.single z 1), maximiser
  b* z = ±ε gives ε‖ψ‖₁ < ⟨ψ,f⟩, normalise to ‖ψ‖₁ = 1. Convention:
  `DualPoly ε f (d+1)` from `¬ ApproxDegLE ε f d`. The `0 ≤ ε` hypothesis
  is NECESSARY (documented counterexample: ε < 0 makes
  ¬ApproxDegLE vacuous while d ≥ 2^t leaves no orthogonal ψ).
- **`PatternMatrix.lean`** (843 lines, 16 thm + 4 def): `patternMatrix`,
  `patternChar`, `l2norm`; `patternChar_gram`; orthogonality
  `patternChar_gram_vanish` (Sherstov (4.4)/(4.5)); `patternChar_norm_bound`
  (elementary Gram route, no eigenvalues); `patternMatrix_spectral_bound`
  (SUM form); `patternMatrix_dual_bound` (dual case). **Honest correction
  (worker-caught, recomputed): the sum form is a factor 2^t weaker than
  Sherstov's max-form (5.6)** — with the sharp per-coefficient bound the
  assembly gets ‖K‖ ≤ 2^{−(n−t)/2}m^{−(t+d)/2}, not
  2^{−(n+t)/2}m^{−(t+d)/2}. The MAX form (Thm 4.3) stays OPEN (needs a
  Bessel/projection argument on top of orthogonality).
- **`ApproxDegreeLifting.lean`** (848 lines, 11 thm) COMPLETE 2026-12-10,
  verified by the coordinator: fresh `lake env lean` exit 0 (warnings
  only: deprecations, unused simp args), 0 sorry/admit/axiom, `#print
  axioms` on `patternMatrix_lifting`,
  `dualPoly_exists_of_not_approxDegLE`, `patternMatrix_spectral_bound`
  shows only standard axioms; all 11 cluster files recompile exit 0.
  Proved: fiber counting `sum_patternMatrix_fiber` (each z hit 2^{n−t}
  times, via explicit equiv); witness K with `witness_l1` (‖K‖₁ = 1),
  `witness_corr` (⟨K,M⟩ = ⟨ψ,g⟩ > 2/3), `witness_bilinear`
  (‖K‖ ≤ 2^{−(n−t)/2}m^{−(t+d)/2} in sqrt form); general
  factorization/discrepancy lemma `inner_K_factor_le`,
  `inner_K_one_le` (fully general in X, Y, ι, C, a, b — reusable for
  Lee–Zhang); **main theorem `patternMatrix_lifting` (Sherstov Thm 5.1,
  honest weakening): c ≥ (d/4)·log₂m − t/2 − 2**, given g ±1-valued,
  1 ≤ d, ¬ApproxDegLE (2/3) g (d−1), size hypothesis
  1 ≤ (2/15)·2^{−t}·√(m^d), a factorization of the acceptance matrix
  with Frobenius bounds 2^c·√|rows|, 2^c·√|cols| (Thm 2.3's conclusion
  as HYPOTHESIS — the quantum-protocol → factorization step is not
  formalized), and entrywise |(1−2Π) − M| ≤ 2/5 (the formal content of
  error ≤ 1/5). The −t/2 and −2 are in the theorem and documented in
  the header. The `hg` (±1-valued) hypothesis is unused by the proof
  and kept as specified. Cluster now **106 theorems** (inclusive count
  incl. private helpers; 70 new this rung), 3,551 lines. Local commit
  to follow; pushes route through the main agent.

### Still open after rung 3

- The QIC instantiation: (hsum) and (hfeas) as theorems about actual quantum information cost — blocked on the entropy stack + SSA, then the LT17 and BGK+18 formalizations.
- Klauck's bound (rung 2's missing link); full n-block shattering; dual-polynomial LP duality (Lee–Zhang).
- The lifting theorem itself: OPEN as a formalized statement. The conditional structure (QICZ(G) > 0) is the known obstruction for Adv₁, not for Theorem 15.
