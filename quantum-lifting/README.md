# Quantum Lifting, QSZK, and Complexity Barriers — Lean 4 Formalizations

A collection of 20 Lean 4 (v4.36.0 + Mathlib) modules formalizing the algebraic, metric, and combinatorial cores from our complexity-theory and quantum query-to-communication lifting audits.

> **Status:** Zero `sorry`s and zero custom axioms — every theorem depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `#print axioms` on all 80 theorems. The 42 external-literature axioms the draft carried were verified unused and removed; the results they name are still listed as comments at the end of each file. Ready for `lake exe cache get && lake build`.

## Quick Start

```bash
lake exe cache get
lake build
```

## Module Index (`Research/`)

### Quantum Query-to-Communication Lifting & QSZK / $Q_0$
1. `QuantumLiftingAudit.lean` — GDM perturbation duality, Wu–Yang–Yao hybrid dichotomy, ABK quartic polynomial-method loss.
2. `GeneralLiftingAndQM.lean` — Connes–Adversary telescope lower bound, variational partial-trace monotonicity, QIC round-message balance.
3. `YaoZhouInfoPotential.lean` — Petz resolvent kernel bounds on $[1,2]$, completing-the-square gap, Cauchy–Schwarz round penalty, $1/r$ $\sqrt{n}$ ceiling.
4. `SignedPotentialAndEmbeddings.lean` — Signed-adversary concavity blow-up, signed-split monotonicity failure, positive-weight ED gap, monochromatic $\mathrm{bs}(f)$ balance.
5. `ABDKAdversaryAudit.lean` — ABDK minimax quadratic equivalence ($\mathrm{Adv}^+ \le \mathrm{CAdv} \le 2(\mathrm{Adv}^+)^2$) and bounded-round Sherstov ceiling.
6. `ComplexAdversaryLiftingAudit.lean` — Complex PSD real-part preservation ($\mathrm{Adv}^{\mathbb{C}} = \mathrm{Adv}^{\pm}$, $\gamma_2^{\mathbb{C}} = \gamma_2^{\mathbb{R}}$) and global-message collapse.
7. `ComplexStateConversionLifting.lean` — Real-symmetric trace vanishing on purely imaginary Hermitian targets, Bargmann gauge invariance, complex global-message collapse.
8. `CoherentSchmidtLifting.lean` — Flat complex Fourier spectrum for $i^{|z|}$, $\mathrm{OR}_n \circ \oplus^n$ uniform Schmidt collapse, clean OSR lower bound.
9. `QSZKLiftingCore.lean` — Exact $\mathrm{QSZK} \to \mathrm{QD}$ $1/6$-margin, pure-state trace-distance/fidelity equivalence, Kremer bilinear PSD sandwich.
10. `QDCollapseAndQSZK.lean` — Universal $O(\log n)$ collapse of entanglement-free $\mathrm{QD}^{\mathrm{cc}}$ via quantum fingerprinting and same-input $\mathrm{QSZK}^{\mathrm{cc}}$ evasion.
11. `QSZKConvexityWall.lean` — One-way $2$-Lipschitzness, $1/6$-packing, tomography + Nayak $\Omega(\log n)$ bound, $1$-input convexity cancellation witness.
12. `QSZKSecondMomentAndQ0.lean` — Traceless $\ell_1$-vs-$\ell_2$ sandwich, 2-copy SWAP-test $\Omega(n)$ bound for $d_{\mathrm{out}} \le 7$, $\mathrm{nrank}(\mathrm{NEQ}_n) \le 3$.
13. `LasVegasGamma2AndHighDimQSZK.lean` — Weak duality for $\gamma_2^{\mathrm{LV}}$, `SINK ∘ XOR` triangle collapse, $2m$-copy Schatten threshold shrink, closeness-testing + Nayak inversion.

14. `LandsbergRigidityAndGroverNoGo.lean` — Exact 4×4 Paulsen PSD dilation of the signed Hadamard block (trace 1, nonnegative quadratic form), diagonal phase-unitary invariance of the reduced-message Gram matrix, Grover min-entropy restoration no-go ($C \sqrt{n} < c n$ for $n > (C/c)^2$).

### Complexity Barriers, Invariant Theory (GCT / APS), FFS M-Betti & Torus HSP
15. `NonAlgebrizingTaxonomy.lean` — $k$-UNSAT non-algebrizing crossover, golden-ratio alternation-trading fixed point, half-exponential crossover at $n = 256$.
16. `NonAlgAndFFSMBetti.lean` — Williams fixed-root space-simulation ceiling, Rabinowitsch Vandermonde degree bound, FFS Chebotarev thresholds ($2/5$ vs $4/7$).
17. `GCTAndLiftingAudit.lean` — Null-cone vanishing on continuous invariants, log-rank monochromatic cover, NOF Babai–Nisan–Szegedy collapse.
18. `NullConeAPSAudit.lean` — APS-vs-HN witness, non-archimedean resultant valuation core ($\mathrm{MRV}_k$), $\mathrm{SL}_2 \times \mathrm{SL}_2$ capacity lower bound.
19. `DLP_Q5_TorusHSP.lean` — $U(5)$ Frobenius volume, Heintze–Karcher tube constant $1/53760$, 5-cycle Cauchy–Schwarz, Case A/B bounds, and row-orthogonality lift.
20. `LasVegasRankLifting.lean` — Alon perturbed-identity reduction, ε-biased ECC matrix bounds, one-sided pattern-matrix lifting core, NOR₁₆ exponential LV lower bound.
