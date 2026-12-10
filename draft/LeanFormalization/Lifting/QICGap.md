# QIC gap analysis for rung 3 (Theorem 15 of Anshu–Ben-David–Kundu)

Date: 2026-12-09. Documentation only — no Lean code in this file.
Target paper: Anshu, Ben-David, Kundu, "On Query-to-Communication Lifting for
Adversary Bounds", arXiv:2012.03415, §4 (Theorem 15), with §2.4 for the
definitions and §5 (Theorem 17) for the conditional result that is NOT the target.

## 0. Two corrections to the brief (read first)

1. **There is no `CAdvLifting.lean` in this cluster.** A search of the whole
   `~/workspace/lean-formalization/` tree (excluding `.lake`) finds no file of
   that name and no `(hsum)` / `(hfeas)` hypotheses anywhere. The only
   assembly that exists is `abdk_gamma2_assembly` in `AdversaryCore.lean`
   (the γ₂/quadratic-relation assembly from rung 1, a different theorem).
   The interface in §4 below is therefore a **specification for a future
   `CAdvLifting.lean`**, not a description of an existing file.
2. **[LT17] is Laurière–Touchette, not Touchette alone.** The solo-Touchette
   paper is [Tou15] (arXiv:1404.3733, STOC 2015), which defines QIC. The
   HQIC/QIC sandwich is attributed by Anshu et al. §2.4 to [LT17] =
   Laurière–Touchette, arXiv:1701.02062, ITCS 2017. See §2.

A third, positive, update: `VerGadget.lean` (present in `Lifting/` as of this
writing, after the rung 1–2 log) already formalizes the VER gadget and proves
`ver_versatile : IsVersatile verGadget`, including flippability, AND₂/OR₂
containment, and random self-reducibility. So the "versatile gadget" input to
Theorem 15 is done; the gap is entirely on the QIC side.

## 1. What Mathlib has (surveyed by grep, 2026-12-09)

Mathlib checkout: `~/workspace/lean-formalization/.lake/packages/mathlib/`,
pinned in `lakefile.toml` at `rev = "v4.36.0"`, commit `fc4f59e5`.
All paths below are relative to `Mathlib/`.

### 1.1 Present and directly usable

| Item | Location | What it provides |
|---|---|---|
| Binary entropy | `Analysis/SpecialFunctions/BinaryEntropy.lean` (452 lines) | `Real.binEntropy p := p * log p⁻¹ + (1-p) * log (1-p)⁻¹` and `Real.qaryEntropy`, **in nats** (natural log). Positivity/nonnegativity on `[0,1]` (`binEntropy_pos`, `binEntropy_nonneg`), `binEntropy_le_log_two`, `deriv_binEntropy`, second derivative, strict concavity (`strictConcave_binEntropy`), strict monotonicity on each half. |
| `x log x` toolkit | `Analysis/SpecialFunctions/Log/NegMulLog.lean` | Continuity/differentiability of `x ↦ x * log x`, `strictConvexOn_mul_log`, `mul_log_nonpos` on `[0,1]` — the analytic substrate for any entropy definition. |
| Classical KL divergence | `InformationTheory/KullbackLeibler/Basic.lean`, `ChainRule.lean`, `DataProcessing.lean` | `MeasureTheory.klDiv μ ν : ℝ≥0∞` (nonnegative by definition; Gibbs' inequality as `integral_llr_add_sub_measure_univ_nonneg`); chain rule `klDiv_compProd_eq_add`; data processing `klDiv_map_le`, `klDiv_trim_le`, `klDiv_comp_right_le`. This is **measure-theoretic KL divergence only** — no Shannon entropy, no mutual information built on it. |
| Hoeffding | `Probability/Moments/SubGaussian.lean` | `measure_sum_ge_le_of_iIndepFun` (Hoeffding's inequality for sums of independent sub-Gaussian variables, line 771), `measure_sum_range_ge_le_of_iIndepFun` (line 778), `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` (Hoeffding's lemma, line 832), `hasSubgaussianMGF_of_mem_Icc` (line 850), Azuma–Hoeffding `measure_sum_ge_le_of_hasCondSubgaussianMGF` (line 914). |
| Matrix trace | `LinearAlgebra/Matrix/Trace.lean` | `Matrix.trace`, `trace_add`, `trace_mul_comm`. |
| PSD matrices | `LinearAlgebra/Matrix/PosDef.lean` | `Matrix.PosSemidef` (line 62). |
| Kronecker product | `LinearAlgebra/Matrix/Kronecker.lean` | `Matrix.kronecker` — a plausible substrate for tensor-product registers. |
| Spectral theorem | `Analysis/InnerProductSpace/Spectrum.lean` | Diagonalization of symmetric operators on finite-dimensional inner product spaces (`LinearMap.IsSymmetric.diagonalization_*`, `orthogonalFamily_eigenspaces`). This is the tool a von Neumann entropy definition via eigenvalues would rest on. |

### 1.2 Absent (checked by grep — zero hits)

- **Von Neumann entropy** `S(ρ) = -Tr(ρ log ρ)`: nothing.
- **Density operator / density matrix**: nothing (no `DensityMatrix`,
  `DensityOperator`, or von Neumann algebra entropy; `Analysis/VonNeumannAlgebra/Basic.lean`
  is operator algebras, not quantum states).
- **Partial trace**: nothing (`partialTrace` / `partial_trace`: zero hits).
- **Quantum mutual information / quantum conditional mutual information**:
  nothing.
- **QIC, HQIC/HIC, Holevo bound, Klauck bound**: nothing.
- **Shannon entropy** (general discrete distribution) and **classical mutual
  information**: nothing — only the Bernoulli/q-ary special cases in
  `BinaryEntropy.lean` and the KL divergence above. (Topological/dynamical
  entropy in `Dynamics/TopologicalEntropy/` is unrelated.)
- **Strong subadditivity** (of von Neumann entropy): nothing. (Grep hits for
  "subadditiv" are about subadditive real functions, unrelated.)

### 1.3 A local duplication to be aware of

`Lifting/EntropyFactor.lean` defines its own `Lifting.binEntropy` in **bits**
(`log` divided by `log 2`), and proves `binEntropy (1/3) = log 3 / log 2 - 2/3`
and `0 < 1 - binEntropy (1/3)`. It does **not** use Mathlib's
`Real.binEntropy` (nats). The two differ by a factor of `log 2`; any future
file that mixes them needs a one-line conversion lemma. Neither version is the
von Neumann entropy — both are classical Bernoulli entropy.

## 2. Verification of the two load-bearing external citations

### 2.1 [LT17] — the HQIC/QIC sandwich and QIC ≤ QCC

- **Full citation:** Mathieu Laurière and Dave Touchette, "The Flow of
  Information in Interactive Quantum Protocols: the Cost of Forgetting",
  arXiv:1701.02062 (submitted 8 Jan 2017), ITCS 2017, LIPIcs vol. 67,
  paper 47, DOI `10.4230/LIPIcs.ITCS.2017.47`.
- **Status: proved theorem, peer-reviewed** (ITCS proceedings). Not withdrawn;
  the arXiv long version (39 pages) is the reference Anshu et al. cite.
- **What is relied on.** Anshu et al. §2.4 states, citing [LT17]:
  for an `r`-round protocol `Πʳ`,
  `QIC(Πʳ, μ) ≥ (1/r)·HQIC(Πʳ, μ) ≥ (1/2r)·QIC(Πʳ, μ)`,
  and for any `μ`, `QIC(Π, μ) ≤ QCC(Π)`. (The `QIC ≤ QCC` half is from
  Touchette's original QIC paper, [Tou15] below; Anshu et al. state it in the
  same paragraph.)
- **What was verified in the source.** The arXiv HTML of 1701.02062 was read.
  It defines the Holevo Information Cost (HIC — Anshu et al.'s HQIC is the
  round-summed HIC), the Classical Input Information Cost (CIC), and the
  Classical input Reverse Information Cost (CRIC), and proves Main Result 1:
  `HIC = CIC − CRIC`, `QIC = CIC + CRIC`, hence `CIC ≤ QIC ≤ 2·CIC`
  (Propositions 16, 17, 19 — Proposition 19 confirmed present in the text).
  It also proves Proposition 9: making a protocol "safe" (inputs used only
  as controls) does not increase QIC — used by Anshu et al. §2.4 to work with
  safe protocols throughout §4.
- **Residual check (not done, flagged honestly).** The sandwich
  `QIC ≥ (1/r)HQIC ≥ (1/2r)QIC` in Anshu et al.'s HQIC notation was verified
  *as attributed* in Anshu et al. §2.4, but its exact proposition number
  inside the LT17 long version was not pinned to a line in this pass
  (LT17's notation is HIC/CIC/CRIC; the `1/r` factor comes from the
  round-summed form of HIC). Before formalizing the sandwich, locate it in
  LT17 §5 / Appendix B. This is a citation-hygiene check, not a mathematical
  doubt: LT17's Main Result 1 plus the round-summed definitions give the
  sandwich, and the statement is quoted verbatim in a peer-reviewed paper.
- **Do not confuse with [Tou15]:** Dave Touchette, "Quantum Information
  Complexity and Amortized Communication", arXiv:1404.3733, STOC 2015.
  This defines QIC and proves `QIC = AQCC` (amortized quantum communication
  complexity) and `QIC(Π,μ) ≤ QCC(Π)`. Also proved, peer-reviewed.

### 2.2 [BGK+18] — the near-optimal QIC lower bound for AND₂/OR₂ (Lemma 14)

- **Full citation:** Mark Braverman, Ankit Garg, Young Kun Ko, Jieming Mao,
  Dave Touchette, "Near-optimal bounds on bounded-round quantum communication
  complexity of disjointness", arXiv:1505.03110 (submitted 12 May 2015;
  v1 text dated Feb 2018), FOCS 2015, pp. 773–791; journal version SIAM
  J. Comput. 47(6):2277–2314 (2018), DOI `10.1109/FOCS.2015.53`.
- **Status: proved theorem, peer-reviewed** (FOCS + SICOMP). Not withdrawn.
- **Exact statement relied on (Theorem B / Corollary 7.2, rephrased in the
  paper's introduction):** the `r`-round quantum information complexity of
  AND with prior `(1/3, 1/3, 1/3, 0)` is `Ω(1 / (r·log⁸ r))`. (The paper's
  Theorem A / Theorem 7.3 is the corresponding `Ω(n/(r·log⁸ r))` bound for
  `DISJₙ`; the AND bound is the `n = 1` case via the generalized discrepancy
  method.) The paper also proves `QIC(Π,·)` is continuous in the prior
  (Lemma 4.8), which Anshu et al. §5 uses for the QICZ minimax — not needed
  for Theorem 15.
- **How Lemma 14 uses it.** Anshu et al. Lemma 14: for a constant-sized
  gadget `G` containing AND₂ and OR₂ as subfunctions, with `μ₀, μ₁` uniform
  over its 0- and 1-inputs, any `r`-round quantum protocol `Π` for `G` with
  bounded error has `QIC(Π,μ₀), QIC(Π,μ₁) = Ω̃(1/r)`. Proof: `G` contains
  AND₂, and `μ₀` puts `Ω(1)` weight on the 0-inputs of that AND₂
  subfunction, so the BGK+18 bound applies (and symmetrically for OR₂ /
  `μ₁`). The `Ω̃` hides exactly the `log⁸ r` factor above — so in Lean the
  honest finitary form is `QIC ≥ c/(r·log⁸ r)` for an explicit constant `c`,
  not a bare `1/r`.

## 3. The gap list

### 3.1 Definitions to build from scratch (in dependency order)

1. **Density operator.** A matrix `ρ` over `ℂ` with `ρ.PosSemidef` and
   `Matrix.trace ρ = 1`. Cheap as a *definition* (both ingredients exist,
   §1.1); the work is the API (convex combinations, tensor products via
   `Matrix.kronecker`, unitary conjugation).
2. **Partial trace.** Not present. Needs the tensor-product register
   formalism (bipartite Hilbert space as `Matrix.kronecker` or as linear
   maps on `A ⊗ B`) plus linearity of trace. Estimate: medium — a few
   hundred lines for the definition and its basic lemmas (trace-preserving,
   linearity, compatibility with local unitaries). This is the first real
   modeling decision: matrices vs. abstract finite-dimensional Hilbert
   spaces.
3. **Von Neumann entropy** `S(ρ) = -Tr(ρ log ρ)`. Definition via the
   eigenvalue list (spectral theorem exists, §1.1) or via functional
   calculus. Estimate: medium for the definition + elementary properties
   (nonnegativity, `S ≤ log d`, unitary invariance, additivity on product
   states); the analytic lemmas about `x log x` exist (`NegMulLog.lean`).
4. **Quantum (conditional) mutual information.**
   `I(A:B|C) = S(AC) + S(BC) − S(C) − S(ABC)` (equivalently a quantum
   relative entropy). Definition: easy *once* von Neumann entropy and
   partial trace exist. Its **nonnegativity is exactly strong subadditivity
   (SSA)** — see §3.2.
5. **QIC and HQIC.** Sums over rounds of conditional mutual informations of
   the protocol states `Ψᵗ` (Anshu et al. §2.4). Definition: easy once (4)
   exists *and* a protocol model exists (registers `X, X̃, Y, Ỹ, Aₜ, Bₜ,
   Cₜ`, unitaries `Uₜ`, the global pure states `Ψᵗ`). The protocol model
   itself is a substantial formalization object that does not exist anywhere
   in Mathlib or this cluster; the abstract assembly (§4) is designed to
   avoid building it.

### 3.2 Theorems needed to instantiate the assembly

| Needed fact | Where it is used in Thm 15 | Status / scale |
|---|---|---|
| `q'(z,i) ≥ 0` (each HQIC term nonnegative) | Weight scheme must be nonnegative (Thm 15, first line of proof) | Needs **nonnegativity of quantum conditional MI = SSA**. Deep. |
| Chain rule / telescoping: `Σᵢ q'(z,i) = HQIC(Π,μ_z)` (the `(1/r)Σᵢ q' = (1/r)HQIC` identity) | The `(hsum)` bound | **Equality, no SSA needed**: it is telescoping of the CMI chain rule plus the fact that `Xᵢ` is independent of the other blocks given `YDU`. The quantum chain rule for CMI is an algebraic identity in the entropies once the definition exists (medium). The independence facts are classical facts about the product distributions `μ_z` (cheap — finite probability). |
| Data-processing / monotonicity inequalities, Thm 15 proof steps (1)–(4) in the classical proof (Thm 13) as reused in §4 | The chain of inequalities bounding `Σ min{q'(z,i), q'(w,i)}` by block HQIC terms, and the `Π'`-construction bounds `HQIC(Πᵢ,μ₀) ≤ Σₜ I(X_{B¹}:BₜCₜ|…)` | The *classical* versions are monotonicity of classical CMI under conditioning/discarding — cheap classically, but the *quantum* versions used in §4 are monotonicity of quantum CMI under partial trace / local operations, i.e. **data processing for quantum relative entropy (Lindblad–Uhlmann monotonicity)**, which is equivalent in strength to SSA. Deep. Note the paper's remark (p. §4): the chain of inequalities would FAIL for a QIC-based `q'` (conditioning on `Bₜ` breaks the needed independences) — this is why HQIC, not QIC, is the working definition, and why the sandwich is load-bearing. |
| HQIC/QIC sandwich `QIC ≥ (1/r)HQIC ≥ (1/2r)QIC` [LT17] | Two places: (i) `(1/r)HQIC ≤ QIC ≤ QCC` gives `(hsum)`; (ii) `HQIC(Π',μ) = Ω(QIC(Π',μ))` at the end of the proof, converting Lemma 14's QIC lower bound into the HQIC lower bound that `(hfeas)` needs | Proved in the literature (§2.1); formalizing it means formalizing LT17's Information Flow Lemma and the CIC/CRIC/HIC identities — **large** (a paper-sized formalization in its own right, though the final sandwich statement is short). |
| `QIC(Π,μ) ≤ QCC(Π)` [Tou15] | `(hsum)`: `(1/r)HQIC ≤ QIC ≤ QCC` | Proved in the literature; its proof is the QIC definition plus `I(X̃Ỹ:Cₜ|…) ≤ log|Cₜ|` per round (dimension bound on quantum MI). Medium *given* the entropy stack; the per-round dimension bound itself needs `S(ρ) ≤ log dim`. |
| Lemma 14 (`QIC(Π,μ₀), QIC(Π,μ₁) = Ω̃(1/r)` for `G`) | Converts the `(hfeas)` target into a known bound: `HQIC(Π',μ₀) ≥ (1/kr)·QIC(Π',μ₀) = Ω̃(1/(kr))` with `k = (2/ε²)ln(1/ε)` repetitions | Proved in the literature modulo [BGK+18] (§2.2). Formalizing it means formalizing BGK+18's generalized-discrepancy QIC lower bound — **very large** (a 41-page paper; the discrepancy method for QIC is the hard part, not the reduction from `G` to AND₂, which is a short subfunction argument). |
| Hoeffding's inequality (k-repetition error analysis) | `Π'` correct with probability `≥ 1−ε`: `1 − e^{−ε²k/2} ≥ 1−ε` and `e^{−2(1/2−ε)²k} ≤ ε` for `k = (2/ε²)ln(1/ε)` | **Already in Mathlib** (§1.1). The remaining work is small: instantiate `measure_sum_ge_le_of_iIndepFun` for i.i.d. Bernoulli runs and do the real-number estimates. This is the only step in §4 that is essentially done. |
| `HQIC(Π',μ₀) = k·HQIC(Πᵢ,μ₀)` (additivity over independent repetitions) | Last line of the `Π'` analysis | Follows from the definition of HQIC as a sum of CMIs plus independence of the runs — medium given the entropy stack; no SSA needed for the equality. |

### 3.3 The single biggest blocker, stated plainly

**Strong subadditivity (SSA) of von Neumann entropy** (Lieb–Ruskai, 1973) —
equivalently, monotonicity of quantum relative entropy under partial trace
(Lindblad, 1975; Uhlmann, 1977). It is needed for: nonnegativity of every
QIC/HQIC term, the data-processing steps in the `Π'` bounds, and (through
those) the well-definedness of the weight scheme. It is a deep theorem of
quantum information theory with no elementary proof; formalizing it from
scratch in Lean would be a research-level project on its own (it sits on
operator convexity / the Lieb concavity theorem). **Nothing in the proof of
Theorem 15 that is formalizable at small scale touches SSA** — the assembly
(§4) is elementary real analysis over finite sums once `(hsum)` and `(hfeas)`
are hypotheses. So the correct sequencing is: (a) write the abstract assembly
now (cheap, honest, conditional); (b) treat the entropy stack + SSA as the
long pole, to be attacked separately or imported if Mathlib ever gains it.

What does **not** need SSA: the telescoping identity `Σᵢ q' = HQIC`, the
`k`-repetition Hoeffding estimates, the VER-gadget facts (done), the CAdv
weight-scheme combinatorics (rung 1), and the assembly itself.

What is **not needed at all for Theorem 15** (despite the names): the Holevo
bound (the "Holevo" in HQIC is a naming homage; the properties used come from
[LT17], not from Holevo's theorem) and Klauck's bound (that is rung 2's
missing link, from VC-dimension to one-way quantum communication — it plays
no role in §4).

## 4. Exact interface for the abstract assembly

`CAdvLifting.lean` does not exist yet. The assembly it should contain is the
following, with all quantum content isolated in two hypotheses. Notation:
`f : {0,1}ⁿ → Σ` a relation, `G` a constant-sized versatile gadget
(`IsVersatile G`, already in `VerGadget.lean`), `Π` an `r`-round quantum
protocol for `f ∘ G` with error `≤ ε/2`, `μ_z` the product distribution over
`G⁻¹(z)` (§3.2 of the paper), `q'(z,i)` the HQIC-based weight scheme of
Theorem 15, `CAdv(f)` the classical adversary bound (`adversaryValue` in
`Basic.lean`).

**Hypothesis (hsum) — the sum bound.** For every `z`:
`(1/r) · Σᵢ q'(z,i) = (1/r) · HQIC(Π, μ_z) ≤ QIC(Π, μ_z) ≤ QCC(Π)`.
In Lean, the usable form is `∀ z, ∑ i, q' z i ≤ r * QCC Π` (the `1/r`
factor is bookkeeping). It packages: the telescoping identity, the sandwich
`HQIC ≤ r·QIC`, and `QIC ≤ QCC`.

**Hypothesis (hfeas) — the feasibility inequality (paper's (2)).** For all
`z, w` with `f(z) ∩ f(w) = ∅`:
`Σ_{i : zᵢ ≠ wᵢ} min (q'(z,i)) (q'(w,i)) ≥ c / (r · log⁸ r)`
for an explicit universal constant `c > 0` (the `Ω̃(1/r)` of the paper, with
the `log⁸ r` from [BGK+18] made explicit rather than hidden). It packages:
the classical-style chain of inequalities, the `Π'` simulation construction
with `k = (2/ε²)·ln(1/ε)` repetitions, the Hoeffding error analysis, the
sandwich direction `HQIC ≥ (1/2r)·QIC`, and Lemma 14.

**Assembly theorem (to be proved from (hsum) + (hfeas) + nonnegativity of
`q'`, by elementary finite-sum manipulation only):** for every `r`-round
quantum protocol `Π` computing `f ∘ G`,
`QCC(Π) ≥ CAdv(f) / (C · r² · log⁸ r)` for an explicit constant `C`
— i.e. `QCCʳ(f ∘ G) = Ω̃(CAdv(f)/r²)`, Theorem 15. At `r = 1`:
`QCC¹(f ∘ G) = Ω̃(CAdv(f))`. No SSA, no protocol model, and no entropy is
needed inside this proof; the proof is: normalize `q := q'·(r·log⁸ r)/c`
using (hfeas) to get a valid CAdv weight scheme, then apply (hsum) and the
definition of `CAdv(f)` as a minimum over weight schemes.

**What remains after the assembly is written:** proving (hsum) and (hfeas)
— i.e. everything in §3. The assembly turns Theorem 15 into exactly two
mathematical obligations, both of which live in the QIC/entropy stack.

## 5. Honest calibration

**(a) Open mathematics (do not formalize; do not claim).** Whether
`QICZ(G) > 0` for any (or every) versatile `G` — i.e. whether honest-but-
curious secure 2-party quantum computation of `G` is impossible — is open,
and `QICZ(G)` may be 0 for all `G`, in which case the conditional Theorem 17
(`QCC(f∘G) = Ω̃(Adv₁(f)·QICZ(G))`, §5 of the paper) is vacuous. The full
lifting of the positive-weight quantum adversary `Adv(f)` (not just `CAdv`)
is open. Nothing in rung 3 depends on these.

**(b) Proved mathematics, not yet formalized.** Theorem 15 itself, including
all its QIC steps: the QIC/HQIC definitions and sandwich [LT17, Tou15], the
AND₂/OR₂ QIC lower bound [BGK+18], Lemma 14, the `Π'` simulation and its
Hoeffding analysis. The paper proofs exist and are peer-reviewed; the gap is
purely formalization, and its long pole is the von Neumann entropy stack +
strong subadditivity (§3.3), followed by the LT17 and BGK+18 formalizations.

**(c) Formalized in this cluster.** Rung 1: adversary core, γ₂ weak duality,
`abdk_gamma2_assembly` (`AdversaryCore.lean`, 8 theorems); binary-entropy
numerics (`EntropyFactor.lean`, 4 theorems); single-block IP shattering
(`Shattering.lean`, 2 theorems); VER gadget versatility
(`VerGadget.lean`: `ver_versatile`, flippability, AND₂/OR₂ containment,
random self-reducibility). **Not** formalized: any quantum entropy, any
QIC/HQIC notion, any protocol model, the `(hsum)`/`(hfeas)` interface, or
the Theorem 15 assembly. The Hoeffding step is the one piece where Mathlib
already supplies the theorem and only instantiation is needed.

## Sources consulted

- Anshu–Ben-David–Kundu, arXiv:2012.03415 (HTML full text: §2.4, §3, §4
  Lemma 14 / Theorem 15, §5 Definition 16 / Theorem 17).
- Laurière–Touchette, arXiv:1701.02062 (HTML full text: abstract, Main
  Results 1–3, Propositions 9, 16, 17, 19).
- Touchette, arXiv:1404.3733 (abstract page).
- Braverman–Garg–Ko–Mao–Touchette, arXiv:1505.03110 (abstract page; FOCS
  2015 / SICOMP 2018 versions).
- Local Mathlib checkout, `v4.36.0` (`fc4f59e5`): files listed in §1.1–1.2,
  found by `grep` over the sources, not from memory.
- Local cluster: `LeanFormalization/Lifting/{Basic,AdversaryCore,
  EntropyFactor,Shattering,VerGadget,PROGRESS}.lean/.md`.
