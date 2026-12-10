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

### Still open after rung 3

- The QIC instantiation: (hsum) and (hfeas) as theorems about actual quantum information cost — blocked on the entropy stack + SSA, then the LT17 and BGK+18 formalizations.
- Klauck's bound (rung 2's missing link); full n-block shattering; dual-polynomial LP duality (Lee–Zhang).
- The lifting theorem itself: OPEN as a formalized statement. The conditional structure (QICZ(G) > 0) is the known obstruction for Adv₁, not for Theorem 15.
