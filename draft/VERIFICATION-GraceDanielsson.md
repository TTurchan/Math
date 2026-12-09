# Independent verification: Grace–Danielsson, n-dimensional ellipsoids

Paper: `~/workspace/user/files/Grace-Danielsson.pdf` (Trevor Turchan, Nov 2026).
Checked 2026-12-09 by reading the PDF in full and re-deriving the load-bearing
steps by hand. Trevor checked it thoroughly himself (main chat 2026-12-09);
this is a second, independent pass, done because a Lean formalization of the
paper is now being written into `LeanFormalization/GraceDanielsson/`.

## Verdict

The mathematics checks out. Every load-bearing step I re-derived holds as
stated, with two findings below — one is a typo in the paper that the Lean
formalization has already corrected, the other is a glossed step in Lemma 2
that the Lean proof will need to make explicit.

## Checked and confirmed

- **Lemma 2, (ii)⇒(i).** Self-duality of the Lorentz cone is correct:
  `yᵀy' = y₀y₀' − ⃗y·⃗y' ≥ y₀y₀' − |⃗y||⃗y'| ≥ 0` for `y, y' ∈ L`.
- **Lemma 2, (i)⇒(ii), non-degenerate case.** The barycentric-coordinate
  identities give exactly `W_E = Σ (1, v_j)(α_j, β_j)ᵀ` with
  `(1, v_j), (α_j, β_j) ∈ L`. Correct.
- **Theorem 3(c) trace argument.** `Σ a_i = Σ_j ⃗x_j·⃗y_j ≤ Σ_j x_{j0} y_{j0}
  = D₀₀ = 1`. Correct; uses no bound on the number of terms, so Remark 8
  (at most `n+1` terms) follows.
- **Proposition 5 (Lorentz SVD).** S-lemma step, generalised eigenproblem
  `Jx = νBx`, exactly one positive `ν` by Sylvester's law, spectrum
  identification `P⁻¹(JA)P = Σ²`, and `σ₀ ≥ σ_i` from applying `Σ` to
  `(1, e_i)`. All re-derived; correct. `P⁻¹ = JPᵀJ` and `P⁻ᵀ = JPJ` check out.
- **Lemma 6 (constant diagonal).** Givens-rotation induction is sound: after
  fixing one diagonal entry to the trace mean `t`, the remaining principal
  block still has mean diagonal `t`, and later rotations do not touch the
  fixed entry. Correct.
- **Proposition 7 (centred case).** Correct **with the corrected `K`** (see
  Finding 1). `U = D^{1/2}O`, `UUᵀ = D`, `u_kᵀJu_k = (OᵀKO)_{kk} ≥ 0`,
  sign choice puts `u_k ∈ L`; `tr K = 0` case puts vertices on the sphere.
- **Theorem 1 assembly.** `W_E = σ₀ Σ (Λu_k)(P⁻ᵀu_k)ᵀ` with both factors in
  `L`: `P⁻ᵀu_k = JPJu_k ∈ L` since `J` preserves `L`. Correct. `O(n³)` cost
  claim follows (eigendecomposition + ≤ n Givens rotations).
- **Corollary 10 (Egan).** Block computation re-derived: `σ₀² + σₙ² =
  1 − d² + r²`, `σ₀σₙ = r`, so `(σ₀ − σₙ)² = (1 − r)² − d²`, and the
  condition is exactly `d² ≤ (1 − nr)(1 + (n−2)r)`. Correct.
- **Corollary 11 (axial/centred).** Axial formula re-derived from the same
  block: `d² ≤ (1 − Σa_i)(1 − a_k + Σ_{i≠k} a_i)`; centred case
  `Σa_i ≤ 1`. Correct.
- **Theorem 9, diagonal case.** `M(D) = I + Σ a_i J_i` with commuting
  involutions `J_i`; smallest eigenvalue over `M, M̃` jointly is
  `1 − Σ|a_i|` (parity-class argument for odd `n`). Correct as stated.
  The containment pairing (`M(W_E) ⪰ 0 ⇒ E ⊆ Bⁿ`) also checks out via the
  partial trace against `I ⊗ Φ(1,u)`.
- **Table 1 (EB thresholds).** Depolarising `p ≥ 2/3` and Pauli
  `Σ|λ_i| ≤ 1` follow directly from Corollary 11. Amplitude damping:
  re-derived the axial condition with `s = √(1−γ)`; the two sides differ by
  exactly `−4s²`, so it holds only at `s = 0`, i.e. `γ = 1`. The table's
  `γ = 1` entry is correct (not a typo).

## Finding 1 — Prop 7 typo, already corrected in Lean

The paper writes `K = DJD = diag(1, −a₁, …, −aₙ)`. As written this is
wrong: `DJD = diag(1, −a₁², …, −aₙ²)`. The matrix the proof actually uses
is `K = D^{1/2}JD^{1/2} = diag(1, −a₁, …, −aₙ)`, which is what makes
`UᵀJU = OᵀKO` hold for `U = D^{1/2}O`. The Lean formalization already uses
the corrected form — `Centred.lean` line 16 states
`K = D^{1/2} J D^{1/2}` and builds `U` from `Real.sqrt (a i)`. No action
needed; recorded here so nobody "fixes" the Lean file back to the paper's
formula.

## Finding 2 — Lemma 2 degenerate case needs the scaling made explicit

The paper handles affinely dependent vertices in one sentence: "`∆` is a
limit of nondegenerate simplices in `(1+ε)Bⁿ`". As written this glosses a
step: a simplex in `(1+ε)Bⁿ` has vertices with `|v_j| ≤ 1+ε`, so
`(1, v_j) ∉ L` and the decomposition does not directly apply. The repair is
routine — apply the non-degenerate argument to the simplex scaled by
`1/(1+ε)`, which lies in `Bⁿ` and contains `E/(1+ε)`, giving a decomposition
of the scaled matrix, then take `ε → 0` using boundedness (`α_j` sum to 1,
`|β_j| ≤ α_j`). The conclusion is unaffected. But the Lean proof of Lemma 2
(`Lemma2.lean`, not yet written as of this check — `Centred.lean` carries a
TODO waiting on it) will need this scaling written out, not the paper's
one-liner. Flagging now, while that file is still unwritten.

## Not verified

- **§9 numerics.** The paper says scripts are ancillary files; they are not
  in this workspace, so the 49 optimisation runs, 200,000 / 50,000 / 13,040
  cross-checks and 420 construction runs are taken as reported.
- **Cited sources.** Drozdov [2], Milne [7], Sanpera–Tarrach–Vidal [9] and
  the other references are taken as cited; only the statements used here were
  checked against the paper's own derivations.
- **Theorem 9, "(5) alone suffices" step.** The Segre-quadric argument (a
  2-dimensional negative eigenspace would be a line in `P³` meeting the
  Segre quadric) was checked at sketch level only, not re-proved.
