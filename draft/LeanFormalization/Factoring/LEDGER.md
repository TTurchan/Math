# LEDGER — Factoring + TLS cluster (Lean formalization, step 1: writing only)

Date: 2026-12-06 (evening PST). Coordinator: factoring + TLS cluster subagent.
Instruction (2026-12-06 21:00 PST): write Lean for everything, focus on
writing rather than compiling, get through the bulk now, fix bugs as step 2.
A Mathlib fetch is running in the background; assume it has NOT succeeded —
all `import Mathlib` files below are written as if Mathlib is unavailable here.

**Nothing in this directory has been compiled.** No `lean`, no `lake build` was run.
Bug-fixing is step 2, not now. Every `sorry` below carries a
`-- TODO (step 2): <what is missing>` comment and is counted here.

## Counts (verified by grep, 2026-12-06)

- Files: 7 Lean files, 697 lines total, 39,352 bytes.
- Real theorem/lemma declarations: 41.
  - Proved without `sorry` (as written; **uncompiled, so "proved" means the
    proof text is complete in the file, not machine-checked**): **20**.
  - Drafts containing `sorry`: **21** (every one with a `-- TODO (step 2)` comment).
- Core-Lean files (no imports): 1 (`Miller.lean`, 0 sorries).
- Mathlib drafts (`import Mathlib`): 6.
- Files with at least one `sorry`: 6 of 7.

Per-file (grep-verified `sorry` counts; the LpTransfer grep hit of 4 includes
one occurrence of the word `sorry` inside a comment — real sorries there are 3):

| File | Rank(s) | Decls | No-sorry | Sorry | Status |
|---|---|---|---|---|---|
| `Miller.lean` | 44 | 15 | 15 | 0 | Core, no imports |
| `M1.lean` | 24 | 5 | 2 | 3 | Mathlib draft |
| `Sumset.lean` | 43 | 1 (+1 open `Prop` def) | 0 | 1 | Mathlib draft |
| `Cogentic.lean` | 45, 87 | 8 | 1 | 7 | Mathlib draft |
| `PepsMera.lean` | 47 | 6 | 1 | 5 | Mathlib draft |
| `LpTransfer.lean` | 94 | 4 | 1 | 3 | Mathlib draft |
| `PollardPminus1.lean` | 92 (fragment) | 2 | 0 | 2 | Mathlib draft |

## Per-file status

### `Miller.lean` — rank 44 (core, no imports, 0 sorries)
- `lam'Semiprime` def: λ′(n) = lcm{p−1 : p | n} over distinct prime divisors.
- `lambda'_semiprime_not_dvd`: λ′(pq) ∤ pq−1 for distinct odd primes p < q.
  Full proof attempt in the file: lcm argument via `Nat.lcm_dvd`,
  `Nat.dvd_sub'`, `Nat.le_of_dvd`, `omega`. **Uncompiled.**
- 14 `decide` facts: 2^17 mod 35 = 32; gcd(2^17±1, 35) = 1; 2^17 mod 5 = 2,
  mod 7 = 4; gcd(11^17−1, 35) = 5; 2^6 mod 35 = 29, gcd(28,35) = 7,
  gcd(30,35) = 5; λ′(35) = 12; lcm(1..10) = 2520, 12 ∣ 2520; λ′(561) = 80,
  80 ∣ 560.
- Source: `~/workspace/factoring/analysis-miller-grh-factoring.md`.
- Caveats carried from the note: Miller (1976) proved deterministic poly-time
  primality assuming ERH and factoring poly-time equivalent to computing φ
  (i.e. given a φ-oracle), NOT factoring from N alone. ERH here = GRH for
  Dirichlet L-functions; the only place ERH/Bach is used is the smallness of
  the splitting base a — the algebra is unconditional. No 2-power removal in
  λ′ itself (2-adic handling is in the splitting step, v₂, λ′/2).

### `M1.lean` — rank 24 (Mathlib draft, 3 sorries)
- `centre`, `bsgsExp`, `deltaC` defs.
- `deltaC_lower_bound` (sorry): Δ_C(a,b) ≥ √N/(2√((a+1)(b+1))) − 2 > 0.
  First missing piece: real-analysis bound on the mixed second difference of
  ⌈√(4abN)⌉ (ceil + sqrt estimates in Mathlib).
- `deltaC_pos` (sorry): positivity of Δ_C.
- `functional_M1_false` (no-sorry as written): functional M1 refuted, via the
  alternating-sum argument + `omega`. **Uncompiled.**
- `approx_bad_pair` (sorry): (F-approx) fails on ≥ 1/4 of pairs.
- `mod_ord_kills_block` (no-sorry as written): block killed only if
  ord_N(α) ∤ Δ_C, via `Nat.le_of_dvd`. The gcd/large-order condition is stated
  as an explicit hypothesis — the note proves gcd of Δ_C over the tiling is 1
  only for specific N (1009×1013, 10007×10009, 99991×100003), NOT for every N,
  so the mod-ord version is conditional, as the task required.
- Source: `~/workspace/factoring/analysis-factoring-m1.md`.
- Caveats: Harvey optimum 1/5 at ρ=μ=1/5; M1 optimum at (ρ,μ)=(1/3,1/6).
  Thm 1 fails already on block (1,1),(1,2),(2,1),(2,2): Δ_C(1,1) ≈ 0.34√N,
  346 at N=1009×1013. Block/pair failure fractions 0.180, 0.201, 0.213, 0.220
  → 1/4 at r=100, 1000, 10⁴, 10⁵; cost ≥ N^{1/3−o(1)}, worse than N^{1/5}.
  Obstruction is pure real analysis (∂²√(ab)/∂a∂b ≠ 0).

### `Sumset.lean` — rank 43 (Mathlib draft, 1 sorry)
- `sumsetC`, `sumsetE`, `sumsetPairs`, `sumsetP`, `sumsetH`, `sumsetQ` defs;
  `sumsetMaxH` def.
- `sumset_Q_lower_bound` (sorry): Q ≥ r^{5/2}(log r)⁴/(8√N)(1+o(1)), so
  Lemma_F is false. First missing piece: the Cauchy/pigeonhole counting
  argument in Mathlib (finite-sum manipulation + `Asymptotics.IsLittleO`
  handling).
- `EstimateH` is a `Prop` via `Asymptotics.IsLittleO` — the open diagonal
  estimate (H), max_s h(s) = o((log r)²), recorded as an open statement,
  NOT a theorem.
- Source: `~/workspace/factoring/analysis-factoring-sumset.md`.
- Caveats: asymptotic only, no certified crossing point (fitted crossing near
  r≈2700 for N≈10⁸). Diagonal N≍r³: total Θ(r²), constant ≈5.4. Numerics
  max h = 8,8,10,14 at diagonal r=50,80,120,200. D(100)=482, D(1000)=7069.
  V_b = (2r−1)(4√(Nr)+2r+2); Q = Σ_s h(s)² − 2P(P−1); ×8 correction (each
  4-cycle yields 8 ordered quadruples); critical exponent A* = 1.

### `Cogentic.lean` — ranks 45, 87 (Mathlib draft, 7 sorries)
- 7 sorry-draft numeric theorems: `cogentic_kidx_exceeds_runtime`,
  `cogentic_guard_fails`, `cogentic_mtilde_cap_fails`, `one_div_log_two`,
  `cogentic_phase_budget`, `cogentic_fixed_point`, `cogentic_never_beats_nfs`.
  First missing piece in each case: real log/exp numeric bounds in Mathlib
  (`Real.log`/`Real.exp` estimates, `norm_num` on large exponentials).
- `cogentic_toy_mstar` (no-sorry as written): lcm [5100,850,510,1275] = 5100
  by `decide`.
- Source: `~/workspace/factoring/analysis-factoring-eth-cogentic.md`.
- Caveats: rank 45 — RSA-2048 (L=ln N=1419.6): ln Kidx = 1538.8 > 3L^{3/4} =
  693.8; guard ln(4·Kidx)=1540.2 vs κ·e(N;13,20)=76.9; ln M̃ ≥ e^1539 ≈ 10^668
  vs claimed cap exp(L^0.65)=e^112 ≈ 10^48; guard first passes only at
  ln L ≈ 733; runtime crossover at ln L ≈ 22.5; root cause: constant 1/κ ≈
  1.4427, not κ ≈ 0.6931. Toy N=101·103, M*=5100, orders [5100,850,510,1275];
  Lemma 11.1 verified at toy scale only; Props 9.3/10.1, Lemmas 7.4/7.5/
  8.2(2)–(3) not re-derived.
- Rank 87 — phase 21.15 + 104·2^{−1/3} = 103.71 < 104 < 105 (recomputed
  82.5449); fixed point c* = 21.15/(1−2^{−1/3}) = 102.5209; ratio vs NFS
  2^6265.2 at N=2^2048. **Cogentic Thm 1.1 is UNVERIFIED** (no peer review,
  zero Lean files) — all rank-87 arithmetic is conditional on it as an
  unproved hypothesis, as stated in the file.

### `PepsMera.lean` — rank 47 (Mathlib draft, 5 sorries)
- `schmidtRank`, `opSchmidtRank`, `shorCoeffMatrix`, `twoRegisterMul` defs.
- `schmidt_rank_shor` (sorry): Shor state Schmidt rank exactly r = ord_N(a)
  across the top/bottom bipartition. First missing piece: linear-algebra
  framework — rank of the coefficient matrix over ℂ in Mathlib.
- `op_schmidt_rank_two_register_mul` (sorry): two-register multiply M has
  operator Schmidt rank exactly N.
- `linearIndependent_of_eval` (sorry): the M_x are linearly independent
  (M_x|1⟩ = |x⟩).
- `tree_merge_chi_ge` (no-sorry as written): tree/MERA merge needs χ ≥ N.
- `peps_natural_layout_chi` (sorry): natural-layout PEPS χ ≥ 2^{Ω(√n)}.
- `peps_storage_cost` (sorry): storage ~nχ⁴ ~ 2^139 at n=2048.
- Sub-Lemma G and min-over-trees/min-over-layouts bounds are recorded as open
  statements in comments, NOT theorems.
- Source: `~/workspace/factoring/analysis-factoring-peps-mera.md`.
- Caveats: operator Schmidt rank exactly N measured at 15,25,57,123,253,511,
  1011 at m=4..10; proof sketch in the note: M = Σ_x |x⟩⟨x| ⊗ M_x with
  M_x|1⟩ = |x⟩. χ ≥ 2^32 at n=2048. Open Sub-Lemma G: for every t-subset S_T
  with t ≤ log₂r, D_T(S_T) ≥ 2^{ct} for some absolute c>0. Min-over-layouts /
  min-over-trees bounds unproved (measured evidence against escape).

### `LpTransfer.lean` — rank 94 (Mathlib draft, 3 sorries)
- `log2_two_pow_sixty_one` (no-sorry as written): log₂(2^61) = 61 exactly.
- `log2_gap_pow61` (sorry): |log₂(2^61) − log₂(2^61−1)| < 6.3×10⁻¹⁹.
  First missing piece: bound on −log₂(1−2⁻⁶¹) via
  `Real.log_le_sub_one_of_pos` or a series bound.
- `form_norm_needed` (sorry): 1.26×10⁹ < 1/√(6.257×10⁻¹⁹).
- `form_norm_k1024` (sorry): 1.34×10¹⁵⁴ < 2^512.
- Channel verdicts (a)–(e) recorded in a comment block, NOT theorems.
- Source: `~/workspace/factoring/analysis-factoring-lp-transfer.md`.
- Caveats: **the LP paper itself is UNVERIFIED** (four days old, no peer
  review, PR merged 64 seconds after opening, "Lean and LaTeX builds were not
  run for this PR"; its Lean proves only the rational fixed-RAM version, not
  headline real-coefficient Thm 1). Every transfer verdict is conditional on
  that unproven paper. The exhibit pair: 2^61 (smooth) vs 2^61−1 (prime);
  log₂-magnitudes within 6.3×10⁻¹⁹ (recomputed 6.257×10⁻¹⁹); distinguishing
  needs form 1-norm M > 1.26×10⁹; M ~ 2^{k/2} in general (~10^154 at
  k=1024); Thm 4 preserves only forms of 1-norm ≤ 2K with K polynomial.

### `PollardPminus1.lean` — rank 92, fragment (Mathlib draft, 2 sorries)
- `lcmRange` def: lcm(1..B).
- `dvd_lcmRange_iff` (sorry): lcm(1..B) is a multiple of λ′(N) iff p−1 and
  q−1 are both B-powersmooth. First missing piece: prime-factor characterisation
  of `Nat.lcm` over a range in Mathlib.
- `pollard_pminus1_one_sided` (sorry): the Pollard p−1 one-sided statement.
- Source: `~/workspace/factoring/analysis-factoring-new-mechanisms.md` (rank 92).
- Caveats: N=35, M=N−1=34 splits for no base, M=lcm(1..10)=2520 splits it
  (12|2520). AKS coefficient gcds closed by the Lucas support theorem
  (in the same note; not formalized here — outside this file's scope).

## Skipped (c) rows — not formalized, with backlog reasons

- **Rank 46 (Schnorr):** empirical measurements only (SVP-only yield 0 in 52
  lattices; Ducas 0/1000 at (400,47); Dickman yield 2.29e-11 at 60 bits down
  to 3.63e-20 at 100 bits; zero relations in ~550,000 candidates per size
  60–100 bits; end-to-end limit 30 bits). No theorem to formalize.
- **Rank 89 (SSS vectorised):** empirical benchmark comparison (pooled paired
  ratio 0.97 over 16 instances at 150 bits; scaling 0.0450 vs 0.0365
  log₁₀-seconds per bit; ±20% SIQS noise). No theorem to formalize.
- **Rank 90 (theta-lifts):** conjectural material; missing steps M-θ and
  M-THETA open (Siegel–Weil average verified 3,600/3,600; densities 0.2725
  vs 0.2721 vs 0.2718 — measurements, not theorems).
- **Rank 91 (new mechanisms, norm floor):** rests on a single unrefereed
  heuristic source (counting bound αδ ≥ 2−o(1)); SAT decision counts
  3/11/9/55/1005/902/12064 at 8–32 bits are measurements. No proved theorem
  to formalize.
- **Rank 93 (Pomykała–Jurkiewicz):** ECM variant at ECM's exponent under an
  unproven distribution conjecture; Thm 2's probability bound is a tautology;
  joint condition collapses 19/40 → 1/40 between 20 and 30 bits at t=100;
  B-consistent regime never occurs in 80 pairs. No proved theorem to formalize.
- **Rank 111 (oracle variant / DPS):** survey/meta claim — DPS Thm 1.2
  (γ=2.0428…, ρ=4.0428…); §1.5 prices a MultEll query at N^{1/5+o(1)} via
  Harvey + Schoof; only ~1/16 of semiprimes in the proved class by density;
  honest total at 2048 bits 2^410 vs NFS 2^117. A conditional complexity
  accounting, not a formalizable theorem in this cluster.
- **TLS gap hunt (unranked):** checked-negative survey — 28 candidates
  dispositioned against a 39-entry exclusion list; closest live items all
  known (cross-SNI resumption 2014, AES-GCM explicit nonce 2016, DH
  group-validation gap). Sub-facts are RFC 5246 definitions, out of scope
  for this cluster's Lean work. Source:
  `~/workspace/tls12/analysis-tls12-gap-hunt.md`.
- **Rank 111-adjacent / other (c) rows in the backlog for this cluster:**
  none further assigned; see `BACKLOG.md` §1D for the full cluster list.

## What was NOT verified

1. **Nothing was compiled.** No `lean` or `lake build` invocation; no proof
   in this directory is machine-checked. "No-sorry" above means the proof
   text is complete as written, not that it typechecks. Bug-fixing is step 2.
2. **Mathlib availability was assumed, not checked.** A Mathlib fetch is
   running in the background and is assumed NOT to have succeeded. The six
   `import Mathlib` files use Mathlib names/lemmas from memory of the notes
   and general Lean knowledge; lemma names and signatures must be checked
   against the fetched Mathlib in step 2.
3. **No primary external sources were re-read** (Miller 1976, Harvey, DPS,
   Cogentic, the LP paper), per the task. All statements and caveats are taken
   as given from the source notes listed per file above.
4. **Unverified papers carried as hypotheses:** Cogentic Thm 1.1 (rank 87,
   no peer review) and the OpenAI strongly-polynomial LP paper (rank 94,
   four days old, no peer review, builds not run). Their claims enter the
   Lean files only as explicit hypotheses or as recorded-in-comment verdicts,
   never as proved theorems.
5. **Conditional statements:** the M1 mod-ord version (gcd/large-order
   condition proved only for specific N, not every N); the sumset lower bound
   (asymptotic, no certified crossing point); the PEPS/MERA open Sub-Lemma G
   and min-over-trees/layouts bounds (open statements, not theorems); the
   diagonal estimate (H) (open `Prop`, not a theorem).
6. **Numerical values** (Cogentic log/exp figures, LP exhibit gap, phase
   budget, fixed point) are transcribed from the notes, including the notes'
   own recomputations; they were not independently re-derived in this step,
   and the `sorry` drafts that encode them await step-2 numeric proofs.
7. **Scope:** only the (a) and (b) targets from the task were written. The
   (c) rows above were skipped deliberately. No files outside
   `LeanFormalization/Factoring/` were touched; `LeanFormalization.lean`,
   `lakefile.toml`, `lean-toolchain`, `.lake`, and `BACKLOG.md` were not
   modified. No GitHub, Twitter, or (L-rep) work was done.

## Step-2 pointers (for the bug-fixing pass)

- `Miller.lean` is the only file plausibly close to compiling in core Lean;
  check it first (main risk: the `Nat.lcm_dvd` / `Nat.dvd_sub'` / `omega`
  combination in `lambda'_semiprime_not_dvd`, and `decide` performance).
- `M1.lean`: needs real-analysis ceil/sqrt bounds (`deltaC_lower_bound`,
  `deltaC_pos`) and the ≥1/4 pair-counting argument (`approx_bad_pair`).
- `Sumset.lean`: needs the Cauchy/pigeonhole finite-sum argument and
  `IsLittleO` plumbing for the asymptotic statement.
- `Cogentic.lean`: needs `Real.log`/`Real.exp` numeric bounds; verify the
  transcribed constants against the note before proving.
- `PepsMera.lean`: needs the Mathlib linear-algebra rank framework
  (coefficient-matrix rank over ℂ).
- `LpTransfer.lean`: needs `Real.log` series/sub-one bounds and
  `Real.sqrt` numeric inequalities.
- `PollardPminus1.lean`: needs the prime-factor characterisation of
  `Nat.lcm` over a range.
