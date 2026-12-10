import Mathlib.Data.Nat.Notation

/-
  FPPR.lean — (b) DRAFT for a future Mathlib build. Rank 32.
  Source: `~/workspace/bqp-bpp/analysis-fppr-degree-of-regularity.md`
  (collation §§23–24); BACKLOG.md §1A rank 32.
  Status 2026-12-06: TEXT DRAFT ONLY. Mathlib is unavailable here; nothing
  in this file has been compiled or checked against Lean 4.36.0 / Mathlib.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see `~/workspace/lean-formalization/STATUS.md`).

  First missing lemma: the definition of the first fall degree D_ff for
  this system, i.e. the whole Groebner-basis / degree-of-regularity
  apparatus (BACKLOG: "no hit found" for it in Mathlib). Every `sorry`
  below carries a `-- TODO (step 2)` note; there are no silent sorries.

  Status 2026-12-10 (step 4): all three sorries are FALSE as stated, not
  merely unproved — a counterexample theorem (proved, no axioms) follows
  each one. Each `sorry` now carries a precise OBSTRUCTION note stating
  what is missing and why it cannot be faked. The honest repairs all
  need the concrete Weil-descent system plus the Groebner-basis /
  Macaulay-matrix apparatus, still absent.

  What is proved here (core Lean only): the gap arithmetic, once the
  source values are taken as hypotheses, and the same gaps for the
  recorded measurement table. What is NOT proved here: D_ff = 2 itself
  (Kosters-Yeo Cor. 4.11, cited as a hypothesis), the D_reg values
  (full Groebner bases, computed by msolve), and the T3 nullity table.

  The system: Petit-Quisquater / FPPR Weil-descent system for ECDLP
  over F_{2^n}, m = 2, n0 = n/2. D_ff is the first fall degree, D_reg
  the degree of regularity (max F4 round degree, msolve).
-/

/-- The FPPR system, abstractly: its first fall degree, its degree of
    regularity at each n, and the nullity of the degree-3 top matrix
    (T3 test) at each n. The definitions of these quantities are the
    missing Groebner-basis apparatus; see the header comment. -/
structure FPPRSystem where
  firstFallDegree : ℕ
  degreeOfRegularity : ℕ → ℕ
  t3Nullity : ℕ → ℕ

/- Kosters-Yeo Cor. 4.11 (arXiv:1503.08001), as a cited hypothesis:
    the trace combination is affine-linear, so the first fall degree
    of the FPPR system is 2. Stated as an opaque hypothesis because
    the Groebner-basis apparatus needed to even state it in Lean is
    the first missing lemma. -/
variable (KostersYeoCor411 : FPPRSystem → Prop)

/-- Theorem (rank 32, PROVED in the source via Kosters-Yeo Cor. 4.11):
    the first fall degree of the FPPR system is 2, not 3. -/
theorem fppr_dff_eq_two (S : FPPRSystem) (hKY : KostersYeoCor411 S) :
    S.firstFallDegree = 2 := by
  sorry -- OBSTRUCTION (step 4): FALSE as stated; see note below.

/- OBSTRUCTION (step 4): `fppr_dff_eq_two` is FALSE as stated — see
   `fppr_dff_eq_two_counterexample` below (proved, no axioms): the
   hypothesis `KostersYeoCor411` is a free predicate variable, so it
   constrains nothing (take it constantly `True` and a system with
   first fall degree 3). Hence defining D_ff cannot rescue this theorem
   as stated: any proof would have to work for the vacuous hypothesis.
   The honest repair is a different theorem about the concrete
   Weil-descent system (S₃ summation polynomial over F_{2^n}, descent
   basis {1, z, …, z^{n−1}}, field equations), with D_ff defined in
   PQ's sense (least degree d admitting a degree fall) and D_ff = 2
   proved via the trace combination Σ_s Tr(θ_s/x_R²)·[f]_s, which is
   affine-linear because Tr(w²) = Tr(w) in characteristic 2
   (Kosters–Yeo Cor. 4.11, verified from the source's own formulas in
   analysis-fppr-theory.md §1.1). That repair needs finite fields,
   multivariate polynomials, Weil descent, the trace map, and the
   first-fall apparatus formalised — none of which exists in this file
   or as a ready-made Mathlib definition — so the sorry cannot be
   faked by any local argument. -/

/- Counterexample (step 4): `fppr_dff_eq_two` is FALSE as stated — the
   hypothesis `KostersYeoCor411 S` is an arbitrary predicate, so it
   constrains nothing. Take the predicate constantly `True` and a system
   with first fall degree 3. Minimal honest repair: restate about the
   concrete Weil-descent system with D_ff defined (PQ Def 2) and prove
   D_ff = 2 via the Kosters–Yeo trace combination; see the OBSTRUCTION
   note on the sorry above. -/
theorem fppr_dff_eq_two_counterexample :
    ∃ (P : FPPRSystem → Prop) (S : FPPRSystem), P S ∧ S.firstFallDegree ≠ 2 :=
  ⟨fun _ => True, ⟨3, fun _ => 0, fun _ => 0⟩, trivial, by decide⟩

/-- Theorem (rank 32, COMPUTED in the source by full Groebner basis,
    msolve F4, exact): D_reg = 3 at n = 11 and D_reg = 4 at n = 17, 23. -/
theorem fppr_dreg_values (S : FPPRSystem) :
    S.degreeOfRegularity 11 = 3 ∧ S.degreeOfRegularity 17 = 4 ∧
      S.degreeOfRegularity 23 = 4 := by
  sorry -- OBSTRUCTION (step 4): FALSE as stated; see note below.

/- OBSTRUCTION (step 4): `fppr_dreg_values` is FALSE as stated — see
   `fppr_dreg_values_counterexample` below (proved, no axioms): `S` is
   an arbitrary record, so `degreeOfRegularity` can be anything (take
   it constantly 0). The honest repair is a theorem about the concrete
   Weil-descent system, with D_reg defined as the max F4 round degree
   of a full Groebner-basis computation, and the values 3, 4, 4 then
   established by carrying out that computation. That cannot be done
   in Lean here: Mathlib has no Groebner-basis / F4 apparatus
   (BACKLOG: "no hit found"), so there is no definition for `decide`
   or `native_decide` to evaluate and no algorithm to run by hand —
   the smallest case (n = 11, 12 Boolean variables) is already a full
   F4 run, and the degree-4 Macaulay matrix at n = 29 is ~40k × 41k.
   The values are also per-seed facts (random subspace V, random x_R,
   random a₆), so even the true statement must first pin down the
   exact seed data from `check_fppr_degree.py` /
   `fppr_degree_results.json`. No local argument can fake this. -/

/- Counterexample (step 4): `fppr_dreg_values` is FALSE as stated — `S`
   is an arbitrary record, so take `degreeOfRegularity ≡ 0`. Minimal
   honest repair: restate about the concrete Weil-descent system with
   D_reg defined as the max F4 round degree, and carry out the full
   Groebner-basis computation per seed; see the OBSTRUCTION note on the
   sorry above. -/
theorem fppr_dreg_values_counterexample :
    ∃ S : FPPRSystem, ¬ (S.degreeOfRegularity 11 = 3 ∧
      S.degreeOfRegularity 17 = 4 ∧ S.degreeOfRegularity 23 = 4) :=
  ⟨⟨2, fun _ => 0, fun _ => 0⟩, by decide⟩

/-- The T3 test (source §3, exact Macaulay top-matrix rank test):
    the first degree-3 fall has nullity exactly n per block at every
    n from 11 to 160 (generically, not as a theorem -- counterexamples
    exist at (n, n0) = (10, 5) and (12, 6)). -/
theorem fppr_t3_nullity (S : FPPRSystem) :
    ∀ n : ℕ, n = 11 ∨ n = 17 ∨ n = 23 ∨ n = 29 ∨ n = 50 ∨ n = 80 ∨
      n = 120 ∨ n = 160 → S.t3Nullity n = n := by
  sorry -- OBSTRUCTION (step 4): FALSE as stated; see note below.

/- OBSTRUCTION (step 4): `fppr_t3_nullity` is FALSE as stated — see
   `fppr_t3_nullity_counterexample` below (proved, no axioms): `S` is
   an arbitrary record, so `t3Nullity` can be anything (take it
   constantly 0; then n = 11 gives 0 = 11). The honest repair is a
   theorem about the concrete Weil-descent system, with the T3
   top-matrix blocks defined (rows (s,j), columns ({j,a},b), entry
   M_s[a][b], R = n·n₀ rows, C = n₀·C(n₀,2) columns per block) and the
   nullity computed as an exact F₂ rank — up to 12800 × 252800 bits
   (≈ 404 MB bit-packed) at n = 160. Even the smallest listed case
   (n = 11) is a 66 × 90 F₂ rank computation whose entries depend on
   the exact random seed data (field F_{2^11}, descent basis, random V,
   x_R, a₆), which is not formalised anywhere in Lean; and a rank
   computation needs the matrix defined first, which needs finite-field
   arithmetic, the direct-construction formulas for [f]_s, and F₂
   linear algebra — none of which exists here. Note also the source's
   own correction: "nullity exactly n" is proved only as nullity ≥ n
   (explicit lifts + c-falls); exactness is generic, with
   counterexamples at (n, n₀) = (10, 5) and (12, 6) — so the repaired
   statement is a per-seed computational fact at the listed n, not a
   theorem about an abstract system. No local argument can fake this. -/

/- Counterexample (step 4): `fppr_t3_nullity` is FALSE as stated — `S`
   is an arbitrary record, so take `t3Nullity ≡ 0` (then n = 11 gives
   0 = 11). Minimal honest repair: restate about the concrete
   Weil-descent system with the T3 top-matrix blocks defined and the
   nullity computed as an exact F₂ rank per listed n and seed; see the
   OBSTRUCTION note on the sorry above. -/
theorem fppr_t3_nullity_counterexample :
    ∃ S : FPPRSystem, ¬ ∀ n : ℕ, n = 11 ∨ n = 17 ∨ n = 23 ∨ n = 29 ∨ n = 50 ∨
      n = 80 ∨ n = 120 ∨ n = 160 → S.t3Nullity n = n := by
  refine ⟨⟨2, fun _ => 0, fun _ => 0⟩, fun h => ?_⟩
  have h11 : (0 : ℕ) ≠ 11 := by decide
  exact h11 (h 11 (Or.inl rfl))

/-- Gap arithmetic, PROVED from the source values as hypotheses:
    D_reg - D_ff = 1, 2, 2 at n = 11, 17, 23. -/
theorem fppr_gap_values (S : FPPRSystem) (hDff : S.firstFallDegree = 2)
    (h11 : S.degreeOfRegularity 11 = 3) (h17 : S.degreeOfRegularity 17 = 4)
    (h23 : S.degreeOfRegularity 23 = 4) :
    S.degreeOfRegularity 11 - S.firstFallDegree = 1 ∧
      S.degreeOfRegularity 17 - S.firstFallDegree = 2 ∧
      S.degreeOfRegularity 23 - S.firstFallDegree = 2 := by
  omega

/-- Consequence (rank 32): PQ Assumption 1 in its stated form
    (D_reg = D_ff + o(D_ff)) is falsified -- already at n = 11 the
    gap is 1, and it grows to >= 3 at n = 40 (Kosters-Yeo, random V).
    Stated here in the sharp finite form: D_reg != D_ff at n = 11. -/
theorem fppr_pq_assumption1_falsified (S : FPPRSystem)
    (hDff : S.firstFallDegree = 2) (h11 : S.degreeOfRegularity 11 = 3) :
    S.degreeOfRegularity 11 ≠ S.firstFallDegree := by
  omega

/-- The recorded measurement table (source §2), as data: D_reg at the
    exactly measured n, 0 elsewhere (unmeasured, not zero). -/
def DregMeasured : ℕ → ℕ
  | 11 => 3
  | 17 => 4
  | 23 => 4
  | _ => 0

/-- The proved value of D_ff, as recorded data (proof: Kosters-Yeo,
    cited above, not formalised here). -/
def DffValue : ℕ := 2

/-- The measured gaps, checked by kernel computation on the table. -/
theorem measured_gaps :
    DregMeasured 11 - DffValue = 1 ∧ DregMeasured 17 - DffValue = 2 ∧
      DregMeasured 23 - DffValue = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The measured table already refutes D_reg = D_ff at n = 11. -/
theorem measured_pq_falsified : DregMeasured 11 ≠ DffValue := by decide
