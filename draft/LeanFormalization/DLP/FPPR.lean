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
  sorry -- TODO (step 2): derive D_ff = 2 from Kosters-Yeo Cor. 4.11; needs the definition of D_ff for this system (first missing lemma) plus the trace-combination computation.

/- Counterexample (step 4): `fppr_dff_eq_two` is FALSE as stated — the
   hypothesis `KostersYeoCor411 S` is an arbitrary predicate, so it
   constrains nothing. Take the predicate constantly `True` and a system
   with first fall degree 3. The true statement needs the (missing)
   definition of D_ff. -/
theorem fppr_dff_eq_two_counterexample :
    ∃ (P : FPPRSystem → Prop) (S : FPPRSystem), P S ∧ S.firstFallDegree ≠ 2 :=
  ⟨fun _ => True, ⟨3, fun _ => 0, fun _ => 0⟩, trivial, by decide⟩

/-- Theorem (rank 32, COMPUTED in the source by full Groebner basis,
    msolve F4, exact): D_reg = 3 at n = 11 and D_reg = 4 at n = 17, 23. -/
theorem fppr_dreg_values (S : FPPRSystem) :
    S.degreeOfRegularity 11 = 3 ∧ S.degreeOfRegularity 17 = 4 ∧
      S.degreeOfRegularity 23 = 4 := by
  sorry -- TODO (step 2): exact Groebner-basis computation (msolve F4 max round degree); needs the Groebner-basis apparatus, no Mathlib hit found.

/- Counterexample (step 4): `fppr_dreg_values` is FALSE as stated — `S`
   is an arbitrary record, so take `degreeOfRegularity ≡ 0`. The true
   statement needs the (missing) definition of D_reg. -/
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
  sorry -- TODO (step 2): Macaulay top-matrix rank computation; needs the Groebner-basis / F2 linear-algebra apparatus.

/- Counterexample (step 4): `fppr_t3_nullity` is FALSE as stated — `S`
   is an arbitrary record, so take `t3Nullity ≡ 0` (then n = 11 gives
   0 = 11). The true statement needs the (missing) Macaulay-matrix
   definition of the nullity. -/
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
