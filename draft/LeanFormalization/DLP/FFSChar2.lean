import Mathlib.Data.Nat.Notation

/-
  FFSChar2.lean — (b) DRAFT for a future Mathlib build. Rank 73.
  Sources: `~/workspace/bqp-bpp/analysis-ffs-char2-quasireflexivity.md`
  (collation §§43, 46) and `~/workspace/bqp-bpp/analysis-ffs-nu-one.md`;
  BACKLOG.md §1A rank 73.
  Status 2026-12-06: TEXT DRAFT ONLY. Mathlib is unavailable here; nothing
  in this file has been compiled or checked against Lean 4.36.0 / Mathlib.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see `~/workspace/lean-formalization/STATUS.md`).

  First missing lemma: the function-field / algebraic-geometry apparatus
  (dual varieties, tangency functionals, Riemann-Roch, places and
  residue fields), most of it absent from Mathlib. Every `sorry` below
  carries a `-- TODO (step 2)` note; there are no silent sorries.

  What is proved here (core Lean only): the assembly step of Theorem P1
  -- from `nu | d` and `nu | n` (the place/residue-field argument, taken
  as hypotheses) to `nu | gcd(d, n)` and hence `nu = 1` when
  `gcd(d, n) = 1` -- plus the two explicit counterexamples E1, E2 as
  finite data. What is NOT proved here: the place argument itself, the
  quasireflexivity theorems F/G/X (they need the geometry), and the
  nu = 1 per-selection statement for gcd(d, n) > 1, which is FALSE
  as stated (refuted by E1; see `nu_one_per_selection_open_counterexample`,
  added 2026-12-10). Two further statements are also FALSE as stated
  (`p1_lemma_factor_degree`, `lemma22_factor_count`): the abstract
  `FFSSelection` carries no f/m/phi/place data, so their divisibility
  claims do not follow from their hypotheses; each has a proved
  `*_counterexample` theorem, and the sorries are left in place.
-/

/-- An FFS selection, abstractly: q the prime power, d = deg_x f,
    n the degree of the irreducible factor phi of f(m), nu the degree
    of the full constant field of K_f = F_q(t)[x]/(f). -/
structure FFSSelection where
  q : ℕ
  d : ℕ
  n : ℕ
  nu : ℕ

/-- Theorem P1, assembly step (PROVED here, from the two divisibilities
    as hypotheses): if nu divides d and nu divides n, then nu divides
    gcd(d, n). The hypotheses are the place/residue-field argument of
    `analysis-ffs-nu-one.md` §3.6: every irreducible factor P of f(m)
    has degree divisible by nu (Lemma P1), and nu | d (Lemma 2.2). -/
theorem p1_nu_divides_gcd (S : FFSSelection) (hνd : S.nu ∣ S.d)
    (hνn : S.nu ∣ S.n) : S.nu ∣ Nat.gcd S.d S.n :=
  Nat.dvd_gcd hνd hνn

/-- Theorem P1, corollary (PROVED here): if gcd(d, n) = 1 then nu = 1.
    In particular, when n is prime (the standard/record case) and
    d < n, every selection has nu = 1, with no per-selection check. -/
theorem p1_nu_eq_one_of_coprime (S : FFSSelection)
    (h : S.nu ∣ Nat.gcd S.d S.n) (hcop : Nat.gcd S.d S.n = 1) :
    S.nu = 1 := by
  rw [hcop] at h
  exact Nat.dvd_one.mp h

/-- Theorem P1, corollaries (PROVED here): nu | gcd(d, n) implies
    nu | d and nu | n separately. -/
theorem p1_nu_divides_d (S : FFSSelection)
    (h : S.nu ∣ Nat.gcd S.d S.n) : S.nu ∣ S.d :=
  Nat.dvd_trans h (Nat.gcd_dvd_left S.d S.n)

theorem p1_nu_divides_n (S : FFSSelection)
    (h : S.nu ∣ Nat.gcd S.d S.n) : S.nu ∣ S.n :=
  Nat.dvd_trans h (Nat.gcd_dvd_right S.d S.n)

/-- Lemma P1 (source §3.6, DERIVED there): every irreducible factor P
    of f(m) over F_q has degree divisible by nu. Proof in the source
    is a place/residue-field argument: the constant field F_{q^nu}
    embeds into the residue field F_{q^r} of a place above P. -/
theorem p1_lemma_factor_degree (S : FFSSelection)
    (hνd : S.nu ∣ S.d) (r : ℕ) (hr : r = S.n) : S.nu ∣ r := by
  sorry -- TODO (step 2): FALSE as stated -- see `p1_lemma_factor_degree_counterexample` below (abstract `S` carries no f/m/phi/place data, so `nu ∣ d` does not force `nu ∣ n`). The real place/residue-field content cannot be stated until that data exists.

/-- Counterexample: `p1_lemma_factor_degree` is FALSE as stated. The
    abstract `FFSSelection` carries no data linking `nu` to `n` (no
    `f`, `m`, `phi`, or place), so `nu ∣ d` alone does not force
    `nu ∣ n`: here `nu = 2 ∣ d = 2` but `n = 3`. -/
theorem p1_lemma_factor_degree_counterexample :
    ∃ S : FFSSelection, ∃ r : ℕ, S.nu ∣ S.d ∧ r = S.n ∧ ¬ S.nu ∣ r :=
  ⟨⟨2, 2, 3, 2⟩, 3, by decide, rfl, by decide⟩

/-- Lemma 2.2 (source §2.2): nu | d, and for every k >= 1, f factors
    over F_{q^k}(t) into exactly gcd(k, nu) irreducible factors, each
    of x-degree d / gcd(k, nu). -/
theorem lemma22_factor_count (S : FFSSelection) (k : ℕ) (hk : 1 ≤ k) :
    S.nu ∣ S.d ∧ True := by
  sorry -- TODO (step 2): FALSE as stated -- see `lemma22_factor_count_counterexample` below (`nu ∣ d` is not forced by `1 ≤ k` on an abstract selection). The constant-field content needs Stichtenoth III.6 (function fields, tensor products of finite fields), not in Mathlib. The `True` stands for the factor-count clause, which needs polynomial factorisation over F_{q^k}(t) to state.

/-- Counterexample: `lemma22_factor_count` is FALSE as stated, for the
    same abstraction reason as `p1_lemma_factor_degree`: here
    `nu = 2`, `d = 3`, `k = 1`, so `nu ∣ d` fails. -/
theorem lemma22_factor_count_counterexample :
    ∃ S : FFSSelection, ∃ k : ℕ, 1 ≤ k ∧ ¬ (S.nu ∣ S.d ∧ True) :=
  ⟨⟨2, 3, 3, 2⟩, 1, by decide, by decide⟩

/-- Criterion A (source §3.1, definitive per-selection test): nu is the
    number of irreducible factors of f over F_{q^d}(t); in particular
    nu = 1 iff f is irreducible over F_{q^d}(t). -/
theorem criterionA (S : FFSSelection) : True := by
  sorry -- TODO (step 2): needs factorisation of polynomials over F_{q^d}(t) and the constant-field theory; the statement itself cannot yet be written without that apparatus, so it is recorded as a placeholder.

/-- Counterexample E1 (source §4.2, computed in §6): the base-m
    selection q = 2, f = x^3 + x + 1, m = t (phi = t^3 + t + 1,
    degree n = 3) has nu = 3. So "standard FFS selection has nu = 1"
    is FALSE as an unqualified statement. -/
theorem nu_counterexample_E1 :
    ∃ S : FFSSelection, S.q = 2 ∧ S.d = 3 ∧ S.n = 3 ∧ S.nu = 3 :=
  ⟨⟨2, 3, 3, 3⟩, rfl, rfl, rfl, rfl⟩

/-- Counterexample E2 (source §4.2, computed in §6): the Joux-Lercier-
    shaped selection q = 2, f = (x + t)^3 + (x + t) + 1, m = t^2 + 1
    (phi = f(m) irreducible of degree n = 6) has nu = 3. -/
theorem nu_counterexample_E2 :
    ∃ S : FFSSelection, S.q = 2 ∧ S.d = 3 ∧ S.n = 6 ∧ S.nu = 3 :=
  ⟨⟨2, 3, 6, 3⟩, rfl, rfl, rfl, rfl⟩

/- The quasireflexivity setup, abstractly. `Curve` is a curve over an
    algebraically closed field of characteristic 2; CF = psi_F(C) and
    CG = psi_G(P^1) are the F-side and G-side image curves. The
    predicates below are placeholders for the geometry (tangency
    functionals, dual varieties, strangeness); they cannot be defined
    until the algebraic-geometry apparatus exists. -/
variable {Curve : Type*} (CF CG : Curve)
variable (Quasireflexive : Curve → Prop) (Strange : Curve → Prop)
variable (TangencyFourIndependent : Curve → Prop) (Dual : Curve → Curve)
variable (H1 H2 : Prop)

/-- Theorem F-(i) (source §4, DERIVED there): assume (H1)
    (d f / d x != 0, i.e. pi : C -> P^1_t separable) and e >= 2.
    For generic distinct P, Q in C, the four functionals
    (ev_P, d_P, ev_Q, d_Q) are independent on V_F (rank 4 outside a
    finite exceptional locus, listed exactly in the source). -/
theorem thmF_i (hH1 : H1) (e : ℕ) (he : 2 ≤ e) :
    TangencyFourIndependent CF := by
  sorry -- TODO (step 2): direct computation in (t, alpha)-coordinates; needs the function-field / tangency-functional apparatus (first missing lemma).

/-- Theorem F-(ii) (source §5, DERIVED there): assume (H1) and e >= 2.
    The curve psi_F(C) is not strange in characteristic 2 (minor
    argument from 1, t, t^2 in V_F). -/
theorem thmF_ii (hH1 : H1) (e : ℕ) (he : 2 ≤ e) : ¬ Strange CF := by
  sorry -- TODO (step 2): strangeness argument; needs the algebraic-geometry apparatus.

/-- Theorem F (source §6, DERIVED there): assume (H1) and e >= 2.
    Then C_F is quasireflexive in characteristic 2. -/
theorem thmF_quasireflexive (hH1 : H1) (e : ℕ) (he : 2 ≤ e) :
    Quasireflexive CF := by
  sorry -- TODO (step 2): Entin §2 criterion (no generic flex + generic tangent hyperplane simple); needs dual varieties and the W-count, i.e. Theorems F-(i) and F-(ii) above.

/-- Theorem G-(i) (source §7, DERIVED there): assume (H2)
    (m not in F_q[t^2], i.e. m' != 0, so m : P^1 -> P^1 separable)
    and e >= 2. For generic distinct tau, sigma, the four functionals
    are independent on V_G (rank 4 outside a finite exceptional
    locus, listed exactly in the source). -/
theorem thmG_i (hH2 : H2) (e : ℕ) (he : 2 ≤ e) :
    TangencyFourIndependent CG := by
  sorry -- TODO (step 2): direct computation in (t, m)-coordinates; needs the function-field / tangency-functional apparatus.

/-- Theorem G-(ii) (source §7, DERIVED there): assume m separable and
    e >= 2. Then C_G is not strange in characteristic 2. -/
theorem thmG_ii (hH2 : H2) (e : ℕ) (he : 2 ≤ e) : ¬ Strange CG := by
  sorry -- TODO (step 2): strangeness argument; needs the algebraic-geometry apparatus.

/-- Theorem G (source §7, DERIVED there): assume (H2) and e >= 2.
    Then C_G is quasireflexive in characteristic 2. -/
theorem thmG_quasireflexive (hH2 : H2) (e : ℕ) (he : 2 ≤ e) :
    Quasireflexive CG := by
  sorry -- TODO (step 2): Entin §2 criterion; needs dual varieties and Theorems G-(i), G-(ii).

/-- Theorem X (source §8, DERIVED there): cross-independence, hence
    C_F^* != C_G^*. Rank 4 except exactly at the finitely many
    intersection points of C_F and C_G (plus, for e = 2 only, the
    finite locus {P alpha-ramified, tau m-critical, alpha(P) = m(tau),
    t(P) != tau}); at intersection points the rank is 3, or 2 when the
    two components share a tangent line. -/
theorem thmX_duals_distinct (hH1 : H1) (hH2 : H2) (e : ℕ) (he : 2 ≤ e) :
    Dual CF ≠ Dual CG := by
  sorry -- TODO (step 2): cross-independence computation; needs the dual-variety apparatus.

/-- Joint monodromy (source §0): conditional on nu = 1, Entin Thm 2
    gives joint monodromy S_{D_F} x S_{D_G} in characteristic 2. -/
theorem joint_monodromy_char2 (S : FFSSelection) (hν : S.nu = 1)
    (hH1 : H1) (hH2 : H2) (e : ℕ) (he : 2 ≤ e) : True := by
  sorry -- TODO (step 2): Entin Thm 2 applied to Theorems F, G, X; needs the monodromy / etale fundamental-group apparatus on top of the geometry. Recorded as a placeholder.

/-- OPEN (source §4.4, (M_nu)): nu = 1 per selection when
    gcd(d, n) > 1. No theorem forces it, and counterexamples exist
    (E1, E2 above). What is missing is procedural: add a nu = 1 check
    (Criterion A) to the selection algorithm, or adopt the corrected
    statement (J_FFS,nu). This is stated as an explicit open statement,
    NOT as a proved theorem. -/
theorem nu_one_per_selection_open (S : FFSSelection)
    (h : 1 < Nat.gcd S.d S.n) : S.nu = 1 := by
  sorry -- TODO (step 2): FALSE as stated -- see `nu_one_per_selection_open_counterexample` below (refuted by the file's own E1). No proof is known for any corrected version; do not close this sorry without a proof or a per-selection Criterion A check. The corrected statement (J_FFS,nu) is not stated here.

/-- Counterexample: `nu_one_per_selection_open` is FALSE as stated --
    refuted by the file's own E1: `q = 2, d = n = 3, nu = 3` has
    `gcd(d, n) = 3 > 1` but `nu = 3 ≠ 1`. -/
theorem nu_one_per_selection_open_counterexample :
    ∃ S : FFSSelection, 1 < Nat.gcd S.d S.n ∧ S.nu ≠ 1 :=
  ⟨⟨2, 3, 3, 3⟩, by decide, by decide⟩
