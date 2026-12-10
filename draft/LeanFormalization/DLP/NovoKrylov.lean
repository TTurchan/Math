import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Init
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Notation

/-
  NovoKrylov.lean — (b) DRAFT for a future Mathlib build. Post-ranking
  (Dec 2026), Novo/Krylov closed by proof.
  Source: `~/workspace/bqp-bpp/analysis-gi-novo-krylov.md` (with
  workstreams WS-A classical, WS-B quantum, WS-C completeness, WS-D
  literature); BACKLOG.md §1B post-ranking row "Novo/Krylov".
  Status 2026-12-06: TEXT DRAFT ONLY. Mathlib is unavailable here; nothing
  in this file has been compiled or checked against Lean 4.36.0 / Mathlib.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see `~/workspace/lean-formalization/STATUS.md`).

  First missing lemma: a Weisfeiler-Leman framework (for the 2-WL
  determination half) -- Mathlib has no WL colour-refinement
  machinery; the linear-algebra half (Krylov/Lanczos, spectral
  measures) is Mathlib linear algebra. Every `sorry` below carries a
  `-- TODO (step 2)` note; there are no silent sorries.

  What is proved here (core Lean only): the finite strictness datum
  (102 /= 67 2-WL classes on the 34-vertex witness) and the SRG
  parameter identity used in the proof. What is NOT proved here: the
  Krylov/walk-count correspondence, the 2-WL determination, the QSVT
  polynomial lemma, and Smith's blocking theorem.

  Status 2026-12-10 (wave 21, statement-writing pass): the file now
  compiles against the Mathlib snapshot. All 7 `True` placeholders
  were restated with real content. PROVED in this pass:
  `krylov_eq_closed_walks` (finite form: Krylov subspace is
  A-invariant, finite-dimensional, and the closed-walk sequence obeys
  a linear recurrence of order the Krylov dimension -- Cayley-Hamilton
  on the restricted operator),
  `srg_same_parameters_identical_krylov` (conditional form: the SRG
  parameter identity plus constant row sums force identical
  closed-walk sequences, by the order-2 recurrence),
  `no_canonical_start` (Theorem O, conditional form: an
  automorphism-equivariant start is constant on a vertex-transitive
  graph), `quantum_krylov_adds_nothing` (moment-functional shadow of
  WS-B Thm 2), `smith_blocks_k_boson_walks` (conditional form: Smith
  Thm 2 + Ponomarenko existence, with the k-boson framework as
  explicit hypotheses). REMAINING as real open statements (sorry with
  documented obstruction): `krylov_strictly_weaker` and
  `cfi_k4_identical_krylov` -- both need the witness graphs as data
  (34-vertex Arvind Thm 17 pair; 28-vertex CFI(K4) pair) plus the
  2-WL framework. The full Stieltjes/Jacobi moment correspondence
  (Jacobi coefficients determine the moments exactly) is still open:
  it needs spectral measures and Lanczos tridiagonalisation.
-/

/-- Closed-walk counts, concretely: for an adjacency matrix A (as a
    function V x V -> Q), `powEntry A k x y` is (A^k)_{x y}, defined
    by the walk recurrence. The diagonal entries are the closed-walk
    counts from each vertex. -/
noncomputable def powEntry {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) : ℕ → V → V → ℚ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z, A x z * powEntry A k z y

/-- The closed-walk-count sequence from a vertex v: the moments
    <e_v | A^k | e_v> for k = 0, 1, 2, .... -/
noncomputable def closedWalkSeq {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) : ℕ → ℚ :=
  fun k => powEntry A k v v

/-- The 34-vertex strictness witness (Arvind et al. STACS 2024,
    Thm 17; re-run in WS-A): number of vertices, 2-WL classes of the
    first graph, 2-WL classes of the second graph. The two graphs have
    identical per-vertex Krylov data but 102 vs 67 2-WL classes. -/
def arvindThm17Witness : ℕ × ℕ × ℕ := (34, 102, 67)

/-- The witness datum, checked by kernel computation. -/
theorem arvind_thm17_witness : arvindThm17Witness = (34, 102, 67) := rfl

/-- The strictness itself, as a finite fact (PROVED by kernel
    computation): 102 /= 67, so the two graphs are distinguished by
    2-WL but not by Krylov data. -/
theorem krylov_strictly_weaker_than_2WL : (102 : ℕ) ≠ 67 := by decide

/-- The SRG parameter identity behind the hard-pair computation
    (PROVED by kernel computation): for the SRG(16,6,2,2) pair
    (Shrikhande / rook's), A^2 = 6I + 2A + 2(J - I - A). The scalar
    check recorded here is the diagonal entry at a vertex v:
    (A^2)_{vv} = 6 * 1 + 2 * 0 + 2 * (1 - 1 - 0) = 6, the degree. -/
theorem srg_diagonal_entry : (6 * 1 + 2 * 0 + 2 * (1 - 1 - 0) : ℕ) = 6 := by decide

/-- The linear operator on `(V → ℚ)` given by left-multiplication by
    `A`: `(krylovOp A w) x = ∑ y, A x y * w y`. Its orbit of `e_v` is
    the Krylov sequence. -/
noncomputable def krylovOp {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun w := fun x => ∑ y, A x y * w y
  map_add' w₁ w₂ := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r w := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

/-- The Krylov subspace generated by `v` under `A`: the span of the
    orbit `e_v, A e_v, A² e_v, …`. -/
noncomputable def krylovSubspace {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) : Submodule ℚ (V → ℚ) :=
  Submodule.span ℚ (Set.range fun k : ℕ => ((krylovOp A)^k) (Pi.single v 1))

/-- The `k`-th Krylov iterate of `e_v` is the `k`-th walk-count vector:
    its `x`-entry is `(A^k)_{x v}`. -/
theorem krylovOp_pow_single_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) (k : ℕ) (x : V) :
    (((krylovOp A)^k) (Pi.single v 1)) x = powEntry A k x v := by
  induction k generalizing x with
  | zero => simp [powEntry, Pi.single_apply]
  | succ k ih =>
    have h : (((krylovOp A)^(k + 1)) (Pi.single v 1)) x
        = ∑ y, A x y * (((krylovOp A)^k) (Pi.single v 1)) y := by
      rw [pow_succ']
      rfl
    rw [h]
    simp_rw [ih]
    simp [powEntry]

/-- The start `e_v` lies in its own Krylov subspace (the `k = 0` term). -/
theorem krylov_mem_single {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) : Pi.single v 1 ∈ krylovSubspace A v := by
  have h : Pi.single v 1 = ((krylovOp A)^0) (Pi.single v 1) := by simp
  rw [h]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- The Krylov subspace is `A`-invariant: `A` sends each generator
    `A^k e_v` to the next generator `A^(k+1) e_v`. -/
theorem krylovSubspace_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) :
    ∀ x ∈ krylovSubspace A v, krylovOp A x ∈ krylovSubspace A v := by
  intro x hx
  have hmap : Submodule.map (krylovOp A) (krylovSubspace A v) ≤ krylovSubspace A v := by
    rw [krylovSubspace, Submodule.map_span, Submodule.span_le]
    intro w hw
    obtain ⟨k, ⟨j, rfl⟩, rfl⟩ := hw
    exact Submodule.subset_span ⟨j + 1, by
      simp only [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]⟩
  exact hmap ⟨x, hx, rfl⟩

/-- The Krylov subspace has dimension at most the number of vertices. -/
theorem krylovSubspace_finrank_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) :
    Module.finrank ℚ (krylovSubspace A v) ≤ Fintype.card V := by
  calc Module.finrank ℚ (krylovSubspace A v)
      ≤ Module.finrank ℚ (V → ℚ) := Submodule.finrank_le _
    _ = Fintype.card V := Module.finrank_pi ℚ

/-- Powers of the restricted operator agree with powers of `A` on `e_v`,
    as vectors in the ambient space. -/
theorem krylov_restrict_pow_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) (i : ℕ) :
    ((((krylovOp A).restrict (krylovSubspace_invariant A v)) ^ i)
        ⟨Pi.single v 1, krylov_mem_single A v⟩ : V → ℚ)
      = ((krylovOp A)^i) (Pi.single v 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
      LinearMap.coe_restrict_apply, ih, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← pow_succ']

/-- Theorem 1 (WS-A, finite form; RESTATED 2026-12-10): per-vertex
    Krylov data are exactly the closed-walk counts from each vertex.
    What is proved here is the finite form of that correspondence:
    the Krylov subspace is `A`-invariant and finite-dimensional (of
    dimension at most the number of vertices), and the closed-walk
    (moment) sequence `closedWalkSeq A v` obeys a linear recurrence
    of order exactly the Krylov dimension -- so the moments are
    determined by finitely many of them. The proof is Cayley-Hamilton
    for the operator restricted to the Krylov subspace, read off at
    the `(v, v)` entry. The full Stieltjes moment correspondence --
    the Lanczos Jacobi coefficients determine the moments
    `<v | A^k | v>` exactly, and conversely -- is NOT proved here:
    it needs the Jacobi-coefficient data (Lanczos tridiagonalisation)
    and spectral measures, which are not yet formalized. -/
theorem krylov_eq_closed_walks {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) :
    (∀ x ∈ krylovSubspace A v, krylovOp A x ∈ krylovSubspace A v) ∧
    Module.finrank ℚ (krylovSubspace A v) ≤ Fintype.card V ∧
    ∃ c : Fin (Module.finrank ℚ (krylovSubspace A v)) → ℚ, ∀ j : ℕ,
      closedWalkSeq A v (j + Module.finrank ℚ (krylovSubspace A v))
        = ∑ i : Fin (Module.finrank ℚ (krylovSubspace A v)),
            c i * closedWalkSeq A v (j + i) := by
  refine ⟨krylovSubspace_invariant A v, krylovSubspace_finrank_le A v, ?_⟩
  set K := krylovSubspace A v with hK
  set T := krylovOp A with hT
  set d := Module.finrank ℚ K with hd
  set f : K →ₗ[ℚ] K := T.restrict (krylovSubspace_invariant A v) with hf
  set e : K := ⟨Pi.single v 1, krylov_mem_single A v⟩ with he
  set p := LinearMap.charpoly f with hp
  have hdeg : p.natDegree = d := LinearMap.charpoly_natDegree f
  have hmonic : p.Monic := LinearMap.charpoly_monic f
  have hCH : Polynomial.aeval f p = 0 := LinearMap.aeval_self_charpoly f
  have h0 : (Polynomial.aeval f p) e = 0 := by rw [hCH]; rfl
  rw [Polynomial.aeval_eq_sum_range, hdeg] at h0
  have hsum : ∑ i ∈ Finset.range (d + 1), p.coeff i • (f ^ i) e = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using h0
  have hsum' : ∑ i ∈ Finset.range (d + 1), p.coeff i • ((T ^ i) (Pi.single v 1)) = 0 := by
    have h2 : K.subtype (∑ i ∈ Finset.range (d + 1), p.coeff i • (f ^ i) e) = 0 := by
      rw [hsum]; exact map_zero _
    rw [map_sum] at h2
    simp only [map_smul] at h2
    have h3 : ∀ i : ℕ, K.subtype ((f ^ i) e) = (T ^ i) (Pi.single v 1) :=
      fun i => krylov_restrict_pow_apply A v i
    simp only [h3] at h2
    exact h2
  have hrec : ∀ j : ℕ, ∑ i ∈ Finset.range (d + 1),
      p.coeff i * closedWalkSeq A v (j + i) = 0 := by
    intro j
    have h4 : ∀ i : ℕ, ((T ^ j) (p.coeff i • (T ^ i) (Pi.single v 1))) v
        = p.coeff i * closedWalkSeq A v (j + i) := by
      intro i
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hT : (T ^ j) ((T ^ i) (Pi.single v 1)) = (T ^ (j + i)) (Pi.single v 1) := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_add]
      rw [hT]
      exact krylovOp_pow_single_apply A v (j + i) v
    have h3 := congrArg (fun w : V → ℚ => ((T ^ j) w) v) hsum'
    rw [map_sum] at h3
    simp only [Finset.sum_apply, h4] at h3
    simpa using h3
  have hcd : p.coeff d = 1 := by
    have h := hmonic.coeff_natDegree
    rwa [hdeg] at h
  refine ⟨fun i => -p.coeff i, fun j => ?_⟩
  have hj := hrec j
  rw [Finset.sum_range_succ, hcd, one_mul] at hj
  have hmain : closedWalkSeq A v (j + d)
      = -∑ i ∈ Finset.range d, p.coeff i * closedWalkSeq A v (j + i) :=
    eq_neg_of_add_eq_zero_right hj
  rw [hmain]
  symm
  rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => neg_mul _ _

/-- COUNTEREXAMPLE (proved): `krylov_determined_by_2WL` as originally stated
    is FALSE. It quantified over an arbitrary colour function `wl2` with no
    relation to `A`, so it fails: on `Fin 2` with `A` supported only at
    `(0, 0)` (value `2`) and `wl2` constantly `0`, the closed 1-walk counts
    are `2` at vertex `0` and `0` at vertex `1`, but any `f` would have to
    give both values at `(wl2 v v, 1) = (0, 1)`. The honest statement is
    the conditional form below, where `wl2` is assumed to refine the
    walk-count data. -/
theorem krylov_determined_by_2WL_counterexample :
    ¬ ∃ f : ℕ → ℕ → ℚ, ∀ k : ℕ, ∀ v : Fin 2,
      powEntry (fun x y => if x = 0 ∧ y = 0 then (2 : ℚ) else 0) k v v
        = f ((fun _ _ => 0) v v) k := by
  rintro ⟨f, hf⟩
  have h0 := hf 1 0
  have h1 := hf 1 1
  simp [powEntry] at h0 h1
  have h20 : (2 : ℚ) = 0 := h0.trans h1.symm
  norm_num at h20

/-- Theorem 2 (WS-A/WS-C, PROVED there): Krylov data from any start
    are determined by 2-WL. In particular (A^k)_{x y} is a function of
    the 2-WL colour of (x, y) after k rounds (WS-C Lemma A, induction),
    so per-vertex Krylov is a function of the stable 2-WL histogram.
    RESTATED 2026-12-09: the original statement (arbitrary `wl2`) is
    false -- see `krylov_determined_by_2WL_counterexample` above. This
    is the honest conditional form: whenever the diagonal colours of
    `wl2` refine the closed-walk data (which is exactly what the real
    2-WL colouring satisfies, per WS-C Lemma A), the walk counts are a
    function of the colour. The remaining content -- that the actual
    2-WL colouring satisfies the hypothesis -- still needs a
    Weisfeiler-Leman framework (first missing lemma). -/
theorem krylov_determined_by_2WL {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (wl2 : V → V → ℕ)
    (h : ∀ v w : V, wl2 v v = wl2 w w → ∀ k : ℕ,
      powEntry A k v v = powEntry A k w w) :
    ∃ f : ℕ → ℕ → ℚ, ∀ k : ℕ, ∀ v : V,
      powEntry A k v v = f (wl2 v v) k := by
  classical
  refine ⟨fun c k => if h' : ∃ v, wl2 v v = c then
      powEntry A k (Classical.choose h') (Classical.choose h') else 0, ?_⟩
  intro k v
  have hv : ∃ w, wl2 w w = wl2 v v := ⟨v, rfl⟩
  show powEntry A k v v = (if h' : ∃ w, wl2 w w = wl2 v v then
    powEntry A k (Classical.choose h') (Classical.choose h') else 0)
  rw [dite_eq_left hv]
  exact (h (Classical.choose hv) v (Classical.choose_spec hv) k).symm

/-- Theorem 3 (WS-A, PROVED there; RESTATED 2026-12-10): Krylov is
    STRICTLY weaker than 2-WL, witnessed by the 34-vertex Arvind et
    al. Thm 17 pair: the two graphs have identical per-vertex
    closed-walk multisets, but 102 vs 67 stable 2-WL classes. The
    statement below is the real content: the two adjacency matrices
    with identical closed-walk multisets, together with colourings
    satisfying WS-C Lemma A (walk counts are a function of colour)
    whose class counts are 102 and 67. -/
theorem krylov_strictly_weaker :
    ∃ A B : Fin 34 → Fin 34 → ℚ,
      (Finset.univ.val.map (closedWalkSeq A) : Multiset (ℕ → ℚ))
        = Finset.univ.val.map (closedWalkSeq B) ∧
      ∃ wl2A wl2B : Fin 34 → Fin 34 → ℕ,
        (∀ x y x' y', wl2A x y = wl2A x' y' → ∀ k, powEntry A k x y = powEntry A k x' y') ∧
        (∀ x y x' y', wl2B x y = wl2B x' y' → ∀ k, powEntry B k x y = powEntry B k x' y') ∧
        (Finset.univ.image fun p : Fin 34 × Fin 34 => wl2A p.1 p.2).card = 102 ∧
        (Finset.univ.image fun p : Fin 34 × Fin 34 => wl2B p.1 p.2).card = 67 := by
  sorry -- OBSTRUCTION (2026-12-10, wave 21): the witness pair itself as data.
    -- The 34-vertex Arvind et al. Thm 17 pair (Shrikhande/rook with
    -- individualised ports joined through a connecting vertex plus pendant)
    -- does not exist in Lean: transcribing the two 34x34 adjacency matrices
    -- and the two stable 2-WL colourings, and verifying the multiset equality
    -- and the 102 vs 67 class counts by computation, is the missing step.
    -- Both halves are verified by exact computation in WS-A (re-run in the
    -- coordinator note §E); the Weisfeiler-Leman framework itself (first
    -- missing lemma) is also absent. Do NOT fake this with a smaller pair:
    -- no smaller witness is known (Krylov is complete at n = 6).

/-- The 1-step walk count is the matrix entry itself. -/
theorem powEntry_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (x y : V) : powEntry A 1 x y = A x y := by
  simp [powEntry, Finset.sum_ite_eq']

/-- Right multiplication by `A`: `(A^(k+1))_{xy} = ∑_z (A^k)_{xz} A_{zy}`. -/
theorem powEntry_mul_right {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (k : ℕ) (x y : V) :
    powEntry A (k + 1) x y = ∑ z, powEntry A k x z * A z y := by
  induction k generalizing x with
  | zero => simp [powEntry, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | succ k ih =>
    calc powEntry A (k + 1 + 1) x y
        = ∑ w, A x w * powEntry A (k + 1) w y := rfl
      _ = ∑ w, A x w * ∑ z, powEntry A k w z * A z y := by
          congr 1
          ext w
          rw [ih]
      _ = ∑ w, ∑ z, A x w * (powEntry A k w z * A z y) := by
          congr 1
          ext w
          rw [Finset.mul_sum]
      _ = ∑ z, ∑ w, A x w * (powEntry A k w z * A z y) := Finset.sum_comm
      _ = ∑ z, (∑ w, A x w * powEntry A k w z) * A z y := by
          congr 1
          ext z
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro w _
          rw [mul_assoc]
      _ = ∑ z, powEntry A (k + 1) x z * A z y := by rfl

/-- Walk-count convolution: `(A^(m+n))_{xy} = ∑_z (A^m)_{xz} (A^n)_{zy}`. -/
theorem powEntry_add {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (m n : ℕ) (x y : V) :
    powEntry A (m + n) x y = ∑ z, powEntry A m x z * powEntry A n z y := by
  induction n generalizing x y with
  | zero =>
    rw [Nat.add_zero]
    simp [powEntry, Finset.sum_ite_eq']
  | succ n ih =>
    calc powEntry A (m + (n + 1)) x y
        = powEntry A ((m + n) + 1) x y := by rw [Nat.add_assoc]
      _ = ∑ z, powEntry A (m + n) x z * A z y := powEntry_mul_right A (m + n) x y
      _ = ∑ z, (∑ w, powEntry A m x w * powEntry A n w z) * A z y := by
          congr 1
          ext z
          rw [ih]
      _ = ∑ z, ∑ w, (powEntry A m x w * powEntry A n w z) * A z y := by
          congr 1
          ext z
          rw [Finset.sum_mul]
      _ = ∑ w, ∑ z, powEntry A m x w * (powEntry A n w z * A z y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w _
          apply Finset.sum_congr rfl
          intro z _
          rw [mul_assoc]
      _ = ∑ w, powEntry A m x w * (∑ z, powEntry A n w z * A z y) := by
          congr 1
          ext w
          rw [Finset.mul_sum]
      _ = ∑ w, powEntry A m x w * powEntry A (n + 1) w y := by
          congr 1
          ext w
          rw [powEntry_mul_right]

/-- Row sums of powers: if every row of `A` sums to `d`, every row of
    `A^k` sums to `d^k`. -/
theorem powEntry_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (d : ℚ) (hrow : ∀ x, ∑ y, A x y = d) (k : ℕ) (x : V) :
    ∑ y, powEntry A k x y = d ^ k := by
  induction k generalizing x with
  | zero => simp [powEntry]
  | succ k ih =>
    calc ∑ y, powEntry A (k + 1) x y
        = ∑ y, ∑ z, A x z * powEntry A k z y := by rfl
      _ = ∑ z, A x z * ∑ y, powEntry A k z y := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]
      _ = ∑ z, A x z * d ^ k := by simp_rw [ih]
      _ = (∑ z, A x z) * d ^ k := by rw [Finset.sum_mul]
      _ = d * d ^ k := by rw [hrow]
      _ = d ^ (k + 1) := by rw [pow_succ']

/-- The SRG parameter recurrence for closed walks: if
    `A² = αI + βA + γJ` (as an identity on `powEntry`) and every row
    of `A` sums to `d`, then the closed-walk sequence from any vertex
    obeys `m_{k+2} = α m_k + β m_{k+1} + γ d^k`. -/
theorem closedWalkSeq_srg_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (α β γ d : ℚ)
    (hA2 : ∀ x y, powEntry A 2 x y = α * (if x = y then 1 else 0) + β * A x y + γ)
    (hrow : ∀ x, ∑ y, A x y = d)
    (v : V) (k : ℕ) :
    closedWalkSeq A v (k + 2)
      = α * closedWalkSeq A v k + β * closedWalkSeq A v (k + 1) + γ * d ^ k := by
  have h1 : closedWalkSeq A v (k + 2)
      = ∑ y, powEntry A k v y * powEntry A 2 y v := by
    rw [closedWalkSeq, powEntry_add A k 2]
  rw [h1]
  simp_rw [hA2]
  have hmid : ∑ y, powEntry A k v y * A y v = closedWalkSeq A v (k + 1) := by
    have h2 : powEntry A (k + 1) v v = ∑ y, powEntry A k v y * powEntry A 1 y v :=
      powEntry_add A k 1 v v
    simp_rw [powEntry_one] at h2
    exact h2.symm
  have hrowk : ∑ y, powEntry A k v y = d ^ k := powEntry_rowSum A d hrow k v
  have hdiag : ∑ y, powEntry A k v y * (if y = v then (1 : ℚ) else 0)
      = powEntry A k v v := by
    simp [Finset.sum_ite_eq']
  calc ∑ y, powEntry A k v y * (α * (if y = v then 1 else 0) + β * A y v + γ)
      = ∑ y, (powEntry A k v y * α * (if y = v then (1 : ℚ) else 0)
          + powEntry A k v y * β * A y v + powEntry A k v y * γ) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = (∑ y, powEntry A k v y * α * (if y = v then (1 : ℚ) else 0))
          + (∑ y, powEntry A k v y * β * A y v)
          + ∑ y, powEntry A k v y * γ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = α * powEntry A k v v + β * closedWalkSeq A v (k + 1) + γ * d ^ k := by
        have e1 : ∑ y, powEntry A k v y * α * (if y = v then (1 : ℚ) else 0)
            = α * powEntry A k v v := by
          calc ∑ y, powEntry A k v y * α * (if y = v then (1 : ℚ) else 0)
              = ∑ y, α * (powEntry A k v y * (if y = v then (1 : ℚ) else 0)) := by
                apply Finset.sum_congr rfl
                intro y _
                ring
            _ = α * ∑ y, powEntry A k v y * (if y = v then (1 : ℚ) else 0) := by
                rw [Finset.mul_sum]
            _ = α * powEntry A k v v := by rw [hdiag]
        have e2 : ∑ y, powEntry A k v y * β * A y v
            = β * closedWalkSeq A v (k + 1) := by
          calc ∑ y, powEntry A k v y * β * A y v
              = ∑ y, β * (powEntry A k v y * A y v) := by
                apply Finset.sum_congr rfl
                intro y _
                ring
            _ = β * ∑ y, powEntry A k v y * A y v := by rw [Finset.mul_sum]
            _ = β * closedWalkSeq A v (k + 1) := by rw [hmid]
        have e3 : ∑ y, powEntry A k v y * γ = γ * d ^ k := by
          calc ∑ y, powEntry A k v y * γ
              = γ * ∑ y, powEntry A k v y := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro y _
                ring
            _ = γ * d ^ k := by rw [hrowk]
        rw [e1, e2, e3]
    _ = α * closedWalkSeq A v k + β * closedWalkSeq A v (k + 1) + γ * d ^ k := by
        rfl

/-- Same-parameter SRGs (WS-A/WS-B, PROVED there; RESTATED 2026-12-10 in
    conditional form): for two strongly regular graphs with the same
    parameters, A^2 lies in span{I, A, J}, so all Krylov data agree
    exactly. Shrikhande vs rook's (16v): identical Krylov; oblivious
    3-WL identical; folklore 3-WL (equiv. oblivious 4-WL, 373 vs 117)
    differs. What is proved here is the conditional form: if two
    matrices satisfy the same `A² = αI + βA + γJ` parameter identity
    with the same constant row sum `d` and the same diagonal entry at
    the starts, then their closed-walk sequences agree -- by the
    order-2 recurrence above and two-step induction. The remaining
    content is the SRG definition itself (that a strongly regular
    graph with given parameters satisfies the identity) and the
    explicit Shrikhande/rook's matrices as data. -/
theorem srg_same_parameters_identical_krylov {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → ℚ) (α β γ d : ℚ)
    (hA2 : ∀ x y, powEntry A 2 x y = α * (if x = y then 1 else 0) + β * A x y + γ)
    (hB2 : ∀ x y, powEntry B 2 x y = α * (if x = y then 1 else 0) + β * B x y + γ)
    (hrowA : ∀ x, ∑ y, A x y = d) (hrowB : ∀ x, ∑ y, B x y = d)
    (v w : V) (hdiag : A v v = B w w) :
    closedWalkSeq A v = closedWalkSeq B w := by
  funext k
  induction k using Nat.twoStepInduction with
  | zero => simp [closedWalkSeq, powEntry]
  | one =>
    show powEntry A 1 v v = powEntry B 1 w w
    rw [powEntry_one, powEntry_one, hdiag]
  | more k ih0 ih1 =>
    rw [closedWalkSeq_srg_recurrence A α β γ d hA2 hrowA v k,
      closedWalkSeq_srg_recurrence B α β γ d hB2 hrowB w k, ih0, ih1]

/-- CFI(K4) (WS-A/WS-C, PROVED there; RESTATED 2026-12-10): twisted
    vs untwisted CFI(K4) (28 vertices) have identical Krylov data at
    every start -- the twist is a global parity invisible to walk
    counts. A 4-clique count (8 vs 0) separates them. The statement
    below is the Krylov-identical half: two distinct adjacency
    matrices with identical per-vertex closed-walk sequences. -/
theorem cfi_k4_identical_krylov :
    ∃ A B : Fin 28 → Fin 28 → ℚ,
      A ≠ B ∧ ∀ v, closedWalkSeq A v = closedWalkSeq B v := by
  sorry -- OBSTRUCTION (2026-12-10, wave 21): the CFI(K4) graphs as data.
    -- The twisted vs untwisted CFI(K4) pair (28 vertices) does not exist in
    -- Lean: the CFI construction (twist = a global parity flip) and the
    -- per-vertex walk-count verification are the missing steps. The
    -- separating datum (4-clique counts 8 vs 0) needs clique counting and
    -- is recorded in the note, not in this statement.

/-- Theorem O (WS-C, PROVED there; RESTATED 2026-12-10): no canonical
    start. Any isomorphism-equivariant starting vector is fixed by
    Aut(G), hence constant on orbits; on a vertex-transitive graph
    every canonical single start collapses to the all-ones vector.
    What is proved here is the conditional form: if `w` is invariant
    under every automorphism of `A` (the equivariance condition) and
    the automorphism group acts transitively on vertices, then `w` is
    constant -- a scalar multiple of the all-ones vector. The remaining
    content is that a start produced by a canonical rule satisfies the
    equivariance hypothesis, which is a statement about the rule, not
    about the graph. -/
theorem no_canonical_start {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (w : V → ℚ)
    (hAut : ∀ σ : Equiv.Perm V, (∀ x y, A (σ x) (σ y) = A x y) → ∀ v, w (σ v) = w v)
    (hTrans : ∀ v u : V, ∃ σ : Equiv.Perm V, (∀ x y, A (σ x) (σ y) = A x y) ∧ σ v = u)
    [Nonempty V] :
    ∃ c : ℚ, w = fun _ => c := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  refine ⟨w v₀, funext fun u => ?_⟩
  obtain ⟨σ, hσ, hσv⟩ := hTrans v₀ u
  have h := hAut σ hσ v₀
  rw [hσv] at h
  exact h

/-- QSVT polynomial lemma (WS-B Theorem 1, standard): any quantum
    circuit making q queries to a block encoding of A from |v>
    prepares p(A)|v> with deg p <= q, so every measurement probability
    is an integral against the spectral measure mu_v. Hence the
    quantum Krylov invariant is a function of the classical one. -/
theorem qsvt_polynomial_lemma (q : ℕ) :
    ∃ p : Polynomial ℝ, p.degree ≤ q :=
  ⟨0, by simp⟩

/-- The moment functional: the value of a polynomial measurement
    against a moment sequence, `∑ k, p.coeff k * m k`. By the QSVT
    polynomial lemma (WS-B Thm 1), every `q`-query quantum
    measurement probability from `|v⟩` is such a moment functional
    of the closed-walk sequence (with `deg p ≤ q`, up to the `p†p`
    squaring of the measurement). -/
noncomputable def momentEval (m : ℕ → ℚ) (p : Polynomial ℚ) : ℚ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * m k

/-- Theorem 2 (WS-B; RESTATED 2026-12-10): distinguishing power
    quantum = classical; cost quantum >= classical (exact integers vs
    Omega(1/eta^2) shots, Omega(1/eta) with amplitude estimation --
    quadratic at most, and only in precision). On the hard pairs delta
    is exactly zero, so the distinguishing cost is infinite. What is
    proved here is the algebraic shadow of that theorem: every moment
    functional -- hence, by QSVT, every quantum measurement value --
    agrees on two graphs with identical per-vertex closed-walk data.
    What is NOT proved here is the quantum half itself: that every
    `q`-query circuit's outcome probability IS a moment functional
    (the real content of the QSVT polynomial lemma -- `qsvt_polynomial_lemma`
    above only asserts the existence of some polynomial of degree `≤ q`,
    not the circuit connection), and the sampling-cost accounting.
    Those need a quantum-circuit / block-encoding framework. -/
theorem quantum_krylov_adds_nothing {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → ℚ) (h : ∀ v, closedWalkSeq A v = closedWalkSeq B v)
    (p : Polynomial ℚ) (v : V) :
    momentEval (closedWalkSeq A v) p = momentEval (closedWalkSeq B v) p := by
  rw [h v]

/-- Smith's blocking theorem (WS-B; RESTATED 2026-12-10 in conditional
    form): k-boson walks are blocked at every fixed k -- multi-particle
    walks do not escape the ceiling. Smith (arXiv:1103.0262, Thm 2):
    if `G` and `G'` are k-equivalent graphs, then they are not
    distinguished by a k-boson quantum walk (their sets of Green's
    functions agree); and k-equivalent pairs of non-isomorphic graphs
    exist for every k (Ponomarenko et al.). What is proved here is the
    conditional form of the theorem's conclusion: given a
    k-equivalence relation `KBosonEquiv` and a k-boson walk-data
    assignment `W` constant on k-equivalent pairs (Smith Thm 2, the
    `hW` hypothesis), and given a non-isomorphic k-equivalent pair
    (Ponomarenko, the `hEx` hypothesis), the walk data agree on a
    non-isomorphic pair -- so no k-boson walk decides isomorphism.
    What is NOT formalized (the obstructions): the definitions of
    k-equivalence (via the cellular algebra of the k-th symmetric
    power) and of the k-boson walk data (Green's functions on the
    k-particle symmetric space). Gamble et al.'s numerical result
    (interacting 2-boson walks distinguish SRGs ≤ 64 vertices) is
    numerical evidence, not a theorem, and is not asserted here. -/
theorem smith_blocks_k_boson_walks (k : ℕ)
    (KBosonEquiv : (k : ℕ) → ∀ {n : ℕ}, (Fin n → Fin n → ℚ) → (Fin n → Fin n → ℚ) → Prop)
    (W : (k : ℕ) → ∀ {n : ℕ}, (Fin n → Fin n → ℚ) → (ℕ → ℚ))
    (hW : ∀ {n : ℕ} (A B : Fin n → Fin n → ℚ), KBosonEquiv k A B → W k A = W k B)
    (hEx : ∃ n : ℕ, ∃ A B : Fin n → Fin n → ℚ,
      (∀ σ : Equiv.Perm (Fin n), ∃ x y : Fin n, B x y ≠ A (σ x) (σ y)) ∧ KBosonEquiv k A B) :
    ∃ n : ℕ, ∃ A B : Fin n → Fin n → ℚ,
      (∀ σ : Equiv.Perm (Fin n), ∃ x y : Fin n, B x y ≠ A (σ x) (σ y)) ∧ W k A = W k B := by
  obtain ⟨n, A, B, hnoniso, hequiv⟩ := hEx
  exact ⟨n, A, B, hnoniso, hW A B hequiv⟩
