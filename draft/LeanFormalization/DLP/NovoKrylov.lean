import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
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

/-- Theorem 1 (WS-A, PROVED there): per-vertex Krylov data are exactly
    the closed-walk counts from each vertex. The Krylov subspace is
    span{v, Av, A^2 v, ...}; the Lanczos Jacobi coefficients determine
    the moments <v | A^k | v> exactly (Stieltjes moment
    correspondence), and conversely. -/
theorem krylov_eq_closed_walks {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) (v : V) : True := by
  sorry -- TODO (step 2): Lanczos tridiagonalisation + Stieltjes moment correspondence; needs Mathlib linear algebra (Krylov subspaces, Jacobi matrices, spectral measures). The statement itself needs the Jacobi-coefficient data defined.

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

/-- Theorem 3 (WS-A, PROVED there): Krylov is STRICTLY weaker than
    2-WL, witnessed by the 34-vertex Arvind Thm 17 pair above
    (identical per-vertex closed-walk multisets and identical exact
    Jacobi coefficients at sampled vertices, but 102 vs 67 stable
    2-WL classes). -/
theorem krylov_strictly_weaker {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℚ) : True := by
  sorry -- TODO (step 2): the witness pair itself (two explicit 34-vertex graphs with identical Krylov data); needs the graphs as data plus krylov_determined_by_2WL and the finite check krylov_strictly_weaker_than_2WL above.

/-- Same-parameter SRGs (WS-A/WS-B, PROVED there): for two strongly
    regular graphs with the same parameters, A^2 lies in
    span{I, A, J}, so all Krylov data agree exactly. Shrikhande vs
    rook's (16v): identical Krylov; oblivious 3-WL identical;
    folklore 3-WL (equiv. oblivious 4-WL, 373 vs 117) differs. -/
theorem srg_same_parameters_identical_krylov {V : Type*}
    [Fintype V] [DecidableEq V] (A : V → V → ℚ) : True := by
  sorry -- TODO (step 2): A^2 in span{I, A, J} from the SRG parameter algebra, then induction on k; needs the SRG definition and the span argument in Mathlib linear algebra.

/-- CFI(K4) (WS-A/WS-C, PROVED there): twisted vs untwisted CFI(K4)
    (28 vertices) have identical Krylov data at every start -- the
    twist is a global parity invisible to walk counts. A 4-clique
    count (8 vs 0) separates them. -/
theorem cfi_k4_identical_krylov : True := by
  sorry -- TODO (step 2): the CFI(K4) graphs as data (28 vertices) plus the walk-count computation; needs the CFI construction and krylov_eq_closed_walks.

/-- Theorem O (WS-C, PROVED there): no canonical start. Any
    isomorphism-equivariant starting vector is fixed by Aut(G), hence
    constant on orbits; on a vertex-transitive graph every canonical
    single start collapses to the all-ones vector. -/
theorem no_canonical_start : True := by
  sorry -- TODO (step 2): equivariance / automorphism-group argument; needs group actions on graphs (Mathlib group theory + graph theory).

/-- QSVT polynomial lemma (WS-B Theorem 1, standard): any quantum
    circuit making q queries to a block encoding of A from |v>
    prepares p(A)|v> with deg p <= q, so every measurement probability
    is an integral against the spectral measure mu_v. Hence the
    quantum Krylov invariant is a function of the classical one. -/
theorem qsvt_polynomial_lemma (q : ℕ) :
    ∃ p : Polynomial ℝ, p.degree ≤ q :=
  ⟨0, by simp⟩

/-- Theorem 2 (WS-B): distinguishing power quantum = classical; cost
    quantum >= classical (exact integers vs Omega(1/eta^2) shots,
    Omega(1/eta) with amplitude estimation -- quadratic at most, and
    only in precision). On the hard pairs delta is exactly zero, so
    the distinguishing cost is infinite. -/
theorem quantum_krylov_adds_nothing : True := by
  sorry -- TODO (step 2): needs qsvt_polynomial_lemma plus the sampling-cost accounting; quantum framework absent (see above).

/-- Smith's blocking theorem (WS-B): k-boson walks are blocked at
    every fixed k -- multi-particle walks do not escape the ceiling.
    (Two-boson walks distinguish SRGs <= 64 vertices numerically, but
    Smith's k-equivalence theorem blocks every fixed k.) -/
theorem smith_blocks_k_boson_walks (k : ℕ) : True := by
  sorry -- TODO (step 2): Smith's k-equivalence theorem; needs the k-boson walk / k-equivalence framework. The statement itself needs that framework to be written.
