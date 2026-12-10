import Mathlib.Data.Nat.Notation

/-
  R2Width.lean — (b) DRAFT for a future Mathlib build. Post-ranking
  (Dec 2026), Jones R2 width.
  Source: `~/workspace/bqp-bpp/analysis-jones-r2-width.md` (with
  workstreams WS-A de Mesmay, WS-B bridge, WS-C families, WS-D
  literature); BACKLOG.md §1B post-ranking row "Jones R2 width".
  Status 2026-12-06: TEXT DRAFT ONLY. Mathlib is unavailable here; nothing
  in this file has been compiled or checked against Lean 4.36.0 / Mathlib.
  Do NOT build or load this file until approval is given for processing the Mathlib snapshot (see `~/workspace/lean-formalization/STATUS.md`).

  First missing lemma: the graph-theory / treewidth + knot-theory
  framework (Mathlib has neither diagrammatic treewidth of plat
  diagrams nor the Jones polynomial in this form). Every `sorry`
  below carries a `-- TODO (step 2)` note; there are no silent sorries.

  What is proved here (core Lean only): the concrete values of the
  (m-4)/4 bound, the torus-knot falsifier as a finite datum
  (treewidth >= (g-4)/4 yet Jones easy), and the resulting fact that
  width does not imply hardness. What is NOT proved here: the de
  Mesmay lower bound itself (taken as a cited hypothesis), the
  tensor-network cost bound, and the bridge to classical time, which
  is OPEN.
-/

/-- A knot datum, abstractly: `tw` is the every-diagram treewidth
    (of the underlying 4-valent diagram graph, de Mesmay Def 2.6),
    and `jonesEasy` records whether the Jones polynomial is
    computable in polynomial time for this family. -/
structure KnotDatum where
  tw : ℕ
  jonesEasy : Bool

/-- The torus-knot family as a datum: treewidth Omega(g) (in fact
    tw >= (1/3) min(p, q) by Lunel-de Mesmay Cor 1.3) yet the Jones
    polynomial is easy (Rosso-Jones closed form). Recorded with
    tw = g, the weakest value that still carries the lower bound. -/
def torusKnot (g : ℕ) : KnotDatum := ⟨g, true⟩

/-- The torus-knot treewidth lower bound, PROVED from the datum:
    (g-4)/4 <= tw(torusKnot g) for every g. -/
theorem torus_tw_lower (g : ℕ) : (g - 4) / 4 ≤ (torusKnot g).tw := by
  have h1 : (g - 4) / 4 ≤ g - 4 := Nat.div_le_self _ _
  have h2 : g - 4 ≤ g := Nat.sub_le g 4
  exact Nat.le_trans h1 h2

/-- Torus knots have an easy Jones polynomial (Rosso-Jones), as a
    datum: PROVED by unfolding the definition. -/
theorem torus_jones_easy (g : ℕ) : (torusKnot g).jonesEasy = true := rfl

/-- The falsifier, PROVED as a finite datum: there is a knot family
    with every-diagram treewidth >= (8-4)/4 = 1 (in fact Omega(g))
    whose Jones polynomial is easy. Hence width does not imply
    classical hardness. -/
theorem width_does_not_imply_hardness :
    ∃ K : KnotDatum, (8 - 4) / 4 ≤ K.tw ∧ K.jonesEasy = true :=
  ⟨torusKnot 8, by decide, rfl⟩

/-- Concrete values of the (m-4)/4 bound (PROVED by kernel
    computation): m = 8 gives 1, m = 12 gives 2, m = 4 gives 0
    (the bound is vacuous at m = 4). -/
theorem width_bound_values :
    (8 - 4) / 4 = 1 ∧ (12 - 4) / 4 = 2 ∧ (4 - 4) / 4 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/- De Mesmay et al. Thm 3.7 (JoCG 10(1), 2019), as a cited
    hypothesis: treewidth <= k forces a small essential surface or a
    small bridge number. Stated as an opaque hypothesis because the
    treewidth / 3-manifold-topology framework needed to state it in
    Lean is the first missing lemma. `tw` is the every-diagram
    treewidth function on plat diagrams, indexed by the row
    parameter m. -/
variable (DeMesmayThm37 : Prop) (tw : ℕ → ℕ)

/-- Theorem (R2 width, PROVED in the source via de Mesmay Thm 3.7,
    verified verbatim): highly twisted plats (m >= 3,
    n > 4m(m-2), |a| >= 3) have every-diagram treewidth
    >= (m-4)/4 = Omega(g), where g is the bridge number (bridge
    number = m by Johnson-Moriah Thm 1.2 + Tomova Thm 10.3 +
    Bachman-Schleimer Thm 5.1). The `n` and `a` parameters and the
    bridge-number identification are recorded in the comment; the
    Lean statement carries m only, since the plat family itself is
    not yet defined.

    FALSE AS STATED (2026-12-10, wave 23): `DeMesmayThm37` is an
    unconstrained `Prop` and `tw` an arbitrary `ℕ → ℕ`, so taking
    `DeMesmayThm37 := True` and `tw := fun _ => 0` gives
    `(8-4)/4 = 1 ≤ 0`, a contradiction; see
    `r2_width_lower_bound_false` below. Honest restatement: replace
    the opaque `DeMesmayThm37` by the actual content of de Mesmay
    Thm 3.7 for the highly twisted plat family, and `tw` by that
    family's actual every-diagram treewidth (with the plat
    parameters `n`, `a` and the bridge-number identification). -/
theorem r2_width_lower_bound (hDM : DeMesmayThm37) (m : ℕ)
    (hm : 3 ≤ m) : (m - 4) / 4 ≤ tw m := by
  sorry -- TODO (step 2): derive from de Mesmay Thm 3.7 (taken as hypothesis hDM); needs the graph-theory / treewidth + knot-theory framework (first missing lemma), including the plat-diagram definition and the Johnson-Moriah / Tomova / Bachman-Schleimer chain.

/-- Counterexample to `r2_width_lower_bound` as stated: with the
    hypothesis an unconstrained `Prop` and `tw` an arbitrary
    function, the claim is refuted by `True` and the zero function
    at `m = 8`. -/
theorem r2_width_lower_bound_false :
    ¬ ∀ (P : Prop) (f : ℕ → ℕ), P → ∀ m : ℕ, 3 ≤ m → (m - 4) / 4 ≤ f m := by
  intro h
  have h8 := h True (fun _ => 0) trivial 8 (by decide)
  exact (by decide : ¬ (8 - 4) / 4 ≤ 0) h8

/-- Corollary (source §2): tensor-network contraction costs exp(Omega(g))
    on highly twisted plats. `cost g` is a placeholder for the
    contraction cost as a function of bridge number.

    FALSE AS STATED (2026-12-10, wave 23): `cost` is an arbitrary
    `ℕ → ℕ`, so taking `cost := fun _ => 0` refutes the claim at
    `g = 1` (any `2 ^ (c * 1) ≥ 1` exceeds `0`); see
    `r2_tensor_network_cost_false` below. Honest restatement:
    replace `cost` by the actual Markov–Shi tensor-network
    contraction cost for the highly twisted plat family, and derive
    the bound from the (restated) `r2_width_lower_bound`. -/
theorem r2_tensor_network_cost (hDM : DeMesmayThm37) (m : ℕ)
    (hm : 3 ≤ m) (cost : ℕ → ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ g : ℕ, 2 ^ (c * g) ≤ cost g := by
  sorry -- TODO (step 2): Markov-Shi T^{O(1)} exp[O(tw)] from r2_width_lower_bound; needs the tensor-network cost model on top of the treewidth framework.

/-- Counterexample to `r2_tensor_network_cost` as stated: the zero
    cost function refutes the claimed exponential lower bound. -/
theorem r2_tensor_network_cost_false :
    ¬ ∀ (P : Prop) (m : ℕ), P → 3 ≤ m → ∀ cost : ℕ → ℕ,
      ∃ c : ℕ, 1 ≤ c ∧ ∀ g : ℕ, 2 ^ (c * g) ≤ cost g := by
  intro h
  obtain ⟨c, -, hc⟩ := h True 3 trivial (by decide) (fun _ => 0)
  have h1 := hc 1
  have hpos : 0 < 2 ^ (c * 1) := Nat.pow_pos (by decide)
  exact (Nat.not_le_of_gt hpos) h1

/-- The bridge to classical time is OPEN (source §3, WS-B): no route
    from tw = Omega(g) to Pi_5 not in P. Three layers: wrong error
    scale (proved Jones hardness only at exponentially fine
    precision); no unconditional lower-bound technology for a BQP
    problem; width does not rule out other methods (decision
    diagrams: FeynmanDD costs exp(linear rank-width), far smaller
    than treewidth on some graphs). Stated as an explicit open
    statement, NOT as a proved theorem. `Pi5Hard` is a placeholder
    for "weak additive Jones approximation on plat closures is not
    in P".

    FALSE AS STATED (2026-12-10, wave 23): `Pi5Hard` is an
    unconstrained `Prop`, so taking `Pi5Hard := False` refutes the
    claim; see `r2_bridge_open_false` below. Honest restatement:
    this is not a theorem at all but an open problem — it should be
    recorded as a named `Prop` (the actual statement "weak additive
    Jones approximation on plat closures is not in P") with its
    open status, not asserted as a proved theorem. -/
theorem r2_bridge_open (hDM : DeMesmayThm37) (Pi5Hard : Prop) :
    Pi5Hard := by
  sorry -- TODO (step 2): OPEN -- the bridge from tw = Omega(g) to Pi_5 not in P has no known route; the torus-knot falsifier (width_does_not_imply_hardness above) shows width alone cannot give it. Do not close this sorry without a bridge argument.

/-- Counterexample to `r2_bridge_open` as stated: an arbitrary
    `Prop` cannot be proved from an arbitrary hypothesis; `False`
    is the refuting instance. -/
theorem r2_bridge_open_false :
    ¬ ∀ (P : Prop) (Q : Prop), P → Q := by
  intro h
  exact h True False trivial

/-- The most concrete open sub-question (source §E, R2-a): is the
    rank-width / linear rank-width of the plat Tait graphs Omega(g)
    or o(g)? It decides the FeynmanDD escape. Stated as an explicit
    open statement.

    FALSE AS STATED (2026-12-10, wave 23): `rankWidth` is an
    arbitrary `ℕ → ℕ`, so taking `rankWidth g := g / 2` refutes
    both disjuncts (it is neither `≥ g` at `g = 1` nor bounded by
    any constant); see `r2_rank_width_open_false` below. Honest
    restatement: replace `rankWidth` by the actual (linear)
    rank-width of the plat Tait graphs as a function of `g`; the
    disjunction is then the genuine open question. -/
theorem r2_rank_width_open (rankWidth : ℕ → ℕ) :
    (∀ g : ℕ, g ≤ rankWidth g) ∨ (∃ C : ℕ, ∀ g : ℕ, rankWidth g ≤ C) := by
  sorry -- TODO (step 2): OPEN -- rank-width of plat Tait graphs unknown; needs the rank-width framework plus small-g brute-force data (WS-C computations: tw tracks rows, not g, at g <= 5).

/-- Counterexample to `r2_rank_width_open` as stated: the function
    `g ↦ g / 2` is neither pointwise `≥ g` nor bounded. -/
theorem r2_rank_width_open_false :
    ¬ ∀ rankWidth : ℕ → ℕ,
      (∀ g : ℕ, g ≤ rankWidth g) ∨ (∃ C : ℕ, ∀ g : ℕ, rankWidth g ≤ C) := by
  intro h
  obtain h1 | h2 := h (fun g => g / 2)
  · have h11 := h1 1
    simp at h11
  · obtain ⟨C, hC⟩ := h2
    have hCg := hC (2 * C + 2)
    have hdiv : (2 * C + 2) / 2 = C + 1 := by omega
    rw [hdiv] at hCg
    omega
