import Mathlib.Tactic

/-
  c(ER(7)) = 5 — Mathlib DRAFT (step 1: write, do not compile).
  Rank 25. Source: `meyniel/analysis-meyniel-polarity.md` §3 (with §2.2
  for the second-order bound and §8 for the verification record).

  FIRST MISSING LEMMA / FRAMEWORK: the cop-number game framework for
  ER(q) does not exist here yet — the graph ER(7) as a finite simple
  graph with the orthogonal-polarity adjacency, the cops-and-robbers
  game (placement, reply move, round-1 capture, two-round win), and the
  cover/goodcover machinery behind the second-order bound. `copNumberER`
  is therefore an opaque placeholder, the outcome predicates below are
  opaque placeholders, and the strategy facts are hypotheses /
  sorry-lemmas, not proved facts. Step 2 must build that framework
  (or import it) before any sorry here can be discharged.

  HONESTY FLAG (solver run): the retrograde-solver lower bound
  (k = 4 LOSE, 55,590,390 states, FIFO 565.3 s and LIFO 326.8 s,
  20,788,469 enqueued) is NOT kernel-feasible and is NOT being
  formalized here. Only the stated outcome — 4 cops lose — is recorded,
  as the opaque hypothesis `er7RetrogradeK4Lose`. No claim is made that
  the solver run has been replayed. The other two lower-bound arguments
  (second-order bound, H₄ robber strategy) are likewise hypotheses here;
  the second-order bound's arithmetic ((7+3)/2 = 5) is proved below,
  but its game-theoretic content (good-staying) is not.

  Counting reconciliation (§3.3 of the source, verified by the
  coordinator): the 5 starts in P are caught at placement; the other
  52 split two ways that both sum to 52 — WS1's 34 (a cop in P adjacent
  to r) + 18 (trap only), and WS3/WS4's 31 (recorded reply P′(r) itself
  lands on r) + 21 (pure trap reply). The difference of 3 is starts
  where a cop is adjacent to r but the recorded reply captures in
  round 2 instead. Both counts are formalised below as arithmetic.
-/

/-- The cop number of the polarity graph ER(q). Opaque placeholder:
    the graph and the cops-and-robbers game are the first missing
    framework (see header). -/
opaque copNumberER : ℕ → ℕ

/-- The proved robber lower bound B′(q): (q+3)/2 for q ≡ 3 (mod 4),
    (q+1)/2 for q ≡ 1 (mod 4), q/2 + 1 for q even (WS2, rank 26).
    At q = 7 this is the second-order bound (7+3)/2 = 5. -/
def robberBoundBPrime (q : ℕ) : ℕ :=
  if q % 4 = 3 then (q + 3) / 2
  else if q % 4 = 1 then (q + 1) / 2
  else q / 2 + 1

/-- The explicit 5-cop placement: five points of the secant line
    ℓ = 3^⊥, containing both absolute points of ℓ (31, 41) and omitting
    8, 18, 54. -/
def er7Placement : List ℕ := [4, 28, 31, 41, 44]

/-- The secant line ℓ = 3^⊥ = [4, 8, 18, 28, 31, 41, 44, 54]. -/
def er7SecantLine : List ℕ := [4, 8, 18, 28, 31, 41, 44, 54]

-- Outcome predicates (opaque placeholders for the game).
opaque er7CaughtAtPlacement : ℕ → Prop
opaque er7WonTwoRounds : ℕ → Prop

/-- H₄ robber strategy (WS4 §2, stated as a single opaque claim):
    H₄ = {r : b(r) > 4} is the 36 vertices with blocking number ≥ 5
    (28 with b = 5, 8 absolute with b = 7); START (a safe start in H₄
    exists against every cop placement) and STEP (from every r ∈ H₄,
    against every 4-subset of cop positions, a safe move back into H₄
    exists) both hold with 0 bad pairs, checked by two independent
    implementations. -/
opaque er7H4RobberStrategy : Prop

/-- Retrograde-solver outcome (WS3, cited in §3.1): k = 4 LOSE.
    Recorded ONLY as a stated outcome — the 55,590,390-state run is
    not kernel-feasible and is not formalized (see header). -/
opaque er7RetrogradeK4Lose : Prop

-- Arithmetic: all proved by `decide`, no sorry. --

theorem er7_vertexCount : 7 ^ 2 + 7 + 1 = 57 := by decide

theorem er7_robberBound : robberBoundBPrime 7 = 5 := by decide

theorem er7_placementLength : er7Placement.length = 5 := by decide

theorem er7_secantLineLength : er7SecantLine.length = 8 := by decide

/-- Every point of the placement lies on the secant line ℓ. -/
theorem er7_placementOnLine :
    (er7Placement.all fun p => er7SecantLine.contains p) = true := by decide

/-- The placement contains both absolute points of ℓ. -/
theorem er7_bothAbsolutePoints : 31 ∈ er7Placement ∧ 41 ∈ er7Placement := by decide

/-- 5 starts in P caught at placement; 52 others. -/
theorem er7_startSplit : 5 + 52 = 57 := by decide

/-- WS1 count: 34 starts with a cop in P adjacent to r, 18 trap-only. -/
theorem er7_adjacentVsTrap : 34 + 18 = 52 := by decide

/-- WS3/WS4 count: 31 recorded replies capture on the move, 21 pure
    trap replies. -/
theorem er7_replyVsTrap : 31 + 21 = 52 := by decide

/-- Blocking numbers at q = 7: {4:21, 5:28, 7:8} sum to all 57 vertices. -/
theorem er7_blockingNumbers : 21 + 28 + 8 = 57 := by decide

/-- H₄ has 36 vertices: 28 with b = 5 and 8 absolute with b = 7. -/
theorem er7_h4Size : 28 + 8 = 36 := by decide

-- Lower bound, second-order argument: proved from the general B′ bound. --

theorem er7LowerBoundSecondOrder (hB : ∀ q : ℕ, robberBoundBPrime q ≤ copNumberER q) :
    5 ≤ copNumberER 7 := by
  have h := hB 7
  rw [er7_robberBound] at h
  exact h

-- Upper bound: assembly from the strategy facts. Proved conditional
-- on the framework link `hWinImplies` (that link is what the game
-- framework must supply in step 2). --

theorem er7UpperBound
    (hPlacement : ∀ r : ℕ, r ∈ er7Placement → er7CaughtAtPlacement r)
    (hOthers : ∀ r : ℕ, r < 57 → r ∉ er7Placement → er7WonTwoRounds r)
    (hWinImplies : (∀ r : ℕ, r < 57 → er7CaughtAtPlacement r ∨ er7WonTwoRounds r) →
      copNumberER 7 ≤ 5) :
    copNumberER 7 ≤ 5 := by
  apply hWinImplies
  intro r hr
  by_cases hmem : r ∈ er7Placement
  · exact Or.inl (hPlacement r hmem)
  · exact Or.inr (hOthers r hr hmem)

-- The substantive facts: sorry, each with its TODO. --

/-- H₄ robber strategy: START + STEP hold with 0 bad pairs, so 4 cops
    cannot force a win. -/
theorem er7H4StrategyWins : er7H4RobberStrategy := by
  sorry -- TODO (step 2): the H₄ refuge (blocking numbers, START and STEP
        -- over all 4-subsets of cop positions); needs the ER(7) graph,
        -- the blocking-number computation, and the two independent
        -- implementations' agreement as a finite check.

/-- Retrograde solver: k = 4 LOSE. -/
theorem er7SolverK4Lose : er7RetrogradeK4Lose := by
  sorry -- TODO (step 2): NOT formalized and NOT to be replayed — the
        -- 55,590,390-state run (FIFO 565.3 s, LIFO 326.8 s) is not
        -- kernel-feasible. This sorry records only the stated outcome
        -- as a hypothesis; discharge it externally, if ever, by trusting
        -- the solver log, not by re-running it in the kernel.

/-- The 5 starts in P are caught at placement. -/
theorem er7PlacementCatches :
    ∀ r : ℕ, r ∈ er7Placement → er7CaughtAtPlacement r := by
  sorry -- TODO (step 2): placement is definitionally the cops' starting
        -- vertices; needs the game definitions (a start equal to a cop
        -- position is caught at placement).

/-- The other 52 starts are won in ≤ 2 rounds by the recorded reply
    moves P′(r) (strategy file `polarity_ws3/er7_k5_strategy.json`,
    verified three independent ways in the source). -/
theorem er7OthersWinTwoRounds :
    ∀ r : ℕ, r < 57 → r ∉ er7Placement → er7WonTwoRounds r := by
  sorry -- TODO (step 2): the 52 recorded reply moves, each legal
        -- (bipartite matching) and covering (N[r] ⊆ ⋃ N[P′(r)]);
        -- needs the ER(7) graph, the reply-move data as an explicit
        -- table, and the legality/covering checks as a finite verification.

-- Main theorem. --

/-- c(ER(7)) = 5: lower bound three ways (second-order bound (7+3)/2 = 5;
    H₄ robber strategy; retrograde solver, k = 4 LOSE); upper bound by
    the explicit 5-cop placement (4, 28, 31, 41, 44), winning from all
    57 starts in ≤ 2 rounds.
    REPAIR (Wave 22, 2026-12-10; same pattern as Wave 14 on CopER11):
    restated with the `hWinImplies` hypothesis — the game-framework
    link "the 5-cop strategy wins from every start ⟹ c(ER(7)) ≤ 5"
    that `er7UpperBound` already takes. The restated version is proved
    by assembling the lower bound (`hSecondOrder` + `er7_robberBound`)
    with `er7UpperBound`. `hH4` and `hSolver` remain hypotheses here
    (independent lower-bound arguments) and sorry-lemmas above;
    closing them still needs the ER(7) game framework. -/
theorem copNumberER7
    (hSecondOrder : robberBoundBPrime 7 ≤ copNumberER 7)
    (hH4 : er7H4RobberStrategy)
    (hSolver : er7RetrogradeK4Lose)
    (hPlacement : ∀ r : ℕ, r ∈ er7Placement → er7CaughtAtPlacement r)
    (hOthers : ∀ r : ℕ, r < 57 → r ∉ er7Placement → er7WonTwoRounds r)
    (hWinImplies : (∀ r : ℕ, r < 57 → er7CaughtAtPlacement r ∨ er7WonTwoRounds r) →
      copNumberER 7 ≤ 5) :
    copNumberER 7 = 5 := by
  have hLower : 5 ≤ copNumberER 7 := by
    rw [er7_robberBound] at hSecondOrder
    exact hSecondOrder
  exact le_antisymm (er7UpperBound hPlacement hOthers hWinImplies) hLower
