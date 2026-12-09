import Mathlib.Tactic

/-
  c(ER(13)) ∈ [7, 8] — Mathlib DRAFT (step 1: write, do not compile).
  Unranked (post-ranking). Source: `meyniel/analysis-meyniel-er19-q1.md`
  §§3-4 (Direction B).

  FIRST MISSING LEMMA / FRAMEWORK: the cop-number game framework for
  ER(q) does not exist here yet — the graph ER(13) as a finite simple
  graph with the orthogonal-polarity adjacency, the cops-and-robbers
  game (placement, force move, trap, trap-ready force move), and the
  trap criterion (Thm T) behind the mask-DP trap test. `copNumberER`
  is therefore an opaque placeholder, the outcome predicates below are
  opaque placeholders, and the per-start win facts are hypotheses /
  a sorry-lemma, not proved facts. Step 2 must build that framework
  (or import it) before any sorry here can be discharged.

  HONESTY FLAG: the 8-win half is a finite check over explicitly listed
  data (the 8-point secant set S8 and its 78 trap witnesses, each
  verified by an independent mask-DP trap test), not a kernel proof of
  the game.

  (L*) IS OPEN AND IS NOT STATED AS A THEOREM HERE. The exact value,
  7 or 8, is exactly statement (L*): no trap-ready force move or cover
  exists from any reachable position at 7 cops. (L*) is not proved;
  the evidence is exhaustive at the line placement and at 20+ further
  positions, but the position space is not exhausted. If (L*) were
  proved, c(ER(13)) = 8 would follow by the penultimate-move reduction
  plus E-domination (no 7, 8, or even 9 vertices dominate all 91
  external vertices). The 7-cop failure table from the source — from
  the 7-point secant placement, E 51 capture / 40 none, I 30 capture /
  46 none / 2 found (one-round traps r = 20, 21), A 12 capture / 2 none
  (r = 19, 22) — is the evidence for (L*), not a proof of it.

  Context (not formalised here): the older 9-cop bound via an external
  line — exactly 14 of the 2002 nine-point subsets of the external line
  win in one move, none of the 3003 eight-point subsets does — is
  superseded by the 8-cop bound above.
-/

/-- The cop number of the polarity graph ER(q). Opaque placeholder:
    the graph and the cops-and-robbers game are the first missing
    framework (see header). -/
opaque copNumberER : ℕ → ℕ

/-- The proved robber lower bound B′(q): (q+3)/2 for q ≡ 3 (mod 4),
    (q+1)/2 for q ≡ 1 (mod 4), q/2 + 1 for q even (WS2, rank 26).
    At q = 13, 13 ≡ 1 (mod 4), so B′(13) = (13+1)/2 = 7. -/
def robberBoundBPrime (q : ℕ) : ℕ :=
  if q % 4 = 3 then (q + 3) / 2
  else if q % 4 = 1 then (q + 1) / 2
  else q / 2 + 1

/-- The 8-point secant set S8 = (1, 14, 53, 66, 79, 118, 131, 144):
    the 2 absolute and 6 external points of a secant line. -/
def er13Placement8 : List ℕ := [1, 14, 53, 66, 79, 118, 131, 144]

-- Outcome predicates (opaque placeholders for the game).
opaque er13CapturedRound1 : ℕ → Prop
opaque er13HasTrapReadyForceMove : ℕ → Prop
opaque er13WinFromPlacement : ℕ → Prop

-- Arithmetic: all proved by `decide`, no sorry. --

theorem er13_vertexCount : 13 ^ 2 + 13 + 1 = 183 := by decide

/-- 13 ≡ 1 (mod 4), so the (q+1)/2 branch of B′ applies. -/
theorem er13_modFour : 13 % 4 = 1 := by decide

theorem er13_robberBound : robberBoundBPrime 13 = 7 := by decide

theorem er13_placementLength : er13Placement8.length = 8 := by decide

/-- Every start is captured in round 1 (105) or admits a trap-ready
    force move (78). -/
theorem er13_startSplit : 105 + 78 = 183 := by decide

/-- The 78 trap-ready force moves split as E 36 + I 42. -/
theorem er13_trapSplit : 36 + 42 = 78 := by decide

/-- Vertex-type totals at q = 13: A 14 + E 91 + I 78 = 183. -/
theorem er13_typeCounts : 14 + 91 + 78 = 183 := by decide

-- Lower bound: proved from the general B′ bound (WS2). --

theorem er13LowerBound (hB : ∀ q : ℕ, robberBoundBPrime q ≤ copNumberER q) :
    7 ≤ copNumberER 13 := by
  have h := hB 13
  rw [er13_robberBound] at h
  exact h

-- Upper bound: assembly from the per-start win facts. Proved
-- conditional on the framework link `hWinImplies` (that link is what
-- the game framework must supply in step 2). --

theorem er13UpperBound
    (hWin : ∀ r : ℕ, r < 183 → er13CapturedRound1 r ∨ er13HasTrapReadyForceMove r)
    (hCapWin : ∀ r : ℕ, er13CapturedRound1 r → er13WinFromPlacement r)
    (hForceWin : ∀ r : ℕ, er13HasTrapReadyForceMove r → er13WinFromPlacement r)
    (hWinImplies : (∀ r : ℕ, r < 183 → er13WinFromPlacement r) → copNumberER 13 ≤ 8) :
    copNumberER 13 ≤ 8 := by
  apply hWinImplies
  intro r hr
  rcases hWin r hr with h | h
  · exact hCapWin r h
  · exact hForceWin r h

-- The substantive fact: sorry, with its TODO. --

/-- From S8, every start is captured in round 1 (105) or admits a
    trap-ready force move (78: E 36, I 42), each witness verified by
    the independent mask-DP trap test. -/
theorem er13EveryStartWon :
    ∀ r : ℕ, r < 183 → er13CapturedRound1 r ∨ er13HasTrapReadyForceMove r := by
  sorry -- TODO (step 2): the 183-start exhaustive search from S8 plus
        -- the independent mask-DP verification of all 78 trap witnesses;
        -- needs the ER(13) graph, the trap criterion, and the witness
        -- data as an explicit table — a finite check over listed data,
        -- not a kernel proof of the game.

-- Main theorem.
-- NOTE: (L*) is deliberately NOT stated as a theorem — it is open
-- (see header). Only the interval [7, 8] is claimed here. --

/-- c(ER(13)) ∈ [7, 8]: lower bound B′(13) = 7 (WS2); upper bound
    c ≤ 8 from the 8-point secant set S8. The exact value, 7 or 8,
    is exactly the open statement (L*). -/
theorem copNumberER13
    (hB : ∀ q : ℕ, robberBoundBPrime q ≤ copNumberER q)
    (hWin : ∀ r : ℕ, r < 183 → er13CapturedRound1 r ∨ er13HasTrapReadyForceMove r) :
    7 ≤ copNumberER 13 ∧ copNumberER 13 ≤ 8 := by
  sorry -- TODO (step 2): the lower bound is `er13LowerBound hB`
        -- (proved above). The upper bound needs the game-framework link
        -- "8 cops win from S8 against every start ⟹ c(ER(13)) ≤ 8"
        -- (cf. `er13UpperBound`), which needs the cop-number game
        -- definitions (first missing framework, see header); the
        -- per-start win facts themselves are `er13EveryStartWon` above.
