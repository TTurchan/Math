import Mathlib.Tactic

/-
  c(ER(11)) = 7 — Mathlib DRAFT (step 1: write, do not compile).
  Rank 37. Source: `meyniel/analysis-meyniel-secant-generalization.md` §§3-4
  (WS3 Thm 11 via the force→trap composition; WS4 end-to-end verification
  of all 126 starts outside the placement).

  FIRST MISSING LEMMA / FRAMEWORK: the cop-number game framework for ER(q)
  does not exist here yet — the graph ER(11) as a finite simple graph with
  the orthogonal-polarity adjacency, the cops-and-robbers game (placement,
  force move, trap, trap-ready force move), and the three WS3 lemmas
  FORCE (Thm F), TRAP (Thm T, exact matching criterion) and A-capture
  (Thm A). `copNumberER` is therefore an opaque placeholder, the
  vertex-type and outcome predicates below are opaque placeholders, and
  the per-category win facts are hypotheses / sorry-lemmas, not proved
  facts. Step 2 must build that framework (or import it) before any
  sorry here can be discharged.

  HONESTY FLAG: the 126-start verification is a finite check over
  explicitly listed data (the placement S and the 10 failing external
  starts, each witness re-verified by an independent mask-DP trap test),
  not a kernel proof of the game. WS4 verifies the same win end-to-end
  independently, but that is also a computation, not a formal proof.

  ARITHMETIC INCONSISTENCY IN THE NOTE (checked, not silently reproduced):
  §3 states "61 E-starts (5 in S; 51 one-round; the 10 failing ...)".
  The breakdown sums to 5 + 51 + 10 = 66, NOT 61, and the three category
  totals as stated sum to 12 + 55 + 61 = 128, NOT 133. Reconciliation,
  verified against the vertex-type counts for q = 11 (A = q+1 = 12,
  E = q(q+1)/2 = 66, I = q(q-1)/2 = 55, total 133):
  - "61" is the number of EXTERNAL starts OUTSIDE S (66 - 5 = 61).
  - "12" is the TOTAL number of absolute starts, of which 2 lie in S
    (S = ℓ ∩ (A ∪ E) has 7 points: 2 absolute + 5 external).
  - Outside-S accounting: A 10 + E 61 + I 55 = 126 = 133 - 7, matching
    WS4's 76 + 40 + 10 = 126.
  - Full accounting: 12 + 55 + 66 = 133.
  The file formalises the CORRECTED counts; the note's "61" is recorded
  below only as the outside-S external count (see `er11_outsidePlacement`
  and `er11_noteSum`, which exhibits the shortfall).

  WS3 says the win takes ≤ 5 plies, WS4 says ≤ 3 rounds. These agree:
  a capture landing on the cops' third move is the 5th ply. Not an
  inconsistency.

  WS4's 76 + 40 + 10 accounting reconciles with the category counts as:
  76 captures outside S = A 10 + E 51 + I 15; 40 one-round traps are
  internal (15 + 40 = 55 I total); 10 two-round force→trap are the
  failing external starts.
-/

/-- The cop number of the polarity graph ER(q). Opaque placeholder:
    the graph and the cops-and-robbers game are the first missing
    framework (see header). -/
opaque copNumberER : ℕ → ℕ

/-- The proved robber lower bound B′(q): (q+3)/2 for q ≡ 3 (mod 4),
    (q+1)/2 for q ≡ 1 (mod 4), q/2 + 1 for q even (WS2, rank 26). -/
def robberBoundBPrime (q : ℕ) : ℕ :=
  if q % 4 = 3 then (q + 3) / 2
  else if q % 4 = 1 then (q + 1) / 2
  else q / 2 + 1

/-- The secant placement S = (11, 53, 63, 73, 83, 93, 103): 7 points,
    2 absolute + 5 external, of a secant line. -/
def er11Placement : List ℕ := [11, 53, 63, 73, 83, 93, 103]

/-- The 10 external starts for which the one-round trap fails; each has
    a trap-ready force move, re-verified by mask-DP. -/
def er11FailingExternal : List ℕ := [4, 5, 13, 22, 23, 30, 66, 90, 122, 126]

-- Vertex-type predicates (opaque placeholders for the polarity geometry).
opaque er11IsAbsolute : ℕ → Prop
opaque er11IsExternal : ℕ → Prop
opaque er11IsInternal : ℕ → Prop

-- Outcome predicates (opaque placeholders for the game).
opaque er11CapturedRound1 : ℕ → Prop
opaque er11TrappedOneRound : ℕ → Prop
opaque er11HasTrapReadyForceMove : ℕ → Prop
opaque er11WinFromPlacement : ℕ → Prop

-- Arithmetic: all proved by `decide`, no sorry. --

theorem er11_vertexCount : 11 ^ 2 + 11 + 1 = 133 := by decide

theorem er11_robberBound : robberBoundBPrime 11 = 7 := by decide

theorem er11_placementLength : er11Placement.length = 7 := by decide

theorem er11_failingExternalLength : er11FailingExternal.length = 10 := by decide

/-- Corrected category total: 12 absolute + 55 internal + 66 external. -/
theorem er11_typeCounts : 12 + 55 + 66 = 133 := by decide

/-- The note's external breakdown sums to 66, not to its stated 61. -/
theorem er11_externalSplit : 5 + 51 + 10 = 66 := by decide

/-- Outside-S accounting: A 10 + I 55 + E 61 = 126 = 133 - 7. -/
theorem er11_outsidePlacement : (12 - 2) + 55 + (66 - 5) = 126 := by decide

/-- WS4's independent accounting: 76 captures + 40 one-round traps
    + 10 two-round force→trap = 126 starts outside S. -/
theorem er11_ws4Total : 76 + 40 + 10 = 126 := by decide

/-- The note's three category numbers as stated: they sum to 128, NOT
    to 133. Recorded here only to exhibit the inconsistency; the
    missing 5 are the external starts lying in S (see `er11_externalSplit`
    and `er11_outsidePlacement`). -/
theorem er11_noteSum : 12 + 55 + 61 = 128 := by decide

-- Lower bound: proved from the general B′ bound (WS2). --

theorem er11LowerBound (hB : ∀ q : ℕ, robberBoundBPrime q ≤ copNumberER q) :
    7 ≤ copNumberER 11 := by
  have h := hB 11
  rw [er11_robberBound] at h
  exact h

-- Upper bound: assembly from the per-category win facts. Proved
-- conditional on the framework link `hWinImplies` (that link is what
-- the game framework must supply in step 2). --

theorem er11UpperBound
    (hA : ∀ r : ℕ, er11IsAbsolute r → er11CapturedRound1 r)
    (hI : ∀ r : ℕ, er11IsInternal r → er11TrappedOneRound r)
    (hE : ∀ r : ℕ, er11IsExternal r →
      er11CapturedRound1 r ∨ er11TrappedOneRound r ∨ er11HasTrapReadyForceMove r)
    (hPartition : ∀ r : ℕ, r < 133 →
      er11IsAbsolute r ∨ er11IsExternal r ∨ er11IsInternal r)
    (hCapWin : ∀ r : ℕ, er11CapturedRound1 r → er11WinFromPlacement r)
    (hTrapWin : ∀ r : ℕ, er11TrappedOneRound r → er11WinFromPlacement r)
    (hForceWin : ∀ r : ℕ, er11HasTrapReadyForceMove r → er11WinFromPlacement r)
    (hWinImplies : (∀ r : ℕ, r < 133 → er11WinFromPlacement r) → copNumberER 11 ≤ 7) :
    copNumberER 11 ≤ 7 := by
  apply hWinImplies
  intro r hr
  rcases hPartition r hr with h | h | h
  · exact hCapWin r (hA r h)
  · rcases hE r h with h1 | h1 | h1
    · exact hCapWin r h1
    · exact hTrapWin r h1
    · exact hForceWin r h1
  · exact hTrapWin r (hI r h)

-- The substantive per-category facts: sorry, each with its TODO. --

/-- Thm A (A-capture): the secant placement S covers every absolute
    vertex at placement, so all 12 A-starts are captured in round 1. -/
theorem er11AbsoluteCapture :
    ∀ r : ℕ, er11IsAbsolute r → er11CapturedRound1 r := by
  sorry -- TODO (step 2): Thm A, pencil-through-pole partition; needs the
        -- ER(11) graph, the polarity, and the secant-line geometry.

/-- Thm T (trap) instance: all 55 internal starts are trapped in one
    round from S. -/
theorem er11InternalTrap :
    ∀ r : ℕ, er11IsInternal r → er11TrappedOneRound r := by
  sorry -- TODO (step 2): Thm T, the exact matching criterion (trap at w
        -- iff the cops↔edges-of-N(w) matching has size ≥ |N(w)| - k);
        -- needs N(w) edge structure plus the finite verification.

/-- Thm F + Thm T instance: every external start is captured in round 1
    (51 outside S), trapped in one round, or is one of the 10 failing
    starts in `er11FailingExternal`, each with a trap-ready force move
    (re-verified by mask-DP). -/
theorem er11ExternalWin :
    ∀ r : ℕ, er11IsExternal r →
      er11CapturedRound1 r ∨ er11TrappedOneRound r ∨ er11HasTrapReadyForceMove r := by
  sorry -- TODO (step 2): Thm F (force move exists at q ≡ 3 mod 4,
        -- k = (q+3)/2) + Thm T; the 10 failing starts need one
        -- trap-ready force move each over explicitly listed data —
        -- a finite check, not a kernel proof of the game.

-- Main theorem. --

/-- c(ER(11)) = 7: lower bound B′(11) = 7 (WS2); upper bound from the
    secant placement S (WS3 Thm 11, WS4 independent verification).
    REPAIR (Wave 14, 2026-12-10; idea logged in Wave 7): restated with the `hWinImplies`
    hypothesis — the game-framework link "7 cops win from S against
    every start ⟹ c(ER(11)) ≤ 7" that `er11UpperBound` already takes.
    The restated version is proved by assembling `er11LowerBound hB`
    with `er11UpperBound`. The three per-category facts (Thms A, T, F)
    remain hypotheses here and sorry-lemmas above; closing them still
    needs the ER(11) game framework. -/
theorem copNumberER11
    (hB : ∀ q : ℕ, robberBoundBPrime q ≤ copNumberER q)
    (hA : ∀ r : ℕ, er11IsAbsolute r → er11CapturedRound1 r)
    (hI : ∀ r : ℕ, er11IsInternal r → er11TrappedOneRound r)
    (hE : ∀ r : ℕ, er11IsExternal r →
      er11CapturedRound1 r ∨ er11TrappedOneRound r ∨ er11HasTrapReadyForceMove r)
    (hPartition : ∀ r : ℕ, r < 133 →
      er11IsAbsolute r ∨ er11IsExternal r ∨ er11IsInternal r)
    (hCapWin : ∀ r : ℕ, er11CapturedRound1 r → er11WinFromPlacement r)
    (hTrapWin : ∀ r : ℕ, er11TrappedOneRound r → er11WinFromPlacement r)
    (hForceWin : ∀ r : ℕ, er11HasTrapReadyForceMove r → er11WinFromPlacement r)
    (hWinImplies : (∀ r : ℕ, r < 133 → er11WinFromPlacement r) → copNumberER 11 ≤ 7) :
    copNumberER 11 = 7 := by
  exact le_antisymm
    (er11UpperBound hA hI hE hPartition hCapWin hTrapWin hForceWin hWinImplies)
    (er11LowerBound hB)
