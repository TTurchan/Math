/-
  Goodstein Sort only partially tabulated as a TM — BACKLOG rank 85 (a).
  Status 2026-12-06: write-only draft, NOT compiled. Core Lean 4.36.0,
  no imports, no Mathlib. Bug-fixing is step 2.

  Source: `~/workspace/sorting-badness/analysis-sorting-transfinite-tm.md`
  §§2-4, BACKLOG §1E rank 85. The note states: partial table, 19,808
  states, 58,956 transitions, alphabet {0,1,#}. G(1) runs end to end:
  halts, m = 0, b = 3, 5,622 steps. G(2)/G(3) reach the fill-needed
  state (m = 3, b = 3 in 3,620 steps; m = 4, b = 4 in 10,985) — a
  detected halt, not a wrong answer. Fill prepend tested for
  m ∈ {2,3,4,26} (m = 4: 80,275 steps); skip/length routines tested
  on all G(4) values {1,…,173}. The headline G(4) end-to-end TM run
  is blocked on the general recursive subtract-1 fill loop, designed
  but not wired. Check script: 35 pass, 0 fail, 1 skip (the G(4)
  end-to-end TM test). Reference numbers re-verified independently:
  G(1) = 1, G(2) = 3, G(3) = 5 steps; G(4) first eight
  [4,26,41,60,83,109,139,173]. Step-count formula, verified
  symbolically (never expanded): f₂(3) = 24, f₂(24) = 402,653,184
  = 3·2²⁷, f₂³(3) = 3·2⁴⁰²⁶⁵³²¹¹, so the rank-4 run is
  3·2⁴⁰²⁶⁵³²¹¹ − 3 steps, a 121,210,695-digit number.

  GAP, RECORDED HONESTLY: the full partial 19,808-state table is NOT
  embedded in this file. It lives in
  `~/workspace/sorting-badness/goodstein_sort_table.json` (verified by
  hand 2026-12-06: 58,956 transitions; 19,652 source states + 156
  target-only terminal states = 19,808 states; symbols exactly
  {0,1,#}; moves L/R/S; start state `main_1`). This file records the
  counts and the G(1)/G(2)/G(3) simulation facts as data, and proves
  the small exact identities that are checkable here. The 5,622-step
  G(1) run, the 3,620/10,985-step G(2)/G(3) runs, and the 80,275-step
  fill-prepend run are simulator outputs recorded as data, not derived
  here: deriving them needs the full transition table. The G(4)
  end-to-end TM run does not exist (blocked on the fill loop) and no
  theorem here claims it.
-/

namespace GoodsteinTable

-- The partial table, as recorded in the JSON.
def goodsteinAlphabet : List String := ["0", "1", "#"]

theorem goodsteinAlphabetSize : goodsteinAlphabet.length = 3 := by decide

def goodsteinStartState : String := "main_1"

def goodsteinMoves : List String := ["L", "R", "S"]

def goodsteinStateCount : Nat := 19808

def goodsteinTransitionCount : Nat := 58956

-- State-count reconciliation from the JSON (generator's counting):
-- 19,652 source states + 156 target-only terminal states
-- (halt, fill-needed, watch, prepend-done).
theorem goodsteinStateReconciliation : 19652 + 156 = 19808 := by decide

theorem goodsteinCounts :
    goodsteinStateCount = 19808 ∧ goodsteinTransitionCount = 58956 :=
  ⟨rfl, rfl⟩

-- G(1) end to end: halts with m = 0, b = 3, in 5,622 steps.
def g1Steps : Nat := 5622

def g1FinalM : Nat := 0

def g1FinalB : Nat := 3

theorem g1Simulation : g1Steps = 5622 ∧ g1FinalM = 0 ∧ g1FinalB = 3 :=
  ⟨rfl, rfl, rfl⟩

-- G(2)/G(3) reach the fill-needed state (a detected halt).
def g2FillNeededSteps : Nat := 3620

def g2FillNeededM : Nat := 3

def g2FillNeededB : Nat := 3

def g3FillNeededSteps : Nat := 10985

def g3FillNeededM : Nat := 4

def g3FillNeededB : Nat := 4

theorem g2FillNeeded :
    g2FillNeededSteps = 3620 ∧ g2FillNeededM = 3 ∧ g2FillNeededB = 3 :=
  ⟨rfl, rfl, rfl⟩

theorem g3FillNeeded :
    g3FillNeededSteps = 10985 ∧ g3FillNeededM = 4 ∧ g3FillNeededB = 4 :=
  ⟨rfl, rfl, rfl⟩

-- Fill prepend tested for m ∈ {2,3,4,26}; m = 4 takes 80,275 steps.
def fillPrependTestedM : List Nat := [2, 3, 4, 26]

theorem fillPrependTestedCount : fillPrependTestedM.length = 4 := by decide

def fillPrependM4Steps : Nat := 80275

-- Skip/length routines tested on all G(4) values {1,…,173}.
def g4SkipLengthTested : List Nat := (List.range 173).map (· + 1)

theorem g4SkipLengthTestedCount : g4SkipLengthTested.length = 173 := by
  -- `decide` on a 173-element list hits maxRecDepth; use the length
  -- lemmas instead (no kernel evaluation of the list).
  simp only [g4SkipLengthTested, List.length_map, List.length_range]

-- Check script: 35 pass, 0 fail, 1 skip.
def checkScriptPass : Nat := 35

def checkScriptFail : Nat := 0

def checkScriptSkip : Nat := 1

-- Goodstein-sequence step counts (reference implementation):
-- G(1) = 1, G(2) = 3, G(3) = 5 steps.
def goodsteinRefSteps : List Nat := [1, 3, 5]

-- G(4) first eight terms (reference implementation).
def g4FirstEight : List Nat := [4, 26, 41, 60, 83, 109, 139, 173]

theorem g4FirstEightCount : g4FirstEight.length = 8 := by decide

-- Step-count formula identities, checked exactly (never expanded):
-- f₂(24) = 402,653,184 = 3·2²⁷.
theorem f2Identity : 3 * 2 ^ 27 = 402653184 := by decide

-- The rank-4 run length, as a definition (a 121,210,695-digit
-- number; the digit count is the note's, via float and 60-digit
-- Decimal logarithms, and is NOT proved here — it needs a logarithm,
-- which core Lean here does not provide).
def rank4RunSteps : Nat := 3 * 2 ^ 402653211 - 3

end GoodsteinTable
