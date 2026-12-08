/-
  Hydra Sort tabulated as a real Turing machine — BACKLOG rank 22 (a).
  Status 2026-12-06: write-only draft, NOT compiled. Core Lean 4.36.0,
  no imports, no Mathlib. Bug-fixing is step 2.

  Source: `~/workspace/sorting-badness/analysis-sorting-transfinite-tm.md`
  §4 (and §§2-3), BACKLOG §1E rank 22. The note states: Hydra Sort is a
  concrete deterministic TM table, 85 states, 1067 transitions, 18-symbol
  alphabet (blank `_`, layout `[Z] # [N^n] | [word]`), entry state `I0`.
  It sorts `[0,2,3,1,4]` (Lehmer rank 8, chain(4)) in exactly 37 hydra
  steps / 52,296 machine steps, final word `10`, final counter 37, every
  intermediate word checked against an independent reference. Chain(2)
  halts in 1 hydra step (60 machine steps); chain(3) in 3 (364).
  Chain(5) = `[0,4,3,1,2]`: 37 hydra steps verified in a
  20,000,000-machine-step capped run, still running at the note date.
  Hydra check script: 182 checks, exit 0. The first complete TM table
  for any transfinite sort. Neither machine satisfies the strict
  list-is-the-state rule; both satisfy the rank-decoding projection
  variant instead.

  GAP, RECORDED HONESTLY: the full 85-state / 1067-transition table is
  NOT embedded in this file. It lives in
  `~/workspace/sorting-badness/hydra_sort_table.json` (verified by hand
  2026-12-06: 85 table keys, 1067 transitions summed over the rows,
  18-symbol alphabet, entry `I0`). Embedding all 1067 transitions as
  Lean data by hand transcription would be a fabrication risk, so this
  file records the counts, the alphabet, the entry state, a few sample
  transitions copied verbatim from the JSON, and the exact simulated
  step counts as data, and proves the hydra-game step counts (1 / 3 /
  37) from a depth-sequence model of the game. The machine-step counts
  (60 / 364 / 52,296) are simulator outputs recorded as a lookup table,
  not derived here: deriving them needs the full transition table.
-/

namespace HydraSortTable

-- The 18-symbol alphabet, exactly as in the JSON `alphabet` field.
-- (The note corrects an earlier "19-symbol" miscount: `Z` is a zone
-- name, never a tape symbol.)
def hydraAlphabet : List String :=
  ["_", "0", "1", "N", "M", "D", "#", "|", "L", "P", "C", "T", "U", "V",
   "p", "q", "r", "s"]

theorem hydraAlphabetSize : hydraAlphabet.length = 18 := by decide

def hydraEntryState : String := "I0"

def hydraStateCount : Nat := 85

def hydraTransitionCount : Nat := 1067

theorem hydraCounts : hydraStateCount = 85 ∧ hydraTransitionCount = 1067 :=
  ⟨rfl, rfl⟩

-- A few transitions copied VERBATIM from hydra_sort_table.json
-- (state, read symbol, written symbol, move, next state).
-- They are samples only, not the table.
def sampleTransitions : List (String × String × String × String × String) :=
  [("C0a", "#", "#", "L", "C0w"),
   ("C0a", "0", "0", "L", "C0w"),
   ("C0w", "#", "0", "R", "C_r1"),
   ("CCa", "#", "#", "L", "CCw")]

theorem sampleTransitionsCount : sampleTransitions.length = 4 := by decide

-- Machine-step counts from the simulator, as a lookup table.
-- Chain(2) = 60, chain(3) = 364, chain(4) = 52,296 machine steps.
def tmSteps : Nat → Nat
  | 2 => 60
  | 3 => 364
  | 4 => 52296
  | _ => 0

theorem tmStepsChain2 : tmSteps 2 = 60 := rfl

theorem tmStepsChain3 : tmSteps 3 = 364 := rfl

theorem tmStepsChain4 : tmSteps 4 = 52296 := rfl

-- The hydra game on preorder depth sequences. A tree is its list of
-- node depths in preorder (root depth 0, each next depth at most one
-- more than the previous). One hydra step (variant A, copy count n):
-- cut the last leaf; if its parent is the root there is no regrowth;
-- otherwise append n copies of the parent-minus-leaf segment, depths
-- unchanged (absolute depths are invariant under a hydra step).

def findLastEq : Nat → List Nat → Nat → Option Nat
  | _, [], _ => none
  | x, y :: ys, i =>
    match findLastEq x ys (i + 1) with
    | some j => some j
    | none => if y = x then some i else none

def hydraStep (ds : List Nat) (n : Nat) : List Nat :=
  match ds.getLast? with
  | none => []
  | some d =>
    match findLastEq (d - 1) ds.dropLast 0 with
    | none => ds.dropLast
    | some p =>
      if p = 0 then ds.dropLast
      else ds.dropLast ++ (List.replicate n ((ds.drop p).dropLast)).flatten

-- Iterate hydra steps, counting them, with the step number starting
-- at k and a fuel cap. Returns the number of steps taken to halt.
def hydraRun : List Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | ds, k, fuel + 1 =>
    if ds.length ≤ 1 then 0
    else 1 + hydraRun (hydraStep ds k) (k + 1) fuel

-- Iterate hydra steps and return the final depth sequence.
def hydraIterate : List Nat → Nat → Nat → List Nat
  | ds, _, 0 => ds
  | ds, k, fuel + 1 =>
    if ds.length ≤ 1 then ds
    else hydraIterate (hydraStep ds k) (k + 1) fuel

-- Chain(n) is the path tree with depths 0, 1, ..., n-1.
def chainDepths (n : Nat) : List Nat := List.range n

theorem chain2Steps : hydraRun (chainDepths 2) 1 10 = 1 := by decide

theorem chain3Steps : hydraRun (chainDepths 3) 1 10 = 3 := by decide

theorem chain4Steps : hydraRun (chainDepths 4) 1 100 = 37 := by decide

theorem chain4HaltsSingleNode :
    hydraIterate (chainDepths 4) 1 37 = [0] := by decide

-- Bracket word of a depth sequence: node at depth d contributes one
-- `1` and the closes down to the next node's depth; the last node
-- contributes d+1 closes. The single-node tree has word `10`.
def dyckOfDepths : List Nat → List Nat
  | [] => []
  | [d] => 1 :: List.replicate (d + 1) 0
  | d :: e :: ds => 1 :: List.replicate (d + 1 - e) 0 ++ dyckOfDepths (e :: ds)

theorem finalWordIs10 : dyckOfDepths [0] = [1, 0] := by decide

theorem chain4DyckWord :
    dyckOfDepths (chainDepths 4) = [1, 1, 1, 1, 0, 0, 0, 0] := by decide

-- Lehmer rank: the permutation `[0,2,3,1,4]` has rank 8, which is
-- why it is the chain(4) input. (Rank = sum over positions of
-- (number of smaller elements to the right) * (remaining)!.)
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def lehmerRank : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun a => decide (a < x))).length * fact xs.length + lehmerRank xs

theorem lehmerRankInput : lehmerRank [0, 2, 3, 1, 4] = 8 := by decide

-- Chain(5) status, recorded as data (not a halting claim): at the
-- note date 37 hydra steps were verified inside a 20,000,000
-- machine-step capped run that was still running.
def chain5VerifiedHydraSteps : Nat := 37

def chain5MachineStepCap : Nat := 20000000

end HydraSortTable
