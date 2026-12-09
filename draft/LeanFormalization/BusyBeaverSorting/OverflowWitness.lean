/-
  Design H does not close at 18 states: the trailing-run depth counter
  overflows — BACKLOG rank 56 (a).
  Status 2026-12-06: write-only draft, NOT compiled. Core Lean 4.36.0,
  no imports, no Mathlib. Bug-fixing is step 2.

  Source: `~/workspace/busy-beaver/analysis-busy-beaver-hydra-H-table.md`
  §4 and `~/workspace/busy-beaver/hydra_H_design_spec.md` §1c. The note
  states: pair-pattern cells are necessary; the trailing-run depth
  counter overflows — tree root[chain(3), leaf] (word `1111000100`)
  has last-leaf depth 2 but the matching counter reaches 3; the word
  end is not scannable (trailing `0`s = blank). The two phases built
  and simulator-tested (INIT 14 states, FIND-LAST-LEAF 7, plus 1 stub)
  already use 22 states, 42 transitions. The ~75-90 total is a costed
  estimate, NOT an exact proved total, and is not stated as a theorem
  here. COPY-INSERT is not tabulated.

  CONVENTION, STATED EXPLICITLY: "depth" here is the note's nesting
  depth: the number of unclosed `1`s at the leaf's opener, i.e. the
  tree depth plus one (root depth 1). The last leaf's opener is the
  last `1` of the word, at index 7; the opens enclosing it are the
  root and itself, so its depth is 2. The FIND-PARENT scan starts at
  the leaf's closer (index 8) and moves left: past a `0` the counter
  e goes up by 1, past a `1` it goes down by 1; p's opener is the
  first `1` read at which e becomes -1 (the root, index 0). Along
  that scan e reaches 3, while the trailing `0`-run has only 2 cells,
  so a depth-cell trailing-run counter overflows.
-/

namespace OverflowWitness

-- The witness word, as a list of bits: root[chain(3), leaf].
def witnessWord : List Nat := [1, 1, 1, 1, 0, 0, 0, 1, 0, 0]

theorem witnessWordLength : witnessWord.length = 10 := by decide

-- Number of trailing `0`s.
def trailingZeros (w : List Nat) : Nat :=
  (w.reverse.takeWhile (· == 0)).length

theorem witnessTrailingZeros : trailingZeros witnessWord = 2 := by decide

-- The blank symbol is `0`, and the word ends in it, so the word end
-- cannot be found by scanning for a distinguishing symbol.
def blank : Nat := 0

theorem wordEndIsBlank : witnessWord.getLast? = some blank := by decide

-- Appending a blank extends the trailing run: blanks are
-- indistinguishable from the word's own trailing `0`s.
theorem blankExtendsTrailingRun :
    trailingZeros (witnessWord ++ [0]) = trailingZeros witnessWord + 1 := by decide

-- Index of the last `1` (the last leaf's opener).
def lastOneIdxAux : List Nat → Nat → Nat → Nat
  | [], _, last => last
  | x :: xs, i, last => lastOneIdxAux xs (i + 1) (if x = 1 then i else last)

def lastOneIdx (w : List Nat) : Nat := lastOneIdxAux w 0 0

theorem witnessLastOneIdx : lastOneIdx witnessWord = 7 := by decide

theorem witnessLastOneIsOne : witnessWord[lastOneIdx witnessWord]? = some 1 := by decide

-- Nesting depth at the last `1`: the running balance (#`1` - #`0`)
-- over the prefix ending at the last `1`.
def nestDepth (w : List Nat) : Nat :=
  (w.take (lastOneIdx w + 1)).foldl
    (fun b x => if x = 1 then b + 1 else b - 1) 0

theorem witnessLastLeafDepth : nestDepth witnessWord = 2 := by decide

-- The FIND-PARENT scan counter: start at e = 0 at the leaf's closer
-- (index lastOneIdx + 1), scan left to the start of the word; past a
-- `0`, e increases by 1; past a `1`, e decreases by 1. `scanMax` is
-- the largest value e reaches along the scan.
def scanMax (w : List Nat) : Int :=
  ((w.take (lastOneIdx w + 2)).reverse.foldl
    (fun acc b =>
      let e : Int := if b = 0 then acc.1 + 1 else acc.1 - 1
      (e, max acc.2 e)) (0, 0)).2

theorem witnessCounterReaches3 : scanMax witnessWord = 3 := by decide

-- The overflow: the counter needs 3 cells, the trailing run has 2.
theorem trailingRunOverflows : scanMax witnessWord > trailingZeros witnessWord := by decide

theorem overflowGap : scanMax witnessWord = nestDepth witnessWord + 1 := by decide

-- Pair-pattern cells are necessary: every 1- and 2-cell pattern
-- occurs in some bracket word, so no single flipped bit is locally
-- identifiable. `dyck` checks the bracket-balance condition
-- (never negative, ends at 0); `containsPat` is substring search.
def dyck (w : List Nat) : Bool :=
  let step : Nat × Bool → Nat → Nat × Bool
    | (b, ok), 1 => (b + 1, ok)
    | (b, ok), 0 => (b - 1, ok && (b != 0))
    | (b, _ok), _ => (b, false)
  let (b, ok) := w.foldl step (0, true)
  ok && b == 0

def containsPat : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ => false
  | x :: xs, p => p.isPrefixOf (x :: xs) || containsPat xs p

-- One bracket-word witness per pattern.
def witnessPat : List Nat → List Nat
  | [0] => [1, 0]
  | [1] => [1, 0]
  | [0, 0] => [1, 1, 0, 0]
  | [0, 1] => [1, 1, 0, 1, 0, 0]
  | [1, 0] => [1, 0]
  | [1, 1] => [1, 1, 0, 0]
  | _ => [1, 0]

theorem pairPatternsOccur :
    ([[0], [1], [0, 0], [0, 1], [1, 0], [1, 1]].all
      (fun p => dyck (witnessPat p) && containsPat (witnessPat p) p)) = true := by decide

-- The two built phases: INIT 14 states, FIND-LAST-LEAF 7, plus the
-- 1-state FIND-PARENT stub, for 22 states and 42 transitions.
theorem builtPhaseStates : 14 + 7 + 1 = 22 := by decide

def builtPartialTransitions : Nat := 42

end OverflowWitness
