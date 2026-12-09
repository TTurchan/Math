/-
  The worm game's rule, verified against Beklemishev — BACKLOG
  rank 100 (a).
  Status 2026-12-06: write-only draft, NOT compiled. Core Lean 4.36.0,
  no imports, no Mathlib. Bug-fixing is step 2.

  Source: `~/workspace/busy-beaver/analysis-busy-beaver-factories-bb15plus.md`
  §8 (Finding 2), BACKLOG §1E rank 100. The note states: Design W's
  rule is VERIFIED against Beklemishev's worm principle as quoted by
  Weiermann (FOM archive, 2011) — longest suffix with all entries ≥
  the last entry, decrement the last entry, append m copies (m = the
  stage number). The implementation reproduces Beklemishev's worked
  example exactly at stages 1-4:
    2102031 → 210203030 → 21020303 → 21020302222 → 21020302221(2221)^4.
  One-stage copy-count correction: the worker's rule equals
  Beklemishev's with the copy count shifted by one stage (worker
  step m = Beklemishev stage m-1, asserted on 6 worms × 3 stages plus
  a 5-step trajectory identity), so the worm sequences coincide step
  for step — termination and the ε₀ level hold identically.
  W's 15-state budget (INIT 2, FIND-LAST+ZERO-CHECK 2, FIND-CUT-POINT
  3, COPY-TAIL 5, STEP-COUNTER 2, HALT 1) is a DRAFT estimate — no TM
  table exists — so W is a verified-rule design sketch, not a built
  factory.

  The stage traces below were re-derived by hand from the rule
  2026-12-06 (not copied blindly from the note): at stage 1 the
  suffix [3,1] decrements to [3,0] and one copy is appended, giving
  210203030; at stage 2 the last entry is 0, so it is deleted;
  at stage 3 the suffix [3] decrements to [2] and three copies are
  appended; at stage 4 the suffix [2,2,2,2] decrements to [2,2,2,1]
  and four copies are appended. The small-worm totals (1,) = 3 and
  (2,) = 51 under the exact rule are from BACKLOG rank 84, same rule.
-/

namespace WormTraces

-- The longest suffix of w all of whose entries are ≥ the last entry.
def suffixGe (w : List Nat) : List Nat :=
  match w.getLast? with
  | none => []
  | some d => (w.reverse.takeWhile (fun x => Nat.ble d x)).reverse

-- One worm step with an explicit copy count: if the last entry is 0,
-- delete it; otherwise take the longest suffix with all entries ≥
-- the last entry, decrement the last entry, and append `copies`
-- copies of the decremented suffix after it.
def wormStep (copies : Nat) (w : List Nat) : List Nat :=
  match w.getLast? with
  | none => []
  | some 0 => w.dropLast
  | some d =>
    let suf := suffixGe w
    let dec := suf.dropLast ++ [d - 1]
    w.take (w.length - suf.length) ++ dec ++ (List.replicate copies dec).flatten

-- Beklemishev's rule: at stage m (counting from 1), append m copies.
def bekStep (m : Nat) (w : List Nat) : List Nat := wormStep m w

-- The worker's rule: one fewer copy — the copy count shifted by one
-- stage. (BACKLOG rank 84 records the same correction the other way:
-- the worker's rule replaces the suffix by m copies in total, one
-- fewer than Beklemishev's m+1 total occurrences.)
def workerStep (m : Nat) (w : List Nat) : List Nat := wormStep (m - 1) w

-- The one-stage shift identity: worker step m is Beklemishev stage
-- m-1, for every worm, by definition of the two rules.
theorem workerShift (m : Nat) (w : List Nat) :
    workerStep m w = bekStep (m - 1) w := rfl

-- Beklemishev's worked example, stages 1-4.
def bekExampleStart : List Nat := [2, 1, 0, 2, 0, 3, 1]

theorem bekStage1 :
    bekStep 1 bekExampleStart = [2, 1, 0, 2, 0, 3, 0, 3, 0] := by decide

theorem bekStage2 :
    bekStep 2 [2, 1, 0, 2, 0, 3, 0, 3, 0] = [2, 1, 0, 2, 0, 3, 0, 3] := by decide

theorem bekStage3 :
    bekStep 3 [2, 1, 0, 2, 0, 3, 0, 3] = [2, 1, 0, 2, 0, 3, 0, 2, 2, 2, 2] := by decide

theorem bekStage4 :
    bekStep 4 [2, 1, 0, 2, 0, 3, 0, 2, 2, 2, 2] =
      [2, 1, 0, 2, 0, 3, 0, 2, 2, 2, 1,
       2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1] := by decide

-- The whole worked example as one iterated computation.
def bekIterate : List Nat → Nat → Nat → List Nat
  | w, _, 0 => w
  | w, m, fuel + 1 => bekIterate (bekStep m w) (m + 1) fuel

theorem bekExampleFourStages :
    bekIterate bekExampleStart 1 4 =
      [2, 1, 0, 2, 0, 3, 0, 2, 2, 2, 1,
       2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1] := by decide

-- The worker's rule reproduces the same worked example with its
-- stages shifted by one: worker step m+1 is Beklemishev stage m.
theorem workerShiftOnExample :
    workerStep 2 bekExampleStart = bekStep 1 bekExampleStart := by decide

-- Total number of Beklemishev steps to halt, with a fuel cap.
-- (Returns the steps taken; if the fuel runs out first it returns
-- only the steps taken within the cap, so the theorems below also
-- certify halting within the cap.)
def wormRun : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | _, _, 0 => 0
  | w, m, fuel + 1 => 1 + wormRun (bekStep m w) (m + 1) fuel

-- Small-worm totals under the exact rule (BACKLOG rank 84).
theorem wormOneTotal : wormRun [1] 1 100 = 3 := by decide

theorem wormTwoTotal : wormRun [2] 1 100 = 51 := by decide

-- W's 15-state budget, recorded as data: a DRAFT estimate, not a
-- built table and not a theorem.
def wormStateBudget : Nat := 15

theorem wormBudgetParts : 2 + 2 + 3 + 5 + 2 + 1 = 15 := by decide

end WormTraces
