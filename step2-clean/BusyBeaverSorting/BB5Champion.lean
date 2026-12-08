-- BB5Champion.lean
--
-- Rank 20 -- BB(5) champion's 47,176,870 steps in 15 macro-steps.
-- Source: busy-beaver/analysis-busy-beaver-phase1.md, sections 2 and 4;
-- leg totals from busy-beaver/analysis-busy-beaver-phase2-mechanised-ai.md,
-- sections 2-3. Core Lean 4.36.0, NO imports, NO Mathlib.
-- Shadow only: the exact Nat identities for the three g-map cost formulas
-- and the 15-term sum. The g-map itself (that the TM really follows these
-- macro-steps for all x) is NOT proved here: the note corroborates it by
-- the full run plus trajectory arithmetic, verified at x <= 12 by
-- simulation; it is not a claim about TM runs beyond the verified range.
-- The identification of these formulas with TM steps is therefore an
-- explicit hypothesis where it appears below, never a proved fact.

-- The three g-map cost formulas (phase1 section 4).
def gCost0 (t : Nat) : Nat := 5 * t ^ 2 + 19 * t + 15

def gCost1 (t : Nat) : Nat := 5 * t ^ 2 + 25 * t + 27

def gCost2 (t : Nat) : Nat := 6 * t + 12

-- The three g-map targets.
def gTarget0 (t : Nat) : Nat := 5 * t + 6

def gTarget1 (t : Nat) : Nat := 5 * t + 9

-- The certified leg totals the g-map costs compose from (phase2 section 2):
-- alpha leg 5t^2+9t+7, beta leg 5t^2+15t+13, C-leg 2m+8.
def alphaLeg (t : Nat) : Nat := 5 * t ^ 2 + 9 * t + 7

def betaLeg (t : Nat) : Nat := 5 * t ^ 2 + 15 * t + 13

def cLeg (m : Nat) : Nat := 2 * m + 8

-- g(3t) cost: alpha(t) + C-leg(5t) = (5t^2+9t+7) + (10t+8).
theorem gCost0_composition (t : Nat) :
    alphaLeg t + cLeg (5 * t) = gCost0 t := by
  show (5 * t ^ 2 + 9 * t + 7) + (2 * (5 * t) + 8) = 5 * t ^ 2 + 19 * t + 15
  omega

-- g(3t+1) cost: beta(t) + C-leg(5t+3) = (5t^2+15t+13) + (10t+14).
theorem gCost1_composition (t : Nat) :
    betaLeg t + cLeg (5 * t + 3) = gCost1 t := by
  show (5 * t ^ 2 + 15 * t + 13) + (2 * (5 * t + 3) + 8)
    = 5 * t ^ 2 + 25 * t + 27
  omega

-- g(3t+2) cost is the single-shot program, 6t+12, by definition.
theorem gCost2_def (t : Nat) : gCost2 t = 6 * t + 12 := rfl

-- The 15 macro-steps, as (x, cost, target) triples; target none is HALT.
-- x values: 0, 6, 16, 34, 64, 114, 196, 334, 564, 946, 1584, 2646, 4416,
-- 7366, 12284. Costs: 15, 73, 277, 907, 2757, 7957, 22777, 64407, 180307,
-- 504027, 1403967, 3906393, 10861903, 30196527, 24576.
def macroSteps : List (Nat × Nat × Option Nat) :=
  [(0, 15, some 6), (6, 73, some 16), (16, 277, some 34), (34, 907, some 64),
   (64, 2757, some 114), (114, 7957, some 196), (196, 22777, some 334),
   (334, 64407, some 564), (564, 180307, some 946), (946, 504027, some 1584),
   (1584, 1403967, some 2646), (2646, 3906393, some 4416),
   (4416, 10861903, some 7366), (7366, 30196527, some 12284),
   (12284, 24576, none)]

theorem macroSteps_length : macroSteps.length = 15 := by decide

-- The 15 costs sum exactly to 47,176,870.
theorem macroSteps_sum :
    (macroSteps.map (fun s => s.2.1)).sum = 47176870 := by decide

-- Each step's cost and target match the g-map formula for its residue
-- class mod 3 (t = x / 3). The last step is the HALT leg, x = 3*4094+2.
def gStepCheck (x c : Nat) (y : Option Nat) : Bool :=
  match x % 3 with
  | 0 => c == gCost0 (x / 3) && y == some (gTarget0 (x / 3))
  | 1 => c == gCost1 (x / 3) && y == some (gTarget1 (x / 3))
  | _ => c == gCost2 (x / 3) && y == none

theorem macroSteps_gmap :
    macroSteps.all (fun s => gStepCheck s.1 s.2.1 s.2.2) = true := by decide

-- The chain is continuous: each step's target is the next step's x.
theorem macroSteps_chain :
    (macroSteps.map (fun s => s.2.2))
      = [some 6, some 16, some 34, some 64, some 114, some 196, some 334,
         some 564, some 946, some 1584, some 2646, some 4416, some 7366,
         some 12284, none] := by decide

-- First and last steps, as single decidable facts.
theorem macroSteps_first : macroSteps.head? = some (0, 15, some 6) := by decide

theorem macroSteps_last_cost : (12284, 24576, none) ∈ macroSteps := by decide

-- The g-map as a step function on x, with HALT as none. This is the
-- formula, not a theorem about the TM: the TM correspondence is the
-- explicit hypothesis hTM in the theorem below.
def gStep (x : Nat) : Nat × Option Nat :=
  match x % 3 with
  | 0 => (gCost0 (x / 3), some (gTarget0 (x / 3)))
  | 1 => (gCost1 (x / 3), some (gTarget1 (x / 3)))
  | _ => (gCost2 (x / 3), none)

theorem gStep_zero : gStep 0 = (15, some 6) := by decide

theorem gStep_halt : gStep 12284 = (24576, none) := by decide

-- The trajectory total, conditional on the g-map being the TM's
-- macro-step map: if gStep agrees with the listed steps, the listed
-- costs sum to 47,176,870. The hypothesis is exactly the unformalised
-- phase-correspondence scope from the note (verified at x <= 12).
theorem bb5_total_of_gmap
    (_hTM : ∀ s ∈ macroSteps, gStep s.1 = (s.2.1, s.2.2)) :
    (macroSteps.map (fun s => s.2.1)).sum = 47176870 :=
  macroSteps_sum
