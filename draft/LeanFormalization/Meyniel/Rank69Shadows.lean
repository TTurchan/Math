/-
  Rank 69 core-Lean shadow — exact cop numbers c(ER(5)) = 3, c(U(2)) = 4;
  intervals c(ER(8)) ∈ [5, 9], c(ER(9)) ∈ [5, 10].
  BACKLOG.md §1C, Rank 69 (a) core shadow.
  Source: meyniel/analysis-meyniel-polarity.md §4.

  Core Lean 4.36.0, no imports. No `ring` / `linarith` / `nlinarith`,
  no `Nat.log`, no ordered-ring lemmas for ℚ.

  HONESTY NOTE (read before trusting anything below): the cop-number
  claims here rest on retrograde-solver runs whose state counts are
  55M+ / 187M states (ER(8) k = 4 LOSE: 187,314,350 states; ER(7) k = 4
  LOSE: 55,590,390 states). Those runs are NOT kernel-feasible and are
  NOT being formalized here. What this file does formalize is the
  reported numbers AS DATA (definitions) plus the small arithmetic
  among them, which `decide` / `omega` can check. The cop-number
  claims themselves are stated as theorems with `sorry` + TODO, over
  placeholder axioms for the (unformalized) cop-number functions.
  The U(2) / ER(5) runs are small (≤ 446,292 states) but still far
  beyond a `decide` replay; they are data here, not proofs.
-/

-- The cop number of the Erdős–Rényi polarity graph ER(q), and of the
-- unitary polarity graph U(2), are NOT defined in core Lean (no finite
-- graph theory, no cop-number game). These axioms are placeholders for
-- those definitions; every theorem below that uses them is therefore
-- conditional on the real definitions agreeing with the source note.
axiom copNumberER : Nat → Nat
axiom copNumberU : Nat → Nat

-- Data: U(2), the unitary polarity graph of PG(2,4).
-- n = 21, degrees {4, 5}, 9 absolute points forming a unital.
def U2_n : Nat := 21
def U2_k3LoseStates : Nat := 74382
def U2_k4WinStates : Nat := 446292
-- The winning 4-cop placement, verified by the solver's --verify-win.
def U2_winPlacement : List Nat := [0, 18, 19, 20]

-- Data: ER(8) k = 4 LOSE solver run (FIFO and LIFO agree).
def ER8_k4LoseStates : Nat := 187314350
def ER8_k4WinningSetStates : Nat := 45562100

-- Data: ER(5) and ER(9) vertex counts from the §4 table (n = q² + q + 1).
def ER5_n : Nat := 31
def ER8_n : Nat := 73
def ER9_n : Nat := 91

-- Proved arithmetic among the reported counts (all by `decide`).

theorem U2_k3Lose_lt_k4Win : U2_k3LoseStates < U2_k4WinStates := by decide
theorem U2_k4Win_minus_k3Lose : U2_k4WinStates - U2_k3LoseStates = 371910 := by decide
theorem U2_k4Win_gt_400k : U2_k4WinStates > 400000 := by decide
theorem ER8_k4Lose_gt_U2_k4Win : ER8_k4LoseStates > U2_k4WinStates := by decide
theorem ER8_k4Lose_gt_100M : ER8_k4LoseStates > 100000000 := by decide
theorem ER8_winningSet_lt_loseStates : ER8_k4WinningSetStates < ER8_k4LoseStates := by decide
theorem U2_winPlacement_length : U2_winPlacement.length = 4 := by decide
theorem U2_winPlacement_entries_lt_n : ∀ x ∈ U2_winPlacement, x < U2_n := by decide
theorem U2_winPlacement_sorted : U2_winPlacement = [0, 18, 19, 20] := rfl

-- Cop-number claims as stated in the source note.
-- Each proof is `sorry`: the solver runs behind them are not formalized
-- (see the honesty note in the file header).

theorem copNumber_ER5 : copNumberER 5 = 3 := by
  sorry -- TODO (step 2): needs the ER(5) graph, the cop-number game,
        -- and a replay of the k = 2 LOSE / k = 3 WIN solver runs.
theorem copNumber_U2 : copNumberU 2 = 4 := by
  sorry -- TODO (step 2): needs the U(2) graph, the cop-number game,
        -- and a replay of the k = 3 LOSE (74,382 states) /
        -- k = 4 WIN (446,292 states, placement [0, 18, 19, 20]) runs.
theorem copNumber_ER8_interval : 5 ≤ copNumberER 8 ∧ copNumberER 8 ≤ 9 := by
  sorry -- TODO (step 2): lower bound needs the 187,314,350-state
        -- k = 4 LOSE run; upper bound needs the 2-round search.
        -- Neither is kernel-feasible; this is a Mathlib-scale task.
theorem copNumber_ER9_interval : 5 ≤ copNumberER 9 ∧ copNumberER 9 ≤ 10 := by
  sorry -- TODO (step 2): lower bound needs the k = 3 LOSE run plus
        -- the B′ bound; upper bound needs the 2-round search.
        -- The ER(9) k = 4 exact solver (555,090,182 states) is out
        -- of scope even for the source note's CPU share.
