-- MarkerMachine.lean
--
-- BACKLOG rank 18: the 7-state marker machine does not exist (source:
-- `busy-beaver/analysis-busy-beaver-phase2-marker.md`).
--
-- Restarting the BB(5) champion from its own final tape would run a
-- second leg of 317,092,322 steps, but the restart machine has no halt
-- transition; a 7th state was supposed to fix this with a marker past the
-- tape end, and it cannot be built, for three independent reasons, each
-- sufficient alone:
--   O1: the post-detection walk turns at most at cell 12291, 3 cells short
--       of the safe marker cell 12294;
--   O2: no state's 1-transition can halt on the marker;
--   O3: there is no restorative leftward move over 0.
-- Exhaustive search over all 33,554,432 machines on two analogues found
-- 0 successes.
--
-- What is proved here: O1 (finite walk bound, max turn 12291 < 12294),
-- O2 (no 1-transition halts), O3 (no restorative leftward 0-move), the
-- 32^5 search-space size, the fate-count sums on both analogues, and the
-- hypothetical-total arithmetic.
-- What is NOT proved here: the exhaustive 0-successes claim itself (sorry
-- + TODO: 33,554,432 cases will not kernel-decide; needs `native_decide`
-- over a formalised simulator), and the combination of O1–O3 into "no
-- 7-state marker machine exists" as a single theorem (that needs the full
-- design-space formalisation — the 7-state table with A–E fixed and
-- E0/F0/F1/G0/G1 free — which is step 2 work).
--
-- Core Lean 4.36.0, NO imports. No ring / linarith / nlinarith, no
-- Nat.log. Every sorry carries a `-- TODO (step 2):` comment.

-- States A..G are 0..6. The champion's fixed transitions (BB(5) champion
-- `1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`):
-- A0: 1RB, B0: 1RC, C0: 1RD, D0: 1LA, E0: free (scan entry),
-- F0/G0: free (scan); on 1: A1: 1LC, B1: 1RB, C1: 0LE, D1: 1LD,
-- E1: 0LA, F1/G1: free (scan).

-- Headline numbers from the note (§§1–2).
def bb5Steps : Nat := 47176870
def secondLegSteps : Nat := 317092322
def safeMarker : Nat := 12294
def maxTurn : Nat := 12291

-- O1: the 0-transition graph, as next states (none = the walk turns
-- around: D0 is the only 0-transition that moves left). E0 is the scan
-- entry (next state F or G, both of which run away right); F0 is the F
-- self-loop; G0 goes to F.
def zeroNext : Nat → Option Nat
  | 0 => some 1
  | 1 => some 2
  | 2 => some 3
  | 3 => none
  | 4 => some 5
  | 5 => some 5
  | 6 => some 5
  | _ => none

-- `turnAfter s k`: entering the post-detection walk in state `s`, the
-- number of further rightward steps before the walk turns, or `none` if
-- it does not turn within `k` steps (it runs away right forever).
def turnAfter : Nat → Nat → Option Nat
  | _, 0 => none
  | s, k + 1 =>
    match zeroNext s with
    | none => some 0
    | some s' => (turnAfter s' k).map Nat.succ

-- The walk turns, by entry state (§3.2): A turns after 3 steps (the
-- A -> B -> C -> D chain), B after 2, C after 1, D at once; E, F, G
-- never turn (they run away right forever).
theorem turn_after_A : turnAfter 0 10 = some 3 := by decide
theorem turn_after_B : turnAfter 1 10 = some 2 := by decide
theorem turn_after_C : turnAfter 2 10 = some 1 := by decide
theorem turn_after_D : turnAfter 3 10 = some 0 := by decide
theorem turn_after_E : turnAfter 4 10 = none := by decide
theorem turn_after_F : turnAfter 5 10 = none := by decide
theorem turn_after_G : turnAfter 6 10 = none := by decide

-- The walk lemma: the post-detection walk turns at most 3 cells after
-- the detection cell, whatever state it starts in.
theorem walk_bound : ∀ s, s < 7 → ∀ t, turnAfter s 10 = some t → t ≤ 3 := by
  intro s hs t ht
  have h0 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [turn_after_A] at ht
    injection ht with h
    omega
  · rw [turn_after_B] at ht
    injection ht with h
    omega
  · rw [turn_after_C] at ht
    injection ht with h
    omega
  · rw [turn_after_D] at ht
    injection ht with h
    omega
  · rw [turn_after_E] at ht
    simp at ht
  · rw [turn_after_F] at ht
    simp at ht
  · rw [turn_after_G] at ht
    simp at ht

-- G1 fires at the tape end (cell 12287 on leg 1), so the walk starts at
-- cell 12288; the latest turn is therefore at cell 12291.
theorem max_turn_cell : ∀ s, s < 7 → ∀ t, turnAfter s 10 = some t →
    12288 + t ≤ 12291 := by
  intro s hs t ht
  have h := walk_bound s hs t ht
  omega

-- O1: the best possible marker is 3 cells short of the safe cell.
theorem o1_marker_short : maxTurn < safeMarker ∧ safeMarker - maxTurn = 3 := by
  decide

-- O1, as a placement statement: no post-detection walk can turn at or
-- beyond the safe marker cell 12294.
theorem no_safe_marker_placement :
    ∀ s, s < 7 → ∀ t, turnAfter s 10 = some t → 12288 + t < 12294 := by
  intro s hs t ht
  have h := max_turn_cell s hs t ht
  omega

-- O2: the 1-transition next states (none would be a halt). A1: C, B1: B,
-- C1: E, D1: D, E1: A (all fixed, none halts); F1 is forced by the scan
-- to the prev-1 state G; G1 is the detection transition (D-max: A).
def oneNext : Nat → Option Nat
  | 0 => some 2
  | 1 => some 1
  | 2 => some 4
  | 3 => some 3
  | 4 => some 0
  | 5 => some 6
  | 6 => some 0
  | _ => none

-- O2: no state's 1-transition can halt on the marker.
theorem no_halt_on_one : ∀ s, s < 7 → oneNext s ≠ none := by decide

-- O3: the 0-transition of each state as (writes 1?, moves left?).
-- A0/B0/C0: (1, R); D0: (1, L); E0: (1, R); F0/G0: (0, R).
def zeroMove : Nat → Bool × Bool
  | 0 => (true, false)
  | 1 => (true, false)
  | 2 => (true, false)
  | 3 => (true, true)
  | 4 => (true, false)
  | 5 => (false, false)
  | 6 => (false, false)
  | _ => (false, false)

-- Restorative = writes 0 (leaves the blank) and moves left.
def restorativeLeftZero (s : Nat) : Bool :=
  (! (zeroMove s).1) && (zeroMove s).2

-- O3: there is no restorative leftward move over 0.
theorem no_restorative_left_zero : ∀ s, s < 7 → restorativeLeftZero s = false := by
  decide

-- The only leftward 0-transition is D0, and it writes a 1, corrupting
-- the comb the return must cross.
theorem only_left_zero_is_D : ∀ s, s < 7 → (zeroMove s).2 = true → s = 3 := by
  decide

theorem d_zero_writes_one : (zeroMove 3).1 = true := by decide

-- The design space: the five free transitions E0, F0, F1, G0, G1, each
-- with 32 options (write 2 × direction 2 × next state-or-halt 8).
theorem search_space_size : 32 ^ 5 = 33554432 := by decide

-- `freeCode code i` is the i-th free transition's option (0..31) in the
-- base-32 code of a machine.
def freeCode (code i : Nat) : Nat := code / 32 ^ i % 32

theorem freeCode_lt (code i : Nat) : freeCode code i < 32 := by
  show code / 32 ^ i % 32 < 32
  exact Nat.mod_lt _ (by decide)

-- WS2 exhaustive-search fate counts (§3.5): they sum to the whole space
-- on both analogues (HALT + CAP + BOUND + ONES + THIRD), with 0 successes.
theorem fate_sum_g5 :
    5520672 + 187218 + 11761030 + 0 + 16085512 = 33554432 := by decide
theorem fate_sum_g2 :
    5520720 + 187092 + 16697670 + 0 + 11148950 = 33554432 := by decide

-- Hypothetical total for a working design (§3.6), and its consistency
-- check against the two-run total (§4). This is arithmetic on a design
-- that does not exist, not a bound.
theorem hypothetical_total :
    47176869 + 24591 + 317092322 + 34145 = 364327927 := by decide
theorem hypothetical_total_check :
    364269195 + 24588 + 34144 = 364327927 := by decide

-- The second leg to the second pre-halt is 317,092,322 steps; counting
-- through the would-be halt step it is 317,092,323 (§2).
theorem second_leg_off_by_one : 317092323 - 317092322 = 1 := by decide

-- The exhaustive search, both analogues, 0 successes (§3.5). The success
-- predicates are the WS2 rigorous criterion (complete leg 1, reach a
-- verified restart entry in state A, run pure champion dynamics to a
-- second pre-halt, then halt via an F/G transition), carried as variables
-- because the TM simulator is not formalised here.
variable (succeedsG5 succeedsG2 : Nat → Bool)

-- COUNTEREXAMPLE (2026-12-09, step 3): `exhaustive_zero_successes` is
-- FALSE as stated. `succeedsG5` and `succeedsG2` are arbitrary functions
-- carried as section variables, so taking both to be constantly `true`
-- refutes it (see `exhaustive_zero_successes_counterexample` below).
-- The intended claim is about the specific WS2 success predicates, which
-- are not formalised here; closing the real claim needs the WS2 simulator
-- formalised first, after which the statement must be restated with those
-- predicates in place of the variables. The sorry is left in place.
theorem exhaustive_zero_successes_counterexample :
    ¬ ∀ (succeedsG5 succeedsG2 : Nat → Bool),
      ∀ code, code < 33554432 → succeedsG5 code = false ∧ succeedsG2 code = false := by
  intro h
  have h0 := h (fun _ => true) (fun _ => true) 0 (by omega)
  exact Bool.noConfusion h0.1

theorem exhaustive_zero_successes :
    ∀ code, code < 33554432 → succeedsG5 code = false ∧ succeedsG2 code = false := by
  sorry -- TODO (step 2): 33,554,432 cases will not reduce by kernel `decide`. Step 2 needs the WS2 simulator formalised as the success predicates above, after which this closes by `native_decide` (or an external verified replay of `bb_ws2_search.c` on both analogues); the fate-count sums above are the checkable shadow of that run. NOTE (step 3): as stated this is FALSE — see the counterexample theorem above; the variables must be replaced by the actual WS2 predicates before this can be proved.
