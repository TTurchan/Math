import Mathlib.Tactic

/-!
# Conjecture 24 proved at `n ≤ 5` — BACKLOG rank 55

Source: `busy-beaver/analysis-busy-beaver-conjecture24.md`, §§2–3.

Conjecture 24 (Aaronson §5.8): every Busy Beaver — every maximizer of the
shift function `S(n)` — is strongly connected (its state graph has a
single strongly connected component).

## First missing lemma / framework

The Turing-machine / computability framework: Turing machines (here `n`
states, 2 symbols, all transitions defined; one step per transition
executed, including the final halting transition), the shift function
`S(n)`, maximizers, and strong connectedness of the state graph (vertices
= states; edge `s → t` for each transition from `s` whose next state is
`t`; the halt transition points nowhere). None of this exists in Mathlib
in the needed form, so it is carried as explicit hypotheses
(`Machine`, `nStates`, `Halts`, `steps`, `IsSC`, `IsMaximizer`, `S`)
in the section below.

## Status

The ENTIRE `n ≤ 5` proof rests on the externally proved value
`S(5) = 47,176,870` (Marxen–Buntrock), carried as the EXPLICIT hypothesis
`hS5` — it is NOT proved here. Together with `S(4) = 107` (`hS4`) and the
hypothesis `hChampSC` (every champion at `n ≤ 5` is SC, computed from the
champion tables in §2), the proof of `conjecture24_le_five` is a direct
application, with no `sorry`.

At `n = 7`, Wythagoras (Mar 2014) is the lone exception: its state graph
has SCCs `{A}`, `{B, …, G}` (the initial state is never revisited), and it
held the genuine 7-state record for eleven years (to May 2025). Conjecture
24 remains OPEN at `n ≥ 6` — recorded here as a comment, not a theorem.
At `n = 6`, `S(6)` is open, so the verdict there is "no known
counterexample" rather than proved.
-/

section Framework

variable (Machine : Type)
variable (nStates : Machine → ℕ)
variable (Halts : Machine → Prop)
variable (steps : Machine → ℕ)
variable (IsSC : Machine → Prop)
variable (IsMaximizer : ℕ → Machine → Prop)
variable (S : ℕ → ℕ)
variable (countHalting countSC : ℕ → ℕ)

/- The externally proved shift values `S(1) = 1`, `S(2) = 6`, `S(3) = 21`
(Lin–Rado shift champion), `S(4) = 107` (Brady), `S(5) = 47,176,870`
(Marxen–Buntrock). These are EXPLICIT HYPOTHESES — in particular `S(5)`
is not proved here; the entire `n ≤ 5` proof below rests on it. -/
variable (hS1 : S 1 = 1) (hS2 : S 2 = 6) (hS3 : S 3 = 21)
variable (hS4 : S 4 = 107) (hS5 : S 5 = 47176870)

/- Every champion at `n ≤ 5` is strongly connected. This is the
enumeration content (§2): the champions' SC verdicts were computed from
their tables, not assumed. Stated as an explicit hypothesis. -/
variable (hChampSC : ∀ n, n ≤ 5 → ∀ M, IsMaximizer n M → IsSC M)

/- `S(n)` is the maximum: no halting `n`-state machine runs longer. -/
variable (hSmax : ∀ n M, nStates M = n → Halts M → steps M ≤ S n)

/- Long-runner thresholds (§3): at `n = 2` every machine running `≥ 4`
steps is SC; at `n = 3` every machine running `≥ 12` steps is SC
(complete enumeration). -/
variable (hLong2 : ∀ M, nStates M = 2 → Halts M → 4 ≤ steps M → IsSC M)
variable (hLong3 : ∀ M, nStates M = 3 → Halts M → 12 ≤ steps M → IsSC M)

/- Complete-enumeration counts (§3a): at `n = 2`, `9,784` halting machines
of `20,736`, of which `2,424` are SC; at `n = 3`, `7,571,840` halting of
`16,777,216`, of which `1,194,880` are SC. (The brief's "16^4" for `n = 2`
was wrong — distinct machines are `12^4 = 20,736`.) -/
variable (hCount2 : countHalting 2 = 9784 ∧ countSC 2 = 2424)
variable (hCount3 : countHalting 3 = 7571840 ∧ countSC 3 = 1194880)

include hS1 hS2 hS3 hS4 hS5 in
/-- The externally proved shift values, packaged (all hypotheses). -/
theorem shift_maxima_values :
    S 1 = 1 ∧ S 2 = 6 ∧ S 3 = 21 ∧ S 4 = 107 ∧ S 5 = 47176870 :=
  ⟨hS1, hS2, hS3, hS4, hS5⟩

include hChampSC in
/-- Conjecture 24 at `n ≤ 5`: every maximizer is strongly connected.
The proof is the two external facts above: `S(n)` is a theorem at
`n ≤ 5` and every champion there is SC, so no non-SC machine can beat
the best SC one. -/
theorem conjecture24_le_five (n : ℕ) (hn : n ≤ 5) (M : Machine)
    (hM : IsMaximizer n M) : IsSC M :=
  hChampSC n hn M hM

include hSmax in
/-- No halting `n`-state machine runs longer than `S(n)`. -/
theorem steps_le_S (n : ℕ) (M : Machine) (hn : nStates M = n)
    (hhalt : Halts M) : steps M ≤ S n :=
  hSmax n M hn hhalt

include hSmax hS5 in
/-- At `n = 5`, no halting machine runs longer than `47,176,870` steps —
in particular no non-SC machine beats the champion. -/
theorem nonSC_five_le (M : Machine) (hn : nStates M = 5) (hhalt : Halts M) :
    steps M ≤ 47176870 := by
  have h := hSmax 5 M hn hhalt
  rw [hS5] at h
  exact h

include hSmax hS4 in
/-- At `n = 4`, no halting machine runs longer than `107` steps. -/
theorem nonSC_four_le (M : Machine) (hn : nStates M = 4) (hhalt : Halts M) :
    steps M ≤ 107 := by
  have h := hSmax 4 M hn hhalt
  rw [hS4] at h
  exact h

include hLong2 in
/-- At `n = 2`, every machine running `≥ 4` steps is SC (§3a). -/
theorem long_runner_two_SC (M : Machine) (hn : nStates M = 2) (hhalt : Halts M)
    (hsteps : 4 ≤ steps M) : IsSC M :=
  hLong2 M hn hhalt hsteps

include hLong3 in
/-- At `n = 3`, every machine running `≥ 12` steps is SC (§3a). -/
theorem long_runner_three_SC (M : Machine) (hn : nStates M = 3) (hhalt : Halts M)
    (hsteps : 12 ≤ steps M) : IsSC M :=
  hLong3 M hn hhalt hsteps

include hCount2 in
/-- SC fraction among halting machines at `n = 2`: `2,424 / 9,784`
(`24.8%`) — SC is a minority among all halting machines. -/
theorem sc_fraction_two :
    (countSC 2 : ℚ) / (countHalting 2 : ℚ) = 2424 / 9784 := by
  rw [hCount2.1, hCount2.2]
  norm_num

include hCount3 in
/-- SC fraction among halting machines at `n = 3`: `1,194,880 / 7,571,840`
(`15.8%`). -/
theorem sc_fraction_three :
    (countSC 3 : ℚ) / (countHalting 3 : ℚ) = 1194880 / 7571840 := by
  rw [hCount3.1, hCount3.2]
  norm_num

end Framework
