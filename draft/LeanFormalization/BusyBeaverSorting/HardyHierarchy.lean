import Mathlib.Tactic

/-!
# Hardy hierarchy below `ω ^ ω` — BACKLOG ranks 21 and 102

Sources:
* `busy-beaver/analysis-busy-beaver-ai-factories.md`, §5 (Hardy core of the B3
  ordinal machine; certified totals, symbolic boundary at `ω²`).
* `busy-beaver/analysis-busy-beaver-factories-bb15plus.md`, §3 (WS-B3 ordinal
  machine; `H(ω², 2) = 13` vs the BB(15) bar `H(ω·2, 2) = 9`,
  `H(ω², 3) = 36` vs `12`).

## First missing lemma / framework

Mathlib's ordinal library (`Ordinal`) does not contain Cantor normal forms
below `ω ^ ω` as a computable datatype, nor the Hardy hierarchy `H(α, n)`
with its fundamental sequences. The framework below is therefore built
from scratch on `List (ℕ × ℕ)` (exponent–coefficient pairs, highest term
first), and the hierarchy itself is carried as an explicit hypothesis
(`HardyData`): a function `H` satisfying the one-step recursion equations.
Proving that such an `H` exists — well-founded recursion on the well-order
`<` on Cantor normal forms below `ω ^ ω` — is the first missing lemma.

## Status of the values

* The closed forms `H(ω·b + c, n) = c + (2^b - 1)(n + c + 1)` and
  `H(ω², n) = (n + 2)·2^n - n - 1` are stated as theorems with `sorry`
  (step 2: prove by induction on the strip/pass structure).
* The concrete values `H(ω², 2) = 13`, `H(ω², 3) = 36` and the bar
  comparison are proved from the closed forms (no `sorry`).
* `H(ω³, 1) = 14`, `H(ω³, 2) = 22,539,988,369,405`,
  `H(ω⁴, 1) = 22,539,988,369,406` are stated with `sorry` (step 2: unfold
  the recursion / replay the certified phase chains; the `ω³, 2` identity
  is already a core-Lean data item elsewhere, here it is the same identity
  inside the ordinal framework).

## Conventions and corrections (from the source note)

* A Hardy round is a successor round (lowest term `(0, c)`: decrement `c`,
  `n ↦ n + 1`) or a limit round (lowest term `(e, c)`, `e ≥ 1`: replace it
  by `(e, c - 1)` followed by `(e - 1, n)`, `n ↦ n + 1`). One round costs 1;
  `H(α, n)` is the number of rounds. The fundamental sequence is
  `(ω^e · m)[n] = ω^e · (m - 1) + ω^{e - 1} · n`.
* Notation correction from the source: in the formulas below `ω·b` means
  `b` copies of `ω`, NOT `ω ^ b`. The power reading is refuted by
  `H(ω², 2) = 13 ≠ 3 · (2 + 1) = 9`.
* The abstract Hardy process halts unconditionally (well-ordering); the
  B3 Turing machine's halting is CONDITIONAL (copy-shuttle restore pass
  sketched, not tabulated). No `S(15)` bound follows from anything here.
* The symbolic boundary is exactly `ω²`: at `ω²` the pass count is
  symbolic (`1 + 2n` phases) and strip bounds double (`n ↦ 2n + 1`).
  `H(ω³, 3)` and `H(ω⁴, 2)` need `> 10^30` phases — out of reach in
  practice, recorded here as a comment, not a theorem. Likewise the
  B3 open case `H(ω²·2 + ω·3 + 5, 2)` needs `> 10^21` phases; only its
  closed form is known, not a certified total.
-/

/-- Cantor normal form below `ω ^ ω`: a list of `(exponent, coefficient)`
pairs, highest term first. Coefficients are `≥ 1` in a valid form; this
is not enforced by the type (validity is a side condition where needed). -/
abbrev CNF := List (ℕ × ℕ)

/-- One Hardy round: `(α, n) ↦ (α', n + 1)`, where `α'` is `α` with its
lowest term stepped. Successor round: lowest term `(0, c)` becomes
`(0, c - 1)` (dropped if `c = 1`). Limit round: lowest term `(e, c)`
with `e ≥ 1` becomes `(e, c - 1)` (dropped if `c = 1`) followed by
`(e - 1, n)`. On the empty ordinal the process is already finished. -/
def hardyStep (p : CNF × ℕ) : CNF × ℕ :=
  match p.1.getLast? with
  | none => ([], p.2)
  | some (0, c) =>
      (if c ≤ 1 then p.1.dropLast else p.1.dropLast ++ [(0, c - 1)], p.2 + 1)
  | some (e, c) =>
      -- The fundamental sequence is `(ω^e · c)[n] = ω^e · (c - 1) +
      -- ω^(e-1) · n`; when `n = 0` the second term is `0`, so no
      -- `(e - 1, 0)` term is appended. (As first written, the term
      -- was appended unconditionally, creating an invalid CNF with
      -- coefficient `0`; that made `H(ω², 0) = 3` instead of `1` and
      -- broke the closed forms at `n = 0`. The `n ≥ 1` behaviour is
      -- unchanged.)
      (p.1.dropLast ++ (if c ≤ 1 then [] else [(e, c - 1)]) ++
        (if p.2 = 0 then [] else [(e - 1, p.2)]),
        p.2 + 1)

/-- The Hardy hierarchy, as an explicit hypothesis: a total function `H`
satisfying the one-step recursion. Existence of such an `H` (termination
by descent in the well-order on Cantor normal forms below `ω ^ ω`) is
the first missing lemma; it is NOT proved here. -/
structure HardyData where
  H : CNF → ℕ → ℕ
  H_empty : ∀ n, H [] n = 0
  H_step : ∀ α n, α ≠ [] → H α n = 1 + H (hardyStep (α, n)).1 (n + 1)

/-- `ω` as a Cantor normal form. -/
def omegaCNF : CNF := [(1, 1)]

/-- `ω · b` (`b` copies of `ω`), as a Cantor normal form. -/
def omegaTimes (b : ℕ) : CNF := [(1, b)]

/-- `ω ^ 2` as a Cantor normal form. -/
def omegaSq : CNF := [(2, 1)]

/-- `ω ^ 3` as a Cantor normal form. -/
def omegaCub : CNF := [(3, 1)]

/-- `ω ^ 4` as a Cantor normal form. -/
def omegaPow4 : CNF := [(4, 1)]

/-- A successor step on the lowest term `(0, 1)`: it is deleted. -/
theorem hardyStep_succ_one (pre : CNF) (n : ℕ) :
    hardyStep (pre ++ [(0, 1)], n) = (pre, n + 1) := by
  simp [hardyStep, List.getLast?_append]

/-- A successor step on the lowest term `(0, k + 1)` with `k ≥ 1`:
it is decremented to `(0, k)`. -/
theorem hardyStep_succ (pre : CNF) (k n : ℕ) (hk : 1 ≤ k) :
    hardyStep (pre ++ [(0, k + 1)], n) = (pre ++ [(0, k)], n + 1) := by
  have h1 : ¬ (k + 1 ≤ 1) := by omega
  simp [hardyStep, List.getLast?_append, h1]

/-- A strip of successor rounds: `c` rounds on the lowest term `(0, c)`
(with `c ≥ 1`) delete the term and advance `n` by `c`, whatever the
prefix `pre` is. -/
theorem hardy_strip (h : HardyData) (pre : CNF) (c n : ℕ) (hc : 1 ≤ c) :
    h.H (pre ++ [(0, c)]) n = c + h.H pre (n + c) := by
  induction c generalizing n with
  | zero =>
    omega
  | succ c ih =>
    cases c with
    | zero =>
      rw [h.H_step (pre ++ [(0, 1)]) n (by simp), hardyStep_succ_one]
    | succ c' =>
      have ih' := ih (n + 1) (by omega : 1 ≤ c' + 1)
      rw [h.H_step (pre ++ [(0, c' + 1 + 1)]) n (by simp),
        hardyStep_succ pre (c' + 1) n (by omega)]
      show 1 + h.H (pre ++ [(0, c' + 1)]) (n + 1) =
        c' + 1 + 1 + h.H pre (n + (c' + 1 + 1))
      rw [ih']
      have harg : n + 1 + (c' + 1) = n + (c' + 1 + 1) := by omega
      rw [harg]
      omega

/-- The one limit round on `ω`: `(ω)[n] = ω^0 · n`. -/
theorem hardyStep_omega (n : ℕ) :
    hardyStep (omegaCNF, n) = ((if n = 0 then [] else [(0, n)]), n + 1) := by
  simp [hardyStep, omegaCNF]

/-- `H(ω, n) = n + 1` (source §5.2, chain `Hw`: one limit round, then a
strip of `n` successor rounds). -/
theorem hardy_omega (h : HardyData) (n : ℕ) : h.H omegaCNF n = n + 1 := by
  rw [h.H_step omegaCNF n (by simp [omegaCNF]), hardyStep_omega]
  show 1 + h.H (if n = 0 then [] else [(0, n)]) (n + 1) = n + 1
  by_cases hn : n = 0
  · subst hn
    simp [h.H_empty]
  · rw [ite_eq_right hn]
    have hstrip : h.H [(0, n)] (n + 1) = n := by
      have h2 := hardy_strip h [] n (n + 1) (by omega)
      simpa [h.H_empty] using h2
    rw [hstrip]
    omega

/-- The limit round on `[(1, b + 2)]` at `n = 0`: the `(0, 0)` term is
dropped (see the note on `hardyStep`). -/
theorem hardyStep_omegaTimes_zero (b : ℕ) :
    hardyStep ([(1, b + 2)], 0) = ([(1, b + 1)], 1) := by
  simp [hardyStep, show ¬ (b + 2 ≤ 1) by omega]

/-- The limit round on `[(1, b + 2)]` at `n ≥ 1`. -/
theorem hardyStep_omegaTimes_pos (b n : ℕ) (hn : 1 ≤ n) :
    hardyStep ([(1, b + 2)], n) = ([(1, b + 1), (0, n)], n + 1) := by
  simp [hardyStep, show ¬ (b + 2 ≤ 1) by omega, show ¬ (n = 0) by omega]

theorem hardy_omega_times_aux (h : HardyData) : ∀ (b n : ℕ),
    h.H [(1, b + 1)] n = (2 ^ (b + 1) - 1) * (n + 1) := by
  intro b
  induction b with
  | zero =>
    intro n
    show h.H omegaCNF n = (2 ^ (0 + 1) - 1) * (n + 1)
    rw [hardy_omega h n]
    norm_num
  | succ b ih =>
    intro n
    rw [h.H_step [(1, b + 2)] n (by simp)]
    by_cases hn : n = 0
    · subst hn
      rw [hardyStep_omegaTimes_zero]
      show 1 + h.H [(1, b + 1)] 1 = (2 ^ (b + 2) - 1) * (0 + 1)
      rw [ih 1]
      have hP : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      omega
    · have hn1 : 1 ≤ n := by omega
      rw [hardyStep_omegaTimes_pos b n hn1]
      show 1 + h.H ([(1, b + 1)] ++ [(0, n)]) (n + 1) =
        (2 ^ (b + 2) - 1) * (n + 1)
      rw [hardy_strip h [(1, b + 1)] n (n + 1) hn1, ih (n + 1 + n)]
      have hP : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub : 2 * 2 ^ (b + 1) - 1 = 2 * (2 ^ (b + 1) - 1) + 1 := by omega
      have hmul : (n + 1 + n) + 1 = 2 * (n + 1) := by omega
      rw [h2, hsub, hmul]
      ring

/-- `H(ω·b, n) = (2^b - 1)(n + 1)` (source §5.2; `b = 1` gives
`H(ω, n) = n + 1`, `b = 2` gives `H(ω·2, n) = 3n + 3`, `b = 3` gives
`H(ω·3, n) = 7n + 7`). -/
theorem hardy_omega_times (h : HardyData) (b n : ℕ) (hb : 1 ≤ b) :
    h.H (omegaTimes b) n = (2 ^ b - 1) * (n + 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  exact hardy_omega_times_aux h b' n

/-- General form `H(ω·b + c, n) = c + (2^b - 1)(n + c + 1)` (source §5.2,
proved in the note from rules R1–R4 by induction on the passes). -/
theorem hardy_omega_times_add (h : HardyData) (b c n : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    h.H [(1, b), (0, c)] n = c + (2 ^ b - 1) * (n + c + 1) := by
  show h.H ([(1, b)] ++ [(0, c)]) n = c + (2 ^ b - 1) * (n + c + 1)
  rw [hardy_strip h [(1, b)] c n hc]
  congr 1
  show h.H (omegaTimes b) (n + c) = (2 ^ b - 1) * (n + c + 1)
  rw [hardy_omega_times h b (n + c) hb]

/-- Closed form `H(ω², n) = (n + 2)·2^n - n - 1` (source §5.2; verified by
round-level simulation for `n = 0..8`, proved by the strip recurrence
`H(ω², n) = 1 + H(ω·n, n + 1) = 1 + (2^n - 1)(n + 2)`).
Note: the coordinator's quadratic formula `7n² - 12n + 9` is FALSE (fails
first at `n = 4`: `91` vs `73`). -/
theorem hardy_omegaSq_closed (h : HardyData) (n : ℕ) :
    h.H omegaSq n = (n + 2) * 2 ^ n - n - 1 := by
  by_cases hn : n = 0
  · subst hn
    rw [h.H_step omegaSq 0 (by simp [omegaSq])]
    show 1 + h.H [] 1 = (0 + 2) * 2 ^ 0 - 0 - 1
    simp [h.H_empty]
  · have hn1 : 1 ≤ n := by omega
    rw [h.H_step omegaSq n (by simp [omegaSq])]
    have hstep : hardyStep (omegaSq, n) = ([(1, n)], n + 1) := by
      simp [hardyStep, omegaSq, show ¬ (n = 0) by omega]
    rw [hstep]
    show 1 + h.H (omegaTimes n) (n + 1) = (n + 2) * 2 ^ n - n - 1
    rw [hardy_omega_times h n (n + 1) hn1]
    have hP : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hmul : (2 ^ n - 1) * ((n + 1) + 1) = (n + 2) * 2 ^ n - (n + 2) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ n) ((n + 1) + 1)]
    rw [hmul]
    have hQ : n + 2 ≤ (n + 2) * 2 ^ n :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega

/-- `H(ω², 0) = 1`. -/
theorem hardy_omegaSq_zero (h : HardyData) : h.H omegaSq 0 = 1 := by
  rw [hardy_omegaSq_closed]; norm_num

/-- `H(ω², 1) = 4`. -/
theorem hardy_omegaSq_one (h : HardyData) : h.H omegaSq 1 = 4 := by
  rw [hardy_omegaSq_closed]; norm_num

/-- `H(ω², 2) = 13` (rank 102). -/
theorem hardy_omegaSq_two (h : HardyData) : h.H omegaSq 2 = 13 := by
  rw [hardy_omegaSq_closed]; norm_num

/-- `H(ω², 3) = 36` (rank 102). -/
theorem hardy_omegaSq_three (h : HardyData) : h.H omegaSq 3 = 36 := by
  rw [hardy_omegaSq_closed]; norm_num

/-- `H(ω², 4) = 91`. -/
theorem hardy_omegaSq_four (h : HardyData) : h.H omegaSq 4 = 91 := by
  rw [hardy_omegaSq_closed]; norm_num

/-- `H(ω², 5) = 218`. -/
theorem hardy_omegaSq_five (h : HardyData) : h.H omegaSq 5 = 218 := by
  rw [hardy_omegaSq_closed]; norm_num

/-- `H(ω², n)` for `n = 0..5`: `1, 4, 13, 36, 91, 218` (source §5.2). -/
theorem hardy_omegaSq_values (h : HardyData) :
    h.H omegaSq 0 = 1 ∧ h.H omegaSq 1 = 4 ∧ h.H omegaSq 2 = 13 ∧
      h.H omegaSq 3 = 36 ∧ h.H omegaSq 4 = 91 ∧ h.H omegaSq 5 = 218 :=
  ⟨hardy_omegaSq_zero h, hardy_omegaSq_one h, hardy_omegaSq_two h,
    hardy_omegaSq_three h, hardy_omegaSq_four h, hardy_omegaSq_five h⟩

/-- `H(ω·2, 2) = 9` (the BB(15) bar at `n = 2`). -/
theorem hardy_omegaTimes_two_two (h : HardyData) : h.H (omegaTimes 2) 2 = 9 := by
  rw [hardy_omega_times h 2 2 (by norm_num)]; norm_num

/-- `H(ω·2, 3) = 12` (the BB(15) bar at `n = 3`). -/
theorem hardy_omegaTimes_two_three (h : HardyData) : h.H (omegaTimes 2) 3 = 12 := by
  rw [hardy_omega_times h 2 3 (by norm_num)]; norm_num

/-- Rank 102 bar comparison: `H(ω², 2) = 13` beats the BB(15) bar
`H(ω·2, 2) = 9`, and `H(ω², 3) = 36` beats `12` (source bb15plus §3). -/
theorem hardy_bar (h : HardyData) :
    h.H omegaSq 2 = 13 ∧ h.H (omegaTimes 2) 2 = 9 ∧
      h.H omegaSq 3 = 36 ∧ h.H (omegaTimes 2) 3 = 12 :=
  ⟨hardy_omegaSq_two h, hardy_omegaTimes_two_two h,
    hardy_omegaSq_three h, hardy_omegaTimes_two_three h⟩

/-- `H(ω·2 + 3, 2) = 21` (source §5.2, chain `Hw2p3n2`). -/
theorem hardy_omegaTimes_add_example (h : HardyData) :
    h.H [(1, 2), (0, 3)] 2 = 21 := by
  rw [hardy_omega_times_add h 2 3 2 (by norm_num) (by norm_num)]; norm_num

/-- `H(ω³, 1) = 14` (source §5.2, chain `Hw3n1`: 6 phases). -/
theorem hardy_omegaCub_one (h : HardyData) : h.H omegaCub 1 = 14 := by
  rw [h.H_step omegaCub 1 (by simp [omegaCub])]
  have hstep : hardyStep (omegaCub, 1) = ([(2, 1)], 2) := by
    simp [hardyStep, omegaCub]
  rw [hstep]
  show 1 + h.H omegaSq 2 = 14
  rw [hardy_omegaSq_closed h 2]
  norm_num

/-- The `ω²·(c+1)` pass structure: starting from `[(2, 1), (1, c + 1)]`,
each limit round plus its successor strip doubles the counter
(`m ↦ 2m + 1`), so after `c + 1` passes the counter is
`2^(c+1) * (m + 1) - 1` and the passes cost `(m + 1) * (2^(c+1) - 1)`
rounds in total, leaving `H(ω², ·)` at the final counter. -/
theorem hardy_omegaSq_times_aux (h : HardyData) : ∀ (c m : ℕ),
    h.H [(2, 1), (1, c + 1)] m = (m + 1) * (2 ^ (c + 1) - 1) +
      h.H [(2, 1)] (2 ^ (c + 1) * (m + 1) - 1) := by
  intro c
  induction c with
  | zero =>
    intro m
    rw [h.H_step [(2, 1), (1, 1)] m (by simp)]
    by_cases hm : m = 0
    · subst hm
      have hstep : hardyStep ([(2, 1), (1, 1)], 0) = ([(2, 1)], 1) := by
        simp [hardyStep]
      rw [hstep]
      show 1 + h.H omegaSq 1 =
        (0 + 1) * (2 ^ (0 + 1) - 1) + h.H omegaSq (2 ^ (0 + 1) * (0 + 1) - 1)
      have harg0 : 2 ^ (0 + 1) * (0 + 1) - 1 = 1 := rfl
      rw [harg0, hardy_omegaSq_closed h 1]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hstep : hardyStep ([(2, 1), (1, 1)], m) =
          ([(2, 1), (0, m)], m + 1) := by
        simp [hardyStep, show ¬ (m = 0) by omega]
      rw [hstep]
      show 1 + h.H ([(2, 1)] ++ [(0, m)]) (m + 1) =
        (m + 1) * (2 ^ (0 + 1) - 1) + h.H [(2, 1)] (2 ^ (0 + 1) * (m + 1) - 1)
      rw [hardy_strip h [(2, 1)] m (m + 1) hm1]
      have harg : 2 ^ (0 + 1) * (m + 1) - 1 = (m + 1) + m := by
        have h2 : (2 : ℕ) ^ (0 + 1) = 2 := rfl
        rw [h2]
        omega
      rw [harg]
      have h3 : 2 ^ (0 + 1) - 1 = 1 := rfl
      rw [h3]
      omega
  | succ c ih =>
    intro m
    rw [h.H_step [(2, 1), (1, c + 2)] m (by simp)]
    by_cases hm : m = 0
    · subst hm
      have hstep : hardyStep ([(2, 1), (1, c + 2)], 0) =
          ([(2, 1), (1, c + 1)], 1) := by
        simp [hardyStep, show ¬ (c + 2 ≤ 1) by omega]
      rw [hstep]
      show 1 + h.H [(2, 1), (1, c + 1)] 1 =
        (0 + 1) * (2 ^ (c + 2) - 1) +
          h.H [(2, 1)] (2 ^ (c + 2) * (0 + 1) - 1)
      rw [ih 1]
      have hP : 1 ≤ 2 ^ (c + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have harg : 2 ^ (c + 1) * (1 + 1) - 1 = 2 ^ (c + 2) * (0 + 1) - 1 := by
        rw [h2]
        omega
      rw [harg, h2]
      omega
    · have hm1 : 1 ≤ m := by omega
      have hstep : hardyStep ([(2, 1), (1, c + 2)], m) =
          ([(2, 1), (1, c + 1), (0, m)], m + 1) := by
        simp [hardyStep, show ¬ (c + 2 ≤ 1) by omega, show ¬ (m = 0) by omega]
      rw [hstep]
      show 1 + h.H ([(2, 1), (1, c + 1)] ++ [(0, m)]) (m + 1) =
        (m + 1) * (2 ^ (c + 2) - 1) +
          h.H [(2, 1)] (2 ^ (c + 2) * (m + 1) - 1)
      rw [hardy_strip h [(2, 1), (1, c + 1)] m (m + 1) hm1, ih (m + 1 + m)]
      have hP : 1 ≤ 2 ^ (c + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : (m + 1 + m) + 1 = 2 * (m + 1) := by omega
      have harg : 2 ^ (c + 1) * (2 * (m + 1)) - 1 = 2 ^ (c + 2) * (m + 1) - 1 := by
        rw [h2]
        congr 1
        ring
      rw [hmul, harg, h2]
      have hsub : 2 * 2 ^ (c + 1) - 1 = 2 * (2 ^ (c + 1) - 1) + 1 := by omega
      rw [hsub]
      ring

/-- `H(ω³, 2) = 22,539,988,369,405` (source §5.2, chain `Hw3n2`: 87 phases,
last strip alone 11,269,994,184,703 rounds). This identity is already a
core-Lean data item elsewhere; here it is the same identity inside the
ordinal framework. -/
theorem hardy_omegaCub_two (h : HardyData) : h.H omegaCub 2 = 22539988369405 := by
  rw [h.H_step omegaCub 2 (by simp [omegaCub])]
  have hstep1 : hardyStep (omegaCub, 2) = ([(2, 2)], 3) := by
    simp [hardyStep, omegaCub]
  rw [hstep1]
  show 1 + h.H [(2, 2)] 3 = 22539988369405
  rw [h.H_step [(2, 2)] 3 (by simp)]
  have hstep2 : hardyStep ([(2, 2)], 3) = ([(2, 1), (1, 3)], 4) := by
    simp [hardyStep]
  rw [hstep2]
  show 1 + (1 + h.H [(2, 1), (1, 3)] 4) = 22539988369405
  rw [hardy_omegaSq_times_aux h 2 4]
  have h39 : 2 ^ 3 * (4 + 1) - 1 = 39 := by norm_num
  rw [h39]
  show 1 + (1 + ((4 + 1) * (2 ^ 3 - 1) + h.H omegaSq 39)) = 22539988369405
  rw [hardy_omegaSq_closed h 39]
  norm_num

/-- `H(ω⁴, 1) = 22,539,988,369,406` (source §5.2, chain `Hw4n1`: 88 phases:
lim4, then the `H(ω³, 2)` chain). -/
theorem hardy_omegaPow4_one (h : HardyData) : h.H omegaPow4 1 = 22539988369406 := by
  rw [h.H_step omegaPow4 1 (by simp [omegaPow4])]
  have hstep : hardyStep (omegaPow4, 1) = ([(3, 1)], 2) := by
    simp [hardyStep, omegaPow4]
  rw [hstep]
  show 1 + h.H omegaCub 2 = 22539988369406
  rw [hardy_omegaCub_two h]
