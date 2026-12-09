import Mathlib.Tactic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Factorial.Basic

open Asymptotics Filter
open scoped Nat

/-!
# Bozo sort is faster than bogo sort — BACKLOG rank 83

Source: `sorting-badness/analysis-sorting-how-bad.md`, §§1–2.

Swapping two random elements until sorted needs `Θ(n!)` swaps against
bogo's `Θ(n·n!)` total work — bozo is faster than bogo by a factor `n`.
Exact small values by rational Markov-chain arithmetic: `n = 3: 9/2`,
`n = 4: 99/4` (averaged over all starting permutations). For comparison,
bogo has `E[comparisons] ~ (e-1)·n!` and `E[swaps] = (n-1)·n!`.

## First missing lemma / framework

The random-walk / representation theory of `Sₙ` input
(Flatto–Odlyzko–Wales 1985, via Gruber Thm 11), plus Mathlib asymptotics
(`Asymptotics.IsTheta`, `IsLittleO`) applied to it. The
Flatto–Odlyzko–Wales theorem is carried as the explicit hypothesis
`hFOW`; the representation-theoretic proof is NOT reproduced here.
(Per the source note, Flatto–Odlyzko–Wales was not read in full.)

## What `Θ` / `o` mean here

`f =Θ[atTop] g` is Mathlib's `Asymptotics.IsTheta f g atTop` and
`f =o[atTop] g` is `Asymptotics.IsLittleO f g atTop`, both with the
`atTop` filter on `ℕ`. Expectations are real-valued functions of `n`.

## Open (comment, NOT a theorem)

The comparisons bound `Θ(n!)` for bozo sort is Gruber's Conjecture 13,
still open. It is recorded here as a comment only and is NOT stated as a
theorem.
-/

/-- Flatto–Odlyzko–Wales (1985), via Gruber Thm 11, as an explicit
hypothesis: the expected number of swaps of bozo sort satisfies
`E[swaps] = n! + 2(n-2)! + o((n-2)!)`. `E_bozo` is the expected-swap
function; its existence as the expectation of the bozo-swap-count
random variable (a Markov chain on `Sₙ`) is part of the assumed
probabilistic framework. -/
theorem bozo_theta
    (E_bozo : ℕ → ℝ)
    (hFOW : (fun n => E_bozo n - ((n ! : ℝ) + 2 * ((n - 2)! : ℝ))) =o[atTop]
      fun n => (((n - 2)! : ℝ))) :
    E_bozo =Θ[atTop] fun n => (n ! : ℝ) := by
  -- First: `(n - 2)! = o(n!)`, since `n! = n * (n - 1) * (n - 2)!` for `n ≥ 2`.
  have hsmall : (fun n => (((n - 2)! : ℕ) : ℝ)) =o[atTop]
      fun n => ((n ! : ℕ) : ℝ) := by
    rw [isLittleO_iff_nat_mul_le']
    intro m
    filter_upwards [eventually_ge_atTop (m + 2)] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk : m ≤ k := by omega
    have h1 : (k + 2)! = (k + 2) * (k + 1)! := Nat.factorial_succ (k + 1)
    have h2 : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
    have hleN : m * k ! ≤ (k + 2)! := by
      rw [h1, h2]
      calc m * k ! ≤ ((k + 2) * (k + 1)) * k ! :=
            Nat.mul_le_mul_right _ (by nlinarith [hk])
        _ = (k + 2) * ((k + 1) * k !) := by ring
    have hsub : k + 2 - 2 = k := by omega
    have e1 : ‖(((k ! : ℕ) : ℝ))‖ = (((k ! : ℕ) : ℝ)) :=
      Real.norm_of_nonneg (by positivity)
    have e2 : ‖(((k + 2)! : ℕ) : ℝ)‖ = (((k + 2)! : ℕ) : ℝ) :=
      Real.norm_of_nonneg (by positivity)
    rw [hsub]
    rw [e1, e2]
    exact_mod_cast hleN
  -- Hence `n! + 2 * (n - 2)! =Θ n!`.
  have h2small : (fun n => (2 : ℝ) * (((n - 2)! : ℕ) : ℝ)) =o[atTop]
      fun n => ((n ! : ℕ) : ℝ) := hsmall.const_mul_left 2
  have hbase : (fun n => ((n ! : ℕ) : ℝ) + 2 * (((n - 2)! : ℕ) : ℝ)) =Θ[atTop]
      fun n => ((n ! : ℕ) : ℝ) :=
    (isTheta_refl (fun n => ((n ! : ℕ) : ℝ)) atTop).add_isLittleO h2small
  -- The difference `E_bozo - (n! + 2(n-2)!)` is also `o(n!)`, so adding it
  -- to the base does not change the `Θ`-class.
  have hdiff : (fun n => E_bozo n - ((n ! : ℝ) + 2 * (((n - 2)! : ℕ) : ℝ)))
      =o[atTop] fun n => ((n ! : ℕ) : ℝ) := hFOW.trans hsmall
  have hsum := hbase.add_isLittleO hdiff
  have hEq : E_bozo = (fun n => ((n ! : ℕ) : ℝ) + 2 * (((n - 2)! : ℕ) : ℝ)) +
      (fun n => E_bozo n - (((n ! : ℕ) : ℝ) + 2 * (((n - 2)! : ℕ) : ℝ))) := by
    funext n
    simp only [Pi.add_apply]
    ring
  rw [hEq]
  exact hsum

/-- Bozo is faster than bogo by a factor `n`: bozo needs `Θ(n!)` swaps
against bogo's `Θ(n·n!)` total work (source §2). Bogo's `Θ(n·n!)`
total work is the explicit hypothesis `hBogo`. -/
theorem bozo_faster_than_bogo
    (E_bozo E_bogo_work : ℕ → ℝ)
    (hFOW : (fun n => E_bozo n - ((n ! : ℝ) + 2 * ((n - 2)! : ℝ))) =o[atTop]
      fun n => (((n - 2)! : ℝ)))
    (hBogo : E_bogo_work =Θ[atTop] fun n => (n : ℝ) * n !) :
    E_bozo =o[atTop] E_bogo_work := by
  have htheta := bozo_theta E_bozo hFOW
  -- `n! = o(n * n!)`, since `m * n! ≤ n * n!` eventually (for `n ≥ m`).
  have h1 : (fun n => ((n ! : ℕ) : ℝ)) =o[atTop]
      fun n => (n : ℝ) * ((n ! : ℕ) : ℝ) := by
    rw [isLittleO_iff_nat_mul_le']
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    have e1 : ‖(((n ! : ℕ) : ℝ))‖ = ((n ! : ℕ) : ℝ) :=
      Real.norm_of_nonneg (by positivity)
    have e2 : ‖((n : ℝ) * ((n ! : ℕ) : ℝ))‖ = (n : ℝ) * ((n ! : ℕ) : ℝ) :=
      Real.norm_of_nonneg (by positivity)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  -- Chain: `E_bozo =Θ n! =o n * n! =Θ E_bogo_work`.
  exact (htheta.trans_isLittleO h1).trans_isTheta hBogo.symm

/-- Exact small value at `n = 3`: `E[swaps] = 9/2` (source §2). The
rational Markov-chain computation is the explicit hypothesis `hSmall`. -/
theorem bozo_three
    (E_bozo : ℕ → ℝ)
    (hSmall : E_bozo 3 = 9 / 2 ∧ E_bozo 4 = 99 / 4) :
    E_bozo 3 = 9 / 2 :=
  hSmall.1

/-- Exact small value at `n = 4`: `E[swaps] = 99/4` (source §2). -/
theorem bozo_four
    (E_bozo : ℕ → ℝ)
    (hSmall : E_bozo 3 = 9 / 2 ∧ E_bozo 4 = 99 / 4) :
    E_bozo 4 = 99 / 4 :=
  hSmall.2
