
import LeanFormalization.Lifting.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Lifting/Shattering.lean

Single-block shattering for the inner-product gadget `ipGadget`
(`Lifting/Basic.lean`): the per-block splitting lemma and the single-block
pattern realization. Scope is deliberately single-block only — no multi-block
shattering theorem, no entropy factor, no Klauck/Holevo bound.

Index convention: a block has `b + 1` bits, so `b` is the number of tail
positions. Position `0` is the distinguished bit; tail position `j : Fin b`
is the block index `j.succ`. This is the task's "block of b bits" with the
tail indexed by `Fin (b - 1)`, re-indexed so `Fin.succ` does the bookkeeping.
-/

namespace Lifting

/-- Per-block lemma: with `x 0 = true`, the inner-product gadget on a block of
`b + 1` bits is determined by `y 0` and the parity of the tail ANDs. -/
theorem ipGadget_succ {b : ℕ} (x y : QueryInput (b + 1)) (hx : x 0 = true) :
    ipGadget (b + 1) x y = if y 0 = true then
      !decide ((Finset.univ.filter fun j : Fin b => (x j.succ && y j.succ) = true).card % 2 = 1)
    else
      decide ((Finset.univ.filter fun j : Fin b => (x j.succ && y j.succ) = true).card % 2 = 1) := by
  have hcard : (Finset.univ.filter fun i => (x i && y i) = true).card
      = (if y 0 = true then 1 else 0)
        + (Finset.univ.filter fun j : Fin b => (x j.succ && y j.succ) = true).card := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    rw [hx, Bool.true_and]
  have hpar : ∀ t : ℕ, decide ((1 + t) % 2 = 1) = !decide (t % 2 = 1) := by
    intro t
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h1 : (1 + t) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (1 + t) % 2 = 0 := by omega
      simp [h, h0]
  unfold ipGadget
  rw [hcard]
  by_cases hy : y 0 = true
  · rw [ite_eq_left hy, ite_eq_left hy]
    exact hpar _
  · rw [ite_eq_right hy, ite_eq_right hy]
    simp

/-- Single-block pattern realization: every pattern `c` on the `b` tail positions
is realized by the input `x` with `x 0 = true` and `x j.succ = c j`, in the sense
that Bob's column input with a single `1` at position `j.succ` makes the gadget
output exactly `c j`. -/
theorem singleBlock_pattern {b : ℕ} (c : Fin b → Bool) :
    ∃ x : QueryInput (b + 1), x 0 = true ∧
      ∀ j : Fin b, ipGadget (b + 1) x (fun i => decide (i = j.succ)) = c j := by
  have hx0 : Fin.cons (α := fun _ => Bool) true c 0 = true := Fin.cons_zero (α := fun _ => Bool) true c
  have hxs : ∀ j : Fin b, Fin.cons (α := fun _ => Bool) true c j.succ = c j := fun j => Fin.cons_succ (α := fun _ => Bool) true c j
  refine ⟨Fin.cons (α := fun _ => Bool) true c, hx0, fun j => ?_⟩
  cases hcj : c j with
  | false =>
    have hset : (Finset.univ.filter fun i => (Fin.cons (α := fun _ => Bool) true c i && decide (i = j.succ)) = true)
        = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp hi
      have hij : i = j.succ := decide_eq_true_eq.mp h2
      subst hij
      rw [hxs j] at hi
      simp [hcj] at hi
    show decide ((Finset.univ.filter fun i => (Fin.cons (α := fun _ => Bool) true c i && decide (i = j.succ)) = true).card % 2 = 1) = false
    rw [hset]
    simp
  | true =>
    have hset : (Finset.univ.filter fun i => (Fin.cons (α := fun _ => Bool) true c i && decide (i = j.succ)) = true)
        = {j.succ} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp h
        exact decide_eq_true_eq.mp h2
      · intro h
        subst h
        rw [hxs j]
        simp [hcj]
    show decide ((Finset.univ.filter fun i => (Fin.cons (α := fun _ => Bool) true c i && decide (i = j.succ)) = true).card % 2 = 1) = true
    rw [hset]
    simp

end Lifting
