import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# PrimalSpanOneWayLifting.lean
Formalizes algebraic cores of a claimed Constant-Gadget One-Way
Entanglement-Assisted Primal Span-Program Lifting Theorem on masked IP_b^n (b ≥ 2):
1. `quotient_complement_basis_avg_bound`: if b * S_V ≤ S_X and
   S_X - S_V ≤ I_XM - I_V with b ≥ 2 and I_V ≥ 0, then S_V ≤ I_XM / (b - 1).
2. `one_way_primal_span_lifting_chain`: chains hypothesized adversary,
   Holevo–Hellinger, quotient-complement, and Holevo bounds to prove
   (1 - 2 √ε) * (b - 1) * Adv / (2 * C_H) ≤ q.
3. `character_telescoping_parity_identity`: 1 - (-1)^r = 2 * ∑_{a < r} (-1)^a.

Scope: algebraic cores only. Span programs, masked IP, entanglement-assisted
protocols, Holevo information, and the hypothesized bounds are not defined or
proved in this module.
-/

namespace Research.PrimalSpanOneWayLifting

section QuotientComplementAndLiftingChain

/-- Quotient-complement bound: from b * S_V ≤ S_X and
    S_X - S_V ≤ I_XM - I_V, with b ≥ 2 and I_V ≥ 0,
    we obtain S_V ≤ I_XM / (b - 1). -/
theorem quotient_complement_basis_avg_bound {b S_V S_X I_XM I_V : ℝ}
    (hb : 2 ≤ b) (hIV : 0 ≤ I_V)
    (hbasis : b * S_V ≤ S_X)
    (hcomp : S_X - S_V ≤ I_XM - I_V) :
    S_V ≤ I_XM / (b - 1) := by
  have hbm1 : 0 < b - 1 := by linarith
  rw [le_div_iff₀ hbm1]
  nlinarith

/-- Chained lifting inequality from hypothesized adversary, Holevo–Hellinger,
    quotient-complement, and Holevo bounds. -/
theorem one_way_primal_span_lifting_chain {b s_eps Adv W_span C_H S_V S_X I_XM I_V q : ℝ}
    (hb : 2 ≤ b) (hCH : 0 < C_H) (hIV : 0 ≤ I_V)
    (hadv : (1 - 2 * s_eps) * Adv ≤ W_span)
    (hHH : W_span ≤ C_H * S_V)
    (hbasis : b * S_V ≤ S_X)
    (hcomp : S_X - S_V ≤ I_XM - I_V)
    (hhol : I_XM ≤ 2 * q) :
    (1 - 2 * s_eps) * (b - 1) * Adv / (2 * C_H) ≤ q := by
  have hSV : S_V ≤ I_XM / (b - 1) :=
    quotient_complement_basis_avg_bound hb hIV hbasis hcomp
  have hbm1 : 0 < b - 1 := by linarith
  have h1 : (b - 1) * S_V ≤ I_XM := by
    have h := (le_div_iff₀ hbm1).mp hSV
    linarith
  have h2 : (b - 1) * S_V ≤ 2 * q := le_trans h1 hhol
  have h3 : (1 - 2 * s_eps) * Adv ≤ C_H * S_V := le_trans hadv hHH
  have h4 : (1 - 2 * s_eps) * (b - 1) * Adv ≤ C_H * ((b - 1) * S_V) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hbm1)
    linarith
  have h5 : C_H * ((b - 1) * S_V) ≤ C_H * (2 * q) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt hCH)
  rw [div_le_iff₀ (by positivity : 0 < 2 * C_H)]
  nlinarith

end QuotientComplementAndLiftingChain

section CharacterTelescoping

/-- Telescoping parity identity: 1 - (-1)^r = 2 * ∑_{a ∈ range r} (-1)^a. -/
theorem character_telescoping_parity_identity (r : ℕ) :
    1 - (-1 : ℝ) ^ r = 2 * ∑ a ∈ Finset.range r, (-1 : ℝ) ^ a := by
  induction r with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    ring

end CharacterTelescoping

end Research.PrimalSpanOneWayLifting
