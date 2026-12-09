import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

/-!
# GeneralLiftingAndQM.lean
Formalizes three load-bearing algebraic cores linking quantum foundations to general lifting:
1. `adversary_connes_telescope_lb`: Shared Lipschitz-dual core of Connes distance & adversary.
2. `variational_partial_trace_monotone`: Abstract core of Yao–Zhou's partial-trace monotonicity.
3. `qic_round_message_balance`: √(c * n) ≤ max r (c * n / r).
-/

namespace Research.GeneralLiftingAndQM

section ConnesAdversaryTelescope

theorem telescope_abs_le (x : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (T : ℕ)
    (hstep : ∀ k < T, |x (k + 1) - x k| ≤ δ) :
    |x T - x 0| ≤ (T : ℝ) * δ := by
  induction T with
  | zero =>
    simp
  | succ m ih =>
    have hm : |x m - x 0| ≤ (m : ℝ) * δ :=
      ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast : |x (m + 1) - x m| ≤ δ := hstep m (Nat.lt_succ_self m)
    have htri : |x (m + 1) - x 0| ≤ |x (m + 1) - x m| + |x m - x 0| := by
      have hrew : x (m + 1) - x 0 = (x (m + 1) - x m) + (x m - x 0) := by ring
      rw [hrew]
      exact abs_add_le _ _
    push_cast
    linarith

theorem adversary_connes_telescope_lb (x : ℕ → ℝ) {δ Δ : ℝ} (T : ℕ)
    (hδ : 0 < δ) (hstep : ∀ k < T, |x (k + 1) - x k| ≤ δ)
    (hsep : Δ ≤ |x T - x 0|) :
    Δ / δ ≤ (T : ℝ) := by
  have htel := telescope_abs_le x (le_of_lt hδ) T hstep
  exact (div_le_iff₀ hδ).mpr (le_trans hsep htel)

end ConnesAdversaryTelescope

section VariationalPartialTrace

theorem variational_partial_trace_monotone {α : Type*} (φ : α → ℝ) {S S' : Set α}
    (hsub : S' ⊆ S) (hne : S'.Nonempty) (hbdd : BddAbove (φ '' S)) :
    sSup (φ '' S') ≤ sSup (φ '' S) := by
  apply csSup_le_csSup hbdd (hne.image φ)
  exact Set.image_mono hsub

end VariationalPartialTrace

section QIC_RoundBalance

theorem qic_round_message_balance {r c n : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hn : 0 ≤ n) :
    Real.sqrt (c * n) ≤ max r (c * n / r) := by
  have hcn : 0 ≤ c * n := mul_nonneg hc hn
  by_cases h : Real.sqrt (c * n) ≤ r
  · exact le_trans h (le_max_left _ _)
  · push_neg at h
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ hr]
    have hsq : Real.sqrt (c * n) * r ≤ Real.sqrt (c * n) * Real.sqrt (c * n) :=
      mul_le_mul_of_nonneg_left (le_of_lt h) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt hcn] at hsq

end QIC_RoundBalance

-- Related external results (not assumed by any theorem in this file):
--   ABDK_2021_AdversaryLifting
--   YaoZhou_2026_InfoPotential
--   MYZ_2024_GadgetlessLifting

end Research.GeneralLiftingAndQM
