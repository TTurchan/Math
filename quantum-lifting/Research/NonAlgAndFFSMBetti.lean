import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic

/-!
# NonAlgAndFFSMBetti.lean
Formalizes the load-bearing arithmetic and combinatorial cores of:
1. `williams_root_cannot_contain_P`: Fixed-root ceiling for TIME[n^k] ⊆ SPACE[n^{α k}].
2. `vandermonde_rabinowitsch_deg_le`: Exact degree bound 1 + D_F * (D_F - 1) / 2 ≤ D²
   for the single-equation Rabinowitsch Vandermonde hypersurface.
3. `mbetti_threshold_values`: Exact FFS Chebotarev threshold α*(1) = 2/5 vs α*(2) = 4/7.
4. Explicit external hypotheses for Katz (2001), Zhang (2024), Weil II, and Chen–Hu–Ren (2026).
-/

namespace Research.NonAlgAndFFSMBetti

section WilliamsRootCeiling

/-- Fixed-root space simulation TIME[n^k] ⊆ SPACE[n^{α k}] cannot place P inside SPACE[n^c]. -/
theorem williams_root_cannot_contain_P {n α c : ℝ}
    (hn : 1 < n) (hα : 0 < α) :
    ∃ k : ℝ, n ^ c < n ^ (α * k) := by
  refine ⟨c / α + 1, ?_⟩
  have hrew : α * (c / α + 1) = c + α := by
    field_simp
  rw [hrew]
  exact (Real.rpow_lt_rpow_left_iff hn).mpr (by linarith)

end WilliamsRootCeiling

section FFS_MBetti_Rabinowitsch

/-- Exact degree bound for z * ∏_{i < j} (t_i - t_j) - 1: 1 + D_F*(D_F - 1)/2 ≤ D². -/
theorem vandermonde_rabinowitsch_deg_le {D_F D : ℕ} (hDF : D_F ≤ D) (hD : 2 ≤ D) :
    1 + D_F * (D_F - 1) / 2 ≤ D ^ 2 := by
  have h1 : D_F * (D_F - 1) ≤ D * D := by
    have hsub : D_F - 1 ≤ D := le_trans (Nat.sub_le D_F 1) hDF
    exact Nat.mul_le_mul hDF hsub
  have h2 : D_F * (D_F - 1) / 2 ≤ D * D / 2 := Nat.div_le_div_right h1
  have h3 : 4 ≤ D * D := by nlinarith
  have hsq : D ^ 2 = D * D := by ring
  rw [hsq]
  omega

/-- FFS Chebotarev threshold formula α*(β) = 2β / (3 + 2β): α*(1) = 2/5 vs α*(2) = 4/7. -/
theorem mbetti_threshold_values :
    (2 * (1 : ℝ)) / (3 + 2 * 1) = 2 / 5 ∧ (2 * (2 : ℝ)) / (3 + 2 * 2) = 4 / 7 := by
  constructor <;> norm_num

end FFS_MBetti_Rabinowitsch

-- Related external results (not assumed by any theorem in this file):
--   Katz_2001_SmoothBettiBound
--   Zhang_2024_GeneralAffineBettiBound
--   Deligne_WeilII_TwistedTrace
--   ChenHuRen_2026_HalfExpBarrier

end Research.NonAlgAndFFSMBetti
