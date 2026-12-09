import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

/-!
# QSZKConvexityWall.lean
Formalizes the load-bearing algebraic and metric cores of the one-way QSZK^{cc,→}(IND_n)
and classical SZK^{cc} lifting audit:
1. `qszk_oneway_two_lipschitz` & `qszk_oneway_packing_gap`: 2-Lipschitzness & 1/6-packing.
2. `tomography_nayak_log_bound`: n ≤ C * 4^q → log(n / C) ≤ q * log 4.
3. `convex_zero_input_preserved` & `convex_one_input_cancellation`.
-/

namespace Research.QSZKConvexityWall

section OneWayLipschitzAndTomography

theorem qszk_oneway_two_lipschitz {S : Type*} (d : S → S → ℝ)
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (E1 E2 : S → S)
    (hE1 : ∀ a b, d (E1 a) (E1 b) ≤ d a b)
    (hE2 : ∀ a b, d (E2 a) (E2 b) ≤ d a b)
    (τ τ' : S) :
    |d (E1 τ) (E2 τ) - d (E1 τ') (E2 τ')| ≤ 2 * d τ τ' := by
  have hup : d (E1 τ) (E2 τ) - d (E1 τ') (E2 τ') ≤ 2 * d τ τ' := by
    have h1 : d (E1 τ) (E2 τ) ≤ d (E1 τ) (E1 τ') + d (E1 τ') (E2 τ) := htri _ _ _
    have h2 : d (E1 τ') (E2 τ) ≤ d (E1 τ') (E2 τ') + d (E2 τ') (E2 τ) := htri _ _ _
    have h3 : d (E2 τ') (E2 τ) = d (E2 τ) (E2 τ') := hsym _ _
    have hc1 := hE1 τ τ'
    have hc2 := hE2 τ τ'
    linarith
  have hlo : d (E1 τ') (E2 τ') - d (E1 τ) (E2 τ) ≤ 2 * d τ τ' := by
    have h1 : d (E1 τ') (E2 τ') ≤ d (E1 τ') (E1 τ) + d (E1 τ) (E2 τ') := htri _ _ _
    have h2 : d (E1 τ) (E2 τ') ≤ d (E1 τ) (E2 τ) + d (E2 τ) (E2 τ') := htri _ _ _
    have h3 : d (E1 τ') (E1 τ) = d (E1 τ) (E1 τ') := hsym _ _
    have hc1 := hE1 τ τ'
    have hc2 := hE2 τ τ'
    linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

theorem qszk_oneway_packing_gap {fx fx' dist : ℝ}
    (h1 : (2 : ℝ) / 3 ≤ fx) (h0 : fx' ≤ 1 / 3)
    (hlip : |fx - fx'| ≤ 2 * dist) :
    (1 : ℝ) / 6 ≤ dist := by
  have hle : fx - fx' ≤ 2 * dist := (abs_le.mp hlip).2
  linarith

theorem tomography_nayak_log_bound {n C : ℝ} (q : ℕ)
    (hn : 0 < n) (hC : 0 < C) (htomo : n ≤ C * (4 : ℝ) ^ q) :
    Real.log (n / C) ≤ (q : ℝ) * Real.log 4 := by
  have hdiv : n / C ≤ (4 : ℝ) ^ q := (div_le_iff₀ hC).mpr (by linarith)
  have hpos : 0 < n / C := div_pos hn hC
  have hlog := Real.log_le_log hpos hdiv
  rwa [Real.log_pow] at hlog

end OneWayLipschitzAndTomography

section ConvexityCancellationWall

theorem convex_zero_input_preserved {fa fb favg : ℝ}
    (hconv : favg ≤ (1 / 2) * (fa + fb))
    (ha : fa ≤ 1 / 3) (hb : fb ≤ 1 / 3) :
    favg ≤ 1 / 3 := by
  linarith

theorem convex_one_input_cancellation :
    let u1 : ℝ × ℝ := (1, -1)
    let u2 : ℝ × ℝ := (-1, 1)
    let tv (u : ℝ × ℝ) : ℝ := (1 / 2) * (|u.1| + |u.2|)
    let avg : ℝ × ℝ := ((u1.1 + u2.1) / 2, (u1.2 + u2.2) / 2)
    (2 : ℝ) / 3 ≤ tv u1 ∧ (2 : ℝ) / 3 ≤ tv u2 ∧ tv avg = 0 := by
  norm_num

end ConvexityCancellationWall

-- Related external results (not assumed by any theorem in this file):
--   Nayak_1999_OneWayIndexLowerBound
--   BCHTV_2017_NISZK_AM_Barrier

end Research.QSZKConvexityWall
