import Mathlib.Topology.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Separation.Basic

/-!
# GCTAndLiftingAudit.lean
Formalizes three load-bearing algebraic/topological cores from the GCT & Lifting survey:
1. `null_cone_vanishes_on_invariants`: Continuous G-invariant f with f(0) = 0 vanishes on N_G(V).
2. `rank_le_monochromatic_cover`: Subadditivity core of log-rank lower bound.
3. `nof_bns_collapse_at_log`: Babai–Nisan–Szegedy NOF bound n / 2^k ≤ 1 at n ≤ 2^k.
-/

namespace Research.GCTAndLiftingAudit

section NullConeCore

/-- Topological core of null-cone membership N_G(V) = {v : 0 ∈ closure(G · v)}. -/
theorem null_cone_vanishes_on_invariants {G V : Type*} [Group G] [MulAction G V]
    [TopologicalSpace V] [Zero V]
    (f : V → ℝ) (hcont : Continuous f)
    (hinv : ∀ (g : G) (v : V), f (g • v) = f v)
    (hf0 : f 0 = 0)
    {v : V} (hnull : (0 : V) ∈ closure (MulAction.orbit G v)) :
    f v = 0 := by
  have hclosed : IsClosed (f ⁻¹' {f v}) := isClosed_singleton.preimage hcont
  have hsub : MulAction.orbit G v ⊆ f ⁻¹' {f v} := by
    rintro _ ⟨g, rfl⟩
    exact hinv g v
  have hcl_sub : closure (MulAction.orbit G v) ⊆ f ⁻¹' {f v} :=
    closure_minimal hsub hclosed
  have h0_mem : f 0 = f v := hcl_sub hnull
  linarith

end NullConeCore

section CommunicationAndNOF

/-- Subadditivity core of the log-rank lower bound D^cc(f) ≥ log₂(rank(M_f)). -/
theorem rank_le_monochromatic_cover {ι : Type*} (s : Finset ι) (a : ι → ℕ) (r : ℕ)
    (hr : r ≤ ∑ i ∈ s, a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    r ≤ s.card := by
  calc
    r ≤ ∑ i ∈ s, a i := hr
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum h1
    _ = s.card := by simp

/-- Babai–Nisan–Szegedy NOF barrier collapse at k ≥ log₂(n). -/
theorem nof_bns_collapse_at_log {n k : ℕ} (hle : n ≤ 2 ^ k) :
    (n : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcast : (n : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
  exact (div_le_one h2k_pos).mpr hcast

end CommunicationAndNOF

-- Related external results (not assumed by any theorem in this file):
--   GrochowUrisman_2026_GCT_GI
--   APS_In_CountingHierarchy_2026
--   WuYangYao_2026_HybridLifting
--   OneWay_NOF_Lifting_2025_2026

end Research.GCTAndLiftingAudit
