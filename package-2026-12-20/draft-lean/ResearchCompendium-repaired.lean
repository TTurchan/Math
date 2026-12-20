import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
/-!
ResearchCompendium.lean
Single consolidated Lean 4 file containing all 13 algebraic and finite-sum core modules
produced during this research session (zero ⁠sorry⁠s).
Scope note: These modules formalize the scalar algebraic identities, finite-sum telescoping
identities, rational/integer obstructions, and inequality chains underlying the theorems in
⁠Research_Compendium.tex⁠. They do not formalize full quantum states, Choi matrices, Petz χ²
monotonicity, Fourier analysis, or interactive communication protocols.
Contents:
1. Research.ThreeTensorNullConeBarrier
2. Research.ThreeTensorNPAndCoNPBarriers
3. Research.ThreeTensorGaloisAndFlagObstruction
4. Research.DualWallAndLeviCriterion
5. Research.AsymmetricLeviKempfFlag
6. Research.ClosedReciprocalLoopLevi
7. Research.SliceRankKempfHeightBound
8. Research.ThreeTensorCoNPAlgebraicDegree
9. Research.ExactPolarizabilityPhaseTransition
10. Research.PrimalSpanOneWayLifting
11. Research.TwoRoundGibbsMatroidLifting
12. Research.MultiRoundChoiPetzLifting
13. Research.RoundByRoundDirectSumLifting
-/
-- ============================================================================
-- 1. Research.ThreeTensorNullConeBarrier
-- ============================================================================
namespace Research.ThreeTensorNullConeBarrier
theorem doubling_step_identity {a0 b0 c0 a_t bt ct at1 : ℝ}
(h0 : a0 + b0 + c0 = 0)
(h1 : a_t + b0 + ct = 0)
(h2 : a_t + bt + c0 = 0)
(h3 : at1 + bt + ct = 0) :
at1 - a0 = 2 * (a_t - a0) := by
  linarith
theorem doubling_chain_exponential_growth (a b c : ℕ → ℝ) (m : ℕ)
(h0 : a 0 + b 0 + c 0 = 0)
(hstep : ∀ t, 1 ≤ t → t ≤ m →
a t + b 0 + c t = 0 ∧ a t + b t + c 0 = 0 ∧ a (t + 1) + b t + c t = 0) :
a (m + 1) - a 0 = (2 : ℝ) ^ m * (a 1 - a 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
  have hk := ih (fun t ht1 htk => hstep t ht1 (Nat.le_succ_of_le htk))
  rcases hstep (k + 1) (Nat.succ_pos k) (le_refl (k + 1)) with ⟨h1, h2, h3⟩
  have hdoub := doubling_step_identity h0 h1 h2 h3
  rw [hdoub, hk, pow_succ]
  ring
theorem strictly_semistable_one_ps_exp_lb {a0 am1 s1 M : ℝ} {m : ℕ} (hm : 1 ≤ m)
(hchain : am1 - a0 = (2 : ℝ) ^ m * s1)
(hs1 : s1 ≤ -1)
(ha0 : |a0| ≤ M) (ham1 : |am1| ≤ M) :
(2 : ℝ) ^ (m - 1) ≤ M := by
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
  have h1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ]
  ring
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiff_le : am1 - a0 ≤ -((2 : ℝ) ^ m) := by nlinarith
  have ha0_ub : a0 ≤ M := (abs_le.mp ha0).2
  have ham1_lb : -M ≤ am1 := (abs_le.mp ham1).1
  linarith
theorem null_tensor_deviation_norm_le {n d : ℝ}
(hn : 2 ≤ n) (hd0 : 0 < d) (hd1 : d ≤ 1) :
Real.sqrt (3 * n * (n - 1)) * d / (n * (n - d)) ≤ Real.sqrt 3 * d / (n - 1) := by
  have hn_pos : 0 < n := by linarith
  have hnm1_pos : 0 < n - 1 := by linarith
  have hnd_pos : 0 < n - d := by linarith
  rw [div_le_div_iff₀ (mul_pos hn_pos hnd_pos) hnm1_pos]
  have hprod : Real.sqrt (3 * n * (n - 1)) * (n - 1) ≤ Real.sqrt 3 * (n * (n - d)) := by
  have hsq_lhs : (Real.sqrt (3 * n * (n - 1)) * (n - 1)) ^ 2 = 3 * n * (n - 1) ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hsq_rhs : (Real.sqrt 3 * (n * (n - d))) ^ 2 = 3 * n ^ 2 * (n - d) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hsq_le : (Real.sqrt (3 * n * (n - 1)) * (n - 1)) ^ 2 ≤
  (Real.sqrt 3 * (n * (n - d))) ^ 2 := by
  rw [hsq_lhs, hsq_rhs]
  have h1 : (n - 1) ^ 2 ≤ (n - d) ^ 2 := by nlinarith
  have h2 : (n - 1) ^ 3 ≤ n * (n - 1) ^ 2 := by nlinarith
  nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt 3 * (n * (n - d)) := by positivity
  nlinarith [Real.sqrt_nonneg (3 * n * (n - 1))]
  nlinarith
theorem nonabelian_geodesic_radius_exp_lb {δ R n : ℝ} (m : ℕ)
(hn : 2 ≤ n) (hδ0 : 0 < δ) (hR0 : 0 ≤ R)
(hδ_ub : δ ≤ Real.sqrt 3 * (1 / 2 : ℝ) ^ m / (n - 1))
(hexp : Real.exp (-(2 * δ * R)) ≤ Real.exp (-1)) :
(n - 1) * (2 : ℝ) ^ m / (2 * Real.sqrt 3) ≤ R := by
  have h1 : 1 ≤ 2 * δ * R := by
  have hle := Real.exp_le_exp.mp hexp
  linarith
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnm1_pos : 0 < n - 1 := by linarith
  have hcancel : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
  rw [← mul_pow]; norm_num
  have h2 : 1 ≤ 2 * (Real.sqrt 3 * (1 / 2 : ℝ) ^ m / (n - 1)) * R := by nlinarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)]
  have hmul : (n - 1) * (2 : ℝ) ^ m * 1 ≤
  (n - 1) * (2 : ℝ) ^ m * (2 * (Real.sqrt 3 * (1 / 2 : ℝ) ^ m / (n - 1)) * R) :=
  mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsimp :
  (n - 1) * (2 : ℝ) ^ m * (2 * (Real.sqrt 3 * (1 / 2 : ℝ) ^ m / (n - 1)) * R) =
  R * (2 * Real.sqrt 3) := by
  have hne : n - 1 ≠ 0 := ne_of_gt hnm1_pos
  calc
  (n - 1) * (2 : ℝ) ^ m * (2 * (Real.sqrt 3 * (1 / 2 : ℝ) ^ m / (n - 1)) * R)
  = ((n - 1) / (n - 1)) * ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) * (R * (2 * Real.sqrt 3)) := by ring
  _ = 1 * 1 * (R * (2 * Real.sqrt 3)) := by rw [div_self hne, hcancel]
  _ = R * (2 * Real.sqrt 3) := by ring
  linarith
end Research.ThreeTensorNullConeBarrier
-- ============================================================================
-- 2. Research.ThreeTensorNPAndCoNPBarriers
-- ============================================================================
namespace Research.ThreeTensorNPAndCoNPBarriers
theorem nonabelian_weight_margin_from_dual_bound {norm_v norm_mu B : ℝ}
(hB : 0 < B) (hmu : 0 ≤ norm_mu) (hv_ub : norm_v ≤ B)
(hcs : 1 ≤ norm_v * norm_mu) :
1 / B ≤ norm_mu := by
  have h1 : 1 ≤ B * norm_mu := by nlinarith
  exact (div_le_iff₀ hB).mpr (by linarith)
theorem slice_rank_three_pencil_decomposition
(αi βj γk M1jk M1j0 M2ik M2i0 M3ij : ℝ) :
(αi * M1jk + βj * M2ik + γk * M3ij) - γk * (αi * M1j0 + βj * M2i0 + 1 * M3ij) =
αi * (M1jk - γk * M1j0) + βj * (M2ik - γk * M2i0) := by
  ring
theorem log_doubling_chain_identity {C x0 y0 z0 xt yt zt xt1 p0 p1 p2 p3 : ℝ}
(hC : 0 < C)
(hp0 : p0 = Real.exp (2 * (x0 + y0 + z0)) / C)
(hp1 : p1 = Real.exp (2 * (xt + y0 + zt)) / C)
(hp2 : p2 = Real.exp (2 * (xt + yt + z0)) / C)
(hp3 : p3 = Real.exp (2 * (xt1 + yt + zt)) / C) :
(xt1 - x0) - 2 * (xt - x0) = (1 / 2 : ℝ) * Real.log ((p3 * p0) / (p1 * p2)) := by
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hratio : (p3 * p0) / (p1 * p2) = Real.exp (2 * ((xt1 - x0) - 2 * (xt - x0))) := by
  rw [hp0, hp1, hp2, hp3]
  have hnum :
  (Real.exp (2 * (xt1 + yt + zt)) / C) * (Real.exp (2 * (x0 + y0 + z0)) / C) =
  Real.exp (2 * (xt1 + yt + zt) + 2 * (x0 + y0 + z0)) / C ^ 2 := by
  rw [Real.exp_add]; field_simp
  have hden :
  (Real.exp (2 * (xt + y0 + zt)) / C) * (Real.exp (2 * (xt + yt + z0)) / C) =
  Real.exp (2 * (xt + y0 + zt) + 2 * (xt + yt + z0)) / C ^ 2 := by
  rw [Real.exp_add]; field_simp
  rw [hnum, hden]
  have hC2_ne : C ^ 2 ≠ 0 := pow_ne_zero 2 hC_ne
  rw [div_div_div_cancel_right₀ hC2_ne, ← Real.exp_sub]
  congr 1; ring
  rw [hratio, Real.log_exp]; ring
theorem geodesic_convexity_gradient_floor {Δ gap norm_mu R_star R : ℝ}
(hR : 0 < R_star + R) (hΔ : Δ ≤ gap)
(hconv : gap ≤ 2 * norm_mu * (R_star + R)) :
Δ / (2 * (R_star + R)) ≤ norm_mu := by
  rw [div_le_iff₀ (by linarith : 0 < 2 * (R_star + R))]
  linarith
end Research.ThreeTensorNPAndCoNPBarriers
-- ============================================================================
-- 3. Research.ThreeTensorGaloisAndFlagObstruction
-- ============================================================================
namespace Research.ThreeTensorGaloisAndFlagObstruction
private lemma int_sq_ne_two_mul_sq_aux :
∀ k : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ k → (a ≠ 0 ∨ b ≠ 0) → a ^ 2 ≠ 2 * b ^ 2 := by
  intro k
  induction k with
  | zero =>
  intro a b hle hne
  have ha0 : a = 0 := Int.natAbs_eq_zero.mp (by omega)
  have hb0 : b = 0 := Int.natAbs_eq_zero.mp (by omega)
  rcases hne with h | h <;> contradiction
  | succ m ih =>
  intro a b hle hne heq
  have ha_even : a % 2 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 2) heq
  have hsq : a ^ 2 = a * a := sq a
  rw [hsq, Int.mul_emod] at hmod; omega
  obtain ⟨a', rfl⟩ : ∃ a' : ℤ, a = 2 * a' := ⟨a / 2, by omega⟩
  have h2 : 2 * a' ^ 2 = b ^ 2 := by nlinarith
  have hb_even : b % 2 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 2) h2
  have hsq : b ^ 2 = b * b := sq b
  rw [hsq, Int.mul_emod] at hmod; omega
  obtain ⟨b', rfl⟩ : ∃ b' : ℤ, b = 2 * b' := ⟨b / 2, by omega⟩
  have h3 : a' ^ 2 = 2 * b' ^ 2 := by nlinarith
  have hne' : a' ≠ 0 ∨ b' ≠ 0 := by
  rcases hne with h | h
  · left; omega
  · right; omega
  have hlt : a'.natAbs + b'.natAbs ≤ m := by
  have ha_abs : (2 * a').natAbs = 2 * a'.natAbs := by rw [Int.natAbs_mul]; norm_num
  have hb_abs : (2 * b').natAbs = 2 * b'.natAbs := by rw [Int.natAbs_mul]; norm_num
  have hpos : 0 < a'.natAbs + b'.natAbs := by
  rcases hne' with h | h
  · have := Int.natAbs_pos.mpr h; omega
  · have := Int.natAbs_pos.mpr h; omega
  omega
  exact ih a' b' hlt hne' h3
theorem int_pell_abs_ge_one {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
(1 : ℝ) ≤ |((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2)| := by
  have hne_z : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  intro h
  exact int_sq_ne_two_mul_sq_aux (a.natAbs + b.natAbs) a b (le_refl _) hne (sub_eq_zero.mp h)
  have hge1_z : (1 : ℤ) ≤ |a ^ 2 - 2 * b ^ 2| := Int.one_le_abs hne_z
  have hcast : (1 : ℝ) ≤ ((|a ^ 2 - 2 * b ^ 2| : ℤ) : ℝ) := by exact_mod_cast hge1_z
  simpa [Int.cast_abs] using hcast
theorem liouville_sqrt2_ratio_bound {a b : ℤ} {M : ℝ}
(hne : a ≠ 0 ∨ b ≠ 0) (hM : 1 ≤ M)
(ha : |(a : ℝ)| ≤ M) (hb : |(b : ℝ)| ≤ M) :
1 / (9 * M ^ 2) ≤ |((a : ℝ) + (b : ℝ) * Real.sqrt 2) / ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| ∧
|((a : ℝ) + (b : ℝ) * Real.sqrt 2) / ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| ≤ 9 * M ^ 2 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2_lt2 : Real.sqrt 2 ≤ 2 := by nlinarith [hs2_sq, hs2_nn]
  have hpell : (1 : ℝ) ≤ |((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2)| := int_pell_abs_ge_one hne
  have hprod_id :
  ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) =
  (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 := by nlinarith [hs2_sq]
  have hprod_abs :
  |(a : ℝ) + (b : ℝ) * Real.sqrt 2| * |(a : ℝ) - (b : ℝ) * Real.sqrt 2| =
  |(a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2| := by rw [← abs_mul, hprod_id]
  have hpos_p : 0 < |(a : ℝ) + (b : ℝ) * Real.sqrt 2| := by
  by_contra h
  have h0 : |(a : ℝ) + (b : ℝ) * Real.sqrt 2| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
  rw [h0, zero_mul] at hprod_abs; linarith
  have hpos_m : 0 < |(a : ℝ) - (b : ℝ) * Real.sqrt 2| := by
  by_contra h
  have h0 : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
  rw [h0, mul_zero] at hprod_abs; linarith
  have hub_p : |(a : ℝ) + (b : ℝ) * Real.sqrt 2| ≤ 3 * M := by
  calc |(a : ℝ) + (b : ℝ) * Real.sqrt 2| ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| := abs_add_le _ _
  _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 := by rw [abs_mul, abs_of_nonneg hs2_nn]
  _ ≤ M + M * 2 := by nlinarith [abs_nonneg (b : ℝ)]
  _ = 3 * M := by ring
  have hub_m : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ≤ 3 * M := by
  calc |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| := abs_sub _ _
  _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 := by rw [abs_mul, abs_of_nonneg hs2_nn]
  _ ≤ M + M * 2 := by nlinarith [abs_nonneg (b : ℝ)]
  _ = 3 * M := by ring
  rw [abs_div]
  have hM2_pos : 0 < 9 * M ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ hM2_pos hpos_m]
  have h1 : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ^ 2 ≤ 9 * M ^ 2 := by
  have := abs_nonneg ((a : ℝ) - (b : ℝ) * Real.sqrt 2); nlinarith
  nlinarith
  · rw [div_le_iff₀ hpos_m]
  have h1 : |(a : ℝ) + (b : ℝ) * Real.sqrt 2| ^ 2 ≤ 9 * M ^ 2 := by
  have := abs_nonneg ((a : ℝ) + (b : ℝ) * Real.sqrt 2); nlinarith
  nlinarith
theorem galois_cross_ratio_stabilizer_invariance (xm1 xm0 xp1 xp0 α : ℝ) :
let Δ := (xm1 - xm0) - (xp1 - xp0)
((xm1 - α) - (xm0 - α)) - ((xp1 + α) - (xp0 + α)) = Δ ∧
|Δ| / 2 ≤ max |(xm1 - α) - (xp1 + α)| |(xm0 - α) - (xp0 + α)| := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have hdecomp :
  (xm1 - xm0) - (xp1 - xp0) =
  ((xm1 - α) - (xp1 + α)) - ((xm0 - α) - (xp0 + α)) := by ring
  have htri :
  |(xm1 - xm0) - (xp1 - xp0)| ≤
  |(xm1 - α) - (xp1 + α)| + |(xm0 - α) - (xp0 + α)| := by
  rw [hdecomp]; exact abs_sub _ _
  have hle1 := le_max_left |(xm1 - α) - (xp1 + α)| |(xm0 - α) - (xp0 + α)|
  have hle2 := le_max_right |(xm1 - α) - (xp1 + α)| |(xm0 - α) - (xp0 + α)|
  linarith
theorem galois_orthogonal_shear_moment_lb {N η : ℝ} (hN : 2 ≤ N) (hη : 1 ≤ |η|) :
(1 + η ^ 2) / (N + η ^ 2) - 1 / N = (N - 1) * η ^ 2 / (N * (N + η ^ 2)) ∧
1 / (4 * N) ≤ (1 + η ^ 2) / (N + η ^ 2) - 1 / N := by
  have hN_pos : 0 < N := by linarith
  have hη2 : 1 ≤ η ^ 2 := by
  have : 1 ≤ |η| ^ 2 := by nlinarith
  rwa [sq_abs] at this
  have hden : 0 < N + η ^ 2 := by linarith
  have hEq : (1 + η ^ 2) / (N + η ^ 2) - 1 / N = (N - 1) * η ^ 2 / (N * (N + η ^ 2)) := by
  field_simp; ring
  refine ⟨hEq, ?_⟩
  rw [hEq, div_le_div_iff₀ (by positivity : 0 < 4 * N) (mul_pos hN_pos hden)]
  nlinarith
theorem squaring_gadget_flag_cancellation (x z : ℝ) :
(1 * 1 * 1 + x * x * 1 - 1 * 1 * z = 1 + x ^ 2 - z) ∧
(1 + x ^ 2 - z = 0 ↔ z = x ^ 2 + 1) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith
end Research.ThreeTensorGaloisAndFlagObstruction
-- ============================================================================
-- 4. Research.DualWallAndLeviCriterion
-- ============================================================================
namespace Research.DualWallAndLeviCriterion
theorem midpoint_matching_two_pow_div (L K : ℕ) (w1 w2 w3 : ℕ → ℕ)
(h1 : w1 1 + w2 1 = K ∧ w2 1 + w3 1 = K ∧ w1 1 + w3 1 = K)
(hstep : ∀ t, 2 ≤ t → t ≤ L →
w3 (t - 1) + w1 t + w2 t = K ∧ w2 t + w3 t = K ∧ w1 t + w3 t = K)
(hL : 1 ≤ L) :
2 ^ L ∣ K := by
  have hmain : ∀ t, 1 ≤ t → t ≤ L → 2 ^ t * w1 t = K ∧ w1 t + w3 t = K := by
  intro t ht1 htL
  induction t, ht1 using Nat.le_induction with
  | base =>
  rcases h1 with ⟨ha, hb, hc⟩
  exact ⟨by omega, hc⟩
  | succ r hr ih =>
  have ihr := ih (Nat.le_of_succ_le htL)
  have hsr := hstep (r + 1) (by omega) htL
  rcases hsr with ⟨ha, hb, hc⟩
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub] at ha
  have hw1_eq_w2 : w1 (r + 1) = w2 (r + 1) := by omega
  have hdouble : 2 * w1 (r + 1) = w1 r := by omega
  constructor
  · calc 2 ^ (r + 1) * w1 (r + 1) = 2 ^ r * (2 * w1 (r + 1)) := by ring
  _ = 2 ^ r * w1 r := by rw [hdouble]
  _ = K := ihr.1
  · exact hc
  exact ⟨w1 L, (hmain L hL (le_refl L)).1.symm⟩
theorem slice_rank_n_minus_one_positive_weights {n r1 r2 r3 : ℤ}
(hn : 2 ≤ n) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hr3 : 1 ≤ r3)
(hsum : r1 + r2 + r3 = n - 1) :
let hi1 := n - r1; let lo1 := -r1
let hi2 := n - r2; let lo2 := -r2
let hi3 := n - r3; let lo3 := -r3
(r1 * hi1 + (n - r1) * lo1 = 0) ∧
(lo1 + lo2 + lo3 = -(n - 1)) ∧
(hi1 + lo2 + lo3 = 1) ∧
(lo1 + hi2 + lo3 = 1) ∧
(lo1 + lo2 + hi3 = 1) ∧
(hi1 + hi2 + lo3 = n + 1) ∧
(hi1 + hi2 + hi3 = 2 * n + 1) := by
  dsimp only
  refine ⟨by ring, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem squaring_and_copy_gadget_vanishing (xt yt zt zprev : ℝ) :
((-xt) * (-yt) * 1 + 1 * 1 * (-zt) = xt * yt - zt) ∧
((-xt) * 1 * 1 - 1 * 1 * (-zprev) = zprev - xt) := by
  constructor <;> ring
theorem levi_target_marginals_sum_one {m : ℝ} (hm : 0 < m) :
(2 * m + 1) * (2 / (6 * m + 3)) + m * (1 / (3 * m)) = 1 := by
  have h1 : 6 * m + 3 ≠ 0 := by linarith
  have h2 : 3 * m ≠ 0 := by linarith
  field_simp; ring
end Research.DualWallAndLeviCriterion
-- ============================================================================
-- 5. Research.AsymmetricLeviKempfFlag
-- ============================================================================
namespace Research.AsymmetricLeviKempfFlag
theorem symmetric_two_track_hall_violation {m : ℝ} (hm : 1 ≤ m) :
(4 : ℝ) / (12 * m + 3) < 1 / (3 * m) := by
  have h1 : 0 < 12 * m + 3 := by linarith
  have h2 : 0 < 3 * m := by linarith
  rw [div_lt_div_iff₀ h1 h2]; linarith
theorem asym_two_track_ness_kempf_identity {m : ℝ} (hm : 0 < m) :
let n : ℝ := 5 * m + 1
let rA : ℝ := 2 * m
let dA : ℝ := 3 * m + 1
let rC : ℝ := m
let dC : ℝ := 4 * m + 1
let M : ℝ := m * (5 * m + 1) * (16 * m + 5)
let pA : ℝ := (16 * m ^ 2 + 8 * m + 1) / M
let qA : ℝ := (16 * m ^ 2 + 3 * m) / M
let pC : ℝ := (16 * m ^ 2 + 9 * m + 1) / M
let qC : ℝ := (16 * m ^ 2 + 4 * m) / M
(rA * pA + dA * qA = 1) ∧
(rC * pC + dC * qC = 1) ∧
(pA - 1 / n = dA / M) ∧
(qA - 1 / n = -rA / M) ∧
(pC - 1 / n = dC / M) ∧
(qC - 1 / n = -rC / M) ∧
(2 * (rA * (dA / M) ^ 2 + dA * (-rA / M) ^ 2) +
(rC * (dC / M) ^ 2 + dC * (-rC / M) ^ 2) = 1 / M) := by
  dsimp only
  have hn : 5 * m + 1 ≠ 0 := by linarith
  have h16 : 16 * m + 5 ≠ 0 := by linarith
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hM : m * (5 * m + 1) * (16 * m + 5) ≠ 0 := mul_ne_zero (mul_ne_zero hm_ne hn) h16
  refine ⟨?, ?, ?, ?, ?, ?, ?_⟩ <;> (field_simp; ring)
theorem asym_two_track_hall_margins {m : ℝ} (hm : 1 ≤ m) :
let M : ℝ := m * (5 * m + 1) * (16 * m + 5)
let pA : ℝ := (16 * m ^ 2 + 8 * m + 1) / M
let qA : ℝ := (16 * m ^ 2 + 3 * m) / M
let pC : ℝ := (16 * m ^ 2 + 9 * m + 1) / M
let qC : ℝ := (16 * m ^ 2 + 4 * m) / M
pC < 2 * qA ∧ 2 * pA < 2 * qC + 2 * qA := by
  dsimp only
  have hM : 0 < m * (5 * m + 1) * (16 * m + 5) := by nlinarith
  constructor
  · rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (by nlinarith) hM
  · rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right (by nlinarith) hM
theorem exact_nonorthog_graded_squaring (α β γ η θ ζ x : ℝ) :
(α - x * η) * (β - x * θ) * ζ + η * θ * (γ - x ^ 2 * ζ) =
(η * θ * γ - x * α * θ * ζ - x * η * β * ζ) + α * β * ζ := by
  ring
end Research.AsymmetricLeviKempfFlag
-- ============================================================================
-- 6. Research.ClosedReciprocalLoopLevi
-- ============================================================================
namespace Research.ClosedReciprocalLoopLevi
theorem acyclic_bypass_contradicts_kempf_m2 :
let sumA : ℝ := 5 * (-(8 : ℝ) / 3) + 4 * 1 + 2 * (14 / 3)
let sumC : ℝ := 9 * (-1 : ℝ) + 8 / 3 + 19 / 3
let normSq : ℝ :=
2 * (5 * (-(8 : ℝ) / 3) ^ 2 + 4 * 1 ^ 2 + 2 * (14 / 3) ^ 2) +
(9 * (-1 : ℝ) ^ 2 + (8 / 3) ^ 2 + (19 / 3) ^ 2)
let ipTarget : ℝ :=
2 * ((34 : ℝ) / 3 * (81 - 70) / 814) + ((16 : ℝ) / 3 * (83 - 72) / 814)
sumA = 0 ∧ sumC = 0 ∧ normSq = 2002 / 9 ∧ normSq < 814 ∧ ipTarget = 14 / 37 ∧ ipTarget < 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem reciprocal_loop_D0_unit_det {x : ℝ} (hx : 0 < x) :
Real.sqrt x * Real.sqrt x⁻¹ = 1 ∧ (Real.sqrt x)⁻¹ * (Real.sqrt x⁻¹)⁻¹ = 1 := by
  have h1 : Real.sqrt x * Real.sqrt x⁻¹ = 1 := by
  rw [← Real.sqrt_mul (le_of_lt hx), mul_inv_cancel₀ (ne_of_gt hx), Real.sqrt_one]
  refine ⟨h1, ?_⟩
  rw [← mul_inv, h1, inv_one]
theorem scale_free_D0_squaring_cancel {x : ℝ} (hx : 0 < x) :
let sx := Real.sqrt x
let sx2 := Real.sqrt (x ^ 2)
(sx⁻¹ * sx⁻¹ * sx2 = 1) ∧ (-x * sx * sx⁻¹ * sx2⁻¹ = -1) := by
  dsimp only
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsx_ne : Real.sqrt x ≠ 0 := ne_of_gt hsx_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hsq : Real.sqrt (x ^ 2) = x := Real.sqrt_sq (le_of_lt hx)
  have hsx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  rw [hsq]
  constructor
  · field_simp; linarith [hsx2]
  · field_simp
theorem scale_free_D0_reciprocal_cancel {x : ℝ} (hx : 0 < x) :
(-x⁻¹ * Real.sqrt x * (Real.sqrt x⁻¹)⁻¹ = -1) ∧
(-x * (Real.sqrt x)⁻¹ * Real.sqrt x⁻¹ = -1) := by
  have h1 := (reciprocal_loop_D0_unit_det hx).1
  have hsx_ne : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hsxi_ne : Real.sqrt x⁻¹ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr hx))
  have hsx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  have hx_ne : x ≠ 0 := ne_of_gt hx
  constructor
  · have hinv : (Real.sqrt x⁻¹)⁻¹ = Real.sqrt x := by
  apply eq_of_mul_eq_mul_left hsxi_ne
  rw [mul_inv_cancel₀ hsxi_ne, mul_comm, h1]
  rw [hinv]
  calc -x⁻¹ * Real.sqrt x * Real.sqrt x = -x⁻¹ * (Real.sqrt x * Real.sqrt x) := by ring
  _ = -x⁻¹ * x := by rw [hsx2]
  _ = -1 := by field_simp
  · calc -x * (Real.sqrt x)⁻¹ * Real.sqrt x⁻¹
  = -(Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ * Real.sqrt x⁻¹ := by rw [hsx2]
  _ = -(Real.sqrt x * Real.sqrt x⁻¹) := by field_simp
  _ = -1 := by rw [h1]
end Research.ClosedReciprocalLoopLevi
-- ============================================================================
-- 7. Research.SliceRankKempfHeightBound
-- ============================================================================
namespace Research.SliceRankKempfHeightBound
theorem kempf_two_step_general_k_identities {rA rB rC k : ℝ}
(hrA : 0 < rA) (hrB : 0 < rB) (hrC : 0 < rC) (hk : 0 < k) :
let n : ℝ := rA + rB + rC + k
let dA : ℝ := n - rA; let dB : ℝ := n - rB; let dC : ℝ := n - rC
let D_lam : ℝ := rA * dA + rB * dB + rC * dC
let wA : ℝ := rA / n + k * rA * dA / (n * D_lam)
let wB : ℝ := rB / n + k * rB * dB / (n * D_lam)
let wC : ℝ := rC / n + k * rC * dC / (n * D_lam)
let pA : ℝ := wA / rA; let qA : ℝ := (1 - wA) / dA
let pB : ℝ := wB / rB; let qB : ℝ := (1 - wB) / dB
let pC : ℝ := wC / rC; let qC : ℝ := (1 - wC) / dC
(wA + wB + wC = 1) ∧
(qA - pA = -k / D_lam) ∧
(qB - pB = -k / D_lam) ∧
(qC - pC = -k / D_lam) ∧
((dA * qA - rA * pA) + (dB * qB - rB * pB) + (dC * qC - rC * pC) = 1) := by
  dsimp only
  have hn : 0 < rA + rB + rC + k := by linarith
  have hdA : 0 < rA + rB + rC + k - rA := by linarith
  have hdB : 0 < rA + rB + rC + k - rB := by linarith
  have hdC : 0 < rA + rB + rC + k - rC := by linarith
  have hD : 0 < rA * (rA + rB + rC + k - rA) + rB * (rA + rB + rC + k - rB) +
  rC * (rA + rB + rC + k - rC) := by nlinarith
  have hn_ne : rA + rB + rC + k ≠ 0 := ne_of_gt hn
  have hdA_ne : rA + rB + rC + k - rA ≠ 0 := ne_of_gt hdA
  have hdB_ne : rA + rB + rC + k - rB ≠ 0 := ne_of_gt hdB
  have hdC_ne : rA + rB + rC + k - rC ≠ 0 := ne_of_gt hdC
  have hD_ne : rA * (rA + rB + rC + k - rA) + rB * (rA + rB + rC + k - rB) +
  rC * (rA + rB + rC + k - rC) ≠ 0 := ne_of_gt hD
  have hrA_ne : rA ≠ 0 := ne_of_gt hrA
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB
  have hrC_ne : rC ≠ 0 := ne_of_gt hrC
  refine ⟨?, ?, ?, ?, ?_⟩ <;> (field_simp; ring)
theorem dlamb_le_three_quarters_n_sq (n rA rB rC : ℝ) :
rA * (n - rA) + rB * (n - rB) + rC * (n - rC) ≤ (3 / 4 : ℝ) * n ^ 2 := by
  nlinarith [sq_nonneg (rA - n / 2), sq_nonneg (rB - n / 2), sq_nonneg (rC - n / 2)]
theorem subadditive_log_height_nonneg {La Lb Lc C0 : ℝ} (h : Lc ≤ La + Lb + C0) :
0 ≤ (La + C0) + (Lb + C0) - (Lc + C0) := by linarith
theorem hilbert_mumford_height_inversion {k D_lam n S_perp E : ℝ}
(hk : 0 < k) (hD : 0 < D_lam) (hE : 0 ≤ E)
(hD_ub : D_lam ≤ (3 / 4 : ℝ) * n ^ 2)
(hHM : 0 ≤ -(k / D_lam) * S_perp + E) :
S_perp ≤ (3 * n ^ 2 / (4 * k)) * E := by
  have h1 : (k / D_lam) * S_perp ≤ E := by linarith
  have h2 : k * S_perp ≤ D_lam * E := by
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hD)
  have hsimp : (k / D_lam) * S_perp * D_lam = k * S_perp := by field_simp
  linarith
  have h3 : D_lam * E ≤ ((3 / 4 : ℝ) * n ^ 2) * E :=
  mul_le_mul_of_nonneg_right hD_ub hE
  have h4 : k * S_perp ≤ ((3 / 4 : ℝ) * n ^ 2) * E := le_trans h2 h3
  have hrew : (3 * n ^ 2 / (4 * k)) * E = (((3 / 4 : ℝ) * n ^ 2) * E) / k := by field_simp
  rw [hrew, le_div_iff₀ hk]; linarith
theorem recip_loop_m5_transition (m : ℕ) (hm : 5 ≤ m) :
4 * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  omega
end Research.SliceRankKempfHeightBound
-- ============================================================================
-- 8. Research.ThreeTensorCoNPAlgebraicDegree
-- ============================================================================
namespace Research.ThreeTensorCoNPAlgebraicDegree
theorem doubling_cycle_degree_formula (m : ℕ) (hm : 2 ≤ m) :
2 * (2 : ℤ) ^ m + 3 * ((2 : ℤ) ^ (m + 1) - 3) + 3 * (2 : ℤ) ^ (m - 1) +
9 * ((2 : ℤ) ^ (m - 1) - 1) = 14 * (2 : ℤ) ^ m - 18 := by
  have hm1 : m = (m - 1) + 1 := by omega
  have h2m : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
  conv_lhs => rw [hm1, pow_succ]; ring
  have h2m1 : (2 : ℤ) ^ (m + 1) = 4 * (2 : ℤ) ^ (m - 1) := by
  rw [pow_succ, h2m]; ring
  rw [h2m, h2m1]; ring
theorem newton_segment_coprime_three (m : ℕ) :
Nat.Coprime (2 ^ (m + 1)) 3 :=
Nat.Coprime.pow_left (m + 1) (by decide : Nat.Coprime 2 3)
theorem strictly_linear_orbit_dim_gap :
(26 : ℕ) < 3 ^ 3 ∧ ∀ N : ℕ, 4 ≤ N → 4 * N ^ 2 + 2 < N ^ 3 + 3 * N := by
  refine ⟨by norm_num, ?_⟩
  intro N hN
  have hN_z : (4 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have h : (4 : ℤ) * (N : ℤ) ^ 2 + 2 < (N : ℤ) ^ 3 + 3 * (N : ℤ) := by
  nlinarith [sq_nonneg ((N : ℤ) - 4)]
  exact_mod_cast h
theorem nonlin_3x3x3_commutator_witness :
(1 * 1 + 2 * 2 + 0 * 0 : ℤ) ≠ 0 * 0 + 0 * 0 + 2 * 2 := by norm_num
theorem deg12_minpoly_sign_change :
let f (v : ℝ) : ℝ :=
432 * v ^ 12 - 864 * v ^ 10 + 1008 * v ^ 8 - 728 * v ^ 6 + 456 * v ^ 4 - 60 * v ^ 2 - 1
f 0 < 0 ∧ 0 < f (-1) := by
  dsimp only; constructor <;> norm_num
end Research.ThreeTensorCoNPAlgebraicDegree
-- ============================================================================
-- 9. Research.ExactPolarizabilityPhaseTransition
-- ============================================================================
namespace Research.ExactPolarizabilityPhaseTransition
theorem sq_le_secant_half_one {x : ℝ} (hlo : (1 : ℝ) / 2 ≤ x) (hhi : x ≤ 1) :
x ^ 2 ≤ (3 / 2 : ℝ) * x - 1 / 2 := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)]
theorem classical_k4_secant_I_core {u1 u2 u3 u4 B : ℝ}
(h4 : 0 ≤ u4) (h34 : u4 ≤ u3) (h23 : u3 ≤ u2) (h12 : u2 ≤ u1)
(hsum : u1 + u2 + u3 + u4 = 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
3 * max B |u1 - u2 - u3 + u4| ≤ 1 + 2 * max B |1 - 2 * u1| := by
  have h1 : 3 * B ≤ 1 + 2 * max B |1 - 2 * u1| := by
  have := le_max_left B |1 - 2 * u1|; linarith
  have h2 : 3 * |u1 - u2 - u3 + u4| ≤ 1 + 2 * max B |1 - 2 * u1| := by
  have hmb : |1 - 2 * u1| ≤ max B |1 - 2 * u1| := le_max_right B |1 - 2 * u1|
  rcases le_total 0 (u1 - u2 - u3 + u4) with hpos | hneg
  · rw [abs_of_nonneg hpos]
  have habs : 2 * u1 - 1 ≤ |1 - 2 * u1| := by
  rw [abs_sub_comm]; exact le_abs_self (2 * u1 - 1)
  linarith
  · rw [abs_of_nonpos hneg]
  have habs : 1 - 2 * u1 ≤ |1 - 2 * u1| := le_abs_self (1 - 2 * u1)
  linarith
  have hmax : max (3 * B) (3 * |u1 - u2 - u3 + u4|) ≤ 1 + 2 * max B |1 - 2 * u1| := max_le h1 h2
  have heq : 3 * max B |u1 - u2 - u3 + u4| = max (3 * B) (3 * |u1 - u2 - u3 + u4|) :=
  mul_max_of_nonneg B |u1 - u2 - u3 + u4| (by norm_num)
  linarith
theorem classical_k4_secant_II_u1_ge_half_peak {u1 u2 u3 u4 : ℝ}
(h4 : 0 ≤ u4) (h34 : u4 ≤ u3) (h23 : u3 ≤ u2) (hsum : u1 + u2 + u3 + u4 = 1) :
2 * u3 + 4 * u4 ≤ 4 * (1 - u1) := by linarith
theorem max_le_convex_interp {B x : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
max B x ≤ (1 - B) * x + B := by
  apply max_le <;> nlinarith
theorem classical_induction_max_envelope {B u U : ℝ} (hu : 0 ≤ u) (hU : 0 ≤ U) :
(1 / 2 : ℝ) * (max |B + u| U + max |B - u| U) ≤ max |B| (U + u) := by
  have h1 : |B + u| + |B - u| ≤ 2 * max |B| (U + u) := by
  have hleB : |B| ≤ max |B| (U + u) := le_max_left _ _
  have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
  rcases le_total 0 B with hBp | hBn
  · rw [abs_of_nonneg hBp] at hleB
  rw [abs_of_nonneg (by linarith : 0 ≤ B + u)]
  rcases le_total u B with huB | hBu
  · rw [abs_of_nonneg (by linarith : 0 ≤ B - u)]; linarith
  · rw [abs_of_nonpos (by linarith : B - u ≤ 0)]; linarith
  · rw [abs_of_nonpos hBn] at hleB
  rw [abs_of_nonpos (by linarith : B - u ≤ 0)]
  rcases le_total (-B) u with hBu | huB
  · rw [abs_of_nonneg (by linarith : 0 ≤ B + u)]; linarith
  · rw [abs_of_nonpos (by linarith : B + u ≤ 0)]; linarith
  have h2 : |B + u| + U ≤ 2 * max |B| (U + u) := by
  have htri : |B + u| ≤ |B| + u := by
  calc |B + u| ≤ |B| + |u| := abs_add_le B u
  _ = |B| + u := by rw [abs_of_nonneg hu]
  have hleB : |B| ≤ max |B| (U + u) := le_max_left _ _
  have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
  linarith
  have h3 : U + |B - u| ≤ 2 * max |B| (U + u) := by
  have htri : |B - u| ≤ |B| + u := by
  calc |B - u| ≤ |B| + |u| := abs_sub B u
  _ = |B| + u := by rw [abs_of_nonneg hu]
  have hleB : |B| ≤ max |B| (U + u) := le_max_left _ _
  have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
  linarith
  have h4 : U + U ≤ 2 * max |B| (U + u) := by
  have hleU : U + u ≤ max |B| (U + u) := le_max_right _ _
  linarith
  rcases le_total |B + u| U with hA | hA <;> rcases le_total |B - u| U with hB | hB
  · rw [max_eq_right hA, max_eq_right hB]; linarith
  · rw [max_eq_right hA, max_eq_left hB]; linarith
  · rw [max_eq_left hA, max_eq_right hB]; linarith
  · rw [max_eq_left hA, max_eq_left hB]; linarith
theorem quantum_isometry_polarizability_obstruction {α1 α0 Λ1 Λ2p : ℝ}
(hα1_0 : 0 ≤ α1) (hα1_1 : α1 ≤ 1) (hα0_0 : 0 ≤ α0)
(hΛ1 : 0 < Λ1)
(h1copy : α1 ≤ Λ1 * α0)
(h2copy : 1 - α0 ^ 2 ≤ Λ2p * (1 - α1 ^ 2))
(hcap : Λ2p ≤ 1 + 1 / Λ1 ^ 2) :
α1 ^ 2 ≤ α0 := by
  by_contra hlt
  push_neg at hlt
  have hα1_pos : 0 < α1 := by
  by_contra h0
  have hzero : α1 = 0 := le_antisymm (not_lt.mp h0) hα1_0
  rw [hzero] at hlt; nlinarith
  have hα1_lt1 : α1 < 1 := by
  by_contra hge
  have hone : α1 = 1 := le_antisymm hα1_1 (not_lt.mp hge)
  rw [hone] at h2copy hlt
  have h0sq : 1 - α0 ^ 2 ≤ 0 := by linarith
  nlinarith
  have hα1_gt_inv : 1 / Λ1 < α1 := by
  rw [div_lt_iff₀ hΛ1]; nlinarith
  have hL2_lt : Λ2p < 1 + α1 ^ 2 := by
  have hsq : (1 / Λ1) ^ 2 < α1 ^ 2 := by
  have hpos : 0 < 1 / Λ1 := by positivity
  nlinarith
  rw [div_pow, one_pow] at hsq; linarith
  have h1m_pos : 0 < 1 - α1 ^ 2 := by nlinarith
  have h0_sq_lt : α0 ^ 2 < α1 ^ 4 := by nlinarith
  have hfact : 1 - α1 ^ 4 = (1 + α1 ^ 2) * (1 - α1 ^ 2) := by ring
  nlinarith
end Research.ExactPolarizabilityPhaseTransition
-- ============================================================================
-- 10. Research.PrimalSpanOneWayLifting
-- ============================================================================
namespace Research.PrimalSpanOneWayLifting
theorem quotient_complement_basis_avg_bound {b S_V S_X I_XM I_V : ℝ}
(hb : 2 ≤ b) (hIV : 0 ≤ I_V)
(hbasis : b * S_V ≤ S_X)
(hcomp : S_X - S_V ≤ I_XM - I_V) :
S_V ≤ I_XM / (b - 1) := by
  have hbm1 : 0 < b - 1 := by linarith
  rw [le_div_iff₀ hbm1]; nlinarith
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
  have h1 : (b - 1) * S_V ≤ I_XM := (le_div_iff₀ hbm1).mp hSV |> fun h => by linarith
  have h2 : (b - 1) * S_V ≤ 2 * q := le_trans h1 hhol
  have h3 : (1 - 2 * s_eps) * Adv ≤ C_H * S_V := le_trans hadv hHH
  have h4 : (1 - 2 * s_eps) * (b - 1) * Adv ≤ C_H * ((b - 1) * S_V) := by
  have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hbm1); linarith
  have h5 : C_H * ((b - 1) * S_V) ≤ C_H * (2 * q) :=
  mul_le_mul_of_nonneg_left h2 (le_of_lt hCH)
  rw [div_le_iff₀ (by positivity : 0 < 2 * C_H)]; nlinarith
theorem character_telescoping_parity_identity (r : ℕ) :
1 - (-1 : ℝ) ^ r = 2 * ∑ a ∈ Finset.range r, (-1 : ℝ) ^ a := by
  induction r with
  | zero => simp
  | succ k ih =>
  rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring
end Research.PrimalSpanOneWayLifting
-- ============================================================================
-- 11. Research.TwoRoundGibbsMatroidLifting
-- ============================================================================
namespace Research.TwoRoundGibbsMatroidLifting
theorem single_coord_gibbs_exact_cancellation {P_b P_k b k : ℝ}
(hPb : 1 < P_b) (hPk : 0 < P_k) :
let q_S : ℝ := (P_k - 1) / (P_b - 1)
let α : ℝ := (P_b / P_k) * q_S
(1 - α = (1 / P_k) * (1 - q_S)) ∧
(α * (b - k) - k * (1 - α) + k - b * α = 0) := by
  dsimp only
  have hPb1 : P_b - 1 ≠ 0 := by linarith
  have hPk_ne : P_k ≠ 0 := ne_of_gt hPk
  constructor
  · field_simp; ring
  · ring
theorem matroid_extreme_point_sum_exact {P_b P_k : ℝ} (hPb : P_b ≠ 1) :
((P_k - 1) * P_b + (P_b - P_k)) / (P_b - 1) = P_k := by
  have hden : P_b - 1 ≠ 0 := sub_ne_zero.mpr hPb
  field_simp; ring
theorem n1_chi2_dominates_sqrt_hellinger {d M : ℝ}
(hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hM : 1 ≤ M) :
1 + ((M - 1) / 2) * (1 - Real.sqrt (1 - d ^ 2)) ≤ 1 + M * d ^ 2 := by
  have h1md2 : 0 ≤ 1 - d ^ 2 := by nlinarith
  have hs_nn : 0 ≤ Real.sqrt (1 - d ^ 2) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (1 - d ^ 2) ^ 2 = 1 - d ^ 2 := Real.sq_sqrt h1md2
  have hdiff : 1 - Real.sqrt (1 - d ^ 2) ≤ d ^ 2 := by nlinarith [hs_nn, hs_sq]
  nlinarith
theorem two_round_gibbs_lifting_chain {s_eps Adv W logM q1 q2 C : ℝ}
(hlogM : 0 < logM)
(hadv : (1 - 2 * s_eps) * Adv ≤ W)
(hgibbs : (logM / 2) * W ≤ q1 + C * q2) :
(1 - 2 * s_eps) * (logM / 2) * Adv ≤ q1 + C * q2 := by
  have h1 : (logM / 2) * ((1 - 2 * s_eps) * Adv) ≤ (logM / 2) * W :=
  mul_le_mul_of_nonneg_left hadv (by linarith)
  linarith
end Research.TwoRoundGibbsMatroidLifting
-- ============================================================================
-- 12. Research.MultiRoundChoiPetzLifting
-- ============================================================================
namespace Research.MultiRoundChoiPetzLifting
theorem elementary_V_exp_bound {V x : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1) (hx0 : 0 ≤ x) :
Real.exp x ≤ 1 + V * Real.exp (x / V) := by
  have hVne : V ≠ 0 := ne_of_gt hV0
  rcases le_total 1 x with hx1 | hx1
  · have hdiff : 1 / V - 1 ≤ x / V - x := by
  have h1 : 0 ≤ 1 / V - 1 := by rw [sub_nonneg, le_div_iff₀ hV0]; linarith
  have h2 : x / V - x = x * (1 / V - 1) := by field_simp
  rw [h2]; nlinarith
  have hexp1 : 1 / V ≤ Real.exp (1 / V - 1) := by
  have := Real.add_one_le_exp (1 / V - 1); linarith
  have hexp2 : Real.exp (1 / V - 1) ≤ Real.exp (x / V - x) := Real.exp_le_exp.mpr hdiff
  have hexp3 : 1 / V ≤ Real.exp (x / V) / Real.exp x := by
  rw [← Real.exp_sub]; exact le_trans hexp1 hexp2
  have hmul : Real.exp x ≤ V * Real.exp (x / V) := by
  have hex_pos : 0 < Real.exp x := Real.exp_pos x
  rw [div_le_div_iff₀ hV0 hex_pos] at hexp3; linarith
  linarith
  · have hlin : x / V ≤ Real.exp (x / V - 1) := by
  have := Real.add_one_le_exp (x / V - 1); linarith
  have hVe : Real.exp 1 * x ≤ V * Real.exp (x / V) := by
  rw [Real.exp_sub] at hlin
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_le_div_iff₀ hV0 he1_pos] at hlin; linarith
  have hconv : Real.exp x ≤ (1 - x) * Real.exp 0 + x * Real.exp 1 := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simpa using h
  rw [Real.exp_zero, mul_one] at hconv; linarith
theorem bernoulli_chi2_ref_min_ge {q p_bar : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
(1 : ℝ) ≤ p_bar ^ 2 / q + (1 - p_bar) ^ 2 / (1 - q) ∧
(4 : ℝ) ≤ 1 / q + 1 / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hprod : 0 < q * (1 - q) := mul_pos hq0 h1mq
  constructor
  · have hEq :
  p_bar ^ 2 / q + (1 - p_bar) ^ 2 / (1 - q) - 1 =
  (p_bar - q) ^ 2 / (q * (1 - q)) := by field_simp; ring
  have hnn : 0 ≤ (p_bar - q) ^ 2 / (q * (1 - q)) := div_nonneg (sq_nonneg _) (le_of_lt hprod)
  linarith
  · have hEq : 1 / q + 1 / (1 - q) - 4 = (1 - 2 * q) ^ 2 / (q * (1 - q)) := by field_simp; ring
  have hnn : 0 ≤ (1 - 2 * q) ^ 2 / (q * (1 - q)) := div_nonneg (sq_nonneg _) (le_of_lt hprod)
  linarith
theorem multi_round_influence_lifting_chain {eps I_f E_p logM q : ℝ}
(hlogM : 0 < logM)
(hEp : (1 - 2 * eps) ^ 2 * I_f ≤ E_p)
(hMGF : E_p * logM ≤ 2 * q) :
(1 / 2 : ℝ) * (1 - 2 * eps) ^ 2 * logM * I_f ≤ q := by
  have h1 : ((1 - 2 * eps) ^ 2 * I_f) * logM ≤ E_p * logM :=
  mul_le_mul_of_nonneg_right hEp (le_of_lt hlogM)
  linarith
end Research.TwoRoundGibbsMatroidLifting
-- ============================================================================
-- 13. Research.RoundByRoundDirectSumLifting
-- ============================================================================
namespace Research.RoundByRoundDirectSumLifting
theorem round_telescoping_direct_sum (f : ℕ → ℝ) (n : ℕ) :
∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring
theorem round_t_budget_le_two_q {f : ℕ → ℝ} {n : ℕ} {q_t : ℝ}
(hf0 : f 0 ≤ 2 * q_t) (hfn : 0 ≤ f n) :
∑ k ∈ Finset.range n, (f k - f (k + 1)) ≤ 2 * q_t := by
  rw [round_telescoping_direct_sum]; linarith
theorem sink_zero_input_degree_le_three {d1 d2 d3 d4 : ℕ}
(hsum : d1 + d2 + d3 + d4 = 6) :
¬ (d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1) := by omega
theorem sink_dist1_adversary_lb {t m1 m0 : ℝ}
(ht : 2 ≤ t) (hm1 : t - 2 ≤ m1) (hm0_pos : 0 < m0) (hm0_le : m0 ≤ 3) :
Real.sqrt ((t - 2) / 3) ≤ Real.sqrt (m1 / m0) := by
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hm0_pos]; nlinarith
theorem dist1_primal_span_lifting_assembly {c b gap Adv S1 S0 q : ℝ}
(hS1_nn : 0 ≤ S1) (hS0_nn : 0 ≤ S0) (hq_nn : 0 ≤ q)
(hS1_ub : S1 ≤ 2 * q) (hS0_ub : S0 ≤ 2 * q)
(hadv : c * (b - 1) * gap * Adv ≤ Real.sqrt (S1 * S0)) :
(c / 2) * gap * (b - 1) * Adv ≤ q := by
  have hprod : S1 * S0 ≤ (2 * q) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (S1 * S0) ≤ 2 * q := by
  calc Real.sqrt (S1 * S0) ≤ Real.sqrt ((2 * q) ^ 2) := Real.sqrt_le_sqrt hprod
  _ = 2 * q := Real.sqrt_sq (by linarith)
  linarith
end Research.RoundByRoundDirectSumLifting
