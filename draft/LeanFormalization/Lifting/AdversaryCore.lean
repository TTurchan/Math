import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Lifting/AdversaryCore.lean

Ported, fully proved adversary-method cores for rungs 1–2 of the quantum-lifting
programme (namespace `Lifting`). Each theorem is ported verbatim (modulo
namespace) from the quantum-lifting audit set in
`~/workspace/quantum-lifting/Research/`; the source file is cited above each
theorem. That audit set lives in a separate lake project and cannot be
imported here, so the statements and proofs are reproduced here.

Note on `gamma2Bound` (see `Basic.lean`): it is defined as an `sSup` over a
set of total weights that is not shown to be bounded above, and `sSup` of an
unbounded-above set in `ℝ` is `0` by Mathlib convention. No proved theorem in
this file manipulates `gamma2Bound`; all work is done at the weight-matrix
level (`AdmissibleAdversary`, `adversaryValue`) or at the level of the
pointwise inequalities below, where the `sSup` pathology cannot enter.
-/

namespace Lifting

section ABDKAdversaryEquivalence

/-- Source: `ABDKAdversaryAudit.lean`, `min_le_sqrt_mul`.
Core of Adv⁺(f) ≤ CAdv(f): the minimum of two nonnegative reals is at most
their geometric mean. -/
theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hmin_nn : 0 ≤ min a b := le_min ha hb
  rw [← Real.sqrt_sq hmin_nn]
  apply Real.sqrt_le_sqrt
  have h1 : min a b ≤ a := min_le_left a b
  have h2 : min a b ≤ b := min_le_right a b
  nlinarith

/-- Source: `ABDKAdversaryAudit.lean`, `sum_min_le_sum_sqrt`.
Summed form of `min_le_sqrt_mul`. -/
theorem sum_min_le_sum_sqrt {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i) :
    ∑ i ∈ S, min (p i) (q i) ≤ ∑ i ∈ S, Real.sqrt (p i * q i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact min_le_sqrt_mul (hp i hi) (hq i hi)

/-- Source: `ABDKAdversaryAudit.lean`, private helper `finset_cauchy_schwarz_sq`.
Cauchy–Schwarz in squared form, proved by the Lagrange identity. -/
private lemma finset_cauchy_schwarz_sq {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp :
      ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2)) - 2 * (∑ i ∈ S, a i * b i) ^ 2 := by
    have h1 :
        ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
          ∑ i ∈ S, ∑ j ∈ S,
            ((a i) ^ 2 * (b j) ^ 2 - 2 * ((a i * b i) * (a j * b j)) + (a j) ^ 2 * (b i) ^ 2) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Source: `ABDKAdversaryAudit.lean`, `abdk_quadratic_relation_core`.
Load-bearing algebraic core of Anshu–Ben-David–Kundu (CCC 2021,
arXiv:2012.03415): CAdv(f) ≤ 2 · Adv⁺(f)² universally, in the form
(∑ √{pᵢqᵢ})² ≤ 2 ∑ min(pᵢ, qᵢ) for sub-probability distributions `p`, `q`. -/
theorem abdk_quadratic_relation_core {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hp_sum : ∑ i ∈ S, p i ≤ 1) (hq_sum : ∑ i ∈ S, q i ≤ 1) :
    (∑ i ∈ S, Real.sqrt (p i * q i)) ^ 2 ≤ 2 * ∑ i ∈ S, min (p i) (q i) := by
  let a : ι → ℝ := fun i => Real.sqrt (min (p i) (q i))
  let b : ι → ℝ := fun i => Real.sqrt (max (p i) (q i))
  have hprod : ∑ i ∈ S, Real.sqrt (p i * q i) = ∑ i ∈ S, a i * b i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a, b]
    rw [← Real.sqrt_mul (le_min (hp i hi) (hq i hi))]
    congr 1
    rcases le_total (p i) (q i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]
  rw [hprod]
  have hcs := finset_cauchy_schwarz_sq S a b
  have ha2 : ∑ i ∈ S, (a i) ^ 2 = ∑ i ∈ S, min (p i) (q i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (le_min (hp i hi) (hq i hi))
  have hb2 : ∑ i ∈ S, (b i) ^ 2 = ∑ i ∈ S, max (p i) (q i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (le_trans (hp i hi) (le_max_left _ _))
  have hmax_le : ∑ i ∈ S, max (p i) (q i) ≤ 2 := by
    have hpt : ∑ i ∈ S, max (p i) (q i) ≤ ∑ i ∈ S, (p i + q i) := by
      apply Finset.sum_le_sum
      intro i hi
      rcases le_total (p i) (q i) with hle | hle
      · rw [max_eq_right hle]; linarith [hp i hi]
      · rw [max_eq_left hle]; linarith [hq i hi]
    rw [Finset.sum_add_distrib] at hpt
    linarith
  have hmin_nn : 0 ≤ ∑ i ∈ S, min (p i) (q i) :=
    Finset.sum_nonneg (fun i hi => le_min (hp i hi) (hq i hi))
  rw [ha2, hb2] at hcs
  nlinarith

end ABDKAdversaryEquivalence

section LasVegasGamma2Duality

/-- Source: `LasVegasGamma2AndHighDimQSZK.lean`, private helper
`lv_pointwise_min_le_mul`. -/
private lemma lv_pointwise_min_le_mul {w p : ℝ} (hp_lo : (1 : ℝ) / 2 ≤ p) (hp_hi : p ≤ 1) :
    min ((1 / 2 : ℝ) * w) w ≤ w * p := by
  rcases le_total 0 w with hw | hw
  · have hmin : min ((1 / 2 : ℝ) * w) w = (1 / 2) * w := min_eq_left (by linarith)
    rw [hmin]
    nlinarith
  · have hmin : min ((1 / 2 : ℝ) * w) w = w := min_eq_right (by linarith)
    rw [hmin]
    nlinarith

/-- Source: `LasVegasGamma2AndHighDimQSZK.lean`, `gamma2_lv_weak_duality`.
Weak duality for the Las Vegas factorization norm γ₂^{LV}(F): on the
1-fibre of `F`, the pointwise weight `min (W/2) W` is dominated by `W · P`
whenever `1/2 ≤ P ≤ 1` there, and `P` vanishes on the 0-fibre. -/
theorem gamma2_lv_weak_duality {ι : Type*} (s : Finset ι)
    (F : ι → Bool) (P W : ι → ℝ)
    (hzero : ∀ i ∈ s, F i = false → P i = 0)
    (hone : ∀ i ∈ s, F i = true → (1 : ℝ) / 2 ≤ P i ∧ P i ≤ 1) :
    ∑ i ∈ s.filter (fun i => F i = true), min ((1 / 2 : ℝ) * W i) (W i) ≤
      ∑ i ∈ s, W i * P i := by
  have hsplit :
      ∑ i ∈ s, W i * P i =
        ∑ i ∈ s.filter (fun i => F i = true), W i * P i +
          ∑ i ∈ s.filter (fun i => ¬ (F i = true)), W i * P i := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun i => F i = true) (fun i => W i * P i)).symm
  have hzero_sum : ∑ i ∈ s.filter (fun i => ¬ (F i = true)), W i * P i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hmem : i ∈ s := (Finset.mem_filter.mp hi).1
    have hnot : ¬ (F i = true) := (Finset.mem_filter.mp hi).2
    have hfalse : F i = false := Bool.eq_false_iff.mpr hnot
    rw [hzero i hmem hfalse, mul_zero]
  rw [hsplit, hzero_sum, add_zero]
  apply Finset.sum_le_sum
  intro i hi
  have hmem : i ∈ s := (Finset.mem_filter.mp hi).1
  have htrue : F i = true := (Finset.mem_filter.mp hi).2
  rcases hone i hmem htrue with ⟨hlo, hhi⟩
  exact lv_pointwise_min_le_mul hlo hhi

end LasVegasGamma2Duality

section QSZKToQD

/-- Source: `QSZKLiftingCore.lean`, `qszk_to_qd_exact_margin`.
Exact constant-free core of QD(f) ≤ QSZK(f): from a pseudometric `d` with
`d ρx σx ≥ 2/3` and `d ρy σy ≤ 1/3`, the averaged distance
`(d ρx ρy + d σx σy)/2` is at least `1/6`, by two triangle inequalities. -/
theorem qszk_to_qd_exact_margin {α : Type*} (d : α → α → ℝ)
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    {ρx σx ρy σy : α}
    (h1 : (2 : ℝ) / 3 ≤ d ρx σx)
    (h0 : d ρy σy ≤ 1 / 3) :
    (1 : ℝ) / 6 ≤ (1 / 2) * (d ρx ρy + d σx σy) := by
  have hstep1 : d ρx σx ≤ d ρx ρy + d ρy σx := htri ρx ρy σx
  have hstep2 : d ρy σx ≤ d ρy σy + d σy σx := htri ρy σy σx
  have hswap : d σy σx = d σx σy := hsym σy σx
  linarith

end QSZKToQD

section ConnesAdversaryTelescope

/-- Source: `GeneralLiftingAndQM.lean`, `telescope_abs_le`.
Telescoping bound: a walk with steps of size at most `δ` moves at most `T * δ`
in `T` steps. -/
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

/-- Source: `GeneralLiftingAndQM.lean`, `adversary_connes_telescope_lb`.
Shared Lipschitz-dual core of Connes distance and the adversary method: if
the walk separates by at least `Δ` after `T` steps of size at most `δ`,
then `T ≥ Δ / δ`. -/
theorem adversary_connes_telescope_lb (x : ℕ → ℝ) {δ Δ : ℝ} (T : ℕ)
    (hδ : 0 < δ) (hstep : ∀ k < T, |x (k + 1) - x k| ≤ δ)
    (hsep : Δ ≤ |x T - x 0|) :
    Δ / δ ≤ (T : ℝ) := by
  have htel := telescope_abs_le x (le_of_lt hδ) T hstep
  exact (div_le_iff₀ hδ).mpr (le_trans hsep htel)

end ConnesAdversaryTelescope

section Assembly

/-- Assembly of the ABDK core with the γ₂ weak duality (rung 1 chaining).
For sub-probability distributions `p`, `q` on a finite index type, weights
`W i = min (p i) (q i)`, and a function `P` with `1/2 ≤ P i ≤ 1` everywhere,
`(∑ √{pᵢqᵢ})² ≤ 4 ∑ Wᵢ Pᵢ`.

Chain: `abdk_quadratic_relation_core` gives `(∑ √)² ≤ 2 ∑ W`; the γ₂ lemma
with `F ≡ true` gives `∑ min (W/2) W = (1/2) ∑ W ≤ ∑ W · P`, so
`∑ W ≤ 2 ∑ W · P`; combining gives the claim. This is the first rung-1
assembly: the ABDK quadratic relation feeding the γ₂ dual bound. -/
theorem abdk_gamma2_assembly {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (P : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp_sum : ∑ i, p i ≤ 1) (hq_sum : ∑ i, q i ≤ 1)
    (hP : ∀ i, (1 : ℝ) / 2 ≤ P i ∧ P i ≤ 1) :
    (∑ i, Real.sqrt (p i * q i)) ^ 2 ≤
      4 * ∑ i, min (p i) (q i) * P i := by
  have hWnn : ∀ i, 0 ≤ min (p i) (q i) := fun i => le_min (hp i) (hq i)
  have habdk := abdk_quadratic_relation_core Finset.univ p q
    (fun i _ => hp i) (fun i _ => hq i) hp_sum hq_sum
  have hgam := gamma2_lv_weak_duality Finset.univ (fun _ => true) P
    (fun i => min (p i) (q i))
    (fun i _ h => by simp at h)
    (fun i _ _ => hP i)
  have hfil : Finset.univ.filter (fun i : ι => (fun _ => true) i = true) =
      Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  rw [hfil] at hgam
  have hmin : ∀ i : ι,
      min ((1 / 2 : ℝ) * min (p i) (q i)) (min (p i) (q i)) =
        (1 / 2) * min (p i) (q i) :=
    fun i => min_eq_left (by linarith [hWnn i])
  simp only [hmin] at hgam
  rw [← Finset.mul_sum] at hgam
  linarith

end Assembly

end Lifting
