/-
  Sumset M1 lemma FALSE (rank 43).
  Source: ~/workspace/factoring/analysis-factoring-sumset.md.
  Status: DRAFT, step 1 (writing only; nothing compiled; bug-fixing is step 2).
  Mathlib is assumed available for the statements below (`import Mathlib`);
  a Mathlib fetch is running in the background and is assumed NOT to have
  succeeded here, so nothing in this file has been checked against Mathlib.
  Statements are taken from the note as given; primary sources were not
  re-read. Caveats recorded in LEDGER.md.
  First missing lemma / framework: Cauchy–Schwarz for finite sums (in Mathlib)
  plus the divisor-summatory estimate `P = r log r + O (r)` and the range bound
  `V ≤ V_b`; the asymptotic passage (`Q / (r² (log r)⁴) → ∞`) needs
  `Asymptotics` machinery.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Notation
import Mathlib.Algebra.Order.Chebyshev

open scoped BigOperators
open Asymptotics

/-- `C_k = ⌈2√(Nk)⌉` (note §1). -/
noncomputable def sumsetC (k N : ℕ) : ℕ := ⌈2 * Real.sqrt ((N : ℝ) * k)⌉₊

/-- `E_{a,b} = aN + b - C_{ab}` as an integer (note §1). -/
noncomputable def sumsetE (a b N : ℕ) : ℤ := (a : ℤ) * N + b - sumsetC (a * b) N

/-- The pairs `(a, b)` with `a, b ≥ 1` and `ab ≤ r`. -/
def sumsetPairs (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ r)

/-- Number of pairs `m = D (r) = #{(a,b) : ab ≤ r} = ∑_{k ≤ r} τ (k)`
(note §1); `D (100) = 482`, `D (1000) = 7069`. -/
noncomputable def sumsetP (r : ℕ) : ℕ := (sumsetPairs r).card

/-- `h (s) = #{ordered pairs (i, j), i ≠ j, E_i + E_j = s}` (note §2). -/
noncomputable def sumsetH (N r s : ℕ) : ℕ :=
  ((sumsetPairs r ×ˢ sumsetPairs r).filter
    (fun p => p.1 ≠ p.2 ∧
      sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ))).card

/-- `Q (r, N) = ∑_s h (s) ^ 2 - 2P (P - 1)` (note §2), the number of ordered
quadruples of distinct pairs with `E₁ - E₂ + E₃ - E₄ = 0`. The sum is over
`s < 2 * (r * N + r)` (each `E ≤ r * N + r`). -/
noncomputable def sumsetQ (N r : ℕ) : ℤ :=
  (∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℤ)) ^ 2)
    - 2 * (sumsetP r : ℤ) * ((sumsetP r : ℤ) - 1)

/-- AM-GM: `2√(Nab) ≤ aN + b`. -/
private theorem amgm_two_sqrt_le (N a b : ℕ) :
    2 * Real.sqrt ((N : ℝ) * (a * b)) ≤ (a : ℝ) * N + b := by
  have e1 : (Real.sqrt ((a : ℝ) * N)) ^ 2 = (a : ℝ) * N :=
    Real.sq_sqrt (by positivity)
  have e2 : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have e3 : Real.sqrt ((a : ℝ) * N) * Real.sqrt (b : ℝ)
      = Real.sqrt ((N : ℝ) * (a * b)) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ (a : ℝ) * N)]
    congr 1
    ring
  have hnn : (0:ℝ) ≤ (Real.sqrt ((a : ℝ) * N) - Real.sqrt (b : ℝ)) ^ 2 := sq_nonneg _
  rw [sub_sq, e1, e2] at hnn
  rw [← e3]
  linarith

/-- `C_{ab} ≤ aN + b`. -/
private theorem sumsetC_le (a b N : ℕ) :
    (sumsetC (a * b) N : ℝ) ≤ (a : ℝ) * N + b := by
  have h : sumsetC (a * b) N ≤ a * N + b := by
    unfold sumsetC
    rw [Nat.ceil_le]
    push_cast
    exact amgm_two_sqrt_le N a b
  exact_mod_cast h

/-- `E_{a,b} ≥ 0`. -/
private theorem sumsetE_nonneg (a b N : ℕ) : 0 ≤ sumsetE a b N := by
  have hC : sumsetC (a * b) N ≤ a * N + b := by
    have h := sumsetC_le a b N
    rw [show ((a : ℝ) * N + b) = ((a * N + b : ℕ) : ℝ) by simp] at h
    exact_mod_cast h
  simp only [sumsetE]
  have hC' : ((sumsetC (a * b) N : ℕ) : ℤ) ≤ (a : ℤ) * N + b := by
    have h3 : ((a * N + b : ℕ) : ℤ) = (a : ℤ) * N + b := by simp
    rw [← h3]
    exact_mod_cast hC
  linarith

/-- Coordinates of a pair are between `1` and `r`. -/
private theorem mem_sumsetPairs_bounds {r : ℕ} {p : ℕ × ℕ} (hp : p ∈ sumsetPairs r) :
    1 ≤ p.1 ∧ p.1 ≤ r ∧ 1 ≤ p.2 ∧ p.2 ≤ r := by
  simp only [sumsetPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨h1, h2⟩, ha, hb, hab⟩ := hp
  refine ⟨ha, ?_, hb, ?_⟩
  · have hle : p.1 * 1 ≤ p.1 * p.2 := Nat.mul_le_mul (le_refl _) hb
    simpa using le_trans hle hab
  · have hle : 1 * p.2 ≤ p.1 * p.2 := Nat.mul_le_mul ha (le_refl _)
    simpa using le_trans hle hab

/-- `E_{a,b} ≤ rN + r` for a pair. -/
private theorem sumsetE_le {N r a b : ℕ} (hp : (a, b) ∈ sumsetPairs r) :
    sumsetE a b N ≤ (r : ℤ) * N + r := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_sumsetPairs_bounds hp
  simp only [sumsetE]
  have hC : (0:ℤ) ≤ (sumsetC (a * b) N : ℤ) := by exact_mod_cast Nat.zero_le _
  have ha2' : (a : ℤ) ≤ r := by exact_mod_cast ha2
  have hb2' : (b : ℤ) ≤ r := by exact_mod_cast hb2
  have hN : (0:ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.zero_le _
  have hle : (a : ℤ) * N ≤ (r : ℤ) * N := by
    have h := mul_le_mul_of_nonneg_right ha2' hN
    linarith [h]
  linarith

/-- A nonnegative integer `e < K` is counted exactly once by `∑ s ∈ range K, [e = s]`. -/
private theorem sum_ite_eq_toNat {e : ℤ} {K : ℕ} (h0 : 0 ≤ e) (hK : e < (K : ℤ)) :
    ∑ s ∈ Finset.range K, (if e = (s : ℤ) then (1 : ℕ) else 0) = 1 := by
  have hn : (e.toNat : ℤ) = e := Int.toNat_of_nonneg h0
  have hlt : e.toNat < K := by
    have h2 : (e.toNat : ℤ) < (K : ℤ) := by rw [hn]; exact hK
    exact_mod_cast h2
  calc ∑ s ∈ Finset.range K, (if e = (s : ℤ) then (1 : ℕ) else 0)
      = ∑ s ∈ Finset.range K, (if e.toNat = s then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : e.toNat = s
        · rw [ite_eq_left hs, ite_eq_left]
          rw [← hn, hs]
        · rw [ite_eq_right hs, ite_eq_right]
          intro hEq
          apply hs
          have h2 : (e.toNat : ℤ) = (s : ℤ) := by rw [hn]; exact hEq
          exact Int.natCast_inj.mp h2
    _ = 1 := by
        rw [Finset.sum_ite_eq]
        rw [ite_eq_left (Finset.mem_range.mpr hlt)]

/-- `∑_s h(s) = P(P-1)`: every ordered pair of distinct pairs contributes once. -/
private theorem sum_sumsetH (N r : ℕ) :
    ∑ s ∈ Finset.range (2 * (r * N + r) + 1), sumsetH N r s
      = sumsetP r * (sumsetP r - 1) := by
  set K := 2 * (r * N + r) + 1 with hK
  calc ∑ s ∈ Finset.range K, sumsetH N r s
      = ∑ s ∈ Finset.range K, ∑ p ∈ (sumsetPairs r ×ˢ sumsetPairs r),
          (if p.1 ≠ p.2 ∧ sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ)
            then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [sumsetH, Finset.card_filter]
    _ = ∑ p ∈ (sumsetPairs r ×ˢ sumsetPairs r), ∑ s ∈ Finset.range K,
          (if p.1 ≠ p.2 ∧ sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ)
            then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ (sumsetPairs r ×ˢ sumsetPairs r), (if p.1 ≠ p.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hne : p.1 ≠ p.2
        · rw [ite_eq_left hne]
          have h0 : 0 ≤ sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N :=
            add_nonneg (sumsetE_nonneg p.1.1 p.1.2 N) (sumsetE_nonneg p.2.1 p.2.2 N)
          have hlt : sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N < (K : ℤ) := by
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            have e1 := sumsetE_le (N := N) hp1
            have e2 := sumsetE_le (N := N) hp2
            have hK' : ((K : ℤ)) = 2 * ((r : ℤ) * N + r) + 1 := by
              simp only [hK]
              push_cast
              ring
            rw [hK']
            linarith
          have hsum := sum_ite_eq_toNat h0 hlt
          -- `if p.1 ≠ p.2 ∧ E = s` is `if E = s` once `p.1 ≠ p.2` is known.
          have hiff : ∀ s : ℕ, (if p.1 ≠ p.2 ∧
              sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ) then (1 : ℕ) else 0)
              = (if sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ)
                then 1 else 0) := by
            intro s
            by_cases hs : sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ)
            · rw [ite_eq_left ⟨hne, hs⟩, ite_eq_left hs]
            · rw [ite_eq_right (fun h => hs h.2), ite_eq_right hs]
          rw [Finset.sum_congr rfl (fun s _ => hiff s)]
          exact hsum
        · rw [ite_eq_right hne]
          apply Finset.sum_eq_zero
          intro s _
          rw [ite_eq_right]
          intro hcon
          exact hne hcon.1
    _ = ((sumsetPairs r ×ˢ sumsetPairs r).filter (fun p => p.1 ≠ p.2)).card := by
        rw [Finset.card_filter]
    _ = sumsetP r * (sumsetP r - 1) := by
        have hoff : (sumsetPairs r ×ˢ sumsetPairs r).filter (fun p => p.1 ≠ p.2)
            = (sumsetPairs r).offDiag := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne⟩
            exact ⟨h1, h2, hne⟩
          · rintro ⟨h1, h2, hne⟩
            exact ⟨⟨h1, h2⟩, hne⟩
        rw [hoff, Finset.offDiag_card, sumsetP]
        rw [Nat.mul_sub_one]

/-- For a pair, `C_{ab} < 2√(Nr) + 1`. -/
private theorem sumsetC_lt {N r a b : ℕ} (hp : (a, b) ∈ sumsetPairs r) :
    (sumsetC (a * b) N : ℝ) < 2 * Real.sqrt ((N : ℝ) * r) + 1 := by
  have h1 : (sumsetC (a * b) N : ℝ)
      < 2 * Real.sqrt ((N : ℝ) * ((a * b : ℕ) : ℝ)) + 1 := by
    have h0 : (0:ℝ) ≤ 2 * Real.sqrt ((N : ℝ) * ((a * b : ℕ) : ℝ)) := by positivity
    have h := Nat.ceil_lt_add_one h0
    exact h
  have hab : a * b ≤ r := by
    have h := hp
    simp only [sumsetPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact h.2.2.2
  have h2 : Real.sqrt ((N : ℝ) * ((a * b : ℕ) : ℝ)) ≤ Real.sqrt ((N : ℝ) * r) := by
    apply Real.sqrt_le_sqrt
    have h3 : (((a * b : ℕ) : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- For a pair, `b - C_{ab} > -2√(Nr)` (as a real number). -/
private theorem sumset_b_sub_C_gt {N r a b : ℕ} (hp : (a, b) ∈ sumsetPairs r) :
    (-2 * Real.sqrt ((N : ℝ) * r) : ℝ)
      < (b : ℝ) - (sumsetC (a * b) N : ℝ) := by
  have hC := sumsetC_lt (N := N) hp
  have hb1 : (1:ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_sumsetPairs_bounds hp).2.2.1
  linarith

/-- For a pair, `b - C_{ab} ≤ r`. -/
private theorem sumset_b_sub_C_le {N r a b : ℕ} (hp : (a, b) ∈ sumsetPairs r) :
    (b : ℤ) - (sumsetC (a * b) N : ℤ) ≤ (r : ℤ) := by
  have hb2 : b ≤ r := (mem_sumsetPairs_bounds hp).2.2.2
  have hb2' : (b : ℤ) ≤ (r : ℤ) := by exact_mod_cast hb2
  have hC0 : (0:ℤ) ≤ (sumsetC (a * b) N : ℤ) := by exact_mod_cast Nat.zero_le _
  linarith

/-- The number of `s` with `h(s) ≠ 0` is at most `(2r-1)(2r+1+⌈4√(Nr)⌉₊)`. -/
private theorem card_support_le (N r : ℕ) :
    ((Finset.range (2 * (r * N + r) + 1)).filter (fun s => sumsetH N r s ≠ 0)).card
      ≤ (2 * r - 1) * (2 * r + 1 + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊) := by
  set T : Finset ℕ := Finset.Icc 2 (2 * r) with hT
  set Rset : Finset ℤ :=
    Finset.Icc (-(⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℤ)) (2 * r : ℤ) with hR
  have hsub : (Finset.range (2 * (r * N + r) + 1)).filter (fun s => sumsetH N r s ≠ 0)
      ⊆ (T ×ˢ Rset).image (fun q : ℕ × ℤ => (q.1 * (N : ℤ) + q.2).toNat) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hsK, hs0⟩ := hs
    have hex : ∃ p ∈ (sumsetPairs r ×ˢ sumsetPairs r),
        p.1 ≠ p.2 ∧ sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N = (s : ℤ) := by
      rw [sumsetH] at hs0
      have hne : ((sumsetPairs r ×ˢ sumsetPairs r).filter
          (fun p => p.1 ≠ p.2 ∧ sumsetE p.1.1 p.1.2 N + sumsetE p.2.1 p.2.2 N
            = (s : ℤ))).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
      obtain ⟨p, hp⟩ := hne
      rw [Finset.mem_filter] at hp
      exact ⟨p, hp.1, hp.2⟩
    obtain ⟨p, hp, hne, hsum⟩ := hex
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨a11, a12, a21, a22⟩ := mem_sumsetPairs_bounds hp1
    obtain ⟨b11, b12, b21, b22⟩ := mem_sumsetPairs_bounds hp2
    refine Finset.mem_image.mpr ⟨(p.1.1 + p.2.1,
      (p.1.2 : ℤ) - sumsetC (p.1.1 * p.1.2) N
        + ((p.2.2 : ℤ) - sumsetC (p.2.1 * p.2.2) N)), ?_, ?_⟩
    · rw [Finset.mem_product]
      constructor
      · rw [hT, Finset.mem_Icc]
        constructor <;> omega
      · rw [hR, Finset.mem_Icc]
        constructor
        · -- `R > -⌈4√(Nr)⌉₊`, hence `R ≥ -⌈4√(Nr)⌉₊`.
          have g1 := sumset_b_sub_C_gt (N := N) hp1
          have g2 := sumset_b_sub_C_gt (N := N) hp2
          have hceil : (4 * Real.sqrt ((N : ℝ) * r) : ℝ)
              ≤ (⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℝ) := Nat.le_ceil _
          have hgt : ((-(⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℤ) : ℝ))
              < (((p.1.2 : ℤ) - sumsetC (p.1.1 * p.1.2) N
                + ((p.2.2 : ℤ) - sumsetC (p.2.1 * p.2.2) N)) : ℝ) := by
            push_cast
            linarith
          exact_mod_cast hgt.le
        · have l1 := sumset_b_sub_C_le (N := N) hp1
          have l2 := sumset_b_sub_C_le (N := N) hp2
          have hr : (r : ℤ) ≤ (2 * r : ℤ) := by omega
          linarith
    · have hEq : ((p.1.1 + p.2.1 : ℕ) * (N : ℤ)
          + ((p.1.2 : ℤ) - sumsetC (p.1.1 * p.1.2) N
            + ((p.2.2 : ℤ) - sumsetC (p.2.1 * p.2.2) N))) = (s : ℤ) := by
        simp only [sumsetE] at hsum
        push_cast
        linarith [hsum]
      rw [hEq]
      exact Int.toNat_natCast s
  calc ((Finset.range (2 * (r * N + r) + 1)).filter (fun s => sumsetH N r s ≠ 0)).card
      ≤ ((T ×ˢ Rset).image (fun q : ℕ × ℤ => (q.1 * (N : ℤ) + q.2).toNat)).card :=
        Finset.card_le_card hsub
    _ ≤ (T ×ˢ Rset).card := Finset.card_image_le
    _ = T.card * Rset.card := Finset.card_product _ _
    _ = (2 * r - 1) * (2 * r + 1 + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊) := by
        rw [hT, hR, Nat.card_Icc, Int.card_Icc]
        have h1 : 2 * r + 1 - 2 = 2 * r - 1 := by omega
        have h2 : (2 * (r : ℤ) + 1 - -(⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℤ)).toNat
            = 2 * r + 1 + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ := by
          rw [show (2 * (r : ℤ) + 1 - -(⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℤ))
              = ((2 * r + 1 + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℕ) : ℤ) by
            push_cast
            ring]
          exact Int.toNat_natCast _
        rw [h1, h2]

/-- Stage 4: the Cauchy–Schwarz assembly for `sumset_Q_lower_bound`. -/
private theorem sumset_Q_lower_bound_aux {N r : ℕ} :
    ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2 /
        ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
      - 2 * (sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1) ≤ (sumsetQ N r : ℝ) := by
  set supp := (Finset.range (2 * (r * N + r) + 1)).filter
    (fun s => sumsetH N r s ≠ 0) with hsupp
  by_cases hP : sumsetP r = 0
  · have hLHS : ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2 /
          ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
        - 2 * (sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1) = 0 := by
      rw [hP]
      norm_num
    rw [hLHS]
    have hnn : (0:ℤ) ≤ ∑ s ∈ Finset.range (2 * (r * N + r) + 1),
        (sumsetH N r s : ℤ) ^ 2 :=
      Finset.sum_nonneg (fun s _ => by positivity)
    have hQ' : sumsetQ N r
        = ∑ s ∈ Finset.range (2 * (r * N + r) + 1), (sumsetH N r s : ℤ) ^ 2 := by
      simp [sumsetQ, hP]
    rw [hQ']
    exact_mod_cast hnn
  · have hP1 : 1 ≤ sumsetP r := Nat.one_le_iff_ne_zero.mpr hP
    have hr1 : 1 ≤ r := by
      by_contra hr
      push Not at hr
      have hr0 : r = 0 := by omega
      subst hr0
      have hPairs : sumsetPairs 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨ha1, -, hb1, -⟩ := mem_sumsetPairs_bounds hp
        have hab : p.1 * p.2 ≤ 0 := by
          have h := hp
          simp only [sumsetPairs, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at h
          exact h.2.2.2
        have hpos : 0 < p.1 * p.2 := Nat.mul_pos ha1 hb1
        omega
      simp only [sumsetP, hPairs, Finset.card_empty] at hP1
      omega
    have hr1' : (1:ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hVb : (0:ℝ) < (2 * (r : ℝ) - 1)
        * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2) := by
      have h1 : (0:ℝ) < 2 * (r : ℝ) - 1 := by linarith
      have h2 : (0:ℝ) < 4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2 := by
        have hsq : (0:ℝ) ≤ Real.sqrt ((N : ℝ) * r) := by positivity
        linarith
      exact mul_pos h1 h2
    have hcard : (supp.card : ℝ) ≤ (2 * (r : ℝ) - 1)
        * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2) := by
      have hnat := card_support_le N r
      have hceil : ((⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ : ℝ))
          < 4 * Real.sqrt ((N : ℝ) * r) + 1 := by
        have h0 : (0:ℝ) ≤ 4 * Real.sqrt ((N : ℝ) * r) := by positivity
        exact Nat.ceil_lt_add_one h0
      have hnatR : (supp.card : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ)
          * (2 * (r : ℝ) + 1 + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊) := by
        exact_mod_cast hnat
      have hsub : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : (1:ℕ) ≤ 2 * r)]
        simp
      have hnonneg : (0:ℝ) ≤ 2 * (r : ℝ) + 1
          + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊ := by positivity
      calc (supp.card : ℝ)
          ≤ ((2 * r - 1 : ℕ) : ℝ) * (2 * (r : ℝ) + 1
              + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊) := hnatR
        _ ≤ (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1
              + ⌈4 * Real.sqrt ((N : ℝ) * r)⌉₊) := by
            rw [hsub]
        _ ≤ (2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r)
              + 2 * (r : ℝ) + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith [hceil]
    have hsum : ∑ s ∈ supp, (sumsetH N r s : ℝ)
        = (sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1) := by
      have h1 : ∑ s ∈ supp, (sumsetH N r s : ℝ)
          = ∑ s ∈ Finset.range (2 * (r * N + r) + 1), (sumsetH N r s : ℝ) := by
        apply Finset.sum_subset
        · intro s hs
          exact Finset.mem_of_mem_filter s hs
        · intro s hs hs'
          rw [hsupp] at hs'
          simp only [Finset.mem_filter] at hs'
          push Not at hs'
          have h0 : sumsetH N r s = 0 := hs' hs
          rw [h0]
          norm_num
      rw [h1]
      have h3 : ((∑ s ∈ Finset.range (2 * (r * N + r) + 1), sumsetH N r s : ℕ) : ℝ)
          = ((sumsetP r * (sumsetP r - 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_sumsetH N r
      have h4 : ((sumsetP r * (sumsetP r - 1) : ℕ) : ℝ)
          = (sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hP1, Nat.cast_one]
      rw [h4] at h3
      push_cast at h3
      exact h3
    have hsq : ∑ s ∈ supp, ((sumsetH N r s : ℝ)) ^ 2
        = ∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2 := by
      apply Finset.sum_subset
      · intro s hs
        exact Finset.mem_of_mem_filter s hs
      · intro s hs hs'
        rw [hsupp] at hs'
        simp only [Finset.mem_filter] at hs'
        push Not at hs'
        have h0 : sumsetH N r s = 0 := hs' hs
        rw [h0]
        norm_num
    have hcauchy := sq_sum_le_card_mul_sum_sq (s := supp)
      (f := fun s => (sumsetH N r s : ℝ))
    rw [hsum, hsq] at hcauchy
    have hmain : ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2
        ≤ ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
          * ∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2 := by
      calc ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2
          ≤ (supp.card : ℝ) * ∑ s ∈ Finset.range (2 * (r * N + r) + 1),
              ((sumsetH N r s : ℝ)) ^ 2 := hcauchy
        _ ≤ ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
            * ∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right hcard
          apply Finset.sum_nonneg
          intro s _
          positivity
    have hdiv : ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2 /
          ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
        ≤ ∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hVb]
      calc ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2
          ≤ ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
            * ∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2 := hmain
        _ = (∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2)
            * ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2)) := by
          ring
    have hQ : (sumsetQ N r : ℝ)
        = (∑ s ∈ Finset.range (2 * (r * N + r) + 1), ((sumsetH N r s : ℝ)) ^ 2)
          - 2 * (sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1) := by
      simp only [sumsetQ]
      norm_cast
    rw [hQ]
    linarith [hdiv]

/-- Rank 43, Theorem 1 (note §2), non-asymptotic core: for fixed `N`,
`Q (r, N) ≥ (P (P - 1))² / V_b - 2P (P - 1)` where `V_b` is the range bound
`V ≤ V_b := (2r - 1) (4√(Nr) + 2r + 2) = O (r^{3/2} √N)`. Proof (from the
note): Cauchy, `∑_s h (s)² ≥ (∑_s h (s))² / V ≥ (P (P - 1))² / V_b`; insert
`P = r log r + O (r)` and `V_b = 8√N · r^{3/2} (1 + o (1))` to get
`Q ≥ r^{5/2} (log r)⁴ / (8√N) · (1 + o (1))`, so `Q / (r² (log r)⁴) → ∞`
and Lemma_F is false. The asymptotic passage is recorded in the ledger, not
formalized here. Caveat (note §2): the bound is asymptotic only — it exceeds
the ordered C₄ bound `r² (log r)⁴ / 8` only once `r ≳ N`, whereas the fitted
count crosses near `r ≈ 2700` for `N ≈ 10⁸` (extrapolation, not measured); the
theorem is an asymptotic refutation, not a certified crossing. -/
theorem sumset_Q_lower_bound {N r : ℕ} :
    ((sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1)) ^ 2 /
        ((2 * (r : ℝ) - 1) * (4 * Real.sqrt ((N : ℝ) * r) + 2 * (r : ℝ) + 2))
      - 2 * (sumsetP r : ℝ) * ((sumsetP r : ℝ) - 1) ≤ (sumsetQ N r : ℝ) := by
  exact sumset_Q_lower_bound_aux

/-- `max_s h (s)` (note §4). -/
noncomputable def sumsetMaxH (N r : ℕ) : ℕ :=
  Finset.sup (Finset.range (2 * (r * N + r) + 1)) (sumsetH N r)

/-- Estimate (H), OPEN (note §4): in the diagonal regime `N ≍ r³`,
`max_s h (s) = O (log r)` — in fact `o ((log r)²)` suffices. Stated here as a
`Prop` via `Asymptotics.IsLittleO`, with `N = r³` as the clean representative
of the diagonal regime (the note: in the application `N_r` is a semiprime and
`r = ⌊N_r^{1/3}⌋`; the counting uses only `N_r ≍ r³`, not primality). It is
NOT a theorem. Numerical support (note §4, UNPROVED): max `h` = 8, 8, 10, 14
at diagonal `r` = 50, 80, 120, 200 (max `h / ln r` = 2.0, 1.8, 2.1, 2.6).
(H) with `O (log r)` gives `Q ≤ O (log r) · (r log r)² = O (r² (log r)³)` —
exactly the sufficient bound of the lemma. (H) cannot hold at fixed `N` for
large `r` (Theorem 1 plus `Q ≤ (max h) P²` forces `max h ≳ √r / (log r)²`
eventually at fixed `N`). -/
def EstimateH : Prop :=
  (fun r => ((sumsetMaxH (r ^ 3) r : ℝ))) =o[Filter.atTop]
    (fun r => (Real.log r) ^ 2)

/-
  Further statements from the note, recorded, not formalized:
  - Diagonal total `Θ (r²)` with constant `≈ 5.4` (note §3): total/`r²` =
    5.08/5.33/5.42/5.39 at `r` = 200/500/1000/2000 — a measurement to
    `r ≤ 3000`, not a theorem.
  - `A = 0`, load-bearing (note §3): every allowable quadruple has
    `a₁ + a₃ = a₂ + a₄` and `B = T` with `|T| < 2r`; verified 0 violations among
    all allowable quadruples at `r` = 22, 50, 80. A finite-checkable statement
    in principle, but the allowable-quadruple enumeration is not built here.
  - Equivalent triple form (D) (note §4): the number of triples with `Y` in
    the image of `Φ_{a₄}` is `O (r² (log r)³)`. (D) and (H) are the same missing
    step in different clothes.
  - Fourier sufficient condition FALSE (note §4): the proposed
    `max_{ξ≠0} |∑_{ab≤r} e (ξ E_{a,b})| = o (r^{1/2} (log r)^{3/2})` fails at
    `ξ = 1/N` (`|Â| / m` = 0.9990/0.9995/0.9998 at diagonal `r` = 50, 80, 120).
  - ×8 correction (note §5): the C₄ comparison in the M1 notes is off by a
    factor of 8 — each 4-cycle yields exactly 8 ordered allowable quadruples.
    With measured total `Q ~ c · r² (log r)^β`, `β = 0`, `c ≈ 5.4`, the critical
    exponent is `A* = 1` (not 3/4 as the M1 notes suggested).
-/
