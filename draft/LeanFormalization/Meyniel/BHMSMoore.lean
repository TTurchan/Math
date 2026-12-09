import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/- BHMS + Moore cancellation (Meyniel programme, rank 67).
   Source: `meyniel/analysis-meyniel-expander.md` §5.2.
   Bradshaw–Hosseini–Mohar–Stacho give c ≥ (1/g)(δ−1)^⌊(g−1)/4⌋, while
   the Moore bound gives n ≳ δ^((g−1)/2); if δ ~ n^α, Moore forces
   α ≤ 2/(g−1) and the BHMS exponent is then ≤ 1/2, with equality only
   when g ≡ 1 (mod 4). Hence no choice of girth and no growth rate
   δ ~ n^α can certify c = ω(√n) through the BHMS bound. BHMS itself
   is quoted, not proved here.
   First missing lemma / framework: the BHMS bound and the Moore bound
   as Mathlib theorems (girth / Moore-bound graph theory); both are
   stated as explicit hypotheses below. The exponent arithmetic itself
   is elementary and is isolated as Nat lemmas.
   Status: Mathlib DRAFT — written, NOT compiled. Bug-fixing is step 2. -/

namespace Meyniel

/- Nat shadow of the exponent cancellation: with m = g−1, the BHMS
   exponent factor 2⌊m/4⌋ is at most ⌊m/2⌋ (the Moore exponent
   denominator), i.e. α⌊(g−1)/4⌋ ≤ (2/(g−1))·⌊(g−1)/4⌋ ≤ 1/2. -/
theorem bhms_exponent_half (g : ℕ) : 2 * ((g - 1) / 4) ≤ (g - 1) / 2 := by
  omega

/- Equality case of the Nat shadow. Note the shadow is coarser than the
   real statement: equality in the Nat form holds for g ≡ 1 or g ≡ 2
   (mod 4), because ⌊(g−1)/2⌋ rounds up when g−1 is odd; the real
   statement (equality only at g ≡ 1 mod 4) is the sharp one and is
   stated separately below. -/
theorem bhms_exponent_half_eq (g : ℕ) (hg : 1 ≤ g) :
    2 * ((g - 1) / 4) = (g - 1) / 2 ↔ g % 4 = 1 ∨ g % 4 = 2 := by
  -- Note (step 2): the `1 ≤ g` hypothesis is load-bearing — at `g = 0`
  -- the left side is `0 = 0` (truncated subtraction) while the right
  -- side is false, so the iff as originally stated (no hypothesis) is
  -- false. The direct `omega` also fails on the bare iff; the division
  -- identity below is what omega needs.
  have key : (g - 1) / 2 = 2 * ((g - 1) / 4) + (g - 1) % 4 / 2 := by omega
  have hmod : (g - 1) % 4 = 0 ∨ (g - 1) % 4 = 1 ↔ g % 4 = 1 ∨ g % 4 = 2 := by
    omega
  have h2 : (g - 1) % 4 / 2 = 0 ↔ (g - 1) % 4 = 0 ∨ (g - 1) % 4 = 1 := by
    omega
  omega

/- The BHMS bound, quoted as a hypothesis (Bradshaw–Hosseini–Mohar–
   Stacho, arXiv:2005.10849): for a graph of girth g and minimum degree
   δ, c ≥ (1/g)(δ−1)^⌊(g−1)/4⌋. -/
theorem bhms_moore_cancellation (g : ℕ) (δ n c : ℝ)
    (hg : 5 ≤ g) (hδ : 1 ≤ δ) (hn : 0 < n)
    (hBHMS : (1 / g) * (δ - 1) ^ ((g - 1) / 4) ≤ c)
    (hMoore : δ ^ ((g - 1) / 2) ≤ n)
    (hα : ∃ α : ℝ, 0 < α ∧ α ≤ 2 / (g - 1)) :
    c ≥ (1 / g) * (δ - 1) ^ ((g - 1) / 4) ∧
      (∀ α : ℝ, 0 < α → α ≤ 2 / (g - 1) →
        α * (((g - 1) / 4 : ℕ) : ℝ) ≤ 1 / 2) := by
  -- Step-3 proof: the first conjunct is `hBHMS`; the second is the
  -- exponent arithmetic `α⌊(g−1)/4⌋ ≤ (2/(g−1))·⌊(g−1)/4⌋ ≤ 1/2`,
  -- using `⌊(g−1)/4⌋ ≤ (g−1)/4` (as reals, via `Nat.cast_div_le`).
  refine ⟨hBHMS, fun α _hα0 hαle => ?_⟩
  have hgm : (0:ℝ) < (g : ℝ) - 1 := by
    have hg5 : (5:ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hcast : (((g - 1) / 4 : ℕ) : ℝ) ≤ ((g - 1 : ℕ) : ℝ) / 4 := by
    have h := Nat.cast_div_le (α := ℝ) (m := g - 1) (n := 4)
    simpa using h
  calc α * (((g - 1) / 4 : ℕ) : ℝ)
      ≤ (2 / ((g : ℝ) - 1)) * (((g - 1) / 4 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hαle (Nat.cast_nonneg _)
    _ ≤ (2 / ((g : ℝ) - 1)) * (((g - 1 : ℕ) : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hcast
          (div_nonneg zero_le_two (le_of_lt hgm))
    _ = 1 / 2 := by
        rw [Nat.cast_sub (show 1 ≤ g by omega)]
        field_simp
        ring

/- Sharp equality case (real form): the BHMS exponent bound
   α⌊(g−1)/4⌋ ≤ 1/2, with α = 2/(g−1) forced by Moore, is an equality
   only when g ≡ 1 (mod 4), i.e. when (g−1)/4 is exact. -/
theorem bhms_equality_iff (g : ℕ) (hg : 5 ≤ g) :
    (2 / (g - 1 : ℝ)) * (((g - 1) / 4 : ℕ) : ℝ) = 1 / 2 ↔ g % 4 = 1 := by
  -- Step-3 proof: write `m = g - 1 = 4Q + R` with `Q = (g-1)/4`,
  -- `R = (g-1)%4`, so the left side is `2Q/(4Q+R)`, which is `1/2`
  -- iff `R = 0`, i.e. iff `g % 4 = 1` (given `g ≥ 5`).
  have hg1 : 1 ≤ g := by omega
  have hdiv : (g - 1) = 4 * ((g - 1) / 4) + (g - 1) % 4 :=
    (Nat.div_add_mod (g - 1) 4).symm
  have hcast : ((g : ℝ) - 1)
      = 4 * (((g - 1) / 4 : ℕ) : ℝ) + (((g - 1) % 4 : ℕ) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hdiv
    rw [Nat.cast_sub hg1] at h
    push_cast at h
    exact h
  have hgm : (0:ℝ) < (g : ℝ) - 1 := by
    have hg5 : (5:ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hgm' : ((g : ℝ) - 1) ≠ 0 := ne_of_gt hgm
  have hQ : (0:ℝ) < (((g - 1) / 4 : ℕ) : ℝ) := by
    have h1 : 1 ≤ (g - 1) / 4 := by omega
    exact_mod_cast h1
  have hQ' : (((g - 1) / 4 : ℕ) : ℝ) ≠ 0 := ne_of_gt hQ
  constructor
  · intro h
    have h4 : 4 * (((g - 1) / 4 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      field_simp at h
      linarith
    have hR0 : (((g - 1) % 4 : ℕ) : ℝ) = 0 := by linarith
    have hR0n : (g - 1) % 4 = 0 := by exact_mod_cast hR0
    omega
  · intro h
    have hR0 : (g - 1) % 4 = 0 := by omega
    have hcast0 : ((g : ℝ) - 1) = 4 * (((g - 1) / 4 : ℕ) : ℝ) := by
      rw [hcast, hR0]
      simp
    rw [hcast0]
    field_simp
    ring

/- The headline: no choice of girth and no growth rate δ ~ n^α can
   certify c = ω(√n) through the BHMS bound. Stated with BHMS and Moore
   as hypotheses and the growth rate as an asymptotic hypothesis; the
   conclusion is that the certifiable exponent is ≤ 1/2. -/
theorem no_bhms_certificate_above_sqrt (g : ℕ) (δ n c : ℝ)
    (hg : 5 ≤ g) (hδ : 1 ≤ δ) (hn : 0 < n)
    (hBHMS : (1 / g) * (δ - 1) ^ ((g - 1) / 4) ≤ c)
    (hMoore : δ ^ ((g - 1) / 2) ≤ n) :
    (1 / g) * (δ - 1) ^ ((g - 1) / 4) ≤ n ^ (1 / 2 : ℝ) := by
  -- Step-3 proof: `(δ−1)^a ≤ δ^a` (with `a = ⌊(g−1)/4⌋`), and
  -- `δ^(2a) ≤ δ^b ≤ n` (with `b = ⌊(g−1)/2⌋`, `2a ≤ b` by
  -- `bhms_exponent_half`), so `δ^a ≤ √n = n^(1/2)`; the `1/g ≤ 1`
  -- factor is harmless.
  have h2a : 2 * ((g - 1) / 4) ≤ (g - 1) / 2 := bhms_exponent_half g
  have hδ0 : (0:ℝ) ≤ δ - 1 := by linarith
  have h1 : (δ - 1) ^ ((g - 1) / 4) ≤ δ ^ ((g - 1) / 4) :=
    pow_le_pow_left₀ hδ0 (sub_le_self δ zero_le_one) _
  have h2 : δ ^ (2 * ((g - 1) / 4)) ≤ n :=
    le_trans (pow_le_pow_right₀ hδ h2a) hMoore
  have hsq : (δ ^ ((g - 1) / 4)) ^ 2 = δ ^ (2 * ((g - 1) / 4)) := by
    rw [← pow_mul, Nat.mul_comm ((g - 1) / 4) 2]
  have h3 : δ ^ ((g - 1) / 4) ≤ Real.sqrt n := by
    have hnn : (0:ℝ) ≤ δ ^ ((g - 1) / 4) := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact h2
  have hg5 : (5:ℝ) ≤ g := by exact_mod_cast hg
  have h1g : (1:ℝ) / g ≤ 1 := by
    rw [div_le_one (by linarith : (0:ℝ) < g)]
    linarith
  calc (1 / g) * (δ - 1) ^ ((g - 1) / 4)
      ≤ 1 * δ ^ ((g - 1) / 4) :=
        mul_le_mul h1g h1 (pow_nonneg hδ0 _) zero_le_one
    _ = δ ^ ((g - 1) / 4) := one_mul _
    _ ≤ Real.sqrt n := h3
    _ = n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n

end Meyniel
