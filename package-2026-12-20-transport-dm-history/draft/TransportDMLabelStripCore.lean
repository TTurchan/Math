import Mathlib.Tactic

/-!
# Transport DM label-stripping: algebraic core (2026-12-20)

SCAFFOLDING ONLY. This file formalizes the real-number chaining in
`transport-dm-labelstrip-structure-2026-12-20.md`, taking the
information-theoretic steps as hypotheses:

* adapted-gauge per-coordinate identity
  `Δᵢ = (s * (I - 1)) / M₀` with `s = 2^(b-1) - 1 ≥ 0`, `I ≤ 1`
  (counting functionals inside/outside the span of the message
  functionals; see note §3);
* gauge-family lower bound `Δ(MP) ≥ (A / (b-1)) * SH` together with
  `SH ≥ (b-1) * n - q` (Shearer + `I(t:M|Y,V) ≤ q`; note §3);
* DM-to-creation chaining with the factor 2 (note §2).

The entropy steps themselves are NOT formalized here. Do not cite this
file as proving DM, its refutation at any α, or Λ^α creation; it only
checks that the constants chain as claimed once those steps are given.
-/

namespace TransportDMLabelStrip

/-- Adapted gauge, per coordinate: `Δᵢ ≤ 0`.
Here `s = 2^(b-1) - 1`, `M₀ = 2^b - 1`, `I = I(Vᵢ:B''|M,Cᵢ) ≤ 1`. -/
theorem adapted_gauge_coord_le_zero {s M₀ I Δᵢ : ℝ}
    (hs : 0 ≤ s) (hM : 0 < M₀) (hI : I ≤ 1)
    (hΔ : Δᵢ = s * (I - 1) / M₀) :
    Δᵢ ≤ 0 := by
  rw [hΔ]
  apply div_nonpos_of_nonpos_of_nonneg _ hM.le
  exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith)

/-- α lower-bound arithmetic: if `Δ(A'B') = A * n`, `q = (b-1) * n`,
`Δ(A'MB'') ≤ 0`, and DM held with constant `α`, then
`α ≥ A / (b - 1)`. With `A = 1 - 1/M₀` this is `(1 - 1/M₀)/(b-1)`. -/
theorem alpha_ge_of_adapted_gauge {A b n q α Δ' Δ'' : ℝ}
    (hn : 0 < n) (hb : 1 < b) (hq : q = (b - 1) * n)
    (hΔ' : Δ' = A * n) (hΔ'' : Δ'' ≤ 0)
    (hDM : Δ'' ≥ Δ' - α * q) :
    α ≥ A / (b - 1) := by
  have hb1 : (0 : ℝ) < b - 1 := by linarith
  rw [ge_iff_le, div_le_iff₀ hb1]
  -- goal: A ≤ α * (b - 1)
  have h : A * n ≤ α * ((b - 1) * n) := by
    rw [← hq, ← hΔ']
    linarith [hDM, hΔ'']
  have h2 : A * n ≤ (α * (b - 1)) * n := by linarith [h]
  exact le_of_mul_le_mul_right h2 hn

/-- b = 2 specialization: `A = 2/3`, `q = n`, so `α ≥ 2/3`. -/
theorem alpha_ge_two_thirds_b2 {n q α Δ' Δ'' : ℝ}
    (hn : 0 < n) (hq : q = n)
    (hΔ' : Δ' = (2 / 3) * n) (hΔ'' : Δ'' ≤ 0)
    (hDM : Δ'' ≥ Δ' - α * q) :
    α ≥ 2 / 3 := by
  have h := alpha_ge_of_adapted_gauge (A := 2 / 3) (b := 2) hn
    (by norm_num) (by rw [hq]; ring) hΔ' hΔ'' hDM
  norm_num at h
  exact h

/-- Gauge-family optimum: from `Δ(MP) ≥ (A/(b-1)) * SH` (Shearer step)
and `SH ≥ (b-1) * n - q` (message-size step), the deficit against
`Δ(P) = A * n` is at most `A * q / (b - 1)`. So the adapted gauge
ratio `A / (b - 1)` cannot be beaten inside the `B = P` family. -/
theorem gauge_deficit_le {A b n q SH ΔMP : ℝ}
    (hA : 0 ≤ A) (hb : 1 < b)
    (hShearer : ΔMP ≥ (A / (b - 1)) * SH)
    (hSize : SH ≥ (b - 1) * n - q) :
    A * n - ΔMP ≤ A * q / (b - 1) := by
  have hb1 : (0 : ℝ) < b - 1 := by linarith
  have hcoef : (0 : ℝ) ≤ A / (b - 1) := div_nonneg hA hb1.le
  have h := mul_le_mul_of_nonneg_left hSize hcoef
  -- h : (A/(b-1)) * ((b-1)*n - q) ≤ (A/(b-1)) * SH
  have h2 : (A / (b - 1)) * ((b - 1) * n - q) = A * n - A * q / (b - 1) := by
    field_simp
  linarith [h, hShearer, h2.le]

/-- DM ⇒ Λ^α creation chaining (factor 2): DM slack `α * q` plus
unlock-size penalty `α * q`. Hypotheses are the two inequalities in
note §2; the admissibility of the before pair is not formalized. -/
theorem creation_le_of_dm {Λafter Λbefore Δafter Δbefore α q : ℝ}
    (hDM : Δbefore ≥ Δafter - α * q)
    (hAfter : Λafter ≤ Δafter)
    (hBefore : Δbefore - α * q ≤ Λbefore) :
    Λafter ≤ Λbefore + 2 * α * q := by
  linarith

/-- Destruction/creation-by-adding arithmetic: a drop (or jump) of
`2n/3` at `q = 1` forces `α ≥ 2n/3` for that `n`, so no absolute α
works for all `n`. -/
theorem alpha_ge_of_unit_locking {n α ΔT ΔTM : ℝ}
    (hΔT : ΔT = (2 / 3) * n) (hΔTM : ΔTM = 0)
    (hDES : ΔTM ≥ ΔT - α * 1) :
    α ≥ (2 / 3) * n := by
  linarith

/-- History-structure note (2026-12-20, run 4), scaffolding only:
tuple deficit bound with fake-leakage budget. Hypotheses are the
gain-lemma deficit bound `deficit ≤ (2/3) * Psi` and the budget
bound `Psi ≤ q + ell + PhiU` (message size + log|A'| + tuple fake
leakage); entropy steps are not formalized. -/
theorem deficit_le_of_psi_budget {deficit Psi q ell PhiU : ℝ}
    (hGain : deficit ≤ (2 / 3) * Psi)
    (hBudget : Psi ≤ q + ell + PhiU) :
    deficit ≤ (2 / 3) * (q + ell + PhiU) := by
  linarith

/-- CRE-pt ⇒ CRE-sup chaining: a before pair with
`log|Atilde| ≤ ell + q` and `DeltaBefore ≥ DeltaAfter - beta * q`
has discounted value at least the after value minus `(a + beta) * q`,
where `a` is the Lambda^a discount and `ell = log|A'|`. -/
theorem cre_sup_of_cre_pt {valueBefore valueAfter DeltaBefore DeltaAfter
    a beta q ell logAtilde : ℝ}
    (hSize : logAtilde ≤ ell + q)
    (hDelta : DeltaBefore ≥ DeltaAfter - beta * q)
    (hBefore : valueBefore = DeltaBefore - a * logAtilde)
    (hAfter : valueAfter = DeltaAfter - a * ell)
    (ha : 0 ≤ a) :
    valueBefore ≥ valueAfter - (a + beta) * q := by
  have h : a * logAtilde ≤ a * (ell + q) :=
    mul_le_mul_of_nonneg_left hSize ha
  linarith

/-- A'-locking arithmetic: deficit at least `2n/9` at `q = 1` forces
any DM slack constant `beta` with `deficit ≤ beta * q` to satisfy
`beta ≥ 2n/9`; no absolute beta works for all n. The entropy
computation of the deficit is a hypothesis here. -/
theorem beta_ge_of_aprime_locking {n beta deficit q : ℝ}
    (hq : q = 1)
    (hDef : deficit ≥ (2 / 9) * n)
    (hDM : deficit ≤ beta * q) :
    beta ≥ (2 / 9) * n := by
  rw [hq] at hDM
  linarith

#print axioms adapted_gauge_coord_le_zero
#print axioms alpha_ge_of_adapted_gauge
#print axioms alpha_ge_two_thirds_b2
#print axioms gauge_deficit_le
#print axioms creation_le_of_dm
#print axioms alpha_ge_of_unit_locking
#print axioms deficit_le_of_psi_budget
#print axioms cre_sup_of_cre_pt
#print axioms beta_ge_of_aprime_locking

end TransportDMLabelStrip
