/- R1-iv rescaling: L0 shrinkage, the §3.5 copy counts, the
    re-presentation cap (integer core), and the root-change values.

    Lean 4.36.0 core only. R(L0) = s / phi^2, the values of d_r = 2cos(pi/r),
    and log2 phi are real-number inputs, verified numerically in
    `../verify-jones-r1-noamplification.py` (sections D, E, F). What is
    proved here is the integer arithmetic that those numbers feed into:
    the comparisons, the m/g' fractions, and the cap's integer core. -/

/-- L0 values in millionths: R(L0) = s / phi^2 is 0.0382 for s = 0.1
    and 0.1910 for s = 0.5; both are < 1, so L0 copies shrink R. -/
theorem L0_small_s01 : 38200 < 1000000 := by decide
theorem L0_small_s05 : 191000 < 1000000 := by decide

/-- Geometric decay: R(L0)^2 < R(L0) (in millionths, R^2 < R * 10^6). -/
theorem L0_decay_s01 : 38200 ^ 2 < 38200 * 1000000 := by decide
theorem L0_decay_s05 : 191000 ^ 2 < 191000 * 1000000 := by decide

/-- Section-3.5 rescaling copy counts at n = 10, D = 3 (g' = 2224):
    m = 462 for s = 0.1 (so 0.20 < m/g' < 0.21) and m = 1533 for
    s = 0.5 (so 0.60 < m/g' < 0.69). Hence m = Theta(g') = poly(|x|),
    as §3.5 requires. -/
theorem m_frac_s01 : 462 * 5 > 2224 ∧ 462 * 100 < 2224 * 21 := by decide
theorem m_frac_s05 : 1533 * 10 > 2224 * 6 ∧ 1533 * 100 < 2224 * 69 := by decide
theorem m_lt_gprime_s01 : 462 < 2224 := by decide
theorem m_lt_gprime_s05 : 1533 < 2224 := by decide

/-- Re-presentation cap, integer core (n = 10, p = 22): with the external
    premise log2 phi > 0.694, the cap Delta ≤ 15 is the integer fact
    694 * 15 ≤ 11 * 1000 < 694 * 16. The premises (log2 phi > 0.694,
    from phi = (1+sqrt 5)/2, and R ≤ 1 from unitarity) are external,
    verified numerically in the check script (section D). -/
theorem repres_cap_core_n10 : 694 * 15 ≤ 11 * 1000 ∧ 11 * 1000 < 694 * 16 := by decide

theorem repres_cap_core_general (Δ : Nat) (h : 694 * Δ ≤ 11 * 1000) : Δ ≤ 15 := by
  omega

/-- Root-change values (millionths): d_r = 2cos(pi/r) is strictly
    increasing in r, with d_5 = phi = 1.618034. The values themselves
    are real-number inputs (verified numerically); the ordering of the
    six checked values is proved here. -/
theorem root_values_increasing :
    1618034 < 1801938 ∧ 1801938 < 1847759 ∧ 1847759 < 1902113 ∧
      1902113 < 1975377 ∧ 1975377 < 1993835 := by decide
