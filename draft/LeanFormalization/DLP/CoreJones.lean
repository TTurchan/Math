/- Jones R1 / R1-i / R1-ii cores not already in lean-r1iv.

    Lean 4.36.0 core only (no Mathlib, no imports). Sources:
    `bqp-bpp/analysis-jones-r1-threshold.md` (§§3-4, §F),
    `bqp-bpp/analysis-jones-r1-alpha.md` (§§2-6, 8).

    Deliberately NOT repeated here (already in `bqp-bpp/lean-r1iv/`):
    the bidegree identity, the five 2^c rational lower bounds, the five
    F5 shadow inequalities + n0, the composition product 0.3643382691,
    tensor powers, unknot neutrality, log2_le_of_le_pow, the Lemma T
    integer shadow, the postselection correction 2^(2n) < 1 + 2^(2n),
    the L0 values/decay, the §3.5 copy-count fractions, the
    re-presentation cap core, and the root values increasing.

    What is added here:
    * R-value rational shadows (trefoil 0.953850, figure-eight 0.763932,
      Hopf 0.381966, in millionths) and the |V|/phi bracket sandwiches
      behind them; two new composition products (the trefoil x Hopf
      product is in lean-r1iv and is not repeated).
    * The phi^(g-1) scale: phi^4, phi^99 (Kuperberg gap ~2e-21),
      phi^199.
    * The Khovanov epsilon values at m = 100, 1000 and the 5x factor.
    * The BQP-hardness constant gap sqrt(2/3) - sqrt(1/3) ~ 0.239, squared.
    * Tableau cell counts: (T+1)*T cells, T^2 computed cells.
    * The alpha = 1/2 degree identities: p = 2n+2, g = 2N with
      N = n + 2 + n^2 (naive Bennett width), N = Theta(n^2), the
      p^2 < 4g consequence, and the §6 constants check (n >= 6).
    * The OR-gate non-affinity truth-table fact ([0,1,1,1], odd parity).

    R-values are carried in millionths (R = 0.953850 is 953850 / 10^6);
    phi in millionths is 1618034. The bracket identities giving R from
    |V| and the R <= 1 unitarity bound are external (Kuperberg §3.5,
    verified numerically in the threshold note, §F). -/

/-- The three R-values, ordered and below 1 (the unitarity bound R <= 1
    in millionth shadow form). -/
theorem R_values_ordered : 381966 < 763932 ∧ 763932 < 953850 ∧ 953850 < 1000000 := by decide

/-- Trefoil: R = |V|/phi with |V| = 1.543362, phi = 1.618034 (g = 2),
    so R = 0.953850, in sandwich form. -/
theorem R_from_bracket_trefoil :
    953850 * 1618034 < 1543362 * 1000000 ∧ 1543362 * 1000000 < 953851 * 1618034 := by decide

/-- Figure-eight: R = |V|/phi with |V| = 1.236068, so R = 0.763932. -/
theorem R_from_bracket_fig8 :
    763932 * 1618034 < 1236068 * 1000000 ∧ 1236068 * 1000000 < 763933 * 1618034 := by decide

/-- Hopf link: R = |V|/phi with |V| = 0.618034, so R = 0.381966. -/
theorem R_from_bracket_hopf :
    381966 * 1618034 < 618034 * 1000000 ∧ 618034 * 1000000 < 381967 * 1618034 := by decide

/-- New composition product (not in lean-r1iv): R(figure-eight) * R(Hopf)
    = 0.763932 * 0.381966 = 0.291796050312. -/
theorem R_product_fig8_hopf : 763932 * 381966 = 291796050312 := by decide

/-- The same product shrinks R below each factor. -/
theorem R_product_fig8_hopf_lt :
    763932 * 381966 < 763932 * 1000000 ∧ 763932 * 381966 < 381966 * 1000000 := by decide

/-- New composition product (not in lean-r1iv): R(trefoil) * R(figure-eight)
    = 0.953850 * 0.763932 = 0.728676538200. -/
theorem R_product_trefoil_fig8 : 953850 * 763932 = 728676538200 := by decide

/-- The same product shrinks R below each factor. -/
theorem R_product_trefoil_fig8_lt :
    953850 * 763932 < 953850 * 1000000 ∧ 953850 * 763932 < 763932 * 1000000 := by decide

/-- phi^4 = 6.854102... (the scale-table entry phi^(g-1) = 6.85 at g = 5),
    in millionths of phi: 1618034^4 / 10^24 lies in (6.8541, 6.8542). -/
theorem phi_pow_4 : 68541 * 10 ^ 20 < 1618034 ^ 4 ∧ 1618034 ^ 4 < 68542 * 10 ^ 20 := by decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000 in
/-- phi^99 = 4.8952703...e20 (the Kuperberg gap scale: the Thm 1.2 gap on
    R is ~(b-a) * phi^-99 ~ 2e-21 at g = 100). -/
theorem phi_pow_99 : 489527 * 10 ^ 609 < 1618034 ^ 99 ∧ 1618034 ^ 99 < 489528 * 10 ^ 609 := by decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000 in
/-- phi^199 = 3.8774036...e41 (the scale-table entry 3.9e41 at g = 200). -/
theorem phi_pow_199 : 387740 * 10 ^ 1230 < 1618034 ^ 199 ∧ 1618034 ^ 199 < 387741 * 10 ^ 1230 := by decide

/-- Khovanov epsilon at m = 100: eps = 0.4/(2m^2+5m+3) = 0.4/20503
    lies in (1.9508e-5, 1.9510e-5); the note quotes < 1.95e-5 up to the
    last digit (1.951e-5 in §F). -/
theorem khovanov_eps_m100 : 19508 * 20503 < 400000000 ∧ 400000000 < 19510 * 20503 := by decide

/-- Khovanov epsilon at m = 1000: eps = 0.4/2005003 lies in
    (1.995e-7, 1.996e-7). -/
theorem khovanov_eps_m1000 : 1995 * 2005003 < 4000000000 ∧ 4000000000 < 1996 * 2005003 := by decide

/-- 1/m^2 is ~5x too coarse at m = 100: 5 * eps < 1/m^2, since
    5 * 0.4 * 10000 = 20000 < 20503 = 2m^2+5m+3. -/
theorem khovanov_five_times : 20000 < 20503 := by decide

/-- BQP-hardness constant gap sqrt(2/3) - sqrt(1/3) ~ 0.239146, squared:
    (sqrt(2/3) - sqrt(1/3))^2 = 1 - 2*sqrt(2)/3 lies in (0.05713, 0.0572),
    and 0.239146^2 lies in the same interval. -/
theorem bqp_gap_sq : 57130000000 < 239146 ^ 2 ∧ 239146 ^ 2 < 57200000000 := by decide

/-- Tableau circuit (R1-i §2): (T+1)*T cells. -/
theorem tableau_cells (T : Nat) : (T + 1) * T = T * T + T := by
  have h : (T + 1) * T = T * T + 1 * T := Nat.add_mul T 1 T
  omega

/-- Tableau circuit: T^2 computed cells (rows 1..T). -/
theorem tableau_computed (T : Nat) : T ^ 2 = T * T := Nat.pow_two T

/-- Tableau cell counts at T = 2, 3, 4, 5, 10 (checked by construction
    for small T in the alpha note, §8). -/
theorem tableau_cells_instances :
    (2 + 1) * 2 = 6 ∧ (3 + 1) * 3 = 12 ∧ (4 + 1) * 4 = 20 ∧
      (5 + 1) * 5 = 30 ∧ (10 + 1) * 10 = 110 := by decide

/-- Computed cells are at most all cells: T^2 <= (T+1)*T. -/
theorem tableau_computed_le_cells (T : Nat) : T ^ 2 ≤ (T + 1) * T := by
  rw [tableau_cells, Nat.pow_two]
  omega

/-- The SBQP threshold exponent (R1-i §3): p = 2n+2. -/
theorem postsel_exponent (n : Nat) : 2 * n + 2 = 2 * (n + 1) := by omega

/-- Bridge number for the naive Bennett encoding (R1-i §§3-4):
    g = 2N with N = n + 2 + width(f) and width(f) = n^2 (one ancilla
    per AND/OR gate, one per computed cell), so g = 2n^2 + 2n + 4. -/
theorem bennett_g (n : Nat) : 2 * (n + 2 + n ^ 2) = 2 * n ^ 2 + 2 * n + 4 := by omega

/-- N = Theta(n^2), lower half: g >= 2n^2. -/
theorem g_ge_2n2 (n : Nat) : 2 * n ^ 2 ≤ 2 * (n + 2 + n ^ 2) := by omega

/-- N = Theta(n^2), upper half: g <= 4n^2 for n >= 2. -/
theorem g_le_4n2 (n : Nat) (hn : 2 ≤ n) : 2 * n ^ 2 + 2 * n + 4 ≤ 4 * n ^ 2 := by
  have h1 : 2 * n ≤ n ^ 2 := by
    rw [Nat.pow_two, Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_left n hn
  omega

/-- alpha = 1/2, squared form: (2n+2)^2 < 4g, i.e. p^2 = O(g) with the
    ratio giving delta = 2^(-Theta(sqrt(g))). Stated expanded, since
    core Lean has no ring tactic: 4n^2+8n+4 < 4*(2n^2+2n+4). -/
theorem p_sq_lt_4g (n : Nat) : 4 * n ^ 2 + 8 * n + 4 < 4 * (2 * n ^ 2 + 2 * n + 4) := by omega

/-- The §6 constants check: delta(g) = 2^(-sqrt(g)) decides the promise
    for every n >= 6, since sqrt(g) > n + 3.27. Squared and expanded:
    (100n+327)^2 < 10000 * g, i.e. 66929 + 45400n < 10000n^2. -/
theorem alpha_margin (n : Nat) (hn : 6 ≤ n) : 66929 + 45400 * n < 10000 * n ^ 2 := by
  have h1 : 6 * n ≤ n ^ 2 := by
    rw [Nat.pow_two, Nat.mul_comm 6 n]
    exact Nat.mul_le_mul_left n hn
  have h2 : 36 ≤ n ^ 2 := by
    have h6 : 6 * 6 ≤ 6 * n := Nat.mul_le_mul_left 6 hn
    omega
  omega

/-- The space-optimised alternative (layer pebbling, R1-i §4): width(f) =
    Theta(n), so g = 2(n+2+n) = 4n+4 and alpha = 1 there. -/
theorem pebbling_g (n : Nat) : 2 * (n + 2 + n) = 4 * n + 4 := by omega

/-- OR gate on Booleans (the multiplexer restriction in R1-i §4). -/
def orGate (a b : Bool) : Bool := a || b

/-- An affine gate: c0 xor (c1 AND a) xor (c2 AND b) -- everything a
    NOT/XOR-only circuit can compute from two inputs. -/
def affineGate (c0 c1 c2 a b : Bool) : Bool := xor (xor c0 (c1 && a)) (c2 && b)

/-- The OR truth table [0,1,1,1] sums to 3. -/
theorem or_table_sum : [0, 1, 1, 1].sum = 3 := by decide

/-- The OR truth table has odd parity: sum % 2 = 1. -/
theorem or_table_parity_odd : [0, 1, 1, 1].sum % 2 = 1 := by decide

/-- Every affine gate has an even-parity truth table: the four outputs
    always sum to an even number. Hence no NOT/XOR-only circuit
    computes OR. -/
theorem affine_table_parity_even : ∀ c0 c1 c2 : Bool,
    ((if affineGate c0 c1 c2 false false then 1 else 0) +
     (if affineGate c0 c1 c2 false true then 1 else 0) +
     (if affineGate c0 c1 c2 true false then 1 else 0) +
     (if affineGate c0 c1 c2 true true then 1 else 0)) % 2 = 0 := by decide

/-- OR is not affine: no choice of constants c0, c1, c2 makes the affine
    gate's truth table equal OR's table [0,1,1,1]. -/
theorem or_not_affine : ∀ c0 c1 c2 : Bool,
    (affineGate c0 c1 c2 false false, affineGate c0 c1 c2 false true,
     affineGate c0 c1 c2 true false, affineGate c0 c1 c2 true true) ≠
      (false, true, true, true) := by decide
