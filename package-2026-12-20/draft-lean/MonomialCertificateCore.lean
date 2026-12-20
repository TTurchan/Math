import Mathlib.Tactic
import Mathlib.Data.Nat.Size

/-!
# MonomialCertificateCore.lean

Algebraic cores of the monomial / binary-exponent succinct-certificate
verifier for rank-3 tensor null-cone membership
(see `~/workspace/quantum-lifting/monomial-certificate-verifier.md`).

Certificate format (note): per mode a sparse matrix `G_a` and sparse
inverse `H_a` whose entries are monomials `c * ∏ ξ_s ^ (e s)` with
rational coefficient `c` of polynomial bit-length and binary-encoded
integer exponents `e`, plus binary integer 1-PS weights summing to zero
per mode. The verifier checks `G_a * H_a = I` and that every transformed
tensor coefficient of non-positive total weight is *formally* zero:
terms grouped by exponent vector have coefficient-sum zero.

What is proved here genuinely:
* monomial evaluation is multiplicative in exponent-vector addition;
* formal (grouped-by-exponent) vanishing implies numeric vanishing,
  for ANY nonzero bases `ξ` — no multiplicative independence needed
  for soundness (independence/primes would only serve completeness);
* a matrix with a right inverse is injective on vectors
  (the verifier's invertibility check is sound);
* weights summing to zero give `∏ t ^ (w j) = 1` (SL, not just GL);
* positive total weight kills a coefficient as `t → 0`, in the
  elementary form `|t ^ W * a| ≤ |t| * |a|` for `|t| ≤ 1`, `W ≥ 1`;
* verifier soundness assembly at coefficient level: formal vanishing
  at every non-positive-weight output index implies every nonzero
  transformed coefficient has positive total weight;
* `T_coupled` tower arithmetic: exponent `2 ^ t` has binary size
  `t + 1`, total exponent bits over `t < m` are `m * (m + 1) / 2`
  (polynomial), while the canonical-flag height `2 * (2 ^ m - 1)`
  is exponential in `m`.

NOT proved here: Hilbert–Mumford / orbit-closure topology (the step
"positive weights ⇒ 0 in orbit closure" is standard and cited in the
note), existence of a monomial certificate for a general null tensor
(the open replacement theorem), and the polynomial-time bound itself
(counted in the note, not formalized).
-/

namespace Research.MonomialCertificateCore

open Finset

section MonomialEvaluation

variable {r : ℕ} {ξ : Fin r → ℚ}

/-- A monomial term: rational coefficient times `∏ ξ_s ^ (e s)`.
In the certificate, `c` has polynomial bit-length and each `e s` is
binary-encoded, so `e s = 2 ^ t` costs `t + 1` bits, not `2 ^ t`. -/
def monomialEval (ξ : Fin r → ℚ) (c : ℚ) (e : Fin r → ℤ) : ℚ :=
  c * ∏ s, ξ s ^ e s

/-- Exponent vectors add under multiplication of monomials.
This is what makes the verifier's normal form a finite grouping
problem instead of polynomial identity testing. -/
theorem monomialEval_mul (hξ : ∀ s, ξ s ≠ 0) (c d : ℚ) (e f : Fin r → ℤ) :
    monomialEval ξ c e * monomialEval ξ d f
      = monomialEval ξ (c * d) (e + f) := by
  unfold monomialEval
  rw [Pi.add_def]
  rw [Finset.prod_congr rfl (fun s _ => zpow_add₀ (hξ s) (e s) (f s))]
  rw [Finset.prod_mul_distrib]
  ring

/-- **Formal vanishing ⇒ numeric vanishing.**
If a finite list of monomial terms, grouped by exponent vector, has
coefficient-sum zero in every group, then the evaluated sum is zero,
for arbitrary bases `ξ` (no independence hypothesis).

This is the soundness core of the verifier: it only ever checks
formal cancellation, and formal cancellation is numerically sound.
The converse is false in general (e.g. `2 + 2 - 4` with `ξ = 2`:
exponent groups `{0 : 2 + 2, 1 : -1}` do not cancel formally) —
that failure is exactly the completeness gap of the route. -/
theorem formal_vanishing_eval_eq_zero {ι : Type*} (s : Finset ι)
    (c : ι → ℚ) (e : ι → (Fin r → ℤ))
    (h : ∀ v : Fin r → ℤ, ∑ i ∈ s.filter (fun i => e i = v), c i = 0) :
    ∑ i ∈ s, monomialEval ξ (c i) (e i) = 0 := by
  have hgroup : ∀ v : Fin r → ℤ,
      ∑ i ∈ s.filter (fun i => e i = v), monomialEval ξ (c i) (e i) = 0 := by
    intro v
    have : ∀ i ∈ s.filter (fun i => e i = v),
        monomialEval ξ (c i) (e i) = c i * ∏ t, ξ t ^ v t := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      unfold monomialEval
      rw [hi.2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, h v, zero_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := s.image e)
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
  exact Finset.sum_eq_zero fun v _ => hgroup v

end MonomialEvaluation

section InvertibilityCheck

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The verifier checks `G * H = 1` entrywise by formal monomial
cancellation. Soundness of that check: a matrix with a right inverse
is injective on vectors, in particular `G ≠ 0` in every strong sense
needed (basis change is a genuine isomorphism). -/
theorem injective_of_mul_eq_one {G H : Matrix n n ℚ} (h : G * H = 1) :
    Function.Injective (fun x => H.mulVec (G.mulVec x)) := by
  intro x y hxy
  have key : ∀ z : n → ℚ, H.mulVec (G.mulVec z) = z := by
    intro z
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp h, Matrix.one_mulVec]
  simp only [] at hxy
  rw [key x, key y] at hxy
  exact hxy

/-- Direct form: `G * H = 1` implies `H` is a left inverse on vectors,
so the purported inverse in the certificate really inverts `G`. -/
theorem left_inverse_of_mul_eq_one {G H : Matrix n n ℚ} (h : G * H = 1)
    (x : n → ℚ) : H.mulVec (G.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp h, Matrix.one_mulVec]

end InvertibilityCheck

section Weights

variable {n : Type*} [Fintype n]

/-- Weights summing to zero per mode put the 1-PS in `SL`, not just
`GL`: `∏ j, t ^ (w j) = 1` for `t ≠ 0`. Binary-encoded weights are
checked by integer addition, polynomial in their bit-length. -/
theorem prod_zpow_weights_eq_one {w : n → ℤ} (hw : ∑ j, w j = 0)
    {t : ℚ} (ht : t ≠ 0) : ∏ j, t ^ w j = 1 := by
  classical
  have key : ∀ s : Finset n, ∏ j ∈ s, t ^ w j = t ^ (∑ j ∈ s, w j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih,
        ← zpow_add₀ ht]
  rw [key Finset.univ, hw, zpow_zero]

/-- Positive total weight kills a coefficient as `t → 0`, elementary
form: for integer weight `W ≥ 1` and `|t| ≤ 1`,
`|t ^ W * a| ≤ |t| * |a|`. Applied coefficientwise this is the
"λ(t)·(G·T) → 0" step; the orbit-closure conclusion is
Hilbert–Mumford, cited not formalized. -/
theorem abs_zpow_mul_le {W : ℤ} (hW : 1 ≤ W) {t a : ℚ} (ht : |t| ≤ 1) :
    |t ^ W * a| ≤ |t| * |a| := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, W = (k : ℤ) + 1 := ⟨(W - 1).toNat, by omega⟩
  by_cases ht0 : t = 0
  · subst ht0
    rw [hk]
    simp [zero_zpow, show ((k : ℤ) + 1) ≠ 0 by positivity]
  · rw [hk, zpow_add₀ ht0, zpow_one, zpow_natCast]
    rw [abs_mul, abs_mul, abs_pow]
    have h1 : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have h2 : 0 ≤ |t| * |a| := mul_nonneg (abs_nonneg t) (abs_nonneg a)
    calc |t| ^ k * |t| * |a| = |t| ^ k * (|t| * |a|) := by ring
      _ ≤ 1 * (|t| * |a|) := by
          exact mul_le_mul_of_nonneg_right h1 h2
      _ = |t| * |a| := one_mul _

end Weights

section VerifierSoundness

variable {r : ℕ} {ξ : Fin r → ℚ} {ι : Type*}

/-- **Coefficient-level verifier soundness.**
Suppose every output index `j` of non-positive total weight `W j ≤ 0`
has its transformed coefficient presented as a finite sum of monomial
terms that cancels formally (grouped coefficient-sums zero). Then
every numerically nonzero transformed coefficient has `W j > 0`.

Combined with `abs_zpow_mul_le` (positive weight ⇒ coefficient dies
as `t → 0`), `prod_zpow_weights_eq_one` (1-PS in `SL`), and
`left_inverse_of_mul_eq_one` (basis change is an isomorphism), this
is the full soundness argument modulo Hilbert–Mumford. -/
theorem verifier_soundness {J : Type*} (W : J → ℤ) (coeff : J → ℚ)
    (terms : J → Finset ι) (c : J → ι → ℚ) (e : J → ι → (Fin r → ℤ))
    (hcoeff : ∀ j, coeff j = ∑ i ∈ terms j, monomialEval ξ (c j i) (e j i))
    (hcheck : ∀ j, W j ≤ 0 → ∀ v : Fin r → ℤ,
      ∑ i ∈ (terms j).filter (fun i => e j i = v), c j i = 0)
    {j : J} (hj : coeff j ≠ 0) : 0 < W j := by
  by_contra hle
  push Not at hle
  exact hj (by
    rw [hcoeff j]
    exact formal_vanishing_eval_eq_zero (terms j) (c j) (e j) (hcheck j hle))

end VerifierSoundness

section CoupledTower

/-- Binary size of the tower exponent `2 ^ t` is `t + 1` bits.
This is the whole succinctness point: the entry `2 ^ (2 ^ t)` of the
`T_coupled` optimal flag has explicit bit-length `2 ^ t + 1`, but as
a monomial `ξ ^ (2 ^ t)` with `ξ = 2` its certificate cost is the
binary size of the exponent, `t + 1` bits. -/
theorem tower_exponent_size (t : ℕ) : Nat.size (2 ^ t) = t + 1 :=
  Nat.size_pow

/-- Total exponent bits for tower levels `t < m`:
`2 * ∑ t < m, (t + 1) = m * (m + 1)`, polynomial in `m`.
Hence the monomial certificate for the `T_coupled` flag is
polynomial-size even though the flag itself has exponential height. -/
theorem tower_total_exponent_bits (m : ℕ) :
    2 * ∑ t ∈ Finset.range m, Nat.size (2 ^ t) = m * (m + 1) := by
  rw [Finset.sum_congr rfl (fun t _ => tower_exponent_size t)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Canonical-flag height of `T_coupled` is exponential:
`H m = 2 * (2 ^ m - 1)` satisfies `2 ^ m ≤ H m + 2` and
`H m ≥ 2 ^ m` for `m ≥ 1`, while (previous theorem) its monomial
certificate exponent data is `O(m ^ 2)` bits. Exponential height
therefore does not obstruct a polynomial-size monomial certificate
for this family. -/
theorem coupled_height_exponential (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m ≤ 2 * (2 ^ m - 1) ∧ 2 * (2 ^ m - 1) + 2 = 2 ^ (m + 1) := by
  have h : 2 ≤ 2 ^ m := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  constructor <;> omega

/-- Tower entries are monomials in one generator: with `ξ = 2`,
`monomialEval (fun _ => 2) 1 (fun _ => (2 : ℤ) ^ t) = 2 ^ (2 ^ t)`,
and the reciprocal entry is the same with exponent `-(2 ^ t)`.
One generator (`r = 1`) suffices for the whole `T_coupled` flag. -/
theorem tower_entry_is_monomial (t : ℕ) :
    monomialEval (fun _ : Fin 1 => (2 : ℚ)) 1 (fun _ => (2 : ℤ) ^ t)
      = 2 ^ (2 ^ t) := by
  unfold monomialEval
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    one_mul]
  rw [show ((2 : ℤ) ^ t) = ((2 ^ t : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

theorem tower_reciprocal_is_monomial (t : ℕ) :
    monomialEval (fun _ : Fin 1 => (2 : ℚ)) 1 (fun _ => -((2 : ℤ) ^ t))
      = (2 ^ (2 ^ t) : ℚ)⁻¹ := by
  unfold monomialEval
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    one_mul]
  rw [show (-((2 : ℤ) ^ t)) = -(((2 ^ t : ℕ) : ℤ)) by push_cast; ring,
    zpow_neg, zpow_natCast]

end CoupledTower

end Research.MonomialCertificateCore
