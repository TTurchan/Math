/-
  No fourth way — the lcm / Pollard p−1 identity (rank 92 fragment).
  Source: ~/workspace/factoring/analysis-factoring-new-mechanisms.md §2, §6.
  Status: DRAFT, step 1 (writing only; nothing compiled; bug-fixing is step 2).
  Mathlib is assumed available for the statements below (`import Mathlib`);
  a Mathlib fetch is running in the background and is assumed NOT to have
  succeeded here, so nothing in this file has been checked against Mathlib.
  Statements are taken from the note as given; primary sources were not
  re-read. Caveats recorded in LEDGER.md.
  The "no fourth way" headline ("no third identity-shape is known") is a
  meta/survey claim, recorded in the ledger, not a theorem. The formalizable
  fragment is the lcm(1..B) / Pollard p−1 identity below.
  First missing lemma / framework: the prime-power characterization of
  `lcm (1..B)` (needs `Nat.factorization` / `padicValNat`); order / modular
  arithmetic in `ZMod`.
-/

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-- `lcm (1..B)`: the l.c.m. of `1, …, B`. -/
def lcmRange (B : ℕ) : ℕ := (List.range' 1 B).foldl Nat.lcm 1

/-- A prime power divides an l.c.m. iff it divides one of the factors. -/
private theorem prime_pow_dvd_lcm_iff {p k a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b := by
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [hp.pow_dvd_iff_le_factorization hab, Nat.factorization_lcm ha hb,
    Finsupp.sup_apply, le_sup_iff, ← hp.pow_dvd_iff_le_factorization ha,
    ← hp.pow_dvd_iff_le_factorization hb]

/-- The accumulator of a `lcm`-fold divides the fold. -/
private theorem foldl_lcm_acc_dvd : ∀ (l : List ℕ) (a : ℕ),
    (∀ x ∈ l, 0 < x) → a ∣ l.foldl Nat.lcm a := by
  intro l
  induction l with
  | nil => intro a _; exact dvd_rfl
  | cons x xs ih =>
    intro a hpos
    rw [List.foldl_cons]
    exact dvd_trans (Nat.dvd_lcm_left a x)
      (ih _ (fun y hy => hpos y (List.mem_cons_of_mem x hy)))

/-- Every element of a list divides its `lcm`-fold (from a positive accumulator). -/
private theorem dvd_foldl_lcm : ∀ (l : List ℕ) (a m : ℕ), 0 < a →
    (∀ x ∈ l, 0 < x) → m ∈ l → m ∣ l.foldl Nat.lcm a := by
  intro l
  induction l with
  | nil => intro a m _ _ hm; simp at hm
  | cons x xs ih =>
    intro a m ha hpos hm
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with h | hm
    · rw [h]
      exact dvd_trans (Nat.dvd_lcm_right a x)
        (foldl_lcm_acc_dvd xs _ (fun y hy => hpos y (List.mem_cons_of_mem x hy)))
    · exact ih _ _ (Nat.pos_of_ne_zero
          (Nat.lcm_ne_zero ha.ne' (hpos x List.mem_cons_self).ne'))
        (fun y hy => hpos y (List.mem_cons_of_mem x hy)) hm

/-- If a prime power divides a `lcm`-fold, it divides the accumulator or an element. -/
private theorem prime_pow_dvd_foldl_lcm {p k : ℕ} (hp : p.Prime) :
    ∀ (l : List ℕ) (a : ℕ), (∀ x ∈ l, 0 < x) → 0 < a →
    p ^ k ∣ l.foldl Nat.lcm a → p ^ k ∣ a ∨ ∃ m ∈ l, p ^ k ∣ m := by
  intro l
  induction l with
  | nil => intro a _ _ h; exact Or.inl h
  | cons x xs ih =>
    intro a hpos ha h
    rw [List.foldl_cons] at h
    have hx : 0 < x := hpos x List.mem_cons_self
    have hax : 0 < Nat.lcm a x :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha.ne' hx.ne')
    rcases ih _ (fun y hy => hpos y (List.mem_cons_of_mem x hy)) hax h with h | ⟨m, hm, hmd⟩
    · rw [prime_pow_dvd_lcm_iff hp ha.ne' hx.ne'] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self, h⟩
    · exact Or.inr ⟨m, List.mem_cons_of_mem x hm, hmd⟩

/-- A `lcm`-fold from a positive accumulator over positive elements is positive. -/
private theorem foldl_lcm_pos : ∀ (l : List ℕ) (a : ℕ), 0 < a →
    (∀ x ∈ l, 0 < x) → 0 < l.foldl Nat.lcm a := by
  intro l
  induction l with
  | nil => intro a ha _; exact ha
  | cons x xs ih =>
    intro a ha hpos
    rw [List.foldl_cons]
    exact ih _ (Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero ha.ne' (hpos x List.mem_cons_self).ne'))
      (fun y hy => hpos y (List.mem_cons_of_mem x hy))

/-- `lcm (1..B)` is positive. -/
private theorem lcmRange_pos (B : ℕ) : 0 < lcmRange B := by
  have hpos : ∀ x ∈ List.range' 1 B, 0 < x := by
    intro x hx
    rw [List.mem_range'] at hx
    obtain ⟨i, _, hi⟩ := hx
    omega
  exact foldl_lcm_pos _ _ (by norm_num) hpos

/-- Rank 92, the lcm / Pollard p−1 identity (note §2): `lcm (1..B)` is a
multiple of `λ'(N)` iff `p - 1` and `q - 1` are both `B`-powersmooth, i.e.
every prime power dividing them is `≤ B`. The split rate exceeds the
both-powersmooth rate because one-sided splits occur (`ord_p (a) ∣ M` but
`ord_q (a)` not, or vice versa) — that is exactly `gcd (a ^ M - 1, N)`, i.e.
Pollard p−1. Success is Dickman-gated and falls with bits at fixed `B`.
Stated here as the divisibility characterization: `n ∣ lcm (1..B)` iff every
prime power dividing `n` is `≤ B`. -/
theorem dvd_lcmRange_iff {B n : ℕ} :
    n ∣ lcmRange B ↔
      ∀ p k : ℕ, p.Prime → 0 < k → p ^ k ∣ n → p ^ k ≤ B := by
  have hpos : ∀ x ∈ List.range' 1 B, 0 < x := by
    intro x hx
    rw [List.mem_range'] at hx
    obtain ⟨i, _, hi⟩ := hx
    omega
  constructor
  · intro h p k hp hk hpk
    have hpkL : p ^ k ∣ (List.range' 1 B).foldl Nat.lcm 1 := dvd_trans hpk h
    rcases prime_pow_dvd_foldl_lcm hp _ _ hpos (by norm_num) hpkL with h1 | ⟨m, hm, hmd⟩
    · -- `p ^ k ∣ 1` is impossible for a prime `p` and `k > 0`.
      exfalso
      have hpk1 : p ^ k = 1 := Nat.dvd_one.mp h1
      have hge : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      have hp1 : 1 < p := hp.one_lt
      omega
    · rw [List.mem_range'] at hm
      obtain ⟨i, hiB, rfl⟩ := hm
      have hmi : p ^ k ≤ 1 + 1 * i := Nat.le_of_dvd (by omega) hmd
      omega
  · intro h
    by_cases hn : n = 0
    · -- If `n = 0`, the hypothesis fails at any prime `p > B`.
      subst hn
      obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
      have hle := h p 1 hp (by norm_num) (dvd_zero _)
      rw [pow_one] at hle
      omega
    · have hL : lcmRange B ≠ 0 := (lcmRange_pos B).ne'
      rw [← Nat.factorization_le_iff_dvd hn hL]
      intro p
      by_cases hpp : p.Prime
      · by_cases hk0 : n.factorization p = 0
        · rw [hk0]; exact Nat.zero_le _
        · have hpkdvd : p ^ (n.factorization p) ∣ n :=
            (hpp.pow_dvd_iff_le_factorization hn).mpr le_rfl
          have hpkle : p ^ (n.factorization p) ≤ B :=
            h p _ hpp (Nat.pos_of_ne_zero hk0) hpkdvd
          have hp1 : 1 ≤ p ^ (n.factorization p) := pow_pos hpp.pos _
          have hmem : p ^ (n.factorization p) ∈ List.range' 1 B := by
            rw [List.mem_range']
            exact ⟨p ^ (n.factorization p) - 1, by omega, by omega⟩
          have hdvd : p ^ (n.factorization p) ∣ (List.range' 1 B).foldl Nat.lcm 1 :=
            dvd_foldl_lcm _ _ _ (by norm_num) hpos hmem
          exact (hpp.pow_dvd_iff_le_factorization hL).mp hdvd
      · rw [Nat.factorization_eq_zero_of_not_prime n hpp]
        exact Nat.zero_le _

/-- Rank 92, one-sided Pollard p−1 split (note §2): if `a ^ M ≡ 1 (mod p)` but
`a ^ M ≢ 1 (mod q)` for distinct primes `p < q`, then `gcd (a ^ M - 1, p * q)`
is a proper nontrivial divisor (it equals `p`). Hypotheses are stated with
`Nat.ModEq`. The note's instance is `M = lcm (1..B)`, `N = 35`:
`λ'(35) = 12` does not divide `34 = N - 1` (Miller Case 2), while
`M = lcm (1..10) = 2520` splits it (`12 ∣ 2520`) — see `Miller.lean`. -/
theorem pollard_pminus1_one_sided {p q a M : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p < q) (hM : 1 < a ^ M)
    (hpsplit : a ^ M ≡ 1 [MOD p]) (hqsplit : ¬ a ^ M ≡ 1 [MOD q]) :
    1 < Nat.gcd (a ^ M - 1) (p * q) ∧ Nat.gcd (a ^ M - 1) (p * q) < p * q := by
  have h1le : 1 ≤ a ^ M := Nat.one_le_of_lt hM
  have hp_dvd : p ∣ a ^ M - 1 :=
    (Nat.modEq_iff_dvd' h1le).mp hpsplit.symm
  have hq_ndvd : ¬ q ∣ a ^ M - 1 :=
    fun hqd => hqsplit (((Nat.modEq_iff_dvd' h1le).mpr hqd).symm)
  have hg0 : 0 < Nat.gcd (a ^ M - 1) (p * q) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hp_gcd : p ∣ Nat.gcd (a ^ M - 1) (p * q) :=
    Nat.dvd_gcd hp_dvd (Nat.dvd_mul_right p q)
  have hgt1 : 1 < Nat.gcd (a ^ M - 1) (p * q) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hg0 hp_gcd)
  have hlt : Nat.gcd (a ^ M - 1) (p * q) < p * q := by
    have hle : Nat.gcd (a ^ M - 1) (p * q) ≤ p * q :=
      Nat.gcd_le_right _ (Nat.mul_pos hp.pos hq.pos)
    have hne : Nat.gcd (a ^ M - 1) (p * q) ≠ p * q := by
      intro heq
      apply hq_ndvd
      have hq1 : q ∣ Nat.gcd (a ^ M - 1) (p * q) := by
        rw [heq]; exact Nat.dvd_mul_left q p
      exact Nat.dvd_trans hq1 (Nat.gcd_dvd_left _ _)
    exact lt_of_le_of_ne hle hne
  exact ⟨hgt1, hlt⟩
