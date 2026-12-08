/-
  Miller + GRH does NOT give polynomial-time factoring (rank 44).
  Source: ~/workspace/factoring/analysis-miller-grh-factoring.md.
  Status: CORE LEAN, no imports. Step 1 (writing only; nothing compiled;
  bug-fixing is step 2). All proofs below are written, not checked.
  Statements are taken from the note as given; primary sources (Miller 1976,
  Canfield's thesis, Bach 1990) were not re-read.
  Notation (note §2): `λ(n)` = Carmichael function; `λ'(n) = lcm {p - 1 : p ∣ n}`
  over *distinct* prime divisors. There is no 2-power removal in `λ'` itself;
  the 2-adic handling is in the splitting step (`v₂`, `λ'/2`).
-/

/-- `λ'(pq) = lcm (p - 1) (q - 1)` for distinct primes `p, q`: `λ'(N)` is the
l.c.m. of `p - 1` over the *distinct* prime divisors of `N` (note §2). -/
def lam'Semiprime (p q : Nat) : Nat := Nat.lcm (p - 1) (q - 1)

/-- Rank 44, Proposition (note §2): semiprimes are always Case 2 — if
`N = pq` with `p < q` distinct odd primes, then `λ'(N) ∤ N - 1`. Hence
Miller's Case 3 — the only case in which his primality proof produces a
divisor — never occurs for RSA semiprimes. (Case 3 does occur for some `N`
with `≥ 3` prime factors, e.g. Carmichael numbers: `λ'(561) = 80 ∣ 560`.)
Proof (from the note): let `L = lcm (p-1) (q-1)`. `L ∣ (p-1)(q-1)`. If
`L ∣ pq - 1` then `L ∣ pq - 1 - (p-1)(q-1) = p + q - 2`. But `L` is a multiple
of `q - 1` and `L ≤ p + q - 2 < 2(q-1)`, so `L = q - 1`; then `q - 1 ∣ p - 1`,
impossible as `0 < p - 1 < q - 1`. The formalization below uses the equivalent
route `q - 1 ∣ (p - 1) + (q - 1)` together with `q - 1 ∣ q - 1`; it needs only
`2 ≤ p < q` (primality is used only for `2 ≤ p`).
Step-2 note: `Nat.Prime` and `Odd` do not exist in core Lean (they are
Mathlib), and the proof uses only `2 ≤ p`, so the statement is made with
the `2 ≤ p` / `2 ≤ q` hypotheses directly and the unused `Odd`
hypotheses are dropped; the conclusion is unchanged. -/
theorem lambda'_semiprime_not_dvd {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p < q) :
    ¬ lam'Semiprime p q ∣ p * q - 1 := by
  intro h
  have hp2 : 2 ≤ p := hp
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  unfold lam'Semiprime at h
  simp only [Nat.add_sub_cancel] at h
  -- h : Nat.lcm a b ∣ (a + 1) * (b + 1) - 1
  have hexp : (a + 1) * (b + 1) - 1 = a * b + a + b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [hexp] at h
  have h1 : Nat.lcm a b ∣ a * b :=
    Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
  have h2 : Nat.lcm a b ∣ a + b := by
    have hsub := Nat.dvd_sub h h1
    have heq : a * b + a + b - a * b = a + b := by omega
    rwa [heq] at hsub
  have h3 : b ∣ a + b := Nat.dvd_trans (Nat.dvd_lcm_right a b) h2
  have h4 : b ∣ a := by
    have hsub := Nat.dvd_sub h3 (Nat.dvd_refl b)
    have heq : a + b - b = a := by omega
    rwa [heq] at hsub
  have hab : 1 ≤ a := by omega
  have hle : b ≤ a := Nat.le_of_dvd (by omega : 0 < a) h4
  omega

/-- Rank 44, finite counterexample (note §0, §4): `N = 35`, `a = 2` has
Jacobi symbol `(2/35) = -1`, yet `2 ^ 17 ≡ 32 (mod 35)` and both gcds are 1,
so the Jacobi-gcd step with exponent `(N-1)/2` fails. (The Jacobi symbol
itself is not available in core Lean; the mod and gcd facts below are the
checkable content.) -/
theorem pow17_mod35 : 2 ^ 17 % 35 = 32 := by decide

theorem gcd_pow17_sub_one_35 : Nat.gcd (2 ^ 17 - 1) 35 = 1 := by decide

theorem gcd_pow17_add_one_35 : Nat.gcd (2 ^ 17 + 1) 35 = 1 := by decide

/-- Rank 44 (note §4): `2 ^ 17 ≡ 2 (mod 5)` and `≡ 4 (mod 7)`; the residues
`±1` mod 5 are `{1, 4}`, mod 7 are `{1, 6}` — 2 and 4 are in neither set, so
`2 ^ 17 - 1` and `2 ^ 17 + 1` are divisible by neither 5 nor 7. -/
theorem pow17_mod5 : 2 ^ 17 % 5 = 2 := by decide

theorem pow17_mod7 : 2 ^ 17 % 7 = 4 := by decide

/-- Rank 44 (note §4): `a = 11` has Jacobi `+1` mod 35 yet splits via
`gcd (11 ^ 17 - 1, 35) = 5` — the Jacobi condition is neither necessary nor
sufficient. (The note gives no value for `11 ^ 17 mod 35`; none is stated.) -/
theorem gcd_pow17_11 : Nat.gcd (11 ^ 17 - 1) 35 = 5 := by decide

/-- Rank 44 (note §4): the same base `a = 2` with the correct exponent
`6 = λ'/2` splits: `2 ^ 6 = 64 ≡ 29 (mod 35)`, `29 ≡ -1 (mod 5)`,
`≡ +1 (mod 7)`, so `gcd (29 - 1, 35) = 7` and `gcd (29 + 1, 35) = 5`. -/
theorem pow6_mod35 : 2 ^ 6 % 35 = 29 := by decide

theorem gcd_28_35 : Nat.gcd (29 - 1) 35 = 7 := by decide

theorem gcd_30_35 : Nat.gcd (29 + 1) 35 = 5 := by decide

/-- Rank 44 (note §2): `λ'(35) = lcm (4, 6) = 12 ∤ 34`. -/
theorem lambda'_35 : Nat.lcm (5 - 1) (7 - 1) = 12 := by decide

/-- Rank 92 instance (note §2, via the Miller reader): `M = lcm (1..10) = 2520`
splits `N = 35` (`12 ∣ 2520`), while `M = N - 1 = 34` splits it for no base. -/
theorem lcm_one_to_ten : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].foldl Nat.lcm 1) = 2520 := by
  decide

theorem dvd_12_2520 : 12 ∣ 2520 := by decide

/-- Rank 44 (note §2): `λ'(561) = 80 ∣ 560` — Case 3 does occur for some `N`
with `≥ 3` prime factors (Carmichael numbers). -/
theorem lambda'_561 : ([2, 10, 16].foldl Nat.lcm 1) = 80 := by decide

theorem dvd_80_560 : 80 ∣ 560 := by decide
