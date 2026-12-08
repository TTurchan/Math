/- EDCP sample-complexity barrier: leaf-count arithmetic (BACKLOG rank 31).

    Lean 4.36.0 core only (no Mathlib, no imports). Source:
    `bqp-bpp/analysis-edcp-sample-complexity.md` (§§1-3, 5).

    The rank-31 result itself is a survey verdict over four routes, not a
    single theorem; the formalizable fragment is the exact leaf count of
    the Bai et al. sieve: each merge is (n+1)-to-1 and the chain has
    log q - 1 levels, so recovering the first n bits needs
    n * (n+1)^(log q - 1) leaves. The note's table:

        (n, q) = (64, 1024): 64 * 65^9   ~ 2^60.2
        (n, q) = (256, 1024): 256 * 257^9 ~ 2^80.1
        (n, q) = (256, 4096): 256 * 257^11 ~ 2^96.1
        (n, q) = (1024, 4096): 1024 * 1025^11 ~ 2^120.0

    Against a supply of poly(n) samples (a few thousand at these sizes)
    the gap is ~2^90 at n = 256, q = 4096. Core Lean has Nat.log2
    (not Nat.log); the general leaf-count identity is stated with the
    log2 value as a hypothesis, and the concrete values are decide facts. -/

/-- log2(1024) = 10, the chain depth parameter at q = 1024. -/
theorem log2_1024 : Nat.log2 1024 = 10 := by decide

/-- log2(4096) = 12, the chain depth parameter at q = 4096. -/
theorem log2_4096 : Nat.log2 4096 = 12 := by decide

/-- The leaf-count shape, in general: if log2 q = k then the sieve needs
    n * (n+1)^(k-1) leaves to recover the first n bits. -/
theorem leaf_count_general (n q k : Nat) (hlog : Nat.log2 q = k) :
    n * (n + 1) ^ (Nat.log2 q - 1) = n * (n + 1) ^ (k - 1) := by
  rw [hlog]

/-- Chain depth at q = 1024: log2 q - 1 = 9 merges. -/
theorem chain_depth_1024 : Nat.log2 1024 - 1 = 9 := by decide

/-- Chain depth at q = 4096: log2 q - 1 = 11 merges. -/
theorem chain_depth_4096 : Nat.log2 4096 - 1 = 11 := by decide

/-- Leaf count at (n, q) = (64, 1024): 64 * 65^9, exactly. -/
theorem leaves_64_1024 : 64 * 65 ^ 9 = 1325562421625000000 := by decide

/-- Leaf count at (64, 1024) against powers of two: ~2^60.2. -/
theorem leaves_64_1024_sandwich : 2 ^ 60 ≤ 64 * 65 ^ 9 ∧ 64 * 65 ^ 9 < 2 ^ 61 := by decide

/-- Leaf count at (n, q) = (256, 1024): 256 * 257^9, exactly. -/
theorem leaves_256_1024 : 256 * 257 ^ 9 = 1252097289189755623899392 := by decide

/-- Leaf count at (256, 1024) against powers of two: ~2^80.1. -/
theorem leaves_256_1024_sandwich : 2 ^ 80 ≤ 256 * 257 ^ 9 ∧ 256 * 257 ^ 9 < 2 ^ 81 := by decide

/-- Leaf count at (n, q) = (256, 4096): 256 * 257^11, exactly. -/
theorem leaves_256_4096 : 256 * 257 ^ 11 = 82699773853694169202930942208 := by decide

/-- Leaf count at (256, 4096) against powers of two: ~2^96.1. -/
theorem leaves_256_4096_sandwich : 2 ^ 96 ≤ 256 * 257 ^ 11 ∧ 256 * 257 ^ 11 < 2 ^ 97 := by decide

/-- Leaf count at (n, q) = (1024, 4096): 1024 * 1025^11, exactly. -/
theorem leaves_1024_4096 : 1024 * 1025 ^ 11 = 1343576737588497170410156250000000000 := by decide

/-- Leaf count at (1024, 4096) against powers of two: ~2^120.0. -/
theorem leaves_1024_4096_sandwich : 2 ^ 120 ≤ 1024 * 1025 ^ 11 ∧ 1024 * 1025 ^ 11 < 2 ^ 121 := by decide

/-- The demand/supply gap at n = 256, q = 4096: the supply is poly(n),
    a few thousand samples (<= 4096 here), while the demand is >= 2^96. -/
theorem demand_vs_supply : 4096 < 2 ^ 96 ∧ 2 ^ 96 ≤ 256 * 257 ^ 11 := by decide

/-- Route A exponent table (n = 256, log q = 12), b = 1: clearing 1 bit
    per merge costs E(1) = 12 * log2(256) = 96. -/
theorem routeA_b1 : 12 * Nat.log2 256 = 96 := by decide

/-- Route A, b = 2: E(2) = 6 * log2(512) = 54. -/
theorem routeA_b2 : 6 * Nat.log2 512 = 54 := by decide

/-- Route A, b = 4: E(4) = 3 * log2(1024) = 30. -/
theorem routeA_b4 : 3 * Nat.log2 1024 = 30 := by decide

/-- Route A, b = 3: log2(768) = 9, so E(3) = 4 * log2(768) lies in
    (36, 40) (the note's value is 38.3). -/
theorem routeA_b3 : Nat.log2 768 = 9 := by decide

/-- Route A, b = 6: log2(1536) = 10, so E(6) = 2 * log2(1536) lies in
    (20, 22) (the note's value is 21.2). -/
theorem routeA_b6 : Nat.log2 1536 = 10 := by decide

/-- Route A, b = 12: log2(3072) = 11, so E(12) = log2(3072) lies in
    (11, 12) (the note's value is 11.6) -- polynomial demand, the prize
    for clearing a whole log q bits per merge. -/
theorem routeA_b12 : Nat.log2 3072 = 11 := by decide

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000 in
/-- Structure does not change the class (§5.2): the flat EDCP demand at
    ML-KEM scale is 2^158 leaves against 2^6144 for the naive native
    structured merge -- both astronomically above poly supply. -/
theorem flat_vs_native : (2 : Nat) ^ 158 < 2 ^ 6144 := by decide
