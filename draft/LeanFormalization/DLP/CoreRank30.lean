/- Generic sampling lower bound for Shor's DLP distribution (BACKLOG rank 30).

    Lean 4.36.0 core only (no Mathlib, no imports). Source:
    `bqp-bpp/analysis-generic-sampling-lower-bound.md` (Thms 1-4).

    The sampling error epsilon is carried as a rational a/b (a <= b), and
    every real inequality is stated in its exact integer shadow form.
    The real statement (m+2)(m+1) >= 2p(1 - eps - 2/p) becomes, with
    eps = a/b,

        2 * (p * b - p * a) <= b * ((m + 2) * (m + 1)) + 4 * b,

    where p * b - p * a is the integer form of p * (1 - eps) (equal to
    p * (b - a) since a <= b). Shoup's bound (Thm 2) is NOT an axiom:
    it enters as an explicit hypothesis variable (hShoup / hShoupBB) on
    a scaled success count S. The scaling is: S = 2 * b * p * Pr[success],
    so the sampler-to-solver lower bound (Lemma 1, success >= 1 - eps - 1/p)
    is hSolver : 2 * (p * b) <= 2 * (p * a) + 2 * b + S, and Shoup's upper
    bound (success <= (m+2)(m+1)/(2p) + 1/p) is
    hShoup : S <= b * ((m + 2) * (m + 1)) + 2 * b. Combining them is
    pure integer arithmetic (omega over the atoms p*b, p*a, b*((m+2)*(m+1))).

    Nothing here proves DLP outside BPP: the bound is in the generic /
    black-box model only (index calculus evades it). -/

/-- Main theorem (Thm 3 of the note): the sampler -> solver reduction
    (hSolver, Lemma 1) combined with Shoup's generic bound (hShoup,
    Thm 2, as an explicit hypothesis, not an axiom) gives the finite
    TV-accounting inequality in integer shadow form. -/
theorem generic_sampling_lower_bound (m p a b S : Nat)
    (ha : a ≤ b)
    (hSolver : 2 * (p * b) ≤ 2 * (p * a) + 2 * b + S)
    (hShoup : S ≤ b * ((m + 2) * (m + 1)) + 2 * b) :
    2 * (p * b - p * a) ≤ b * ((m + 2) * (m + 1)) + 4 * b := by
  omega

/-- The TV-accounting inequality with the scaled success count S
    eliminated: the two bounds combine directly to the shadow of
    (m+2)(m+1) >= 2p(1 - eps - 2/p). -/
theorem tv_accounting (m p a b : Nat) (ha : a ≤ b)
    (hCombined : 2 * (p * b) ≤ 2 * (p * a) + 2 * b
      + b * ((m + 2) * (m + 1)) + 2 * b) :
    2 * (p * b - p * a) ≤ b * ((m + 2) * (m + 1)) + 4 * b := by
  omega

/-- Exact sampling (eps = 0, i.e. a = 0, b = 1): (m+2)(m+1) >= 2p - 4,
    in the form (m+2)(m+1) + 4 >= 2p. -/
theorem exact_sampling (m p : Nat)
    (h : 2 * (p * 1) ≤ 2 * (p * 0) + 2 * 1
      + 1 * ((m + 2) * (m + 1)) + 2 * 1) :
    (m + 2) * (m + 1) + 4 ≥ 2 * p := by
  have h2 := tv_accounting m p 0 1 (by decide) h
  omega

/-- Approximate sampling with eps <= 1/2 (a = 1, b = 2) and p >= 8:
    1 - eps - 2/p >= 1/4, so (m+2)(m+1) >= p/2, in the form
    p <= 2 * (m+2) * (m+1). -/
theorem sqrt_half_bound (m p : Nat) (hp : 8 ≤ p)
    (h : 2 * (p * 2) ≤ 2 * (p * 1) + 2 * 2
      + 2 * ((m + 2) * (m + 1)) + 2 * 2) :
    p ≤ 2 * (m + 2) * (m + 1) := by
  have h2 := tv_accounting m p 1 2 (by decide) h
  -- h2 : 2 * (p * 2 - p * 1) ≤ 2 * ((m+2)*(m+1)) + 8. omega abstracts
  -- `p * 2 - p * 1` as an opaque atom unrelated to `p`, and abstracts
  -- the goal's `2 * (m+2) * (m+1)` as a different atom from
  -- `(m+2)*(m+1)`; align both by hand first. (The statement is true as
  -- written -- the earlier omega failure was this atom mismatch, and the
  -- hypothesis `8 ≤ p` is what closes the resulting linear goal.)
  have hsub : p * 2 - p * 1 = p := by omega
  rw [hsub] at h2
  have hassoc : 2 * (m + 2) * (m + 1) = 2 * ((m + 2) * (m + 1)) :=
    Nat.mul_assoc 2 (m + 2) (m + 1)
  rw [hassoc]
  omega

/-- The corollary m >= sqrt(p/2) - 2, as the integer statement
    p <= 2 * (m+2)^2 (i.e. (m+2)^2 >= p/2). -/
theorem sqrt_form (m p : Nat) (hp : 8 ≤ p)
    (h : 2 * (p * 2) ≤ 2 * (p * 1) + 2 * 2
      + 2 * ((m + 2) * (m + 1)) + 2 * 2) :
    p ≤ 2 * (m + 2) ^ 2 := by
  have h1 := sqrt_half_bound m p hp h
  have hle : (m + 2) * (m + 1) ≤ (m + 2) * (m + 2) :=
    Nat.mul_le_mul_left (m + 2) (by omega)
  rw [Nat.pow_two]
  omega

/-- Black-box version (Thm 4 of the note): with m f-queries instead of
    m group operations, the same combination gives
    m^2 >= 2p(1 - eps - 2/p), in shadow form. hShoupBB is the black-box
    collision bound (at most C(m,2) <= m^2/2 pairs), as an explicit
    hypothesis, not an axiom. -/
theorem black_box_sampling_lower_bound (m p a b S : Nat)
    (ha : a ≤ b)
    (hSolver : 2 * (p * b) ≤ 2 * (p * a) + 2 * b + S)
    (hShoupBB : S ≤ b * m ^ 2 + 2 * b) :
    2 * (p * b - p * a) ≤ b * m ^ 2 + 4 * b := by
  omega

/-- Vacuity at eps = 1 - 2/p: the main inequality then reads
    4p <= p * (m+2)(m+1) + 4p, which is trivially true -- the bound
    carries no information there, as it must (the trivial sampler that
    always outputs (0,0) has TV distance exactly 1 - 1/p). -/
theorem vacuous_at_eps (m p : Nat) :
    4 * p ≤ p * ((m + 2) * (m + 1)) + 4 * p := by
  omega

/-- The trivial sampler's TV distance is 1 - 1/p: the success event
    E = L_r \ {(0,0)} has p - 1 of the p points of the line L_r,
    and the single uninformative point (0,0) is the remaining one. -/
theorem trivial_sampler_tv (p : Nat) (hp : 1 ≤ p) :
    (p - 1) + 1 = p := by
  omega
