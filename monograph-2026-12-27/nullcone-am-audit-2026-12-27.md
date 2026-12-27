# Audit: Null cone in AM under GRH drop-in (pasted 2026-12-27)

## Verdict
Essentially correct. Integrate after citation/provenance/wording repairs.
This is a genuine reframing: unconditional NP membership remains open, but
outside-NP would refute GRH + Miltersen--Vinodchandran (the conjunction).

## What checks
- Pattern lemma: Hilbert--Mumford + conjugation to diagonal torus gives
  support in {a_i+b_j+c_k>0}; integer weights give LP >=1. Conversely rational
  LP weights scale to integers; GL factors scale to SL without moving support;
  conjugate diagonal 1-PS destabilizes. Empty support/zero tensor fine.
- Sigma_S(T): cubic support-vanishing equations plus g_r h_r=I encode exactly
  invertible g with supp(g.T) subset S. Polynomial size in dense input.
- Merlin sends S, Arthur LP-checks torus instability, then Koiran AM protocol
  for Sigma_S: MAM = AM (Babai). Completeness/soundness quantifiers correct.
- Corollary: GRH + MV (AM=NP) => N in NP. GRH + coNP-hard (many-one) =>
  coNP subset AM => PH=Sigma_2^p (BHZ). Unconditional PSPACE by iterating S
  in polynomial space + HN in PSPACE.

## Repairs before integrating
1. Koiran citation: journal article (J. Complexity 12, 273--286) states
   HN in RP^NP subset Pi_2^p under GRH; AM form is extended report Theorem 2,
   as cited in later literature. Cite both precisely, not "Koiran 1996 (HN in AM)"
   as if journal theorem.
2. Provenance: Hexagon 2611.01018v2 (1 Dec 2026, AI-produced, no human check)
   Theorem E already reduces null-cone membership for explicit connected
   reductive representations to HN, hence AM under its half-plane/GRH route,
   and CH unconditionally via Andrews--Garg--Schost / Meiburg. So do not claim
   novelty/folklore-only from the four searched sources. The tensor pattern proof
   is still a clean self-contained specialization.
3. Unconditional bound: PSPACE is correct but no longer the best cited bound if
   Andrews--Garg--Schost HN in counting hierarchy is accepted; add CH with
   citation or explicitly say PSPACE is the classical bound used here.
4. Logic wording: proving N notin NP refutes (GRH AND MV), i.e. at least one
   fails; it does not refute each separately.
5. Generality: d-tensors verbatim; quivers with explicit dimension vectors yes;
   arbitrary rational representations only with explicit polynomial-size weight
   data and polynomial equations for the group action. Not verbatim from the
   tensor proof alone.
6. Merlin witness description: in Koiran hashing protocol Arthur sends hash,
   Merlin replies with a good prime p and F_p-point; "many primes" is the set
   lower-bound being proved, not a static Merlin witness. Derandomization target
   is replacing that set-lower-bound interaction on {Sigma_S(T)}.
7. Approximate scaling: Franks--Reichenbach Thm 1.4 diameter lower bound is at
   epsilon <= exp(-C n^2 log n), far below gap scale exp(-Theta(n)); Thm 1.6
   gap <= 2^{-Cdn}. So caveat "neither rules out poly-bit g at gap threshold"
   is correct, but state epsilon-vs-gap scale explicitly.
8. coNP-hardness: specify polynomial-time many-one hardness for BHZ step.

## Programme consequence
- Claim (iii) outside NP: conditionally false under GRH+MV; keep only as
  unconditional open statement with that label.
- B-pair/Lemma B/Kempf tallness: certificate-format bounds only; cannot separate
  N from NP. Already known in programme, now with conditional complexity reason.
- Positive unconditional NP: open. Routes: poly-height flag, SEL/TOWER,
  poly-degree/height algebraic point of Sigma_S, or derandomize Koiran on this
  structured family. Generic HN in NP is open even sparse univariate, so
  structure of Sigma_S must be used essentially.
