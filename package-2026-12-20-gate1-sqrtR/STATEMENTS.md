# Statements — Gate 1(1) sqrt(R), 2026-12-20

Full notes are private; SHA-256 hashes in PRIVATE-MANIFEST.sha256.
No Lean in this delta.

## Theorem (Gate 1(1), polylog form)

Fix b >= 2. Gadget g_b(x,y,w) = <x,y> xor w, Alice x in F_2^b,
Bob (y,w), y != 0. For every R-round entanglement-assisted protocol
(Alice first, safe unitary, Bob final register B_R), with
sigma_B(z|y,w) Bob's final state averaged over x in the z-fibre,
F root fidelity, and QIC_fib(z) the fibre quantum information cost
(sum over rounds of half the conditional mutual information of the
message with the sender's input, conditioned on receiver register,
other party's input, and Z=z, inputs uniform on the z-fibre):

  1 - E_{y,w} F(sigma_B(0|y,w), sigma_B(1|y,w))
    <= O_b( polylog(R) * sqrt( R * min_z QIC_fib(z) ) ).

Proof modulo Anshu-Ben-David-Kundu Lemma 14 (arXiv:2012.03415),
resting on Braverman-Garg-Ko-Mao-Touchette's AND information-cost bound.
Exponents in R and in the fidelity gap are tight (Zeno family).

## Open / refuted

- Clean form with constant C_b (no polylog): OPEN. Equivalent in
  difficulty to a direct Omega(1/R) quantum information cost lower
  bound for AND, open in BGKMT (their bound has log^8 R loss).
- Per-round hybrid/recovery bound angle-step <= C sqrt(I_t): FALSE
  for every finite C (resend counterexample, I_t=0, angle pi/2).
- Identification QIC_ABD = 2 QIC_fib: FALSE. Correct comparability:
  2 QIC_fib <= QIC_ABD <= 4 QIC_fib in total (telescoping excess).
- Zero-R-loss product form delta <= C_b sqrt(QIC_fib(0) QIC_fib(1)):
  OPEN (Gate 1 proper).

## Corollary (conditional on Gate 2 embedding definitions)

Q >= Omega_b( (1-2 sqrt(eps))^2 * Adv_{H1}(f) / (R polylog R) )
for R-round protocols computing f o g_b^{⊗n} with per-z error eps,
f Hamming-1 adversary Adv_{H1}.
