# Statements addendum — 2026-12-20 supplement

Hashes in PRIVATE-MANIFEST.sha256 timestamp full private notes/scripts/TeX/Lean
(bqp-bpp + tls12, missing from the first 2026-12-20 package). Lean in
draft-lean/ is draft/scaffolding unless individual audit says otherwise.

## Jones polynomial / P vs BQP
- Jones estimation at t=e^{2πi/5}, plat closures, bridge number g: BQP at
  1/poly additive error (AJL); classical #P-hardness classically proved by
  Kuperberg (2015) only at δ ~ 2^{-0.694g}.
- R1-i: exponent ratio α=1/2 in Kuperberg's SBQP threshold; #P-hardness at
  δ = 2^{-Θ(√g)}. First movement of δ_#P since 2015.
- R1-ii: dummy-qubit padding gives #P-hardness at δ = 2^{-g^c} for every
  fixed c>0 (D=⌈1/c⌉, Dc≥1 sharp). Stops at δ=exp(-g^{o(1)}); does not
  touch 1/poly or Π₅. Not a P-vs-BQP separation.
- R1-iv: padding scale is ceiling for known amplification moves; open
  remainder (L-rep) re-presentation / (L-cab) cabling. R1 parked.

## DLP / modules
- Degree-2 and degree-3 (RS) proved in full; degree ≥4 open (missing M₃).
- FFS α>2/5 open in (2/5, 2/3); 4-twirl axis closed asymptotically, axis
  s₁≠1 at q=3, p=7 open. Torus HSP paper drafted, unreviewed for deposit.

## TLS 1.2
- Gap hunt negative: no unknown structural gap in RFC 5246. Fork awaiting
  pick: accept closure / conformance testing / DTLS 1.2 + TLS 1.3 surface.
