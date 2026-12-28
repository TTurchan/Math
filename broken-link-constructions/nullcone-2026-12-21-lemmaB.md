# Null cone NP front 2: Lemma B balanced 3m–4m rigidity

Date: 2026-12-21. Script: `nullcone_2026_12_21_lemmaB_check.py`
(sections `exact-short coord broken-link rational pair extension`).
Nothing pushed.

## 0. Bottom line

**Lemma B (every destabilizing flag of $T_{\mathrm{coupled}}$ has an
exponential-height step) is neither proved nor refuted. But its
lowest-step form is false, exactly and rationally:**

> **Theorem (broken link, §2).** For every $m\ge12$ there are rational
> subspaces $U_0,U_1,U_2\subset\mathbf Q^n$, $n=7m+4$, each of dimension
> $4m$, with $T_{\mathrm{coupled}}(U_0,U_1,U_2)=0$, basis entries in
> $\{0,\pm1,\pm\tfrac12,\pm2,\pm3,\tfrac34\}$, and height
> $H(U_r)=\log_2\det(U_r\cap\mathbf Z^n)=O(m)$.

So a balanced $4m$ isotropic threshold triple — the object the
$3m$–$4m$ programme hoped to classify as tower-forcing — can be
completely short. The near-isotropic height-$\approx11$ triples at
$m=4$ (`lemma-b-computational.md`) were not a numerical mirage; they
are this construction. Any proof of Lemma B must use extension data
(low–low–high entries / weights across steps), not lowest-step
isotropy, dimension profile, or height of one threshold triple.

What survives as the live obstruction is the **pairwise-bilinear
regime** (§4): Profile I ($3m$ balanced countermodel profile) would
require $T(U,V,\mathbf C^n)=T(V,W,\mathbf C^n)=T(W,U,\mathbf C^n)=0$
at $\dim=3m$. Coordinate triples max out at balanced dimension $2m$
(ILP-exact, $m=3,\dots,6$) and total dimension $n$; arbitrary-subspace
search finds residual $0$ at $2m$ and $\approx3$ / $\approx6$–$8$ at
$2m+1$ / $3m$ ($m=3,4$). Conjecture: balanced pairwise dimension
$\le2m+O(1)$, ideally $\dim U+\dim V+\dim W\le n$ for any pairwise
triple, which would kill every two-step flag. That is now the
precise missing lemma, together with an extension/matching lemma
for multi-step flags (§5).

## 1. Setup

$n=7m+4$; coordinates per mode: heads $h_s$, tails $\tau_s$
($s<2m$, together $P$), aux $a_j$ ($j<2m$, block $A$), Block-2 $b_i$
($i<m+4$, block $B$). Entry types (`lemma-b-algebra.md` §1): $PPP$
squaring, $PPA$ reciprocal/top, $PAA$ pin, $PBB$ coupling, $BBB$
Block-2; no other types. Pin forms $L_0=h_0+2\tau_0$,
$L_1=2h_1+\tau_1$; coupling uses only $L_0$ against Block-2 pairs.
Paired vectors $\eta_s(v)=\tau_s-v_sh_s$. Optimal tower:
$v_{2t}=2^{2^t}$, $v_{2t+1}=2^{-2^t}$, lowest step
$\eta\oplus\mathrm{aux}$ (dim $4m$), height $\approx2^{m+1}$.

Direct computation from the gadget list (script-verified formulas):
$$
T(\eta_s,\eta_s,\eta_{s+2})=v_s^2-v_{s+2}\ \text{(and permutations)},\qquad
T(a_{2t},\eta_{2t},\eta_{2t+1})=v_{2t}v_{2t+1}-1,
$$
top-gadget values $T(a_k,\eta_s,\eta_{s'})=0$ for all $v$ (antisymmetry),
pin values vanish iff $L_0(\eta_0)=L_1(\eta_1)=0$, i.e. $v_0=2$,
$v_1=\tfrac12$ (other $\eta_s$ have $L_0=L_1=0$ automatically).

## 2. Broken-link theorem: short $4m$ isotropic triple

Take paired values with **one broken squaring link**:
$$
v_0=2,\qquad v_1=\tfrac12,\qquad v_s=1\ \ (s\ge2).
$$
Reciprocal holds ($v_{2t}v_{2t+1}=1$), pins hold, squaring
$v_{s+2}=v_s^2$ holds for $s\ge2$ and fails only at $s=0,1$:
defects $v_0^2-v_2=3$, $v_1^2-v_3=-\tfrac34$.
Low steps (mode $r=0,1,2$):
$$
U_r=\operatorname{span}\{\eta_s+\beta_{r,s}\ (s<2m),\ a_j\ (j<2m)\},
\qquad \beta_{r,s}\in B\text{-space},\ \beta_{r,s}=0\ (s\ge4),
$$
$\dim U_r=4m$. By entry types, every column-type triple vanishes
except $\eta\eta\eta$:

- $AAA$, $AAB$: no such entries. $AA(P{+}B)$: pin type $PAA$ needs
  $L_0/L_1$ of the $\eta$ part, which is $0$ by $v_0=2,v_1=\tfrac12$.
- $A(P{+}B)(P{+}B)$: only $PPA$ reciprocal/top on the $P$ parts,
  $0$ by reciprocal + antisymmetry.
- $(P{+}B)^3$: $PPP$ squaring defect $+$ $PBB$ coupling $+$ $BBB$.
  Coupling is $L_0(\eta_s)\cdot(\text{Block-2 pair})=0$ for all $s$.

Hence isotropy is exactly the finite system, for slots $a,b,c<4$
(other slots automatic),
$$
\mathrm{BBB}(\beta_{0,a},\beta_{1,b},\beta_{2,c})=D_{abc},
$$
where $D$ is $-3$ on permutations of $(0,0,2)$, $+\tfrac34$ on
permutations of $(1,1,3)$, $0$ else. This is where Block-2 mixing
pays for the broken link: $\mathrm{BBB}$ has $m+4$ coordinates to
absorb a fixed $4\times4\times4$ defect tensor.

**Explicit rational solution, $m\ge12$.** Set, for $i\ge1$,
$$
\beta_{0,a}[i]=\mathbf 1_{a\equiv i\ (4)},\qquad
\beta_{1,b}[i]=\mathbf 1_{b=\lfloor (i\bmod 16)/4\rfloor},\qquad
\beta_{0,a}[0]=\beta_{1,b}[0]=0.
$$
For $1\le k\le m$, the $\mathrm{BBB}$ entries with third coordinate
$k$ are exactly $(k,0,k)$ and $(k+1,k,k)$ (from the doubling chain;
specials have third coordinate $\ge m+1$). So the contracted column
$$
M_{a,b;k}:=\sum_{i,j}\mathrm{BBB}_{ijk}\beta_{0,a}[i]\beta_{1,b}[j]
=\beta_{0,a}[k]\beta_{1,b}[0]+\beta_{0,a}[k+1]\beta_{1,b}[k]
=\delta_{a,(k+1)\bmod 4}\,\delta_{b,\lfloor(k\bmod16)/4\rfloor}
$$
is a matrix unit $E_{a(k),b(k)}$, and $k\mapsto(a(k),b(k))$,
$k=1,\dots,16$, is a bijection onto $\{0,1,2,3\}^2$.
Define $\beta_{2,c}[k]=D_{a(k),b(k),c}$ for $1\le k\le16$, else $0$.
$D_{a,b,c}\ne0$ only for $(a,b)\in\{(0,0),(0,2),(2,0),(1,1),(1,3),
(3,1)\}$, i.e. $k\in\{3,11,1,4,12,6\}\subset[1,m]$ for $m\ge12$;
$\beta_{2,c}$ is supported there with values in $\{-3,\tfrac34\}$.
Then $\sum_k M_{a,b;k}\beta_{2,c}[k]=D_{a,b,c}$ for all $a,b,c$,
since exactly one $k$ has $(a(k),b(k))=(a,b)$. ∎

Height: basis column norms are $O(\sqrt m)$ (four $\eta$ columns in
modes 0,1 carry $\approx(m+4)/4$ ones in $\beta$) and $O(1)$
otherwise, so Hadamard on the Gram determinant gives
$H(U_r)=O(m)$. Entries are in $\{0,\pm1,\pm\tfrac12,\pm2,\pm3,
\tfrac34\}$. Script section `rational` verifies exact rational
isotropy (transformed support empty) for $m=12,\dots,20$.

**Numerical range.** With bounded algebraic values
$v_{2t}=2^{2^{t-m+1}}$ ($t\ge1$), $v_0=2$ (script `broken-link`),
Gauss–Newton on the $64$ $\beta$-equations ($12(m+4)$ variables)
reaches residual $\le4.2\times10^{-13}$ for $m=3,\dots,16$,
$\max|\beta|\le5.93$ ($m=3$), $\le2.8$ ($m\ge4$); Jacobian rank
$60/64$ ($m=3$), $62/64$ ($m=4$), $64/64$ ($m\ge5$). So short
$4m$ isotropic triples exist numerically at every $m\ge3$; the
rational closed form above covers $m\ge12$, and $3\le m\le11$ is
only missing an explicit rational $\beta$ (the $\beta$ system is
defined over $\mathbf Q$ once $v_s=1$, $s\ge2$).

**Simpler $3m+1$ version (exact, all $m$).**
$U=\mathrm{aux}\oplus\operatorname{span}\{\eta_{2t+1}\}\oplus
\operatorname{span}\{b_{m+1}\}$, dim $3m+1$, rational, entries
$\le1$ in absolute value, is isotropic (subset of
$\eta\oplus\mathrm{aux}\oplus\operatorname{span}\{b_{m+1}\}$;
script `exact-short`, $m=3,\dots,8$, exact). It is not pairwise
bilinear: pair support has $18m-10$ entries.

## 3. What this kills and what it does not

Killed:

- Lowest-step / threshold-triple rigidity at dims $3m$–$4m$:
  short isotropic triples exist at $3m+1$ (all $m$) and $4m$
  ($m\ge12$ rational, $m\ge3$ numerical). No argument of the form
  "balanced isotropic $\Rightarrow$ tower ratios $\Rightarrow$
  height" can work; Block-2 mixing absorbs exactly one broken
  squaring link, and one broken link is all that separates the
  tower from bounded values.
- Dimension-profile forcing (already known: Profile I/II
  countermodels, `lemma-b-profile.md` §3) is now matched by
  actual short subspaces at the top of the balanced range, not
  just profiles.

Not killed: Lemma B itself. A destabilizing flag needs weights on
a full basis with every support entry of positive total weight.
Completing the broken-link low step by $\alpha_s=e_{h_s}$ and
Block-2 coordinates gives exact support $801$ entries at $m=12$,
of which $533$ are low–low–high, and LP margin exactly $0$
(script `extension`; same at $m=4,5,6$ numerically, support
$773$–$1161$). So this completion does not destabilize, in line
with all previous short-flag searches. The obstruction has moved,
precisely, to extension.

## 4. Pairwise-bilinear regime: the Profile I gate

Profile I weights ($3m$ weights $-1$, $4m+4$ weights
$3m/(4m+4)$ per mode) destabilize iff the $3m$-dim low steps
satisfy the pairwise vanishings
$$
T(U,V,\mathbf C^n)=T(V,W,\mathbf C^n)=T(W,U,\mathbf C^n)=0
\tag{$\ast$}
$$
(sums $-1-1+\tfrac{3m}{4m+4}<0$, $-1+2\cdot\tfrac{3m}{4m+4}>0$).
More generally any two-step flag with low dims $d_A,d_B,d_C$ and
destabilizing weights needs $(\ast)$ and $d_A+d_B+d_C>n$ (mass:
uniform matching mass on low coordinates is $(d_A+d_B+d_C)/n\le1$
if every support entry has $\le1$ low coordinate, which is
$(\ast)$; destabilization is exactly absence of that matching).

**Coordinate case (ILP-exact, script `coord`).** $(\ast)$ for
coordinate subspaces is an independent set in the pair graph
($3n$ vertices, edge $(M,i)$–$(M',j)$ iff some entry has those
coordinates in modes $M,M'$):

| $m$ | max total dim | max balanced dim | $2m$ | $3m$ |
|---|---|---|---|---|
| 3 | $25=n$ | 6 | 6 | 9 |
| 4 | $32=n$ | 8 | 8 | 12 |
| 5 | $39=n$ | 10 | 10 | 15 |
| 6 | $46=n$ | 12 | 12 | 18 |

Max total $=n$ would follow in general from a partition of the
pair graph into $n$ triangles; such packings exist for $m=3,4,5$
(ILP, script `coord`), pattern not yet extracted. Balanced
coordinate dimension is exactly $2m$ in range — a full $m$ short
of Profile I.

**Arbitrary subspaces (numerical, script `pair`).** L-BFGS-B on
$\|T(U,V,\cdot)\|^2+\|T(V,W,\cdot)\|^2+\|T(W,U,\cdot)\|^2$ in
graph charts over the coordinate optima, entries in $[-4,4]$,
4 seeds: residual $0$ at $d=2m$ (the coordinate triple),
$3.22$ ($m=3$) / $2.95$ ($m=4$) at $d=2m+1$, $6.05$ / $8.02$ at
$d=3m$. No near-miss: unlike isotropy, pairwise vanishing does
not soften under block mixing in these searches.

> **Conjecture (B-pair).** $(\ast)$ implies
> $\dim U+\dim V+\dim W\le n$; in particular balanced
> $\dim\le2m+O(1)$ (coordinate-sharp at $2m$ for $m\le6$).
> This kills Profile I and every two-step destabilizing flag.

Evidence is coordinate-exact plus local search only; no proof.
Note $(\ast)$ at balanced $2m$ is cheap (coordinate), so the
constant matters: $3m$ is the gate, $2m$ is attainable.

## 5. Classification of the balanced regime, and missing lemmas

For a destabilizing flag let $k^*=\max\{k:\sum_M q_M(k)\le0\}$
(balanced quantile level, $q_M$ sorted weights). Profile data
allow $k^*=3m$ (Profile I) and the optimal flag has
$k^*\approx4m$. The regimes now classify as:

1. **$k^*\ge4m$ / isotropic threshold triple:** no rigidity.
   Short $4m$ isotropic triples exist (§2). Must use
   low–low–high entries: weights on the complement are forced
   above $-(w_u+w_v)$ for every low–low–high support entry, and
   zero-sum then needs the low weights graded, not flat.
2. **Two-step / Profile I type ($k^*\approx3m$, flat low
   weights):** equivalent to $(\ast)$ at $3m$; coordinate-impossible
   by margin $m$, arbitrary case = Conjecture B-pair.
3. **Multi-step intermediate ($2m<k^*<4m$, graded weights):**
   neither isotropy nor $(\ast)$ alone applies; this is where a
   short flag would have to live if B-pair holds. Previous
   direct basis+weights optimization ($K\le4$, margin $0$,
   `lemma-b-computational.md`) and block-mixing search
   (10,047 trials, margin $0$) cover this regime negatively but
   not exhaustively.

Precise missing lemmas, in order of leverage:

- **(B-pair)** Prove $(\ast)\Rightarrow\sum\dim\le n$ (or balanced
  $\le2m+O(1)$) for arbitrary subspaces. Coordinate proof via
  triangle packing suggests a matching/Farkas argument; the
  arbitrary case needs the gadget equations, since cancellations
  are exactly what block mixing buys in §2 — but there the
  defect was $4\times4\times4$ and Block-2 had room; $(\ast)$
  imposes $\Theta(m^3)$ equations with no such slack.
- **(B-ext)** Extension matching: for any basis whose low step
  (dim $\ge3m$) is short and isotropic, the low–low–high support
  admits a fractional matching forcing margin $\le0$, unless the
  low step is close to the optimal $F_1$ (which is tall). The
  broken-link completion (§3) is the test case: margin $0$,
  $533$ low–low–high entries at $m=12$; extract its Farkas
  matching pattern.
- **(B-rat)** Explicit rational $\beta$ for $3\le m\le11$
  (finite check / smaller period design), closing §2 for all $m$.

## 6. Proved / computational / open

**Proved here.** Broken-link reduction to the $64$-equation
$\mathrm{BBB}$ system; explicit rational short $4m$ isotropic
triple for $m\ge12$ with $H=O(m)$ (§2, exact-verified
$m=12,\dots,20$); exact rational $3m+1$ isotropic triple all $m$
(script-verified $m=3,\dots,8$); Profile I $\Leftrightarrow$
$(\ast)$ at $3m$ and two-step mass bound $d_A+d_B+d_C>n$
necessary (§4).

**Computationally verified.** Coordinate pairwise ILP: max total
$n$, max balanced $2m$, $m=3,\dots,6$; triangle packing $=n$,
$m=3,4,5$. Broken-link $\beta$ Gauss–Newton residual
$\le4.2\times10^{-13}$, $m=3,\dots,16$, $\max|\beta|\le5.93$.
Pairwise arbitrary search: residual $0$ at $2m$, $\ge2.95$ at
$2m+1$, $\ge6.05$ at $3m$ ($m=3,4$, 4 seeds, chart $[-4,4]$).
Extension LP margin $0$ for broken-link completions
($m=4,5,6$ numerical support; $m=12$ exact support $801$).

**Open.** Lemma B itself; Conjecture B-pair; extension lemma
B-ext; rational $\beta$ for $3\le m\le11$; general triangle
packing of the pair graph; slice-rank defect $\rho(U)\ge\dim U$
(unchanged, `lemma-b-slice-rank.md`).

**Recommendation.** Stop attacking lowest-step rigidity — it is
false. Attack B-pair (kill two-step/Profile I for arbitrary
flags) and B-ext (Farkas pattern of the broken-link completion)
in parallel; a short flag, if one exists, must be multi-step
with graded weights in regime 3, and the broken-link low step
plus graded complement weights is the most promising ansatz to
test next.
