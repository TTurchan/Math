#!/usr/bin/env python3
"""Lemma B balanced 3m-4m checks, 2026-12-21. Nothing public.

Sections:
  exact-short   exact rational isotropic triple dim 3m+1 (aux+eta_odd+b_{m+1})
  coord         ILP: coordinate pairwise-bilinear triples (max total / max min),
                triangle packing in the pair graph
  broken-link   bounded paired values (one broken squaring link) + Block-2
                mixing beta on slots 0..3: Gauss-Newton for
                BBB(beta,beta,beta) = -squaring defect, m=3..16;
                full isotropic residual verified on the dense tensor
  pair          Gauss-Newton search for pairwise-bilinear triples
                T(U,V,all)=T(V,W,all)=T(W,U,all)=0 at dims 2m,2m+1,3m
  extension     complete a broken-link low step to a basis; LP margin

Numerical sections are evidence, not proof; exact sections say so.
"""
import itertools
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

from audit_t_coupled import generate_entries, paired_values, transform_entries


def dense(m):
    n = 7 * m + 4
    T = np.zeros((n, n, n))
    for i, j, k, c, _b in generate_entries(m):
        T[i, j, k] += c
    return T


def bounded_vals(m):
    """v_{2t}=2 (t=0), 2^{2^{t-m+1}} (t>=1); v_{2t+1}=1/v_{2t}.
    All |v| in [1/2,2]; reciprocal holds; squaring v_{t+1}=v_t^2 holds
    for t>=1 and fails only at t=0 (the broken link); pins v0=2, v1=1/2."""
    vals = []
    for t in range(m):
        v = 2.0 if t == 0 else 2.0 ** (2.0 ** (t - m + 1))
        vals += [v, 1.0 / v]
    return vals


# ---------------------------------------------------------------- exact-short
def exact_short():
    print("== exact-short: U=aux + eta_odd + span{b_{m+1}}, dim 3m+1, rational")
    for m in range(3, 9):
        n = 7 * m + 4
        vals = paired_values(m)
        cols = []
        for t in range(m):
            s = 2 * t + 1
            cols.append({2 * m + s: Fraction(1), s: -Fraction(vals[s])})
        for j in range(2 * m):
            cols.append({4 * m + j: Fraction(1)})
        cols.append({6 * m + m + 1: Fraction(1)})
        sup = transform_entries(generate_entries(m), [cols] * 3)
        ident = [{i: Fraction(1)} for i in range(n)]
        pair = transform_entries(generate_entries(m), [cols, cols, ident])
        print(f" m={m} dim={len(cols)} iso_support={len(sup)} "
              f"pair_support={len(pair)} max|entry|=1")
        assert len(sup) == 0


# ---------------------------------------------------------------- coord ILP
def pair_edges(m):
    n = 7 * m + 4
    s = set()
    for i, j, k, _c, _b in generate_entries(m):
        s.add((i, n + j)); s.add((n + j, 2 * n + k)); s.add((2 * n + k, i))
    return n, sorted(s)


def coord():
    print("== coord: coordinate pairwise-bilinear triples (ILP, HiGHS exact)")
    for m in range(3, 7):
        n, edges = pair_edges(m)
        A = lil_matrix((len(edges), 3 * n))
        for r, (a, b) in enumerate(edges):
            A[r, a] = 1; A[r, b] = 1
        res = milp(c=-np.ones(3 * n), integrality=np.ones(3 * n),
                   bounds=Bounds(0, 1),
                   constraints=[LinearConstraint(A.tocsr(), -np.inf,
                                                 np.ones(len(edges)))])
        dims = [int(round(res.x[t * n:(t + 1) * n].sum())) for t in range(3)]
        # max min dim
        A2 = lil_matrix((len(edges) + 3, 3 * n + 1))
        ub = np.ones(len(edges) + 3); lb = np.full(len(edges) + 3, -np.inf)
        for r, (a, b) in enumerate(edges):
            A2[r, a] = 1; A2[r, b] = 1
        for t in range(3):
            r = len(edges) + t
            A2[r, t * n:(t + 1) * n] = -1; A2[r, -1] = 1; ub[r] = 0
        c = np.zeros(3 * n + 1); c[-1] = -1
        res2 = milp(c=c, integrality=np.ones(3 * n + 1),
                    bounds=Bounds(0, np.concatenate([np.ones(3 * n), [n]])),
                    constraints=[LinearConstraint(A2.tocsr(), lb, ub)])
        print(f" m={m} n={n} max_total={-res.fun:.0f} dims={dims} "
              f"max_min_dim={res2.x[-1]:.0f} (2m={2*m}, 3m={3*m})")
    print("== coord: triangle packing in pair graph (bound max_total<=n)")
    for m in range(3, 6):
        n = 7 * m + 4
        E = generate_entries(m)
        AB = {(i, j) for i, j, k, c, b in E}
        BC = {(j, k) for i, j, k, c, b in E}
        CA = {(k, i) for i, j, k, c, b in E}
        tris = [(i, j, k) for i in range(n) for j in range(n) if (i, j) in AB
                for k in range(n) if (j, k) in BC and (k, i) in CA]
        A = lil_matrix((3 * n, len(tris)))
        for t, (i, j, k) in enumerate(tris):
            A[i, t] = 1; A[n + j, t] = 1; A[2 * n + k, t] = 1
        res = milp(c=-np.ones(len(tris)), integrality=np.ones(len(tris)),
                   bounds=Bounds(0, 1),
                   constraints=[LinearConstraint(A.tocsr(), -np.inf,
                                                 np.ones(3 * n))])
        print(f" m={m} triangles={len(tris)} packing={-res.fun:.0f} n={n}")


# ---------------------------------------------------------------- broken link
def bbb_tensor(m):
    B = np.zeros((m + 4,) * 3)
    e = [(0, 0, 0)]
    for t in range(1, m + 1):
        e.extend([(t, 0, t), (t, t, 0), (t + 1, t, t)])
    e.extend([(0, m + 1, m + 1), (m + 2, m + 2, m + 2), (m + 3, m + 3, m + 3),
              (m + 2, m + 3, m + 1), (m + 3, m + 1, m + 2)])
    for i, j, k in e:
        B[i, j, k] += 1
    return B


def solve_beta(m, seed=0, iters=80):
    """beta[r][s] in C^{m+4}, r=mode, s=slot 0..3 (0 for s>=4).
    Equations BBB(beta_a,beta_b,beta_c) = -defect_{abc} on slots 0..3,
    defect nonzero only on perms of (0,0,2) and (1,1,3)."""
    vals = bounded_vals(m)
    B = bbb_tensor(m)
    nb = m + 4
    target = np.zeros((4, 4, 4))
    for p in set(itertools.permutations((0, 0, 2))):
        target[p] = -(vals[0] ** 2 - vals[2])
    for p in set(itertools.permutations((1, 1, 3))):
        target[p] = -(vals[1] ** 2 - vals[3])
    rng = np.random.default_rng(seed)
    x = rng.normal(0, 1, 12 * nb)
    lam = 1e-3

    def rj(x):
        beta = x.reshape(3, 4, nb)
        R = np.einsum('ijk,ai,bj,ck->abc', B, beta[0], beta[1], beta[2],
                      optimize=True) - target
        G0 = np.einsum('ijk,bj,ck->bci', B, beta[1], beta[2], optimize=True)
        G1 = np.einsum('ijk,ai,ck->acj', B, beta[0], beta[2], optimize=True)
        G2 = np.einsum('ijk,ai,bj->abk', B, beta[0], beta[1], optimize=True)
        J = np.zeros((4, 4, 4, 3, 4, nb))
        for a in range(4):
            J[a, :, :, 0, a, :] = G0
        for b in range(4):
            J[:, b, :, 1, b, :] = G1
        for c in range(4):
            J[:, :, c, 2, c, :] = G2
        return R.ravel(), J.reshape(64, -1)

    r, J = rj(x)
    cost = r @ r
    for _ in range(iters):
        A = J.T @ J
        g = J.T @ r
        dx = np.linalg.solve(A + lam * np.diag(np.diag(A) + 1e-12), -g)
        xn = x + dx
        rn, Jn = rj(xn)
        cn = rn @ rn
        if cn < cost:
            x, r, J, cost = xn, rn, Jn, cn
            lam = max(lam * 0.3, 1e-13)
        else:
            lam *= 10
            if lam > 1e13:
                break
        if cost < 1e-28:
            break
    return np.sqrt(cost), np.max(np.abs(x)), np.linalg.matrix_rank(J, tol=1e-8), x


def broken_link_us(m, x):
    """Low steps U_r dim 4m: eta_s + beta_{r,s} (s<4), eta_s (s>=4), aux."""
    n = 7 * m + 4
    vals = bounded_vals(m)
    beta = x.reshape(3, 4, m + 4)
    Us = []
    for r in range(3):
        U = np.zeros((n, 4 * m))
        for s in range(2 * m):
            U[2 * m + s, s] = 1.0        # tail
            U[s, s] = -vals[s]           # head
            if s < 4:
                U[6 * m:, s] = beta[r, s]
        for j in range(2 * m):
            U[4 * m + j, 2 * m + j] = 1.0
        Us.append(U)
    return Us


def broken_link():
    print("== broken-link: bounded vals, beta on slots 0..3, dim 4m isotropic")
    out = {}
    for m in range(3, 17):
        best = None
        for seed in range(10):
            res, mx, rank, x = solve_beta(m, seed=seed)
            if best is None or res < best[0]:
                best = (res, mx, rank, x, seed)
            if res < 1e-12:
                break
        res, mx, rank, x, seed = best
        Us = broken_link_us(m, x)
        R = np.einsum('ijk,ia,jb,kc->abc', dense(m), *Us, optimize=True)
        print(f" m={m} beta_resid={res:.3e} full_iso_resid={np.linalg.norm(R):.3e} "
              f"max|beta|={mx:.3f} jac_rank={rank}/64 vars={12*(m+4)} seed={seed}")
        out[m] = x
    return out



def rational_broken_link(m):
    """Exact rational isotropic triple, dim 4m, for m>=12.
    vals: v0=2, v1=1/2, v_s=1 (s>=2). beta0[a,i]=1_{a=i mod 4} (i>=1),
    beta1[b,i]=1_{b=(i mod 16)//4} (i>=1), beta2 from target matrix units:
    BBB column k (1<=k<=m) contracted with beta0,beta1 is E_{a,b},
    a=(k+1) mod 4, b=(k mod 16)//4; gamma_c[k]=target[a,b,c]."""
    assert m >= 12
    vals = [Fraction(2), Fraction(1, 2)]
    for _t in range(1, m):
        vals += [Fraction(1), Fraction(1)]
    beta = [[dict() for _ in range(4)] for _ in range(3)]
    for a in range(4):
        for i in range(1, m + 4):
            if a == i % 4:
                beta[0][a][i] = Fraction(1)
    for b in range(4):
        for i in range(1, m + 4):
            if b == (i % 16) // 4:
                beta[1][b][i] = Fraction(1)
    target = {}
    for pp in set(itertools.permutations((0, 0, 2))):
        target[pp] = Fraction(-3)
    for pp in set(itertools.permutations((1, 1, 3))):
        target[pp] = Fraction(3, 4)
    for k in range(1, 17):
        a = (k % 16 + 1) % 4
        b = (k % 16) // 4
        for c in range(4):
            v = target.get((a, b, c), Fraction(0))
            if v:
                beta[2][c][k] = v
    Us = []
    for r in range(3):
        cols = []
        for s_ in range(2 * m):
            col = {2 * m + s_: Fraction(1), s_: -vals[s_]}
            if s_ < 4:
                for i, v in beta[r][s_].items():
                    col[6 * m + i] = v
            cols.append(col)
        for j in range(2 * m):
            cols.append({4 * m + j: Fraction(1)})
        Us.append(cols)
    return Us


def rational_section():
    print("== rational broken-link: exact isotropic dim 4m, m>=12")
    for m in range(12, 21):
        Us = rational_broken_link(m)
        sup = transform_entries(generate_entries(m), Us)
        print(f" m={m} dim={4*m} iso_support={len(sup)}")
        assert len(sup) == 0

# ---------------------------------------------------------------- pair search
def pair_search(m, d, pivots, seed, K=4.0, maxiter=400):
    """L-BFGS-B on ||T(U,V,all)||^2+||T(V,W,all)||^2+||T(W,U,all)||^2,
    graph chart over pivots (per mode), entries in [-K,K]."""
    from scipy.optimize import minimize
    n = 7 * m + 4
    T = dense(m)
    frees = [[i for i in range(n) if i not in piv] for piv in pivots]
    sizes = [len(frees[t]) * d for t in range(3)]

    def unpack(x):
        Us = []
        pos = 0
        for t in range(3):
            U = np.zeros((n, d))
            U[pivots[t], :] = np.eye(d)
            U[frees[t], :] = x[pos:pos + sizes[t]].reshape(-1, d)
            pos += sizes[t]
            Us.append(U)
        return Us

    def fg(x):
        U, V, W = unpack(x)
        R1 = np.einsum('ijk,ia,jb->abk', T, U, V, optimize=True)
        R2 = np.einsum('ijk,jb,kc->bci', T, V, W, optimize=True)
        R3 = np.einsum('ijk,kc,ia->caj', T, W, U, optimize=True)
        F = np.sum(R1**2) + np.sum(R2**2) + np.sum(R3**2)
        gU = (2 * np.einsum('abk,ijk,jb->ia', R1, T, V, optimize=True)
              + 2 * np.einsum('caj,ijk,kc->ia', R3, T, W, optimize=True))
        gV = (2 * np.einsum('abk,ijk,ia->jb', R1, T, U, optimize=True)
              + 2 * np.einsum('bci,ijk,kc->jb', R2, T, W, optimize=True))
        gW = (2 * np.einsum('bci,ijk,jb->kc', R2, T, V, optimize=True)
              + 2 * np.einsum('caj,ijk,ia->kc', R3, T, U, optimize=True))
        g = np.concatenate([gg[frees[t]].ravel()
                            for t, gg in enumerate((gU, gV, gW))])
        return F, g

    rng = np.random.default_rng(seed)
    x0 = np.clip(rng.normal(0, 1, sum(sizes)), -K, K)
    res = minimize(fg, x0, jac=True, method='L-BFGS-B',
                   bounds=[(-K, K)] * len(x0),
                   options=dict(maxiter=maxiter, ftol=1e-18, gtol=1e-12))
    return np.sqrt(res.fun), np.max(np.abs(res.x))


# coordinate pairwise triples of dim 2m (ILP optima, coord section)
COORD_PAIR = {
    3: [[0, 1, 5, 8, 10, 14], [3, 5, 6, 7, 10, 24], [5, 18, 19, 20, 21, 23]],
    4: [[20, 22, 24, 25, 26, 27, 28, 29], [3, 5, 10, 11, 17, 18, 19, 31],
        [6, 12, 14, 16, 17, 22, 23, 30]],
}


def pair():
    print("== pair: pairwise-bilinear search (L-BFGS-B, chart [-4,4])")
    for m in [3, 4]:
        n = 7 * m + 4
        for d in [2 * m, 2 * m + 1, 3 * m]:
            pivots = []
            for t in range(3):
                base = list(COORD_PAIR[m][t])
                extra = [i for i in range(n) if i not in base]
                pivots.append((base + extra)[:d])
            best = None
            for seed in range(4):
                res, mx = pair_search(m, d, pivots, seed)
                if best is None or res < best[0]:
                    best = (res, mx, seed)
            print(f" m={m} d={d} (2m={2*m},3m={3*m}) best_resid={best[0]:.4f} "
                  f"max={best[1]:.3f} seed={best[2]}")


# ---------------------------------------------------------------- extension
def lp_margin(support, n):
    support = list(support)
    c = np.zeros(3 * n + 1); c[-1] = -1.0
    Aub = np.zeros((len(support), 3 * n + 1))
    for idx, (a, b, cc) in enumerate(support):
        Aub[idx, a] = -1; Aub[idx, n + b] = -1; Aub[idx, 2 * n + cc] = -1
        Aub[idx, -1] = 1
    Aeq = np.zeros((3, 3 * n + 1))
    for r in range(3):
        Aeq[r, r * n:(r + 1) * n] = 1
    res = linprog(c, A_ub=Aub, b_ub=np.zeros(len(support)), A_eq=Aeq,
                  b_eq=np.zeros(3), bounds=[(-1, 1)] * (3 * n) + [(None, None)],
                  method='highs')
    return float(res.x[-1])


def extension(beta_by_m):
    print("== extension: broken-link low step completed by alpha+B, LP margin")
    for m in [4, 5, 6]:
        if m not in beta_by_m:
            continue
        n = 7 * m + 4
        Us = broken_link_us(m, beta_by_m[m])
        Bs = []
        for r in range(3):
            B = np.zeros((n, n))
            B[:, :4 * m] = Us[r]
            # complement: alpha_s = e_{head,s}, then B coords
            col = 4 * m
            for s in range(2 * m):
                B[s, col] = 1.0; col += 1
            for i in range(m + 4):
                B[6 * m + i, col] = 1.0; col += 1
            Bs.append(B)
        Tb = np.einsum('ijk,ia,jb,kc->abc', dense(m), *Bs, optimize=True)
        for thr in [1e-6, 1e-8]:
            sup = [tuple(idx) for idx in np.argwhere(np.abs(Tb) > thr)]
            low = 4 * m
            llh = sum(1 for a, b, c in sup
                      if sum([a < low, b < low, c < low]) == 2)
            print(f" m={m} thr={thr:g} support={len(sup)} low-low-high={llh} "
                  f"lp_margin={lp_margin(sup, n):.3e}")


    print("== extension: rational broken-link m=12, exact support, LP margin")
    m = 12
    n = 7 * m + 4
    Us = rational_broken_link(m)
    cols_modes = []
    for r in range(3):
        cols = list(Us[r])
        for s_ in range(2 * m):
            cols.append({s_: Fraction(1)})
        for i in range(m + 4):
            cols.append({6 * m + i: Fraction(1)})
        cols_modes.append(cols)
    sup = list(transform_entries(generate_entries(m), cols_modes).keys())
    low = 4 * m
    llh = sum(1 for a, b, c in sup if sum([a < low, b < low, c < low]) == 2)
    print(f" m={m} exact_support={len(sup)} low-low-high={llh} "
          f"lp_margin={lp_margin(sup, n):.3e}")


if __name__ == '__main__':
    sections = sys.argv[1:] or ['exact-short', 'coord', 'broken-link',
                                'rational', 'pair', 'extension']
    beta_by_m = {}
    if 'exact-short' in sections:
        exact_short()
    if 'coord' in sections:
        coord()
    if 'broken-link' in sections or 'extension' in sections:
        beta_by_m = broken_link()
    if 'rational' in sections:
        rational_section()
    if 'pair' in sections:
        pair()
    if 'extension' in sections:
        extension(beta_by_m)
