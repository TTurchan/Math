#!/usr/bin/env python3
"""Independent audit of the T_coupled export.

The entry and graded-edge rules below are implemented from the general_rule
specification in t_coupled_handoff.json.  The audit does not import or execute
the generator supplied with the export.

Checks:
  * generated entries agree exactly with the JSON instances for m = 3, 4, 5;
  * exact rational flag-basis transform, minimum weight, graded support,
    strict linearity, spillover count, and graded coefficient squares;
  * exact rational positive Levi matching for m = 3, 4, 5 (constructed by
    rounding an LP solution and correcting it exactly);
  * LP matching epsilon for m = 2..12;
  * full flattening ranks modulo a prime for m = 3, 4, 5;
  * LP margins for standard / paired-basis bypass families at m = 3, 4, 5.
"""

import json
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
JSON_PATH = HERE / "t_coupled_handoff.json"


def generate_entries(m):
    """Original-basis entries from the general_rule index sets."""
    r = 2 * m
    n1 = 6 * m
    off = n1
    entries = []

    def sl(t, kind):
        return 2 * t + kind

    def tail(t, kind):
        return r + 2 * t + kind

    def aux(j):
        return 2 * r + j

    def add(i, j, k, coeff, block):
        entries.append((i, j, k, coeff, block))

    # Block 1: squaring gadgets.
    for t in range(m - 1):
        for kind in range(2):
            si, so = sl(t, kind), sl(t + 1, kind)
            ti, to = tail(t, kind), tail(t + 1, kind)
            for e in [
                (si, si, to),
                (ti, ti, so),
                (to, si, si),
                (so, ti, ti),
                (si, to, si),
                (ti, so, ti),
            ]:
                add(*e, 1, "block_1")

    # Block 1: reciprocal-product gadgets.
    for t in range(m):
        sx, sy = sl(t, 0), sl(t, 1)
        tx, ty = tail(t, 0), tail(t, 1)
        for o, (s1, s2, t1, t2) in enumerate(
            [(sx, sy, tx, ty), (sy, sx, ty, tx)]
        ):
            a = aux(2 * t + o)
            for e, coeff in [
                ((s1, s2, a), 1),
                ((t1, t2, a), -1),
                ((a, s1, s2), 1),
                ((a, t1, t2), -1),
                ((s2, a, s1), 1),
                ((t2, a, t1), -1),
            ]:
                add(*e, coeff, "block_1")

    # Block 1: top-level equality-copy gadgets.
    for kind in range(2):
        s = sl(m - 1, kind)
        ts = tail(m - 1, kind)
        a = aux(kind)
        for e, coeff in [
            ((s, ts, a), 1),
            ((ts, s, a), -1),
            ((a, s, ts), 1),
            ((a, ts, s), -1),
            ((ts, a, s), 1),
            ((s, a, ts), -1),
        ]:
            add(*e, coeff, "block_1")

    # Internal t=0 pins.
    j_pin0 = [0] + list(range(2, 2 * m - 1))
    j_pin1 = list(range(1, 2 * m - 1))
    for j in j_pin0:
        j1 = (j + 1) % (2 * m)
        a, a1 = aux(j), aux(j1)
        for e, coeff in [
            ((0, a, a1), 1),
            ((r, a, a1), 2),
            ((a1, 0, a), 1),
            ((a1, r, a), 2),
            ((a, a1, 0), 1),
            ((a, a1, r), 2),
        ]:
            add(*e, coeff, "pin")
    for j in j_pin1:
        j2 = (j + 2) % (2 * m)
        a, a2 = aux(j), aux(j2)
        for e, coeff in [
            ((1, a, a2), 2),
            ((r + 1, a, a2), 1),
            ((a2, 1, a), 2),
            ((a2, r + 1, a), 1),
            ((a, a2, 1), 2),
            ((a, a2, r + 1), 1),
        ]:
            add(*e, coeff, "pin")

    # Block 2 doubling chain, with (m+1,m+2,m+3) deleted.
    b2 = [(0, 0, 0)]
    for t in range(1, m + 1):
        b2.extend([(t, 0, t), (t, t, 0), (t + 1, t, t)])
    b2.extend(
        [
            (0, m + 1, m + 1),
            (m + 2, m + 2, m + 2),
            (m + 3, m + 3, m + 3),
            (m + 2, m + 3, m + 1),
            (m + 3, m + 1, m + 2),
        ]
    )
    for i, j, k in b2:
        add(off + i, off + j, off + k, 1, "block_2")

    # Block1--Block2 coupling pins.
    for e, coeff in [
        ((0, off + m + 2, off + m + 3), 1),
        ((r, off + m + 2, off + m + 3), 2),
        ((off + m + 1, 0, off + m + 3), 1),
        ((off + m + 1, r, off + m + 3), 2),
        ((off + m + 1, off + m + 2, 0), 1),
        ((off + m + 1, off + m + 2, r), 2),
    ]:
        add(*e, coeff, "pin")

    return sorted(entries)


def labeled_graded_edges(m):
    """Weight-c graded edges, labelled by gadget type and alpha mode."""
    r = 2 * m
    d = 4 * m
    off = 6 * m
    edges = []

    def sl(t, kind):
        return 2 * t + kind

    def auxu(j):
        return r + j

    def add(e, label):
        orient = next((i for i, x in enumerate(e) if d <= x < 6 * m), -1)
        edges.append((e, label + (orient,)))

    for t in range(m - 1):
        for kind in range(2):
            si, so = sl(t, kind), sl(t + 1, kind)
            for e in [(si, si, d + so), (d + so, si, si), (si, d + so, si)]:
                add(e, ("sqA", t, kind))
            for e in [
                (d + si, si, so),
                (si, d + si, so),
                (so, d + si, si),
                (so, si, d + si),
                (d + si, so, si),
                (si, so, d + si),
            ]:
                add(e, ("sqB", t, kind))

    for t in range(m):
        sx, sy = sl(t, 0), sl(t, 1)
        for o, (s1, s2) in enumerate([(sx, sy), (sy, sx)]):
            j = 2 * t + o
            for e in [
                (d + s1, s2, auxu(j)),
                (auxu(j), d + s1, s2),
                (s2, auxu(j), d + s1),
            ]:
                add(e, ("recA", t, o))
            for e in [
                (s1, d + s2, auxu(j)),
                (auxu(j), s1, d + s2),
                (d + s2, auxu(j), s1),
            ]:
                add(e, ("recB", t, o))

    for kind in range(2):
        s = sl(m - 1, kind)
        j = kind
        for e in [
            (d + s, s, auxu(j)),
            (s, d + s, auxu(j)),
            (auxu(j), d + s, s),
            (auxu(j), s, d + s),
            (s, auxu(j), d + s),
            (d + s, auxu(j), s),
        ]:
            add(e, ("top", kind))

    for j in [0] + list(range(2, 2 * m - 1)):
        j1 = (j + 1) % (2 * m)
        for e in [
            (d, auxu(j), auxu(j1)),
            (auxu(j1), d, auxu(j)),
            (auxu(j), auxu(j1), d),
        ]:
            add(e, ("pin0", j))
    for j in range(1, 2 * m - 1):
        j2 = (j + 2) % (2 * m)
        for e in [
            (d + 1, auxu(j), auxu(j2)),
            (auxu(j2), d + 1, auxu(j)),
            (auxu(j), auxu(j2), d + 1),
        ]:
            add(e, ("pin1", j))

    b2 = [(0, 0, 0)]
    for t in range(1, m + 1):
        b2.extend([(t, 0, t), (t, t, 0), (t + 1, t, t)])
    b2.extend(
        [
            (0, m + 1, m + 1),
            (m + 2, m + 2, m + 2),
            (m + 3, m + 3, m + 3),
            (m + 2, m + 3, m + 1),
            (m + 3, m + 1, m + 2),
        ]
    )
    for idx, (i, j, k) in enumerate(b2):
        add((off + i, off + j, off + k), ("b2", idx))

    for e in [
        (d, off + m + 2, off + m + 3),
        (off + m + 1, d, off + m + 3),
        (off + m + 1, off + m + 2, d),
    ]:
        add(e, ("coup",))

    return edges


def exact_weights(m):
    """Closed-form weights from general_rule, in exact rational arithmetic."""
    P = 1 << m
    n = 7 * m + 4
    d = 4 * m
    r = 2 * m
    c1 = Fraction(1, P * n)
    u = Fraction(2 * (4 * P * m + P + 1), P * (14 * m + 5))
    s_a = Fraction(3 * m) + Fraction(1, P) + 2 * u
    s_b = Fraction(2 * m + 2) - Fraction(1, P) - u
    w_a = -s_a / n
    w_b = -s_b / n

    w1 = [w_a] * d + [w_a + 1] * r
    w2 = [w_b] * d + [w_b + 1] * r
    w3 = [w_b] * d + [w_b + 1] * r

    w1.append(w_a + 1)
    for t in range(1, m + 1):
        w1.append(w_a + 1 - Fraction(1, 1 << (m + 1 - t)))
    w1.extend([w_a, w_a + u, w_a + u])

    w2.append(w_b)
    for t in range(1, m + 1):
        w2.append(w_b + Fraction(1, 1 << (m + 1 - t)))
    w2.extend([w_b, w_b, w_b + 1 - u])

    w3.append(w_b)
    for t in range(1, m + 1):
        w3.append(w_b + Fraction(1, 1 << (m + 1 - t)))
    w3.extend([w_b, w_b + 1 - u, w_b])

    norm1 = sum(x * x for w in (w1, w2, w3) for x in w)
    delta = c1 / norm1
    weights = [[x * delta for x in w] for w in (w1, w2, w3)]
    return weights, delta, c1 * delta, u


def paired_values(m):
    vals = []
    for t in range(m):
        vals.append(Fraction(2 ** (2**t)))
        vals.append(Fraction(1, 2 ** (2**t)))
    return vals


def transform_entries(entries, cols_modes):
    """Evaluate the trilinear form on basis columns, exactly.

    cols_modes[mode][a] is a dict {old_coordinate: coefficient}.
    Returns {(a,b,c): exact coefficient}.
    """
    inv = []
    for cols in cols_modes:
        mp = {}
        for a, col in enumerate(cols):
            for old, coeff in col.items():
                if coeff:
                    mp.setdefault(old, []).append((a, coeff))
        inv.append(mp)
    out = {}
    for i, j, k, coeff, _block in entries:
        for a, ca in inv[0].get(i, []):
            for b, cb in inv[1].get(j, []):
                for c, cc in inv[2].get(k, []):
                    key = (a, b, c)
                    out[key] = out.get(key, Fraction(0)) + coeff * ca * cb * cc
    return {key: val for key, val in out.items() if val}


def flag_columns(m, vals=None):
    r = 2 * m
    n1 = 6 * m
    if vals is None:
        vals = paired_values(m)
    cols = []
    for s in range(r):
        cols.append({r + s: Fraction(1), s: -vals[s]})
    for j in range(r):
        cols.append({2 * r + j: Fraction(1)})
    for s in range(r):
        cols.append({s: Fraction(1)})
    for i in range(m + 4):
        cols.append({n1 + i: Fraction(1)})
    return cols


def lp_margin(support, n):
    """Max margin over zero-sum weights in the box [-1,1]^(3n)."""
    c = np.zeros(3 * n + 1)
    c[-1] = -1.0
    a_ub = np.zeros((len(support), 3 * n + 1))
    for idx, (a, b, cc) in enumerate(support):
        a_ub[idx, a] = -1.0
        a_ub[idx, n + b] = -1.0
        a_ub[idx, 2 * n + cc] = -1.0
        a_ub[idx, -1] = 1.0
    a_eq = np.zeros((3, 3 * n + 1))
    for mode in range(3):
        a_eq[mode, mode * n : (mode + 1) * n] = 1.0
    res = linprog(
        c,
        A_ub=a_ub,
        b_ub=np.zeros(len(support)),
        A_eq=a_eq,
        b_eq=np.zeros(3),
        bounds=[(-1, 1)] * (3 * n) + [(None, None)],
        method="highs",
    )
    assert res.success, res.message
    return float(res.x[-1])


def incidence_matrix(edges, n):
    a = np.zeros((3 * n, len(edges)))
    for col, (x, y, z) in enumerate(edges):
        a[x, col] = 1.0
        a[n + y, col] = 1.0
        a[2 * n + z, col] = 1.0
    return a


def matching_lp(edges, theta, n):
    """Maximize epsilon subject to A p = theta, p >= epsilon."""
    a = incidence_matrix(edges, n)
    e = len(edges)
    obj = np.zeros(e + 1)
    obj[-1] = -1.0
    a_ub = np.zeros((e, e + 1))
    a_ub[:, :e] = -np.eye(e)
    a_ub[:, -1] = 1.0
    res = linprog(
        obj,
        A_ub=a_ub,
        b_ub=np.zeros(e),
        A_eq=np.hstack([a, np.zeros((3 * n, 1))]),
        b_eq=theta,
        bounds=(0, None),
        method="highs",
    )
    assert res.success, res.message
    return res.x[:-1], float(res.x[-1]), a


def solve_square_fraction(matrix, rhs):
    """Exact Gaussian elimination for a square Fraction system."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(matrix)]
    for col in range(n):
        piv = next(i for i in range(col, n) if aug[i][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] != 0:
                factor = aug[i][col]
                aug[i] = [x - factor * y for x, y in zip(aug[i], aug[col])]
    return [aug[i][-1] for i in range(n)]


def exact_positive_matching(edges, weights, n):
    """Return exact p > 0 with A p = theta, or raise AssertionError."""
    theta_exact = [
        Fraction(1, n) + x for mode_weights in weights for x in mode_weights
    ]
    theta = np.array([float(x) for x in theta_exact])
    p_float, eps, a_float = matching_lp(edges, theta, n)
    assert eps > 0

    denom = 100_000_000
    p_round = [Fraction(round(float(x) * denom), denom) for x in p_float]

    # Residual r = theta - A p_round, exactly.
    residual = theta_exact[:]
    for col, (x, y, z) in enumerate(edges):
        residual[x] -= p_round[col]
        residual[n + y] -= p_round[col]
        residual[2 * n + z] -= p_round[col]

    # Select independent columns, then independent rows of that submatrix.
    rank = np.linalg.matrix_rank(a_float)
    _q, _r, piv_cols = qr(a_float, pivoting=True)
    basis_cols = sorted(int(x) for x in piv_cols[:rank])
    a_basis = a_float[:, basis_cols]
    _q2, _r2, piv_rows = qr(a_basis.T, pivoting=True)
    basis_rows = sorted(int(x) for x in piv_rows[:rank])

    # Exact incidence entries for the selected square subsystem.
    def incidence_entry(row, col):
        x, y, z = edges[col]
        return Fraction(1) if row in (x, n + y, 2 * n + z) else Fraction(0)

    square = [
        [incidence_entry(row, col) for col in basis_cols] for row in basis_rows
    ]
    delta_basis = solve_square_fraction(
        square, [residual[row] for row in basis_rows]
    )

    p_exact = p_round[:]
    for col, delta in zip(basis_cols, delta_basis):
        p_exact[col] += delta

    # Verify every marginal exactly.
    marginals = [Fraction(0)] * (3 * n)
    for col, (x, y, z) in enumerate(edges):
        marginals[x] += p_exact[col]
        marginals[n + y] += p_exact[col]
        marginals[2 * n + z] += p_exact[col]
    assert marginals == theta_exact
    assert all(x > 0 for x in p_exact)
    return p_exact, eps


def rank_mod_prime(matrix, prime=1_000_003):
    rows = [[x % prime for x in row] for row in matrix if any(row)]
    if not rows:
        return 0
    ncols = max(len(row) for row in rows)
    rank = 0
    for col in range(ncols):
        piv = next(
            (i for i in range(rank, len(rows)) if rows[i][col] % prime),
            None,
        )
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], -1, prime)
        rows[rank] = [(x * inv) % prime for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [
                    (x - factor * y) % prime
                    for x, y in zip(rows[i], rows[rank])
                ]
        rank += 1
        if rank == len(rows):
            break
    return rank


def flattening_ranks(entries, n):
    ranks = []
    for mode in range(3):
        rows = {}
        for entry in entries:
            idx = entry[:3]
            coeff = entry[3]
            a = idx[mode]
            rest = tuple(idx[t] for t in range(3) if t != mode)
            rows.setdefault(a, {})[rest] = coeff
        cols = sorted({rest for row in rows.values() for rest in row})
        matrix = [
            [rows.get(a, {}).get(col, 0) for col in cols] for a in range(n)
        ]
        ranks.append(rank_mod_prime(matrix))
    return ranks


def audit_instance(m, json_instance=None):
    n = 7 * m + 4
    entries = generate_entries(m)
    assert len(entries) == 51 * m - 12
    assert len({e[:3] for e in entries}) == len(entries)
    assert all(e[3] in (-1, 1, 2) for e in entries)
    counts = Counter(e[4] for e in entries)
    assert counts == {
        "block_1": 24 * m,
        "block_2": 3 * m + 6,
        "pin": 24 * m - 18,
    }

    if json_instance is not None:
        json_entries = sorted(
            (e["i"], e["j"], e["k"], int(e["coeff"]), e["block"])
            for e in json_instance["entries"]
        )
        assert entries == json_entries, f"JSON entries differ at m={m}"

    weights, delta, c_val, _u = exact_weights(m)
    assert all(sum(w) == 0 for w in weights)
    assert all(len(w) == n for w in weights)

    if json_instance is not None:
        json_weights = [
            [Fraction(x) for x in mode]
            for mode in json_instance["claimed_optimal_flag"][
                "weights_exact_rational"
            ]
        ]
        assert weights == json_weights
        assert delta == Fraction(
            json_instance["claimed_optimal_flag"]["exact_delta_rational"]
        )
        assert c_val == Fraction(
            json_instance["claimed_optimal_flag"]["exact_c_rational"]
        )

    cols = flag_columns(m)
    transformed = transform_entries(entries, [cols, cols, cols])
    totals = {
        e: weights[0][e[0]] + weights[1][e[1]] + weights[2][e[2]]
        for e in transformed
    }
    graded = sorted(e for e, total in totals.items() if total == c_val)
    spillover = [e for e, total in totals.items() if total > c_val]
    assert min(totals.values()) == c_val
    assert len(graded) == 45 * m - 9
    assert len(spillover) == 12 * m - 6
    assert len(transformed) == len(graded) + len(spillover)

    labeled = labeled_graded_edges(m)
    assert sorted(e for e, _label in labeled) == graded

    # Strict linearity of the graded support.
    for i, e1 in enumerate(graded):
        for e2 in graded[i + 1 :]:
            shared = sum(e1[t] == e2[t] for t in range(3))
            assert shared <= 1

    # Coefficient squares after the D0 Levi rescaling:
    # eta column scale v_s^-1/2, alpha column scale v_s^+1/2.
    vals = paired_values(m)
    scale_sq = []
    for a in range(n):
        if a < 2 * m:
            scale_sq.append(1 / vals[a])
        elif a < 4 * m:
            scale_sq.append(Fraction(1))
        elif a < 6 * m:
            scale_sq.append(vals[a - 4 * m])
        else:
            scale_sq.append(Fraction(1))
    coeff_sq = Counter(
        transformed[e] ** 2
        * scale_sq[e[0]]
        * scale_sq[e[1]]
        * scale_sq[e[2]]
        for e in graded
    )

    theta = np.array(
        [1.0 / n + float(x) for mode_weights in weights for x in mode_weights]
    )
    _p, eps, _a = matching_lp(graded, theta, n)

    result = {
        "m": m,
        "n": n,
        "entries": len(entries),
        "graded": len(graded),
        "spillover": len(spillover),
        "delta": float(delta),
        "c": float(c_val),
        "matching_eps": eps,
        "coeff_sq": dict(coeff_sq),
    }

    if m in (3, 4, 5):
        p_exact, _eps = exact_positive_matching(graded, weights, n)
        result["exact_matching_pmin"] = float(min(p_exact))
        result["flattening_ranks"] = flattening_ranks(entries, n)
        assert result["flattening_ranks"] == [n, n, n]

    return result


def paired_family_margins(m):
    n = 7 * m + 4
    entries = generate_entries(m)

    def vals(kind):
        out = []
        for t in range(m):
            for track in range(2):
                if kind == "optimal":
                    v = (
                        Fraction(2 ** (2**t))
                        if track == 0
                        else Fraction(1, 2 ** (2**t))
                    )
                elif kind == "zero":
                    v = Fraction(0)
                elif kind == "one":
                    v = Fraction(1)
                elif kind == "t0repeat":
                    v = Fraction(2) if track == 0 else Fraction(1, 2)
                elif kind.startswith("cap"):
                    tt = min(t, int(kind[3:]))
                    v = (
                        Fraction(2 ** (2**tt))
                        if track == 0
                        else Fraction(1, 2 ** (2**tt))
                    )
                elif kind == "geom2":
                    v = Fraction(2**t) if track == 0 else Fraction(1, 2**t)
                elif kind == "geom3":
                    v = Fraction(3**t) if track == 0 else Fraction(1, 3**t)
                else:
                    raise ValueError(kind)
                out.append(v)
        return out

    margins = {}
    for kind in [
        "optimal",
        "zero",
        "one",
        "t0repeat",
        "cap0",
        "cap1",
        "cap2",
        "geom2",
        "geom3",
    ]:
        cols = flag_columns(m, vals(kind))
        support = list(transform_entries(entries, [cols, cols, cols]))
        margins[kind] = (len(support), lp_margin(support, n))

    rng = random.Random(1)
    best_random = -1.0
    for _trial in range(30):
        cols_modes = []
        for _mode in range(3):
            random_vals = [
                Fraction(rng.randint(-3, 3), rng.randint(1, 3))
                for _s in range(2 * m)
            ]
            cols_modes.append(flag_columns(m, random_vals))
        support = list(transform_entries(entries, cols_modes))
        best_random = max(best_random, lp_margin(support, n))
    margins["random_paired_best_of_30"] = (None, best_random)
    return margins


def main():
    data = json.loads(JSON_PATH.read_text())
    by_m = {inst["m"]: inst for inst in data["instances"]}
    assert sorted(by_m) == [3, 4, 5]

    print("Exact transform / matching audit")
    for m in range(2, 13):
        result = audit_instance(m, by_m.get(m))
        extra = ""
        if "exact_matching_pmin" in result:
            extra = (
                f" exact_pmin={result['exact_matching_pmin']:.6g}"
                f" flattening_ranks={result['flattening_ranks']}"
            )
        print(
            f"m={m:2d} n={result['n']:2d} entries={result['entries']:3d} "
            f"|E_gr|={result['graded']:3d} spill={result['spillover']:3d} "
            f"delta={result['delta']:.8g} c={result['c']:.8g} "
            f"matching_eps={result['matching_eps']:.8g} "
            f"coeff_sq={result['coeff_sq']}{extra}"
        )

    print("\nPaired-basis LP margins (support size, margin)")
    for m in (3, 4, 5):
        print(f"m={m}: {paired_family_margins(m)}")

    print("\nALL AUDIT ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
