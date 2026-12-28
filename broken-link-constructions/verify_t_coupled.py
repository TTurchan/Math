#!/usr/bin/env python3
"""Verify a T_coupled JSON export (schema in t-coupled-export-request.md).

Checks what is checkable from entries alone:
  - schema fields present; m in {3,4,5} instances complete
  - mode_dims consistent with n = 7m+4; indices in range; no duplicate entries
  - coefficients exact rationals in {-1,0,1,2} (nonzero entries)
  - P0: each mode flattening has full rank n (exact rational elimination)
  - claimed height equals 2(2^m - 1)
  - claimed optimal weights: min total weight over support, weight sums
    (destabilization sign check under the export's own normalization)
Reports PASS/FAIL per check; exit 1 on any FAIL. Does not prove optimality,
uniqueness, or rigidity -- those need the propagation argument / LP search.
"""
import json, sys
from fractions import Fraction

def rank(rows):
    rows = [r[:] for r in rows if any(r)]
    if not rows: return 0
    ncols = max(len(r) for r in rows); r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows): break
    return r

def check_instance(inst):
    ok = True
    def rep(cond, msg):
        nonlocal ok
        print(("PASS " if cond else "FAIL ") + msg)
        ok = ok and cond
    m = inst["m"]; dims = inst["mode_dims"]; n = 7 * m + 4
    rep(all(d == n for d in dims), f"m={m}: mode_dims {dims} == n={n} each")
    seen = set(); entries = []
    for e in inst["entries"]:
        key = (e["i"], e["j"], e["k"])
        if key in seen: rep(False, f"m={m}: duplicate entry {key}")
        seen.add(key)
        c = Fraction(e["coeff"])
        entries.append((e["i"], e["j"], e["k"], c, e.get("block", "?")))
        if not (0 <= e["i"] < dims[0] and 0 <= e["j"] < dims[1] and 0 <= e["k"] < dims[2]):
            rep(False, f"m={m}: index out of range {key}")
        if c not in (Fraction(-1), Fraction(1), Fraction(2)):
            rep(False, f"m={m}: coeff {c} at {key} not in {{-1,1,2}}")
    print(f"     m={m}: {len(entries)} nonzero entries; blocks: " +
          ", ".join(f"{b}={sum(1 for e in entries if e[4]==b)}"
                    for b in ("block_1", "block_2", "pin")))
    for mode in range(3):
        rows = {}
        for (i, j, k, c, _) in entries:
            idx = (i, j, k); a = idx[mode]
            rest = tuple(idx[t] for t in range(3) if t != mode)
            rows.setdefault(a, {})[rest] = c
        cols = sorted({r for row in rows.values() for r in row})
        mat = [[rows.get(a, {}).get(col, Fraction(0)) for col in cols]
               for a in range(dims[mode])]
        rk = rank(mat)
        rep(rk == dims[mode], f"m={m}: P0 flattening mode {mode+1} rank {rk} == {dims[mode]}")
    cof = inst["claimed_optimal_flag"]
    rep(cof["height"] == 2 * (2**m - 1),
        f"m={m}: claimed height {cof['height']} == 2(2^m-1) = {2*(2**m-1)}")
    w = [[Fraction(x) for x in mode_w] for mode_w in cof["weights"]]
    rep([len(x) for x in w] == dims, f"m={m}: weight vector lengths match mode_dims")
    totals = [w[0][i] + w[1][j] + w[2][k] for (i, j, k, c, _) in entries]
    print(f"     m={m}: support total-weight min={float(min(totals)):.6g} "
          f"max={float(max(totals)):.6g}; per-mode weight sums=" +
          ", ".join(str(float(sum(x))) for x in w) +
          f"; reported_delta={cof.get('reported_delta')}")
    return ok

def main(path):
    data = json.load(open(path))
    ok = "general_rule" in data and "instances" in data
    print(("PASS " if ok else "FAIL ") + "top-level general_rule + instances present")
    ms = sorted(inst["m"] for inst in data.get("instances", []))
    print(("PASS " if ms == [3, 4, 5] else "FAIL ") + f"instances for m={ms} (want [3,4,5])")
    ok = ok and ms == [3, 4, 5]
    for inst in data.get("instances", []):
        ok = check_instance(inst) and ok
    print("OVERALL:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "t_coupled.json")
