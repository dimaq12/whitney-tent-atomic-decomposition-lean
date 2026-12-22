"""Floating-point tests for the paper on atomic decompositions of Whitney-averaged tent spaces.

Dimension n = 1, homogeneity m = 1, functions supported over the interval [0, 1).  The dyadic cube (j, z)
is [z 2^-j, (z+1) 2^-j), and U[j][z] is its weighted coefficient.  The tests are

  chain       the vertical functional of a stopping class is bounded by 2^(k+1) at every point,
              for the plain dyadic functional and for the dilated one;
  packing     sum of the p-th powers of the coefficients against the p-th power of the quasi-norm;
  aperture    the ratio of the dilated and the plain functional in L^p, for p <= q, stays bounded
              when the depth of the tree grows;
  continuous  the ratio of the continuous quasi-norm and the dyadic one, for random step functions;
  layers      N layers over one interval: the quasi-norm grows like N^(1/q);
  pieces      N pieces of one Whitney box: the quasi-norm grows like N^(1/r);
  slicing     the stopping classes distribute all boxes exactly once.

Every test can fail; the script then ends with a nonzero exit code.  It is not part of any proof.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

RNG = np.random.default_rng(20261222)
INF = math.inf
OUT = Path(__file__).resolve().parent / "whitney_tent_atomic_decomposition_verification.json"


def lq(a, q, axis=0):
    return a.max(axis=axis) if q == INF else (a ** q).sum(axis=axis) ** (1 / q)


def functional(U, q, K, depth, pad):
    """Values on the cells of side 2^-depth of [-pad, 1+pad) of (sum_Q (U_Q 1_{K-near Q})^q)^(1/q).
    K = None is the plain functional.  Cells are tested at their midpoints."""
    x = (np.arange((1 + 2 * pad) * 2 ** depth) + 0.5) / 2 ** depth - pad
    rows = []
    for j, row in enumerate(U):
        s = 2.0 ** -j
        for z, u in enumerate(row):
            if u:
                ind = (x >= z * s) & (x < (z + 1) * s) if K is None else abs(x - z * s) <= K * s
                rows.append(u * ind)
    return lq(np.array(rows), q) if rows else np.zeros_like(x)


def random_tree(depth, kind):
    U = []
    for j in range(depth + 1):
        if kind == "sparse":
            row = np.where(RNG.random(2 ** j) < 0.3, np.exp(2 * RNG.normal(size=2 ** j)), 0)
        elif kind == "heavy":
            row = RNG.pareto(1.0, 2 ** j)
        else:
            row = np.zeros(2 ** j)
            row[: max(1, 2 ** j // 4)] = 2.0 ** (j * RNG.random())
        U.append(row)
    if not any(r.any() for r in U):
        U[0][0] = 1.0
    return U


def classes(U, V, depth, pad):
    """The stopping classes of the level sets {V > 2^k}; cubes outside [0,1) enlarge the maximal cubes."""
    low, assign = {}, {}
    n = (1 + 2 * pad) * 2 ** depth

    def minimum(j, z):
        if (j, z) not in low:
            a = int(round((z * 2.0 ** -j + pad) * 2 ** depth))
            b = int(round(((z + 1) * 2.0 ** -j + pad) * 2 ** depth))
            low[j, z] = V[a:b].min() if a >= 0 and b <= n else 0.0
        return low[j, z]

    for j, row in enumerate(U):
        for z, u in enumerate(row):
            if u:
                k = math.ceil(math.log2(minimum(j, z))) - 1       # largest k with min V > 2^k
                while not minimum(j, z) > 2.0 ** k:
                    k -= 1
                while minimum(j, z) > 2.0 ** (k + 1):
                    k += 1
                J, i, y = (j, z), j, z
                while i > -8:
                    i, y = i - 1, y // 2
                    if minimum(i, y) > 2.0 ** k:
                        J = (i, y)
                assign[j, z] = (k, J)
    return assign


def restrict(U, assign, key):
    return [np.array([u if assign.get((j, z)) == key else 0.0 for z, u in enumerate(row)]) for j, row in enumerate(U)]


def test_stopping(res):
    depth, worst, pack, count = 6, {"plain": 0.0, "dilated": 0.0}, {}, 0
    for kind in ("sparse", "heavy", "corner"):
        for q in (0.5, 1.0, 2.0, INF):
            for _ in range(4):
                U = random_tree(depth, kind)
                for name, K, big, pad in (("plain", None, None, 0), ("dilated", 5, 11, 12)):
                    V = functional(U, q, big, depth, pad)
                    assign = classes(U, V, depth, pad)
                    assert len(assign) == sum(int((r > 0).sum()) for r in U)
                    count += len(assign)
                    keys = set(assign.values())
                    for key in list(keys)[:12]:
                        A = functional(restrict(U, assign, key), q, K, depth, pad)
                        worst[name] = max(worst[name], float(A.max() / 2.0 ** (key[0] + 1)))
                    for p in (0.3, 0.7, 1.0):
                        lhs = sum(2.0 ** ((k + 1) * p) * 2.0 ** -J[0] for k, J in keys)
                        rhs = float((V ** p).mean() * (1 + 2 * pad))
                        bound = 2 ** p / (1 - 2 ** -p)
                        pack[name] = max(pack.get(name, 0.0), lhs / rhs / bound)
    res["chain"] = {"largest ratio to 2^(k+1)": worst, "ok": max(worst.values()) <= 1 + 1e-9}
    res["packing"] = {"largest ratio to the bound": pack, "ok": max(pack.values()) <= 1 + 1e-9}
    res["slicing"] = {"boxes assigned": count, "ok": count > 0}


def test_aperture(res):
    table, ok = {}, True
    for p, q in ((0.5, 0.5), (0.5, 1.0), (1.0, 2.0), (0.7, INF)):
        row = []
        for depth in (3, 5, 7):
            best = 0.0
            for kind in ("sparse", "heavy", "corner"):
                for _ in range(6):
                    U = random_tree(depth, kind)
                    big = (functional(U, q, 2, depth, 3) ** p).mean() * 7
                    small = (functional(U, q, None, depth, 0) ** p).mean()
                    best = max(best, float((big / small) ** (1 / p)))
            row.append(best)
        table[f"p={p}, q={q}"] = row
        ok &= max(row) < 4 * min(row)
    res["aperture"] = {"largest ratios for depth 3, 5, 7": table, "ok": ok}


def continuous_norm(values, depth, p, q, r, beta, sub=8):
    """Quasi-norm of T^{p,q,r}_beta for a function which is constant on cells: in the layer
    (2^-(j+1), 2^-j] there are `sub` time cells and 2^depth space cells on [0,1); values[j][i, l]."""
    nx = 2 ** depth
    pad = nx * 2
    xs = np.arange(-pad, nx + pad, max(1, nx // 32))
    layers = len(values)
    times, widths, data = [], [], []
    for j in range(layers):
        for i in range(sub):
            w = 2.0 ** -(j + 1) / sub
            times.append(2.0 ** -(j + 1) + (i + 0.5) * w)
            widths.append(w)
            data.append(np.concatenate([np.zeros(2 * pad), values[j][i], np.zeros(2 * pad)]))
    times, widths, data = np.array(times), np.array(widths), np.array(data)
    powers = data if r == INF else np.concatenate(
        [np.zeros((len(times), 1)), np.cumsum(data ** r, axis=1)], axis=1) / nx
    total = np.zeros(len(xs))
    ts = [(2.0 ** -(j + 1) * (1 + (i + 0.5) / sub), 2.0 ** -(j + 1) / sub) for j in range(-1, layers) for i in range(sub)]
    for t, dt in ts:
        sel = (times > t / 2) & (times < t)
        if not sel.any():
            continue
        h = max(1, int(round(t * nx)))
        c = xs + 2 * pad
        lo, hi = np.clip(c - h, 0, data.shape[1]), np.clip(c + h, 0, data.shape[1])
        if r == INF:
            W = np.array([data[sel, a:b].max() if b > a else 0.0 for a, b in zip(lo, hi)])
        else:
            mass = ((powers[sel][:, hi] - powers[sel][:, lo]) * widths[sel, None]).sum(axis=0)
            W = (mass / (t / 2 * 2 * h / nx)) ** (1 / r)
        g = t ** -beta * W
        total = np.maximum(total, g) if q == INF else total + g ** q * dt
    L = total if q == INF else total ** (1 / q)
    return float(((L ** p).sum() * (xs[1] - xs[0]) / nx) ** (1 / p))


def dyadic_norm(values, depth, p, q, r, beta):
    nx, rows = 2 ** depth, []
    for j, v in enumerate(values):
        blocks = v.reshape(v.shape[0], 2 ** j, -1)
        a = blocks.max(axis=(0, 2)) if r == INF else (blocks ** r).mean(axis=(0, 2)) ** (1 / r)
        a = a * (2.0 ** -j) ** ((0 if q == INF else 1 / q) - beta)
        rows.append(np.repeat(a, nx // 2 ** j))
    return float((lq(np.array(rows), q) ** p).mean() ** (1 / p))


CASES = ((0.5, 1.0, 2.0, 0.0), (0.5, 2.0, 0.5, 0.25), (0.8, 1.0, INF, -0.2), (1.0, 2.0, 1.0, 0.25),
         (1.0, INF, 2.0, 0.0), (0.8, 0.8, 0.4, -0.2), (0.5, 1.0, 0.5, 0.25))


def test_continuous(res):
    table, ok, depth = {}, True, 7
    for p, q, r, beta in CASES:
        ratios = []
        for layers in (2, 4, 6):
            for spread in (0.5, 2.0):
                for _ in range(3):
                    vals = [np.exp(spread * RNG.normal(size=(8, 2 ** depth))) *
                            (RNG.random((8, 2 ** depth)) < 0.5) for _ in range(layers)]
                    ratios.append(continuous_norm(vals, depth, p, q, r, beta) / dyadic_norm(vals, depth, p, q, r, beta))
        table[f"p={p}, q={q}, r={r}, beta={beta}"] = [min(ratios), max(ratios)]
        ok &= max(ratios) < 60 and min(ratios) > 1 / 60
    res["continuous"] = {"smallest and largest ratio": table, "ok": ok}


def slope(ns, vals):
    return float(np.polyfit(np.log(ns), np.log(vals), 1)[0])


def test_necessity(res):
    depth, beta, layers, pieces, ok1, ok2 = 7, 0.25, {}, {}, True, True
    for p, q, r in ((1.0, 0.5, 1.0), (0.8, 0.4, INF), (1.0, 2.0, 1.0)):
        ns = [2, 3, 4, 5, 6]
        def fn(js, total):
            return [np.full((8, 2 ** depth), (2.0 ** -j) ** (beta - 1 / q) if j in js else 0.0) for j in range(total)]
        singles = [continuous_norm(fn({j}, 6), depth, p, q, r, beta) for j in range(6)]
        s = slope(ns, [dyadic_norm(fn(set(range(N)), N), depth, p, q, r, beta) for N in ns])
        c = [continuous_norm(fn(set(range(N)), N), depth, p, q, r, beta) / N ** (1 / q) for N in ns]
        layers[f"p={p}, q={q}, r={r}"] = {"slope": s, "1/q": 1 / q, "single layers": singles,
                                          "continuous quasi-norm / N^(1/q)": c}
        ok1 &= abs(s - 1 / q) < 1e-6 and max(singles) < 40 and max(c) < 8 * min(c)
    for p, q, r in ((1.0, 1.0, 0.5), (0.8, 2.0, 0.4)):
        ns, vals, singles = [1, 2, 4, 8], [], []
        for N in ns:
            each = []
            for i in range(N):
                v = np.zeros((8, 2 ** depth))
                v[i * 8 // N:(i + 1) * 8 // N] = N ** (1 / r)
                each.append(v)
            singles.append(max(dyadic_norm([v], depth, p, q, r, beta) for v in each))
            vals.append(continuous_norm([sum(each)], depth, p, q, r, beta))
        s = slope(ns, vals)
        pieces[f"p={p}, q={q}, r={r}"] = {"slope": s, "1/r": 1 / r, "single pieces": singles}
        ok2 &= abs(s - 1 / r) < 1e-6 and max(abs(x - 1) for x in singles) < 1e-9
    res["layers"] = {"table": layers, "ok": ok1}
    res["pieces"] = {"table": pieces, "ok": ok2}


def main():
    res = {}
    for test in (test_stopping, test_aperture, test_continuous, test_necessity):
        test(res)
    res["all ok"] = all(v["ok"] for v in res.values())
    text = json.dumps(res, indent=2, default=lambda x: x.item())
    OUT.write_text(text.replace("Infinity", '"inf"') + "\n")
    print({k: (v["ok"] if isinstance(v, dict) else v) for k, v in res.items()})
    sys.exit(0 if res["all ok"] else 1)


if __name__ == "__main__":
    main()
