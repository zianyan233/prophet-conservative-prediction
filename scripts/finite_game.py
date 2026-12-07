"""All-quality stopping LP. Rebuild certificates with python3 finite_game.py (SciPy)."""
import json
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

CERTIFICATES = Path(__file__).with_name("lp_certificates.json")


def examples():
    for y, h in [(Q(3, 2), Q(9, 4)), (Q(4, 3), Q(2)),
                 (Q(2), Q(20)), (Q(5, 4), Q(3, 2))]:
        for p, e in product([Q(1, 4), Q(1, 2), Q(3, 4)], [1/h, Q(1, 3), Q(1, 8)]):
            yield (f"y={y} h={h} p={p} e={e}",
                   [{1: Q(1)}, {0: 1-p, y: p}, {0: 1-e, h: e}])
    yield "three ternary laws", [
        {0: Q(1, 5), 1: Q(3, 5), Q(4, 3): Q(1, 5)},
        {0: Q(1, 2), Q(3, 2): Q(1, 3), 2: Q(1, 6)},
        {0: Q(3, 4), Q(9, 4): Q(1, 5), 8: Q(1, 20)}]


def game_rows(laws):
    assert all(sum(law.values()) == 1 and min(law.values()) > 0
               and min(law) >= 0 for law in laws)
    paths = [(tuple(x for x, _ in draw), prod(p for _, p in draw))
             for draw in product(*(law.items() for law in laws))]
    peaks = sorted({max(path) for path, _ in paths})
    qualities = sorted({Q(0), Q(1)} | {Q(v, m) for v in peaks for m in peaks if m and v <= m})
    prophet = sum(max(path) * p for path, p in paths)
    assert prophet > 0
    variables, rows, rhs = {}, [], []

    def var(key):
        return variables.setdefault(key, len(variables))

    def add(row, bound):
        rows.append({j: Q(c) for j, c in row.items() if c})
        rhs.append(Q(bound))

    factor = var(('factor',))
    for v in peaks:
        prefixes = set()
        for path, _ in paths:
            m = max(path)
            if m < v:
                continue
            stops = [var(('stop', v, path[:i])) for i in range(1, len(path))]
            if path[:-1] not in prefixes:
                add(dict.fromkeys(stops, 1), 1)
                prefixes.add(path[:-1])
            row = {z: path[-1]-x for z, x in zip(stops, path)}
            row[var(('advice_loss', v, path))] = -1
            add(row, path[-1]-m)
    for a in qualities:
        budget = {factor: prophet * min(1/(2-a), Q(3, 4))}
        for path, p in paths:
            m = max(path)
            z = var(('worst_loss', a, path))
            budget[z] = p
            for v in peaks:
                if a*m <= v <= m:
                    add({var(('advice_loss', v, path)): 1, z: -1}, 0)
        add(budget, prophet)
    return len(variables), rows, rhs


def verify_pair(size, rows, rhs, x, y):
    assert len(x) == size and len(y) == len(rows)
    assert min(x) >= 0 and min(y) >= 0
    prices = [Q(0)] * size
    for row, b, weight in zip(rows, rhs, y):
        assert sum(c*x[j] for j, c in row.items()) <= b
        for j, c in row.items():
            prices[j] += c*weight
    assert all(cost >= int(j == 0) for j, cost in enumerate(prices))
    assert x[0] == sum(b*weight for b, weight in zip(rhs, y))
    return x[0]


def exact_basic_solution(rows, rhs, approx):
    """Exact elimination on the positive support and active equations of a vertex."""
    support = [j for j, value in enumerate(approx) if value > 1e-10]
    basis = {}
    for row, b in zip(rows, rhs):
        if abs(sum(float(c)*approx[j] for j, c in row.items())-float(b)) > 1e-8:
            continue
        r = [row.get(j, Q(0)) for j in support] + [b]
        for pivot in sorted(basis):
            coeff = r[pivot]
            if coeff:
                r = [v-coeff*u for v, u in zip(r, basis[pivot])]
        pivot = next((j for j in range(len(support)) if r[j]), None)
        if pivot is not None:
            basis[pivot] = [v/r[pivot] for v in r]
        if len(basis) == len(support):
            break
    if len(basis) != len(support):
        raise ArithmeticError("solver vertex support did not determine a basis")
    values = [Q(0)] * len(support)
    for j in reversed(sorted(basis)):
        r = basis[j]
        values[j] = r[-1] - sum(r[k]*values[k] for k in range(j+1, len(support)))
    out = [Q(0)] * len(approx)
    for j, value in zip(support, values):
        out[j] = value
    return out


def discover(size, rows, rhs):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    entries = [(i, j, float(c)) for i, row in enumerate(rows) for j, c in row.items()]
    ii, jj, cc = zip(*entries)
    matrix = coo_matrix((cc, (ii, jj)), shape=(len(rows), size)).tocsr()
    res = linprog([-1]+[0]*(size-1), A_ub=matrix, b_ub=list(map(float, rhs)), method='highs')
    if not res.success:
        raise ArithmeticError(res.message)
    neg_dual = -res.ineqlin.marginals
    for limit in (10**4, 10**6, 10**8):
        x = [Q(float(v)).limit_denominator(limit) for v in res.x]
        y = [Q(float(v)).limit_denominator(limit) for v in neg_dual]
        try:
            verify_pair(size, rows, rhs, x, y)
            return x, y
        except AssertionError:
            pass
    transpose = [{} for _ in range(size)]
    for i, row in enumerate(rows):
        for j, c in row.items():
            transpose[j][i] = c
    x = exact_basic_solution(rows, rhs, res.x)
    y = exact_basic_solution(transpose, [Q(1)]+[Q(0)]*(size-1), neg_dual)
    verify_pair(size, rows, rhs, x, y)
    return x, y


def sparse(values):
    return {str(i): str(v) for i, v in enumerate(values) if v}


def unpack(entries, size):
    out = [Q(0)] * size
    for k, value in entries.items():
        assert 0 <= int(k) < size
        out[int(k)] = Q(value)
    return out


if __name__ == '__main__':
    records = {}
    for label, laws in examples():
        x, y = discover(*game_rows(laws))
        records[label] = {"x": sparse(x), "y": sparse(y)}
    CERTIFICATES.write_text(json.dumps(records, indent=1) + '\n')
    print(f"Wrote {len(records)} exact certificate pairs.")
