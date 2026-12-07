"""Finite stopping games. HiGHS discovers vertices; Fraction checks both certificates."""
from fractions import Fraction as Q
from itertools import product
from math import prod

from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def trajectory_game(laws, targets):
    """Maximize a common multiplier of a list of (quality, promised ratio)."""
    paths = []
    for draw in product(*[list(law.items()) for law in laws]):
        values, probs = zip(*draw)
        paths.append((values, prod(probs), max(values)))
    prophet = sum(prob * peak for _, prob, peak in paths)
    qualities = [a for a, _ in targets]
    peaks = sorted({peak for _, _, peak in paths})
    endpoints = {peak for peak in peaks} | {a * peak for a in qualities for peak in peaks}

    def domain(v):
        return frozenset((a, m) for a in qualities for m in peaks if a*m <= v <= m)

    # A strictly smaller information set may copy the policy of a containing one.
    domains = sorted({domain(v) for v in endpoints}, key=lambda d: (-len(d), sorted(d)))
    signals = [d for d in domains if not any(d < other for other in domains)]
    rows, rhs, variables = [], [], {}

    def var(key):
        if key not in variables:
            variables[key] = len(variables)
        return variables[key]

    def add(coeff, b):
        rows.append({j: Q(v) for j, v in coeff.items() if v})
        rhs.append(Q(b))

    factor = var(('factor',))
    for si, domain_set in enumerate(signals):
        prefixes = set()
        for values, _, peak in paths:
            relevant = [a for a in qualities if (a, peak) in domain_set]
            if not relevant:
                continue
            stops = [var(('stop', si, values[:i+1])) for i in range(len(values)-1)]
            if values[:-1] not in prefixes:
                add({j: 1 for j in stops}, 1)
                prefixes.add(values[:-1])
            for a in relevant:
                row = {j: values[-1]-x for j, x in zip(stops, values)}
                row[var(('loss', a, values))] = -1
                add(row, values[-1]-peak)
    for a, target in targets:
        row = {var(('loss', a, values)): prob for values, prob, _ in paths}
        row[factor] = target * prophet
        add(row, prophet)

    entries = [(i, j, float(v)) for i, row in enumerate(rows) for j, v in row.items()]
    ii, jj, data = zip(*entries)
    matrix = coo_matrix((data, (ii, jj)), shape=(len(rows), len(variables))).tocsr()
    objective = [0] * len(variables)
    objective[factor] = -1
    result = linprog(objective, A_ub=matrix, b_ub=list(map(float, rhs)), method="highs", options={"primal_feasibility_tolerance":1e-10, "dual_feasibility_tolerance":1e-10})
    if not result.success:
        raise ArithmeticError(result.message)
    # LP is max c*x, Ax<=b, x>=0. A rational primal and dual with equal
    # value certify the optimum independently of solver tolerances.
    for limit in (10**4, 10**6, 10**8):
        primal = [Q(float(v)).limit_denominator(limit) for v in result.x]
        dual = [Q(float(-v)).limit_denominator(limit) for v in result.ineqlin.marginals]
        if min(primal) < 0 or min(dual) < 0:
            continue
        if any(sum(v*primal[j] for j, v in row.items()) > b for row, b in zip(rows, rhs)):
            continue
        costs = [Q(0)] * len(variables)
        for row, price in zip(rows, dual):
            if price:
                for j, coef in row.items():
                    costs[j] += price * coef
        if any(value < int(j == factor) for j, value in enumerate(costs)):
            continue
        if primal[factor] == sum(price*b for price, b in zip(dual, rhs)):
            return primal[factor], primal[factor], len(paths), len(signals), len(variables), len(rows)
    # If a degenerate basis has large denominators, certify an enclosing interval.
    # Scale the tentative stop masses by the largest root-to-leaf mass.
    z = [max(Q(0), Q(float(x))) for x in result.x]
    total = Q(1)
    for si, dom in enumerate(signals):
        for path, _, m in paths:
            if any((a, m) in dom for a in qualities):
                total = max(total, sum(z[variables['stop', si, path[:i]]] for i in range(1,len(path))))
    guaranteed = []
    for a, target in targets:
        reward = Q(0)
        for path, prob, m in paths:
            pay = []
            for si, dom in enumerate(signals):
                if (a, m) in dom:
                    pay.append(path[-1]+sum((path[i-1]-path[-1])*z[variables['stop',si,path[:i]]]
                                            for i in range(1,len(path)))/total)
            reward += prob*min(pay)
        guaranteed.append(reward/(prophet*target))
    prices = [max(Q(0), Q(float(-y))) for y in result.ineqlin.marginals]
    upper = sum(price*b for price, b in zip(prices, rhs))
    cost = [Q(0)]*len(variables)
    for row, price in zip(rows, prices):
        if price:
            for j, coeff in row.items():
                cost[j] += price*coeff
    for key, j in variables.items():
        cap = (1/max(r for _,r in targets) if j==factor else
               max(key[2]) if key[0]=='loss' else Q(1))
        upper += max(Q(0), int(j==factor)-cost[j])*cap
    lower = min(guaranteed)
    if not lower <= upper <= lower + Q(1,10**5):
        raise ArithmeticError(f"Certificate interval {float(lower)}, {float(upper)}, width {float(upper-lower)}")
    return lower, upper, len(paths), len(signals), len(variables), len(rows)


def ternary_bellman(n, low, high, zero_prob, high_prob):
    """Exact game value with all positives in [low,high], alpha=low/high."""
    middle_prob = 1 - zero_prob - high_prob
    value = Q(0)
    rows, rhs, switches = [], [], []
    for k in range(n):
        switches.append(low >= value)
        for accept in [True, False]:
            keep = zero_prob if accept else 1-high_prob
            reward = high_prob*high + (middle_prob*low if accept else 0)
            row = {k: -1.0}
            if k:
                row[k-1] = float(keep)
            rows.append(row)
            rhs.append(-float(reward))
        value = high_prob*high + middle_prob*max(low, value) + zero_prob*value
    ii, jj, data = zip(*[(i,j,v) for i,row in enumerate(rows) for j,v in row.items()])
    matrix = coo_matrix((data,(ii,jj)), shape=(2*n,n)).tocsr()
    out = linprog([0]*(n-1)+[1], A_ub=matrix, b_ub=rhs, method="highs", options={"primal_feasibility_tolerance":1e-10, "dual_feasibility_tolerance":1e-10})
    if not out.success or abs(out.fun - float(value)) > 1e-7 * max(1, float(value)):
        raise ArithmeticError("Bellman LP disagrees with the exact recurrence")
    prophet = high*(1-(1-high_prob)**n) + low*((1-high_prob)**n-zero_prob**n)
    # Positive advice reveals only that the path is nonzero; the zero path pays zero.
    # Trusting it at the first positive is forced by exact consistency on low histories.
    forced = (high*high_prob + low*middle_prob)*(1-zero_prob**n)/(1-zero_prob)
    return value/prophet, forced/prophet, sum(switches)
