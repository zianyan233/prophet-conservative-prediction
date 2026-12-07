"""Verify the report's examples and all LP certificates with the standard library."""
import json
from fractions import Fraction as Q
from itertools import product
from math import prod

from finite_game import CERTIFICATES, examples, game_rows, unpack, verify_pair


def trajectories(laws):
    for draw in product(*(law.items() for law in laws)):
        yield tuple(x for x, _ in draw), prod(p for _, p in draw)


def bracket(x, places=8):
    scale = 10**places
    lower = (x.numerator*scale)//x.denominator
    def fixed(t):
        return f"{t//scale}.{t%scale:0{places}d}"
    return f"[{fixed(lower)}, {fixed(lower+1)})"


def check_phase_example(laws, alpha):
    # A zero represents a base miss. Normalize using its average allowed welfare.
    paths = list(trajectories(laws))
    q = prod(law[0] for law in laws)
    H = sum(p*max(x) for x, p in paths)
    unit = H/(3*q)
    assert min(v for law in laws for v in law if v) >= unit > 0
    k = 1/alpha
    locations = {}
    for values, _ in paths:
        for raw in values:
            if not raw or raw in locations:
                continue
            x = raw/unit
            low, j = Q(1), 0
            while low*k <= x:
                low, j = low*k, j+1
            locations[raw] = j, (x/low-1)/(k-1)
    cuts = sorted({Q(0), Q(1)} | {t for _, t in locations.values()})
    W = 1/q-1
    slope = W/(W+1+2/k)
    expected_d, expected_loss, expected_collision = Q(0), Q(0), Q(0)
    for left, right in zip(cuts, cuts[1:]):
        u = (left+right)/2
        def rnd(raw):
            if raw == 0:
                return Q(0)
            j, t = locations[raw]
            return k**(j + int(u < t))
        d, delta = Q(0), Q(0)
        for values, p in paths:
            m = max(values)
            y = next((v for v in values if v and v >= alpha*m), 0)
            d += p*rnd(m)/q
            delta += p*(rnd(m)-rnd(y))/(q*(1-alpha))

        # Telescope each rounded CDF and combine independent copies at a level.
        failure = {}
        for law in laws:
            rounded = {}
            for value, p in law.items():
                x = rnd(value)
                rounded[x] = rounded.get(x, Q(0))+p
            cumulative = rounded[0]
            for x in sorted(v for v in rounded if v):
                new = cumulative+rounded[x]
                failure[x] = failure.get(x, Q(1)) * cumulative/new
                cumulative = new
        assert prod(failure.values()) == q
        # Given this peak, the Bernoulli at the preceding level is independent.
        no_larger = Q(1)
        collision = Q(0)
        for x in sorted(failure, reverse=True):
            peak_probability = no_larger * (1-failure[x])
            collision += x*peak_probability*(1-failure.get(x/k, Q(1)))/q
            no_larger *= failure[x]
        assert delta <= collision <= 1+slope*(d-3)
        expected_d += (right-left)*d
        expected_loss += (right-left)*delta
        expected_collision += (right-left)*collision
    actual = sum(p*(max(x)-next((v for v in x if v and v >= alpha*max(x)), 0))
                 for x, p in paths)/(unit*q*(1-alpha))
    assert expected_d == 3 and actual == expected_loss <= expected_collision <= 1
    return len(cuts)-1, expected_loss, expected_collision


def threshold_checks():
    # Shifted costs and their positive discriminant have separate Lean proofs.
    count = 0
    for k, w in product([Q(101, 100), Q(3, 2), Q(2), Q(11, 3), Q(100)],
                        [Q(1, 100), Q(1, 2), Q(1), Q(2), Q(3), Q(7)]):
        s = 1+2/k
        lam = w/(w+s)
        def quad(x, z):
            return (w+k+2)*x*x-(2*k+1)*x*z+k*z*z
        for i in range(21):
            b = w*i/20
            c = lam*(b+k*(w-b))-k*(w-b)*b/(1+b)
            den = (w+s)*(1+b)
            assert den*c == quad(b,w)
            assert den*(c-(3*lam-1)) == quad(b-1,w-s)
            for x,z in [(b,w),(b-1,w-s)]:
                assert 4*(w+k+2)*quad(x,z) == ((2*(w+k+2)*x-(2*k+1)*z)**2
                                                +(4*k*w+4*k-1)*z*z)
                assert quad(x,z) >= 0
            assert lam*w >= 3*lam-1
            count += 1
    print(f"Two-level algebra: {count} rational parameter triples verified.")
    laws = [{0:Q(4,5), Q(5,4):Q(1,10), Q(7,3):Q(1,10)},
            {0:Q(6,7), Q(2):Q(1,7)},
            {0:Q(7,8), Q(9,4):Q(1,16), Q(4):Q(1,16)}]
    for a in [Q(1,5), Q(1,2), Q(2,3), Q(7,8)]:
        n, loss, upper = check_phase_example(laws, a)
        print(f"Off-lattice a={a}, {n} phase intervals: normalized loss {loss}, "
              f"rounded collision upper {bracket(upper)} <= 1.")
    for a in (Q(1,100), Q(1,5), Q(1,2), Q(2,3), Q(99,100)):
        k = 1/a
        p = 1/(1+k)
        prophet = 1-p+p*k
        # Enumerate the private tie mark independently of the second draw.
        hit_welfare, reward = Q(0), Q(0)
        for passed, (second, mass) in product([False, True], [(0,1-p),(k,p)]):
            peak = max(1,second)
            if passed or second:
                hit_welfare += mass*peak/2
            selected = 1 if passed and 1 >= a*peak else second
            reward += mass*selected/2
        assert hit_welfare == 3*prophet/4
        assert reward/prophet == (2+a)/4
    print("5 attaining two-arrival laws: exact tie calibration and equality verified.")
    print("Sharp half-quality threshold ratio:", (2+Q(1,2))/4)


def game_checks():
    records = json.loads(CERTIFICATES.read_text())
    labels = []
    factors = []
    for label, laws in examples():
        size, rows, rhs = game_rows(laws)
        x = unpack(records[label]["x"],size)
        y = unpack(records[label]["y"],len(rows))
        factors.append(verify_pair(size,rows,rhs,x,y))
        labels.append(label)
    assert set(labels)==set(records) and min(factors)>=1
    print(f"All-quality n=3 LPs: {len(factors)} exact matching primal-dual pairs.")
    for i in range(0,36,9):
        group=factors[i:i+9]
        print(f"  {labels[i].split(' p=')[0]}: minimum {min(group)} over 9 games")
    print(f"  One game with three ternary marginals: {factors[-1]}")
    print(f"  Overall minimum {min(factors)}, {labels[factors.index(min(factors))]}")


def iid_checks():
    a=Q(1,2)
    n=400
    q=1-Q(8,3*n)
    p=Q(1,2*n)
    r=1-q-p
    value=Q(0)
    for _ in range(n):
        value=p+r*max(a,value)+q*value
    positive=1-q**n
    high=1-(1-p)**n
    prophet=a*positive+(1-a)*high
    assert Q(86332077, 10**8) <= value/prophet < Q(86332078, 10**8)
    print(f"Known-quality iid, n={n}, a={a}, (q,r,p)=({q},{r},{p}): {bracket(value/prophet)}")
    for m in [4,8,16]:
        n=m*m
        q,p=Q(1,2),Q(1,m)
        B=1-q**n
        A=1-(1-p)**n
        C=p*B/(1-q)
        # This rational quality lies in the first-positive Bellman regime.
        a=1-q**n
        P=a*B+(1-a)*A
        first=a*B+(1-a)*C
        v=Q(0)
        for _ in range(n):
            v=p+(1-q-p)*max(a,v)+q*v
        assert v==first and (P-v)/(1-a)==A-C
        print(f"  Endpoint-slope witness m={m}, limiting coefficient {bracket((A-C)/B)}")


def consistency_check():
    # Common message 1/2, with mass weights 2,1,1 on 0,1/2,1.
    # Encode rewards in half-units and use integer path weights out of 4^3.
    values = (0, 1, 2)
    mass = (2, 1, 1)
    paths = []
    first_welfare = 0
    for x, y, z in product(values, repeat=3):
        w = mass[x]*mass[y]*mass[z]
        peak = max(x, y, z)
        first_welfare += w*(x or y or z)
        paths.append((x, y, z, w, peak))
    # (1-l)/l * (1-(1-p)^2)/q^2 = 7/4.
    coefficient = (1-(1-Q(1,4))**2)/Q(1,2)**2
    assert coefficient == Q(7,4)
    for mask in range(1 << 12):
        common, perfect_loss = 0, 0
        for x, y, z, w, peak in paths:
            if mask & (1 << x):
                reward = x
            elif mask & (1 << (3+3*x+y)):
                reward = y
            else:
                reward = z
            common += w*reward
            if peak == 1:
                perfect_loss += w*(peak-reward)
        assert 4*(common-first_welfare) <= 7*perfect_loss
    print("Relaxed consistency: inequality (2) checked on 4096 middle-message policies.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Exact checks require Python assertions.")
    threshold_checks()
    game_checks()
    iid_checks()
    consistency_check()
