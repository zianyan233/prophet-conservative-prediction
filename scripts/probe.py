"""Run the six-quality LPs, horizon sweeps, and exploratory threshold search."""
from fractions import Fraction as Q
from bisect import bisect_left
from itertools import product
from math import isqrt, prod
from random import Random
from hashlib import sha256
import numpy as np
from scipy.optimize import minimize
from stopping_lp import trajectory_game, ternary_bellman

QUALITIES = [Q(0), Q(1,4), Q(1,2), Q(2,3), Q(3,4), Q(1)]
TARGETS = [(a,min(1/(2-a),Q(3,4))) for a in QUALITIES]


def root_interval(a):
    if a in (0,1):
        return (Q(2+a,4),)*2
    lower, upper = Q(0), Q(1)
    for _ in range(48):
        mid = (lower+upper)/2
        if 3*mid**2+(6-8*a)*mid-a <= 0:
            lower = mid
        else:
            upper = mid
    return (2+lower)/4, (2+upper)/4


def ratio_checks():
    print("Threshold comparison: quality, lower/upper enclosure of the earlier guarantee, exact worst-case ratio.")
    for a in QUALITIES:
        lo, hi = root_interval(a)
        if 0<a<1:
            cube_lo,cube_hi=Q(0),Q(1)
            for _ in range(48):
                mid=(cube_lo+cube_hi)/2
                if mid**3<=a:
                    cube_lo=mid
                else:
                    cube_hi=mid
            lo=max(lo,3*cube_lo/4)
            hi=max(hi,3*cube_hi/4)
            assert lo > (2+a**3)/4 and hi < (2+a)/4
        print(a, lo, hi, (2+a)/4)
    print("Two-stage inequality tests on rational normalized costs")
    count = 0
    for i in range(21):
        A = Q(i,20)
        s = 1-A
        for j in range(61):
            B = Q(j,20)
            p = Q(1) if B<=A else Q(0) if A<=Q(1,3) else (B+s)/(2*B+s)
            for a in [Q(i,30) for i in range(31)]:
                c = min(B,(1-a)*s/a) if a else B
                assert 1-((1-p)*A+p*c)/(1+B) >= min(1/(2-a),Q(3,4))
                count += 1
    print(count, "exact inequalities passed")


def games():
    print("Finite policy LPs. Scale of the six target ratios; bounds independently verified in Q.")
    rng = Random(60217358)
    for n in range(2,6):
        best = None
        exact = 0
        minlo = None
        for it in range(36):
            weights = sorted(rng.sample([1,2,3,4,5,6,8,9,12,16,24,32,64],n))
            ps = [rng.choice([Q(1,2),Q(1,3),Q(1,4),Q(1,8),Q(1,16),Q(2,3),Q(3,4)]) for _ in weights]
            if it%3:
                ps[0] = Q(1)
            laws = [{v:p, **({0:1-p} if p<1 else {})} for v,p in zip(weights,ps)]
            lo,hi,*size = trajectory_game(laws,TARGETS)
            exact += int(lo==hi)
            minlo = lo if minlo is None else min(lo,minlo)
            if best is None or hi<best[0]:
                best = (hi,it,weights,list(map(str,ps)),size)
        print(f"n={n} games=36 equal_primal_dual={exact} min_lower={minlo} min_upper={best[0]}")
        print("smallest upper certificate: trial, weights, probabilities, [paths, signals, variables, rows]",best[1:])
    print("Known-quality BCL lower-bound witnesses, exact full interval games")
    for a in QUALITIES[1:-1]:
        out=trajectory_game([{1:Q(1)},{0:1-a,1/a:a}],[(a,Q(1))])
        assert out[0]==out[1]==1/(2-a)
        print(a, out[0])
    print("IID ternary game, checked against full trajectory LP at n=2,3,4")
    for n in (2,3,4):
        law={0:Q(1,8),Q(1,2):Q(5,8),1:Q(1,4)}
        val,_,_ = ternary_bellman(n,Q(1,2),Q(1),Q(1,8),Q(1,4))
        lo,hi,*_=trajectory_game([law]*n,[(Q(1,2),Q(1))])
        assert lo<=val<=hi
        print(n,val,lo,hi)


def horizons():
    print("Every horizon 2..100. All n variables are independently nondegenerate.")
    print("IID alphabet {0,a,1}, P(0)=1/(2n), P(1)=1/ceil(sqrt(n+1)).")
    print("For each a columns are aware minimax, exact-C=1 minimax on this law, last k at which a is accepted.")
    print("Last column is an upper witness for C=1 prophet secretary at a=1/2, per-item failure 1/100.")
    print("Ratios below are rounded displays of exact Fractions. SHA-256 streams the exact fractions in row order.")
    digest=sha256()
    for n in range(2,101):
        q=Q(1,2*n)
        p=Q(1,1+isqrt(n))
        cells=[]
        for a in QUALITIES[1:-1]:
            value,forced,switch=ternary_bellman(n,a,Q(1),q,p)
            assert forced>=a+(1-a)/n and value>=1/(2-a)
            digest.update(f"{n} {a} {value} {forced} {switch}\n".encode())
            cells.append(f"{float(value):.8f}/{float(forced):.8f}/{switch}")
        fail=Q(1,100)
        a=Q(1,2)
        optimum=1-fail + a*fail*(1-fail**(n-1))
        upper=(a+(1-a)/n)*(1-fail**n)/optimum
        assert upper>=a+(1-a)/n
        digest.update(f"{upper}\n".encode())
        print(n,*cells,f"{float(upper):.8f}")
    print("Exact-output digest",digest.hexdigest())


def many_level_thresholds():
    print("Heterogeneous sorted Bernoullis, all horizons, exact adversarial base-threshold payoffs.")
    print("n and BCL ratios at a=1/4,1/2,2/3,3/4; each rounded from Fraction.")
    digest = sha256()
    bottom = Q(15,16)
    D = 3*bottom**2
    for n in range(2,101):
        levels = [1+Q(i,8) for i in range(n-1)]
        w = D/sum(levels)
        # P(max=x_i)/P(no base hit)=w. These reverse hazards realize that law.
        probs = [w/(1+(i+1)*w) for i in range(n-1)]
        integral = [Q(0)]
        for i in range(n-2):
            integral.append(integral[-1] + (levels[i+1]-levels[i])/(1+(i+1)*w))
        ratios = []
        for a in QUALITIES[1:-1]:
            loss = Q(0)
            for j, peak in enumerate(levels):
                first = bisect_left(levels,a*peak)
                loss += w*(peak-levels[first]-(1+first*w)*(integral[j]-integral[first]))
            ratio = (D-loss)/(D+bottom**2)
            assert ratio >= (2+a)/4
            b = 4*ratio-2
            assert b>=0 and 3*b**2+(6-8*a)*b-a>=0 and (4*ratio/3)**3>=a
            if n<=6:
                rewards = prophet = Q(0)
                laws = [[(0,1-p),(x,p)] for x,p in zip([bottom]+levels,[bottom]+probs)]
                for draw in product(*laws):
                    path,weights=zip(*draw)
                    peak=max(path)
                    threshold=max(1,a*peak)
                    rewards+=prod(weights)*next((x for x in path if x>=threshold),0)
                    prophet+=prod(weights)*peak
                assert rewards/prophet==ratio
            digest.update(f"{n} {a} {ratio}\n".encode())
            ratios.append(f"{float(ratio):.8f}")
        print(n,*ratios)
    print("Exact heterogeneous-output digest",digest.hexdigest())


def extra_certificates():
    # Choose a rational sqrt(2-a) to realize the sharp three-point optimum exactly.
    root=Q(5,4)
    a=2-root**2
    t=1/(1+root)
    result,_,_=ternary_bellman(2,a,Q(1),(1-a)*t,a*t)
    assert result==(1+1/root)/2
    print("Sharp ternary IID aware witness: a, probability parameter, exact ratio",a,t,result)
    for a in QUALITIES[1:-1]:
        e=Q(1,1000)
        odds=a*(2-3*e)/2
        p=odds/(1+odds)
        q=(1-p)/2
        H=p/a+(1-p)/2
        loss=(1/a-1)*p/2
        assert H==3*q*(1-e)
        assert (H-loss)/(H+q*(1-e)) >= (2+a)/4
    print("Four geometric-subclass witnesses verified exactly.")


def threshold_search():
    print("EXPLORATORY SLSQP on log-spaced levels. Outputs are objective evaluations, not lower certificates.")
    for a in [Q(1,8),Q(1,4),Q(1,2),Q(7,10),Q(7,8),Q(99,100)]:
        n=25
        x=float(a)**(-np.arange(n)/6)
        first=np.maximum(0,np.arange(n)-6)  # exact eligibility in geometric-grid indices
        ix=np.arange(n)
        mask=(ix[None,:]>=first[:,None]) & (ix[None,:]<ix[:,None])
        jumps=mask*np.diff(x,append=x[-1])
        def objective(z, gradient=False):
            w=3*z/x
            partial=np.r_[0,np.cumsum(w)]
            base=partial[first]
            loss=(jumps*(partial[1:]-base[:,None])/(1+partial[1:])).sum(axis=1)
            if not gradient:
                return -w@loss
            forward=(w[:,None]*jumps*(1+base[:,None])/(1+partial[1:])**2).sum(axis=0)
            start=w*(jumps/(1+partial[1:])).sum(axis=1)
            backward=np.bincount(first,weights=start,minlength=n+1)
            deriv=loss+np.cumsum(forward[::-1])[::-1]-np.cumsum(backward[::-1])[::-1][1:]
            return -3*deriv/x
        rng=np.random.default_rng(123)
        runs=[minimize(objective,rng.dirichlet(np.ones(n)),jac=lambda z:objective(z,True),
                       constraints={'type':'eq','fun':lambda z:z.sum()-1,'jac':lambda z:np.ones(n)},
                       bounds=[(0,1)]*n,method='SLSQP',options={'maxiter':300,'ftol':1e-12})
              for _ in range(8)]
        best=min((r for r in runs if r.success),key=lambda r:r.fun)
        print(a,f"{(3+best.fun)/4:.8f}", "active indices",list(map(int,np.flatnonzero(best.x>1e-4))))
        eps=min(Q(1,10000),(1/a-1)/2)
        p0=(1+eps)/(1+2*eps)
        p1=1/(2*(1+eps))
        p2=a/(1+a)
        high=p2/a + (1-p2)*p1*(1+eps)
        low=(1-p2)*(1-p1)*p0
        reward=p1*(1+eps)+(1-p1)*p2/a
        assert high==3*low and reward/(high+low)==(2+a)/4+eps/(4*(1+eps))
    print("Six rational three-variable witnesses passed; their epsilon limit is (2+a)/4.")


if __name__=='__main__':
    ratio_checks()
    games()
    horizons()
    many_level_thresholds()
    extra_certificates()
    threshold_search()
