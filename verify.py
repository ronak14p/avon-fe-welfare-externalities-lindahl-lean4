#!/usr/bin/env python3
"""Independent rational examples and deterministic vector figure sources."""
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Assertions must be enabled")


def decimal(x):
    # Fixed places for diagram coordinates only. All tests use exact rationals.
    n = round(Q(x) * 10**6)
    return ("-" if n < 0 else "") + f"{abs(n)//10**6}.{abs(n)%10**6:06}"


def point(x, y):
    return f"({decimal(x)},{decimal(y)})"


def failures():
    grid = [Q(i, 16) for i in range(17)]
    for i in range(49):
        h = Q(i, 16)
        cons = [(1-b+h*b, b) for b in grid]
        assert any(u >= 1 and (u > 1 or v > 0) for u, v in cons) == (h >= 1)
        assert (max(q+h*(1-q) for q in grid) > 1) == (h > 1)
    print("PASS  externality thresholds | 49 coefficients, 17 allocations per model")


def public():
    a, b, w, z = (Q(1), Q(1,2), Q(1)), (Q(6), Q(5), Q(5)), (Q(9), Q(10), Q(7)), Q(2)
    r = [v-2*u*z for u, v in zip(a, b)]
    assert r == [2,3,1]
    c = sum(r)
    x = [m-t*z for m,t in zip(w,r)]
    assert sum(x)+c*z == sum(w)
    def value(i,y):
        return b[i]*y-a[i]*y*y
    baseline = [x[i]+value(i,z) for i in range(3)]
    count = 0
    for j in range(81):
        y = Q(j, 8)
        for i in range(3):
            assert w[i]-r[i]*y+value(i,y) <= baseline[i]
        for n in range(1,4):
            for s in combinations(range(3),n):
                # Minimum cash required to make all coalition members whole.
                assert sum(baseline[i]-value(i,y) for i in s)+c*y >= sum(w[i] for i in s)
                count += 1
    print(f"PASS  Lindahl | {count} coalition-level tests, rates 2,3,1")


def pollution():
    cases = 0
    for k,b,d in product([Q(1,3),Q(1),Q(5,2)], [Q(0),Q(5)], [(Q(1),Q(2)),(Q(-1),Q(1,2),Q(2)),()]):
        D = sum(d,Q(0))
        def profit(q):
            return -k*(q-b)**2
        def W(q):
            return profit(q)-D*q
        y = b-D/(2*k)
        for i in range(-12,25):
            tau = Q(i,4)
            q = b-tau/(2*k)
            loss = W(y)-W(q)
            assert loss == (tau-D)**2/(4*k)
            assert (loss == 0) == (tau == D)
            R = [Q(j+1,3) for j in range(len(d))]
            S = [r+v*(y-q) for r,v in zip(R,d)]
            assert all(s-v*y == r-v*q for s,r,v in zip(S,R,d))
            for fee in (loss-Q(1,100),loss,loss+Q(1,100)):
                assert (profit(y)-sum(S) >= profit(q)-sum(R)+fee) == (fee <= loss)
            for delta in (Q(-1),Q(-1,8),Q(1,8),Q(1)):
                assert profit(q+delta)-tau*(q+delta) < profit(q)-tau*q
            cases += 1
    print(f"PASS  Pigouvian loss and transfer feasibility | {cases} cases, {3*cases} fee tests")
    # Curve for k=1, b=5, D=3, in units of physical welfare.
    pts = []
    for j in range(-32,33):
        t = Q(j,8)
        q = 5-(3+t)/2
        gap = (-(Q(7,2)-5)**2-3*Q(7,2))-(-(q-5)**2-3*q)
        assert gap == t*t/4
        pts.append(point(t,gap))
    (ROOT/"loss.tex").write_text("\\draw[tealblue,line width=1.5pt] plot coordinates {\n"+
                                 "\n".join(pts)+"\n};\n")


def worth(m,l,k):
    return -k*Q((m-l)**2,m+l) if m+l else Q(0)


def pools():
    count = 0
    diagram = []
    for k in [Q(1,3),Q(1),Q(5,2)]:
        for r in range(1,41):
            constraints = [(m,l,worth(m,l,k)) for m,l in product(range(r+1),repeat=2) if m != l]
            lo = max(v/(m-l) for m,l,v in constraints if m>l)
            hi = min(v/(m-l) for m,l,v in constraints if m<l)
            assert -lo == hi == k/(2*r-1)
            assert [(m,l) for m,l,v in constraints if (m-l)*hi == v] == [(r-1,r)]
            assert [(m,l) for m,l,v in constraints if (m-l)*lo == v] == [(r,r-1)]
            for t in (lo-Q(1,9999),lo,Q(0),hi,hi+Q(1,9999)):
                assert all((m-l)*t >= v for m,l,v in constraints) == (lo <= t <= hi)
                assert (t*t/(4*k) <= k/(4*(2*r-1)**2)) == (lo <= t <= hi)
            count += len(constraints)
            if k == 1 and r <= 12:
                diagram += [r"\draw[tealblue,line width=2pt] "+point(r,lo)+" -- "+point(r,hi)+";"]
                for y in (lo,hi):
                    diagram.append(r"\fill[ink] "+point(r,y)+" circle (1.65pt);")
    (ROOT/"bands.tex").write_text("\n".join(diagram)+"\n")
    print(f"PASS  replica radii | {count} imbalanced count pairs, 120 economies, both endpoints")
    # Labelled profiles, no equal treatment imposed.
    profiles = accepted = 0
    for r in (1,2,3):
        coalitions = []
        for n in range(1,2*r+1):
            for s in combinations(range(2*r),n):
                m = sum(i < r for i in s)
                coalitions.append((s,worth(m,n-m,Q(1))))
        for v in product([Q(i,2*r-1) for i in range(-2,3)],repeat=2*r):
            ok = sum(v) <= 0 and all(sum(v[i] for i in s) >= value for s,value in coalitions)
            assert ok == (v == (v[0],)*r+(-v[0],)*r and abs(v[0]) <= Q(1,2*r-1))
            profiles += 1
            accepted += ok
    print(f"PASS  labelled profiles | {profiles} screened, {accepted} in core")


if __name__ == "__main__":
    failures()
    public()
    pollution()
    pools()
    print("PASS  deterministic figures | loss.tex, bands.tex")
