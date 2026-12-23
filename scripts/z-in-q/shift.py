# Apply affine shifts v = v' + (linear form), keep rows quadratic, then retest the scaling question.
import json, sys, collections
from fractions import Fraction
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
def poly(r):
    P = collections.defaultdict(Fraction)
    for t in r['terms']: P[tuple(sorted(t['monomial']))] += Fraction(t['coefficient'])
    return P
def mul(A, B):
    P = collections.defaultdict(Fraction)
    for a, x in A.items():
        for b, y in B.items(): P[tuple(sorted(a + b))] += x * y
    return P
def subst(P, v, L):   # L: dict monomial->coef (linear), replaces variable v
    out = collections.defaultdict(Fraction)
    for m, c in P.items():
        acc = {(): Fraction(1)}
        for u in m: acc = mul(acc, L if u == v else {(u,): Fraction(1)})
        for mm, cc in acc.items(): out[mm] += c * cc
    return {m: c for m, c in out.items() if c}
shifts = json.loads(sys.argv[3])   # {"VG0a": {"x157": 1}, ...}  meaning VG0a = VG0a' + x157
rows = []
for r in R:
    P = poly(r)
    for name, lin in shifts.items():
        v = idx[name]; L = {(v,): Fraction(1)}
        for n2, c in lin.items(): L[(idx[n2],) if n2 != '1' else ()] = L.get((idx[n2],) if n2 != '1' else (), 0) + Fraction(c)
        P = subst(P, v, L)
    assert max(len(m) for m in P) <= 2, ('degree blew up', r['name'])
    rows.append({'name': r['name'], 'terms': [{'parameterPower': 0, 'monomial': list(m), 'coefficient': str(c)} for m, c in P.items()]})
json.dump({**d, 'residuals': rows}, open(sys.argv[2], 'w'))
print('ok, wrote', sys.argv[2])
