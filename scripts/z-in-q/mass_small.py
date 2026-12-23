# W_j = [j]P on y^2 = x^3 - 2x, P = (9/4, -21/8); x(W_j) = g^2; f = g(4g^2-9)/eta with eta = y/g.
from fractions import Fraction as Q
from sympy import factorint, integer_nthroot
import math, signal
def add(P1, P2):
    if P1 is None: return P2
    if P2 is None: return P1
    (x1, y1), (x2, y2) = P1, P2
    if x1 == x2 and y1 == -y2: return None
    lam = (3*x1*x1 - 2) / (2*y1) if (x1, y1) == (x2, y2) else (y2 - y1) / (x2 - x1)
    x3 = lam*lam - x1 - x2; return (x3, lam*(x1 - x3) - y1)
def sqrtQ(q):
    a, ea = integer_nthroot(q.numerator, 2); b, eb = integer_nthroot(q.denominator, 2)
    assert ea and eb, 'x not a square'; return Q(a, b)
P = (Q(9, 4), Q(-21, 8)); W = None
EXCL = {2, 3, 7}
for j in range(1, 9):
    W = add(W, P); x, y = W; g = sqrtQ(x); eta = y / g
    f = g * (4*g*g - 9) / eta
    n, d = abs(f.numerator), f.denominator
    digits = len(str(n)) + len(str(d))
    try:
        signal.alarm(60)
        fac = factorint(n); fac.update({p: fac.get(p, 0) - e for p, e in factorint(d).items()}); signal.alarm(0)
        odd = [p for p, e in fac.items() if e % 2 and p not in EXCL]
        L = sum(abs(fac[p]) * math.log(p) for p in odd)
        print('j=%d  size %3d digits  odd primes outside {2,3,7}: %-40s L_all ~ %.1f' % (j, digits, str(sorted(odd))[:40], L))
    except Exception as ex:
        print('j=%d  size %3d digits  factoring timed out' % (j, digits)); signal.alarm(0)
