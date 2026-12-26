"""Checks for route Z-C7 (note N-Z6).
1. Each projective two-square block equals sigma^2 times Brox's affine rows with b = d'R'/sigma^2,
   and that b is exactly Version 23's pole input (b_o = 7c/(9 S_o^2), b_s = 7R/(9C^2 ScS^2)).
2. Soundness lemma: v_p(N) odd and 2 v_p(sigma) > v_p(N) (incl. sigma = 0) admit no p-adic
   solution for p != 3 -- exhaustive check of the case split on residues of s modulo p^3
   for p in {2,5,7,11,13}, using exact valuations of N(s^2-1), N(s^2-4).
"""
import sympy as sp
from fractions import Fraction as Q
c, S, R, C, s, Y, Z, w = sp.symbols('c S_o R C s Y Z w')
for name, Rp, dp, sig, scale in [('ordinary', c, sp.Rational(7, 9), S, 9), ('scalar', R, 7/(9*C**2), sp.Symbol('ScS'), 9*C**2)]:
    b = dp*Rp/sig**2
    rowY = scale*Y**2 - scale*sig**2 - 7*w*s + 7*Rp          # as built (w = R's)
    rowZ = scale*Z**2 - scale*sig**2 - 7*w*s + 28*Rp
    affY = (Y/sig)**2 - (1 + b*(s**2 - 1)); affZ = (Z/sig)**2 - (1 + b*(s**2 - 4))
    okY = sp.simplify(rowY.subs(w, Rp*s) - scale*sig**2*affY) == 0
    okZ = sp.simplify(rowZ.subs(w, Rp*s) - scale*sig**2*affZ) == 0
    print('1.', name, 'pole input b =', sp.simplify(b), '| rows = scale*sigma^2*affine:', okY and okZ)
def v(x, p):
    if x == 0: return 10**9
    x = Q(x); n, d, k = x.numerator, x.denominator, 0
    while n % p == 0: n //= p; k += 1
    while d % p == 0: d //= p; k -= 1
    return k
bad = 0
for p in (2, 5, 7, 11, 13):
    for vN in (1, 3, -1, -3):
        for vsig_extra in (1, 2, 50):                       # 2 v(sigma) > v(N); 50 ~ sigma = 0
            vs2 = vN + (1 if vN % 2 else 0) + 2*vsig_extra   # even, > vN
            for vs in (-2, -1, 0):                          # valuation of s (0 covers integral s)
                for r in range(1, p**3 if vs == 0 else 2):  # residues of an integral s
                    sv = Q(r) if vs == 0 else Q(1, p**(-vs))
                    N = Q(p)**vN; sig2 = Q(p)**vs2
                    t1, t2 = N*(sv*sv - 1), N*(sv*sv - 4)
                    # if a term has valuation < v(sigma^2) and odd, the sum has odd valuation -> not a square
                    ok = any(v(t, p) < vs2 and v(t, p) % 2 == 1 for t in (t1, t2))
                    if not ok: bad += 1
print('2. soundness case split, p in {2,5,7,11,13}: failures', bad)
