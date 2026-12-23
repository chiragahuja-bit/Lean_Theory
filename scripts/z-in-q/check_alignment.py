"""Random check of the alignment lemma's valuation steps (N-Z2, Z-C4').

For primes l outside Gamma, sample rational x86 with odd v_l, rational f, put
t0 = kappa + K f^2 / x86 (guard row, kappa = -21/32), d0 random nonzero, w = (x86/K) G(t0) / d0^2 (list-0 conic),
and check: G(t0) != 0, v_l(G(t0)) even, v_l(w) odd.
"""
import random
from fractions import Fraction as Q
B = [-77, 23, 21, -75, 51, 77]
EXCL = {2, 3, 5, 7, 11, 13, 17, 37, 41, 2399, 193, 311, 359}  # S and D_*
KAPPA = Q(-21, 32)   # G(kappa) = 2^11 3^6 7^4 11
K = 9 * 193**20
def G(T):
    r = Q(1)
    for b in B: r *= 32*T - b
    return r
def v(x, l):
    if x == 0: return None
    n, d, k = x.numerator, x.denominator, 0
    while n % l == 0: n //= l; k += 1
    while d % l == 0: d //= l; k -= 1
    return k
rnd = random.Random(1)
primes = [19, 23, 29, 31, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
bad = trials = 0
for _ in range(4000):
    l = rnd.choice(primes)
    e = rnd.choice([-3, -1, 1, 3, 5])
    unit = lambda: Q(rnd.choice([x for x in range(1, 500) if x % l]), rnd.choice([x for x in range(1, 500) if x % l]))
    x86 = unit() * Q(l)**e
    f = unit() * Q(l)**rnd.randint(-3, 3) * rnd.choice([1, -1])
    t0 = KAPPA + K * f * f / x86
    d0 = unit() * Q(l)**rnd.randint(-3, 3)
    g = G(t0); trials += 1
    if g == 0 or v(g, l) % 2: bad += 1; continue
    w = x86 / K * g / (d0 * d0)
    if v(w, l) % 2 == 0: bad += 1
print('trials', trials, 'failures', bad)
