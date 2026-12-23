"""Check (N-Z2, anchor/completeness): if v(c) = -delta (delta odd >= 1) and B_H is an l-adic
unit, then W_1 = 1 + c U^4 - c^3 V^4 + c^2 F^2 + c^4 G^4 with U = c H*, V = c E_z, F = B_z,
G = B_H has v(W_1) <= -4 delta, whatever the other (random) data are."""
import random
from fractions import Fraction as Q
def v(x, l):
    if x == 0: return 10**9
    n, d, k = x.numerator, x.denominator, 0
    while n % l == 0: n //= l; k += 1
    while d % l == 0: d //= l; k -= 1
    return k
rnd = random.Random(7); bad = 0; N = 5000
for _ in range(N):
    l = rnd.choice([29, 31, 43, 47, 53, 59, 61, 67, 71, 73, 193])
    unit = lambda: Q(rnd.choice([x for x in range(1, 400) if x % l]), rnd.choice([x for x in range(1, 400) if x % l])) * rnd.choice([1, -1])
    delta = rnd.choice([1, 3, 5, 7])
    c = unit() * Q(l) ** (-delta)
    Hs, Ez, Bz = (unit() * Q(l) ** rnd.randint(-2, 12) for _ in range(3))
    BH = unit()
    U, V = c * Hs, c * Ez
    W1 = 1 + c * U**4 - c**3 * V**4 + c**2 * Bz**2 + c**4 * BH**4
    if v(W1, l) > -4 * delta: bad += 1
print('trials', N, 'counterexamples', bad)
