"""Fork B (N-Z7): checks for the 5-coordinate single-twist gadget G5 replacing Center 35's pole.

G5 rows (new coordinates p', P', K', U', V'):
    (p')^2 = B P',   U' V' = H,   (A + P') U' = A K',   (A - P') V' = A K'.
This is Brox's 7-coordinate pole with q' = Q' = 0.

1. Symbolic: the rows imply H (A^2 - P'^2) = (A K')^2.
2. Random l-adic test of the soundness implication: at a prime with v(AB) odd, every solution has
   v(H) even or H = 0. Solutions are generated from free data (A, B, p', U') via the rows.
3. Control: the same data with v(AB) even produces odd v(H), so the test is not vacuous.
"""
import random
from fractions import Fraction as Q
import sympy as sp

A_, B_, p_, U_ = sp.symbols('A B p U', nonzero=True)
P_ = p_**2 / B_
K_ = (A_ + P_) * U_ / A_
V_ = A_ * K_ / (A_ - P_)
H_ = U_ * V_
print('1. H(A^2-P^2) == (A K)^2 :', sp.simplify(H_ * (A_**2 - P_**2) - (A_ * K_)**2) == 0)

def v(x, l):
    if x == 0: return None
    n, d, k = x.numerator, x.denominator, 0
    while n % l == 0: n //= l; k += 1
    while d % l == 0: d //= l; k -= 1
    return k
rnd = random.Random(35)
def unit(l):
    return Q(rnd.choice([x for x in range(1, 300) if x % l]), rnd.choice([x for x in range(1, 300) if x % l])) * rnd.choice([1, -1])
fails = odd_ctrl = trials = ctrl = 0
for _ in range(20000):
    l = rnd.choice([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 193])
    A = unit(l) * Q(l) ** rnd.randint(-4, 4)
    odd = rnd.random() < 0.7
    eB = rnd.randint(-5, 5)
    if odd and (v(A, l) + eB) % 2 == 0: eB += 1
    if not odd and (v(A, l) + eB) % 2 == 1: eB += 1
    B = unit(l) * Q(l) ** eB
    p = unit(l) * Q(l) ** rnd.randint(-4, 4) if rnd.random() < 0.9 else Q(0)
    P = p * p / B
    if A + P == 0 or A - P == 0: continue
    U = unit(l) * Q(l) ** rnd.randint(-4, 4)
    K = (A + P) * U / A; V = A * K / (A - P); H = U * V
    assert H * (A * A - P * P) == (A * K) ** 2
    if odd:
        trials += 1
        if H != 0 and v(H, l) % 2: fails += 1
    else:
        ctrl += 1
        if H != 0 and v(H, l) % 2: odd_ctrl += 1
print('2. v(AB) odd: %d trials, %d with v(H) odd (expected 0)' % (trials, fails))
print('3. control v(AB) even: %d trials, %d with v(H) odd (expected > 0)' % (ctrl, odd_ctrl))
