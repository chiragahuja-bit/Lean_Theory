import json, sys, collections
from fractions import Fraction
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
INPUT = 1
def roles(r):
    lin = collections.defaultdict(Fraction); nonlin = set()
    for t in r['terms']:
        m = t['monomial']
        if len(m) == 1: lin[m[0]] += Fraction(t['coefficient'])
        else: nonlin.update(m)
    return lin, nonlin
info = [roles(r) for r in R]
# A: v appears in some row purely as constant*v (not in its nonlinear part), and in every other row only linearly
A = []
for v in range(2, len(C)+1):
    rows = [k for k,(l,n) in enumerate(info) if v in l or v in n]
    defrows = [k for k in rows if v in info[k][0] and info[k][0][v] != 0 and v not in info[k][1]]
    others_nonlin = [k for k in rows if v in info[k][1]]
    if defrows and not others_nonlin:
        A.append((C[v-1], [R[k]['name'] for k in defrows], len(rows)))
print('Fully linear variables (substitutable, keep quadratic):', len(A))
for a in A: print('  ', a)
# B: v appears in exactly two rows, linear in one (definition) and the other only linear too -> same as A. 
# C: v appears nonlinearly only through products with the same partner u everywhere -> could be replaced by w=u*v?
pairs = collections.defaultdict(set)
for k, r in enumerate(R):
    for t in r['terms']:
        m = t['monomial']
        if len(m) == 2:
            a, b = m; pairs[a].add((k, b)); pairs[b].add((k, a))
B = []
for v in range(2, len(C)+1):
    partners = {p for (_, p) in pairs[v]}
    rows_lin = [k for k,(l,n) in enumerate(info) if v in l]
    if len(partners) == 1 and not rows_lin:
        B.append((C[v-1], C[list(partners)[0]-1], sorted({R[k]['name'] for k,_ in pairs[v]})))
print('Variables only ever multiplied by one fixed partner, never alone:', len(B))
for b in B: print('  ', b)
