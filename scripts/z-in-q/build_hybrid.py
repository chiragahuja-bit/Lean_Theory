"""Build the candidate hybrid system H133 from the Version 23 quadratic rows.

Candidate only: the rows are quadratic and the count is exact, but whether the zero set still
projects exactly onto Z is NOT shown. See notes/z-in-q/hybrid/README.md.

Change: replace the two native poles Pole(c, W) and Pole(K*x86, ScW) by one pole Pole(c*x86, Psi)
with Psi = W*(1 + ScW) in Q(sqrt2).
"""
import json, sys
from fractions import Fraction
src, out = sys.argv[1], sys.argv[2]
d = json.load(open(src)); C = list(d['coordinates']); R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
DROP_ROWS = {'ScNorm', 'ScS', 'scalarPole_p', 'scalarPole_q', 'scalarPole_x', 'scalarPole_uv',
             'scalarPole_ratio'}
DROP_VARS = ['ScNorm', 'ScS', 'scalarPole_P', 'scalarPole_Z', 'scalarPole_X', 'scalarPole_U',
             'scalarPole_V', 'scalarPole_p', 'scalarPole_q']
NEW = ['cw', 'iw', 'Psia', 'Psib']
# rinv * x86 = K_r  (row Rinv), so 1/x86 = rinv / K_r
K_r = next(-int(t['coefficient']) for r in R if r['name'] == 'Rinv' for t in r['terms'] if t['monomial'] == [])
names = [n for n in C if n not in DROP_VARS] + NEW
new_idx = {n: i+1 for i, n in enumerate(names)}
def T(coef, *vs): return {'parameterPower': 0, 'monomial': sorted(new_idx[v] for v in vs), 'coefficient': str(coef)}
# in the ordinary pole rows: x150,x151 -> Psia,Psib ; x155 -> cw ; x156 -> iw
POLE = {'ordinaryPole.norm', 'ordinaryPole.s', 'ordinaryPole.p', 'ordinaryPole.q', 'ordinaryPole.uv'}
REN = {'x150': 'Psia', 'x151': 'Psib', 'x155': 'cw', 'x156': 'iw'}
rows = []
for r in R:
    if r['name'] in DROP_ROWS: continue
    ren = REN if r['name'] in POLE else {}
    terms = []
    for t in r['terms']:
        vs = [ren.get(C[i-1], C[i-1]) for i in t['monomial']]
        assert not set(vs) & set(DROP_VARS), r['name']
        terms.append(T(t['coefficient'], *vs))
    rows.append({'name': r['name'], 'terms': terms})
rows += [
    {'name': 'hybrid.weight', 'terms': [T(1, 'cw'), T(-1, 'x155', 'x86')]},           # cw = c*x86
    {'name': 'hybrid.inverse_weight', 'terms': [T(K_r, 'iw'), T(-1, 'x156', 'rinv')]}, # iw = 1/(c*x86)
    # Psi = W*(1+ScW) in Q(sqrt2): (a+b r)(c+d r) = (ac+2bd) + (ad+bc) r
    {'name': 'hybrid.Psi.a', 'terms': [T(1, 'Psia'), T(-1, 'x150'), T(-1, 'x150', 'ScWa'), T(-2, 'x151', 'ScWb')]},
    {'name': 'hybrid.Psi.b', 'terms': [T(1, 'Psib'), T(-1, 'x151'), T(-1, 'x150', 'ScWb'), T(-1, 'x151', 'ScWa')]},
]
for r in rows:
    for t in r['terms']: assert len(t['monomial']) <= 2, r['name']
used = {i for r in rows for t in r['terms'] for i in t['monomial']}
assert used == set(range(1, len(names)+1)), sorted(set(range(1, len(names)+1)) - used)
json.dump({'variables': len(names), 'input': 1, 'parameter': d['parameter'], 'coordinates': names,
           'residuals': rows, 'status': 'CANDIDATE: soundness and completeness unproved'},
          open(out, 'w'), indent=0)
print('variables', len(names), 'rows', len(rows), 'K_r digits', len(str(K_r)))
