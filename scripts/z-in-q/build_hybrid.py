"""Build the candidate hybrid H133p from the Version 23 quadratic rows (product form).

Candidate only: the rows are quadratic and the count is exact, but whether the zero set still
projects exactly onto Z is NOT shown. See notes/z-in-q/hybrid/README.md.

Version 23 has two native poles. Each tests one number:
  ordinary  D_ord = 7c/(9 S_o^2)          (S_o = ordinaryS, c = x155)
  scalar    D_sc  = 7 x86/(K ScS^2)       (K from the scalarPole rows)
H133p keeps S_o and ScS but runs ONE pole on b_h = mu * D_ord * D_sc with mu = 7/16, i.e.
weight w_h = 7 mu c x86 / K = 49 c x86 / (16 K) and S_h = S_o * ScS. mu lies in 7*Q_2^square, so
b_h keeps the dyadic class 7*square required by Lemma v22:native-pole, and v_2(b_h) >= 4.
The scalar pole's seven variables go; w_h, S_h are added.
"""
import json, sys
src, out = sys.argv[1], sys.argv[2]
d = json.load(open(src)); C = list(d['coordinates']); R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
row = {r['name']: r for r in R}
K = next(int(t['coefficient']) for t in row['scalarPole_p']['terms']
         if sorted(t['monomial']) == sorted([idx['x86'], idx['scalarPole_P']]))
uvK = {tuple(sorted(t['monomial'])): int(t['coefficient']) for t in row['scalarPole_uv']['terms']}
assert uvK[(idx['scalarPole_U'], idx['scalarPole_V'])] == K and uvK[(idx['ScS'], idx['ScS'])] == -K
assert uvK[(idx['x86'],)] == 7
assert K == 9 * 193**20, 'expected K = 9 C^2 with C = 193^10'
DROP_ROWS = {'scalarPole_p', 'scalarPole_q', 'scalarPole_x', 'scalarPole_uv', 'scalarPole_ratio'}
DROP_VARS = ['scalarPole_P', 'scalarPole_Z', 'scalarPole_X', 'scalarPole_U', 'scalarPole_V',
             'scalarPole_p', 'scalarPole_q']
NEW = ['w_h', 'S_h']
names = [n for n in C if n not in DROP_VARS] + NEW
ni = {n: i+1 for i, n in enumerate(names)}
def T(coef, *vs): return {'parameterPower': 0, 'monomial': sorted(ni[v] for v in vs), 'coefficient': str(coef)}
REN = {'x155': 'w_h', 'ordinaryS': 'S_h'}         # only inside the three weight/S rows of the pole
POLE_W = {'ordinaryPole.p', 'ordinaryPole.q', 'ordinaryPole.uv'}
rows = []
for r in R:
    if r['name'] in DROP_ROWS: continue
    ren = REN if r['name'] in POLE_W else {}
    rows.append({'name': r['name'], 'terms': [T(t['coefficient'], *[ren.get(C[i-1], C[i-1]) for i in t['monomial']])
                                              for t in r['terms']]})
rows += [
    {'name': 'hybrid.weight', 'terms': [T(16 * K, 'w_h'), T(-49, 'x155', 'x86')]},   # 16 K w_h = 49 c x86
    {'name': 'hybrid.S', 'terms': [T(1, 'S_h'), T(-1, 'ordinaryS', 'ScS')]},         # S_h = S_o ScS
]
for r in rows:
    for t in r['terms']: assert len(t['monomial']) <= 2, r['name']
used = {i for r in rows for t in r['terms'] for i in t['monomial']}
assert used == set(range(1, len(names)+1))
json.dump({'variables': len(names), 'input': 1, 'parameter': d['parameter'], 'coordinates': names,
           'residuals': rows, 'status': 'CANDIDATE: soundness and completeness unproved'}, open(out, 'w'), indent=0)
print('variables', len(names), 'rows', len(rows), '| K has', len(str(K)), 'digits')
