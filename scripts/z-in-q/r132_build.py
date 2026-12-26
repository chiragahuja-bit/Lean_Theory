"""Build the candidate 132-variable system (route Z-C7, note N-Z6).

Version 23 runs two native poles (Lemma v23:pole-rule), each in 7 coordinates (A,U,V,L,B,a,b):
  ordinary: (R', d', s') = (c = x155, 7/9, ordinaryS)          pole input b_o = 7c/(9 S_o^2)
  scalar:   (R', d', s') = (R = x86, 7/(9C^2), ScS), C = 193^10 pole input b_s = 7R/(9C^2 ScS^2)
Each is replaced by Brox's two-square test in projective form (4 coordinates s, w, Y, Z):
  w = R' s,   Y^2 = s'^2 + d' w s - d' R',   Z^2 = s'^2 + d' w s - 4 d' R'
(denominators of d' cleared). The norm/S rows defining ordinaryS and ScS are kept.
Usage: python3 -I r132_build.py PATH/quadrics.json OUT.json
"""
import json, sys
d = json.load(open(sys.argv[1])); C = list(d['coordinates']); R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
row = {r['name']: r for r in R}
K = next(int(t['coefficient']) for t in row['scalarPole_p']['terms']
         if sorted(t['monomial']) == sorted([idx['x86'], idx['scalarPole_P']]))
assert K == 9 * 193**20
DROP_ROWS = {'ordinaryPole.p', 'ordinaryPole.q', 'ordinaryPole.x', 'ordinaryPole.uv', 'ordinaryPole.ratio',
             'scalarPole_p', 'scalarPole_q', 'scalarPole_x', 'scalarPole_uv', 'scalarPole_ratio'}
DROP_VARS = ['ordinaryPole_' + v for v in 'PZXUVpq'] + ['scalarPole_' + v for v in 'PZXUVpq']
NEW = ['oT_s', 'oT_w', 'oT_Y', 'oT_Z', 'sT_s', 'sT_w', 'sT_Y', 'sT_Z']
names = [n for n in C if n not in DROP_VARS] + NEW
ni = {n: i+1 for i, n in enumerate(names)}
def T(coef, *vs): return {'parameterPower': 0, 'monomial': sorted(ni[v] for v in vs), 'coefficient': str(coef)}
rows = []
for r in R:
    if r['name'] in DROP_ROWS: continue
    terms = [T(t['coefficient'], *[C[i-1] for i in t['monomial']]) for t in r['terms']]
    for t, src in zip(terms, r['terms']):
        assert not {C[i-1] for i in src['monomial']} & set(DROP_VARS), r['name']
    rows.append({'name': r['name'], 'terms': terms})
# ordinary: d' = 7/9, R' = x155, sigma = ordinaryS; multiply by 9
rows += [
 {'name': 'twoSquare.ordinary.w', 'terms': [T(1, 'oT_w'), T(-1, 'x155', 'oT_s')]},
 {'name': 'twoSquare.ordinary.Y', 'terms': [T(9, 'oT_Y', 'oT_Y'), T(-9, 'ordinaryS', 'ordinaryS'), T(-7, 'oT_w', 'oT_s'), T(7, 'x155')]},
 {'name': 'twoSquare.ordinary.Z', 'terms': [T(9, 'oT_Z', 'oT_Z'), T(-9, 'ordinaryS', 'ordinaryS'), T(-7, 'oT_w', 'oT_s'), T(28, 'x155')]},
# scalar: d' = 7/K (K = 9C^2), R' = x86, sigma = ScS; multiply by K
 {'name': 'twoSquare.scalar.w', 'terms': [T(1, 'sT_w'), T(-1, 'x86', 'sT_s')]},
 {'name': 'twoSquare.scalar.Y', 'terms': [T(K, 'sT_Y', 'sT_Y'), T(-K, 'ScS', 'ScS'), T(-7, 'sT_w', 'sT_s'), T(7, 'x86')]},
 {'name': 'twoSquare.scalar.Z', 'terms': [T(K, 'sT_Z', 'sT_Z'), T(-K, 'ScS', 'ScS'), T(-7, 'sT_w', 'sT_s'), T(28, 'x86')]},
]
for r in rows:
    for t in r['terms']: assert len(t['monomial']) <= 2, r['name']
used = {i for r in rows for t in r['terms'] for i in t['monomial']}
assert used == set(range(1, len(names)+1)), [names[i-1] for i in set(range(1, len(names)+1)) - used]
json.dump({'variables': len(names), 'input': 1, 'parameter': d['parameter'], 'coordinates': names, 'residuals': rows,
           'status': 'CANDIDATE: completeness unproved (selection theorem); see notes/z-in-q/N-Z6-route132.md'},
          open(sys.argv[2], 'w'), indent=0)
print('variables', len(names), 'rows', len(rows))
