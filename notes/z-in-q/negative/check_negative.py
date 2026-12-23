"""Reproducibility checks for negative_v23_registers_and_poles.tex.

Usage: python3 -I check_negative.py PATH/TO/research/version23/construction/inputs/quadrics.json

1. Confirms that the row terms used in the hand proofs of Theorem 1 (30 of the 37 listed) exist in Version 23's
   table with the stated monomial (coefficients only need to be nonzero).
2. Reruns the z3 feasibility model for removing each of x155, x156, x157 (expects: unsat).
3. Confirms the arithmetic of the example in the remark after Corollary 5: for X = 1, the prime 131 (= 3 mod 8) divides Y - 1
   exactly once, where Y = 2401 + 105 * 2^20 * X^2.
Treats the input file as data only.
"""
import json, sys
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
rows = {r['name']: {tuple(sorted(t['monomial'])): int(t['coefficient']) for t in r['terms']} for r in R}
def has(row, *names):
    key = tuple(sorted(idx[n] for n in names))
    assert rows[row].get(key, 0) != 0, (row, names)
NEEDED = {
    'sharedT.reference.relation3.0': [(), ('x15',), ('x15', 'x15'), ('x15', 'x17'), ('x15', 'x19')],
    'VG1.a': [('x157', 'x157'), ('x19', 'x19'), ('zGa', 'zGa')],
    'zsum.a': [('x155', 'zGa'), ('zta', 'zta'), ('zha', 'zsa'), ('zha', 'zta')],
    'Lt.a': [('x17', 'tsa'), ('x17', 'zsa'), ('tsa', 'zsa'), ('x18', 'tsb'), ('x18', 'zsb'), ('tsb', 'zsb')],
    'inputerror.b': [('x1', 'nsb'), ('x37', 'nsb'), ('x18',), ('x18', 'rinv'), ('inputerrorb', 'rinv'),
                     ('nsb', 'rinv'), ('inputerrorb',), ('nsb',)],
    'H2d.a': [('x156', 'H2Pa'), ('x157', 'H2Ma'), ('inputerrora', 'inputerrora'), ('inputerrorb', 'inputerrorb')],
    'VG2.a': [('x157', 'x157'), ('H2Ma', 'H2Pa'), ('tFa', 'tFa')],
    'tsum.a': [('x155', 'tFa'), ('tta', 'tta'), ('tha', 'tsa'), ('tha', 'tta')],
}
n = 0
for row, terms in NEEDED.items():
    for t in terms: has(row, *t); n += 1
print('1. row terms used in the proofs: %d found' % n)

import z3
W = {'x155': 1, 'x156': -1, 'x157': -2}
rowsl = [[(int(t['coefficient']), tuple(t['monomial'])) for t in r['terms']] for r in R]
def model(removed, drop):
    keep = {idx[k]: w for k, w in W.items() if k != removed}; rem = {idx[removed]: W[removed]}
    kw = list(keep.values())
    def reach(b):
        S = {0}
        for _ in range(b): S |= {x + y for x in S for y in kw}
        return S
    s = z3.Solver(); e = {}
    for v in range(1, len(C)+1):
        if v not in keep and v not in rem: e[v] = z3.Int('e%d' % v)
    s.add(e[1] == 0)
    for k, r in enumerate(R):
        if r['name'] == drop: continue
        sh = z3.Int('s%d' % k)
        for _, m in rowsl[k]:
            expl = sum(keep.get(v, 0) + rem.get(v, 0) for v in m)
            core = [v for v in m if v in e]
            w = expl + sh + (z3.Sum([e[v] for v in core]) if core else 0)
            s.add(z3.Or([w == x for x in reach(2 - len(core))]))
    return s.check()
for removed, drop in (('x157', 'unit.c_inverse_square'), ('x156', 'unit.c_inverse'), ('x155', 'unit.c_inverse')):
    res = model(removed, drop); print('2. remove %s: %s' % (removed, res)); assert res == z3.unsat

X = 1; Y = 2401 + 105 * 2**20 * X * X
assert (Y - 1) % 131 == 0 and (Y - 1) % (131 * 131) != 0 and 131 % 8 == 3
print('3. X = 1: Y - 1 =', Y - 1, '= 131 *', (Y - 1) // 131, '(131 exactly once, 131 = 3 mod 8)')
