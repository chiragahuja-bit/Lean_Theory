# Duplicate / dependency detector with single-row and paired (.a/.b) definitions.
import json, sys, random, collections, z3
P = (1 << 61) - 1
inv = lambda a: pow(a % P, P - 2, P)
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
UNITS = {idx[n] for n in ('x155', 'x156', 'x157')}
rows = [[(int(t['coefficient']), tuple(t['monomial'])) for t in r['terms']] for r in R]
names = [r['name'] for r in R]
def lin_only(k, vs):
    """every term of row k contains at most one var of vs, with exponent 1"""
    for _, m in rows[k]:
        hit = [u for u in m if u in vs]
        if len(hit) > 1: return False
    return all(any(u in vs for _, m in rows[k] for u in m) for _ in [0]) and \
           all(any(v in m for _, m in rows[k]) for v in vs)
units = [(k,) for k in range(len(R))]
groups = collections.defaultdict(list)
for k, n in enumerate(names):
    if n.endswith('.a') or n.endswith('.b'): groups[n[:-2]].append(k)
defs = []   # (rows tuple, vars tuple)
for k in range(len(R)):
    for v in {u for _, m in rows[k] for u in m} - UNITS - {1}:
        if lin_only(k, {v}): defs.append(((k,), (v,)))
for g, ks in groups.items():
    if len(ks) != 2: continue
    vs_all = ({u for _, m in rows[ks[0]] for u in m} & {u for _, m in rows[ks[1]] for u in m}) - UNITS - {1}
    vs_all = sorted(vs_all)
    for i, a in enumerate(vs_all):
        for b in vs_all[i+1:]:
            if lin_only(ks[0], {a, b}) and lin_only(ks[1], {a, b}): defs.append((tuple(ks), (a, b)))
opt = z3.Optimize(); lvl = {v: z3.Int('L%d' % v) for v in range(1, len(C)+1)}
pk = [z3.Bool('d%d' % i) for i in range(len(defs))]
byrow = collections.defaultdict(list); byvar = collections.defaultdict(list)
for i, (ks, vs) in enumerate(defs):
    for k in ks: byrow[k].append(pk[i])
    for v in vs: byvar[v].append(pk[i])
    others = {u for k in ks for _, m in rows[k] for u in m} - set(vs) - UNITS
    for u in others:
        for v in vs: opt.add(z3.Implies(pk[i], lvl[v] > lvl[u]))
for L in list(byrow.values()) + list(byvar.values()):
    if len(L) > 1: opt.add(z3.AtMost(*L, 1))
opt.maximize(z3.Sum([z3.If(p, len(defs[i][1]), 0) for i, p in enumerate(pk)]))
assert opt.check() == z3.sat; M = opt.model()
chosen = [defs[i] for i, p in enumerate(pk) if z3.is_true(M.eval(p))]
chosen.sort(key=lambda kv: min(M.eval(lvl[v]).as_long() for v in kv[1]))
definedv = {v for _, vs in chosen for v in vs}
usedrows = {k for ks, _ in chosen for k in ks}
free = [v for v in range(1, len(C)+1) if v not in definedv]
print('registers: %d | free witnesses: %d (incl. input x1 and c, 1/c, 1/c^2)' % (len(definedv), len(free)))
cons = [names[k] for k in range(len(R)) if k not in usedrows]
print('constraint rows (%d):' % len(cons), cons)
print('free witnesses:', [C[v-1] for v in free])
def evaluate(seed):
    rnd = random.Random(seed); val = {}
    c = rnd.randrange(2, P); val[idx['x155']] = c; val[idx['x156']] = inv(c); val[idx['x157']] = inv(c*c)
    for v in free: val.setdefault(v, rnd.randrange(1, P))
    for ks, vs in chosen:
        # each row: sum_j coef_j(v_j) * v_j + rest = 0, linear in vs
        A = []; bvec = []
        for k in ks:
            co = {v: 0 for v in vs}; rest = 0
            for cc, m in rows[k]:
                hv = [u for u in m if u in vs]
                t = cc
                for u in m:
                    if u not in vs: t = t * val[u] % P
                if hv: co[hv[0]] = (co[hv[0]] + t) % P
                else: rest = (rest + t) % P
            A.append([co[v] for v in vs]); bvec.append(-rest % P)
        if len(vs) == 1: val[vs[0]] = bvec[0] * inv(A[0][0]) % P
        else:
            (a, b), (c2, d2) = A; det = (a*d2 - b*c2) % P; di = inv(det)
            val[vs[0]] = (bvec[0]*d2 - b*bvec[1]) * di % P; val[vs[1]] = (a*bvec[1] - c2*bvec[0]) * di % P
    return val
vals = [evaluate(s) for s in range(5)]
regs = [v for _, vs in chosen for v in vs] + [v for v in free if v not in UNITS]
dups = 0
for j in range(-4, 5):
    seen = {}
    for v in regs:
        vec = [val[v] * pow(val[idx['x155']], j % (P-1), P) % P for val in vals]
        if vec[0] == 0: continue
        key = tuple(x * inv(vec[0]) % P for x in vec)
        if key in seen: print('DUPLICATE (const * c^%d): %s ~ %s' % (j, C[seen[key]-1], C[v-1])); dups += 1
        else: seen[key] = v
print('duplicates found:', dups)
