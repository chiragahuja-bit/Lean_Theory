import json, sys, z3
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
idx = {n: i+1 for i, n in enumerate(C)}
W = {'x155': 1, 'x156': -1, 'x157': -2}
def run(removed, drop_rows):
    keep = {idx[n]: w for n, w in W.items() if n != removed}
    rem = {idx[removed]: W[removed]}
    s_ = z3.Solver(); e = {}
    for v in range(1, len(C)+1):
        if v in keep or v in rem: continue
        e[v] = z3.Int('e%d' % v); s_.add(e[v] >= -8, e[v] <= 8)
    s_.add(e[1] == 0)
    # multipliers available: products of kept scale vars of total degree <= budget
    kw = list(keep.values())
    def reach(b):
        S = {0}
        for _ in range(b): S |= {x + y for x in S for y in kw}
        return sorted(S)
    for k, r in enumerate(R):
        if r['name'] in drop_rows: continue
        sh = z3.Int('s%d' % k); s_.add(sh >= -16, sh <= 16); cons = []
        for t in r['terms']:
            expl = 0; core = []
            for v in t['monomial']:
                if v in keep: expl += keep[v]
                elif v in rem: expl += rem[v]
                else: core.append(v)
            w = expl + sh + (z3.Sum([e[v] for v in core]) if core else 0)
            cons.append(z3.Or([w == x for x in reach(2 - len(core))]))
        s_.assert_and_track(z3.And(cons), z3.Bool('row_%d_%s' % (k, r['name'])))
    res = s_.check(); print('remove', removed, '->', res)
    if res == z3.unsat: print('   core:', [str(p) for p in s_.unsat_core()])
    else:
        m = s_.model(); print('   nonzero:', {C[v-1]: m[e[v]].as_long() for v in e if m[e[v]].as_long()})
run('x157', {'unit.c_inverse_square'})
run('x156', {'unit.c_inverse'})          # keep c and 1/c^2 (need c*c*x157 = 1 instead; row changes)
run('x155', {'unit.c_inverse'})
