import json, sys
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
def fmt(r, maxc=40):
    out = []
    for t in r['terms']:
        c = t['coefficient']; c = c if len(c) < maxc else c[:8]+'…(%dd)' % len(c)
        m = '*'.join(C[i-1] for i in t['monomial']) or '1'
        out.append('%s*%s' % (c, m))
    return ' + '.join(out)
sel = sys.argv[2:]
for k, r in enumerate(R):
    if not sel or any(r['name'].startswith(s) for s in sel):
        print('[%d] %s (%d terms): %s' % (k, r['name'], len(r['terms']), fmt(r)[:700]))
