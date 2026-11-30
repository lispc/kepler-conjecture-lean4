#!/usr/bin/env python3
"""Lane wkguesb-scope-pilot-w1: faithful guarded search on an arbitrary
`(prep-TSKAJXY-WKGUESB sym,k)` case box (Phase-2 calibration).

Semantics = search_wkguesb_guard.py (sqrt-crosszero-w1): guarded mirror,
leaf rule = every disjunct builds AND some upper < 0; build failure forces a
split; cap 64; widest-axis midpoint bisection.

usage: python3 -I search_case.py <case> [more cases...]
"""
import sys, re, json, time
from fractions import Fraction as F

HERE = '/tmp/wkguesb-scope-pilot-w1/work'
sys.path.insert(0, HERE)
sys.path.insert(0, '/Users/zhangzhuo/repos/kepler-conjecture-lean4/lean/scripts/qitnpeaemit')
import expr as E
import jet6_v2 as J

HM = F(126, 100)
HP = F(13254, 10000)

def base_box():
    return [[(2 * HP) * (2 * HP), F(201, 100) ** 2, F(4), (2 * HP) * (2 * HP), F(4), F(4)],
            [F(8), (2 * HM) ** 2, (2 * HM) ** 2, F(8), (2 * HM) ** 2, (2 * HM) ** 2]]

LINES = {}
for line in open('/Users/zhangzhuo/repos/kepler-conjecture-lean4/reference/flyspeck/azure/ineqs.txt'):
    m = re.search(r'\(prep-TSKAJXY-WKGUESB sym,(\d+)\):', line)
    if m:
        LINES[int(m.group(1))] = line

def parse_box(k):
    line = LINES[k]
    dom = base_box()
    i = line.index('] (') + 3
    j = line.index('[(#2.0 * #1.3254)')
    chain = line[i:j]
    toks = re.findall(r'(bisect_left|bisect_right|frac_left|frac_right) (\d+) (#[\d.]+)', chain)
    for name, idx, rtxt in reversed(toks):
        kk = int(idx); r = F(rtxt[1:])
        a, b = dom[0][kk], dom[1][kk]
        mid = (a + b) / 2
        if name == 'bisect_left':   dom[1][kk] = mid
        elif name == 'bisect_right': dom[0][kk] = mid
        elif name == 'frac_left':   dom[1][kk] = a + (b - a) * r
        elif name == 'frac_right':  dom[0][kk] = a + (b - a) * r
    return dom

MM1, MM2, PI, PI_INV, CONST1, KDEN, SQRT8 = E.MM1, E.MM2, E.PI, E.PI_INV, E.CONST1, E.KDEN, E.SQRT8
C = ('mul', ('mul', ('mul', ('mul', E.N(4), PI), CONST1), SQRT8), ('mul', ('inv', KDEN), PI_INV))
TERM8 = ('mul', ('mul', ('mul', E.N(8), PI), CONST1), ('mul', SQRT8, ('neg', ('inv', KDEN))))

def fg():
    t = ('mul', ('neg', E.VOL), E.N(1))
    t = ('add', t, ('mul', ('num', 1), TERM8))
    t = ('add', t, ('mul', E.DIH1, C))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 2))), E.DIH2))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 3))), E.DIH3))
    t = ('add', t, ('mul', E.DIH4, C))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 5))), E.DIH5))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 6))), E.DIH6))
    return t

def sq(a, b):
    return ('sub', ('sqrt', ('var', a)), ('sqrt', ('var', b)))

DISJ = [fg(), sq(2, 3), sq(2, 5), sq(2, 6), sq(1, 4)]

def mk_ctx(lo, hi):
    y = [(a + b) / 2 for a, b in zip(lo, hi)]
    w = [max(yk - a, b - yk) for a, b, yk in zip(lo, hi, y)]
    return J.Ctx(list(lo), list(hi), y, w)

B_CACHE = {}
def channel(tm, ctx):
    key = id(tm)
    if key not in B_CACHE:
        B_CACHE[key] = J.Builder(ctx)
    return B_CACHE[key].build(tm)

def eval_cell(lo, hi):
    ctx = mk_ctx(lo, hi)
    B_CACHE.clear()
    ups, failed = [], []
    for idx, tm in enumerate(DISJ):
        try:
            Jf = channel(tm, ctx)
        except (J.SqrtCrossZero, J.InvCrossZero, AssertionError):
            ups.append(None)
            failed.append(idx)
            continue
        u = Jf.v.hi + ctx.sum2q(Jf) + ctx.errq(Jf) / 2
        ups.append(u)
    if failed:
        return 'buildfail', ups, failed
    for idx, u in enumerate(ups):
        if u < 0:
            return 'pass', ups, idx
    return 'inconcl', ups, None

def widest(lo, hi):
    ws = [(b - a) for a, b in zip(lo, hi)]
    return max(range(6), key=lambda i: ws[i])

def search(k, max_depth=64):
    t0 = time.time()
    dom = parse_box(k)
    STATS = {'cells': 0, 'guard_splits': 0, 'inconcl_splits': 0,
             'hist': {0: 0, 1: 0, 2: 0, 3: 0, 4: 0}}
    LEAVES = []
    st, ups, closer = eval_cell(dom[0], dom[1])
    print(f'case-{k} root status: {st}', flush=True)
    stack = [(dom[0], dom[1], 0)]
    leaves = 0; maxd = 0; unclosed = 0
    while stack and leaves < 60000:
        lo, hi, d = stack.pop()
        maxd = max(maxd, d)
        st, ups, closer = eval_cell(lo, hi)
        STATS['cells'] += 1
        if st == 'pass':
            leaves += 1
            STATS['hist'][closer] += 1
            LEAVES.append({'depth': d, 'lo': [str(x) for x in lo], 'hi': [str(x) for x in hi],
                           'closer': closer, 'upper': str(ups[closer])})
            continue
        if d >= max_depth:
            leaves += 1
            unclosed += 1
            print(f'  UNCLOSED({st}) at depth {d}', flush=True)
            continue
        if st == 'buildfail':
            STATS['guard_splits'] += 1
        else:
            STATS['inconcl_splits'] += 1
        jj = widest(lo, hi)
        mid = (lo[jj] + hi[jj]) / 2
        h1 = list(hi); h1[jj] = mid
        l2 = list(lo); l2[jj] = mid
        stack.append((l2, list(hi), d + 1))
        stack.append((list(lo), h1, d + 1))
    dt = time.time() - t0
    print(f'== case-{k}: leaves={leaves} maxdepth={maxd} unclosed={unclosed} time={dt:.0f}s')
    print('   stats:', json.dumps(STATS), flush=True)
    with open(f'{HERE}/case{k}_leaves.json', 'w') as fh:
        json.dump({'case': k, 'leaves': LEAVES, 'stats': STATS, 'leaves_n': leaves,
                   'maxdepth': maxd, 'unclosed': unclosed, 'seconds': dt}, fh)
    return dt, leaves, unclosed

if __name__ == '__main__':
    for k in map(int, sys.argv[1:]):
        search(k)
