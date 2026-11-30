#!/usr/bin/env python3
"""WKGUESB fleet driver: emit one prep-case's leaf certificates.

Reads the guarded-search leaf records (wkguesb_guard_leaves.json from
sqrt-crosszero-w1), rebuilds each leaf's mirror jet for the CLOSING disjunct
(negated so that slack > 0 gives `0 < fn x`), and emits one Lean module per
leaf with a unique namespace Wkg140L<k> and final theorem

    leaf_pass : ∀ x ∈ D, <closing-disjunct>   (fn x > 0 form)

D0: fn0 x = -fg(x) > 0   (disjunct 0: 0 < gamma4fgcy-image, fg = azure expr)
D1..D4: sqrt(xb) - sqrt(xa) > 0 (y_a < y_b ordering disjuncts)

usage: python3 -I emit_case.py --case K [--json LEAVES.json] [--limit N] [--outdir DIR]
"""
import os, sys, json, time
from fractions import Fraction as F

_HERE = os.path.dirname(os.path.abspath(__file__))
EMIT = '/Users/zhangzhuo/repos/kepler-conjecture-lean4/lean/scripts/qitnpeaemit'
sys.path.insert(0, _HERE)
sys.path.insert(0, EMIT)

import expr as E
import jet6_v2 as J
import emit_leaf_v2 as EM
from fractions import Fraction

LEAVES_JSON = os.environ.get('WKGUESB_LEAVES_JSON', os.path.join(_HERE, 'wkguesb_guard_leaves.json'))
OUTDIR = os.environ.get('WKGUESB_OUTDIR', os.path.join(_HERE, 'out140'))

def mk_ctx(lo, hi):
    lo = [F(x) for x in lo]; hi = [F(x) for x in hi]
    y = [(a + b) / 2 for a, b in zip(lo, hi)]
    w = [max(yk - a, b - yk) for a, b, yk in zip(lo, hi, y)]
    return J.Ctx(list(lo), list(hi), y, w)

# ---- the five disjuncts of the azure ineqm form (x-space), in search order
def fg_tm():
    MM1, MM2, PI, PI_INV, CONST1, KDEN, SQRT8 = E.MM1, E.MM2, E.PI, E.PI_INV, E.CONST1, E.KDEN, E.SQRT8
    # verbatim from sqrt-crosszero-w1 work/search_wkguesb_guard.py fg()
    C = ('mul', ('mul', ('mul', ('mul', E.N(4), PI), CONST1), SQRT8), ('mul', ('inv', KDEN), PI_INV))
    TERM8 = ('mul', ('mul', ('mul', E.N(8), PI), CONST1), ('mul', SQRT8, ('neg', ('inv', KDEN))))
    t = ('mul', ('neg', E.VOL), E.N(1))
    t = ('add', t, ('mul', ('num', 1), TERM8))
    t = ('add', t, ('mul', E.DIH1, C))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 2))), E.DIH2))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 3))), E.DIH3))
    t = ('add', t, ('mul', E.DIH4, C))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 5))), E.DIH5))
    t = ('add', t, ('mul', E.gchi(('sqrt', ('var', 6))), E.DIH6))
    return t

def sq_tm(a, b):
    return ('sub', ('sqrt', ('var', a)), ('sqrt', ('var', b)))

# closing target (the thing we prove > 0)
CLOSING = {0: ('neg', fg_tm()), 1: sq_tm(3, 2), 2: sq_tm(5, 2), 3: sq_tm(6, 2), 4: sq_tm(4, 1)}

def emit_leaf(rec, k, outdir):
    ctx = mk_ctx(rec['lo'], rec['hi'])
    bld = J.Builder(ctx)
    closer = rec['closer']
    tm = CLOSING[closer]
    t0 = time.time()
    root = bld.build(tm)
    build_s = time.time() - t0
    order = list(bld.memo.values())
    assert order[-1] is root
    slack = J.slack(ctx, root)
    assert slack > 0, (k, closer, float(slack))
    em = EM.Emitter(ctx, order)
    t0 = time.time()
    L = em.emit()
    emit_s = time.time() - t0
    ns = os.environ.get('WKGUESB_NS_PREFIX', 'Wkg140L') + str(k)
    body = '\n'.join(L).replace('Q6N13V2', ns)
    if closer == 0:
        # hoist the canonical f_gamma def-chain into the shared module:
        # drop local fn defs, import + open WkgFGDefs instead.
        body_lines = body.split('\n')
        body_lines = [l for l in body_lines if not l.startswith('noncomputable def fn')]
        body_lines.insert(1, 'import Kepler.Text.TaylorSecond.WkgFGDefs')
        for idx, l in enumerate(body_lines):
            if l == 'open HOL26':
                body_lines.insert(idx + 1, 'open WkgFGDefs')
                break
        body = '\n'.join(body_lines)
    fnroot = em.fn(root)
    T = []
    T.append(f'noncomputable def leafJet : HOL2Jet6 D c wQ {em.fexpr(root)} := {em.jn(root)}')
    T.append('')
    T.append(f'lemma leafJet_slackQ : (leafJet.v).lo - (sum2q6 leafJet + errq6 leafJet / 2) = {EM.qlit(slack)} := by')
    T.append(f'  show ({em.jn(root)}.v).lo - (sum2q6 {em.jn(root)} + errq6 {em.jn(root)} / 2) = {EM.qlit(slack)}')
    T.append(f'  simp only [sum2q6, errq6, QInterval.iabs, Fin.sum_univ_six, '
             + ', '.join(f'wQv{i}' for i in range(6)) + ', '
             + ', '.join([f'{em.jn(root)}_v'] + [f'{em.jn(root)}_g{i}' for i in range(6)]
                         + [f'{em.jn(root)}_eL{a}{b}' for a in range(6) for b in range(a + 1)]) + ']')
    T.append('  norm_num [qB, roundB]')
    T.append('')
    T.append('lemma hslack : 0 < slack6 leafJet := by')
    T.append('  have hq : (0 : ℚ) < (leafJet.v).lo - (sum2q6 leafJet + errq6 leafJet / 2) := by')
    T.append('    rw [leafJet_slackQ]; norm_num')
    T.append('  simp only [slack6]')
    T.append('  exact_mod_cast hq')
    T.append('')
    if closer == 0:
        fgfn = em.fn(root.meta['children'][0])
        T.append(f'/-- Leaf {k} (case-140), disjunct 0: the negated azure f_gamma is')
        T.append('    positive on the leaf box, i.e. the certificate channel for')
        T.append('    `0 < gamma4fgcy` after the route-B x-to-y bridge.  -/')
        T.append(f'theorem leaf_pass : ∀ x ∈ D, {fgfn} x < 0 := by')
        T.append('  intro x hx')
        T.append('  have h := pos_of_slack6 leafJet hseg hw6 hslack x hx')
        T.append(f'  change 0 < -{fgfn} x at h')
        T.append('  linarith')
    else:
        T.append(f'/-- Leaf {k} (case-140), ordering disjunct {closer}:')
        T.append(f'    {fnroot} x > 0, i.e. y{[None,3,5,6,4][closer]} > y{[None,2,2,2,1][closer]}')
        T.append('    after the route-B x-to-y bridge.  -/')
        T.append(f'theorem leaf_pass : ∀ x ∈ D, 0 < {fnroot} x := by')
        T.append('  intro x hx')
        T.append('  have h := pos_of_slack6 leafJet hseg hw6 hslack x hx')
        T.append(f'  change 0 < {fnroot} x at h')
        T.append('  exact h')
    T.append('')
    T.append('#print axioms leaf_pass')
    T.append('')
    T.append(f'end {ns}')
    T.append('end Kepler.Text.TaylorSecond')
    text = body + '\n' + '\n'.join(T) + '\n'
    path = os.path.join(outdir, os.environ.get('WKGUESB_NS_PREFIX', 'Wkg140L') + f'{k}.lean')
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(text)
    nnodes = len(order)
    kinds = {}
    for j in order:
        kinds[j.kind] = kinds.get(j.kind, 0) + 1
    return {'leaf': k, 'closer': closer, 'depth': rec['depth'], 'nodes': nnodes,
            'kinds': kinds, 'lines': text.count('\n'), 'slack_num': float(slack),
            'slack': str(slack), 'build_s': build_s, 'emit_s': emit_s,
            'bytes': len(text.encode()), 'path': path}

def main():
    args = sys.argv[1:]
    limit = int(args[args.index('--limit') + 1]) if '--limit' in args else None
    data = json.load(open(LEAVES_JSON))
    leaves = data['leaves']
    n = len(leaves) if limit is None else min(limit, len(leaves))
    os.makedirs(OUTDIR, exist_ok=True)
    stats = []
    t0 = time.time()
    for k in range(n):
        rec = leaves[k]
        st = emit_leaf(rec, k, OUTDIR)
        stats.append(st)
        if k % 20 == 0 or k == n - 1:
            print(f'[{k+1}/{n}] leaf {st["leaf"]} closer={st["closer"]} nodes={st["nodes"]} '
                  f'lines={st["lines"]} build={st["build_s"]:.2f}s emit={st["emit_s"]:.2f}s', flush=True)
    dt = time.time() - t0
    with open(os.path.join(_HERE, 'emit_stats.json'), 'w') as fh:
        json.dump({'n': n, 'total_s': dt, 'stats': stats}, fh, indent=1)
    import collections
    kinds = collections.Counter()
    for st in stats:
        for kk, v in st['kinds'].items():
            kinds[kk] += v
    print(f'\n== emitted {n} leaves in {dt:.1f}s')
    print('   nodes/leaf avg', sum(s["nodes"] for s in stats) / n)
    print('   lines total', sum(s["lines"] for s in stats),
          ' bytes total', sum(s["bytes"] for s in stats))
    print('   node kinds total', dict(kinds))
    print('   closers', dict(collections.Counter(s["closer"] for s in stats)))
    print('   min slack', min(s["slack_num"] for s in stats))

if __name__ == '__main__':
    main()
