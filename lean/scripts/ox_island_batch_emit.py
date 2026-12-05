#!/usr/bin/env python3
"""ox-island-batch — reproducible generator for the n1_i30 island batch terminal.

Four subcommands, all deterministic (zero randomness; rational arithmetic only):

  tree   Replay the HOL-rule best2 split tree of one debt, recording every PASS
         leaf's rational y-box (requires the read-only kit copy, `--kit`).
  emit   Rebuild the pi4 449-node jet DAG on each selected leaf box, emit the
         island `Data<tag>.lean` + `Leaf<tag>.lean` modules, the landed-side
         `Facts<N>.lean` (endpoint inequalities, width nonnegativity, vocabulary,
         `NLCtx` via the generic `mkCtx`) and the batch terminal `Term<N>.lean`
         (one `island_validA` application per leaf).
  analyze  Build the pilot-policy DAG on every replayed leaf and record node
         count / structure signature / kit slack / build status.
  select Pick the nested N=10/50/100 sets from the analysed leaves, restricted
         to the uniform 449-node class (same op/operand structure as
         `Kepler/OxIsland/FastData.lean`'s `cert_c00_pi4`), always containing the
         tightest and the shallowest eligible leaf.

The kit (`emit_generic.py`, `emit_ox_leaf.py`, `kit/`) is a read-only copy of the
ox-valuedag-pilot-w1 / ox-leaf-checker-cost-w1 probing assets; pass its
directory with `--kit`.  Nothing in this script writes outside `--outdir` /
`--out`.
"""
import argparse
import json
import math
import os
import sys
from fractions import Fraction as F
from multiprocessing import Pool, get_context

DIG = 30


# --------------------------------------------------------------------------
# split tree (HOL construct_certificate0 rule: split widest x axis at midpoint)
# --------------------------------------------------------------------------
def sqrt_down(q, dig=DIG):
    q = F(q)
    if q <= 0:
        return F(0)
    n, d = q.numerator, q.denominator
    k = math.isqrt(n * 10 ** (2 * dig) // d)
    while (k + 1) * (k + 1) * d <= n * 10 ** (2 * dig):
        k += 1
    while k * k * d > n * 10 ** (2 * dig):
        k -= 1
    return F(k, 10 ** dig)


def sqrt_up(q, dig=DIG):
    q = F(q)
    n, d = q.numerator, q.denominator
    N = n * 10 ** (2 * dig)
    k = math.isqrt(N // d)
    while k * k * d < N:
        k += 1
    return F(k, 10 ** dig)


def split_box(xbox):
    widths = [b - a for a, b in xbox]
    j = 0
    for i in range(1, 6):
        if widths[i] > widths[j]:
            j = i
    a, b = xbox[j]
    m = (a + b) / 2
    left = list(xbox); left[j] = (a, m)
    right = list(xbox); right[j] = (m, b)
    return int(j), tuple(left), tuple(right)


def max_width(xbox):
    return max(b - a for a, b in xbox)


_TREE = {'E': None, 'debt': 'n1_i30'}


def _init_tree(kit_dir, debt):
    sys.path.insert(0, kit_dir)
    sys.path.insert(0, os.path.join(kit_dir, 'kit'))
    import emit_generic
    _TREE['E'] = emit_generic
    _TREE['debt'] = debt


def _tree_item(item):
    E = _TREE['E']
    xbox, d = item
    spec = dict(E.SPECS[_TREE['debt']])
    lo = [sqrt_down(a) for a, b in xbox]
    hi = [sqrt_up(b) for a, b in xbox]
    r = E.check(lo, hi, spec, 'best2')
    return {'xbox': [[str(a), str(b)] for a, b in xbox],
            'ybox': [[str(a), str(b)] for a, b in zip(lo, hi)],
            'depth': d, 'status': r['status'], 'slack': str(r['slack']),
            'repr': r.get('repr')}


def run_tree(kit_dir, debt, max_leaves, workers, out_path):
    _init_tree(kit_dir, debt)
    E = _TREE['E']
    xbox0 = tuple((b[0] * b[0], b[1] * b[1]) for b in E.BOXES[debt])
    frontier = [(xbox0, 0)]
    passes, depth = [], 0
    with get_context('fork').Pool(workers) as pool:
        while frontier and depth <= 60:
            res = pool.map(_tree_item, frontier, chunksize=2)
            nxt = []
            for (xbox, d), r in zip(frontier, res):
                if r['status'] == 'PASS':
                    passes.append(r)
                    continue
                if d + 1 > 200 or max_width(xbox) < F(1, 10 ** 10):
                    continue
                _, a, b = split_box(xbox)
                nxt.append((a, d + 1)); nxt.append((b, d + 1))
            if len(passes) >= max_leaves:
                break
            frontier = nxt
            depth += 1
    with open(out_path, 'w') as fh:
        json.dump({'n_pass': len(passes), 'leaves': passes}, fh)
    print('tree: %d PASS leaves -> %s' % (len(passes), out_path))


# --------------------------------------------------------------------------
# pi4 DAG construction (three repr policies)
# --------------------------------------------------------------------------
class Kit(object):
    def __init__(self, kit_dir):
        sys.path.insert(0, kit_dir)
        sys.path.insert(0, os.path.join(kit_dir, 'kit'))
        import emit_generic
        import emit_ox_leaf
        import emit_gamma4
        self.E = emit_generic
        self.O = emit_ox_leaf
        self.G = emit_gamma4

    def needs(self):
        O, E = self.O, self.E
        need = set(O.TERM_P) | {O.IDENT}
        for p in O.SOL_P:
            need.add(p); need.add(E.rot2(p)); need.add(E.rot3(p))
        return need

    def t_ivs(self, lo, hi):
        O, E = self.O, self.E
        y = [('var', i + 1) for i in range(6)]
        D = O.euler_D(y)
        return {p: E._ival(O.dih_plain(y, p, D)[1], lo, hi) for p in self.needs()}

    def build(self, lo, hi, policy):
        E, O, G = self.E, self.O, self.G
        lo = [F(x) for x in lo]
        hi = [F(x) for x in hi]
        kinds = [E.lmfun_kind(lo[i], hi[i]) for i in range(6)]
        if any(k == 'straddle' for k in kinds):
            return {'status': 'lmstraddle'}
        try:
            tivs = self.t_ivs(lo, hi)
        except AssertionError:
            return {'status': 'guard_t'}
        if policy == 'pilot':
            reprs = {}
            for p, t in tivs.items():
                if t.lo > 1:
                    reprs[p] = 'shift_hi'
                elif t.lo < -1 or t.hi > 1:
                    reprs[p] = 'shift_lo'
                else:
                    reprs[p] = 'plain'
        elif policy == 'auto':
            reprs = {p: E.choose_repr(t) for p, t in tivs.items()}
        else:
            raise ValueError(policy)
        spec = dict(E.SPECS['n1_i30'])
        spec['repr'] = reprs
        ctx = G.mk_ctx(lo, hi)
        bld = G.Builder(ctx)
        try:
            root = bld.build(O.build_F([('var', i + 1) for i in range(6)], spec, kinds, 'pi4'))
        except AssertionError as ex:
            return {'status': 'guard_build', 'msg': str(ex)[:120]}
        order = list(bld.memo.values())
        idx_of = {id(j): i + 1 for i, j in enumerate(order)}
        nodes = [(0, 0, 0, G.qrs(0), 'dZero', 'dZero', 'dZero', 'dZeroJet 6')]
        for j in order:
            nodes.append(G.node_of_jet(j, idx_of, 0))
        return {'status': 'ok', 'nodes': nodes, 'slack': O.J.slack(ctx, root),
                'reprs': reprs}

    def sig(self, nodes):
        return '|'.join('%d,%d,%d' % (n[0], n[1], n[2]) for n in nodes)

    def c00_box(self):
        return ([F('63/25'), F(2), F(2), F('26181/10000'), F(2), F(2)],
                [F(2528188217132972874895397515917, 10**30),
                 F(252012723048113187915685354403, 125*10**27),
                 F(252012723048113187915685354403, 125*10**27),
                 F(656578292527821848640560976769, 250*10**27),
                 F(252012723048113187915685354403, 125*10**27),
                 F(252012723048113187915685354403, 125*10**27)])


# --------------------------------------------------------------------------
# emission
# --------------------------------------------------------------------------
HEADER = '-- GENERATED by lean/scripts/ox_island_batch_emit.py -- do not edit.\n'


def qr_lit(frac):
    q = F(frac)
    return '\u27e8(%d : Int), %d\u27e9' % (q.numerator, q.denominator - 1)


def fv6_lit(vals):
    return 'OxI.fv6 [' + ', '.join(qr_lit(v) for v in vals) + ']'


def node_lit(node):
    op, a, b, p0, p1, p2, p3, lit = node
    if op == 0:
        return 'OxI.mkc ' + p0
    if op == 6:
        return 'OxI.mks %d %s %s %s %s' % (a, p0, p1, p2, p3)
    if op == 7:
        return 'OxI.mk7 %d' % a
    return 'OxI.mk2 %d %d %d' % (op, a, b)


def emit_data(outdir, tag, lo, hi, cert, leaf):
    cq = [(a + b) / 2 for a, b in zip(lo, hi)]
    wq = [(b - a) / 2 for a, b in zip(lo, hi)]
    with open(os.path.join(outdir, 'Data%s.lean' % tag), 'w') as fh:
        fh.write(HEADER)
        fh.write('-- Real n1_i30 leaf %s: tree depth %d, kit best2 slack %s, %d nodes.\n'
                 % (tag, leaf['depth'], leaf['slack'], len(cert['nodes'])))
        fh.write('import Kepler.OxIsland.FastData\n\n')
        fh.write('namespace Kepler.OxIslandBatch\n\n')
        fh.write('set_option autoImplicit false\n')
        fh.write('set_option maxRecDepth 100000\n')
        fh.write('set_option maxHeartbeats 0\n\n')
        for nm, vals in (('Lo', lo), ('Hi', hi), ('Cq', cq), ('Wq', wq)):
            fh.write('def %s%s : Fin 6 \u2192 OxI.QR := %s\n' % (tag, nm, fv6_lit(vals)))
        fh.write('\ndef %sNodes : List (OxI.NNode 6) := [\n' % tag)
        lits = [node_lit(n) for n in cert['nodes']]
        for i in range(0, len(lits), 8):
            fh.write('  ' + ', '.join(lits[i:i + 8]) + ',\n')
        fh.write(']\n\n')
        fh.write('def %sCert : OxI.NLICert 6 := '
                 '\u27e8%sLo, %sHi, %sCq, %sWq, %sNodes\u27e9\n\n'
                 % (tag, tag, tag, tag, tag, tag))
        fh.write('end Kepler.OxIslandBatch\n')


def emit_leaf(outdir, tag):
    with open(os.path.join(outdir, 'Leaf%s.lean' % tag), 'w') as fh:
        fh.write(HEADER)
        fh.write('import Kepler.OxIsland.Batch.Data%s\n\n' % tag)
        fh.write('namespace Kepler.OxIslandBatch\n\n')
        fh.write('set_option autoImplicit false\n')
        fh.write('set_option maxRecDepth 100000\n')
        fh.write('set_option maxHeartbeats 0\n\n')
        fh.write('-- Island-only kernel decision: %s (no landed import).\n' % tag)
        fh.write('theorem leaf_%s : OxI.pCheckFuseTPS OxI.lit7P '
                 '(OxI.wOf %sCert) %sCert = true := by\n  decide +kernel\n\n'
                 % (tag, tag, tag))
        fh.write('#print axioms leaf_%s\n\n' % tag)
        fh.write('end Kepler.OxIslandBatch\n')


EP_FACTS = (
    ('hlo', '(({c}.lo i).toQ : \u211d) \u2264 (({c}.cq i).toQ : \u211d)',
     '(({c}.lo i).toQ \u2264 ({c}.cq i).toQ)'),
    ('hhi', '(({c}.cq i).toQ : \u211d) \u2264 (({c}.hi i).toQ : \u211d)',
     '(({c}.cq i).toQ \u2264 ({c}.hi i).toQ)'),
    ('hwlo', '(({c}.cq i).toQ : \u211d) - (({c}.lo i).toQ : \u211d) \u2264 (({c}.wq i).toQ : \u211d)',
     '(({c}.cq i).toQ - ({c}.lo i).toQ \u2264 ({c}.wq i).toQ)'),
    ('hwhi', '(({c}.hi i).toQ : \u211d) - (({c}.cq i).toQ : \u211d) \u2264 (({c}.wq i).toQ : \u211d)',
     '(({c}.hi i).toQ - ({c}.cq i).toQ \u2264 ({c}.wq i).toQ)'),
)


def emit_facts(outdir, tags, n):
    with open(os.path.join(outdir, 'Facts%d.lean' % n), 'w') as fh:
        fh.write(HEADER)
        fh.write('-- Landed-side per-leaf data/facts for the %d-leaf batch.\n' % n)
        fh.write('import Kepler.OxIsland.Batch.Support\n')
        for tag in tags:
            fh.write('import Kepler.OxIsland.Batch.Data%s\n' % tag)
        fh.write('\nnamespace Kepler.OxIslandBatch\n\n')
        for o in ('open Kepler.Text.TaylorSecond\n'
                  'open Kepler.Text.TaylorSecond.NLI6\n'
                  'open Kepler.Text.TaylorSecond.Wt0Jet (QR.toQ)\n'
                  'open Kepler.Text.TaylorCert\n'
                  'open Kepler.Text.TaylorCert.Packed\n'
                  'open Kepler.Text.TaylorCert.NliKit\n'
                  'open Kepler.Text.TaylorCert.S1Trace (s1TagOK)\n'
                  'open Kepler.OxIslandBridge\n').splitlines():
            fh.write(o + '\n')
        fh.write('\nset_option autoImplicit false\n')
        fh.write('set_option maxRecDepth 100000\n')
        fh.write('set_option maxHeartbeats 0\n\n')
        for tag in tags:
            c = '(tNLICert %sCert)' % tag
            fh.write('/-! ## %s -/\n\n' % tag)
            for name, goal_r, hyp_q in EP_FACTS:
                fh.write('theorem %s_%s : \u2200 i, %s := by\n' % (tag, name, goal_r.format(c=c)))
                fh.write('  intro i\n')
                fh.write('  have h : %s := by\n' % hyp_q.format(c=c))
                fh.write('    fin_cases i <;> decide +kernel\n')
                fh.write('  exact_mod_cast h\n\n')
            fh.write('theorem %s_wqNonneg : \u2200 i, 0 \u2264 %s.wq i).toQ := by\n'
                     % (tag, c) if False else
                     'theorem %s_wqNonneg : \u2200 i, 0 \u2264 (%s.wq i).toQ := by\n' % (tag, c))
            fh.write('  intro i\n')
            fh.write('  fin_cases i <;> norm_num [tNLICert, tQR, %sCert, %sWq, '
                     'OxI.fv6, QR.toQ]\n\n' % (tag, tag))
            fh.write('theorem %s_vocab : \u2200 nd \u2208 %s.nodes, '
                     's1TagOK nd = true \u2228 nd.op = 7 \u2228 nd.op = 11 := by\n'
                     % (tag, c))
            fh.write('  decide +kernel\n\n')
            fh.write('noncomputable def %sCtx : NLCtx %s :=\n' % (tag, c))
            fh.write('  mkCtx %s %s_hlo %s_hhi %s_hwlo %s_hwhi\n\n'
                     % (c, tag, tag, tag, tag))
        fh.write('end Kepler.OxIslandBatch\n')


def emit_term(outdir, tags, n):
    with open(os.path.join(outdir, 'Term%d.lean' % n), 'w') as fh:
        fh.write(HEADER)
        fh.write('-- Batch terminal: %d island leaves -> landed `ValidA`.\n' % n)
        fh.write('import Kepler.OxIsland.Batch.Support\n')
        fh.write('import Kepler.OxIsland.Batch.Facts%d\n' % n)
        for tag in tags:
            fh.write('import Kepler.OxIsland.Batch.Leaf%s\n' % tag)
        fh.write('\nnamespace Kepler.OxIslandBatch\n\n')
        for o in ('open Kepler.OxIslandBridge\n'
                  'open Kepler.Text.TaylorSecond\n'
                  'open Kepler.Text.TaylorSecond.Wt0Jet\n'
                  'open Kepler.Text.TaylorSecond.NLI6\n'
                  'open Kepler.Text.TaylorCert\n'
                  'open Kepler.Text.TaylorCert.Packed\n'
                  'open Kepler.Text.TaylorCert.NliKit\n'
                  'open Kepler.Text.TaylorCert.QitnpeaTerm\n'
                  'open Kepler.Text.TaylorCert.S1Trace\n').splitlines():
            fh.write(o + '\n')
        fh.write('\nset_option autoImplicit false\n')
        fh.write('set_option maxRecDepth 100000\n')
        fh.write('set_option maxHeartbeats 0\n\n')
        for tag in tags:
            c = '(tNLICert %sCert)' % tag
            fh.write('/-- %s: island leaf \u21d2 landed `ValidA`. -/\n' % tag)
            fh.write('theorem batch_%s (ctx : NLCtx %s)\n' % (tag, c))
            fh.write('    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}\n')
            fh.write('    (hfold : Fold (sStepX L %s ctx) %s.nodes [] = some (r :: rs))\n' % (c, c))
            fh.write('    (hD : ctx.D = (nliBox %s).toSet) :\n' % c)
            fh.write('    \u2203 root : Jet 6, ValidA r.f (nliBox %s) (nliData %s root) \u2227\n' % (c, c))
            fh.write('      dSlackOk %s.wq root = true := by\n' % c)
            fh.write('  refine island_validA L OxI.lit7P lit7P c_lit7P %sCert ctx\n' % tag)
            fh.write('    (OxI.wOf %sCert) (wOf %s) (c_wOf %sCert) (wOf_le _)\n' % (tag, c, tag))
            fh.write('    %s_wqNonneg lit7P_guardL lit7P_wfQ %s_vocab leaf_%s hfold hD\n\n'
                     % (tag, tag, tag))
            fh.write('#print axioms batch_%s\n\n' % tag)
        fh.write('end Kepler.OxIslandBatch\n')


def cmd_emit(args):
    kit = Kit(args.kit)
    leaves = json.load(open(args.leaves))['leaves']
    sel = json.load(open(args.selection))
    refsig = sel['refsig']
    os.makedirs(args.outdir, exist_ok=True)
    for n in args.n:
        tags = ['X%03d' % i for i in sel['sets'][str(n)]]
        for tag, idx in zip(tags, sel['sets'][str(n)]):
            leaf = leaves[idx]
            lo = [F(a) for a, b in leaf['ybox']]
            hi = [F(b) for a, b in leaf['ybox']]
            cert = kit.build(lo, hi, 'pilot')
            assert cert['status'] == 'ok', (tag, cert['status'])
            assert len(cert['nodes']) == 449, (tag, len(cert['nodes']))
            assert kit.sig(cert['nodes']) == refsig, tag
            assert cert['slack'] > 0, (tag, cert['slack'])
            emit_data(args.outdir, tag, lo, hi, cert, leaf)
            emit_leaf(args.outdir, tag)
        emit_facts(args.outdir, tags, n)
        emit_term(args.outdir, tags, n)
        print('N=%d: %s' % (n, ','.join(tags)))


def cmd_select(args):
    kit = Kit(args.kit)
    leaves = json.load(open(args.leaves))['leaves']
    lo, hi = kit.c00_box()
    ref = kit.build(lo, hi, 'pilot')
    refsig = kit.sig(ref['nodes'])
    analysis = json.load(open(args.analysis))
    elig, inelig = [], []
    for r in analysis:
        ok = (r['ok'] and r['nodes'] == 449 and r['sig'] == refsig
              and F(r['slack']) > 0)
        (elig if ok else inelig).append(r)
    tight = min(elig, key=lambda r: F(leaves[r['idx']]['slack']))['idx']
    shallow = min(elig, key=lambda r: (leaves[r['idx']]['depth'],
                                       F(leaves[r['idx']]['slack'])))['idx']
    forced = [tight, shallow]
    pool = sorted((r['idx'] for r in elig),
                  key=lambda i: (leaves[i]['depth'], F(leaves[i]['slack'])))
    def pick(n):
        others = [i for i in pool if i not in forced]
        slots = n - len(forced)
        return sorted(set(forced) | {others[round(k * (len(others) - 1) / (slots - 1))]
                                     for k in range(slots)})
    s10 = pick(10)
    rest = [i for i in pool if i not in s10]
    rest.sort(key=lambda i: (leaves[i]['depth'], F(leaves[i]['slack'])))
    s100 = sorted(set(s10) | {rest[round(k * (len(rest) - 1) / 89)] for k in range(90)})
    mid = [i for i in s100 if i not in s10]
    s50 = sorted(set(s10) | {mid[round(k * (len(mid) - 1) / 39)] for k in range(40)})
    out = {'n_total': len(leaves), 'n_eligible': len(elig),
           'n_ineligible': len(inelig), 'refsig': refsig,
           'ref_nodes': len(ref['nodes']), 'tight': tight, 'shallow': shallow,
           'sets': {'10': s10, '50': s50, '100': s100},
           'ineligible_detail': [
               {'idx': r['idx'], 'status': 'ok' if r['ok'] else 'build_fail',
                'nodes': r.get('nodes'), 'slack': r.get('slack'),
                'depth': leaves[r['idx']]['depth'],
                'census_slack': leaves[r['idx']]['slack']} for r in inelig]}
    json.dump(out, open(args.out, 'w'))
    print('eligible %d/%d; tight=%d shallow=%d; nested=%s'
          % (len(elig), len(leaves), tight, shallow,
             set(s10) <= set(s50) <= set(s100)))



_KIT = {'k': None}


def _init_kit(kit_dir):
    _KIT['k'] = Kit(kit_dir)


def _analyze_item(item):
    kit = _KIT['k']
    idx, leaf = item
    lo = [F(a) for a, b in leaf['ybox']]
    hi = [F(b) for a, b in leaf['ybox']]
    r = kit.build(lo, hi, 'pilot')
    if r['status'] != 'ok':
        return {'idx': idx, 'ok': False, 'status': r['status'],
                'msg': r.get('msg', ''), 'nodes': -1, 'slack': ''}
    return {'idx': idx, 'ok': True, 'nodes': len(r['nodes']),
            'sig': kit.sig(r['nodes']), 'slack': str(r['slack'])}


def cmd_analyze(args):
    leaves = json.load(open(args.leaves))['leaves']
    with get_context('fork').Pool(args.workers, initializer=_init_kit,
                                 initargs=(args.kit,)) as pool:
        out = pool.map(_analyze_item, list(enumerate(leaves)), chunksize=4)
    json.dump(out, open(args.out, 'w'))
    print('analyze: %d leaves -> %s' % (len(out), args.out))

def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    pt = sub.add_parser('tree')
    pt.add_argument('--kit', required=True)
    pt.add_argument('--debt', default='n1_i30')
    pt.add_argument('--max-leaves', type=int, default=660)
    pt.add_argument('--workers', type=int, default=3)
    pt.add_argument('--out', required=True)
    pe = sub.add_parser('emit')
    pe.add_argument('--kit', required=True)
    pe.add_argument('--leaves', required=True)
    pe.add_argument('--selection', required=True)
    pe.add_argument('--outdir', required=True)
    pe.add_argument('--n', type=int, nargs='+', default=[10, 50, 100])
    pa = sub.add_parser('analyze')
    pa.add_argument('--kit', required=True)
    pa.add_argument('--leaves', required=True)
    pa.add_argument('--workers', type=int, default=4)
    pa.add_argument('--out', required=True)
    ps = sub.add_parser('select')
    ps.add_argument('--kit', required=True)
    ps.add_argument('--leaves', required=True)
    ps.add_argument('--analysis', required=True, help='per-leaf {idx,nodes,sig,slack,ok} JSON')
    ps.add_argument('--out', required=True)
    args = ap.parse_args()
    if args.cmd == 'tree':
        run_tree(args.kit, args.debt, args.max_leaves, args.workers, args.out)
    elif args.cmd == 'emit':
        cmd_emit(args)
    elif args.cmd == 'analyze':
        cmd_analyze(args)
    else:
        cmd_select(args)


if __name__ == '__main__':
    main()
