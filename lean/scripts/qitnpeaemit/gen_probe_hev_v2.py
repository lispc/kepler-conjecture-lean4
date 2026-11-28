"""Generate the `hev` probe v2: the first 54 nodes' value channel with KIT
semantics (roundOut at every rat/coord/neg/add/mul node) and the emitter-v2
`qB` literals, proved per node by `floor_div_eq_of`/`ceil_div_eq_of` + `norm_num`.

Mirrors D's `ProbeHev.lean`, but with the corrected (kit) literals.
"""

import os
import sys
_HERE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction

sys.path.insert(0, _HERE)
import jet6_v2 as J
import emit_leaf_v2 as E


def main(n_nodes=54):
    ctx, bld, Jf1 = J.load_leaf()
    order = list(bld.memo.values())[:n_nodes]
    idx = {id(j): i + 1 for i, j in enumerate(order)}
    L = []
    L.append('/-')
    L.append('ProbeHevV2 — lane `qitnpea-emitter-v2-w1` (2026-11-28).')
    L.append('')
    L.append('The `hev` blocker of `QITNPEA13031_N13`, re-run on emitter v2: the')
    L.append('value channel of the first 54 nodes, KIT semantics (`roundOut` at the')
    L.append('rat/coord base nodes too), with `qB z` literals.  Per-node proof by')
    L.append('`floor_div_eq_of`/`ceil_div_eq_of` + `norm_num` (no `rfl` on `Rat.floor`).')
    L.append('-/')
    L.append('import Kepler.Text.TaylorSecond.QitnpeaKit6')
    L.append('')
    L.append('set_option maxHeartbeats 4000000')
    L.append('')
    L.append('namespace Kepler.Text.TaylorSecond')
    L.append('namespace Q6ProbeHevV2')
    L.append('')
    L.append('open Kepler.Text')
    L.append('open HOL26')
    L.append('')
    L.append(E.PLUMBING)
    L.append('def cQ : Fin 6 → ℚ := ![' + ', '.join(E.qlit(x) for x in ctx.y) + ']')
    for k in range(6):
        L.append(f'theorem cQv{k} : cQ {k} = {E.qlit(ctx.y[k])} := rfl')
    L.append('')
    for i, jet in enumerate(order, 1):
        body = vbody(jet, idx, ctx)
        L.append(f'def v{i} : QInterval := {body}')
    L.append('')
    for i, jet in enumerate(order, 1):
        rw = []
        ch = jet.meta.get('children', ())
        if jet.kind == 'coord':
            rw = [f'cQv{jet.meta["i"]}']
        elif jet.kind in ('neg', 'sqrt', 'inv', 'atn'):
            rw = [f'v{idx[id(ch[0])]}_eq']
        elif jet.kind in ('add', 'sub', 'mul'):
            rw = [f'v{idx[id(ch[0])]}_eq', f'v{idx[id(ch[1])]}_eq']
        op = E.Emitter.op_unfold(None, jet) if False else {
            'rat': ['roundOut', 'QInterval.const'],
            'cst_named': ['roundOut', 'QInterval.const'],
            'coord': ['roundOut', 'QInterval.const'],
            'neg': ['roundOut', 'QInterval.neg'],
            'add': ['roundOut', 'QInterval.add'],
            'sub': ['roundOut', 'QInterval.sub', 'QInterval.add', 'QInterval.neg'],
            'mul': ['roundOut', 'QInterval.mul', 'QInterval.add'],
        }[jet.kind]
        L.append(f'theorem v{i}_eq : v{i} = {E.ivqB(jet.v)} := by')
        L.append(f'  rw [v{i}' + (', ' + ', '.join(rw) if rw else '') + ']')
        L.append(f'  simp only [{", ".join(op)}]')
        L.append(E.FLOOR_TAIL)
        L.append('')
    last = order[-1]
    L.append(f'def litKit : QInterval := {E.ivqB(last.v)}')
    L.append('')
    L.append(f'theorem chain_kit : v{len(order)} = litKit := by')
    L.append(f'  rw [litKit, v{len(order)}_eq]')
    L.append('')
    L.append(f'#print axioms v1_eq')
    L.append(f'#print axioms v{len(order)}_eq')
    L.append('#print axioms chain_kit')
    L.append('')
    L.append('end Q6ProbeHevV2')
    L.append('end Kepler.Text.TaylorSecond')
    out = os.path.join(_HERE, 'out', 'ProbeHevV2.lean')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, 'w').write('\n'.join(L) + '\n')
    print('wrote', out, len(L), 'lines')


def vbody(jet, idx, ctx):
    k = jet.kind
    if k == 'rat':
        return f'roundOut (QInterval.const {E.qlit(jet.meta["q"])})'
    if k == 'cst_named':
        return f'roundOut {E.CONST[jet.meta["name"]]["vtext"]}'
    if k == 'coord':
        return f'roundOut (QInterval.const (cQ {jet.meta["i"]}))'
    ch = jet.meta['children']
    a = idx[id(ch[0])]
    if k == 'neg':
        return f'roundOut ((v{a}).neg)'
    b = idx[id(ch[1])] if len(ch) > 1 else None
    if k == 'add':
        return f'roundOut ((v{a}).add (v{b}))'
    if k == 'sub':
        return f'roundOut ((v{a}).sub (v{b}))'
    if k == 'mul':
        return f'roundOut ((v{a}).mul (v{b}))'
    raise ValueError(k)


if __name__ == '__main__':
    main()
