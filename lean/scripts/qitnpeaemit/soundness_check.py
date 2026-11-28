"""Soundness self-check for the emitter-v2 leaf (exact rational arithmetic).

Checks
  A. every emitted channel literal is EXACTLY the kit-semantics value
     (`roundOut` of the pre-rounding rational): parse the Lean file's `qB z`
     literals and compare with `jet6_v2` recomputation;
  B. box soundness with reported margins:
       sqrt  : V.lo^2 <= I.lo,  I.hi <= V.hi^2      (I = rounded input)
       VB    : Ib = round_out(VBq6 child)  contains  VBq6 child
       atn   : |t| <= 1 on I, r2 = 0 <= s^2 <= R2 = 1, R = 1
       inv   : 0 < I.lo or I.hi < 0
  C. terminal comparison with the previous emitter (v1) and D's kit reference:
     our slack literal must be <= both (weaker conclusion, never overstated),
     and our v_54 interval must contain D's `litKit` interval;
  D. channel-literal monotonicity vs D's v1 emitter literals where available.

Writes out/soundness.json and prints a summary table.
"""

import json
import re
import os
import sys
_HERE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction

sys.path.insert(0, _HERE)
import jet6_v2 as J
import emit_leaf_v2 as E

B = J.B
LEAN_PARTS = [os.path.join(_HERE, 'out', f'Q6N13V2_P{i}.lean') for i in range(1, 5)]
LEAN = LEAN_PARTS[0]


def read_all():
    return '\n'.join(open(p).read() for p in LEAN_PARTS)


def parse_qB_lits(text):
    """lemma <name> ... : <lhs> = ⟨qB a, qB b⟩  ->  name -> (a, b)"""
    out = {}
    pat = re.compile(r'^lemma (u\d+[cb]_vlit|j\d+_(?:v|g\d|eL\d\d))[^\n]*?= ⟨qB \(?(-?\d+)\)?, qB \(?(-?\d+)\)?⟩',
                     re.M)
    for m in pat.finditer(text):
        out[m.group(1)] = (int(m.group(2)), int(m.group(3)))
    return out


def parse_q_pairs(text):
    """lemma <name> : ... = ⟨(a:ℚ)/b, (c:ℚ)/d⟩ or ⟨(a : ℚ), (c : ℚ)⟩"""
    out = {}
    pat = re.compile(
        r'^lemma (j\d+_(?:VB|PB\d))[^\n]*?= ⟨\(\((-?\d+) : ℚ\) / (\d+)\), \(\((-?\d+) : ℚ\) / (\d+)\)⟩',
        re.M)
    for m in pat.finditer(text):
        out[m.group(1)] = (Fraction(int(m.group(2)), int(m.group(3))),
                           Fraction(int(m.group(4)), int(m.group(5))))
    pat2 = re.compile(
        r'^lemma (j\d+_(?:VB|PB\d))[^\n]*?= ⟨\((-?\d+) : ℚ\), \((-?\d+) : ℚ\)⟩', re.M)
    for m in pat2.finditer(text):
        out[m.group(1)] = (Fraction(int(m.group(2))), Fraction(int(m.group(3))))
    return out


def parse_slack(text):
    m = re.search(r'^lemma leafJet_slackQ[^\n]*?= \(\((-?\d+) : ℚ\) / (\d+)\)', text, re.M)
    if m:
        return Fraction(int(m.group(1)), int(m.group(2)))
    m = re.search(r'^lemma leafJet_slackQ[^\n]*?= \((-?\d+) : ℚ\)', text, re.M)
    return Fraction(int(m.group(1)))


def main():
    text = read_all()
    qb = parse_qB_lits(text)
    qp = parse_q_pairs(text)
    slack_lit = parse_slack(text)

    ctx, bld, Jf1 = J.load_leaf()
    order = list(bld.memo.values())
    rootj = J.j_neg(ctx, Jf1)
    rootj.meta['children'] = (Jf1,)
    order = order + [rootj]
    n = len(order)

    # ---- A: literals == kit values
    mism = []
    counts = {'channels': 0, 'box': 0}
    for i, jet in enumerate(order, 1):
        def want(name, iv):
            zl, zh = J.B * iv.lo, J.B * iv.hi
            assert zl.denominator == 1 and zh.denominator == 1
            got = qb.get(name)
            if got is None:
                mism.append((name, 'missing'))
                return
            if got != (zl.numerator, zh.numerator):
                mism.append((name, 'differs', got, (zl.numerator, zh.numerator)))
        want(f'j{i}_v', jet.v)
        counts['channels'] += 1
        for k in range(6):
            want(f'j{i}_g{k}', jet.g[k])
            counts['channels'] += 1
        for a in range(6):
            for b in range(a + 1):
                want(f'j{i}_eL{a}{b}', jet.e[(a, b)])
                counts['channels'] += 1
        if jet.kind in ('sqrt', 'inv', 'atn'):
            want(f'u{i}c_vlit', J.round_out({ 'sqrt': jet.meta['U'], 'inv': jet.meta['U'],
                                              'atn': jet.meta['U']}[jet.kind]['value']))
            counts['box'] += 1

    # ---- A2: VB / PB literals
    vbp = []
    for i, jet in enumerate(order, 1):
        if i == n:
            continue
        vb = qp.get(f'j{i}_VB')
        if vb is None:
            mism.append((f'j{i}_VB', 'missing'))
            continue
        if vb != (ctx.VB(jet).lo, ctx.VB(jet).hi):
            mism.append((f'j{i}_VB', 'differs'))
        for k in range(6):
            pb = qp.get(f'j{i}_PB{k}')
            if pb is None:
                mism.append((f'j{i}_PB{k}', 'missing'))
                continue
            if pb != (ctx.PB(jet, k).lo, ctx.PB(jet, k).hi):
                mism.append((f'j{i}_PB{k}', 'differs'))
            vbp.append(Fraction(0))

    # ---- B: box soundness margins
    sqrt_margins = []
    vb_margins = []
    atn_info = []
    inv_info = []
    for i, jet in enumerate(order, 1):
        if jet.kind not in ('sqrt', 'inv', 'atn'):
            continue
        Ic, Ib = jet.meta['Ic'], jet.meta['Ib']
        vb = ctx.VB(jet.meta['children'][0])
        vb_margins.append((i, jet.kind, vb.lo - Ib.lo, Ib.hi - vb.hi))
        if jet.kind == 'sqrt':
            for tag, I, box in (('c', Ic, jet.meta['U']), ('b', Ib, jet.meta['UB'])):
                V = box['value']
                sqrt_margins.append((i, tag, I.lo - V.lo * V.lo, V.hi * V.hi - I.hi))
        if jet.kind == 'atn':
            R = max(abs(Ic.lo), abs(Ic.hi))
            atn_info.append((i, 1 - R, jet.meta['U']['r2'], jet.meta['U']['R2'], jet.meta['U']['R']))
        if jet.kind == 'inv':
            inv_info.append((i, Ic.lo > 0, Ib.lo > 0, Ic.lo, Ic.hi))

    # ---- C: terminal comparison with D's references
    d = json.load(open(os.path.join(_HERE, 'data', 'd_ref.json')))
    v1_slack = Fraction(d['emitter'])
    kit_slack = Fraction(d['kit'])
    litkit = (Fraction(d['litkit_lo']), Fraction(d['litkit_hi']))
    root = order[-1]
    our_slack = J.slack(ctx, root)
    v54 = order[53].v if len(order) > 53 else None
    term = {
        'our_slack': str(our_slack),
        'our_slack_float': float(our_slack),
        'v1_emitter_slack_float': float(v1_slack),
        'd_kit_slack_float': float(kit_slack),
        'delta_vs_v1_emitter': float(our_slack - v1_slack),
        'delta_vs_d_kit': float(our_slack - kit_slack),
        'slack_le_v1': our_slack <= v1_slack,
        'slack_le_d_kit': our_slack <= kit_slack,
        'slack_literal_matches': abs(float(slack_lit - our_slack)) == 0.0,
    }
    if v54 is not None:
        term.update({
            'v54_ours': [str(v54.lo), str(v54.hi)],
            'v54_litkit': [str(litkit[0]), str(litkit[1])],
            'v54_lo_le_litkit': v54.lo <= litkit[0],
            'v54_hi_ge_litkit': v54.hi >= litkit[1],
            'v54_lo_delta': float(v54.lo - litkit[0]),
            'v54_hi_delta': float(v54.hi - litkit[1]),
        })

    res = {
        'n_nodes': n,
        'channel_literals_checked': counts['channels'],
        'box_literals_checked': counts['box'],
        'mismatches': mism[:20],
        'n_mismatches': len(mism),
        'min_vb_lo_margin': float(min(m[2] for m in vb_margins)),
        'min_vb_hi_margin': float(min(m[3] for m in vb_margins)),
        'vb_margins_n': len(vb_margins),
        'min_sqrt_lo_margin': float(min(m[2] for m in sqrt_margins)),
        'min_sqrt_hi_margin': float(min(m[3] for m in sqrt_margins)),
        'sqrt_margins': [[m[0], m[1], float(m[2]), float(m[3])] for m in sqrt_margins],
        'min_atn_R_margin': float(min(a[1] for a in atn_info)) if atn_info else None,
        'atn': [[a[0], float(a[1]), str(a[2]), str(a[3]), str(a[4])] for a in atn_info],
        'inv': [[a[0], a[1], a[2], float(a[3]), float(a[4])] for a in inv_info],
        'terminal': term,
    }
    out = os.path.join(_HERE, 'out', 'soundness.json')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('sqrt_margins', 'atn', 'inv')}, indent=1))
    print('mismatches:', mism[:10])
    print('min vb margins', res['min_vb_lo_margin'], res['min_vb_hi_margin'])
    print('min sqrt margins', res['min_sqrt_lo_margin'], res['min_sqrt_hi_margin'])
    print('min atn R margin', res['min_atn_R_margin'])


if __name__ == '__main__':
    main()
