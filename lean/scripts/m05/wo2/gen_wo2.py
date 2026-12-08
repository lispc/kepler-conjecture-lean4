#!/usr/bin/env python3
"""gen_wo2.py -- WO-2 landing emitter (lane lp-wo2-packed-landing-w1).

Emits, from the landed packed manifest (42,889 records / 672 batches):
  1. LpPackedEqProbe.lean  -- acceptance probe: 4 sampled batches (one per
     shard A-D, full precision spread p3-p7), per-batch 64-record packedEq
     conjunctions, per-record decode faces (lp and dual Y), joint compile
     with LpTermBBound/LpSemR via LpPackedEq; #print axioms on every face.
  2. PackedNegCtl.lean     -- negative control: a copy of the first sampled
     batch module with ONE payload hex digit flipped in the 3rd record's
     LlC literal; the batch module must FAIL to compile (rc=1).

Usage: python3 -I gen_wo2.py <manifest.tsv> <outdir>
"""
import csv, sys, collections

MAN, OUTDIR = sys.argv[1], sys.argv[2]
BATCHES = ['PackedA0070', 'PackedB0111', 'PackedC0112', 'PackedD0145']

rows = list(csv.DictReader(open(MAN), delimiter='\t'))
by_batch = collections.defaultdict(list)
for r in rows:
    by_batch[r['batch']].append(r)
for b in BATCHES:
    by_batch[b].sort(key=lambda r: (int(r['prec']), r['id']))

# ---- probe module ----
L = []
A = L.append
A('/-')
A('  LpPackedEqProbe — WO-2 acceptance probe (lane `lp-wo2-packed-landing-w1`,')
A('  2026-12-08).  Samples 4 of the 672 landed packed batch modules (one per')
A('  shard A–D, full precision spread p3–p7 over the sampled records), proves')
A('  the batch-level packedEq conjunctions and the per-record decode faces')
A('  (LP and dual `Y`) against the landed Phase A kit (`LpTermBBound`/`LpSemR`')
A('  via `LpPackedEq`), and prints `#print axioms` on every face.')
A('')
A('  Negative control: `PackedNegCtl` (same batch source, ONE payload hex')
A('  digit flipped in the 3rd record\'s `LlC`) must fail to compile (rc=1) —')
A('  the kernel `decide` binds the bytes.')
A('')
A('  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; every new')
A('  theorem here is a composition of landed facts plus `rfl`/congruence.')
A('-/')
A('import LpTermBBound')
A('import LpSemR')
A('import LpPackedEq')
for b in BATCHES:
    A(f'import Kepler.LP.M05.Packed.{b}')
A('')
A('set_option maxHeartbeats 0')
A('set_option maxRecDepth 1000000')
A('')
ax_targets = []

# generic wiring faces (from the LpPackedEq olean)
A('/-! ## §0 The generic packed-route wiring (from `LpPackedEq`) -/')
for thm in ['payload_of_packedEq', 'TermB.ofPinPacked', 'TermBound.sound_packed',
            'pinLpOf_congr', 'pinYOf_congr']:
    A(f'#print axioms Kepler.Text.LP.G5.{thm}')
A('')

for b in BATCHES:
    rs = by_batch[b]
    A(f'/-! ## §{BATCHES.index(b) + 1} Batch `{b}` (shard {b[6]}, {len(rs)} records, '
      f'precisions {sorted({r["prec"] for r in rs})}) -/')
    A('')
    # batch-level aggregation: full 64-record packedEq conjunction
    A(f'/-- Batch-level packedEq face: all {len(rs)} per-record kernel `decide`')
    A('theorems of the landed batch, aggregated (proof = projections of the')
    A('landed theorem names). -/')
    A(f'theorem packedEq_all_{b} :')
    # statement: flat right-associated conjunction of the 3·n equalities
    def conj_term(j):
        r = rs[j // 3]
        pin = f'Kepler.LP.M05.T{r["module"]}'
        fld = ['packedC', 'packedB', 'packedM'][j % 3]
        ll = ['LlC', 'LlB', 'LlM'][j % 3]
        return (f'{pin}.{fld} = Kepler.LP.M05.Packed.{b}.t{r["module"]}_{ll}')
    n_eq = 3 * len(rs)
    def nest_stmt(j):
        if j == n_eq - 1:
            return conj_term(j)
        return f'{conj_term(j)} ∧\n    ' + nest_stmt(j + 1)
    A('    ' + nest_stmt(0))
    # proof: nested anonymous constructor over the landed theorem projections
    def proj(j):
        r = rs[j // 3]
        name = f'Kepler.LP.M05.Packed.{b}.t{r["module"]}_packed'
        return [f'{name}.1', f'{name}.2.1', f'{name}.2.2'][j % 3]
    def nest_prf(j):
        if j == n_eq - 1:
            return proj(j)
        return f'⟨{proj(j)},\n     {nest_prf(j + 1)}⟩'
    A('    := ' + nest_prf(0))
    A('')
    ax_targets.append(f'packedEq_all_{b}')
    # per-record decode faces: lowest- and highest-precision record
    picks = [rs[0], rs[-1]] if rs[0] is not rs[-1] else [rs[0]]
    for r in picks:
        mod = r['module']
        pin = f'Kepler.LP.M05.T{mod}'
        nC, nR = r['ncols'], r['nrows']
        A(f'/-- Decode face for `{r["id"]}` (p{r["prec"]}): the pin\'s LP is the')
        A('generic decode of its own packed bytes (`rfl` at the def level). -/')
        A(f'theorem decodeFace_{mod} :')
        A(f'    {pin}.lp = Kepler.Text.LP.G5.pinLpOf {pin}.Wc {pin}.Wr')
        A(f'        {pin}.lnStart {pin}.lnLen {nC} {nR}')
        A(f'        {pin}.packedC {pin}.packedB :=')
        A('  rfl')
        A('')
        A(f'/-- Packed face composed with the decode face: the pin\'s LP decoded')
        A(f'from the batch\'s recipe-re-encoded bytes (`t{mod}_LlC/LlB`). -/')
        A(f'theorem decodeEq_{mod} :')
        A(f'    {pin}.lp = Kepler.Text.LP.G5.pinLpOf {pin}.Wc {pin}.Wr')
        A(f'        {pin}.lnStart {pin}.lnLen {nC} {nR}')
        A(f'        Kepler.LP.M05.Packed.{b}.t{mod}_LlC Kepler.LP.M05.Packed.{b}.t{mod}_LlB :=')
        A(f'  decodeFace_{mod}.trans (Kepler.Text.LP.G5.pinLpOf_congr')
        A(f'    Kepler.LP.M05.Packed.{b}.t{mod}_packed.1')
        A(f'    Kepler.LP.M05.Packed.{b}.t{mod}_packed.2.1)')
        A('')
        A(f'/-- Dual-vector decode face for `{r["id"]}` (`Y`/mults side). -/')
        A(f'theorem decodeYFace_{mod} :')
        A(f'    {pin}.Y = Kepler.Text.LP.G5.pinYOf {pin}.Wm {nR} {pin}.packedM :=')
        A('  rfl')
        A('')
        A(f'theorem decodeYEq_{mod} :')
        A(f'    {pin}.Y = Kepler.Text.LP.G5.pinYOf {pin}.Wm {nR} Kepler.LP.M05.Packed.{b}.t{mod}_LlM :=')
        A(f'  decodeYFace_{mod}.trans')
        A(f'    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.{b}.t{mod}_packed.2.2)')
        A('')
        ax_targets += [f'decodeEq_{mod}', f'decodeYEq_{mod}']
    A('')

A('/-! ## §5 Axiom faces -/')
for t in ax_targets:
    A(f'#print axioms {t}')
A('')
open(OUTDIR + '/LpPackedEqProbe.lean', 'w').write('\n'.join(L) + '\n')
print('probe emitted:', OUTDIR + '/LpPackedEqProbe.lean', '| theorem faces:', len(ax_targets))

# ---- negative control ----
src = open('/tmp/lp-wo2-packed-landing-w1/unpack/src/Kepler/LP/M05/Packed/PackedA0070.lean').read()
neg = src.replace('PackedA0070', 'PackedNegCtl')
# flip ONE hex digit inside the 3rd record's LlC payload (mid-literal, off-header)
import re
m = list(re.finditer(r'_LlC : Nat := 0x([0-9a-f]+)', neg))
assert len(m) == len(by_batch[BATCHES[0]]), (len(m), len(by_batch[BATCHES[0]]))
third = m[2]
hexstr = third.group(1)
pos = len(hexstr) // 2
d = hexstr[pos]
nd = '0' if d != '0' else '1'
flipped = hexstr[:pos] + nd + hexstr[pos + 1:]
neg = neg[:third.start(1)] + flipped + neg[third.end(1):]
A2 = ['/- NEGATIVE CONTROL — auto-generated by gen_wo2.py.',
      '  Batch `PackedA0070` copy with ONE payload hex digit flipped at',
      f'  position {pos} of the 3rd record\'s LlC (\'{d}\'->\'{nd}\').',
      '  The packedEq `decide` must FAIL: rc=1 expected. DO NOT LAND. -/']
body = neg.split('\n', 1)[1]  # drop original header comment line
open(OUTDIR + '/PackedNegCtl.lean', 'w').write('\n'.join(A2) + '\n' + body)
print('negctl emitted:', OUTDIR + '/PackedNegCtl.lean', f'flip@{pos} {d}->{nd}')
