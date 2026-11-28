"""Generate the `slack6` probe v2 (D's minimal jet, emitter-v2 literals) and the
standalone `hw6` probe v2 (same leaf box, branch-bound template)."""

import os
import sys
_HERE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction

sys.path.insert(0, _HERE)
import jet6_v2 as J
import emit_leaf_v2 as E


def gen_slack():
    ctx, bld, Jf1 = J.load_leaf()
    nj = []

    def push(j):
        nj.append(j)
        return j
    j1 = push(J.j_rat(ctx, Fraction(57, 10000)))
    j2 = push(J.j_rat(ctx, Fraction(0)))
    j3 = push(J.j_sub(ctx, j1, j2))
    j3.meta['children'] = (j1, j2)
    j1.meta['children'] = ()
    j2.meta['children'] = ()
    em = E.Emitter(ctx, nj)
    L = em.emit()
    s = J.slack(ctx, j3)
    L.append(f'lemma slack6_val : slack6 j3 = ({E.qlit(s)} : ℝ) := by')
    L.append(f'  have hq : (j3.v).lo - (sum2q6 j3 + errq6 j3 / 2) = {E.qlit(s)} := by')
    L.append(f'    show (j3.v).lo - (sum2q6 j3 + errq6 j3 / 2) = {E.qlit(s)}')
    L.append('    simp only [sum2q6, errq6, QInterval.iabs, Fin.sum_univ_six, '
             + ', '.join(f'wQv{k}' for k in range(6)) + ', j3_v, '
             + ', '.join(f'j3_g{k}' for k in range(6)) + ', '
             + ', '.join(f'j3_eL{a}{b}' for a in range(6) for b in range(a + 1)) + ']')
    L.append('    norm_num [qB, roundB]')
    L.append('  simp only [slack6]')
    L.append('  exact_mod_cast hq')
    L.append('')
    L.append('lemma gate_pos : 0 < slack6 j3 := by')
    L.append('  rw [slack6_val]')
    L.append('  norm_num')
    L.append('')
    L.append('#print axioms slack6_val')
    L.append('#print axioms gate_pos')
    L.append('')
    L.append('end Q6N13V2')
    L.append('end Kepler.Text.TaylorSecond')
    out = os.path.join(_HERE, 'out', 'ProbeSlackV2.lean')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, 'w').write('\n'.join(L) + '\n')
    print('wrote', out, len(L))


def gen_hw6():
    ctx, bld, Jf1 = J.load_leaf()
    em = E.Emitter(ctx, [])
    L = em.emit()
    L.append('#print axioms hw6')
    L.append('')
    L.append('end Q6N13V2')
    L.append('end Kepler.Text.TaylorSecond')
    out = os.path.join(_HERE, 'out', 'ProbeHw6V2.lean')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, 'w').write('\n'.join(L) + '\n')
    print('wrote', out, len(L))


if __name__ == '__main__':
    if 'slack' in sys.argv:
        gen_slack()
    if 'hw6' in sys.argv:
        gen_hw6()
