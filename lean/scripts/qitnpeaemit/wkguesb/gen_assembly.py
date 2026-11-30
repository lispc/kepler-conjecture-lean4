#!/usr/bin/env python3
"""Generate the case-140 assembly module (route B pilot).

Reconstructs the bisection cut tree from the 290 guarded-search leaves,
then emits `Wkg140Asm.lean`:

  imports the 290 leaf modules (pool oleans, each leaf_pass = standard 3),
  copies the canonical fn-def chain of the f_gamma expression (identical
  text across all closer-0 leaves, verified by the generator),
  defines Fg := fn382 and the five-disjunct predicate Disj5,
  proves `case140_disj : ∀ x ∈ D140, Disj5 x` by a by_cases decision tree
  (each leaf: membership by linarith over path bounds + leaf theorem).

usage: python3 -I gen_assembly.py [--out FILE] [--leaves N]
"""
import os, re, json, sys
from fractions import Fraction as F

HERE = '/tmp/wkguesb-scope-pilot-w1/work'
sys.path.insert(0, HERE)
sys.path.insert(0, '/Users/zhangzhuo/repos/kepler-conjecture-lean4/lean/scripts/qitnpeaemit')
import emit_leaf_v2 as EM

HM = F(126, 100)
HP = F(13254, 10000)

def root_box():
    """case-140 azure chain applied to the base box (parse_family logic)."""
    import re as _re
    line = None
    for l in open('/Users/zhangzhuo/repos/kepler-conjecture-lean4/reference/flyspeck/azure/ineqs.txt'):
        if '(prep-TSKAJXY-WKGUESB sym,140):' in l:
            line = l; break
    dom = [[(2*HP)*(2*HP), F(201,100)**2, F(4), (2*HP)*(2*HP), F(4), F(4)],
           [F(8), (2*HM)**2, (2*HM)**2, F(8), (2*HM)**2, (2*HM)**2]]
    i = line.index('] (') + 3
    j = line.index('[(#2.0 * #1.3254)')
    toks = _re.findall(r'(bisect_left|bisect_right|frac_left|frac_right) (\d+) (#[\d.]+)', line[i:j])
    for name, idx, rtxt in reversed(toks):
        k = int(idx); r = F(rtxt[1:])
        a, b = dom[0][k], dom[1][k]
        mid = (a+b)/2
        if name == 'bisect_left':   dom[1][k] = mid
        elif name == 'bisect_right': dom[0][k] = mid
        elif name == 'frac_left':   dom[1][k] = a + (b-a)*r
        elif name == 'frac_right':  dom[0][k] = a + (b-a)*r
    return dom

def widest(lo, hi):
    ws = [b-a for a, b in zip(lo, hi)]
    return max(range(6), key=lambda i: ws[i])

def contains(big_lo, big_hi, lo, hi):
    return all(big_lo[i] <= lo[i] and hi[i] <= big_hi[i] for i in range(6))

def build_tree(leaves, rlo, rhi):
    """DFS cut tree from leaf boxes; returns nested dict."""
    idxs = list(range(len(leaves)))
    for i in idxs:
        rec = leaves[i]
        lo = [F(x) for x in rec['lo']]; hi = [F(x) for x in rec['hi']]
        assert contains(rlo, rhi, lo, hi), i
    def rec(lo, hi, ids, depth):
        if len(ids) == 1:
            return {'leaf': ids[0], 'lo': lo, 'hi': hi, 'depth': depth}
        j = widest(lo, hi)
        assert widest(lo, hi) == j
        mid = (lo[j] + hi[j]) / 2
        left, right = [], []
        for i in ids:
            l = [F(x) for x in leaves[i]['lo']]; h = [F(x) for x in leaves[i]['hi']]
            if contains(lo, [mid if t == j else hi[t] for t in range(6)], l, h):
                left.append(i)
            elif contains([mid if t == j else lo[t] for t in range(6)], hi, l, h):
                right.append(i)
            else:
                raise AssertionError(f'leaf {i} in neither half at depth {depth}')
        assert left and right, (depth, len(ids))
        return {'j': j, 'mid': mid, 'lo': lo, 'hi': hi, 'depth': depth,
                'L': rec(lo, [mid if t == j else hi[t] for t in range(6)], left, depth+1),
                'R': rec([mid if t == j else lo[t] for t in range(6)], hi, right, depth+1)}
    return rec(rlo, rhi, idxs, 0)

# ---------------------------------------------------------------- canonical Fg
CANON_SRC = None  # leaf file whose fn chain becomes Fg

def fn_def_lines(path):
    out = []
    for line in open(path):
        if line.startswith('noncomputable def fn'):
            out.append(line.rstrip('\n'))
    return out

def parse_leaf_thm(path):
    for line in open(path):
        m = re.match(r'theorem leaf_pass : ∀ x ∈ D, (.*) := by', line.strip())
        if m:
            return m.group(1)
    raise ValueError(path)

# ---------------------------------------------------------------- emit
def qlitF(x):
    return EM.qlit(F(x))

def rcF(x):
    return EM.rc(F(x))

def main():
    data = json.load(open(f'{HERE}/wkguesb_guard_leaves.json'))
    leaves = data['leaves']
    n = len(leaves)
    rlo, rhi = root_box()
    tree = build_tree(leaves, rlo, rhi)

    # canonical chain now lives in the shared module WkgFGDefs (no per-leaf
    # fn defs, no cross-module bridge); verify all closer-0 leaf theorems
    # reference fn382.
    c0 = [i for i in range(n) if leaves[i]['closer'] == 0]
    canon = c0[0]
    thm0 = parse_leaf_thm(f'{HERE}/out140/Wkg140L{canon}.lean')
    fgfn = thm0.split()[0]           # 'fn382 x < 0' -> 'fn382'
    assert fgfn == 'fn382'
    for i in c0:
        t = parse_leaf_thm(f'{HERE}/out140/Wkg140L{i}.lean')
        assert t.split()[0] == 'fn382', f'leaf {i} theorem unexpected: {t}'
    print(f'shared-module mode: closer-0 leaves reference WkgFGDefs.{fgfn}')

    counter = [0]
    lines = []
    L = lines
    A = L.append
    A('import Kepler.Text.TaylorSecond.QitnpeaKit6')
    A('import Kepler.Text.TaylorSecond.WkgFGDefs')
    for i in range(n):
        A(f'import Kepler.Text.TaylorSecond.Wkg140L{i}')
    A('')
    A('set_option maxHeartbeats 4000000')
    A('')
    A('/-!')
    A('# WKGUESB case-140 assembly (route B pilot, lane wkguesb-scope-pilot-w1)')
    A('')
    A('Generated by gen_assembly.py from the 290 guarded-search leaf records.')
    A('Each imported leaf module proves `leaf_pass` (standard-three axioms);')
    A('this module reconstructs the bisection cut tree and assembles the')
    A('case-140 five-disjunct statement in x-space; the first disjunct is')
    A('stated over the shared def-chain `WkgFGDefs.Fg`.')
    A('The bank bridge (x-to-y identity, RT1) is a separate fleet artifact. -/')
    A('namespace Kepler.Text.TaylorSecond')
    A('namespace Wkg140Asm')
    A('')
    A('open Kepler.Text')
    A('')
    A('noncomputable def Fg : (Fin 6 → ℝ) → ℝ := WkgFGDefs.Fg')
    A('')
    A('noncomputable def Disj5 (x : Fin 6 → ℝ) : Prop :=')
    A('  Fg x < 0 ∨ Real.sqrt (x 1) < Real.sqrt (x 2) ∨ Real.sqrt (x 1) < Real.sqrt (x 4) ∨')
    A('    Real.sqrt (x 1) < Real.sqrt (x 5) ∨ Real.sqrt (x 0) < Real.sqrt (x 3)')
    A('')
    A('def loQ : Fin 6 → ℚ := ![' + ', '.join(qlitF(x) for x in rlo) + ']')
    A('def hiQ : Fin 6 → ℚ := ![' + ', '.join(qlitF(x) for x in rhi) + ']')
    A('def lo : Fin 6 → ℝ := fun i => ((loQ i : ℚ) : ℝ)')
    A('def hi : Fin 6 → ℝ := fun i => ((hiQ i : ℚ) : ℝ)')
    A('def D140 : Set (Fin 6 → ℝ) := Box lo hi')
    A('')
    closers = {i: leaves[i]['closer'] for i in range(n)}
    A('')
    SIMP6 = ('simp only [D140, Box, Set.mem_setOf_eq, Set.mem_Icc, lo, hi, loQ, hiQ,'
             ' Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,'
             ' Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three,'
             ' Matrix.cons_val_four, Matrix.cons_val_fin_one]')
    A('theorem case140_disj : ∀ x ∈ D140, Disj5 x := by')
    A('  intro x hx')
    for i in range(6):
        A(f'  have b{i} := hx ⟨{i}, by decide⟩')
        A(f'  {SIMP6} at b{i}')
        A(f'  obtain ⟨bl{i}, bh{i}⟩ := b{i}')
    A('')

    def leaf_block(node, pad, hname):
        i = node['leaf']
        c = closers[i]
        A(f'{pad}-- leaf {i} (depth {node["depth"]}, closer {c})')
        A(f'{pad}have hmem : x ∈ Wkg140L{i}.D := by')
        A(f'{pad}  intro k')
        A(f'{pad}  fin_cases k')
        simpset = (f' [Wkg140L{i}.lo, Wkg140L{i}.hi, Wkg140L{i}.loQ, Wkg140L{i}.hiQ,'
                   ' Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,'
                   ' Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three,'
                   ' Matrix.cons_val_four, Matrix.cons_val_fin_one]')
        for t in range(6):
            A(f'{pad}  · {f"simp only{simpset}"}')
            A(f'{pad}    exact ⟨by linarith, by linarith⟩')
        if c == 0:
            A(f'{pad}have hl{i} := Wkg140L{i}.leaf_pass x hmem')
            A(f'{pad}exact Or.inl hl{i}')
        else:
            A(f'{pad}have hl{i} := Wkg140L{i}.leaf_pass x hmem')
            nest = 'sub_pos.mp ' + f'hl{i}'
            for _ in range(c - 1):
                nest = f'Or.inr ({nest})'
            A(f'{pad}exact Or.inr ({nest})')

    def emit_node(node, ind):
        pad = '  ' * (ind + 1)
        if 'leaf' in node:
            leaf_block(node, pad, None)
            return
        j = node['j']; mid = node['mid']
        hname = f'h{counter[0]}'
        counter[0] += 1
        A(f'{pad}by_cases {hname} : x {j} ≤ {rcF(mid)}')
        A(f'{pad}· -- left (x{j} ≤ {float(mid):.6f})')
        emit_node(node['L'], ind + 1)
        A(f'{pad}· -- right (x{j} > mid)')
        A(f'{pad}  have {hname}r : {rcF(mid)} < x {j} := not_le.mp {hname}')
        emit_node(node['R'], ind + 1)

    emit_node(tree, 0)
    A('')
    A('#print axioms case140_disj')
    A('')
    A('end Wkg140Asm')
    A('end Kepler.Text.TaylorSecond')

    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else f'{HERE}/Wkg140Asm.lean'
    with open(out, 'w') as fh:
        fh.write('\n'.join(lines) + '\n')
    print(f'assembly written: {out}  lines={len(lines)}')

if __name__ == '__main__':
    main()
