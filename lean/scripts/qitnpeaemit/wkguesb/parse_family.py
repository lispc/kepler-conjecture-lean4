#!/usr/bin/env python3
"""Phase-0 family scoping: parse all 234 `(prep-TSKAJXY-WKGUESB sym,k)` case
boxes exactly, reconstruct the subdivision tree, verify exact tiling of the
base x-space box, and extract per-case azure wall times from the raw stdouts.

Outputs:
  logs/wkguesb_family_boxes.json   -- per-case exact boxes + azure time
  logs/wkguesb_family_table.tsv    -- human-readable table
"""
import re, os, json, subprocess
from collections import defaultdict
from fractions import Fraction as F

REPO = '/Users/zhangzhuo/repos/kepler-conjecture-lean4'
INEQS = os.path.join(REPO, 'reference/flyspeck/azure/ineqs.txt')
OUTD = '/tmp/wkguesb-scope-pilot-w1/logs'

HM = F(126, 100)              # hminus over-approx = h0 = 1.26 (Lean: mi_hminus_lt_h0)
HP = F(13254, 10000)          # hplus = 1.3254 (exact, Lean def hplus)

def base_box():
    lo1 = (2 * HP) * (2 * HP); hi1 = F(8)
    lo2 = F(201, 100) ** 2;    hi2 = (2 * HM) ** 2
    lo3 = F(4);                hi3 = (2 * HM) ** 2
    lo4 = (2 * HP) * (2 * HP); hi4 = F(8)
    lo5 = F(4);                hi5 = (2 * HM) ** 2
    lo6 = F(4);                hi6 = (2 * HM) ** 2
    return [lo1, lo2, lo3, lo4, lo5, lo6], [hi1, hi2, hi3, hi4, hi5, hi6]

# ---------------------------------------------------------------- parse lines
CASES = {}
for line in open(INEQS):
    m = re.search(r'\(prep-TSKAJXY-WKGUESB sym,(\d+)\):', line)
    if m:
        k = int(m.group(1))
        CASES[k] = line
assert sorted(CASES) == list(range(234)), f'unexpected case set: {len(CASES)}'

def parse_chain(line):
    """Extract the (op, axis, frac) constructor chain, innermost FIRST."""
    i = line.index('] (') + 3
    j = line.index('[(#2.0 * #1.3254)')
    chain = line[i:j]
    toks = re.findall(r'(bisect_left|bisect_right|frac_left|frac_right) (\d+) (#[\d.]+)', chain)
    out = []
    for name, idx, rtxt in reversed(toks):
        out.append((name, int(idx), F(rtxt[1:])))
    return out

def apply_chain(dom_lo, dom_hi, chain):
    lo, hi = list(dom_lo), list(dom_hi)
    for name, k, r in chain:          # innermost first
        a, b = lo[k], hi[k]
        mid = (a + b) / 2
        if name == 'bisect_left':   hi[k] = mid
        elif name == 'bisect_right': lo[k] = mid
        elif name == 'frac_left':   hi[k] = a + (b - a) * r
        elif name == 'frac_right':  lo[k] = a + (b - a) * r
    return lo, hi

BLO, BHI = base_box()

cases = {}
for k, line in CASES.items():
    chain = parse_chain(line)
    lo, hi = apply_chain(BLO, BHI, chain)
    cases[k] = {'chain': [(n, a, str(r)) for n, a, r in chain],
                'lo': [str(x) for x in lo], 'hi': [str(x) for x in hi]}

# ---------------------------------------------------------------- coverage
# The family is a FLAT cover (azure prep cells), not a partition tree.
# Exact coverage check: refine the base box by every case endpoint per axis,
# then each elementary cell must be covered by >= 1 case box (bitmask AND).
AXES = 6
cuts = [set() for _ in range(AXES)]
for k in cases:
    lo = [F(x) for x in cases[k]['lo']]; hi = [F(x) for x in cases[k]['hi']]
    for a in range(AXES):
        cuts[a].add(lo[a]); cuts[a].add(hi[a])
for a in range(AXES):
    cuts[a].add(BLO[a]); cuts[a].add(BHI[a])
intervals = []
for a in range(AXES):
    cs = sorted(cuts[a])
    iv = [(cs[i], cs[i + 1]) for i in range(len(cs) - 1) if cs[i] < cs[i + 1]]
    intervals.append(iv)
    print(f'axis {a+1}: {len(iv)} elementary intervals')

# per-axis bitmask: which cases cover elementary interval j on axis a
axis_masks = []
for a in range(AXES):
    masks = []
    for (l, r) in intervals[a]:
        m = 0
        for k, c in cases.items():
            lo = F(c['lo'][a]); hi = F(c['hi'][a])
            if lo <= l and r <= hi:
                m |= 1 << k
        masks.append(m)
    axis_masks.append(masks)

tiling_ok = True
uncovered = []
import itertools
sizes = [len(m) for m in axis_masks]
print('elementary cells:', sizes, '=', __import__('math').prod(sizes))
for idx in itertools.product(*(range(s) for s in sizes)):
    m = 0
    for a in range(AXES):
        m = axis_masks[a][idx[a]] if a == 0 else (m & axis_masks[a][idx[a]])
    if m == 0:
        tiling_ok = False
        cell = tuple(intervals[a][idx[a]] for a in range(AXES))
        uncovered.append(cell)
        if len(uncovered) <= 5:
            print('UNCOVERED cell:', [[float(u), float(v)] for u, v in cell])
print(f'coverage_ok={tiling_ok} uncovered_cells={len(uncovered)}')

# ---------------------------------------------------------------- azure times
# Census-compatible accounting (hol_cost_gap_census_w1 hol_cost_v2.py):
# tree = first path component under results/; key = (label, sub);
# LAST occurrence wins within a tree; exact figure = "output" tree.
TIME_RE = re.compile(r'^Time\s+(?:\d+,\s*)?\((?P<label>[^,]+),(?P<sub>\d+)\):\s+(?P<sec>[0-9.]+)\s*$')
RES = os.path.join(REPO, 'reference/flyspeck/azure/results')
trees = {'output': {}, 'urban': {}, 'out-extra': {}}
for dirpath, _, files in os.walk(RES):
    for fn in files:
        if fn != 'stdout':
            continue
        rel = os.path.relpath(dirpath, RES)
        top = rel.split(os.sep)[0]
        if top not in trees:
            top = 'out-extra' if 'out-extra' in rel else None
        if top is None:
            continue
        p = os.path.join(dirpath, fn)
        try:
            txt = open(p, errors='replace').read()
        except Exception:
            continue
        if 'WKGUESB sym' not in txt:
            continue
        for line in txt.splitlines():
            if not line.startswith('Time'):
                continue
            m = TIME_RE.match(line.strip())
            if m and m.group('label').strip() == 'prep-TSKAJXY-WKGUESB sym':
                trees[top][(int(m.group('sub')))] = float(m.group('sec'))

times = trees['output']
other = {t: {k: v for k, v in d.items()} for t, d in trees.items() if t != 'output'}
n_missing = [k for k in range(234) if k not in times]
print(f'azure output-tree: cases covered={len(times)} missing={len(n_missing)} {n_missing[:10]}')
for t, d in other.items():
    if d:
        print(f'  other tree {t}: {len(d)} cases sum={sum(d.values())/3600:.1f} h')

# ---------------------------------------------------------------- emit
table = []
tot_with = 0.0
for k in range(234):
    c = cases[k]
    depth = len(c['chain'])
    t = times.get(k)
    ts = [t] if t is not None else []
    if t is not None:
        tot_with += t
    lo = [F(x) for x in c['lo']]; hi = [F(x) for x in c['hi']]
    table.append({
        'case': k, 'depth': depth,
        'lo': [float(x) for x in lo], 'hi': [float(x) for x in hi],
        'lo_exact': c['lo'], 'hi_exact': c['hi'],
        'azure_time_s': t, 'azure_runs': len(ts),
    })
    print(f"case {k:3d} depth={depth:2d} "
          f"x1[{float(lo[0]):.4f},{float(hi[0]):.4f}] x2[{float(lo[1]):.4f},{float(hi[1]):.4f}] "
          f"x3[{float(lo[2]):.4f},{float(hi[2]):.4f}] "
          f"azure={('%.0f s' % t) if t is not None else 'MISSING'}")

with open(os.path.join(OUTD, 'wkguesb_family_boxes.json'), 'w') as fh:
    json.dump({'base_lo': [str(x) for x in BLO], 'base_hi': [str(x) for x in BHI],
               'tiling_ok': tiling_ok, 'cases': table}, fh, indent=1)

# tsv
with open(os.path.join(OUTD, 'wkguesb_family_table.tsv'), 'w') as fh:
    fh.write('case\tdepth\tazure_time_s\truns\t' + '\t'.join(f'lo{i+1}\thi{i+1}' for i in range(6)) + '\n')
    for r in table:
        fh.write(f"{r['case']}\t{r['depth']}\t{r['azure_time_s']}\t{r['azure_runs']}\t"
                 + '\t'.join(f"{r['lo_exact'][i]}\t{r['hi_exact'][i]}" for i in range(6)) + '\n')

ts_all = [r['azure_time_s'] for r in table if r['azure_time_s'] is not None]
ts_sorted = sorted(ts_all)
import statistics
print(f'\nsum azure times (covered cases) = {tot_with:.0f} s = {tot_with/3600:.2f} h')
print(f'cases={len(table)} with_time={len(ts_all)} '
      f'median={statistics.median(ts_all):.0f}s p90={ts_sorted[int(0.9*len(ts_sorted))]:.0f}s '
      f'max={max(ts_all):.0f}s min={min(ts_all):.0f}s')
print('done')
