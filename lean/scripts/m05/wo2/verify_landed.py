#!/usr/bin/env python3
"""verify_landed.py -- post-materialization check for the WO-2 packed batch
corpus (lane lp-wo2-packed-landing-w1; M-05 audit_one.py analogue).

Run from the repo root after `git apply patch.diff` and after materializing
the packed batch sources into lean/Kepler/LP/M05/Packed/ (untar step of
lean/scripts/m05/wo2/LANDING.md):

    python3 -I lean/scripts/m05/wo2/verify_landed.py

Checks, independently:
  1. landed manifest_packed.tsv: 42,889 rows / distinct ids / 672 batches;
  2. id set and per-id packed_sha/src_sha equal to the M-05 fleet manifest
     (lean/scripts/m05/manifest.tsv), both directions;
  3. every batch source file present with exactly the manifest
     module_bytes/module_lines, and every record's
     `theorem t<module>_packed :` + `#print axioms` line present.

Exit 0 iff everything passes.  (Batch sha256 values are printed for
comparison with the artifact SHA256SUMS.)
"""
import csv, collections, hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))  # .../lean/scripts/m05/wo2
REPO = HERE
for _ in range(4):
    REPO = os.path.dirname(REPO)  # -> repo root
SRC = os.path.join(REPO, 'lean', 'Kepler', 'LP', 'M05', 'Packed')
MAN = os.path.join(REPO, 'lean', 'scripts', 'm05', 'wo2', 'manifest_packed.tsv')
FLEET = os.path.join(REPO, 'lean', 'scripts', 'm05', 'manifest.tsv')

fail = False
def check(cond, msg):
    global fail
    print(('PASS' if cond else 'FAIL') + ' ' + msg)
    if not cond:
        fail = True

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

rows = list(csv.DictReader(open(MAN), delimiter='\t'))
check(len(rows) == 42889, f'manifest_packed.tsv data rows == 42889 (got {len(rows)})')
ids = collections.Counter(r['id'] for r in rows)
check(len(ids) == 42889 and max(ids.values()) == 1, 'distinct ids 42889, dup 0')
batches = collections.defaultdict(list)
for r in rows:
    batches[r['batch']].append(r)
check(len(batches) == 672, f'distinct batches == 672 (got {len(batches)})')

fmap = {r['id']: r for r in csv.DictReader(open(FLEET), delimiter='\t')}
check(len(fmap) == 42889, 'fleet manifest rows 42889')
check(set(ids) == set(fmap), 'id sets equal packed vs fleet (both directions)')
sha_c = sum(1 for r in rows if r['packed_sha'] == fmap[r['id']]['packed_sha'])
sha_f = sum(1 for r in rows if r['src_sha'] == fmap[r['id']]['src_sha'])
check(sha_c == 42889, f'packed_sha per-id equal to fleet ({sha_c}/42889)')
check(sha_f == 42889, f'src_sha per-id equal to fleet ({sha_f}/42889)')

bad, theorem_missing, axprint_missing = [], 0, 0
tot_bytes = tot_lines = 0
for b, rs in batches.items():
    p = os.path.join(SRC, b + '.lean')
    if not os.path.exists(p):
        bad.append(b)
        continue
    data = open(p, 'rb').read()
    txt = data.decode()
    tot_bytes += len(data)
    tot_lines += txt.count('\n')
    mbs = {r['module_bytes'] for r in rs}
    mls = {r['module_lines'] for r in rs}
    if len(mbs) != 1 or len(mls) != 1 or int(mbs.pop()) != len(data) or int(mls.pop()) != txt.count('\n'):
        bad.append(b + ':bytes/lines-mismatch')
    print('SHA256  ' + sha256_file(p) + '  ' + b + '.lean')
    for r in rs:
        if f"theorem t{r['module']}_packed :" not in txt:
            theorem_missing += 1
        if f"#print axioms t{r['module']}_packed" not in txt:
            axprint_missing += 1
check(not bad, f'all 672 batch sources present, bytes/lines match manifest ({bad[:3]})')
check(theorem_missing == 0, f'theorem t<module>_packed present for all 42889 records (missing {theorem_missing})')
check(axprint_missing == 0, f'#print axioms line present for all 42889 records (missing {axprint_missing})')
check(tot_bytes == 1299503495, f'total bytes {tot_bytes} == 1,299,503,495')
check(tot_lines == 648711, f'total lines {tot_lines} == 648,711')
print('RESULT', 'PASS' if not fail else 'FAIL')
sys.exit(1 if fail else 0)
