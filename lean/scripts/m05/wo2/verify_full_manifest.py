#!/usr/bin/env python3
"""verify_full_manifest.py -- independent cross-check of the full-corpus
manifest against the fleet meta JSONs and the emitted batch sources."""
import csv, glob, json, sys, collections, re

LANE = '/tmp/lp-termb-concrete-keys-w1'
OUT = LANE + '/full'
FLEET_META = '/tmp/lp-m05-pin-fleet-w1/spool/meta'

rows = []
for p in sorted(glob.glob(OUT + '/manifest_Packed*.tsv')):
    rows += list(csv.DictReader(open(p), delimiter='\t'))
print('manifest rows', len(rows))
ids = collections.Counter(r['id'] for r in rows)
print('distinct ids', len(ids), 'dup', sum(1 for v in ids.values() if v > 1))
bad = 0
missmeta = 0
for r in rows:
    mf = f"{FLEET_META}/T{r['module']}.json"
    try:
        meta = json.load(open(mf))
    except Exception:
        missmeta += 1
        continue
    if meta.get('src_sha') != r['src_sha'] or meta.get('packed_sha') != r['packed_sha']:
        bad += 1
        if bad <= 5:
            print('MISMATCH', r['id'], meta.get('src_sha') == r['src_sha'], meta.get('packed_sha') == r['packed_sha'])
print('meta missing', missmeta, 'sha mismatches', bad)
# batch source spot check: every record's theorem must appear in its batch file
batches = collections.defaultdict(list)
for r in rows:
    batches[r['batch']].append(r)
bad_src = 0
for b, rs in batches.items():
    p = f'{OUT}/src/Kepler/LP/M05/Packed/{b}.lean'
    try:
        txt = open(p).read()
    except Exception:
        print('MISSING BATCH', b); bad_src += len(rs); continue
    for r in rs:
        if f"theorem t{r['module']}_packed :" not in txt:
            bad_src += 1
print('batches', len(batches), 'missing theorems', bad_src)
print('RESULT', 'PASS' if (not bad and not missmeta and not bad_src and len(rows) == 42889) else 'FAIL')
sys.exit(0 if (not bad and not missmeta and not bad_src and len(rows) == 42889) else 1)
