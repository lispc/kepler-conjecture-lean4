#!/usr/bin/env python3
"""enumerate.py — full bound-terminal manifest for lane lp-m05-pin-fleet-w1.

Decodes all 39 `.dat` certificate files once (tracked reader
`pipeline/lp/parse_lpcert.py` + `gen_farkas.py`), enumerates every terminal,
and writes one row per bound terminal:

    file  gi  ti  hid  prec  nterms  bucket  rows  id  module

`bucket` = `root` (single-terminal graph, the root LP) or `easy`/`hard`
(multi-terminal graph branch, by .dat family).  `rows` is joined from the
`lp-dat-fleet-w1` `samples/all_bound.tsv` (its `file/gi/ti/prec/rows` columns).

Usage: enumerate.py <all_bound.tsv> <out.tsv>
"""
import csv
import json
import sys
from pathlib import Path

sys.setrecursionlimit(2_000_000)
sys.path.insert(0, "/Users/zhangzhuo/repos/kepler-conjecture-lean4/pipeline/lp")
import gen_farkas as G  # noqa: E402
import parse_lpcert as P  # noqa: E402

REPO = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")
BIN = REPO / "reference" / "flyspeck" / "formal_lp" / "glpk" / "binary"
HARD7 = Path("/tmp/lp-dat-fleet-w1/data/hard7/hard_7.dat")


def dat_files():
    fs = sorted(BIN.glob("*.dat"))
    return fs + [HARD7]


def main():
    all_bound = Path(sys.argv[1])
    out = Path(sys.argv[2])
    rows = {}
    for r in csv.DictReader(open(all_bound), delimiter="\t"):
        rows[(r["file"], int(r["gi"]), int(r["ti"]))] = r
    files = dat_files()
    print(f"{len(files)} .dat files", flush=True)
    recs = []
    for path in files:
        name = path.name
        certs = [P.to_cert(v) for v in P.to_list(P.read_marshal(str(path)))]
        nb = 0
        for gi, cert in enumerate(certs):
            hid, faces0 = G.parse_record(cert["hypermap_string"])
            terms = list(G.terminal_records(faces0, cert["root_case"]))
            nterms = len(terms)
            if nterms == 1:
                bucket = "root"
            else:
                bucket = "easy" if name.startswith("easy_") else "hard"
            for ti, (rec, term) in enumerate(terms):
                if term[1]:
                    continue
                ref = rows.get((name, gi, ti))
                if ref is None:
                    raise SystemExit(f"missing fleet row {name} {gi} {ti}")
                if int(ref["prec"]) != term[0]:
                    raise SystemExit(f"precision mismatch {name} {gi} {ti}")
                recs.append([name, gi, ti, hid, term[0], nterms, bucket,
                             ref["rows"], f"{hid}_t{ti:04d}",
                             f"T{hid}t{ti:04d}"])
                nb += 1
        print(f"{name}: certs={len(certs)} bound={nb}", flush=True)
    recs.sort(key=lambda r: (r[0], r[1], r[2]))
    with open(out, "w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["file", "gi", "ti", "hid", "prec", "nterms", "bucket",
                    "rows", "id", "module"])
        w.writerows(recs)
    import collections
    print("total", len(recs), collections.Counter(r[6] for r in recs),
          collections.Counter(r[4] for r in recs), flush=True)
    assert len(recs) == 42889, len(recs)


if __name__ == "__main__":
    main()
