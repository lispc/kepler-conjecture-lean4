#!/usr/bin/env python3
"""Collect per-graph pin TSVs into results/pin_certs.tsv + summary stats."""
import csv, collections, json
from pathlib import Path
import sys
sys.path.insert(0, "/tmp/hlp-m25-faceonly-w1/scripts")
import gen_pins as GP

RES = GP.LANE / "results"
PG = RES / "per_graph"
rows = []
hdr = None
for f in sorted(PG.glob("*.tsv")):
    with open(f) as fh:
        rd = csv.DictReader(fh, delimiter="\t")
        for r in rd:
            rows.append(r)
with open(RES / "pin_certs.tsv", "w") as fh:
    fh.write("hid\tdat\tgi\tti\tprec\tstd\tpath\tkind\tn_rows\tn_support\tD\tG\tfams\n")
    for r in rows:
        fh.write("\t".join(r[k] for k in ["hid", "dat", "gi", "ti", "prec", "std", "path",
                                          "kind", "n_rows", "n_support", "D", "G", "fams"]) + "\n")
kinds = collections.Counter(r["kind"] for r in rows)
fams = collections.Counter()
for r in rows:
    for f in r["fams"].split(";"):
        if f and f not in ("guard", "diaglo", "main"):
            fams[f] += 1
supp = [int(r["n_support"]) for r in rows if r["kind"] not in ("infeasible", "none")]
print("terminals", len(rows))
print("kinds", kinds)
print("graphs", len({r["hid"] for r in rows}))
print("support: mean %.1f median %d max %d" % (sum(supp) / max(1, len(supp)),
      sorted(supp)[len(supp) // 2] if supp else 0, max(supp) if supp else 0))
print("family union", len(fams))
print("fams", fams.most_common(60))
core = {"ineq104", "ineq118", "tau5h"}
only_core = sum(1 for r in rows if r["kind"] not in ("infeasible", "none")
                and set(r["fams"].split(";")) - {"guard", "diaglo", "main"} <= core)
noL = sum(1 for r in rows if r["kind"] not in ("infeasible", "none")
          and not (set(r["fams"].split(";")) - {"guard", "diaglo", "main"}))
print("pins with no L family", noL, "pins with only core3", only_core)
