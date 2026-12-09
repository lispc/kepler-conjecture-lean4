#!/usr/bin/env python3
"""Build the per-terminal reduced-pin manifest from results/certs/*.json."""
import json, csv, collections
from pathlib import Path
import sys
sys.path.insert(0, "/tmp/hlp-m25-faceonly-w1/scripts")
import gen_pins as GP

RES = GP.LANE / "results"
rows = []
for f in sorted((RES / "certs").glob("*_t*.json")):
    c = json.load(open(f))
    rows.append(dict(hid=c["hid"], dat=c["dat"], gi=c["gi"], ti=c["ti"], prec=c["prec"],
                     std=c["std"], path=c["path"], kind=c["kind"], D=c["D"], G=c["G"],
                     n_rows=c["n_rows"], n_support=c["n_support"], fams=c["fams"],
                     row_tags=";".join(r["tag"] for r in c["rows"]),
                     n_cols=len(c.get("cols", []))))
rows.sort(key=lambda r: (r["hid"], r["ti"]))
with open(GP.LANE / "manifest.tsv", "w") as fh:
    hdr = ["hid", "dat", "gi", "ti", "prec", "std", "path", "kind", "D", "G",
           "n_rows", "n_support", "n_cols", "fams", "row_tags"]
    fh.write("\t".join(hdr) + "\n")
    for r in rows:
        fh.write("\t".join(str(r[k]) for k in hdr) + "\n")
print("manifest rows", len(rows))
