#!/usr/bin/env python3
"""Batch reduced-pin certificate extractor for the 462 face-only graphs.

Row universe per terminal = FULL model U (root97 + ineq106 + ineq119/120)
  + ALL record-listed rows (plate: any family)  [so a certificate always exists]
  + split-path guards  + diag_lo (std=false)
Channels: bound (max lnsum < 12, dual certificate) or Farkas (rows infeasible).

Output: results/pin_certs.tsv + results/certs/<hid>_t<ti>.json
"""
import sys, csv, json, time, collections, math
from pathlib import Path

sys.path.insert(0, "/tmp/hlp-m25-faceonly-w1/scripts")
import gen_pins as GP

LANE = GP.LANE
RES = LANE / "results"
CERTS = RES / "certs"
RES.mkdir(exist_ok=True)
CERTS.mkdir(exist_ok=True)


def process_graph(dat, gi, hid, log):
    _, faces0, cert = GP.load_graph(dat, gi)
    Hroot = GP.G.Hyp(faces0)
    leaves = list(GP.walk(faces0, cert["root_case"], [], True, ()))
    out = []
    for ti, (ft, term, guards, std, pt) in enumerate(leaves):
        if term[1]:
            out.append(dict(hid=hid, dat=dat, gi=gi, ti=ti, prec=term[0], std=int(std),
                            path=">".join(f"{s}{k}" for s, k in pt), kind="infeasible",
                            n_rows=0, n_support=0, D=0, G=0, fams="", rows=[]))
            continue
        H = GP.G.Hyp(ft)
        tag = f"{hid}_t{ti:04d}"
        res = GP.certify_terminal(H, term, guards, std, Hroot, None, tag)
        if res["kind"] == "none":
            out.append(dict(hid=hid, dat=dat, gi=gi, ti=ti, prec=term[0], std=int(std),
                            path=">".join(f"{s}{k}" for s, k in pt), kind="none",
                            n_rows=len(res["rows"]), n_support=0, D=0, G=0, fams="", rows=[],
                            cols=[]))
            print(f"  NONE {tag}", flush=True)
            continue
        supp = [i for i, v in enumerate(res["Y"]) if v]
        fams = sorted({res["rows"][i]["fam"] for i in supp})
        rec = dict(hid=hid, dat=dat, gi=gi, ti=ti, prec=term[0], std=int(std),
                   path=">".join(f"{s}{k}" for s, k in pt),
                   kind=res["kind"], n_rows=len(res["rows"]), n_support=len(supp),
                   D=res["D"], G=res["G"], fams=";".join(fams),
                   rows=[dict(tag=res["rows"][i]["tag"], src=res["rows"][i]["src"],
                              fam=res["rows"][i]["fam"], b=res["rows"][i]["b"],
                              row={f"{c[0]}@{c[1]}": v for c, v in res["rows"][i]["row"].items()},
                              Y=res["Y"][i]) for i in supp],
                   cols=[f"{c[0]}@{c[1]}" for c in res["univ_cols"]])
        out.append(rec)
        print(f"  {tag} {res['kind']} supp={len(supp)} fams={len(fams)} {fams[:6]}", flush=True)
    return out


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    rows = list(csv.DictReader(open(RES / "face_only_graphs.tsv"), delimiter="\t"))
    if limit:
        rows = rows[:limit]
    PG = RES / "per_graph"; PG.mkdir(exist_ok=True)
    hdr = "hid\tdat\tgi\tti\tprec\tstd\tpath\tkind\tn_rows\tn_support\tD\tG\tfams\n"
    t0 = time.time()
    n = 0
    famstat = collections.Counter()
    kindstat = collections.Counter()
    done = set()
    dpath = RES / "batch_done.txt"
    if dpath.exists():
        done = set(dpath.read_text().split())
    dmark = open(dpath, "a")
    for k, r in enumerate(rows):
        if r["hid"] in done:
            continue
        datas = process_graph(r["dat"], int(r["gi"]), r["hid"], None)
        with open(PG / f"{r['hid']}.tsv", "w") as tsv:
            tsv.write(hdr)
            for rec in datas:
                tsv.write(f"{rec['hid']}\t{rec['dat']}\t{rec['gi']}\t{rec['ti']}\t{rec['prec']}\t{rec['std']}\t"
                          f"{rec['path']}\t{rec['kind']}\t{rec['n_rows']}\t{rec['n_support']}\t{rec['D']}\t{rec['G']}\t{rec['fams']}\n")
                if rec["kind"] not in ("infeasible", "none"):
                    json.dump(rec, open(CERTS / f"{rec['hid']}_t{rec['ti']:04d}.json", "w"))
                    kindstat[rec["kind"]] += 1
                    for f in rec["fams"].split(";"):
                        if f:
                            famstat[f] += 1
        dmark.write(r["hid"] + "\n"); dmark.flush()
        n += len(datas)
        print(f"[{k + 1}/{len(rows)}] {r['hid']} terms={len(datas)} elapsed={time.time() - t0:.0f}s total={n}", flush=True)
    print("KINDS", kindstat)
    print("FAMS", famstat)


def run():
    sys.setrecursionlimit(2000000)
    main()


if __name__ == "__main__":
    import threading
    threading.stack_size(1024 * 1024 * 1024)
    th = threading.Thread(target=run)
    th.start()
    th.join()
