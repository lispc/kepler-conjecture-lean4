#!/usr/bin/env python3
"""Emit the 462 face-only graph split trees as Lean `LpCaseTree` literals.

One module `lean/Kepler/Text/LP/M25/Trees.lean` (lane hlp-m25-faceonly-w1).
Terminal payloads carry precision + infeasible flag only (leaf reference =
DFS index `ti`; the LP row data lives in the .dat/pins). Split nodes carry
the HOL split type + split_face vertex list.
"""
import sys, csv
from pathlib import Path

sys.path.insert(0, "/tmp/hlp-m25-faceonly-w1/scripts")
import gen_pins as GP

RES = GP.LANE / "results"
REPO = GP.REPO

TYPE_LEAN = {"tri": ".tri", "quad": ".quad", "pent": ".pent", "hex": ".hex",
             "edge": ".edge", "218": ".s218", "236": ".s236", "mid": ".mid",
             "high": ".high", "add_big": ".addBig"}


def kids_args(faces, case):
    """Replicates gen_pins.walk's child-graph construction."""
    info = case[2][0][2]
    stype, sface = info[0], GP.P.to_list(info[1])
    kids = GP.P.to_list(case[2][1])
    if stype in ("tri", "edge", "236", "218", "high", "mid", "add_big"):
        args = [faces] * len(kids)
    elif stype == "quad":
        s13 = GP.G.split_list(faces, (sface[1], sface[2]))
        s24 = GP.G.split_list(faces, (sface[0], sface[1]))
        args = [s13, s24, s13, s24, faces]
    elif stype in ("pent", "hex"):
        darts = GP.G.rotate_l(GP.G.list_pairs(sface), 1)
        singles = [GP.G.split_list(faces, d) for d in darts]
        if stype == "hex":
            args = [faces] + singles
        else:
            d2 = GP.G.rotate_l(darts, 2)
            twos = [GP.G.split_list(singles[i], d2[i]) for i in range(len(darts))]
            args = [faces] + singles + twos
    assert len(args) == len(kids), (stype, len(args), len(kids))
    return stype, sface, kids, args


def num_leaves(case):
    if case[1] == 0:
        return 1
    return sum(num_leaves(k) for k in GP.P.to_list(case[2][1]))


def num_infeas(case):
    if case[1] == 0:
        return 1 if case[2][0][2][1] else 0
    return sum(num_infeas(k) for k in GP.P.to_list(case[2][1]))


def emit_tree(faces, case, indent, out, ti_ref):
    pad = "  " * indent
    if case[1] == 0:
        term = case[2][0][2]
        prec, inf = term[0], bool(term[1])
        out.append(f"{pad}.terminal ⟨.p{prec}, {'true' if inf else 'false'}, [], [], []⟩")
        ti_ref[0] += 1
        return
    stype, sface, kids, args = kids_args(faces, case)
    face_str = "[" + ", ".join(str(x) for x in sface) + "]"
    out.append(f"{pad}.split ⟨{TYPE_LEAN[stype]}, {face_str}⟩")
    out.append(f"{pad}  [ " + (""))
    # emit children with comma separators
    first = True
    for kid, a in zip(kids, args):
        if not first:
            out[-1] += ","
        first = False
        emit_tree(a, kid, indent + 2, out, ti_ref)
        # after emitting, the last line is the child; separator appended before next
    out.append(f"{pad}  ]")


def main():
    rows = list(csv.DictReader(open(RES / "face_only_graphs.tsv"), delimiter="\t"))
    module = []
    module.append("/-")
    module.append("  Kepler.Text.LP.M25.Trees — 462 face-only multi-terminal graph split")
    module.append("  trees (lane `hlp-m25-faceonly-w1`, 2026-12-10).")
    module.append("")
    module.append("  Generated from the archive `.dat` `root_case` (HOL `lp_certificate_case`):")
    module.append("  each split node carries its HOL split type + `split_face` vertex list;")
    module.append("  each terminal leaf carries precision + `infeasible` flag.  DFS terminal")
    module.append("  order (`LpCaseTree.dfsTerminals`) is the archive record order `t%04d`.")
    module.append("")
    module.append("  No axiom / sorry / admit / native_decide.")
    module.append("-/")
    module.append("import Kepler.Text.LP.LPSchema")
    module.append("")
    module.append("set_option maxRecDepth 1000000")
    module.append("")
    module.append("namespace Kepler.Text.LP.M25.Trees")
    module.append("")
    module.append("open Kepler.Text.LP")
    module.append("")
    stats = []
    # group by dat so each .dat is decoded once
    by_dat = {}
    for r in rows:
        by_dat.setdefault(r["dat"], []).append(r)
    for dat, grp in by_dat.items():
        certs = [GP.P.to_cert(v) for v in GP.P.to_list(GP.P.read_marshal(str(GP.BIN / dat)))]
        for r in grp:
            hid, gi = r["hid"], int(r["gi"])
            cert = certs[gi]
            _, faces0 = GP.G.parse_record(cert["hypermap_string"])
            n = num_leaves(cert["root_case"])
            ni = num_infeas(cert["root_case"])
            assert n == int(r["n_terminals"]), (hid, n, r["n_terminals"])
            assert ni == int(r["n_infeasible"]), (hid, ni, r["n_infeasible"])
            out = []
            ti_ref = [0]
            emit_tree(faces0, cert["root_case"], 1, out, ti_ref)
            assert ti_ref[0] == n
            module.append(f"/-- `{hid}` (`{dat}` #{gi}): {n} terminals, {ni} infeasible. -/")
            module.append(f"def t{hid} : LpCaseTree :=")
            module.extend(out)
            module.append("")
            stats.append((hid, n, ni))
    module.append("/-- All 462 (graph id, tree) pairs. -/")
    module.append("def allTrees : List (String × LpCaseTree) :=")
    module.append("  [" + ", ".join(f"(\"{h}\", t{h})" for h, _, _ in stats) + "]")
    module.append("")
    module.append("theorem allTrees_length : allTrees.length = 462 := rfl")
    module.append("")
    # spot-check tree encodings (one graph per split family mix; decide is small)
    checks = []
    seen = set()
    for hid, n, ni in stats:
        pass
    # pick first graph of each (quad), (pent), (hex), (quad,pent), (quad,hex) class
    import collections
    def tkey(hid):
        return hid
    # simple: first 3 and a pent/hex graph chosen by n_terminals diversity
    import csv as _csv
    uni = {r["hid"]: r for r in _csv.DictReader(open(RES / "face_only_graphs.tsv"), delimiter="\t")}
    chosen = list(stats[:2])
    for want in ("pent", "hex"):
        for hid, n, ni in stats:
            if hid in [c[0] for c in chosen]:
                continue
            # split type column not in this tsv; use the universe tsv
            u = _csv.DictReader(open(GP.LANE / "results/face_only_graphs.tsv"), delimiter="\t")
            break
    # pick pent/hex graphs from the S0 universe table
    s0 = {r["hid"]: r for r in _csv.DictReader(
        open("/Users/zhangzhuo/c17_backup/lane_snapshots/hlp-m25-multiterm-s0-w1/m25_universe.tsv"),
        delimiter="\t")}
    for want in ("pent", "hex"):
        for hid, n, ni in stats:
            st = s0[hid]["split_types"]
            if want in st and hid not in [c[0] for c in chosen]:
                chosen.append((hid, n, ni))
                break
    for hid, n, ni in chosen:
        module.append(f"theorem t{hid}_counts : t{hid}.countTerminals = {n} ∧ t{hid}.countInfeasible = {ni} := by decide")
        checks.append(hid)
    module.append("")
    module.append("#print axioms allTrees_length")
    for hid in checks:
        module.append(f"#print axioms t{hid}_counts")
    module.append("")
    module.append("end Kepler.Text.LP.M25.Trees")
    dst = Path("/tmp/hlp-m25-faceonly-w1/pool/lean/Kepler/Text/LP/M25/Trees.lean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text("\n".join(module) + "\n")
    print("wrote", dst, len(module), "lines")


def run():
    sys.setrecursionlimit(2000000)
    main()


if __name__ == "__main__":
    import threading
    threading.stack_size(1024 * 1024 * 1024)
    th = threading.Thread(target=run)
    th.start()
    th.join()
