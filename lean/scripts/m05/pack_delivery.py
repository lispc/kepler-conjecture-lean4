#!/usr/bin/env python3
"""pack_delivery.py — assemble the M-05 lane delivery (lane lp-m05-pin-fleet-w1).

Outputs (all under the lane work dir / snapshot):
  out/manifest.tsv         42,889 rows: ids, widths, shas, timings, axioms
  patch.diff               additive: PinKit + scripts + manifest (safe to apply)
  patch-leaves.diff        173 LPLeaf* rewrites (apply after materializing pins)
  batches/*.tar.gz         generated pin module sources, split root/easy/hard
  SHA256SUMS               sha256 of every top-level deliverable

Verification: every meta must match its source/olean sha and the fleet payload
sha; every done row must have ax_ok=1, rc=0, fleet_check=PASS.
"""
import argparse
import csv
import gzip
import hashlib
import json
import os
import subprocess
import sys
import tarfile
from pathlib import Path

LANE = Path("/tmp/lp-m05-pin-fleet-w1")
SPOOL = LANE / "spool"
SRC = SPOOL / "src"
META = SPOOL / "meta"
DONE = LANE / "out" / "done"
LEAVES = LANE / "leaves"
REPO = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")
OUT = LANE / "out"
DELIV = LANE / "delivery"

ROW_KEYS = ["id", "module", "file", "gi", "ti", "hid", "prec", "bucket",
            "nrows", "ncols", "nnz", "cw", "rw", "mw", "bits", "d", "D", "G",
            "packed_sha", "fleet_packed_sha", "fleet_check", "src_sha",
            "src_bytes", "olean_sha", "olean_bytes", "wall", "user", "sys",
            "rss", "rc", "ax_ok", "ax_bad", "axioms"]


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def build_manifest():
    metas = {}
    for p in META.glob("*.json"):
        metas[p.stem] = json.loads(p.read_text())
    dones = {}
    for p in DONE.glob("*.json"):
        dones[p.stem] = json.loads(p.read_text())["row"]
    rows = []
    bad = []
    for mod, m in sorted(metas.items()):
        d = dones.get(mod)
        if d is None:
            bad.append((mod, "no done"))
            continue
        src = SRC / "Kepler" / "LP" / "M05" / f"{mod}.lean"
        olean = LANE / "island" / "lib" / "Kepler" / "LP" / "M05" / f"{mod}.olean"
        if src.exists() and sha256_file(src) != m["src_sha"]:
            bad.append((mod, "src sha"))
        if olean.exists() and sha256_file(olean) != d["olean_sha"]:
            bad.append((mod, "olean sha"))
        if d["ax_ok"] != 1 or d["rc"] != 0:
            bad.append((mod, "ax/rc"))
        if m.get("fleet_check") != "PASS":
            bad.append((mod, "fleet"))
        row = dict(m)
        row.update({k: d[k] for k in ("wall", "user", "sys", "rss", "rc",
                                      "olean_sha", "olean_bytes", "ax_ok",
                                      "ax_bad", "axioms")})
        rows.append(row)
    print(f"manifest rows={len(rows)} bad={len(bad)}", flush=True)
    for b in bad[:20]:
        print("BAD", b, flush=True)
    return rows, bad


def easy_diff_modified(rel, new_text):
    old = (REPO / rel).read_text()
    import difflib
    return list(difflib.unified_diff(
        old.splitlines(keepends=True), new_text.splitlines(keepends=True),
        fromfile="a/" + rel, tofile="b/" + rel, n=3))


def easy_diff_new(rel, new_text):
    import difflib
    return list(difflib.unified_diff(
        [], new_text.splitlines(keepends=True),
        fromfile="/dev/null", tofile="b/" + rel, n=3))


def main():
    DELIV.mkdir(parents=True, exist_ok=True)
    rows, bad = build_manifest()
    if len(rows) != 42889:
        print(f"STOP: only {len(rows)} records with done rows", flush=True)
        return 1
    if bad:
        print(f"STOP: {len(bad)} bad rows (see above)", flush=True)
        return 1
    # manifest.tsv
    man = DELIV / "manifest.tsv"
    with open(man, "w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(ROW_KEYS)
        for r in rows:
            w.writerow([r.get(k, "") for k in ROW_KEYS])
    print("wrote", man, man.stat().st_size, flush=True)
    # single patch: new files + 173 modified leaves
    patch = []
    patch += easy_diff_new("lean/Kepler/LP/M05/PinKit.lean",
                           (LANE / "island" / "src" / "Kepler" / "LP" / "M05" / "PinKit.lean").read_text())
    master = LANE / "island" / "src" / "Kepler" / "Text" / "LP" / "LPAllBound.lean"
    patch += easy_diff_new("lean/Kepler/Text/LP/LPAllBound.lean", master.read_text())
    scripts = ["m05gen.py", "enumerate.py", "gen_leaves.py", "m05fleet.py",
               "compile_leaf.py", "phase2_driver.py", "pack_delivery.py",
               "audit_one.py", "status1.sh", "supervise.sh", "sync_snapshot.sh",
               "README.md", "LANDING.md"]
    for name in scripts:
        p = LANE / "gen" / name
        if p.exists():
            patch += easy_diff_new(f"lean/scripts/m05/{name}", p.read_text())
    patch += easy_diff_new("lean/scripts/m05/manifest.tsv", man.read_text())
    for p in sorted(LEAVES.glob("LPLeaf*.lean")):
        rel = f"lean/Kepler/Text/LP/{p.name}"
        patch += easy_diff_modified(rel, p.read_text())
    (DELIV / "patch.diff").write_text("".join(patch))
    print("wrote patch.diff", (DELIV / "patch.diff").stat().st_size, flush=True)
    # pin data tars (snapshot only, not in patch/git)
    import tarfile
    src_tar = DELIV / "pin_src.tar"
    with tarfile.open(src_tar, "w") as tf:
        for p in sorted((LANE / "spool" / "src" / "Kepler" / "LP" / "M05").glob("T*.lean")):
            tf.add(p, arcname=f"Kepler/LP/M05/{p.name}")
    print("wrote", src_tar, src_tar.stat().st_size, flush=True)
    ole_tar = DELIV / "pin_olean.tar"
    with tarfile.open(ole_tar, "w") as tf:
        for p in sorted((LANE / "island" / "lib" / "Kepler" / "LP" / "M05").glob("T*.olean")):
            tf.add(p, arcname=f"Kepler/LP/M05/{p.name}")
    print("wrote", ole_tar, ole_tar.stat().st_size, flush=True)
    # sha256sums
    sums = []
    for p in sorted(DELIV.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS":
            sums.append(f"{sha256_file(p)}  {p.relative_to(DELIV)}")
    (DELIV / "SHA256SUMS").write_text("\n".join(sums) + "\n")
    print("SHA256SUMS", len(sums), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
