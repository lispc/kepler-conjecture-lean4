#!/usr/bin/env python3
"""m05fleet.py — M-05 pin fleet driver (lane lp-m05-pin-fleet-w1).

Subcommands:
  sample  --n 16                # Phase 0: stratified sample, serial 1 lean
  gen     [--limit N]           # generate per-record pin modules into spool/
  run     --workers 2           # compile spool modules (<=2 lean), resumable
  status                        # done/fail counters

Artifacts under /tmp/lp-m05-pin-fleet-w1/:
  work/manifest_all_bound.tsv   # enumerate.py output (42,889 rows)
  spool/src/Kepler/LP/M05/T<id>.lean
  spool/meta/T<id>.json         # generation meta (packed/source sha, widths)
  island/lib/Kepler/LP/M05/T<id>.olean
  out/done/T<id>.json           # compile result (row + axioms)
  out/rows.tsv                  # one row per compiled record
  logs/

Rules: lean subprocesses <=2 (user-approved), nice -n 19, LEAN_PATH island
first (0 symlink), sources/oleans kept for the leaf assembly.
"""
import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

sys.setrecursionlimit(2_000_000)
sys.path.insert(0, str(Path(__file__).resolve().parent))
import m05gen as MG  # noqa: E402

LANE = Path("/tmp/lp-m05-pin-fleet-w1")
SPOOL = LANE / "spool"
SRC = SPOOL / "src"
META = SPOOL / "meta"
DONE = LANE / "out" / "done"
LOGS = LANE / "logs"
ROWS = LANE / "out" / "rows.tsv"
MANIFEST = LANE / "work" / "manifest_all_bound.tsv"
ISLAND_LIB = LANE / "island" / "lib"
LEAN = Path("/Users/zhangzhuo/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean")
REPO = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")
MP = REPO / "lean" / ".lake" / "packages"
LEAN_PATH = ":".join([
    str(ISLAND_LIB),
    str(MP / "Cli/.lake/build/lib/lean"),
    str(MP / "batteries/.lake/build/lib/lean"),
    str(MP / "Qq/.lake/build/lib/lean"),
    str(MP / "aesop/.lake/build/lib/lean"),
    str(MP / "proofwidgets/.lake/build/lib/lean"),
    str(MP / "importGraph/.lake/build/lib/lean"),
    str(MP / "LeanSearchClient/.lake/build/lib/lean"),
    str(MP / "plausible/.lake/build/lib/lean"),
    str(MP / "mathlib/.lake/build/lib/lean"),
    str(REPO / "lean" / ".lake/build/lib/lean"),
    "/Users/zhangzhuo/.elan/toolchains/leanprover--lean4---v4.32.2/lib/lean",
])
RE_TIME = re.compile(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys")
RE_RSS = re.compile(r"(\d+)  maximum resident set size")
RE_AX = re.compile(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

AX_EXPECT = {
    "dual_check": "[propext]",
    "gamma_lt": "[]",
    "pin": "[propext, Classical.choice, Quot.sound]",
}


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def atomic_write(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = str(path) + ".tmp"
    with open(tmp, "w") as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def load_manifest():
    rows = []
    with open(MANIFEST) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            rows.append(r)
    return rows


def done_index():
    return {p.stem: p for p in DONE.glob("*.json")} if DONE.exists() else {}


def done_index_fleet():
    """Fleet done JSONs indexed by slug (stemG<gi>T<ti>)."""
    idx = {}
    for p in (LANE / "fleet" / "shards").glob("full_s*/done/*.json"):
        idx[p.stem] = p
    return idx


def fleet_slug(r):
    stem = r["file"].rsplit(".", 1)[0].replace("_", "")
    return f"{stem}G{r['gi']}T{r['ti']}"


def gen_one(r):
    """Generate one record module; returns meta dict (with expected shas)."""
    rec = MG.build(r["file"], int(r["gi"]), int(r["ti"]))
    m = rec["meta"]
    if m["hid"] != r["hid"]:
        raise SystemExit(f"hid mismatch {r}: {m['hid']} vs {r['hid']}")
    mod = r["module"]
    src = SRC / "Kepler" / "LP" / "M05" / f"{mod}.lean"
    txt = MG.emit(rec, src)
    fp = MG.fleet_payload(rec["core"])
    fleet_hex = format(fp["packed"], "x")
    meta = dict(
        id=r["id"], module=mod, file=r["file"], gi=int(r["gi"]), ti=int(r["ti"]),
        hid=m["hid"], prec=m["prec"], bucket=r["bucket"], nterms=int(r["nterms"]),
        nrows=rec["spec"]["nrows"], ncols=rec["spec"]["ncols"],
        nnz=rec["spec"]["nnz"], cw=rec["spec"]["cw"], rw=rec["spec"]["rw"],
        mw=rec["spec"]["mw"], bits=rec["spec"]["bits"],
        ln_start=m["ln_start"], ln_len=m["ln_len"], D=m["D"], G=m["G"], d=m["d"],
        packed_sha=hashlib.sha256(format(rec["spec"]["packed"], "x").encode()).hexdigest(),
        fleet_packed_sha=hashlib.sha256(fleet_hex.encode()).hexdigest(),
        fleet_bits=fp["bits"], fleet_cw=fp["cw"], fleet_rw=fp["rw"], fleet_mw=fp["mw"],
        src_sha=hashlib.sha256(txt.encode()).hexdigest(), src_bytes=len(txt),
        gen_ver=MG.GEN_VERSION,
    )
    atomic_write(META / f"{mod}.json", json.dumps(meta, indent=1))
    return meta


def verify_fleet(meta, fleet_idx):
    p = fleet_idx.get(fleet_slug(meta))
    if p is None:
        return "nojson"
    row = json.load(open(p))["row"]
    ok = (meta["fleet_packed_sha"] == row[13]
          and meta["fleet_bits"] == row[12]
          and (meta["fleet_cw"], meta["fleet_rw"], meta["fleet_mw"])
          == (row[9], row[10], row[11]))
    return "PASS" if ok else "FAIL"


GUARD_RSS = 24e9          # global lean RSS ceiling (AGENTS §4)
GUARD_SELF = 6.6e9        # this lane's per-record peak (measured 6.1-6.35 GB)


def sys_pressure():
    try:
        out = subprocess.run(["sysctl", "-n", "kern.memorystatus_vm_pressure_level"],
                             capture_output=True, text=True)
        return int(out.stdout.strip())
    except Exception:
        return 1


def total_lean_rss():
    try:
        pids = subprocess.run(["pgrep", "-x", "lean"], capture_output=True, text=True)
        pidlist = pids.stdout.split()
        if not pidlist:
            return 0
        out = subprocess.run(["ps", "-o", "rss=", "-p", ",".join(pidlist)],
                             capture_output=True, text=True)
        return sum(int(x) for x in out.stdout.split()) * 1024
    except Exception:
        return 0


def guard_wait(log=None):
    """Global guard (AGENTS §4): pressure <2 AND total lean RSS + self <= 24 GB."""
    while True:
        pr = sys_pressure()
        rss = total_lean_rss()
        if pr < 2 and rss + GUARD_SELF <= GUARD_RSS:
            return
        if log:
            log(f"guard wait: pressure={pr} leanRSS={rss/1e9:.1f}GB")
        time.sleep(15)


def compile_one(meta, keep=True):
    mod = meta["module"]
    src = SRC / "Kepler" / "LP" / "M05" / f"{mod}.lean"
    olean = ISLAND_LIB / "Kepler" / "LP" / "M05" / f"{mod}.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    guard_wait()
    t0 = time.time()
    env = dict(os.environ, LEAN_PATH=LEAN_PATH)
    cmd = ["/usr/bin/time", "-l", "nice", "-n", "19", str(LEAN),
           "-j", "1", "--threads", "1", "-o", str(olean), str(src)]
    p = subprocess.run(cmd, cwd=str(SRC), env=env, capture_output=True, text=True)
    wall_lean = time.time() - t0
    m1 = RE_TIME.search(p.stderr)
    m2 = RE_RSS.search(p.stderr)
    wall = float(m1.group(1)) if m1 else wall_lean
    user = float(m1.group(2)) if m1 else 0.0
    syss = float(m1.group(3)) if m1 else 0.0
    rss = int(m2.group(1)) if m2 else 0
    got = {}
    for name, kind, axs in RE_AX.findall(p.stdout):
        got[name.split(".")[-1]] = "[" + axs.strip() + "]" if kind.startswith("depends") else "[]"
    bad = []
    for k, exp in AX_EXPECT.items():
        if got.get(k) != exp:
            bad.append(f"{k}={got.get(k)} want {exp}")
    if len(got) != 3:
        bad.append(f"got {len(got)} axioms prints")
    olean_bytes = olean.stat().st_size if olean.exists() else 0
    row = dict(meta)
    row.update(wall=round(wall, 2), user=round(user, 2), sys=round(syss, 2),
               rss=rss, rc=p.returncode, olean_bytes=olean_bytes,
               olean_sha=sha256_file(olean) if olean_bytes else "",
               axioms=";".join(f"{k}:{v}" for k, v in sorted(got.items())),
               ax_ok=(1 if (p.returncode == 0 and not bad) else 0),
               ax_bad=";".join(bad), ts=time.strftime("%Y-%m-%dT%H:%M:%S"))
    atomic_write(DONE / f"{mod}.json", json.dumps(dict(row=row), indent=1))
    if not keep:
        if src.exists():
            src.unlink()
        if olean.exists():
            olean.unlink()
    return row


ROW_HEADER = ["id", "module", "file", "gi", "ti", "hid", "prec", "bucket",
              "nrows", "ncols", "nnz", "cw", "rw", "mw", "bits", "d", "D", "G",
              "packed_sha", "fleet_packed_sha", "fleet_check", "src_bytes",
              "src_sha", "olean_bytes", "olean_sha", "wall", "user", "sys",
              "rss", "rc", "ax_ok", "ax_bad", "axioms", "gen_ver", "ts"]


def append_row(row, lock=None):
    line = "\t".join(str(row.get(k, "")) for k in ROW_HEADER)
    with open(ROWS, "a") as f:
        f.write(line + "\n")
        f.flush()
        os.fsync(f.fileno())


def cmd_sample(args):
    rows = load_manifest()
    fleet_idx = done_index_fleet()
    # stratified: per bucket per precision pick lowest/highest rows and a median
    import collections
    by = collections.defaultdict(list)
    for r in rows:
        by[(r["bucket"], int(r["prec"]))].append(r)
    picks = []
    for key in sorted(by):
        lst = sorted(by[key], key=lambda r: int(r["rows"]))
        if not args.buckets or key[0] in args.buckets:
            if not args.precs or key[1] in args.precs:
                picks.append(lst[0])
                picks.append(lst[len(lst) // 2])
                picks.append(lst[-1])
    # dedupe and cap
    seen, sel = set(), []
    for r in picks:
        if r["id"] in seen:
            continue
        seen.add(r["id"])
        sel.append(r)
    if args.n:
        sel = sel[:args.n]
    print(f"sample {len(sel)} records", flush=True)
    ROWS.parent.mkdir(parents=True, exist_ok=True)
    if not ROWS.exists():
        atomic_write(ROWS, "\t".join(ROW_HEADER) + "\n")
    done = done_index()
    for i, r in enumerate(sel):
        if r["module"] in done:
            print(f"[{i+1}/{len(sel)}] {r['id']} skip(done)", flush=True)
            continue
        t0 = time.time()
        meta = gen_one(r)
        ver = verify_fleet(meta, fleet_idx)
        row = compile_one(meta)
        row["fleet_check"] = ver
        append_row(row)
        print(f"[{i+1}/{len(sel)}] {r['id']} {r['bucket']} p{r['prec']} "
              f"rows={meta['nrows']} nnz={meta['nnz']} "
              f"wall={row['wall']} user={row['user']} rss={row['rss']/1e9:.2f}GB "
              f"olean={row['olean_bytes']} ax={row['ax_ok']} fleet={ver} "
              f"gen={time.time()-t0-row['wall']:.2f}s", flush=True)
        if row["rc"] != 0 or row["ax_ok"] != 1 or ver != "PASS":
            print("  FAIL:", row["ax_bad"], row["rc"], flush=True)
            return 1
    return 0


def cmd_gen(args):
    rows = load_manifest()
    fleet_idx = done_index_fleet()
    metas = list(META.glob("*.json")) if META.exists() else []
    have = {p.stem for p in metas}
    n = 0
    fails = []
    for r in rows:
        if r["module"] in have:
            continue
        try:
            meta = gen_one(r)
        except Exception as e:  # noqa: BLE001
            fails.append((r["id"], repr(e)))
            print(f"GEN FAIL {r['id']}: {e}", flush=True)
            if len(fails) > 20:
                print("too many gen failures, aborting", flush=True)
                return 1
            continue
        ver = verify_fleet(meta, fleet_idx)
        meta["fleet_check"] = ver
        atomic_write(META / f"{r['module']}.json", json.dumps(meta, indent=1))
        n += 1
        if n % 500 == 0:
            print(f"gen {n} (last {r['id']})", flush=True)
        if ver != "PASS":
            print(f"FLEET VERIFY {ver} for {r['id']}", flush=True)
            return 1
        if args.limit and n >= args.limit:
            break
    print(f"generated {n} records", flush=True)
    atomic_write(SPOOL / "GEN_DONE", json.dumps(dict(gen_ver=MG.GEN_VERSION,
                 ts=time.strftime("%Y-%m-%dT%H:%M:%S"))))
    return 0


def cmd_run(args):
    rows = load_manifest()
    done = done_index()
    seen = set(done)
    work = []
    for r in rows:
        mod = r["module"]
        if mod in seen:
            continue
        p = META / f"{mod}.json"
        if p.exists():
            work.append(p)
            seen.add(mod)
    print(f"run: {len(seen)} already done/generated?, {len(work)} ready, "
          f"{args.workers} workers, dynamic refill", flush=True)
    if not ROWS.exists():
        atomic_write(ROWS, "\t".join(ROW_HEADER) + "\n")
    lock = threading.Lock()
    stop = threading.Event()
    counter = {"done": 0, "fail": 0}
    gen_done = SPOOL / "GEN_DONE"

    def refill():
        new = []
        for r in rows:
            mod = r["module"]
            if mod in seen:
                continue
            p = META / f"{mod}.json"
            if p.exists():
                new.append(p)
                seen.add(mod)
        return new

    def worker(wid):
        while not stop.is_set():
            p = None
            with lock:
                if work:
                    p = work.pop(0)
                elif gen_done.exists():
                    return
            if p is None:
                time.sleep(5)
                with lock:
                    work.extend(refill())
                continue
            meta = json.loads(Path(p).read_text())
            try:
                row = compile_one(meta)
            except Exception as e:  # noqa: BLE001
                print(f"W{wid} EXC {meta['module']}: {e}", flush=True)
                with lock:
                    counter["fail"] += 1
                continue
            with lock:
                append_row(row)
                counter["done"] += 1
                if row["rc"] != 0 or row["ax_ok"] != 1:
                    counter["fail"] += 1
                    print(f"W{wid} FAIL {meta['module']} rc={row['rc']} {row['ax_bad']}", flush=True)
                if counter["done"] % 100 == 0 or counter["done"] <= 4:
                    print(f"progress done={counter['done']} fail={counter['fail']} "
                          f"last={row['id']} wall={row['wall']} user={row['user']} "
                          f"rss={row['rss']/1e9:.1f}GB", flush=True)

    threads = [threading.Thread(target=worker, args=(i,), daemon=True)
               for i in range(args.workers)]
    for t in threads:
        t.start()
    last_report = time.time()
    while any(t.is_alive() for t in threads):
        time.sleep(30)
        if time.time() - last_report > 300:
            with lock:
                print(f"[monitor] done={counter['done']} fail={counter['fail']} "
                      f"queue={len(work)} seen={len(seen)}", flush=True)
            last_report = time.time()
    print(f"DONE done={counter['done']} fail={counter['fail']}", flush=True)
    return 0 if counter["fail"] == 0 else 1


def cmd_status(args):
    rows = list(csv.DictReader(open(ROWS), delimiter="\t")) if ROWS.exists() else []
    metas = list(META.glob("*.json")) if META.exists() else []
    done = done_index()
    ok = sum(1 for r in rows if r["ax_ok"] == "1")
    fail = sum(1 for r in rows if r["ax_ok"] != "1")
    print(f"generated={len(metas)} done={len(done)} rows={len(rows)} ok={ok} fail={fail}")
    if rows:
        import statistics
        us = [float(r["user"]) for r in rows if r["user"]]
        ws = [float(r["wall"]) for r in rows if r["wall"]]
        print(f"user mean={statistics.mean(us):.2f}s median={statistics.median(us):.2f}s "
              f"sum={sum(us)/3600:.2f} CPU·h; wall mean={statistics.mean(ws):.2f}s "
              f"sum={sum(ws)/3600:.2f}h")
    return 0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("sample")
    s.add_argument("--n", type=int, default=16)
    s.add_argument("--buckets", nargs="*", default=[])
    s.add_argument("--precs", nargs="*", type=int, default=[])
    g = sub.add_parser("gen")
    g.add_argument("--limit", type=int, default=0)
    g.add_argument("--srcdir", default=None,
                   help="pin module output dir (default spool/src); landing uses "
                        "<repo>/lean/Kepler/LP/M05 via --srcdir")
    r = sub.add_parser("run")
    r.add_argument("--workers", type=int, default=2)
    rp = sub.add_parser("retry-fails")
    rp.add_argument("--workers", type=int, default=2)
    sub.add_parser("rebuild-rows")
    sub.add_parser("status")
    a = ap.parse_args()
    global SRC
    if getattr(a, "srcdir", None):
        SRC = Path(a.srcdir)
    LANE.mkdir(exist_ok=True)
    for d in (SRC, META, DONE, LOGS, LANE / "out"):
        d.mkdir(parents=True, exist_ok=True)
    if a.cmd == "sample":
        return cmd_sample(a)
    if a.cmd == "gen":
        return cmd_gen(a)
    if a.cmd == "run":
        return cmd_run(a)
    if a.cmd == "retry-fails":
        bad = []
        for p in DONE.glob("*.json"):
            r = json.loads(p.read_text())["row"]
            if r.get("ax_ok") != 1 or r.get("rc") != 0:
                bad.append(p)
        print(f"retrying {len(bad)} failed records", flush=True)
        for p in bad:
            p.unlink()
        # fall through to run over only the missing ones
        ns = argparse.Namespace(workers=a.workers)
        return cmd_run(ns)
    if a.cmd == "rebuild-rows":
        dones = done_index()
        with open(ROWS, "w") as f:
            f.write("\t".join(ROW_HEADER) + "\n")
            for p in sorted(dones.values()):
                r = json.loads(p.read_text())["row"]
                f.write("\t".join(str(r.get(k, "")) for k in ROW_HEADER) + "\n")
        print(f"rebuilt rows.tsv from {len(dones)} done JSONs")
        return 0
    if a.cmd == "status":
        return cmd_status(a)
    return 0


if __name__ == "__main__":
    sys.exit(main())
