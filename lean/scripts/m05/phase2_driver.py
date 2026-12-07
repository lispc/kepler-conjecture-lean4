#!/usr/bin/env python3
"""phase2_driver.py — LP Phase 2: compile 173 bound leaves + master assembly.

Order = LPIds.lpTerminalBoundIds order: Root00..Root76, Easy00..Easy17,
Hard00..Hard77 (173 chunks, 42,889 records).

Guard (per user order 2026-12-07): before every lean compile require
pressure<2 AND (global lean count < 4) AND (total lean RSS + 7.0 GB <= 24 GB);
wait 15 s otherwise. One lean at a time (serial), never xargs fan-out.

Outputs: out/leaves.tsv (173 rows: leaf/rc/wall/user/rss/olean/axioms),
out/master.json, logs/leaf_*.json, logs/master_LPAllBound.log.
Stops immediately on the first rc!=0 (no retry masking).
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

LANE = Path("/tmp/lp-m05-pin-fleet-w1")
SRC = LANE / "island" / "src"
LEAVES = LANE / "leaves"
OUT = LANE / "out"
LOGS = LANE / "logs"
GEN = LANE / "gen"
GUARD_RSS = 24e9
SELF_NEED = 7.0e9


def sys_pressure():
    try:
        return int(subprocess.run(["sysctl", "-n", "kern.memorystatus_vm_pressure_level"],
                                  capture_output=True, text=True).stdout.strip())
    except Exception:
        return 1


def lean_pids():
    out = subprocess.run(["pgrep", "-x", "lean"], capture_output=True, text=True)
    return out.stdout.split()


def total_rss():
    pids = lean_pids()
    if not pids:
        return 0
    out = subprocess.run(["ps", "-o", "rss=", "-p", ",".join(pids)],
                         capture_output=True, text=True)
    return sum(int(x) for x in out.stdout.split()) * 1024


def guard_wait():
    while True:
        pr, rss, n = sys_pressure(), total_rss(), len(lean_pids())
        if pr < 2 and n < 4 and rss + SELF_NEED <= GUARD_RSS:
            return
        print(f"guard wait: pressure={pr} leans={n} rss={rss/1e9:.1f}GB", flush=True)
        time.sleep(15)


def leaf_order():
    order = [f"LPLeafRoot{i:02d}" for i in range(77)]
    order += [f"LPLeafEasy{i:02d}" for i in range(18)]
    order += [f"LPLeafHard{i:02d}" for i in range(78)]
    for name in order:
        assert (LEAVES / f"{name}.lean").exists(), name
    assert len(order) == 173
    return order


def compile_leaf(name):
    guard_wait()
    log = LOGS / f"leaf_{name}.json"
    p = subprocess.run([sys.executable, "-I", str(GEN / "compile_leaf.py"), name, "--keep"],
                       capture_output=True, text=True)
    log.write_text(p.stdout + p.stderr)
    try:
        d = json.loads(p.stdout)
    except Exception:
        return dict(leaf=name, rc=99, wall=0, user=0, rss=0, olean_bytes=0,
                    axioms={}, err=p.stdout[-2000:] + p.stderr[-2000:])
    return d


def chain_expr(proofs):
    """Left-nested append tree -> nested allPinned_append applications."""
    if len(proofs) == 1:
        return proofs[0]
    return f"(allPinned_append {chain_expr(proofs[:-1])} {proofs[-1]})"


def build_master():
    chunks = leaf_order()
    imports = "\n".join(f"import Kepler.Text.LP.{c}" for c in chunks)
    root = [f"lpAllRoot{i:02d}Pinned" for i in range(77)]
    easy = [f"lpAllEasy{i:02d}Pinned" for i in range(18)]
    hard = [f"lpAllHard{i:02d}Pinned" for i in range(78)]
    txt = f'''/-
  Kepler/Text/LP/LPAllBound — M-05 LP Phase 2 master assembly (lane
  lp-m05-pin-fleet-w1, 2026-12-07).  Aggregates the 173 bound chunk bindings
  (`lpAll<Chunk>Pinned : AllLpTerminalCertifiedPinned lp<Seg>Ids<NN>`) into
  `AllLpTerminalCertifiedPinned lpTerminalBoundIds` (42,889 records), plus the
  frozen bridge to `AllLpTerminalCertified` (old predicate, downstream intact).

  No checker re-expansion: every link is a chunk-level forwarding theorem and
  the assembly is a pure `allPinned_append` chain over the LPIds append trees.
  `lpTerminalBoundIds = lpRootIds ++ lpEasyIds ++ lpHardIds` is defined in
  LPIds (length 42,889, proven there).  `LPLeafInfeas00` (189 infeasible) is
  out of scope.  E1 last-case discipline lives in the chunk bindings.
-/
import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
{imports}

set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- Membership dispatch for the chunk-list append tree (no rcases explosion). -/
theorem allPinned_append {{l1 l2 : List String}}
    (h1 : AllLpTerminalCertifiedPinned l1) (h2 : AllLpTerminalCertifiedPinned l2) :
    AllLpTerminalCertifiedPinned (l1 ++ l2) := by
  intro id hid
  rcases List.mem_append.mp hid with h | h
  · exact h1 id h
  · exact h2 id h

/-- Root segment (77 chunks). -/
theorem lpAllRootPinned : AllLpTerminalCertifiedPinned lpRootIds :=
  {chain_expr(root)}

/-- Easy segment (18 chunks). -/
theorem lpAllEasyPinned : AllLpTerminalCertifiedPinned lpEasyIds :=
  {chain_expr(easy)}

/-- Hard segment (78 chunks). -/
theorem lpAllHardPinned : AllLpTerminalCertifiedPinned lpHardIds :=
  {chain_expr(hard)}

/-- 42,889-record bound assembly: one forwarding link per chunk (no re-decide). -/
theorem lpTerminalBoundAllPinned : AllLpTerminalCertifiedPinned lpTerminalBoundIds :=
  allPinned_append (allPinned_append lpAllRootPinned lpAllEasyPinned) lpAllHardPinned

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpTerminalBoundAll : AllLpTerminalCertified lpTerminalBoundIds :=
  AllLpTerminalCertifiedPinned.toCertified lpTerminalBoundAllPinned

#print axioms lpAllRootPinned
#print axioms lpAllEasyPinned
#print axioms lpAllHardPinned
#print axioms lpTerminalBoundAllPinned
#print axioms lpTerminalBoundAll

end Kepler.Text.LP
'''
    dst = SRC / "Kepler" / "Text" / "LP" / "LPAllBound.lean"
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(txt)
    return dst


def compile_master(path):
    guard_wait()
    olean = LANE / "island" / "lib" / "Kepler" / "Text" / "LP" / "LPAllBound.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    # reuse compile_leaf's LEAN_PATH construction
    sys.path.insert(0, str(GEN))
    import compile_leaf as CL
    env["LEAN_PATH"] = CL.LEAN_PATH
    cmd = ["/usr/bin/time", "-l", "nice", "-n", "19", str(CL.LEAN),
           "-j", "1", "--threads", "1", "-o", str(olean), str(path)]
    p = subprocess.run(cmd, cwd=str(SRC), env=env, capture_output=True, text=True)
    return p, olean


def main():
    import sys as _sys
    master_only = "--master-only" in _sys.argv
    if master_only:
        path = build_master()
        print(f"master source: {path} ({path.stat().st_size} B)", flush=True)
        p, olean = compile_master(path)
        (LOGS / "master_LPAllBound.out").write_text(p.stdout)
        (LOGS / "master_LPAllBound.err").write_text(p.stderr)
        rec = dict(rc=p.returncode,
                   olean_bytes=olean.stat().st_size if olean.exists() else 0,
                   stdout=p.stdout[-3000:], stderr_tail=p.stderr[-1000:],
                   axioms_lines=[l for l in p.stdout.splitlines() if "axioms" in l])
        (OUT / "master.json").write_text(json.dumps(rec, indent=1))
        print(json.dumps({k: rec[k] for k in ("rc", "olean_bytes", "axioms_lines")}, indent=1))
        if p.returncode != 0:
            print(p.stderr[-4000:])
        return 0 if p.returncode == 0 else 1
    (OUT / "leaves.tsv").write_text(
        "leaf\trc\twall\tuser\trss\tolean_bytes\taxioms\n")
    order = leaf_order()
    rows = []
    t0 = time.time()
    for i, name in enumerate(order):
        d = compile_leaf(name)
        ax = ";".join(f"{k}:{v}" for k, v in sorted(d.get("axioms", {}).items()))
        line = (f"{name}\t{d['rc']}\t{d.get('wall')}\t{d.get('user')}\t"
                f"{d.get('rss')}\t{d.get('olean_bytes')}\t{ax}\n")
        with open(OUT / "leaves.tsv", "a") as f:
            f.write(line)
        rows.append(d)
        print(f"[{i+1}/173] {name} rc={d['rc']} wall={d.get('wall')} "
              f"user={d.get('user')} olean={d.get('olean_bytes')}", flush=True)
        if d["rc"] != 0:
            print(f"STOP: {name} rc={d['rc']}"); print(json.dumps(d)[:4000])
            return 1
    ok = sum(1 for d in rows if d["rc"] == 0)
    print(f"LEAVES DONE {ok}/173 in {(time.time()-t0)/60:.1f} min", flush=True)
    # master
    path = build_master()
    print(f"master source: {path} ({path.stat().st_size} B)", flush=True)
    p, olean = compile_master(path)
    (LOGS / "master_LPAllBound.out").write_text(p.stdout)
    (LOGS / "master_LPAllBound.err").write_text(p.stderr)
    ax = {}
    for line in p.stdout.splitlines():
        if line.startswith("'") and "axioms" in line:
            ax[line] = True
    rec = dict(rc=p.returncode, olean_bytes=olean.stat().st_size if olean.exists() else 0,
               stdout=p.stdout[-3000:], stderr_tail=p.stderr[-1000:],
               axioms_lines=[l for l in p.stdout.splitlines() if "axioms" in l])
    (OUT / "master.json").write_text(json.dumps(rec, indent=1))
    print(json.dumps({k: rec[k] for k in ("rc", "olean_bytes", "axioms_lines")}, indent=1))
    if p.returncode != 0:
        print(p.stderr[-4000:])
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
