#!/usr/bin/env python3
"""compile_leaf.py — compile one regenerated pinned LPLeaf in the island.

The leaf imports its chunk's pin modules from `island/lib` (LEAN_PATH first
entry).  Prints `#print axioms` of `lpAll<Chunk>`, `lpAll<Chunk>Pinned`, and
the first/last leaf.  Also used by `compile_all_leaves.sh`.

Usage: compile_leaf.py LPLeafEasy00 [--keep]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

LANE = Path("/tmp/lp-m05-pin-fleet-w1")
ISLAND_LIB = LANE / "island" / "lib"
SRC = LANE / "island" / "src"
LEAVES = LANE / "leaves"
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("leaf")
    ap.add_argument("--keep", action="store_true")
    a = ap.parse_args()
    name = a.leaf[:-5] if a.leaf.endswith(".lean") else a.leaf
    src = SRC / "Kepler" / "Text" / "LP" / f"{name}.lean"
    src.parent.mkdir(parents=True, exist_ok=True)
    original = (LEAVES / f"{name}.lean").read_text()
    # trailing #print axioms are not part of the shipped leaf; compile a copy
    # under the REAL stem (module name must stay Kepler.Text.LP.<name>)
    import re as _re
    first = _re.search(r'theorem (lpT\w+) :', original).group(1)
    assert first.lower() != name.lower()
    s = original + ("\n#print axioms Kepler.Text.LP." + first
                    + "\n#print axioms Kepler.Text.LP.lpAll" + name.replace("LPLeaf", "")
                    + "\n#print axioms Kepler.Text.LP.lpAll" + name.replace("LPLeaf", "") + "Pinned\n")
    src.write_text(s)
    olean = ISLAND_LIB / "Kepler" / "Text" / "LP" / f"{name}.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=LEAN_PATH)
    t0 = time.time()
    cmd = ["/usr/bin/time", "-l", "nice", "-n", "19", str(LEAN),
           "-j", "1", "--threads", "1", "-o", str(olean),
           str(src.relative_to(SRC))]
    p = subprocess.run(cmd, cwd=str(SRC), env=env, capture_output=True, text=True)
    wall = time.time() - t0
    m1 = RE_TIME.search(p.stderr)
    m2 = RE_RSS.search(p.stderr)
    ax = {}
    for nm, kind, axs in RE_AX.findall(p.stdout):
        ax[nm.split(".")[-1]] = "[" + axs.strip() + "]" if kind.startswith("depends") else "[]"
    rec = dict(leaf=name, rc=p.returncode,
               wall=float(m1.group(1)) if m1 else round(wall, 2),
               user=float(m1.group(2)) if m1 else 0.0,
               rss=int(m2.group(1)) if m2 else 0,
               olean_bytes=olean.stat().st_size if olean.exists() else 0,
               axioms=ax, out=p.stdout[-2000:], err=p.stderr[-3000:])
    print(json.dumps({k: rec[k] for k in ("leaf", "rc", "wall", "user", "rss",
                                          "olean_bytes", "axioms")}, indent=1))
    if p.returncode != 0:
        print(p.stderr[-3000:])
    src.write_text(original)
    if not a.keep:
        src.unlink()
    return 0 if p.returncode == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
