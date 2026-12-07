#!/usr/bin/env python3
"""gen_leaves.py — regenerate the 173 bound `LPLeaf*.lean` files in pinned form.

Input: tracked `lean/Kepler/Text/LP/LPLeaf*.lean` (skeleton, 42,889 `sorry` leaves)
and `LPIds.lean` (chunk id lists).  Output (to --outdir): same file names with

  * imports: `Kepler.Text.LP.LPIds` + `Kepler.Text.LP.LPSchema` + one
    `Kepler.LP.M05.T<id>` per record in the chunk;
  * each leaf `lpT<id>` retargeted to `LpTerminalCertifiedPinned "<id>"` and
    closed by `⟨Kepler.LP.M05.T<id>.pin⟩`;
  * the chunk assembly upgraded to `lpAll<Chunk>Pinned` with the E1 last-case
    `rcases hid with rfl | hnil` + `simp at hnil`;
  * a frozen `lpAll<Chunk> : AllLpTerminalCertified <ids>` bridge (old name and
    type unchanged for downstream consumers).

`LPLeafInfeas00.lean` is the infeasible branch (189 `LpTerminalInfeasibleCertified`
leaves, out of M-05 bound scope) and is left untouched.

Usage: gen_leaves.py --src <lean/Kepler/Text/LP> --outdir <dir> [--only LPLeafEasy00]
"""
import argparse
import re
import sys
from pathlib import Path

REPO = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")

THM_RE = re.compile(
    r'/-- `([^`]+)`（([^）]*)）\n(?:[^\n]*\n)*?theorem (lpT\w+) : '
    r'LpTerminalCertified "([^"]+)" := by\n  sorry\n')
ALL_RE = re.compile(
    r'theorem (lpAll\w+) : AllLpTerminalCertified (\w+) := by\n'
    r'  intro id hid\n'
    r'  simp only \[(\w+), List\.mem_cons\] at hid\n'
    r'((?:  rcases hid with rfl \| hid\n  · exact lpT\w+\n)+)'
    r'  · exact (lpT\w+)\n')
EXACT_RE = re.compile(r'· exact (lpT\w+)\n')


def parse_leaf(path):
    s = open(path).read()
    head = s.split('import Kepler.Text.LP.LPIds')[0]
    thms = []
    for m in THM_RE.finditer(s):
        doc_id, src_note, name, idlit = m.groups()
        assert doc_id == idlit, (path, doc_id, idlit)
        thms.append(dict(name=name, id=idlit, note=src_note))
    am = ALL_RE.search(s)
    if not am:
        raise SystemExit(f"assembly parse failed: {path}")
    all_name, ids_name, simp_name, body, last = am.groups()
    order = EXACT_RE.findall(body) + [last]
    assert len(order) == len(thms), (path, len(order), len(thms))
    assert [t["name"] for t in thms] == order, path
    assert simp_name == ids_name
    return head, thms, all_name, ids_name


def pin_module(idlit):
    return "T" + idlit.replace("_", "")


def emit_leaf(path, outdir):
    head, thms, all_name, ids_name = parse_leaf(path)
    assert thms, path
    lines = [head]
    lines.append("import Kepler.Text.LP.LPIds")
    lines.append("import Kepler.Text.LP.LPSchema")
    for t in thms:
        lines.append(f"import Kepler.LP.M05.{pin_module(t['id'])}")
    lines.append("set_option maxRecDepth 4096\n")
    lines.append("namespace Kepler.Text.LP\n")
    for t in thms:
        mod = f"Kepler.LP.M05.{pin_module(t['id'])}"
        lines.append(
            f"/-- `{t['id']}`（{t['note']}）\n"
            f"M-05 pin: payload module `{mod}` (packed .dat bound certificate). -/\n"
            f"theorem {t['name']} : LpTerminalCertifiedPinned \"{t['id']}\" :=\n"
            f"  ⟨{mod}.pin⟩\n")
    # pinned assembly
    pinned_name = all_name + "Pinned"
    body = [f"theorem {pinned_name} : AllLpTerminalCertifiedPinned {ids_name} := by",
            "  intro id hid",
            f"  simp only [{ids_name}, List.mem_cons] at hid"]
    for t in thms[:-1]:
        body.append("  rcases hid with rfl | hid")
        body.append(f"  · exact {t['name']}")
    body.append("  rcases hid with rfl | hnil")
    body.append(f"  · exact {thms[-1]['name']}")
    body.append("  · simp at hnil")
    lines.append("\n".join(body) + "\n")
    lines.append(
        f"/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/\n"
        f"theorem {all_name} : AllLpTerminalCertified {ids_name} :=\n"
        f"  AllLpTerminalCertifiedPinned.toCertified {pinned_name}\n")
    lines.append("end Kepler.Text.LP")
    out = Path(outdir) / path.name
    out.write_text("\n".join(lines) + "\n")
    return out, len(thms)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default=str(REPO / "lean/Kepler/Text/LP"))
    ap.add_argument("--outdir", required=True)
    ap.add_argument("--only", default=None)
    a = ap.parse_args()
    src = Path(a.src)
    outdir = Path(a.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    total = 0
    n = 0
    for p in sorted(src.glob("LPLeaf*.lean")):
        if p.name == "LPLeafInfeas00.lean":
            continue
        if a.only and p.stem != a.only:
            continue
        out, k = emit_leaf(p, outdir)
        total += k
        n += 1
        print(f"{p.name}: {k} leaves -> {out}", flush=True)
    print(f"{n} files, {total} leaves", flush=True)
    assert total == 42889, total


if __name__ == "__main__":
    main()
