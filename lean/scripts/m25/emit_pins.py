#!/usr/bin/env python3
"""Emit reduced-pin Lean modules from results/certs/<hid>_t<ti>.json.

One module per graph: `Kepler.Text.LP.M25.Pins.P<hid>`.
Packed Nat payload layout = `LpPackedCheck` (M-05): three payloads,
  C: 16-bit nrows | 16-bit ncols | per column (16-bit count, entries row16/coef Wc)
  B: 16-bit nrows | rhs fields (Wr)
  M: 16-bit nrows | multiplier fields (Wm)
Objective: zero (Farkas pins) or ln indicator (bound pins, if any).
"""
import sys, json, collections
from pathlib import Path

sys.path.insert(0, "/tmp/hlp-m25-faceonly-w1/scripts")
import gen_pins as GP

RES = GP.LANE / "results"
CERTS = RES / "certs"
REPO = GP.REPO
DST = Path("/tmp/hlp-m25-faceonly-w1/pool/lean/Kepler/Text/LP/M25/Pins")


def zig(x):
    return 2 * x if x >= 0 else -2 * x - 1


def put(acc, off, x, w):
    assert 0 <= x < (1 << w), (x, w)
    return acc + (x << off), off + w


def prepare(cert):
    rows = cert["rows"]
    colnames = sorted({c for r in rows for c in r["row"]})
    ci = {c: j for j, c in enumerate(colnames)}
    nrows = len(rows)
    rhs = [r["b"] for r in rows]
    mults = [int(r["Y"]) for r in rows]
    cols_list = [[] for _ in colnames]
    for i, r in enumerate(rows):
        for c, v in r["row"].items():
            if v:
                cols_list[ci[c]].append((i, v))
    for c in cols_list:
        c.sort()
    cw = max((zig(a).bit_length() for c in cols_list for _, a in c), default=1)
    rw = max((zig(b).bit_length() for b in rhs), default=1)
    mw = max(max(mults), 1).bit_length()
    accC, off = put(0, 0, nrows, 16)
    accC, off = put(accC, off, len(colnames), 16)
    for c in cols_list:
        accC, off = put(accC, off, len(c), 16)
        for (r, a) in c:
            accC, off = put(accC, off, r, 16)
            accC, off = put(accC, off, zig(a), cw)
    accB, off = put(0, 0, nrows, 16)
    for b in rhs:
        accB, off = put(accB, off, zig(b), rw)
    accM, off = put(0, 0, nrows, 16)
    for m in mults:
        accM, off = put(accM, off, m, mw)
    return dict(colnames=colnames, nrows=nrows, cw=cw, rw=rw, mw=mw,
                packedC=accC, packedB=accB, packedM=accM,
                nnz=sum(len(c) for c in cols_list))


def emit_pin(cert, out):
    p = prepare(cert)
    nrows = p["nrows"]
    d = 1
    while (1 << d) < nrows:
        d += 1
    hid = cert["hid"]
    ti = cert["ti"]
    kind = cert["kind"]
    out.append(f"/- `{hid}_{ti:04d}` ({kind}): {nrows} rows x {len(p['colnames'])} cols, "
               f"{p['nnz']} nnz, widths c{p['cw']}/r{p['rw']}/m{p['mw']}, "
               f"D = {cert['D']}, G = {cert['G']}. -/")
    out.append(f"namespace T{ti:04d}")
    out.append(f"def Wc : Nat := {1 << p['cw']}")
    out.append(f"def Wr : Nat := {1 << p['rw']}")
    out.append(f"def Wm : Nat := {1 << p['mw']}")
    out.append(f"def packedC : Nat := {hex(p['packedC'])}")
    out.append(f"def packedB : Nat := {hex(p['packedB'])}")
    out.append(f"def packedM : Nat := {hex(p['packedM'])}")
    if kind.startswith("farkas"):
        out.append(f"def cs : List (Int × Kepler.LP.ColI) :=")
        out.append(f"  (Kepler.Text.LP.M25.decCsZero Wc {len(p['colnames'])}"
                   f" (packedC / 65536 / 65536) {len(p['colnames'])}).1")
    else:
        lncols = [j for j, c in enumerate(p["colnames"]) if c.startswith("ln@")]
        contig = lncols == list(range(min(lncols), max(lncols) + 1)) if lncols else False
        assert contig, (hid, ti, "ln columns not contiguous")
        out.append(f"def lnStart : Nat := {min(lncols)}")
        out.append(f"def lnLen : Nat := {len(lncols)}")
        out.append(f"def cs : List (Int × Kepler.LP.ColI) :=")
        out.append(f"  (Kepler.LP.M05.decCsObj Wc lnStart lnLen 0 (packedC / 65536 / 65536) "
                   f"{len(p['colnames'])}).1")
    out.append(f"def bv : List Int :=")
    out.append(f"  (LpPackedCheck.decRhss Wr (packedB / 65536) {nrows}).1")
    out.append(f"def Y : List Int :=")
    out.append(f"  (Kepler.LP.M05.decMultsI Wm (packedM / 65536) {nrows}).1")
    out.append(f"def lp : Kepler.LP.LPCM where")
    out.append(f"  cs := cs")
    out.append(f"  b := bv")
    out.append(f"def D : Nat := {cert['D']}")
    out.append(f"def G : Int := {cert['G']}")
    out.append(f"def depth : Nat := {d}")
    out.append(f"theorem dual_check :")
    out.append(f"    Kepler.LP.checkDualCMTF lp depth (ITree.ofList Y depth) Y D G = true := by decide")
    out.append(f"theorem gamma_lt : G < 12 * (D : Int) := by decide")
    if kind.startswith("farkas"):
        out.append(f"theorem farkas_neg : G < 0 := by decide")
    out.append(f"def rowTags : List String := [{', '.join(json.dumps(r['tag']) for r in cert['rows'])}]")
    out.append(f"def colNames : List String := [{', '.join(json.dumps(c) for c in p['colnames'])}]")
    out.append(f"end T{ti:04d}")
    out.append("")


def main():
    DST.mkdir(parents=True, exist_ok=True)
    by_hid = collections.defaultdict(list)
    for f in sorted(CERTS.glob("*_t*.json")):
        cert = json.load(open(f))
        by_hid[cert["hid"]].append(cert)
    nmod = 0
    npin = 0
    for hid, certs in sorted(by_hid.items()):
        certs.sort(key=lambda c: c["ti"])
        out = []
        out.append("/-")
        out.append(f"  Kepler.Text.LP.M25.Pins.P{hid} — reduced LP pins for graph `{hid}`")
        out.append("  (lane `hlp-m25-faceonly-w1`; AUTO-GENERATED by gen/emit_pins.py@2026-12-10).")
        out.append("")
        out.append("  Each pin is an exact integer Farkas certificate over the terminal's reduced")
        out.append("  row universe (record rows of the terminal + split-path guards + HOL")
        out.append("  base_ineqs + main, restricted to the certificate support).  `rowTags` /")
        out.append("  `colNames` tie the payload to the generator JSON; the kernel `decide` is")
        out.append("  the trust boundary.  No axiom / sorry / admit / native_decide.")
        out.append("-/")
        out.append("import Kepler.Text.LP.M25.PinKit")
        out.append("import LpPackedCheck")
        out.append("")
        out.append("set_option maxRecDepth 100000")
        out.append("set_option maxHeartbeats 0")
        out.append("")
        out.append(f"namespace Kepler.Text.LP.M25.Pins.P{hid}")
        out.append("")
        out.append("open Kepler.LP")
        out.append("")
        for cert in certs:
            emit_pin(cert, out)
        out.append("end Kepler.Text.LP.M25.Pins.P" + hid)
        (DST / f"P{hid}.lean").write_text("\n".join(out) + "\n")
        nmod += 1
        npin += len(certs)
    print("wrote", nmod, "modules,", npin, "pins to", DST)


if __name__ == "__main__":
    main()
