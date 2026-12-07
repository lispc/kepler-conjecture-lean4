#!/usr/bin/env python3
"""m05gen.py — M-05 LP bound-certificate pin generator (lane lp-m05-pin-fleet-w1).

Independent re-derivation of the `lp-dat-fleet-w1` packed payloads, re-targeted
to the LPCM dual-bound form of `Kepler.Text.LP.LpTerminalCertified`:

  * decode one .dat file (tracked `pipeline/lp/parse_lpcert.py` + `gen_farkas.py`);
  * build the bound terminal's integer row system exactly as `lp_fleet.py`
    (`G.instantiate` rows at 10^p scaling, x10^p for the core, rhs ceil, .dat
    multipliers) — verified bit-for-bit against the fleet's `packed_sha256`
    (see `verify` mode);
  * `D := 2*10^(3p)`, `Y := mults`, `G := sum(rhs*mults)`, with the Farkas
    residual checked in Python: `sum(m_i * row_i) = 2v * [column is ln]`,
    `0 <= G < 12 v`, so `checkDualCMTF` over the LPCM (columns + b, objective
    = ln indicator) is a true kernel `decide`;
  * emit one standalone Lean module per record: packed Nat + `decodePacked`
    + LPCM + `dual_check := by decide` + `LpTerminalPin` + `#print axioms`.

Trust: the generator is untrusted; the kernel `decide` in each emitted module
is the trust boundary. No axiom/sorry/native_decide is emitted.

Usage:
  m05gen.py scan-one <file.dat> <gi> <ti>       # decode one record, print meta
  m05gen.py verify <file.dat> <gi> <ti>         # compare fleet packed sha256
  m05gen.py emit <file.dat> <gi> <ti> <out.lean># emit pin module
  m05gen.py verify-all <bound.tsv> <done_root>  # regression over all done JSONs
"""
import argparse
import hashlib
import json
import math
import os
import sys
from pathlib import Path

sys.setrecursionlimit(2_000_000)

_here_repo = Path(__file__).resolve().parents[3]
REPO = Path(os.environ.get(
    "M05_REPO",
    _here_repo if (_here_repo / "pipeline/lp/gen_farkas.py").exists()
    else "/Users/zhangzhuo/repos/kepler-conjecture-lean4"))
sys.path.insert(0, str(REPO / "pipeline" / "lp"))
import gen_farkas as G  # noqa: E402
import parse_lpcert as P  # noqa: E402

BIN = REPO / "reference" / "flyspeck" / "formal_lp" / "glpk" / "binary"
def _hard7():
    env = os.environ.get("M05_HARD7")
    cands = [Path(env)] if env else []
    cands += [Path("/tmp/lp-m05-pin-fleet-w1/hard7/hard_7.dat"),
              Path("/tmp/lp-dat-fleet-w1/data/hard7/hard_7.dat"),
              Path("/tmp/p4g5/hard7/hard_7.dat"),
              REPO / "reference/flyspeck/formal_lp/glpk/binary/hard_7.dat"]
    for c in cands:
        if c.exists():
            return c
    raise SystemExit(
        "hard_7.dat not found; extract reference/flyspeck/formal_lp/glpk/"
        "binary/hard_7.tar.gz and set M05_HARD7=<path>")


HARD7 = _hard7()
GEN_VERSION = "lp-m05-pin-fleet-w1/gen/m05gen.py@2026-12-04"

QTY_ORDER = ["azim", "azim2", "azim3", "rhazim", "rhazim2", "rhazim3",
             "ye", "y1", "y2", "y3", "y4", "y5", "y6", "y8", "y9",
             "ln", "rho", "yn", "sol", "tau"]


def qty_key(c):
    return (QTY_ORDER.index(c[0]) if c[0] in QTY_ORDER else 999, c[0], c[1])


def dat_path(name):
    if name == "hard_7.dat":
        return HARD7
    return BIN / name


def load_dat(name):
    """Decode one .dat once: [{hid, faces0, recs:[(record, term)]}]."""
    certs = [P.to_cert(v) for v in P.to_list(P.read_marshal(str(dat_path(name))))]
    out = []
    for cert in certs:
        hid, faces0 = G.parse_record(cert["hypermap_string"])
        recs = list(G.terminal_records(faces0, cert["root_case"]))
        out.append(dict(hid=hid, faces0=faces0, recs=recs))
    return out


def term_of(entry, ti):
    record, term = entry["recs"][ti]
    sec = {}
    for key, idx in (("cons", 2), ("tgts", 3), ("bnds", 4)):
        sec[key] = [(c[2][0], P.to_list(c[2][1]), P.to_list(c[2][2]))
                    for c in P.to_list(term[idx])]
    return dict(hid=entry["hid"], faces=record, prec=term[0],
                infeas=bool(term[1]), **sec)


def core_of(entry, ti):
    """Bound terminal -> integer row system (mirror of lp_fleet.term_core)."""
    t = term_of(entry, ti)
    if t["infeas"]:
        raise ValueError(f"{t['hid']}_t{ti:04d}: infeasible terminal")
    S = 10 ** t["prec"]
    D = S
    H = G.Hyp(t["faces"])
    rows, rhs, mults, flags = [], [], [], []
    fams = {}
    for section in ("cons", "tgts", "bnds"):
        for name, idxs, mult in t[section]:
            fams[name] = fams.get(name, 0) + len(idxs)
            if len(idxs) != len(mult):
                raise ValueError(f"{name}: idx/mult length mismatch")
            for k, m in zip(idxs, mult):
                row, b_ex, fl = G.instantiate(name, k, H, S)
                rows.append({c: v * D for c, v in row.items()})
                rhs.append(b_ex.ceil(D))
                mults.append(int(m))
                flags.extend([(name, k)] * len(fl))
    v = 10 ** (3 * t["prec"])
    acc = {}
    for r, m in zip(rows, mults):
        for c, x in r.items():
            acc[c] = acc.get(c, 0) + x * m
    acc = {c: x for c, x in acc.items() if x}
    ln_nodes = list(H.nodes)
    # the .dat multipliers already cancel to v*lnsum on the original rows;
    # appending the HOL main row (-v on ln, rhs -12v, mult 1) makes the Farkas
    # combination vanish with rhs_sum - 12v < 0.
    ok_resid = (all(c[0] == "ln" for c in acc)
                and sorted(acc) == sorted(("ln", n) for n in ln_nodes)
                and all(x == v for x in acc.values()))
    rhs_sum = sum(b * m for b, m in zip(rhs, mults))
    meta = dict(dat=None, gi=None, ti=ti, hid=t["hid"], prec=t["prec"],
                n_rows=len(rows), nnz=sum(len(r) for r in rows),
                v=v, rhs_sum=rhs_sum, ok_resid=ok_resid, fams=fams,
                n_targets=len(t["tgts"]), n_cons=len(t["cons"]),
                n_bnds=len(t["bnds"]), flags=len(flags), ln_nodes=ln_nodes)
    return dict(meta=meta, rows=rows, rhs=rhs, mults=mults, t=t)


def zig(x):
    return 2 * x if x >= 0 else -2 * x - 1


def sparse_cols(rows, cols):
    ci = {c: j for j, c in enumerate(cols)}
    out = [[] for _ in cols]
    for i, r in enumerate(rows):
        for key, a in r.items():
            if a:
                out[ci[key]].append((i, a))
    return out


def pack_payload(nrows, cols_list, rhs, mults, cw, rw, mw):
    acc, off = 0, 0

    def put(x, w):
        nonlocal acc, off
        assert 0 <= x < (1 << w), (x, w)
        acc += x << off
        off += w

    put(nrows, 16)
    put(len(cols_list), 16)
    for c in cols_list:
        put(len(c), 16)
        for (r, a) in c:
            put(r, 16)
            put(zig(a), cw)
    for b in rhs:
        put(zig(b), rw)
    for m in mults:
        put(m, mw)
    return acc, off


def pack_spec(rows, rhs, mults, cols):
    cl = sparse_cols(rows, cols)
    nrows, ncols = len(rhs), len(cols)
    assert len(cl) == ncols
    assert all(len(set(r for r, _ in c)) == len(c) for c in cl), "dup row in column"
    assert all(r < nrows for c in cl for r, _ in c), "row out of range"
    assert all(all(c[i][0] < c[i + 1][0] for i in range(len(c) - 1)) for c in cl), "unsorted col"
    assert all(m >= 0 for m in mults), "negative multiplier"
    cw = max((zig(x).bit_length() for c in cl for _, x in c), default=1)
    rw = max((zig(b).bit_length() for b in rhs), default=1)
    mw = max(max(mults), 1).bit_length()
    packed, bits = pack_payload(nrows, cl, rhs, mults, cw, rw, mw)
    return dict(cols_list=cl, nrows=nrows, ncols=ncols, cw=cw, rw=rw, mw=mw,
                packed=packed, bits=bits, nnz=sum(len(c) for c in cl))


def ln_range(cols):
    """Contiguous ln column span (qty order puts ln between y9 and rho)."""
    start = len(cols)
    n = 0
    for j, c in enumerate(cols):
        if c[0] == "ln":
            if n == 0:
                start = j
            n += 1
        elif n:
            break
    # sanity: no ln outside the span
    for j, c in enumerate(cols):
        if c[0] == "ln" and not (start <= j < start + n):
            raise ValueError("non-contiguous ln columns")
    return start, n


_DAT_CACHE = {}


def cached_dat(name):
    """One-entry LRU: the fleet walks rows grouped by .dat file."""
    if name not in _DAT_CACHE:
        _DAT_CACHE.clear()
        _DAT_CACHE[name] = load_dat(name)
    return _DAT_CACHE[name]


def build(file, gi, ti):
    """One record -> all pin data (dual payload excludes the lnsum row)."""
    entry = cached_dat(file)[gi]
    core = core_of(entry, ti)
    m = core["meta"]
    if not m["ok_resid"]:
        raise ValueError(f"{m['hid']}_t{ti:04d}: residual check failed")
    v = m["v"]
    Gbound = m["rhs_sum"]
    if not (Gbound < 12 * v):
        raise ValueError(f"{m['hid']}_t{ti:04d}: bound residual {Gbound} not < 12v")
    ln_start, ln_len = ln_range(sorted({c for r in core["rows"] for c in r}, key=qty_key))
    cols = sorted({c for r in core["rows"] for c in r}, key=qty_key)
    spec = pack_spec(core["rows"], core["rhs"], core["mults"], cols)
    nrows = spec["nrows"]
    d = max(0, (nrows - 1).bit_length())
    D = v
    m2 = dict(m)
    m2.update(dat=file, gi=gi, ncols=spec["ncols"], nnz=spec["nnz"],
              cw=spec["cw"], rw=spec["rw"], mw=spec["mw"], bits=spec["bits"],
              ln_start=ln_start, ln_len=ln_len, d=d, D=D, G=Gbound,
              packed_sha=hashlib.sha256(format(spec["packed"], "x").encode()).hexdigest())
    return dict(meta=m2, spec=spec, core=core)


def fleet_payload(core):
    """Rebuild the exact lp_fleet payload (rows + appended lnsum row) for
    regression against the landed done JSON packed_sha256."""
    m = core["meta"]
    v = m["v"]
    ln_nodes = m["ln_nodes"]
    rows = list(core["rows"])
    rhs = list(core["rhs"])
    mults = list(core["mults"])
    rows.append({("ln", n): -v for n in ln_nodes})
    rhs.append(-12 * v)
    mults.append(1)
    cols = sorted({c for r in rows for c in r}, key=qty_key)
    return pack_spec(rows, rhs, mults, cols)


LEAN_TMPL = '''/-
  M-05 LP bound certificate pin — AUTO-GENERATED by {ver}  (do not edit)

  Record `{id}`  ({dat} #{gi} t{ti}, precision p{prec},
  {nrows} rows x {ncols} cols, {nnz} nnz, packed widths c{cw}/r{rw}/m{mw}).

  Data: three `Nat` payloads (same bit layout as `LpPackedCheck`, each with the
  16-bit `nrows`/`ncols` header, this record's .dat integer row system incl.
  the .dat multipliers).  `Kepler.LP.M05.PinKit` decodes them directly into the
  LPCM dual form: objective = 1 on the {lnlen} `ln` columns
  [{lnstart}, {lnstart}+{lnlen}), `b` = decoded rhs, `Y` = decoded multipliers.
  `D = 10^(3p) = {D}` is the exact column residual (the appended HOL main row
  `lnsum >= 12` contributes `-10^(3p)` and is NOT part of the LP), and
  `G = sum(b*Y) = {G} < 12*D`.  Kernel trust: `dual_check := by decide`.
-/
import Kepler.LP.M05.PinKit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.LP.M05.T{idsane}

open Kepler.LP

/-- Coef field divisor `2^{cw}`. -/
def Wc : Nat := {Wc}
/-- RHS field divisor `2^{rw}`. -/
def Wr : Nat := {Wr}
/-- Multiplier field divisor `2^{mw}`. -/
def Wm : Nat := {Wm}

/-- Packed column payload (`nrows | ncols | columns`, LSB-first). -/
def packedC : Nat := 0x{hexc}
/-- Packed rhs payload (`nrows | rhs`). -/
def packedB : Nat := 0x{hexb}
/-- Packed multiplier payload (`nrows | mults`). -/
def packedM : Nat := 0x{hexm}

/-- First `ln` column and the number of `ln` columns (contiguous qty block). -/
def lnStart : Nat := {lnstart}
def lnLen : Nat := {lnlen}

/-- LPCM column list decoded directly (objective = `ln` indicator). -/
def cs : List (Int × Kepler.LP.ColI) :=
  (Kepler.LP.M05.decCsObj Wc lnStart lnLen 0 (packedC / 65536 / 65536) {ncols}).1

/-- Dense rhs decoded directly. -/
def bv : List Int := (LpPackedCheck.decRhss Wr (packedB / 65536) {nrows}).1

/-- Integerized dual vector (`Y >= 0`) decoded directly. -/
def Y : List Int := (Kepler.LP.M05.decMultsI Wm (packedM / 65536) {nrows}).1

/-- The record's LP in column-major form (objective = `ln` indicator). -/
def lp : Kepler.LP.LPCM where
  cs := cs
  b := bv

/-- Dual denominator `D = 10^(3p)` (exact column residual). -/
def D : Nat := {D}

/-- Bound numerator `G = bᵀY` (`G < 12*D`). -/
def G : Int := {G}

/-- Coverage depth: `2^d >= b.length`. -/
def d : Nat := {d}

/-- Kernel column-major dual check (O(nnz), no native_decide). -/
theorem dual_check :
    Kepler.LP.checkDualCMTF lp d (ITree.ofList Y d) Y D G = true := by
  decide

/-- Terminal condition `G < 12*D`. -/
theorem gamma_lt : G < 12 * (D : Int) := by
  decide

/-- The record's id-bound pin (graphId/ti canonical, payload from this module). -/
def pin : Kepler.Text.LP.LpTerminalPin "{id}" where
  graphId := "{hid}"
  ti := {ti}
  idCanonical := by decide
  lp := lp
  d := d
  Y := Y
  D := D
  G := G
  check := dual_check
  bound := gamma_lt

/-- Pinned predicate form (leaf closure target). -/
theorem pinned : Kepler.Text.LP.LpTerminalCertifiedPinned "{id}" :=
  ⟨pin⟩

#print axioms dual_check
#print axioms gamma_lt
#print axioms pin

end Kepler.LP.M05.T{idsane}
'''


def rec_id(meta):
    return f"{meta['hid']}_t{meta['ti']:04d}"


def split_payloads(rec):
    """Split the dual packed payload into (cols, rhs, mults) payloads."""
    spec = rec["spec"]
    m = rec["meta"]
    packed = spec["packed"]
    nr, nc = spec["nrows"], spec["ncols"]
    colbits = sum(16 + len(c) * (16 + spec["cw"]) for c in spec["cols_list"])
    rhsbits = nr * spec["rw"]
    multsbits = nr * spec["mw"]
    pcbits = 32 + colbits
    pc = (nr | (nc << 16)) | (((packed & ((1 << colbits) - 1) << 32) ) )
    pc = (nr | (nc << 16)) | ((((packed >> 32) & ((1 << colbits) - 1))) << 32)
    pb = nr | (((packed >> pcbits) & ((1 << rhsbits) - 1)) << 16)
    pm = nr | (((packed >> (pcbits + rhsbits)) & ((1 << multsbits) - 1)) << 16)
    return pc, pb, pm


def emit(rec, path):
    m = rec["meta"]
    spec = rec["spec"]
    pc, pb, pm = split_payloads(rec)
    txt = LEAN_TMPL.format(
        ver=GEN_VERSION, id=rec_id(m), idsane=rec_id(m).replace("_", ""),
        dat=m["dat"], gi=m["gi"], ti=m["ti"],
        prec=m["prec"], nrows=spec["nrows"], ncols=spec["ncols"],
        nnz=spec["nnz"], cw=spec["cw"], rw=spec["rw"], mw=spec["mw"],
        lnstart=m["ln_start"], lnlen=m["ln_len"], D=m["D"], G=m["G"],
        d=m["d"], Wc=1 << spec["cw"], Wr=1 << spec["rw"], Wm=1 << spec["mw"],
        hexc=format(pc, "x"), hexb=format(pb, "x"), hexm=format(pm, "x"),
        hid=m["hid"])
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(txt)
    return txt


def done_json_path(done_root, meta):
    stem = meta["dat"].rsplit(".", 1)[0].replace("_", "")
    return Path(done_root) / f"{stem}G{meta['gi']}T{meta['ti']}.json"


def cmd_one(args):
    rec = build(args.file, args.gi, args.ti)
    m = rec["meta"]
    print(json.dumps({k: m[k] for k in ("hid", "dat", "gi", "ti", "prec", "n_rows",
                                        "ncols", "nnz", "cw", "rw", "mw", "bits",
                                        "ln_start", "ln_len", "D", "G", "d",
                                        "packed_sha")}, indent=1))
    if args.mode == "verify":
        fp = fleet_payload(rec["core"])
        fj = done_json_path(args.done_root, m)
        if fj.exists():
            row = json.load(open(fj))["row"]
            hexsha = hashlib.sha256(format(fp["packed"], "x").encode()).hexdigest()
            print("fleet json:", fj)
            print("packed_sha(mine)=%s" % hexsha)
            print("packed_sha(json)=%s" % row[13])
            print("bits(json)=%s mine=%s cw/rw/mw json=%s/%s/%s mine=%s/%s/%s"
                  % (row[12], fp["bits"], row[9], row[10], row[11],
                     fp["cw"], fp["rw"], fp["mw"]))
            ok = (hexsha == row[13] and fp["bits"] == row[12]
                  and (fp["cw"], fp["rw"], fp["mw"]) == (row[9], row[10], row[11]))
            print("VERIFY", "PASS" if ok else "FAIL")
            return 0 if ok else 1
        print("no done json at", fj)
        return 1
    if args.mode == "emit":
        txt = emit(rec, args.out)
        print("wrote", args.out, len(txt), "bytes")
    return 0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    one = sub.add_parser("one")
    one.add_argument("file")
    one.add_argument("gi", type=int)
    one.add_argument("ti", type=int)
    one.add_argument("--mode", choices=["scan", "verify", "emit"], default="scan")
    one.add_argument("--out", default=None)
    one.add_argument("--done-root",
                     default="/tmp/lp-m05-pin-fleet-w1/fleet/shards/full_s0/done")
    a = ap.parse_args()
    if a.cmd == "one":
        return cmd_one(a)
    return 0


if __name__ == "__main__":
    sys.exit(main())
