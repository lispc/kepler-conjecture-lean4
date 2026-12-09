#!/usr/bin/env python3
"""Reduced-pin certificate extractor (batch probe / generator core).

Row universe per terminal (S0 split_probe semantics, + the 3 CORE families):
  * all root97 instances + ineq106 (faces>3) + ineq119/120 at dk4  [model, U]
  * record-listed rows of families in U ∪ CORE3 ∪ extra             [model]
  * split-path guards (rational safe bounds)                        [path]
  * diag_lo rows (std=false)                                        [base_ineq]

Certificate channels:
  bound : Y>=0, A^T Y >= D*c (c = ln indicator), b^T Y < 12D
  farkas: Y>=0, A^T Y >= 0,                    b^T Y < 0

The emitted pin only carries the support rows (Y=0 rows dropped).
"""
import sys, subprocess, math, json, itertools
from fractions import Fraction
from pathlib import Path

REPO = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")
sys.path.insert(0, str(REPO / "pipeline" / "lp"))
import parse_lpcert as P
import gen_farkas as G

GLPSOL = "/opt/homebrew/bin/glpsol"
LP_TIMEOUT = 90
BIN = REPO / "reference/flyspeck/formal_lp/glpk/binary"
LANE = Path("/tmp/hlp-m25-faceonly-w1")
OUT = LANE / "out"
OUT.mkdir(parents=True, exist_ok=True)

ROOT97 = ['yn_lo','yn_hi','ln_lo','ln_hi','ln_def','ln_def_neg','rho_lo','rho_hi','rho_def','rho_def_neg',
 'tau_lo','sol_lo','azim_lo','azim_hi','azim2_lo','azim2_hi','azim3_lo','azim3_hi','rhazim_lo','rhazim_hi',
 'ye_lo','y1_lo','y1_hi','y2_lo','y2_hi','y3_lo','y3_hi','y4_lo','y5_lo','y6_lo','edge_sym','edge_sym_neg',
 'y1_def','y1_def_neg','y2_def','y2_def_neg','y3_def','y3_def_neg','y4_def','y4_def_neg','y5_def','y5_def_neg',
 'y6_def','y6_def_neg','y8_def_neg','y9_def_neg','azim2c','azim2c_neg','azim3c','azim3c_neg','rhazim2c','rhazim3c',
 'RHA','RHB','ye_hi','yy10','y4_hi','y5_hi','y6_hi','y8_hi','y9_hi','tau_hi',
 'azim_sum','azim_sum_neg','rhazim_sum','rhazim_sum_neg','sol_sum3','sol_sum3_neg','sol_sum4','sol_sum4_neg',
 'sol_sum5','sol_sum5_neg','sol_sum6','sol_sum6_neg','sol_hi',
 'tau_sum3','tau_sum3_neg','tau_sum4','tau_sum4_neg','tau_sum5','tau_sum5_neg','tau_sum6','tau_sum6_neg',
 'tau4','tau5','tau6','ineq107','ineq108','ineq109','ineq110','ineq111','ineq112','ineq113','ineq114',
 'ineq115','ineq116','ineq117']
assert len(ROOT97) == 97
U = set(ROOT97) | {"ineq106", "RHBLO", "RHBHI", "ineq119", "ineq120"} | {f"yy{i}" for i in range(1, 16)} - {"yy10"}
CORE3 = {"ineq104", "ineq118", "tau5h"}
S8_LO = Fraction(2828, 1000)
S8_HI = Fraction(2829, 1000)


def idx_set(name, H):
    f = len(H.face_pairs)
    def fk(k):
        return [i for i in range(f) if len(H.face_pairs[i]) == k]
    def dk(k):
        return list(range(len(H.darts_k[k])))
    if name in ('azim_sum', 'azim_sum_neg', 'rhazim_sum', 'rhazim_sum_neg', 'rho_def',
                'ln_def', 'ln_def_neg', 'ln_hi', 'ln_lo', 'rho_hi', 'rho_lo',
                'yn_lo', 'yn_hi', 'rho_def_neg'):
        return list(range(len(H.nodes)))
    if name in ('tau_sum3', 'tau_sum3_neg', 'sol_sum3', 'sol_sum3_neg'):
        return fk(3)
    if name in ('tau_sum4', 'tau_sum4_neg', 'sol_sum4', 'sol_sum4_neg'):
        return fk(4)
    if name in ('tau_sum5', 'tau_sum5_neg', 'sol_sum5', 'sol_sum5_neg'):
        return fk(5)
    if name in ('tau_sum6', 'tau_sum6_neg', 'sol_sum6', 'sol_sum6_neg'):
        return fk(6)
    if name in ('tau_hi', 'tau_lo', 'sol_hi', 'sol_lo'):
        return list(range(f))
    if name in ('tau4', 'ineq119', 'ineq120'):
        return dk(4)
    if name == 'tau5':
        return dk(5)
    if name == 'tau6':
        return dk(6)
    if name in ('ineq107','ineq108','ineq109','ineq110','ineq111','ineq112',
                'ineq113','ineq114','ineq115','ineq116','ineq117'):
        return dk(3)
    return list(range(len(H.darts)))


def pair_key(a, b, H):
    return H.dart_index.get((a, b), H.dart_index.get((b, a)))


def grow(H, coeffs, rhs):
    d = {}
    for kind, key, co in coeffs:
        if kind == "ye":
            k = pair_key(key[0], key[1], H)
            if k is None:
                return None
            d[("ye", k)] = d.get(("ye", k), 0) + co
        else:
            d[("yn", key)] = d.get(("yn", key), 0) + co
    return (d, Fraction(rhs))


def split_guards(stype, sface, kid, H):
    out = []
    n = len(sface)
    if stype == "quad" and n == 4:
        a = (sface[0], sface[2]); b = (sface[1], sface[3])
        if kid == 0: out.append(([("ye", a, 1)], S8_HI))
        elif kid == 1: out.append(([("ye", b, 1)], S8_HI))
        elif kid == 2: out.append(([("ye", a, -1)], -S8_LO))
        elif kid == 3: out.append(([("ye", b, -1)], -S8_LO))
    elif stype == "tri" and n == 3:
        prs = G.list_pairs(sface)
        if kid == 0:
            out.append(([("ye", p, -1) for p in prs], Fraction(-625, 100)))
        else:
            out.append(([("ye", p, 1) for p in prs], Fraction(625, 100)))
    elif stype == "218":
        x = sface[0]
        out.append(([("yn", x, -1)], Fraction(-218, 100)) if kid == 0 else ([("yn", x, 1)], Fraction(218, 100)))
    elif stype == "236":
        x = sface[0]
        out.append(([("yn", x, 1)], Fraction(236, 100)) if kid == 0 else ([("yn", x, -1)], Fraction(-236, 100)))
    elif stype == "edge":
        p = (sface[0], sface[1])
        out.append(([("ye", p, -1)], Fraction(-225, 100)) if kid == 0 else ([("ye", p, 1)], Fraction(225, 100)))
    elif stype == "pent" and n == 5:
        A = [(sface[i], sface[(i + 2) % 5]) for i in range(5)]
        GE = lambda p: ([("ye", p, -1)], -S8_LO)
        LE = lambda p: ([("ye", p, 1)], S8_HI)
        if kid == 0:
            for p in A:
                out.append(GE(p))
        elif 1 <= kid <= 5:
            k = kid - 1
            out.append(LE(A[k]))
            out.append(GE(A[(k + 2) % 5]))
            out.append(GE(A[(k + 3) % 5]))
        elif 6 <= kid <= 10:
            k = kid - 6
            out.append(LE(A[k]))
            out.append(LE(A[(k + 2) % 5]))
    elif stype == "hex" and n == 6:
        A = [(sface[i], sface[(i + 2) % 6]) for i in range(6)]
        GE = lambda p: ([("ye", p, -1)], -S8_LO)
        LE = lambda p: ([("ye", p, 1)], S8_HI)
        if kid == 0:
            for p in A:
                out.append(GE(p))
        else:
            out.append(LE(A[kid - 1]))
    elif stype == "mid":
        for x in (sface[0], sface[1]):
            out.append(([("yn", x, -1)], Fraction(-218, 100)))
    elif stype == "high":
        out.append(([("yn", sface[0], -1)], Fraction(-236, 100)))
    elif stype == "add_big":
        p = (sface[0], sface[1])
        out.append(([("ye", p, -1)], Fraction(-225, 100)))
        prs = G.list_pairs(sface)
        for i in range(3):
            q = [prs[i % 3], prs[(i + 1) % 3], prs[(i + 2) % 3]]
            out.append(([("ye", p2, -1) for p2 in q], Fraction(-625, 100)))
    return out


def walk(faces, case, guards, std, path):
    if case[1] == 0:
        yield faces, case[2][0][2], guards, std, path
        return
    info = case[2][0][2]
    stype, sface = info[0], P.to_list(info[1])
    kids = P.to_list(case[2][1])
    if stype in ("tri", "edge", "236", "218", "high", "mid", "add_big"):
        args = [faces] * len(kids); rootkids = set(range(len(kids)))
    elif stype == "quad":
        s13 = G.split_list(faces, (sface[1], sface[2]))
        s24 = G.split_list(faces, (sface[0], sface[1]))
        args = [s13, s24, s13, s24, faces]; rootkids = {4}
    elif stype in ("pent", "hex"):
        darts = G.rotate_l(G.list_pairs(sface), 1)
        singles = [G.split_list(faces, d) for d in darts]
        if stype == "hex":
            args = [faces] + singles; rootkids = {0}
        else:
            d2 = G.rotate_l(darts, 2)
            twos = [G.split_list(singles[i], d2[i]) for i in range(len(darts))]
            args = [faces] + singles + twos; rootkids = {0}
    for kid, (rec, kidcase) in enumerate(zip(args, kids)):
        g2 = list(guards)
        g2 += split_guards(stype, sface, kid, faces)
        st2 = std if (stype not in ("quad", "pent", "hex") or kid in rootkids) else False
        yield from walk(rec, kidcase, g2, st2, path + ((stype, kid),))


def diag_rows(Hroot, Hterm, std):
    if std:
        return []
    out = []
    for f in Hroot.face_pairs:
        n = len(f)
        if n <= 3:
            continue
        for i in range(n):
            a, b = f[(i + 1) % n][0], f[(i - 1) % n][0]
            k = pair_key(a, b, Hterm)
            if k is None:
                continue
            out.append(({("ye", k): -1}, Fraction(-252, 100), f"diaglo@{k}"))
    return out


def record_rows(term):
    out = []
    for sec in (term[2], term[3], term[4]):
        for c in P.to_list(sec):
            nm = c[2][0]
            for k in P.to_list(c[2][1]):
                out.append((nm, k))
    return out


def build_rows(H, term, guards, std, Hroot, extra_fams, root_block=False):
    """Returns list of dicts: tag, src(model/guard/diag), fam, row (S-scale int), rhs EV/Fraction (S-scale).

    Default universe = the terminal RECORD rows (all families; the archive
    obligation set) + split-path guards + HOL base_ineqs (diag_lo).
    `root_block=True` adds the full root97/ineq106/119-120 model block at H
    (S0 probe semantics; over-approximates root families at std=false).
    """
    S = 10 ** term[0]
    out = []
    if root_block:
        for name in ROOT97:
            for k in idx_set(name, H):
                row, b, fl = G.instantiate(name, k, H, S)
                out.append(dict(tag=f"{name}@{k}", src="model", fam=name, row=row, rhs=b))
        for i in range(len(H.darts)):
            j = H.face_of_dart(i)
            if 3 < len(H.face_pairs[j]):
                row, b, fl = G.instantiate("ineq106", i, H, S)
                out.append(dict(tag=f"ineq106@{i}", src="model", fam="ineq106", row=row, rhs=b))
        for i in range(len(H.darts_k[4])):
            for nm in ("ineq119", "ineq120"):
                row, b, fl = G.instantiate(nm, i, H, S)
                out.append(dict(tag=f"{nm}@{i}", src="model", fam=nm, row=row, rhs=b))
    # record rows of extra families (and any U rows not already added are harmless duplicates)
    famset = set(extra_fams) if extra_fams is not None else None
    added = set()
    for nm, k in record_rows(term):
        if famset is not None and nm not in famset:
            continue
        key = (nm, k)
        if key in added:
            continue
        added.add(key)
        row, b, fl = G.instantiate(nm, k, H, S)
        out.append(dict(tag=f"{nm}@{k}", src="model", fam=nm, row=row, rhs=b))
    for specs, rhs in guards:
        r = grow(H, specs, rhs)
        if r is None:
            continue
        row = {c: int(co) for c, co in r[0].items()}
        out.append(dict(tag="guard", src="path", fam="guard", row=row, rhs=r[1] * S))
    for row, rhs, tag in diag_rows(Hroot, H, std):
        out.append(dict(tag=tag, src="diag", fam="diaglo", row=dict(row), rhs=rhs * S))
    return out


def to_int(rows, S):
    out = []
    for r in rows:
        rhs = r["rhs"]
        b = rhs.ceil(S) if hasattr(rhs, "ceil") else math.ceil(rhs * S)
        out.append(dict(tag=r["tag"], src=r["src"], fam=r["fam"],
                        row={c: v * S for c, v in r["row"].items() if v * S}, b=b))
    return out


def write_lp(rows, path, objective="ln", mip=False):
    cols = sorted({c for r in rows for c in r["row"]})
    ci = {c: j for j, c in enumerate(cols)}
    L = ["Minimize"]
    if objective == "ln":
        terms = [f"1 c{j}" for j, c in enumerate(cols) if c[0] == "ln"]
        L.append(" obj: " + (" + ".join(terms) if terms else "0") + " + 0 zz")
    else:
        L.append(" obj: 0 zz")
    L.append("Subject To")
    for i, r in enumerate(rows):
        parts = [f"{v} c{ci[c]}" for c, v in r["row"].items() if v]
        if not parts:
            parts = ["0 zz"]
        L.append(f" r{i}: " + " + ".join(parts).replace("+ -", "- ") + f" <= {r['b']}")
    L.append("Bounds")
    for j, c in enumerate(cols):
        L.append(f" c{j} >= 0")
    for j, c in enumerate(cols):
        L.append(f" c{j} <= 1000000000000000000")
    L.append("End")
    Path(path).write_text("\n".join(L) + "\n")
    return cols, ci


def parse_col_table(path):
    txt = Path(path).read_text().splitlines()
    start = None
    for i, ln in enumerate(txt):
        if "Column name" in ln:
            start = i + 1
    rows_start = None
    for i, ln in enumerate(txt):
        if "Row name" in ln:
            rows_start = i + 1
    vals = {}
    for ln in txt[start:]:
        if not ln.strip() or ln.strip().startswith("Karush"):
            break
        parts = ln.split()
        if len(parts) < 4 or not parts[1].startswith("c"):
            continue
        try:
            vals[int(parts[1][1:])] = float(parts[3])
        except ValueError:
            pass
    marg = {}
    for ln in txt[rows_start:]:
        if not ln.strip() or ln.strip().startswith("Karush"):
            break
        parts = ln.split()
        if len(parts) < 3 or not parts[1].startswith("r"):
            continue
        try:
            marg[int(parts[1][1:])] = (parts[2], float(parts[3]) if len(parts) > 3 and _isnum(parts[3]) else 0.0,
                                       float(parts[-1]) if _isnum(parts[-1]) else 0.0)
        except ValueError:
            pass
    return vals, marg


def _isnum(s):
    try:
        float(s); return True
    except ValueError:
        return False


def unscaled(rows):
    """Return (A_rows as (col->Fraction-ish float), b as float, S2) at unit scale."""
    # S2 = max abs coefficient scale; use exact integer / S2 as decimal string
    S2 = 1
    for r in rows:
        for v in r["row"].values():
            S2 = max(S2, abs(v))
    # keep S2 as the *power of ten* >= max coeff for decimal exactness
    S2 = 10 ** len(str(S2))
    A = [dict((c, v / S2) for c, v in r["row"].items() if v) for r in rows]
    b = [r["b"] / S2 for r in rows]
    return A, b, S2


def write_lp_dec(A, b, cols, obj, path, ub=None):
    ci = {c: j for j, c in enumerate(cols)}
    L = ["Maximize" if obj == "ln" else "Minimize"]
    if obj == "ln":
        terms = [f"1 c{j}" for j, c in enumerate(cols) if c[0] == "ln"]
        L.append(" obj: " + (" + ".join(terms) if terms else "0 y0") + " + 0 zz")
    elif obj == "zero":
        L.append(" obj: 0 zz")
    elif obj == "bmin":
        terms = [f"{bv:.17g} y{i}" for i, bv in enumerate(b) if bv]
        L.append(" obj: " + " + ".join(terms).replace("+ -", "- ") + " + 0 zz")
    L.append("Subject To")
    if obj in ("ln", "zero"):
        for i, (a, bi) in enumerate(zip(A, b)):
            parts = [f"{v:.17g} c{ci[c]}" for c, v in a.items()] or ["0 zz"]
            L.append(f" r{i}: " + " + ".join(parts).replace("+ -", "- ") + f" <= {bi:.17g}")
    else:  # dual: A^T y >= c
        T = [[] for _ in cols]
        for i, a in enumerate(A):
            for c, v in a.items():
                T[ci[c]].append((i, v))
        for j, ent in enumerate(T):
            parts = [f"{v:.17g} y{i}" for i, v in ent] or ["0 zz"]
            rhs = 1 if (cols[j][0] == "ln") else 0
            L.append(f" k{j}: " + " + ".join(parts).replace("+ -", "- ") + f" >= {rhs}")
    L.append("Bounds")
    if obj in ("ln", "zero"):
        for j, c in enumerate(cols):
            L.append(f" c{j} >= 0")
        for j, c in enumerate(cols):
            L.append(f" c{j} <= 1e18")
    else:
        for i in range(len(A)):
            L.append(f" y{i} >= 0")
        if ub is not None:
            for i in range(len(A)):
                L.append(f" y{i} <= {ub}")
    L.append("End")
    Path(path).write_text("\n".join(L) + "\n")
    return ci


def parse_dec(path, n, prefix):
    txt = Path(path).read_text().splitlines()
    start = None
    for i, ln in enumerate(txt):
        if "Column name" in ln:
            start = i + 1
    vals = [0.0] * n
    for ln in txt[start:]:
        if not ln.strip() or ln.strip().startswith("Karush"):
            break
        parts = ln.split()
        if len(parts) < 4 or not parts[1].startswith(prefix):
            continue
        try:
            vals[int(parts[1][len(prefix):])] = float(parts[3])
        except ValueError:
            pass
    return vals


def parse_obj(path):
    txt = Path(path).read_text().splitlines()
    for ln in txt:
        if "obj = " in ln:
            try:
                return float(ln.split("obj = ")[1].split()[0])
            except Exception:
                pass
    return None


def solve_bound(rows, tag):
    cols = sorted({c for r in rows for c in r["row"]})
    A, b, S2 = unscaled(rows)
    write_lp_dec(A, b, cols, "ln", OUT / f"pb_{tag}.lp")
    try:
        r = subprocess.run([GLPSOL, "--lp", str(OUT / f"pb_{tag}.lp"), "-o", str(OUT / f"pb_{tag}.out")],
                           capture_output=True, text=True, timeout=LP_TIMEOUT)
    except subprocess.TimeoutExpired:
        return None, "TIMEOUT"
    if "OPTIMAL" not in r.stdout:
        return None, r.stdout
    obj = parse_obj(OUT / f"pb_{tag}.out")
    # dual extraction: minimise b^T y s.t. A^T y >= c
    write_lp_dec(A, b, cols, "bmin", OUT / f"pd_{tag}.lp")
    try:
        r2 = subprocess.run([GLPSOL, "--lp", str(OUT / f"pd_{tag}.lp"), "-o", str(OUT / f"pd_{tag}.out")],
                            capture_output=True, text=True, timeout=LP_TIMEOUT)
    except subprocess.TimeoutExpired:
        return None, "TIMEOUT"
    if "OPTIMAL" not in r2.stdout:
        return None, r2.stdout
    y = parse_dec(OUT / f"pd_{tag}.out", len(rows), "y")
    return dict(obj=obj, y=y, S2=S2, cols=cols), r.stdout


def solve_farkas(rows, tag):
    cols = sorted({c for r in rows for c in r["row"]})
    A, b, S2 = unscaled(rows)
    ci = {c: j for j, c in enumerate(cols)}
    T = [[] for _ in cols]
    for i, a in enumerate(A):
        for c, v in a.items():
            T[ci[c]].append((i, v))
    L = ["Minimize"]
    terms = [f"{bv:.17g} y{i}" for i, bv in enumerate(b) if bv]
    L.append(" obj: " + " + ".join(terms).replace("+ -", "- ") + " + 0 zz")
    L.append("Subject To")
    for j, ent in enumerate(T):
        parts = [f"{v:.17g} y{i}" for i, v in ent] or ["0 zz"]
        L.append(f" k{j}: " + " + ".join(parts).replace("+ -", "- ") + " >= 0")
    L.append("Bounds")
    for i in range(len(A)):
        L.append(f" y{i} >= 0")
    for i in range(len(A)):
        L.append(f" y{i} <= 1")
    L.append("End")
    p = OUT / f"pf_{tag}.lp"
    p.write_text("\n".join(L) + "\n")
    try:
        r = subprocess.run([GLPSOL, "--lp", str(p), "-o", str(OUT / f"pf_{tag}.out")],
                           capture_output=True, text=True, timeout=LP_TIMEOUT)
    except subprocess.TimeoutExpired:
        return None, "TIMEOUT"
    if "OPTIMAL" not in r.stdout:
        return None, r.stdout
    y = parse_dec(OUT / f"pf_{tag}.out", len(rows), "y")
    obj = parse_obj(OUT / f"pf_{tag}.out")
    return dict(y=y, S2=S2, obj=obj, cols=cols), r.stdout


def solve_farkas_strict(rows, tag, M=1):
    """Strict Farkas feasibility: y>=0, A^T y >= M (per nonzero column), b^T y <= -1."""
    cols = sorted({c for r in rows for c in r["row"]})
    ci = {c: j for j, c in enumerate(cols)}
    T = [[] for _ in cols]
    for i, r in enumerate(rows):
        for c, v in r["row"].items():
            if v:
                T[ci[c]].append((i, v))
    m = len(rows)
    L = ["Minimize", " obj: 0 zz", "Subject To"]
    for j, ent in enumerate(T):
        if not ent:
            continue
        L.append(" k%d: " % j + " + ".join("%d y%d" % (v, i) for i, v in ent).replace("+ -", "- ")
                 + " >= %d" % M)
    L.append(" norm: " + " + ".join("%d y%d" % (r["b"], i) for i, r in enumerate(rows) if r["b"]).replace("+ -", "- ")
             + " <= -1")
    L.append("Bounds")
    for i in range(m):
        L.append(" y%d >= 0" % i)
    L.append("End")
    p = OUT / f"fs_{tag}.lp"
    p.write_text("\n".join(L) + "\n")
    try:
        r = subprocess.run([GLPSOL, "--lp", str(p), "-o", str(OUT / f"fs_{tag}.out")],
                           capture_output=True, text=True, timeout=LP_TIMEOUT)
    except subprocess.TimeoutExpired:
        return None, "TIMEOUT"
    if "OPTIMAL" not in r.stdout and "FEASIBLE" not in r.stdout:
        return None, r.stdout
    y = parse_dec(OUT / f"fs_{tag}.out", m, "y")
    return y, r.stdout


def certify_terminal_strict(H, term, guards, std, Hroot, extra_fams, tag):
    """Universal channel: Farkas over (reduced rows + main), strict-margin, scaled."""
    S = 10 ** term[0]
    rows = to_int(build_rows(H, term, guards, std, Hroot, extra_fams, root_block=False), S)
    mainrow = {("ln", n): -S * S for n in H.nodes}
    rows = rows + [dict(tag="main", src="main", fam="main", row=mainrow, b=-12 * S * S)]
    univ_cols = sorted({c for r in rows for c in r["row"]})
    y, out = solve_farkas_strict(rows, tag)
    if y is None:
        return dict(kind="none", rows=rows, Y=[], univ_cols=univ_cols)
    for K in (10 ** 9, 10 ** 10, 10 ** 11, 10 ** 12):
        Y = [int(round(v * K)) for v in y]
        d, g = exact_check(rows, Y, K, 0, "farkas")
        if not d and g < 0:
            return dict(kind="farkas", rows=rows, Y=Y, D=K, G=g, obj=None, univ_cols=univ_cols)
    return dict(kind="none", rows=rows, Y=[], univ_cols=univ_cols)


def exact_check(rows, Y, D, c_obj, kind):
    """kind='bound': A^T Y >= D*c ; kind='farkas': A^T Y >= 0. Returns deficits."""
    cols = sorted({c for r in rows for c in r["row"]})
    deficits = []
    for c in cols:
        s = sum(r["row"].get(c, 0) * Y[i] for i, r in enumerate(rows))
        rhs = D if (kind == "bound" and c[0] == "ln") else 0
        if s < rhs:
            deficits.append((c, s - rhs))
    Gv = sum(r["b"] * Y[i] for i, r in enumerate(rows))
    return deficits, Gv


def repair(rows, Y, D, c_obj, kind, max_bump=10 ** 9):
    """Bump y_i (never decreases any column sum) to fix deficits; keep G<12D (bound) or <0 (farkas)."""
    cols = sorted({c for r in rows for c in r["row"]})
    Y = list(Y)
    for _ in range(3):
        deficits, Gv = exact_check(rows, Y, D, c_obj, kind)
        if not deficits:
            return Y, Gv, True
        # try a single row that covers all deficit columns with cheapest cost
        best = None
        for i, r in enumerate(rows):
            if all(r["row"].get(c, 0) > 0 for c, _ in deficits):
                cost = r["b"] if r["b"] > 0 else 0
                need = max(math.ceil(-dv / r["row"][c]) for c, dv in deficits)
                cand = (cost * need, need, i)
                if best is None or cand < best:
                    best = cand
        if best is not None and best[1] <= max_bump:
            Y[best[2]] += best[1]
            continue
        # otherwise bump per-column greedily
        for c, dv in deficits:
            cands = [(r["b"] if r["b"] > 0 else 0, i) for i, r in enumerate(rows) if r["row"].get(c, 0) > 0]
            if not cands:
                return Y, Gv, False
            cands.sort()
            for cost, i in cands:
                need = math.ceil(-dv / rows[i]["row"][c])
                Y[i] += need
                break
    deficits, Gv = exact_check(rows, Y, D, c_obj, kind)
    return Y, Gv, not deficits


def certify_terminal(H, term, guards, std, Hroot, extra_fams, tag):
    """Certificate cascade over the reduced row universe (+main where needed).

    Order (strict-margin Farkas first: it is the workhorse):
      1. strict Farkas on rows+main, margins 100/10/1/1000
      2. plain Farkas on rows (small-support, no main)
      3. plain Farkas on rows+main
      4. bound on rows (max lnsum < 12, dual)
    """
    S = 10 ** term[0]
    rows0 = to_int(build_rows(H, term, guards, std, Hroot, extra_fams, root_block=False), S)
    mainrow = dict(tag="main", src="main", fam="main",
                   row={("ln", n): -S * S for n in H.nodes}, b=-12 * S * S)
    rowsM = rows0 + [mainrow]
    univ0 = sorted({c for r in rows0 for c in r["row"]})
    univM = sorted({c for r in rowsM for c in r["row"]})
    # 1) strict Farkas (rows + main)
    for M in (100, 10, 1, 1000, 10000):
        ys, _ = solve_farkas_strict(rowsM, tag + f"_m{M}", M)
        if ys is None:
            continue
        for K in (10 ** 9, 10 ** 10, 10 ** 11, 10 ** 12):
            Y = [int(round(v * K)) for v in ys]
            d, g = exact_check(rowsM, Y, K, 0, "farkas")
            if not d and g < 0:
                return dict(kind="farkas-main", rows=rowsM, Y=Y, D=K, G=g, obj=None, univ_cols=univM)
    # 2) plain Farkas (rows alone)
    fr, _ = solve_farkas(rows0, tag)
    if fr is not None and fr["obj"] is not None and fr["obj"] < -1e-9:
        for K in (10 ** 6, 10 ** 8, 10 ** 9, 10 ** 10):
            Y = [int(round(v * K)) for v in fr["y"]]
            d, g = exact_check(rows0, Y, K, 0, "farkas")
            if not d and g < 0:
                return dict(kind="farkas", rows=rows0, Y=Y, D=K, G=g, obj=None, univ_cols=univ0)
    # 3) plain Farkas (rows + main)
    fm, _ = solve_farkas(rowsM, tag)
    if fm is not None and fm["obj"] is not None and fm["obj"] < -1e-9:
        for K in (10 ** 6, 10 ** 8, 10 ** 9, 10 ** 10):
            Y = [int(round(v * K)) for v in fm["y"]]
            d, g = exact_check(rowsM, Y, K, 0, "farkas")
            if not d and g < 0:
                return dict(kind="farkas-main", rows=rowsM, Y=Y, D=K, G=g, obj=None, univ_cols=univM)
    # 4) bound (rows alone, max lnsum < 12)
    br, _ = solve_bound(rows0, tag)
    if br is not None and br["obj"] is not None and br["obj"] < 12.0 - 1e-6:
        S2 = br["S2"]
        for r2 in (10 ** 6, 10 ** 9, 10 ** 12):
            D = S2 * r2
            Y = [int(round(v * r2)) for v in br["y"]]
            Y2, Gv, ok = repair(rows0, Y, D, 1, "bound")
            if ok and Gv < 12 * D:
                return dict(kind="bound", rows=rows0, Y=Y2, D=D, G=Gv, obj=br["obj"], univ_cols=univ0)
    return dict(kind="none", rows=rowsM, Y=[], univ_cols=univM)


_DAT_CERTS = {}


def load_graph(dat, gi):
    if dat not in _DAT_CERTS:
        _DAT_CERTS[dat] = [P.to_cert(v) for v in P.to_list(P.read_marshal(str(BIN / dat)))]
    certs = _DAT_CERTS[dat]
    cert = certs[gi]
    hid, faces0 = G.parse_record(cert["hypermap_string"])
    return hid, faces0, cert


def main():
    dat = sys.argv[1]; gi = int(sys.argv[2])
    hid, faces0, cert = load_graph(dat, gi)
    Hroot = G.Hyp(faces0)
    leaves = list(walk(faces0, cert["root_case"], [], True, ()))
    print(f"hid={hid} dat={dat} gi={gi} terminals={len(leaves)}")
    stats = []
    for ti, (ft, term, guards, std, pt) in enumerate(leaves):
        H = G.Hyp(ft)
        if term[1]:
            print(f"  ti={ti} infeasible terminal (skip)")
            continue
        res = certify_terminal(H, term, guards, std, Hroot, set(U) | CORE3, f"{hid}_{ti}")
        fams = sorted({r["fam"] for i, r in enumerate(res["rows"]) if res["Y"][i]})
        print(f"  ti={ti} prec={term[0]} std={std} path={'>'.join(f'{s}{k}' for s,k in pt) or 'root'} "
              f"rows={len(res['rows'])} kind={res['kind']} support={sum(1 for v in res.get('Y',[]) if v)} "
              f"G={res.get('G')} D={res.get('D')} obj={res.get('obj')} fams={fams}")
        stats.append(dict(ti=ti, kind=res["kind"], support=sum(1 for v in res.get("Y", []) if v),
                          fams=fams, nobj=res.get("obj")))
    print("SUMMARY", [(s["ti"], s["kind"], s["support"]) for s in stats])


if __name__ == "__main__":
    main()
