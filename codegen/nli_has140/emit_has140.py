#!/usr/bin/env python3
"""emit_has140.py — Reproducible ADR-10 code generator for the 19-debt `Has140` campaign.

Ready to land in `codegen/nli_has140/emit_has140.py`!
Features:
- Uses `codegen/lib/emit.py` (`make_header`, `write_lean_file(..., forbid_heavy_imports=True)`).
- Emits zero-Mathlib batched `Cert<ijk>.lean` files (`import Kepler.Nli.Has140.Has140Core` ONLY),
  using `noncomputable def` for certificate trees + single batched `by decide`.
- Re-runs exact bit-identical 2^-96 PackedFuseSymK2 verification on our unified 184-node
  `mkMainDag3D` / 44-node `mkEulerDag3D` using the 4 formally-proved `Has140Core` LIT7
  constants (`litPi2`, `litSol0`, `litCLy`, `litOnePlusC1Pi`) and exact `Fraction` guillotine
  tree cover before writing any `.lean` file!
- Emits kernel-checked negative controls for `4_4_4` (`nc_bad_thresh_444`, `nc_unsplit_root_444`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

REPO_ROOT = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")
SCOUT_DIR = Path("/Users/zhangzhuo/c17_backup/lane_snapshots/t11-has140-scout-w1")

sys.path.insert(0, str(REPO_ROOT))
from codegen.lib.emit import make_header, sha256_bytes, write_lean_file

sys.path.insert(0, "/Users/zhangzhuo/c17_backup/lane_snapshots/tsk-wkguesb-2d-close-w1/src")
from packed_k2_mirror import (
    PJetEnv, PS, pqi_from_frac, sqrt_bracket_qr, p_ceil_frac,
)

# Exact 4 formally-proved 2^-96 LIT7 intervals matching Has140Core.lean verbatim!
LIT7_140 = {
    "pi2":            (124451306656115542615156257110, 124451306656115542615552397924),
    "sol0":           (43677344954778520580263482021,  43677344987731328789693642903),
    "cLy":            (26736405194934066541048525517,  26736405215105613907633625110),
    "one_plus_c1_pi": (292579958267009605810575996243, 292579958299962414020798438751),
}

# Canonical StripSlot parameters matching Has140MonoKit routers (all exact Fractions!)
STRIP_SLOTS = {
    # label -> (c0, c1, dSol, s0, s1)
    "4":    (F(161, 100), F(45, 100), F(-1),       F(0),          F(0)),
    "3":    (F(69, 100),  F(59, 100), F(-1),       F(4),          F(0)),
    "3a":   (F(126, 100), F(50, 100), F(-1),       F(4),          F(0)),
    "3b":   (F(69, 100),  F(59, 100), F(-1),       F(7),          F(0)),
    "2":    (F(301, 100), F(0),       F(-1),       F(10),         F(0)),
    "2hi":  (F(165, 100), F(34, 100), F(-1),       F(10),         F(0)),
    "2lo":  (F(301, 100), F(0),       F(-1),       F(-180, 100),  F(300, 100)),
    "2hi3": (F(125, 100), F(44, 100), F(-1),       F(10),         F(0)),
    "2mid": (F(205, 100), F(24, 100), F(-1),       F(155, 100),   F(218, 100)),
    "2lo3": (F(301, 100), F(0),       F(-1),       F(-440, 100),  F(366, 100)),
    "0":    (F(94, 100),  F(54, 100), F(-1),       F(0),          F(0)),
    "0lo":  (F(133, 100), F(49, 100), F(-1),       F(0),          F(0)),
    "0hi":  (F(94, 100),  F(54, 100), F(-1, 2),    F(0),          F(0)),
    "0a":   (F(147, 100), F(47, 100), F(-1),       F(0),          F(0)),
    "0b":   (F(119, 100), F(51, 100), F(-35, 52),  F(0),          F(0)),
    "0c":   (F(94, 100),  F(54, 100), F(-17, 52),  F(0),          F(0)),
}

def resolve_slot_params(label: str, mode2: int):
    if mode2 == 3:
        if label == "2hi": return STRIP_SLOTS["2hi3"]
        if label == "2lo": return STRIP_SLOTS["2lo3"]
    return STRIP_SLOTS[label]

def fmt_cqr(q: F) -> str:
    return f"⟨{q.numerator}, {q.denominator - 1}⟩"

def fmt_slot(s) -> str:
    c0, c1, dSol, s0, s1 = s
    return f"⟨{fmt_cqr(c0)}, {fmt_cqr(c1)}, {fmt_cqr(dSol)}, {fmt_cqr(s0)}, {fmt_cqr(s1)}⟩"

def build_unified_prefix(st_i, st_j, st_k):
    """Exact 24-node prefix matching Has140Core.mkPrefixDag3D."""
    dag = [
        (1, 0, 0, None),
        (1, 1, 0, None),
        (1, 2, 0, None),
        (2, 1, 2, None),
        (0, 0, 0, pqi_from_frac(st_i[0], st_i[0])),
        (0, 0, 0, pqi_from_frac(st_i[1], st_i[1])),
        (4, 5, 3, None),
        (2, 4, 6, None),
        (2, 0, 1, None),
        (0, 0, 0, pqi_from_frac(st_j[0], st_j[0])),
        (0, 0, 0, pqi_from_frac(st_j[1], st_j[1])),
        (4, 10, 8, None),
        (2, 9, 11, None),
        (2, 0, 2, None),
        (0, 0, 0, pqi_from_frac(st_k[0], st_k[0])),
        (0, 0, 0, pqi_from_frac(st_k[1], st_k[1])),
        (4, 15, 13, None),
        (2, 14, 16, None),
        (4, 0, 0, None),
        (4, 1, 1, None),
        (4, 2, 2, None),
        (4, 7, 7, None),
        (4, 17, 17, None),
        (4, 12, 12, None),
    ]
    assert len(dag) == 24
    return dag

def build_unified_euler(st_i, st_j, st_k):
    """Exact 44-node DAG matching Has140Core.mkEulerDag3D."""
    dag = build_unified_prefix(st_i, st_j, st_k) + [
        (0, 0, 0, pqi_from_frac(F(1, 2), F(1, 2))),
        (4, 0, 1, None),
        (4, 25, 2, None),
        (2, 19, 20, None),
        (3, 27, 21, None),
        (4, 0, 28, None),
        (4, 24, 29, None),
        (2, 18, 20, None),
        (3, 31, 22, None),
        (4, 1, 32, None),
        (4, 24, 33, None),
        (2, 18, 19, None),
        (3, 35, 23, None),
        (4, 2, 36, None),
        (4, 24, 37, None),
        (2, 26, 30, None),
        (2, 34, 38, None),
        (2, 39, 40, None),
        (0, 0, 0, pqi_from_frac(F(0), F(0))),
        (3, 42, 41, None),
    ]
    assert len(dag) == 44
    return dag

def build_unified_main(st_i, st_j, st_k, thresh=F(712, 1000)):
    """Exact 184-node DAG matching Has140Core.mkMainDag3D."""
    dag = build_unified_prefix(st_i, st_j, st_k) + [
        (2, 18, 19, None), (2, 24, 20, None), (2, 21, 22, None), (2, 26, 23, None),
        (2, 25, 27, None), (0, 0, 0, pqi_from_frac(F(2), F(2))),
        (4, 18, 21, None), (2, 18, 21, None), (4, 29, 31, None), (3, 28, 32, None), (4, 30, 33, None),
        (4, 19, 22, None), (2, 19, 22, None), (4, 29, 36, None), (3, 28, 37, None), (4, 35, 38, None),
        (4, 20, 23, None), (2, 20, 23, None), (4, 29, 41, None), (3, 28, 42, None), (4, 40, 43, None),
        (4, 19, 20, None), (4, 45, 21, None), (4, 18, 20, None), (4, 47, 22, None),
        (4, 18, 19, None), (4, 49, 23, None), (4, 21, 22, None), (4, 51, 23, None),
        (2, 34, 39, None), (2, 53, 44, None), (2, 46, 48, None), (2, 50, 52, None),
        (2, 55, 56, None), (3, 54, 57, None),
        (6, 58, 0, None),  # 59: sqrt(D)
        # d4 [60..74]
        (2, 19, 20, None), (2, 60, 22, None), (2, 61, 23, None), (4, 29, 21, None),
        (2, 18, 63, None), (3, 62, 64, None), (4, 18, 65, None), (4, 19, 22, None),
        (2, 66, 67, None), (4, 20, 23, None), (2, 68, 69, None), (4, 19, 20, None),
        (4, 22, 23, None), (2, 71, 72, None), (3, 70, 73, None),
        # d5 [75..89]
        (2, 20, 18, None), (2, 75, 23, None), (2, 76, 21, None), (4, 29, 22, None),
        (2, 19, 78, None), (3, 77, 79, None), (4, 19, 80, None), (4, 20, 23, None),
        (2, 81, 82, None), (4, 18, 21, None), (2, 83, 84, None), (4, 20, 18, None),
        (4, 23, 21, None), (2, 86, 87, None), (3, 85, 88, None),
        # d6 [90..104]
        (2, 18, 19, None), (2, 90, 21, None), (2, 91, 22, None), (4, 29, 23, None),
        (2, 20, 93, None), (3, 92, 94, None), (4, 20, 95, None), (4, 18, 21, None),
        (2, 96, 97, None), (4, 19, 22, None), (2, 98, 99, None), (4, 18, 19, None),
        (4, 21, 22, None), (2, 101, 102, None), (3, 100, 103, None),
        # dih1..3 [105..127]
        (0, 0, 0, pqi_from_frac(F(0), F(0))), (7, 0, 0, "pi2"),
        (4, 29, 0, None), (4, 107, 59, None), (3, 105, 74, None), (5, 108, 0, None),
        (4, 109, 110, None), (11, 111, 0, None), (2, 106, 112, None),
        (4, 29, 1, None), (4, 114, 59, None), (3, 105, 89, None), (5, 115, 0, None),
        (4, 116, 117, None), (11, 118, 0, None), (2, 106, 119, None),
        (4, 29, 2, None), (4, 121, 59, None), (3, 105, 104, None), (5, 122, 0, None),
        (4, 123, 124, None), (11, 125, 0, None), (2, 106, 126, None),
        # taum [128..145]
        (0, 0, 0, pqi_from_frac(F(1), F(1))), (7, 2, 0, "cLy"),
        (3, 0, 29, None), (4, 129, 130, None), (2, 128, 131, None),
        (3, 1, 29, None), (4, 129, 133, None), (2, 128, 134, None),
        (3, 2, 29, None), (4, 129, 136, None), (2, 128, 137, None),
        (4, 132, 113, None), (4, 135, 120, None), (2, 139, 140, None),
        (4, 138, 127, None), (2, 141, 142, None), (7, 3, 0, "one_plus_c1_pi"), (3, 143, 144, None),
        # slots [146..178]
        (7, 1, 0, "sol0"),
        (0, 0, 0, pqi_from_frac(F(247, 2500), F(247, 2500))),
        (0, 0, 0, pqi_from_frac(F(1, 100), F(1, 100))),
        # st234 (sum = 3) [149..158]
        (0, 0, 0, pqi_from_frac(st_i[2], st_i[2])), (4, 149, 146, None),
        (4, 148, 3, None), (3, 147, 151, None),
        (0, 0, 0, pqi_from_frac(st_i[3], st_i[3])), (0, 0, 0, pqi_from_frac(st_i[4], st_i[4])),
        (4, 154, 3, None), (2, 153, 155, None), (4, 152, 156, None), (2, 150, 157, None),
        # st126 (sum = 8) [159..168]
        (0, 0, 0, pqi_from_frac(st_j[2], st_j[2])), (4, 159, 146, None),
        (4, 148, 8, None), (3, 147, 161, None),
        (0, 0, 0, pqi_from_frac(st_j[3], st_j[3])), (0, 0, 0, pqi_from_frac(st_j[4], st_j[4])),
        (4, 164, 8, None), (2, 163, 165, None), (4, 162, 166, None), (2, 160, 167, None),
        # st135 (sum = 13) [169..178]
        (0, 0, 0, pqi_from_frac(st_k[2], st_k[2])), (4, 169, 146, None),
        (4, 148, 13, None), (3, 147, 171, None),
        (0, 0, 0, pqi_from_frac(st_k[3], st_k[3])), (0, 0, 0, pqi_from_frac(st_k[4], st_k[4])),
        (4, 174, 13, None), (2, 173, 175, None), (4, 172, 176, None), (2, 170, 177, None),
        # root [179..183]
        (2, 145, 158, None), (2, 168, 178, None), (2, 179, 180, None),
        (0, 0, 0, pqi_from_frac(thresh, thresh)), (3, 181, 182, None),
    ]
    assert len(dag) == 184
    return dag

def build_guillotine_tree(st_i, st_j, st_k, sym_mode: str, thresh: F = F(712, 1000)):
    """Exact recursive guillotine search producing a CoverTree3D certified against
    the unified 184-node DAG and formally-proved LIT7_140 constants."""
    env = PJetEnv(3)
    ea_dag = build_unified_euler(st_i, st_j, st_k)
    main_dag = build_unified_main(st_i, st_j, st_k, thresh=thresh)

    Y_LO, Y_HI = F(2, 1), F(252, 100)
    root_box = ((Y_LO, Y_HI), (Y_LO, Y_HI), (Y_LO, Y_HI))

    sym_checks = []
    if sym_mode == "ord123":
        sym_checks = [("y2_lt_y1", 0, 1), ("y3_lt_y2", 1, 2)]
    elif sym_mode == "ord13":
        sym_checks = [("y3_lt_y1", 0, 2)]
    elif sym_mode == "ord23":
        sym_checks = [("y3_lt_y2", 1, 2)]
    elif sym_mode == "ord12":
        sym_checks = [("y2_lt_y1", 0, 1)]

    counts = {"main": 0, "euler": 0, "sym": 0}
    min_slack = [None]
    vol_sum = [F(0)]

    def rec(box, depth):
        for lo, hi in box:
            assert lo < hi
        # 1. Sym guard
        for gname, a_idx, b_idx in sym_checks:
            if box[b_idx][1] < box[a_idx][0]:
                counts["sym"] += 1
                vol_sum[0] += (box[0][1]-box[0][0])*(box[1][1]-box[1][0])*(box[2][1]-box[2][0])
                return ("leaf", box, ("sym", gname))
        # 2. Euler branch
        ok, slack, _, _, _, _, _ = env.eval_dag(ea_dag, LIT7_140, list(box))
        if ok:
            counts["euler"] += 1
            vol_sum[0] += (box[0][1]-box[0][0])*(box[1][1]-box[1][0])*(box[2][1]-box[2][0])
            cq = [(lo + hi) / 2 for lo, hi in box]
            wq = [(hi - lo) / 2 for lo, hi in box]
            return ("leaf", box, ("euler", cq, wq))
        # 3. Main branch (capture exact sqrt brackets V1, V2 from the mirror!)
        ok, slack, _, _, sq_info, _, _ = env.eval_dag(main_dag, LIT7_140, list(box), allow_tag12=False)
        if ok:
            counts["main"] += 1
            vol_sum[0] += (box[0][1]-box[0][0])*(box[1][1]-box[1][0])*(box[2][1]-box[2][0])
            sl = slack / PS
            if min_slack[0] is None or sl < min_slack[0]:
                min_slack[0] = sl
            cq = [(lo + hi) / 2 for lo, hi in box]
            wq = [(hi - lo) / 2 for lo, hi in box]
            assert 59 in sq_info, f"Missing sqrt node 59 in {sq_info}"
            v1_lo, v1_hi, v2_lo, v2_hi = sq_info[59]
            return ("leaf", box, ("main", cq, wq, [v1_lo, v1_hi, v2_lo, v2_hi]))
        # 4. Split widest axis at exact midpoint
        widths = [hi - lo for lo, hi in box]
        ax = max(range(3), key=lambda k: widths[k])
        lo, hi = box[ax]
        mid = (lo + hi) / 2
        assert lo < mid < hi
        b1 = list(box); b1[ax] = (lo, mid)
        b2 = list(box); b2[ax] = (mid, hi)
        left = rec(tuple(b1), depth + 1)
        right = rec(tuple(b2), depth + 1)
        return ("node", box, ax, mid, left, right)

    tree = rec(root_box, 0)
    assert vol_sum[0] == (Y_HI - Y_LO) ** 3, f"Volume mismatch: {vol_sum[0]}"
    return tree, counts, min_slack[0]

def fmt_box(box) -> str:
    (l0, h0), (l1, h1), (l2, h2) = box
    return f"⟨{fmt_cqr(l0)}, {fmt_cqr(l1)}, {fmt_cqr(l2)}, {fmt_cqr(h0)}, {fmt_cqr(h1)}, {fmt_cqr(h2)}⟩"

def fmt_tree(node, indent=2) -> str:
    sp = " " * indent
    if node[0] == "leaf":
        _, box, cert = node
        if cert[0] == "sym":
            return f"{sp}.leaf {fmt_box(box)} (.sym .{cert[1]})"
        elif cert[0] == "euler":
            _, cq, wq = cert
            args = " ".join(fmt_cqr(q) for q in cq + wq)
            return f"{sp}.leaf {fmt_box(box)} (.euler {args})"
        elif cert[0] == "main":
            _, cq, wq, sq = cert
            args = " ".join(fmt_cqr(q) for q in cq + wq + sq)
            return f"{sp}.leaf {fmt_box(box)} (.main {args})"
    else:
        _, box, ax, cut, left, right = node
        return (
            f"{sp}.node {fmt_box(box)} {ax} {fmt_cqr(cut)}\n"
            f"{sp}  (\n{fmt_tree(left, indent + 4)}\n{sp}  )\n"
            f"{sp}  (\n{fmt_tree(right, indent + 4)}\n{sp}  )"
        )

def compute_unsplit_root_sqrt(st_i, st_j, st_k):
    """Compute valid sqrt brackets on the unsplit root box for NC2 (so failure is due to slack, not bogus sqrt)."""
    env = PJetEnv(3)
    main_dag = build_unified_main(st_i, st_j, st_k)
    Y_LO, Y_HI = F(2, 1), F(252, 100)
    box = [(Y_LO, Y_HI)] * 3
    ok, _, _, _, sq_info, _, _ = env.eval_dag(main_dag, LIT7_140, box, allow_tag12=False)
    assert not ok, "Unsplit root unexpectedly passed!"
    if sq_info and 59 in sq_info:
        v1_lo, v1_hi, v2_lo, v2_hi = sq_info[59]
        return [v1_lo, v1_hi, v2_lo, v2_hi]
    return [F(1), F(100), F(1), F(100)]

def emit_debt_cert(debt_key: str, out_path: Path, with_neg_controls: bool = False):
    results = json.loads((SCOUT_DIR / "results_all19.json").read_text())
    info = results[debt_key]
    m0, m3, m2 = info["cfg"]
    tag = debt_key.replace("_", "")

    input_digest = sha256_bytes(json.dumps({"debt": debt_key, "cfg": info["cfg"], "lit7": LIT7_140}, sort_keys=True).encode())
    header = make_header(
        generator="codegen/nli_has140/emit_has140.py",
        input_sha256=input_digest,
        note=f"Zero-Mathlib batched 3D K2 certificate for T11 debt 7550003505_{debt_key}",
    )

    lines = [
        header,
        "import Kepler.Nli.Has140.Has140Core",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        "",
        f"namespace Kepler.Nli.Has140.Cert{tag}",
        "",
        "open Kepler.Nli.Has140.Core",
        "",
    ]

    summary = []
    for s_idx, st in enumerate(info["strips"]):
        li, lj, lk = st["strip"]
        st_i = resolve_slot_params(li, m2)
        st_j = resolve_slot_params(lj, m2)
        st_k = resolve_slot_params(lk, m2)
        if li == lj == lk:
            sm = "ord123"
        elif li == lj:
            sm = "ord13"
        elif lj == lk:
            sm = "ord23"
        elif li == lk:
            sm = "ord12"
        else:
            sm = "none"

        tree, counts, msl = build_guillotine_tree(st_i, st_j, st_k, sm)
        tot = counts["main"] + counts["euler"] + counts["sym"]
        summary.append((s_idx, f"{li}_{lj}_{lk}", sm, tot, counts, msl))

        suf = "" if len(info["strips"]) == 1 else f"_{s_idx}"
        lines.append(f"/-- Strip {s_idx} (`{li}_{lj}_{lk}`, sym=`.{sm}`, {tot} leaves: {counts['main']} main / {counts['euler']} euler / {counts['sym']} sym). -/")
        lines.append(f"def params{tag}{suf} : StripParams :=")
        lines.append(f"  ⟨{fmt_slot(st_i)},")
        lines.append(f"   {fmt_slot(st_j)},")
        lines.append(f"   {fmt_slot(st_k)},")
        lines.append(f"   {fmt_cqr(F(712, 1000))}⟩")
        lines.append("")
        lines.append(f"noncomputable def tree{tag}{suf} : CoverTree3D :=")
        lines.append(fmt_tree(tree, indent=2))
        lines.append("")
        lines.append(f"theorem cert{tag}{suf} : checkStripTree params{tag}{suf} .{sm} tree{tag}{suf} = true := by")
        lines.append("  decide")
        lines.append("")

        if with_neg_controls and s_idx == 0:
            lines.append("/-- Negative control NC1: corrupted threshold (`712/1000 + 25/10 = 3212/1000`) rejected by kernel. -/")
            lines.append(f"def params{tag}BadThresh : StripParams :=")
            lines.append(f"  {{ params{tag}{suf} with thresh := {fmt_cqr(F(3212, 1000))} }}")
            lines.append("")
            lines.append(f"theorem nc_bad_thresh_{tag} : checkStripTree params{tag}BadThresh .{sm} tree{tag}{suf} = false := by")
            lines.append("  decide")
            lines.append("")
            sq_root = compute_unsplit_root_sqrt(st_i, st_j, st_k)
            cq_r = [F(226, 100)] * 3
            wq_r = [F(26, 100)] * 3
            rargs = " ".join(fmt_cqr(q) for q in cq_r + wq_r + sq_root)
            lines.append("/-- Negative control NC2: unsplit root box `[2, 2.52]^3` rejected by kernel. -/")
            lines.append(f"noncomputable def unsplitRoot{tag} : CoverTree3D :=")
            lines.append(f"  .leaf rootBox3C (.main {rargs})")
            lines.append("")
            lines.append(f"theorem nc_unsplit_root_{tag} : checkStripTree params{tag}{suf} .{sm} unsplitRoot{tag} = false := by")
            lines.append("  decide")
            lines.append("")

    lines.append(f"end Kepler.Nli.Has140.Cert{tag}")
    lines.append("")
    source = "\n".join(lines)
    digest = write_lean_file(out_path, source, max_lines=2000, forbid_heavy_imports=True)
    nlines = source.count("\n")
    print(f"[EMIT OK] {out_path} | lines={nlines} | sha256={digest[:12]}")
    for s_idx, slab, sm, tot, counts, msl in summary:
        print(f"  strip {s_idx} ({slab}, {sm}): {tot} leaves ({counts['main']} main, {counts['euler']} euler, {counts['sym']} sym), min_slack={msl:+.3e}")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--debt", required=True, help="e.g. 4_4_4")
    ap.add_argument("--out", required=True, help="Output .lean path")
    ap.add_argument("--neg-controls", action="store_true")
    args = ap.parse_args()
    emit_debt_cert(args.debt, Path(args.out), with_neg_controls=args.neg_controls)
