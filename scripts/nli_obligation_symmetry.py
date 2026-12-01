#!/usr/bin/env python3
"""nli_obligation_symmetry.py — 义务图第二轮：对称等价类 + 定义域包含。

只读项目源与 `reference/flyspeck`；唯一写入是 `--out` 指定的 TSV（默认新增
`docs/nli-obligation-symmetry-2026-12-01.tsv`）。不运行 Lean/Lake，不修改既有文件。

判定口径（保守）：
- HIGH 对称：原版生成器显式给出 reverse/置换，当前仅 `181212899 d` 的
  `dart_template` vs `dart_template_reverse` + `mk_iqd rev`（ineq.hl:3275-3339）。
- MEDIUM 模板参数类：生成器实例化后只依赖 `(w,m)` 与区间多重集（ZTGIJCF4，
  ineq.hl:459-499）。这类只说明“同一证书形状/可共排程”，是否真等价还需
  `gamma4fgcy`/`dih_y`/`rad2_x` 对相应边置换的不变性桥；本脚本不伪造该桥。
- strict subsumption：同一 body（OX 用 prep 结论串 exact hash；生成族用模板参数）
  且**同坐标序**定义域严格包含。不同系数/不同 body 不判包含。
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import math
import re
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import nli_original_proof_retriage as retriage

OUT_REL = "docs/nli-obligation-symmetry-2026-12-01.tsv"
PREP_REL = "reference/flyspeck/text_formalization/nonlinear/prep.hl"
INEQ_REL = "reference/flyspeck/text_formalization/nonlinear/ineq.hl"
MERGE_REL = "reference/flyspeck/text_formalization/nonlinear/merge_ineq.hl"

FIELDS = [
    "kind",
    "class_id",
    "family",
    "confidence",
    "representative",
    "members",
    "member_statuses",
    "domain_signature",
    "evidence",
    "next_action",
]

IDV_RE = re.compile(r'idv\s*=\s*"([^"]+)"')
NUM_RE = re.compile(r"[&#](?=\d|\.)")


def norm_ws(s: str) -> str:
    return re.sub(r"\s+", "", s)


def clean(s: str) -> str:
    return " ".join(str(s).replace("\t", " ").split())


# ---------------------------------------------------------------- prep terms


def load_prep_terms(repo: Path) -> dict[str, str]:
    text = (repo / PREP_REL).read_text(encoding="utf-8")
    matches = list(IDV_RE.finditer(text))
    out: dict[str, str] = {}
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        seg = text[m.start():end]
        p = seg.find("ineq=")
        if p < 0:
            continue
        b0 = seg.find("`", p)
        if b0 < 0:
            continue
        b1 = seg.find("`", b0 + 1)
        if b1 < 0:
            continue
        out[m.group(1)] = seg[b0 + 1:b1]
    return out


def match_bracket(text: str, start: int) -> int:
    depth = 0
    for i in range(start, len(text)):
        if text[i] == "[":
            depth += 1
        elif text[i] == "]":
            depth -= 1
            if depth == 0:
                return i
    return -1


def parse_ineq_term(term: str):
    p = term.find("ineq")
    if p < 0:
        return None
    lb = term.find("[", p)
    if lb < 0:
        return None
    rb = match_bracket(term, lb)
    if rb < 0:
        return None
    inside = term[lb + 1:rb]
    conclusion = term[rb + 1:]
    bounds: dict[int, tuple[str, str]] = {}
    for entry in inside.split(";"):
        m = re.match(r"\s*(.*?),\s*x(\d)\s*,(.*?)\s*$", entry, re.S)
        if not m:
            continue
        lo, var, hi = m.group(1), int(m.group(2)), m.group(3)
        bounds[var] = (norm_ws(lo), norm_ws(hi))
    return bounds, norm_ws(conclusion)


_CONST = {
    "hminus": 1.26,
    "hplus": 1.3254,
    "h0": 1.26,
    "sqrt8": math.sqrt(8.0),
    "pi": math.pi,
}
_SOL0 = 3.0 * math.atan(_CONST["sqrt8"]) - _CONST["pi"]
_CONST["sol0"] = _SOL0
_CONST["const1"] = _SOL0 / _CONST["pi"]


def eval_hol_real(s: str):
    if s is None:
        return None
    t = s.replace("--", "-")
    t = re.sub(r"\bpow\b", "**", t)
    t = NUM_RE.sub("", t)
    try:
        return float(eval(t, {"__builtins__": {}}, dict(_CONST)))
    except Exception:
        return None


def intervals_from_bounds(bounds: dict[int, tuple[str, str]]):
    out: dict[int, tuple[float, float]] = {}
    for v, (lo, hi) in bounds.items():
        lo_f = eval_hol_real(lo)
        hi_f = eval_hol_real(hi)
        if lo_f is None or hi_f is None:
            return None
        out[v] = (lo_f, hi_f)
    return out


def domain_sig(bounds: dict[int, tuple[str, str]]) -> str:
    return ";".join(f"x{v}=[{lo},{hi}]" for v, (lo, hi) in sorted(bounds.items()))


def sorted_domain_sig(bounds: dict[int, tuple[str, str]]) -> str:
    return "|".join(sorted(f"[{lo},{hi}]" for lo, hi in bounds.values()))


def subset_strict(a: dict[int, tuple[float, float]], b: dict[int, tuple[float, float]]) -> bool:
    if set(a) != set(b):
        return False
    tol = 1e-9
    strict = False
    for v in a:
        alo, ahi = a[v]
        blo, bhi = b[v]
        if not (blo <= alo + tol and ahi <= bhi + tol):
            return False
        if alo - blo > 1e-8 or bhi - ahi > 1e-8:
            strict = True
    return strict


# ---------------------------------------------------------------- generator formulas


def bits_of(original_id: str, prefix: str, nbits: int) -> list[int] | None:
    if not original_id.startswith(prefix + " "):
        return None
    parts = original_id[len(prefix) + 1:].split()
    if len(parts) < nbits + 1:
        return None
    try:
        return [int(x) for x in parts[:nbits]]
    except ValueError:
        return None


def interval_str(lo: str, hi: str) -> tuple[str, str]:
    return (norm_ws(lo), norm_ws(hi))


def zt_info(original_id: str):
    bits = bits_of(original_id, "ZTGIJCF4", 4)
    if bits is None:
        return None
    w = 1 + sum(1 for b in bits if b == 1)
    m = 1 if (w == 2 and bits[1] == 1) else 0
    bounds = {
        1: interval_str("&2 * hminus", "&2 * hplus"),
        2: interval_str("&2", "&2 * hminus"),
    }
    for idx, b in zip((3, 4, 5, 6), bits):
        bounds[idx] = interval_str("&2", "&2 * hminus") if b == 0 else interval_str("&2 * hminus", "sqrt8")
    # Template-parameter class.  w!=2: m=0 and the four bit positions share one multiset class.
    # w==2: i4 is distinguished by the m term; the other three positions form the m=0 class.
    if w == 2:
        class_key = ("ZTGIJCF4", "w", w, "m", m, "single_i4" if m else "single_not_i4")
    else:
        class_key = ("ZTGIJCF4", "w", w, "m", m, "weight", sum(bits))
    body_key = ("ZTGIJCF4", w, m)
    return class_key, body_key, bounds


def qitnpea1_info(original_id: str):
    bits = bits_of(original_id, "QITNPEA1", 2)
    if bits is None:
        return None
    i3, i4 = bits
    x = ["&2", "&2 * hminus", "&2 * hplus", "sqrt8"]
    def iv(i: int):
        return interval_str(x[i], x[i + 1])
    bounds = {
        1: interval_str("&2 * hminus", "&2 * hplus"),
        2: interval_str("&2", "&2 * hminus"),
        3: iv(i3),
        4: iv(i4),
        5: interval_str("&2", "&2 * hminus"),
        6: interval_str("&2", "&2 * hminus"),
    }
    w = 1 + (1 if i3 == 1 else 0) + (1 if i4 == 1 else 0)
    # No generator-level quotient is taken here; keep the exact case as the class.
    class_key = ("QITNPEA1", i3, i4)
    body_key = ("QITNPEA1", "w", w)
    return class_key, body_key, bounds


def pair181_info(original_id: str):
    m = re.fullmatch(r"181212899 (\d)", original_id)
    if not m:
        return None
    d = int(m.group(1))
    y4 = {
        0: ("#2.52", "sqrt8"),
        1: ("#2.52", "sqrt8"),
        2: ("sqrt8", "sqrt8"),
        3: ("sqrt8", "sqrt8"),
        4: ("#2.52", "#2.52"),
        5: ("#2.52", "#2.52"),
    }[d]
    rev = d % 2 == 1
    bounds = {
        1: interval_str("#2.0", "#2.52"),
        2: interval_str("#2.0", "#2.52"),
        3: interval_str("#2.0", "#2.52"),
        4: interval_str(*y4),
        5: interval_str("#2.52", "sqrt8") if rev else interval_str("#2.0", "#2.52"),
        6: interval_str("#2.0", "#2.52") if rev else interval_str("#2.52", "sqrt8"),
    }
    class_key = ("181212899", "revpair", d // 2)
    body_key = class_key
    return class_key, body_key, bounds


def ox_info(row: dict[str, str], prep_terms: dict[str, str]):
    rid = row["original_id"]
    term = prep_terms.get("prep-" + rid)
    if not term:
        return None
    parsed = parse_ineq_term(term)
    if not parsed:
        return None
    bounds, conclusion = parsed
    m = re.search(r"OXLZLEZ 6346351218 (\d+) (\d+)", rid)
    n = m.group(1) if m else "?"
    body_key = ("OXLZLEZ", n, conclusion)
    # Exact same prep conclusion + same-coordinate domain containment is the only OX
    # subsumption we trust.  No permutation quotient is taken for OX here.
    class_key = ("ID", rid)
    return class_key, body_key, bounds


def info_for_row(row: dict[str, str], prep_terms: dict[str, str]):
    oid = row["original_id"]
    if oid in {"", "-"}:
        return (("DECL", row["declaration"]), ("DECL", row["declaration"]), None)
    for f in (zt_info, qitnpea1_info, pair181_info):
        got = f(oid)
        if got is not None:
            return got
    if oid.startswith("OXLZLEZ 6346351218 "):
        got = ox_info(row, prep_terms)
        if got is not None:
            return got
    # Round-1 registry edges (same numeric id across LP/T11/Kc) are not symmetry
    # classes; keep declarations unique here to avoid re-listing them as LOW noise.
    return (("DECL", row["declaration"]), ("DECL", row["declaration"]), None)


# ---------------------------------------------------------------- build


def build(repo: Path):
    rows = retriage.build(repo)
    prep_terms = load_prep_terms(repo)
    classes: dict[tuple, list[dict[str, str]]] = defaultdict(list)
    body_groups: dict[tuple, list[tuple[dict[str, str], dict[int, tuple[float, float]] | None, str]]] = defaultdict(list)
    meta: dict[str, tuple[tuple, tuple, dict[int, tuple[str, str]] | None]] = {}

    for row in rows:
        class_key, body_key, bounds = info_for_row(row, prep_terms)
        meta[row["declaration"]] = (class_key, body_key, bounds)
        classes[class_key].append(row)
        ibounds = intervals_from_bounds(bounds) if bounds else None
        body_groups[body_key].append((row, ibounds, domain_sig(bounds) if bounds else "-"))

    out_rows: list[dict[str, str]] = []

    def add_class(kind: str, class_key: tuple, members: list[dict[str, str]], confidence: str,
                  evidence: str, next_action: str, domain_signature: str = "-") -> None:
        rep = members[0] if kind == "strict_subsumption" else sorted(
            members, key=lambda r: (r["current_status"] != "open", r["declaration"]))[0]
        out_rows.append({
            "kind": kind,
            "class_id": repr(class_key),
            "family": rep["family"],
            "confidence": confidence,
            "representative": rep["declaration"],
            "members": ",".join(sorted(r["declaration"] for r in members)),
            "member_statuses": ",".join(sorted(f"{r['declaration']}:{r['current_status']}" for r in members)),
            "domain_signature": domain_signature,
            "evidence": evidence,
            "next_action": next_action,
        })

    # Symmetry classes (non-singleton only).
    for class_key, members in sorted(classes.items(), key=lambda kv: repr(kv[0])):
        if len(members) < 2:
            continue
        if class_key[0] == "181212899":
            bounds = meta[members[0]["declaration"]][2]
            add_class(
                "symmetry_explicit_reverse",
                class_key,
                members,
                "HIGH",
                f"{INEQ_REL}:3275-3339 dart_template/dart_template_reverse + mk_iqd rev; "
                f"{INEQ_REL}:3312-3339 template_181212899 yy swap",
                "one certificate + explicit rev bridge (swap y2/y3 and y5/y6); do not recompute both",
                sorted_domain_sig(bounds) if bounds else "-",
            )
        elif class_key[0] == "ZTGIJCF4":
            bounds = meta[members[0]["declaration"]][2]
            add_class(
                "symmetry_template_parameter_candidate",
                class_key,
                members,
                "MEDIUM",
                f"{INEQ_REL}:459-499 template_F4/mk_ineq_F4 (only w,m and y3..y6 intervals instantiated); "
                f"{MERGE_REL}:2277-2303 ztg4 list",
                "co-schedule by (w,m); before claiming equivalence prove edge-permutation invariance of "
                "gamma4fgcy/dih_y/rad2_x for the permuted positions",
                sorted_domain_sig(bounds) if bounds else "-",
            )
        else:
            add_class(
                "symmetry_candidate",
                class_key,
                members,
                "LOW",
                "same computed class key; statement-level invariance not verified",
                "manual bridge probe required",
            )

    # Strict subsumption: same body_key, same coordinate order, strict interval containment.
    strict_count = 0
    for body_key, items in sorted(body_groups.items(), key=lambda kv: repr(kv[0])):
        if len(items) < 2:
            continue
        for i in range(len(items)):
            for j in range(len(items)):
                if i == j:
                    continue
                small, small_b, _ = items[i]
                large, large_b, _ = items[j]
                if small_b is None or large_b is None:
                    continue
                if subset_strict(small_b, large_b):
                    strict_count += 1
                    digest = hashlib.sha1(repr(body_key).encode("utf-8")).hexdigest()[:12]
                    add_class(
                        "strict_subsumption",
                        ("SUBSUME", digest, large["declaration"], small["declaration"]),
                        [large, small],
                        "HIGH" if body_key[0] == "OXLZLEZ" else "MEDIUM",
                        "same body_key + same-coordinate strict interval containment",
                        "prove the larger domain once, then instantiate the smaller; no new certificate",
                        f"small {items[i][2]} <= large {items[j][2]}",
                    )
    return out_rows, {
        "rows": len(rows),
        "classes_total": len(classes),
        "classes_nonsingleton": sum(1 for m in classes.values() if len(m) > 1),
        "strict_subsumption_candidates": strict_count,
        "class_kind_counts": Counter(r["kind"] for r in out_rows),
    }


def render(rows: list[dict[str, str]]) -> str:
    lines = ["\t".join(FIELDS)]
    for row in rows:
        vals = [clean(row[f]) for f in FIELDS]
        for v in vals:
            if "\t" in v or "\n" in v:
                raise SystemExit(f"ERROR: TSV field contains tab/newline: {v!r}")
        lines.append("\t".join(vals))
    return "\n".join(lines) + "\n"


def write_atomic(path: Path, text: str) -> None:
    import os

    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=path.name + ".", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve()
    default_repo = here.parent.parent if here.parent.name == "scripts" else Path.cwd()
    ap.add_argument("--repo", type=Path, default=default_repo)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)

    repo = args.repo.resolve()
    out_path = args.out or (repo / OUT_REL)
    rows, stats = build(repo)
    text = render(rows)
    print("== nli_obligation_symmetry ==")
    print(f"scope_rows={stats['rows']} classes_total={stats['classes_total']} "
          f"non_singleton_classes={stats['classes_nonsingleton']} "
          f"strict_subsumption_candidates={stats['strict_subsumption_candidates']}")
    for kind, n in sorted(stats["class_kind_counts"].items()):
        print(f"  {kind:38s} {n}")
    if args.check:
        if not out_path.is_file() or out_path.read_text(encoding="utf-8") != text:
            print(f"FAIL: stale {out_path}", file=sys.stderr)
            return 1
        print(f"PASS (--check: {out_path} unchanged)")
        return 0
    write_atomic(out_path, text)
    print(f"WROTE {out_path} ({len(rows)} rows + header)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
