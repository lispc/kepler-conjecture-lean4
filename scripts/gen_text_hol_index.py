#!/usr/bin/env python3
"""Generate docs/text-hol-index.tsv and docs/text-hol-index.md.

Maps all Kepler.Text.* modules in Kepler.TextCapstone to their HOL Light
Flyspeck chapter and .hl files, along with line counts, declaration counts,
and exact transitive downstream NLI/LP blast-radius tiers (T0/T1/T2/T3).
"""

import collections
import datetime
import os
import re
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_ROOT = os.path.join(REPO, "lean")
OLEAN_432 = os.path.join(LEAN_ROOT, ".lake/build/lib/lean")
REF_DIR = os.path.join(REPO, "reference/flyspeck/text_formalization")
OUT_TSV = os.path.join(REPO, "docs/text-hol-index.tsv")
OUT_MD = os.path.join(REPO, "docs/text-hol-index.md")

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.M,
)
HL_FILE_RE = re.compile(r"(?:[a-z_]+/)?[A-Za-z0-9_]{3,}\.hl\b")
SUFFIX_RE = re.compile(r"(?:_p\d+|_\d+|'\d*)$")


def get_head_sha():
    try:
        return subprocess.check_output(
            ["git", "-C", REPO, "rev-parse", "--short=9", "HEAD"], text=True
        ).strip()
    except Exception:
        return "unknown"


def index_hol():
    hl_by_base = {}
    hl_by_rel = {}
    thm_to_hl = {}
    if not os.path.isdir(REF_DIR):
        return hl_by_base, hl_by_rel, thm_to_hl
    for root, _, fns in os.walk(REF_DIR):
        for fn in sorted(fns):
            if not fn.endswith(".hl"):
                continue
            p = os.path.join(root, fn)
            rel = os.path.relpath(p, REF_DIR)
            chap = rel.split(os.sep)[0] if os.sep in rel else "general"
            hl_by_rel[rel] = (chap, rel)
            hl_by_base[fn] = (chap, rel)
            with open(p, "r", encoding="utf-8", errors="replace") as f:
                txt = f.read()
            for m in re.finditer(
                r"\blet\s+([A-Za-z][A-Za-z0-9_]{3,})\s*=\s*(?:prove|prove_by_refinement|new_definition)",
                txt,
            ):
                name = m.group(1)
                if name not in thm_to_hl:
                    thm_to_hl[name] = (chap, rel)
    return hl_by_base, hl_by_rel, thm_to_hl


def parse_lean_graph():
    mod_to_file = {}
    imports = {}
    line_counts = {}
    for root, _, fns in os.walk(os.path.join(LEAN_ROOT, "Kepler")):
        for fn in fns:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(root, fn)
            rel = os.path.relpath(p, LEAN_ROOT)[:-5]
            mod = rel.replace(os.sep, ".")
            mod_to_file[mod] = p
            imps = []
            nl = 0
            in_header = True
            block_depth = 0
            with open(p, "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    nl += 1
                    if in_header:
                        s = line.strip()
                        if block_depth > 0:
                            block_depth += s.count("/-") - s.count("-/")
                            continue
                        if s.startswith("/-"):
                            block_depth += s.count("/-") - s.count("-/")
                            continue
                        if not s or s.startswith("--"):
                            continue
                        if s.startswith("import "):
                            m = IMPORT_RE.match(line)
                            if m and m.group(1).startswith("Kepler."):
                                imps.append(m.group(1))
                        else:
                            in_header = False
            imports[mod] = imps
            line_counts[mod] = nl
    return mod_to_file, imports, line_counts


def closure(roots, mod_to_file, imports):
    vis = set()
    q = list(roots)
    while q:
        u = q.pop()
        if u in vis or u not in mod_to_file:
            continue
        vis.add(u)
        for v in imports.get(u, []):
            if v not in vis:
                q.append(v)
    return vis


def compute_blast(text_cone, final_cone, imports):
    rev_all = collections.defaultdict(list)
    for u in final_cone:
        for v in imports.get(u, []):
            if v in final_cone:
                rev_all[v].append(u)

    # Top-level modules strictly above TextCapstone (Assembly/Nli/Final/GeoCore bridges)
    top_above_tc = set()
    q = ["Kepler.TextCapstone"]
    while q:
        u = q.pop()
        for v in rev_all.get(u, []):
            if v not in top_above_tc:
                top_above_tc.add(v)
                q.append(v)

    heavy_set = (final_cone - text_cone) - top_above_tc
    heavy_nodes = sorted(heavy_set)
    h_idx = {m: i for i, m in enumerate(heavy_nodes)}
    tc_nodes = sorted(text_cone)
    t_idx = {m: i for i, m in enumerate(tc_nodes)}

    # Kahn topological order on reverse edges (leaves of final_cone first)
    indeg = {u: 0 for u in final_cone}
    for u in final_cone:
        for v in imports.get(u, []):
            if v in final_cone:
                indeg[v] += 1
    q = collections.deque([u for u, d in indeg.items() if d == 0])
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in imports.get(u, []):
            if v in final_cone:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)

    h_bits = {u: (1 << h_idx[u] if u in h_idx else 0) for u in final_cone}
    t_bits = {u: (1 << t_idx[u] if u in t_idx else 0) for u in final_cone}
    for u in order:
        hb = h_bits[u]
        tb = t_bits[u]
        for v in imports.get(u, []):
            if v in final_cone:
                h_bits[v] |= hb
                t_bits[v] |= tb

    blast = {}
    for m in text_cone:
        blast[m] = (h_bits[m].bit_count(), max(0, t_bits[m].bit_count() - 1))
    return blast, top_above_tc


def classify_module(mod, path, hl_by_base, hl_by_rel, thm_to_hl):
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        text = f.read()
    lines = text.splitlines()
    head = "\n".join(lines[:60])

    # 1. Explicit .hl mentions in header first, then full file
    hl_hits = []
    seen = set()
    for scope in (head, text):
        for raw in HL_FILE_RE.findall(scope):
            cand = None
            if raw in hl_by_rel:
                cand = hl_by_rel[raw]
            elif os.path.basename(raw) in hl_by_base:
                cand = hl_by_base[os.path.basename(raw)]
            elif raw.endswith(".hl"):
                base = os.path.basename(raw)
                # Try uppercase match
                for k, v in hl_by_base.items():
                    if k.lower() == base.lower():
                        cand = v
                        break
            if cand and cand[1] not in seen:
                seen.add(cand[1])
                hl_hits.append(cand)
        if hl_hits:
            break

    # 2. Extract declarations & match against HOL theorem database
    decls = DECL_RE.findall(text)
    thm_hl_votes = collections.Counter()
    for d in decls:
        for cand_name in (d, SUFFIX_RE.sub("", d)):
            if cand_name in thm_to_hl:
                thm_hl_votes[thm_to_hl[cand_name]] += 1
                break

    if not hl_hits and thm_hl_votes:
        for (chap, rel), _ in thm_hl_votes.most_common(3):
            if rel not in seen:
                seen.add(rel)
                hl_hits.append((chap, rel))

    # 3. Determine HOL chapter
    short = mod[len("Kepler.Text."):]
    chap = None
    if short.startswith(("Hypermap", "Planarity")):
        chap = "hypermap"
    elif short.startswith(("Fan", "TopologyFan", "ContraFan", "VectorAngle", "Azim")):
        chap = "fan"
    elif short.startswith(("Packing", "SphereKit", "ConicCap", "ClosedSyKit", "PolyAuto", "Polytope", "AffGtCut")):
        chap = "packing"
    elif short.startswith(("LocalAuto", "LocalFan", "LocalConcl", "Conforming", "Lkgrqui", "Jcajydu", "CircularSol", "Xwitccn")):
        chap = "local"
    elif short.startswith(("Tame", "Reduction", "Chain", "MoreLemma", "ListKit")):
        chap = "tame"
    elif short.startswith(("Euler", "Gamma4", "IneqClosure", "Taum", "Vol", "Trig")):
        chap = "trigonometry/volume/ineq"
    elif hl_hits:
        chap = hl_hits[0][0]
    else:
        chap = "general/misc"

    # Prefer explicit HOL chapter if consistent with hits and fallback was generic
    if chap == "general/misc" and hl_hits:
        chap = hl_hits[0][0]

    hl_list = [rel for _, rel in hl_hits[:4]]
    # Pick representative theorem names (prefer uppercase Flyspeck IDs or last 3 public theorems)
    flyspeck_ids = [d for d in decls if re.search(r"[A-Z]{6,}", d)]
    sample = (flyspeck_ids[:3] if flyspeck_ids else decls[:3])
    return chap, hl_list, len(decls), sample


def tier_of(nh):
    if nh == 0:
        return "T0"
    if nh <= 50:
        return "T1"
    if nh <= 500:
        return "T2"
    return "T3"


def main():
    sha = get_head_sha()
    today = datetime.date.today().isoformat()
    hl_by_base, hl_by_rel, thm_to_hl = index_hol()
    mod_to_file, imports, line_counts = parse_lean_graph()
    text_cone = closure(["Kepler.TextCapstone"], mod_to_file, imports)
    final_cone = closure(["Kepler.Final"], mod_to_file, imports)
    blast, top_above_tc = compute_blast(text_cone, final_cone, imports)

    text_mods = sorted(m for m in text_cone if m.startswith("Kepler.Text."))
    rows = []
    for m in text_mods:
        p = mod_to_file[m]
        rel_path = os.path.relpath(p, REPO)
        nl = line_counts[m]
        nh, ntc = blast[m]
        tier = tier_of(nh)
        olean_p = os.path.join(OLEAN_432, m.replace(".", os.sep) + ".olean")
        o432 = "ok" if os.path.exists(olean_p) else "missing"
        chap, hl_list, n_decls, sample = classify_module(
            m, p, hl_by_base, hl_by_rel, thm_to_hl
        )
        rows.append(
            {
                "module": m,
                "path": rel_path,
                "chapter": chap,
                "hol_files": ",".join(hl_list) if hl_list else "-",
                "lines": nl,
                "decls": n_decls,
                "tier": tier,
                "heavy_nli_blast": nh,
                "text_dep": ntc,
                "olean_432": o432,
                "sample_decls": ",".join(sample) if sample else "-",
            }
        )

    # Write TSV
    with open(OUT_TSV, "w", encoding="utf-8") as f:
        cols = [
            "module",
            "path",
            "chapter",
            "hol_files",
            "lines",
            "decls",
            "tier",
            "heavy_nli_blast",
            "text_dep",
            "olean_432",
            "sample_decls",
        ]
        f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join(str(r[c]) for c in cols) + "\n")

    # Summary stats
    by_tier = collections.Counter()
    lines_by_tier = collections.Counter()
    by_chap = collections.defaultdict(list)
    for r in rows:
        by_tier[r["tier"]] += 1
        lines_by_tier[r["tier"]] += r["lines"]
        by_chap[r["chapter"]].append(r)

    total_lines = sum(r["lines"] for r in rows)
    total_decls = sum(r["decls"] for r in rows)
    big_rows = sorted([r for r in rows if r["lines"] >= 4000], key=lambda x: -x["lines"])
    hol_mapped_cnt = sum(1 for r in rows if r["hol_files"] != "-")

    # Write Markdown
    md = []
    md.append("# Kepler.Text ↔ HOL Light Flyspeck 双向索引与重构地图\n")
    md.append(
        f"> **GENERATED** — 由 `python3 scripts/gen_text_hol_index.py` 生成"
        f"（实测 `{sha}`，{today}）。机读全表见 [`text-hol-index.tsv`](text-hol-index.tsv)。\n"
    )
    md.append(
        f"覆盖 `Kepler.TextCapstone` 闭包内全部 **{len(rows)}** 个 `Kepler.Text.*` 模块"
        f"（共 **{total_lines:,}** 行、**{total_decls:,}** 条声明；其中 **{hol_mapped_cnt}** 个模块已自动关联到具体 HOL `.hl` 文件；"
        f"完整 `TextCapstone` 闭包为 {len(text_cone)} 模块，其余 {len(text_cone)-len(rows)} 个在 `Graphs`/`Interval`/`Geom`/`Assembly`/`Statement`/`Nli`）。\n"
    )

    md.append("## 1. 重构爆炸半径分层（防误炸 NLI/LP 已编 `.olean`）\n")
    md.append(
        "纯 Text 锥全量串行重编仅约 `0.92 h`（平均 `5.2 s`/模块），真正昂贵的是下游重型 NLI/LP 证书分片。"
        "下表统计剔除顶层 "
        f"{len(top_above_tc)} 个 `Assembly`/`Nli`/`Final`/`GeoCore` 壳后，每个模块对重型 NLI/LP 分片的精确传递影响面：\n"
    )
    md.append("| 层级 | 含义（下游受影响重型 NLI/LP 模块数） | 模块数 | 行数 | 重构策略 |")
    md.append("|---|---|---:|---:|---|")
    tier_desc = {
        "T0": ("**0**（仅 Text 内部 + 顶层壳）", "安全可随时改目录/拆文件（~10–15 min 局部重编，0 NLI shard 受损）"),
        "T1": ("**1–50**（仅少量轻型 NLI/LP 胶水）", "低风险可择机整理（~15–30 min）"),
        "T2": ("**51–500**（中等 NLI 依赖）", "暂缓，需要时单独评估"),
        "T3": ("**501–5,923**（7 个胖入口及其上游）", "**4.32 池冻结不动**；等升级工具链或先做 `Defs` 解耦后一次性重命名/拆分"),
    }
    for t in ("T0", "T1", "T2", "T3"):
        d, pol = tier_desc[t]
        md.append(f"| **{t}** | {d} | {by_tier[t]} | {lines_by_tier[t]:,} | {pol} |")
    md.append("")

    md.append("## 2. 新增代码目录铁律（2026-12-10 起生效，防继续变乱）\n")
    md.append("1. **禁止将新的 NLI / LP 模块放入 `lean/Kepler/Text/`**：新 NLI 模块一律放 `lean/Kepler/Nli/`，新 LP 模块放 `lean/Kepler/LP/`（或既有 `Kepler/Text/LP/` 隔离区，不向 `Kepler/Text/` 根目录平铺）。")
    md.append("2. **禁止在 `lean/Kepler/Text/` 根目录继续新增 `*Auto<N>.lean`、`Part<N>.lean` 或编号平铺文件**：新增 Text 模块必须放进按主题/HOL 章节划分的子目录（`Tame/`、`Local/`、`Packing/`、`Fan/`、`Hypermap/`、`Trig/` 等）。")
    md.append("3. **新单文件控制在 ≤1,500–2,000 行**：避免新增万行巨石；文件头第一段注明对应的 HOL Light `text_formalization/<chapter>/<FILE>.hl` 与核心定理。\n")

    md.append("## 3. 按 HOL Light 章节汇总\n")
    md.append("| 章节 | 模块数 | 总行数 | T0 | T1 | T2 | T3 | 关联到具体 `.hl` 的模块数 |")
    md.append("|---|---:|---:|---:|---:|---:|---:|---:|")
    chap_order = [
        "hypermap",
        "fan",
        "trigonometry/volume/ineq",
        "packing",
        "local",
        "tame",
        "general/misc",
    ]
    extra_chaps = sorted(c for c in by_chap if c not in chap_order)
    for c in chap_order + extra_chaps:
        lst = by_chap.get(c, [])
        if not lst:
            continue
        ct = collections.Counter(r["tier"] for r in lst)
        hm = sum(1 for r in lst if r["hol_files"] != "-")
        md.append(
            f"| `{c}` | {len(lst)} | {sum(r['lines'] for r in lst):,} | "
            f"{ct['T0']} | {ct['T1']} | {ct['T2']} | {ct['T3']} | {hm} |"
        )
    md.append("")

    md.append("## 4. 超大文件清单（≥4,000 行，共 " + str(len(big_rows)) + " 个）\n")
    md.append("| 行数 | 层级 | NLI 影响面 | 4.32 `.olean` | Lean 模块 | 对应 HOL `.hl` |")
    md.append("|---:|:---:|---:|:---:|---|---|")
    for r in big_rows:
        md.append(
            f"| {r['lines']:,} | **{r['tier']}** | {r['heavy_nli_blast']:,} | "
            f"`{r['olean_432']}` | `{r['module']}` | `{r['hol_files']}` |"
        )
    md.append("")

    md.append("## 5. 重点无语义编号模块（`*Auto*` / `LocalConcl` / `TameLp`）↔ HOL 对照速查\n")
    md.append("（完整 798 行含 `Reduction*` / `TameSpine/*` / `LocalFan*` 见 [`text-hol-index.tsv`](text-hol-index.tsv)）\n")
    auto_rows = [
        r
        for r in rows
        if re.search(
            r"\.(LocalAuto|PackingAuto|ConformingAuto|PlanarityAuto|PolyAuto|LocalConcl|TameLp|Hypermap|MoreLemma)",
            r["module"],
        )
    ]
    md.append("| Lean 模块 | 章节 | 行数 | 层级 | NLI 影响面 | 对应 HOL `.hl` | 代表声明 |")
    md.append("|---|---|---:|:---:|---:|---|---|")
    for r in sorted(auto_rows, key=lambda x: (x["chapter"], x["module"])):
        md.append(
            f"| `{r['module']}` | `{r['chapter']}` | {r['lines']:,} | {r['tier']} | "
            f"{r['heavy_nli_blast']:,} | `{r['hol_files']}` | `{r['sample_decls']}` |"
        )
    md.append("")

    with open(OUT_MD, "w", encoding="utf-8") as f:
        f.write("\n".join(md))

    print(
        f"Wrote {OUT_TSV} ({len(rows)} rows) and {OUT_MD} "
        f"(T0={by_tier['T0']}, T1={by_tier['T1']}, T2={by_tier['T2']}, T3={by_tier['T3']}, "
        f"HOL-mapped={hol_mapped_cnt}/{len(rows)})"
    )


if __name__ == "__main__":
    main()
