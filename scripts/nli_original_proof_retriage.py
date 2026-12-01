#!/usr/bin/env python3
"""nli_original_proof_retriage.py — 454 条 NLI 债务 ↔ Flyspeck 原版证明方法对照。

只读项目源与 `reference/flyspeck`；唯一写入是 `--out` 指定的 TSV（默认新增
`docs/nli-original-proof-retriage-2026-12-01.tsv`）。不运行 Lean/Lake，不修改既有文件。

口径（2026-12-01）：用户点名的 454 open 债务按原范围全覆盖：当前仍含 `sorry`
的 in-scope 声明标 `open`；已在工作树真证的 in-scope 声明（`nliRestFHBVYXZa`，以及
若存在的三条 T11→LP 同 id 桥 `nliLp_{4821120729,8631418063,8346775862}`）标
`closed_in_scope`。本脚本不断言验收锥；实时 SORRIED 仍以 `docs/priority-queue.md`
文件头为准。
"""
from __future__ import annotations

import argparse
import csv
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

import nli_debt_atlas as atlas

INEQ_RELS = [
    "reference/flyspeck/text_formalization/nonlinear/ineq.hl",
    "reference/flyspeck/text_formalization/nonlinear/main_estimate_ineq.hl",
    "reference/flyspeck/text_formalization/nonlinear/ineqdata3q1h.hl",
]
PREP_REL = "reference/flyspeck/text_formalization/nonlinear/prep.hl"
KCBLRQC_REL = "reference/flyspeck/text_formalization/tame/ssreflect/KCBLRQC.vhl"
MK_ALL_REL = "reference/flyspeck/text_formalization/nonlinear/mk_all_ineq.hl"
SHARP_REL = "reference/flyspeck/azure/flyspeck-nat/sharp_theorems.hl"
OUT_REL = "docs/nli-original-proof-retriage-2026-12-01.tsv"

IDV_RE = re.compile(r'idv\s*=\s*"([^"]+)"')
TAGS_START_RE = re.compile(r"tags\s*=\s*\[")
DOC_RE = re.compile(r'doc\s*=\s*"(.*?)"', re.S)
FLYPAPER_RE = re.compile(r"Flypaper\[(.*?)\]", re.S)
QUOTE_RE = re.compile(r'"([^"]+)"')


def extract_bracket(text: str, start: int) -> str:
    """Return the bracketed list beginning at text[start] == '[' with nesting honored."""
    depth = 0
    for i in range(start, len(text)):
        ch = text[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return text[start + 1:i]
    return text[start + 1:]


def extract_tags(segment: str) -> str:
    m = TAGS_START_RE.search(segment)
    if not m:
        return ""
    return extract_bracket(segment, m.end() - 1)

FIELDS = [
    "declaration",
    "family",
    "current_status",
    "registry_id",
    "subdebt_seq",
    "file_line",
    "original_id",
    "original_source",
    "original_component",
    "original_proof_method",
    "lp_relation",
    "evidence",
    "retriage_route",
    "confidence",
    "note",
]

DECL_ALIAS = {
    # Project declaration drops the second K; HOL idv is PEMKWKU (ineq.hl:1170).
    "nliRestPEMKWU": "PEMKWKU",
}

# Generated LP records: add(iqd "id" ... ) in ineq.hl:3461-3546.  Value = (line, lpsymmetry).
IQD_LINE = {
    "2151506422": (3461, False),
    "6836427086": (3466, False),
    "3636849632": (3471, False),
    "5298513205": (3476, True),
    "7743522046": (3481, True),
    "8657368829": (3488, False),
    "6619134733": (3493, False),
    "1284543870": (3498, True),
    "4041673283": (3503, True),
    "3872614111": (3508, False),
    "3139693500": (3513, False),
    "4841020453": (3518, False),
    "9925287433": (3523, False),
    "7409690040": (3528, True),
    "4002562507": (3533, True),
    "5835568093": (3538, True),
    "1894886027": (3543, True),
}


def norm(s: str) -> str:
    return re.sub(r"[^A-Z0-9]", "", s.upper())


def clean_field(s: str) -> str:
    return " ".join(s.replace("\t", " ").split())


class Record:
    def __init__(self, idv: str, source: str, line: int, tags_raw: str, doc: str):
        self.idv = idv
        self.source = source
        self.line = line
        self.tags_raw = tags_raw
        self.doc = doc
        self.tags = split_tags(tags_raw)
        self.flypaper = flypaper_ids(tags_raw)

    @property
    def ref(self) -> str:
        return f"{self.source}:{self.line}"


def split_tags(tags_raw: str) -> list[str]:
    if not tags_raw:
        return []
    # Remove Flypaper[...] before splitting; it contains semicolons inside quotes.
    scrubbed = FLYPAPER_RE.sub("Flypaper", tags_raw)
    return [t.strip() for t in scrubbed.split(";") if t.strip()]


def flypaper_ids(tags_raw: str) -> list[str]:
    out: list[str] = []
    for m in FLYPAPER_RE.finditer(tags_raw or ""):
        out.extend(QUOTE_RE.findall(m.group(1)))
    return out


def has_tag(rec: Record | None, prefix: str) -> bool:
    if rec is None:
        return False
    return any(t == prefix or t.startswith(prefix + " ") for t in rec.tags)


def parse_records(repo: Path) -> tuple[dict[str, Record], dict[str, Record]]:
    originals: dict[str, list[Record]] = {}
    for rel in INEQ_RELS:
        path = repo / rel
        text = path.read_text(encoding="utf-8")
        matches = list(IDV_RE.finditer(text))
        for i, m in enumerate(matches):
            end = matches[i + 1].start() if i + 1 < len(matches) else min(len(text), m.start() + 9000)
            seg = text[m.start():end]
            doc_m = DOC_RE.search(seg)
            rec = Record(
                idv=m.group(1),
                source=rel,
                line=text.count("\n", 0, m.start()) + 1,
                tags_raw=extract_tags(seg),
                doc=doc_m.group(1) if doc_m else "",
            )
            originals.setdefault(rec.idv, []).append(rec)

    prep_text = (repo / PREP_REL).read_text(encoding="utf-8")
    prep_matches = list(IDV_RE.finditer(prep_text))
    prep: dict[str, Record] = {}
    for i, m in enumerate(prep_matches):
        end = prep_matches[i + 1].start() if i + 1 < len(prep_matches) else min(len(prep_text), m.start() + 5000)
        seg = prep_text[m.start():end]
        prep[m.group(1)] = Record(
            idv=m.group(1),
            source=PREP_REL,
            line=prep_text.count("\n", 0, m.start()) + 1,
            tags_raw=extract_tags(seg),
            doc="",
        )

    best: dict[str, Record] = {}
    for idv, recs in originals.items():
        # Prefer records with nonempty tags; ineq.hl/main_estimate/ineqdata are all original
        # registration sites.  Keep the first tagged record for stable file:line evidence.
        recs_sorted = sorted(recs, key=lambda r: (not bool(r.tags_raw), r.source, r.line))
        best[idv] = recs_sorted[0]
    return best, prep


def prep_variants(prep: dict[str, Record], original_id: str) -> list[Record]:
    exact = prep.get("prep-" + original_id)
    if exact is not None:
        return [exact]
    prefix = "prep-" + original_id + " split("
    return [rec for pid, rec in sorted(prep.items()) if pid.startswith(prefix)]


def synthetic_record_for_id(original_id: str) -> Record | None:
    """Records generated by OCaml loops/sprintf, hence invisible to literal idv parsing."""
    if original_id.startswith("OXLZLEZ 6346351218 "):
        return Record(original_id, "reference/flyspeck/text_formalization/nonlinear/merge_ineq.hl", 78, "", "")
    if original_id.startswith("7550003505 "):
        return Record(
            original_id,
            "reference/flyspeck/text_formalization/nonlinear/main_estimate_ineq.hl",
            949,
            "Main_estimate;Cfsqp;Xconvert",
            "make_hex_ear generated terminal hex/body cases",
        )
    if original_id.startswith("181212899 "):
        return Record(
            original_id,
            "reference/flyspeck/text_formalization/nonlinear/ineq.hl",
            3312,
            "Cfsqp;Xconvert;Lp",
            "template_181212899 generated dart-class versions",
        )
    if original_id in IQD_LINE:
        line, sym = IQD_LINE[original_id]
        tags = "Cfsqp;Xconvert;Lp" + (";Lpsymmetry" if sym else "")
        return Record(original_id, "reference/flyspeck/text_formalization/nonlinear/ineq.hl", line, tags, "iqd generated LP dart-class inequality")
    if original_id.startswith("QITNPEA1 "):
        return Record(
            original_id,
            "reference/flyspeck/text_formalization/nonlinear/ineq.hl",
            845,
            'Marchal;Cfsqp;Flypaper["OXLZLEZ"];Xconvert;Branching',
            "add_QITNPEA1 generated 4-cell inequality",
        )
    if original_id.startswith("ZTGIJCF4 "):
        return Record(
            original_id,
            "reference/flyspeck/text_formalization/nonlinear/ineq.hl",
            487,
            'Marchal;Cfsqp;Flypaper["OXLZLEZ"];Xconvert;Branching',
            "make_F4 generated 4-cell inequality",
        )
    return None


def scan_decls(repo: Path) -> list[tuple[str, str, int, bool]]:
    """(rel, name, line, has_sorry) for declarations in the two NLI Assembly files.

    has_sorry is broader than atlas' exact `:= sorry` stub test: it also catches
    `:= by sorry`.  Comments are stripped first, so comment mentions do not count.
    """
    out: list[tuple[str, str, int, bool]] = []
    for rel in (atlas.NLI_REL, atlas.KC_SPLIT_REL):
        text = (repo / rel).read_text(encoding="utf-8")
        clean = atlas.strip_comments(text)
        matches = list(atlas.DECL_RE.finditer(clean))
        for i, m in enumerate(matches):
            name = m.group("name")
            if not name:
                continue
            end = matches[i + 1].start() if i + 1 < len(matches) else len(clean)
            chunk = clean[m.start():end]
            out.append((rel, name, atlas.pos_to_line(atlas.line_starts(clean), m.start()), bool(re.search(r"\bsorry\b", chunk))))
    return out


def load_scope_rows(repo: Path) -> list[dict[str, str]]:
    """Requested 454-row scope, tolerant of closed-set drift in nli_debt_atlas.

    Selects the 496 split_map subdebts plus rest/Tsk/*Ids top-level declarations.
    Rows with a live `sorry` are open; the four known in-scope closures are kept as
    closed_in_scope so the requested 454-row coverage is preserved.
    """
    split_rows = atlas.parse_split_map(atlas.DEFAULT_SPLIT_MAP)
    split_by_name = {r.subdebt: r for r in split_rows}
    closed_in_scope = {
        "nliRestFHBVYXZa",
        "nliLp_4821120729",
        "nliLp_8631418063",
        "nliLp_8346775862",
    }
    rows: list[dict[str, str]] = []
    for rel, name, line, has_sorry in scan_decls(repo):
        fam = atlas.family_of(name)
        in_scope = name in split_by_name or fam in {"rest", "Tsk"} or name in atlas.IDS_ENGINE
        if not in_scope:
            continue
        if has_sorry:
            status = "open"
        elif name in closed_in_scope:
            status = "closed_in_scope"
        else:
            continue
        sr = split_by_name.get(name)
        rows.append(
            {
                "name": name,
                "family": fam,
                "status": status,
                "registry_id": sr.registry_id if sr else "-",
                "subdebt_seq": str(sr.seq) if sr else "-",
                "file_line": f"{rel}:{line}",
            }
        )
    return rows


def record_norms(idv: str) -> set[str]:
    n = norm(idv)
    out = {n}
    # Project rest names drop the GLFVCVK4 checksum infix in y4* declarations:
    # nliRestGLFVCVK4y4crit ↔ "GLFVCVK4 2477216213 y4crit".
    if n.startswith("GLFVCVK42477216213"):
        out.add("GLFVCVK4" + n.removeprefix("GLFVCVK42477216213"))
    return out


def match_named_record(decl: str, family: str, originals: dict[str, Record]) -> Record | None:
    if decl in DECL_ALIAS:
        return originals.get(DECL_ALIAS[decl])
    dn = norm(decl.removeprefix("nliRest").removeprefix("nliTsk"))
    if family == "Tsk":
        want = "TSKAJXY" + dn
        exact = [rec for idv, rec in originals.items() if norm(idv) == want]
        if exact:
            return exact[0]
        suffix = [rec for idv, rec in originals.items() if norm(idv).endswith(dn)]
        return min(suffix, key=lambda r: len(norm(r.idv)), default=None)

    exact = [rec for idv, rec in originals.items() if dn in record_norms(idv)]
    if exact:
        return min(exact, key=lambda r: (r.source, r.line))
    # QITNPEA1/ZTGIJCF4 declarations drop the trailing checksum; GLFVCVK4 must choose
    # the shortest extra suffix (the base 2477216213 record, not y4*/a* variants).
    cand = [rec for idv, rec in originals.items() if any(n.startswith(dn) for n in record_norms(idv))]
    cand = [rec for rec in cand if 0 < min(len(n) for n in record_norms(rec.idv) if n.startswith(dn)) - len(dn) <= 13]
    if cand:
        return min(cand, key=lambda r: (min(len(n) for n in record_norms(r.idv) if n.startswith(dn)) - len(dn), r.source, r.line))
    if decl.startswith("nliRestQITNPEA1_"):
        tail = decl.removeprefix("nliRestQITNPEA1_").replace("_", " ")
        return synthetic_record_for_id(f"QITNPEA1 {tail} 9063653052 A")
    if decl.startswith("nliRestZTGIJCF4_"):
        tail = decl.removeprefix("nliRestZTGIJCF4_").replace("_", " ")
        return synthetic_record_for_id(f"ZTGIJCF4 {tail} 1821661595")
    return None


def lp_relation(rec: Record | None) -> str:
    if rec is None:
        return "-"
    rel: list[str] = []
    if rec.idv == "6170936724":
        rel.append("lp_ineqs explicit id")
    for t in rec.tags:
        if t == "Lp":
            rel.append("Lp")
        elif t == "Tablelp":
            rel.append("Tablelp")
        elif t.startswith("Lp_aux"):
            rel.append(t)
        elif t == "Main_estimate":
            rel.append("Main_estimate")
    fp = set(rec.flypaper)
    if "KCBLRQC" in fp:
        rel.append("Flypaper[KCBLRQC]")
    return ",".join(rel) if rel else "-"


def component_for(family: str, decl: str, rec: Record | None) -> str:
    if family == "Ox":
        return "ox3q1h"
    if family == "T11":
        return "main_nonlinear_terminal_v11"
    if family == "LP":
        return "lp_ineqs"
    if family == "Kc":
        if decl.startswith("nliKcblrqcAzim"):
            return "kcblrqc_ineq_def/azim"
        if decl == "nliKcblrqcIneqDefIds":
            return "kcblrqcIneqDefIds registry"
        return "KCBLRQC.get_b_tame_ineq"
    if family == "Tsk":
        return "pack_nonlinear_non_ox3q1h/TSKAJXY"
    if family == "rest":
        if rec is not None and set(rec.flypaper) & {"UKBRPFE", "WAZLDCD", "BIEFJHU"}:
            return "pack_ineq_def_a"
        return "pack_nonlinear_non_ox3q1h"
    return "UNKNOWN"


def method_for(family: str, decl: str, rec: Record | None, preps: list[Record]) -> tuple[str, str]:
    """Return (original_proof_method, evidence)."""
    if decl in {"nliLpIneqsIds", "nliKcblrqcIneqDefIds"}:
        return (
            "INTERVAL_REGISTRY",
            "registry shadow; underlying ids are lp_ineqs/kcblrqc_ineq_def interval records",
        )
    if family == "Kc" and decl.startswith("nliKcblrqcR0_"):
        return (
            "LP_DATA_ARITH",
            f"{KCBLRQC_REL}:689-746 lp_data + get_b_tame_ineq; :754-809 KCBLRQC row assembly",
        )
    if family == "Kc" and decl.startswith("nliKcblrqcFalse_"):
        return (
            "LP_DATA_ARITH",
            f"{KCBLRQC_REL}:721-735 lp_data contradiction rows; :815-878 BDJYFFB arithmetic",
        )
    if family == "Kc" and decl == "nliKcblrqcTausum501":
        return (
            "LP_DATA_ARITH",
            f"{KCBLRQC_REL}:736-746 lp_data (5,0,1) tausum/tausum_tri; :754-809 KCBLRQC",
        )
    if rec is None:
        if preps:
            p0 = preps[0]
            branched = any(has_tag(p, "Branching") for p in preps) or " split(" in p0.idv
            return (
                "INTERVAL_BRANCH" if branched else "INTERVAL",
                f"prep={p0.ref}" + (f" (+{len(preps)-1} splits)" if len(preps) > 1 else "") + "; original idv generated, no literal Ineq record",
            )
        return ("UNKNOWN", "no Flyspeck ineq record matched")
    bits: list[str] = [rec.ref]
    if rec.tags_raw:
        bits.append("tags=[" + rec.tags_raw.replace("\n", " ") + "]")
    if preps:
        p0 = preps[0]
        bits.append(f"prep={p0.ref}" + (f" (+{len(preps)-1} splits)" if len(preps) > 1 else ""))
    if has_tag(rec, "Sharp"):
        return ("SHARP_EXACT_PLUS_INTERVAL", "; ".join(bits) + f"; exact={SHARP_REL}")
    if has_tag(rec, "Derived"):
        return ("DERIVED_MERGE", "; ".join(bits) + "; merge_ineq derivation")
    if preps:
        branched = any(has_tag(p, "Branching") for p in preps) or " split(" in preps[0].idv
        return ("INTERVAL_BRANCH" if branched else "INTERVAL", "; ".join(bits))
    return ("INTERVAL", "; ".join(bits) + "; no prep.hl variant found")


def route_for(family: str, decl: str, method: str, rec: Record | None) -> str:
    if decl == "nliRestFHBVYXZa":
        return "CLOSED_IN_SCOPE"
    if decl in {"nliLpIneqsIds", "nliKcblrqcIneqDefIds"}:
        return "REGISTRY_SHADOW"
    if method == "LP_DATA_ARITH":
        return "LP_MAIN_ESTIMATE_ARITH"
    if method == "SHARP_EXACT_PLUS_INTERVAL":
        return "SHARP_EXACT"
    if decl == "nliRestFHBVYXZv2a":
        return "DERIVED_REDUCTION_CANDIDATE"
    if family == "Kc" and decl.startswith("nliKcblrqcAzim"):
        return "GEOMETRY_PLUS_INTERVAL"
    return "KEEP_INTERVAL"


def note_for(family: str, decl: str, rec: Record | None, method: str) -> str:
    if decl == "nliRestFHBVYXZa":
        return "closed by 52002892 via fhb_a_of_v2a; retained to cover the requested 454-row scope"
    if decl in {"nliLpIneqsIds", "nliKcblrqcIneqDefIds"}:
        return "registry/AllCertified stub, not an independent mathematical proof object"
    if method == "LP_DATA_ARITH":
        return "no single machine-ineq id: original row is exact arithmetic over ineq_table + lp_main_estimate"
    if family == "LP":
        return "lp_ineqs means LP-consumed nonlinear bound; original proof is interval, not an LP certificate"
    if family == "T11" and rec is not None and has_tag(rec, "Tablelp"):
        return "also LP-consumed (Tablelp), but original proof object remains interval"
    if family == "Kc" and decl.startswith("nliKcblrqcAzim"):
        return "machine inequality is interval; Lean still needs the Contravening/azim geometry bridge"
    if family == "Ox":
        return "non-prep OXLZLEZ conjunction is generated by Merge_ineq.ox from ineqdata3q1h; per-subdebt proof object is the prep-OXLZLEZ interval case"
    return "-"


def build(repo: Path) -> list[dict[str, str]]:
    scope_rows = load_scope_rows(repo)
    originals, prep = parse_records(repo)
    out: list[dict[str, str]] = []

    def emit(decl: str, family: str, status: str, registry_id: str, seq: str, file_line: str,
             rec: Record | None, preps: list[Record]) -> None:
        method, evidence = method_for(family, decl, rec, preps)
        original_id = rec.idv if rec is not None else ("-" if registry_id in {"", "-"} else registry_id)
        original_source = rec.ref if rec is not None else (preps[0].ref if preps else "-")
        route = route_for(family, decl, method, rec)
        note = note_for(family, decl, rec, method)
        if status == "closed_in_scope":
            route = "CLOSED_IN_SCOPE"
            if decl != "nliRestFHBVYXZa":
                note = "closed in the current working tree via the same-id T11 bridge; uncommitted at generation time"
        row = {
            "declaration": decl,
            "family": family,
            "current_status": status,
            "registry_id": registry_id,
            "subdebt_seq": seq,
            "file_line": file_line,
            "original_id": original_id,
            "original_source": original_source,
            "original_component": component_for(family, decl, rec),
            "original_proof_method": method,
            "lp_relation": lp_relation(rec),
            "evidence": evidence,
            "retriage_route": route,
            "confidence": "HIGH" if rec is not None or preps or method in {"LP_DATA_ARITH", "INTERVAL_REGISTRY"} else "LOW",
            "note": note,
        }
        for k, v in row.items():
            row[k] = clean_field(v)
        out.append(row)

    for r in scope_rows:
        decl = r["name"]
        fam = r["family"]
        rid = r["registry_id"]
        status = r["status"]
        rec: Record | None = None
        preps: list[Record] = []
        if decl in {"nliLpIneqsIds", "nliKcblrqcIneqDefIds"}:
            rec = None
        elif fam in {"LP", "T11", "Ox"} or (fam == "Kc" and rid and rid[0].isdigit()):
            rec = originals.get(rid) or synthetic_record_for_id(rid)
            if rec is not None:
                preps = prep_variants(prep, rec.idv)
        elif fam in {"rest", "Tsk"}:
            rec = match_named_record(decl, fam, originals)
            if rec is not None:
                preps = prep_variants(prep, rec.idv)
        elif fam == "Kc":
            rec = None
        emit(decl, fam, status, rid, r["subdebt_seq"], r["file_line"], rec, preps)

    out.sort(key=lambda r: (atlas.FAMILY_ORDER.index(r["family"]) if r["family"] in atlas.FAMILY_ORDER else 99,
                            r["current_status"] != "open", r["declaration"]))
    return out


def render(rows: list[dict[str, str]]) -> str:
    lines = ["\t".join(FIELDS)]
    for row in rows:
        vals = [row[f] for f in FIELDS]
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


def summary(rows: list[dict[str, str]]) -> None:
    print(f"rows={len(rows)} open={sum(r['current_status'] == 'open' for r in rows)} "
          f"closed_in_scope={sum(r['current_status'] == 'closed_in_scope' for r in rows)}")
    print("family/status:")
    for (fam, status), n in sorted(Counter((r["family"], r["current_status"]) for r in rows).items(),
                                   key=lambda kv: (atlas.FAMILY_ORDER.index(kv[0][0]) if kv[0][0] in atlas.FAMILY_ORDER else 99, kv[0][1])):
        print(f"  {fam:5s} {status:15s} {n}")
    print("original_proof_method:")
    for method, n in sorted(Counter(r["original_proof_method"] for r in rows).items()):
        print(f"  {method:26s} {n}")
    print("retriage_route:")
    for route, n in sorted(Counter(r["retriage_route"] for r in rows).items()):
        print(f"  {route:28s} {n}")
    low = [r["declaration"] for r in rows if r["confidence"] != "HIGH"]
    print(f"low_confidence={len(low)}" + (":" + ",".join(low[:20]) if low else ""))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve()
    default_repo = here.parent.parent if here.parent.name == "scripts" else Path.cwd()
    ap.add_argument("--repo", type=Path, default=default_repo)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--check", action="store_true", help="generate and compare with --out; do not write")
    args = ap.parse_args(argv)

    repo = args.repo.resolve()
    out_path = args.out or (repo / OUT_REL)
    rows = build(repo)
    if len(rows) != 454:
        raise SystemExit(f"ERROR: retriage rows {len(rows)} != 454")
    open_n = sum(r["current_status"] == "open" for r in rows)
    closed_n = sum(r["current_status"] == "closed_in_scope" for r in rows)
    if open_n + closed_n != 454:
        raise SystemExit("ERROR: open + closed_in_scope != 454")
    text = render(rows)
    print("== nli_original_proof_retriage ==")
    summary(rows)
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
