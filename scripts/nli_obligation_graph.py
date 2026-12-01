#!/usr/bin/env python3
"""Build a machine-checkable NLI obligation reduction/reuse graph.

The graph separates three things that a raw declaration count conflates:

* an already closed proof that may discharge another declaration through a
  small statement bridge;
* two open declarations sharing a registry id, which should share one proof
  plan but are not automatically equivalent;
* an LP/machine inequality and a Kc geometry consumer, which additionally
  needs the geometry bridge.

Inputs are `docs/nli-debt-atlas.tsv` and the two Assembly NLI source files.
The script is read-only except for its two `--out-*` files.  It does not run
Lean, Lake, or any certificate generator.
"""
from __future__ import annotations

import argparse
import csv
import os
import re
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

ATLAS_REL = "docs/nli-debt-atlas.tsv"
NLI_REL = "lean/Kepler/Nli/Assembly/Nli.lean"
NODES_REL = "docs/nli-obligation-nodes.tsv"
EDGES_REL = "docs/nli-obligation-edges.tsv"

DECL_RE = re.compile(
    r"^theorem\s+(nli(?:(?:T11|Lp)_[A-Za-z0-9_]+|Rest[A-Za-z0-9_]+))\b", re.M
)
STUB_RE = re.compile(r":=\s*sorry\b")
FAMILY_ORDER = {"Ox": 0, "LP": 1, "T11": 2, "Kc": 3, "rest": 4, "Tsk": 5, "Pack": 6}

NODE_FIELDS = ["declaration", "family", "status", "file_line"]
EDGE_FIELDS = [
    "from_declaration",
    "to_declaration",
    "edge_type",
    "registry_id",
    "status",
    "evidence",
    "next_action",
]


def require_fields(path: Path, rows: list[dict[str, str]], fields: list[str]) -> None:
    if not rows:
        raise SystemExit(f"ERROR: {path} 为空")
    missing = [f for f in fields if f not in rows[0]]
    if missing:
        raise SystemExit(f"ERROR: {path} 缺列 {missing}")


def scan_nli(path: Path) -> dict[str, tuple[str, int]]:
    text = path.read_text(encoding="utf-8")
    matches = list(DECL_RE.finditer(text))
    out: dict[str, tuple[str, int]] = {}
    for i, match in enumerate(matches):
        name = match.group(1)
        end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        chunk = text[match.start():end]
        status = "open" if STUB_RE.search(chunk) else "closed"
        out[name] = (status, text.count("\n", 0, match.start()) + 1)
    return out


def registry_of(declaration: str) -> str:
    return declaration.split("_", 1)[1].replace("_", " ")


def build(repo: Path) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    atlas_path = repo / ATLAS_REL
    with atlas_path.open(encoding="utf-8", newline="") as f:
        atlas = list(csv.DictReader(f, delimiter="\t"))
    require_fields(atlas_path, atlas, ["declaration", "family", "registry_id", "file_line"])

    nli = scan_nli(repo / NLI_REL)
    nodes: dict[str, dict[str, str]] = {}
    for row in atlas:
        name = row["declaration"]
        nodes[name] = {
            "declaration": name,
            "family": row["family"],
            "status": "open",
            "file_line": row["file_line"],
        }

    def add_closed_node(name: str) -> None:
        if name in nodes:
            return
        if name not in nli:
            raise SystemExit(f"ERROR: 复用证据 {name} 不在 {NLI_REL}")
        status, line = nli[name]
        if status != "closed":
            raise SystemExit(f"ERROR: 复用证据 {name} 不是已闭声明")
        if name.startswith("nliT11_"):
            family = "T11"
        elif name.startswith("nliLp_"):
            family = "LP"
        elif name.startswith("nliRest"):
            family = "rest"
        else:
            raise SystemExit(f"ERROR: 无法为已闭证据 {name} 归族")
        nodes[name] = {
            "declaration": name,
            "family": family,
            "status": "closed",
            "file_line": f"{NLI_REL}:{line}",
        }

    edges: list[dict[str, str]] = []
    edge_keys: set[tuple[str, str, str]] = set()

    def add_edge(
        source: str,
        target: str,
        edge_type: str,
        registry_id: str,
        status: str,
        evidence: str,
        next_action: str,
    ) -> None:
        key = (source, target, edge_type)
        if key in edge_keys:
            raise SystemExit(f"ERROR: 重复边 {key}")
        if source not in nodes or target not in nodes:
            raise SystemExit(f"ERROR: 边端点缺节点 {source} -> {target}")
        edge_keys.add(key)
        edges.append(
            {
                "from_declaration": source,
                "to_declaration": target,
                "edge_type": edge_type,
                "registry_id": registry_id,
                "status": status,
                "evidence": evidence,
                "next_action": next_action,
            }
        )

    open_by_registry: dict[str, list[str]] = defaultdict(list)
    for row in atlas:
        rid = row["registry_id"]
        if rid not in ("", "-"):
            open_by_registry[rid].append(row["declaration"])

    # 1. Closed T11 proof -> still-open LP declaration with the same registry id.
    for name, (status, _line) in sorted(nli.items()):
        if status != "closed" or not name.startswith("nliT11_"):
            continue
        rid = registry_of(name)
        targets = [x for x in open_by_registry.get(rid, []) if x.startswith("nliLp_")]
        for target in targets:
            add_closed_node(name)
            add_edge(
                name,
                target,
                "existing_proof_candidate",
                rid,
                "bridge_required",
                f"closed T11 proof at {nodes[name]['file_line']}; open LP at "
                f"{nodes[target]['file_line']}; same registry id (statement bridge still required)",
                "small支形桥探针（参照 nliLp_6184614449）",
            )

    # 2. Open T11/Open LP pairs: one certificate plan, two statement bridges.
    for rid, names in sorted(open_by_registry.items()):
        t11 = sorted(x for x in names if x.startswith("nliT11_"))
        lp = sorted(x for x in names if x.startswith("nliLp_"))
        for source in t11:
            for target in lp:
                add_edge(
                    source,
                    target,
                    "shared_certificate_candidate",
                    rid,
                    "co_schedule",
                    "same registry id is open in both families; equivalence is not assumed",
                    "single certificate + two支形桥",
                )

    # 3. LP/machine inequality -> Kc geometry consumer.  Only numeric registry
    # ids are machine inequalities; row descriptions such as `r=0 row` are not.
    for row in atlas:
        if row["family"] != "Kc":
            continue
        rid = row["registry_id"]
        if not rid or not rid[0].isdigit():
            continue
        target = row["declaration"]
        lp_name = "nliLp_" + rid.replace(" ", "_")
        lp_status, lp_line = nli.get(lp_name, ("missing", 0))
        if lp_status == "missing":
            continue
        if lp_status == "closed":
            add_closed_node(lp_name)
            status = "proof_available_geometry_bridge_required"
            evidence = (
                f"Kc registry id at {nodes[target]['file_line']}; LP proof closed at "
                f"{nodes[lp_name]['file_line']}; geometry bridge remains"
            )
            action = "geometry bridge; do not recompute LP certificate"
        else:
            status = "co_schedule_geometry_and_lp"
            evidence = (
                f"Kc registry id at {nodes[target]['file_line']}; LP open at "
                f"{nodes[lp_name]['file_line']}; geometry bridge remains"
            )
            action = "one machine certificate + LP bridge + Kc geometry bridge"
        add_edge(
            lp_name,
            target,
            "shared_machine_inequality",
            rid,
            status,
            evidence,
            action,
        )

    # 4. Curated reduction edges whose evidence is a project log, not an id
    # collision.  Keep these few and explicit; do not infer implications.
    fhb_source = "nliRestFHBVYXZv2a"
    fhb_target = "nliRestFHBVYXZa"
    if fhb_source in nodes and fhb_target in nli:
        if fhb_target not in nodes:
            add_closed_node(fhb_target)
        target_status = nodes[fhb_target]["status"]
        add_edge(
            fhb_source,
            fhb_target,
            "implication_candidate",
            "-",
            "dependent_proof_landed" if target_status == "closed" else "in_flight",
            "sym23/sym26 invariance gives v2a => a; docs/priority-queue.md:424",
            "close v2a via fhb-hybrid-pilot-w1",
        )

    node_rows = sorted(
        nodes.values(),
        key=lambda r: (FAMILY_ORDER.get(r["family"], 99), r["status"], r["declaration"]),
    )
    edges.sort(key=lambda r: (r["edge_type"], r["from_declaration"], r["to_declaration"]))
    return node_rows, edges


def render(rows: list[dict[str, str]], fields: list[str]) -> str:
    lines = ["\t".join(fields)]
    for row in rows:
        values = [row[f] for f in fields]
        for value in values:
            if "\t" in value or "\n" in value:
                raise SystemExit(f"ERROR: TSV 字段含制表符/换行：{value!r}")
        lines.append("\t".join(values))
    return "\n".join(lines) + "\n"


def write_atomic(path: Path, text: str) -> None:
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


def summary(nodes: list[dict[str, str]], edges: list[dict[str, str]]) -> None:
    print(f"nodes={len(nodes)} (open={sum(n['status'] == 'open' for n in nodes)}, "
          f"closed={sum(n['status'] == 'closed' for n in nodes)})")
    print(f"edges={len(edges)}")
    for edge_type, count in sorted(Counter(e["edge_type"] for e in edges).items()):
        print(f"  {edge_type:30s} {count}")
    print("existing proof candidates:")
    candidates = [e for e in edges if e["edge_type"] == "existing_proof_candidate"]
    if not candidates:
        print("  (none)")
    for edge in candidates:
        print(f"  {edge['from_declaration']} -> {edge['to_declaration']}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve()
    default_repo = here.parent.parent if here.parent.name == "scripts" else Path.cwd()
    parser.add_argument("--repo", type=Path, default=default_repo)
    parser.add_argument("--out-nodes", type=Path, default=None)
    parser.add_argument("--out-edges", type=Path, default=None)
    parser.add_argument("--check", action="store_true", help="only compare generated content; do not write")
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args(argv)

    repo = args.repo.resolve()
    out_nodes = args.out_nodes or repo / NODES_REL
    out_edges = args.out_edges or repo / EDGES_REL
    try:
        nodes, edges = build(repo)
    except (OSError, KeyError, csv.Error) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    node_text = render(nodes, NODE_FIELDS)
    edge_text = render(edges, EDGE_FIELDS)
    print("== nli_obligation_graph ==")
    summary(nodes, edges)

    if args.check:
        stale = []
        for path, expected in ((out_nodes, node_text), (out_edges, edge_text)):
            if not path.is_file() or path.read_text(encoding="utf-8") != expected:
                stale.append(str(path))
        if stale:
            print("FAIL: generated graph is stale:", *stale, sep="\n  ", file=sys.stderr)
            return 1
        print("PASS (--check: 不写文件)")
        return 0

    write_atomic(out_nodes, node_text)
    write_atomic(out_edges, edge_text)
    print(f"WROTE {out_nodes} ({len(nodes)} nodes)")
    print(f"WROTE {out_edges} ({len(edges)} edges)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
