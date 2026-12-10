#!/usr/bin/env python3
"""Generate all 962 zero-Mathlib M3 Core batch modules (`B000Core.lean` .. `B961Core.lean`)
covering all 19,237 single-terminal tame archive graphs in canonical `tameArchiveLists` order.

Uses `codegen/lib/emit.py` with `forbid_heavy_imports=True`, `max_lines=2000`,
3-line provenance headers, `noncomputable def`, and per-record `decide +kernel`.
"""
from __future__ import annotations

import ast
import hashlib
import os
import sys
import time
from pathlib import Path

REPO = Path("/Users/zhangzhuo/repos/kepler-conjecture-lean4")
LANE = Path("/tmp/hlp-m3-fleet-w1")
sys.path.insert(0, str(REPO / "codegen" / "lib"))
sys.path.insert(0, str(REPO / "pipeline" / "lp"))
sys.path.insert(0, str(Path.home() / "c17_backup/lane_snapshots/lp-m05-pin-fleet-w1/gen"))
sys.path.insert(0, str(Path.home() / "c17_backup/lane_snapshots/hlp-m25-m3-build-w1/scripts"))
os.environ.setdefault("M05_HARD7", str(LANE / "work/hard_7.stub"))

import emit as E  # noqa: E402
import m05gen as M  # noqa: E402
import gen_m3  # noqa: E402

M3_FAMS = sorted(gen_m3.ROOT97 | {"ineq106", "ineq119", "ineq120"})
FAM_CODE = {nm: i for i, nm in enumerate(M3_FAMS)}
BATCH_SIZE = 20


def pack_m3_chunks(rows: list[tuple[int, int, int]], chunk_size: int = 16) -> tuple[int, list[tuple[int, int]]]:
    max_mult = max((m for _, _, m in rows), default=0)
    mw = max(1, max_mult.bit_length())
    mw = ((mw + 3) // 4) * 4
    chunks: list[tuple[int, int]] = []
    for start in range(0, len(rows), chunk_size):
        seg = rows[start:start + chunk_size]
        word = 0
        shift = 0
        for fcode, idx, mult in seg:
            assert 0 <= fcode < 128, fcode
            assert 0 <= idx < 256, idx
            assert 0 <= mult < (1 << mw), (mult, mw)
            word |= (fcode << shift)
            shift += 7
            word |= (idx << shift)
            shift += 8
            word |= (mult << shift)
            shift += mw
        chunks.append((len(seg), word))
    return mw, chunks


def fmt_faces(faces: list[list[int]]) -> str:
    return "[" + ", ".join("[" + ", ".join(map(str, f)) + "]" for f in faces) + "]"


def fmt_chunks(chunks: list[tuple[int, int]]) -> str:
    items = [f"({cnt}, 0x{w:x})" for cnt, w in chunks]
    out = ["["]
    for i in range(0, len(items), 4):
        sep = "," if i + 4 < len(items) else ""
        out.append("    " + ", ".join(items[i:i + 4]) + sep)
    out.append("  ]")
    return "\n".join(out)


def load_archive_index() -> tuple[list[list[list[int]]], dict[tuple[tuple[int, ...], ...], int]]:
    archive_lists: list[list[list[int]]] = []
    for name in ["Tri", "Quad", "Pent", "Hex"]:
        txt = (REPO / f"lean/Kepler/Graphs/ArchiveData/{name}.lean").read_text()
        lines = [l.strip().rstrip(",") for l in txt.splitlines() if l.strip().startswith("[[")]
        archive_lists.extend(ast.literal_eval(l) for l in lines)
    idx_map = {tuple(tuple(f) for f in g): i for i, g in enumerate(archive_lists)}
    assert len(archive_lists) == 19715 and len(idx_map) == 19715
    return archive_lists, idx_map


def emit_batch_core(batch_idx: int, recs: list[dict], out_path: Path) -> str:
    modname = f"Kepler.Text.LP.M3.Fleet.B{batch_idx:03d}Core"
    in_hash = hashlib.sha256(
        "|".join(f"{r['archive_idx']}:{r['hid']}_t0000:{r['p']}:{r['n_m3_rows']}" for r in recs).encode()
    ).hexdigest()
    header = E.make_header(
        "hlp-m3-fleet-w1/gen/gen_m3_fleet.py",
        in_hash,
        f"Zero-Mathlib M3 Core batch B{batch_idx:03d} ({len(recs)} records, archive_idx {recs[0]['archive_idx']}..{recs[-1]['archive_idx']})",
    )
    L = [header.rstrip()]
    L += [
        "import Kepler.Text.LP.M3.M3CheckCore",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Text.LP.M3.Core",
        "",
    ]
    for i, r in enumerate(recs):
        L += [
            f"/-- [{i}] archive#{r['archive_idx']} `{r['hid']}_t0000` ({r['dat']} #{r['gi']}, p={r['p']}, "
            f"{r['n_m3_rows']} rows, {r['nnz']} nnz). -/",
            f"noncomputable def rec{i} : M3Record where",
            f"  faces := {fmt_faces(r['faces'])}",
            f"  p := {r['p']}",
            f"  mw := {r['mw']}",
            f"  chunks := {fmt_chunks(r['chunks'])}",
            "",
            f"theorem ok{i} : checkM3Record rec{i} = true := by decide +kernel",
            "",
        ]
    names = ", ".join(f"rec{i}" for i in range(len(recs)))
    oks = ", ".join(f"ok{i}" for i in range(len(recs)))
    L += [
        f"noncomputable def batchRecs : List M3Record := [{names}]",
        "",
        "theorem batch_ok : checkM3Batch batchRecs = true := by",
        f"  simp only [checkM3Batch, batchRecs, List.all_cons, List.all_nil, Bool.and_true, {oks}]",
        "",
        "#print axioms batch_ok",
        "",
        f"end {modname}",
    ]
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=True
    )


def main() -> None:
    t0 = time.monotonic()
    archive_lists, archive_idx_map = load_archive_index()

    m3_tsv = Path.home() / "c17_backup/lane_snapshots/hlp-m25-assembly-s0-w1/out/m3_graphs.tsv"
    rows_m3 = [l.split("\t") for l in m3_tsv.read_text().splitlines()[1:]]
    assert len(rows_m3) == 19237, len(rows_m3)

    by_dat: dict[str, list[tuple[str, int, int]]] = {}
    for r in rows_m3:
        by_dat.setdefault(r[2], []).append((r[0], int(r[3]), int(r[6])))

    records: list[dict] = []
    seen_arch: set[int] = set()
    for dat in sorted(by_dat.keys()):
        entries = M.load_dat(dat)
        for hid, gi, nnz in by_dat[dat]:
            t = M.term_of(entries[gi], 0)
            assert not t["infeas"], (hid, dat, gi)
            faces = t["faces"]
            fkey = tuple(tuple(f) for f in faces)
            aidx = archive_idx_map[fkey]
            assert aidx not in seen_arch, f"Duplicate archive_idx {aidx}"
            seen_arch.add(aidx)

            m3_rows: list[tuple[int, int, int]] = []
            for sec in ("cons", "tgts", "bnds"):
                for nm, idxs, mults in t[sec]:
                    if nm in FAM_CODE:
                        fc = FAM_CODE[nm]
                        for k, m in zip(idxs, mults):
                            mi = int(m)
                            if mi > 0:
                                m3_rows.append((fc, int(k), mi))
                    else:
                        for _, m in zip(idxs, mults):
                            assert int(m) == 0, f"Non-M3 positive mult: {nm} in {hid}"
            mw, chunks = pack_m3_chunks(m3_rows, chunk_size=16)
            records.append(dict(
                archive_idx=aidx,
                hid=t["hid"],
                dat=dat,
                gi=gi,
                p=t["prec"],
                faces=faces,
                mw=mw,
                chunks=chunks,
                n_m3_rows=len(m3_rows),
                nnz=nnz,
            ))
        del entries

    assert len(records) == 19237
    records.sort(key=lambda r: r["archive_idx"])

    out_dir = LANE / "src/Kepler/Text/LP/M3/Fleet"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Emit non-M3 archive indices (478 graphs = 462 M2.5 + 16 mixed)
    non_m3 = [i for i in range(len(archive_lists)) if i not in seen_arch]
    assert len(non_m3) == 478, len(non_m3)
    (LANE / "work/non_m3_archive_indices.tsv").write_text(
        "archive_idx\n" + "\n".join(str(i) for i in non_m3) + "\n"
    )

    n_batches = (len(records) + BATCH_SIZE - 1) // BATCH_SIZE
    assert n_batches == 962, n_batches

    idx_lines = ["fleet_idx\tbatch_idx\trec_in_batch\tarchive_idx\thid\tdat\tgi\tp\tn_m3_rows\tnnz\tmw\n"]
    max_lines = 0
    total_bytes = 0
    rel_paths: list[str] = []

    for b in range(n_batches):
        seg = records[b * BATCH_SIZE : (b + 1) * BATCH_SIZE]
        out_path = out_dir / f"B{b:03d}Core.lean"
        emit_batch_core(b, seg, out_path)
        st = out_path.stat()
        total_bytes += st.st_size
        nlines = out_path.read_text().count("\n")
        if nlines > max_lines:
            max_lines = nlines
        rel_paths.append(f"Kepler/Text/LP/M3/Fleet/B{b:03d}Core.lean")
        for j, r in enumerate(seg):
            fi = b * BATCH_SIZE + j
            idx_lines.append(
                f"{fi}\t{b}\t{j}\t{r['archive_idx']}\t{r['hid']}\t{r['dat']}\t{r['gi']}\t"
                f"{r['p']}\t{r['n_m3_rows']}\t{r['nnz']}\t{r['mw']}\n"
            )

    (LANE / "work/m3_fleet_index.tsv").write_text("".join(idx_lines))
    n_manifest = E.write_manifest(LANE / "work/manifest_m3_core.sha256", rel_paths, LANE / "src")
    dt = time.monotonic() - t0
    print(
        f"Generated {n_batches} Core batches covering {len(records)} graphs in {dt:.1f}s "
        f"(max_lines={max_lines} <= 2000, total_src={total_bytes/(1024*1024):.1f} MB, "
        f"manifest_entries={n_manifest}, non_m3={len(non_m3)}).",
        flush=True,
    )


if __name__ == "__main__":
    main()
