#!/usr/bin/env python3
"""gen_u2.py — U2 per-graph `TreeOKX` assembly batch emitter (lane
lp-u2-treex-assembly-w1, 2026-12-08).

Inputs (all LANDED, read-only):
  * `lean/Kepler/Text/LP/W6Data/{Shard00,Shard01,Shard02,Hard00..Hard14}.lean`
    — the 19,715 landed certificate trees (hypermapString + rootCase);
  * `lean/scripts/m05/manifest.tsv` — the 42,889 M-05 bound records
    (id `<hid>_t<ti>`, hid, ti, nrows/ncols/...).

Outputs (--outdir):
  * `Kepler/LP/U2Asm/B####.lean` — batch modules, 64 graphs each, namespace
    `Kepler.LP.U2Asm.B####`; per graph: `u2faces_<hid>` (root face table),
    `u2tree_<hid>` (W6Data rootCase literal), `u2cnt_<hid>` (terminal count
    tie, rfl), `u2asm_<hid>` (assembly theorem with supply slots);
  * `manifest.tsv` — per batch: file/sha256/graphs; per graph: hid/K/splits/
    leaves/shard/index;
  * `SELFCHECK.txt` — generation-side cross-checks (all must PASS; emitter
    aborts otherwise).

SELFCHECK (generation-side trust basis, mirrors the WO-2 protocol):
  1. cert count == 19,715; hids bijective with the manifest hid set;
  2. per hid: W6Data tree terminal count (Python DFS, exact mirror of
     `LpCaseTree.dfsTerminals`/`countTerminals`) == manifest record count;
  3. per hid: the DFS ti set == the manifest ti set (ti = `t%04d`);
  4. tree literal grammar: only `.terminal`/`.split` with the landed shapes;
  5. per graph: the emitted slot family counts (leaves/splits) == the parsed
     tree counts.

Lean-side semantic alignment is NOT assumed here: the emitted slot
statements are `cgU2` path terms (any cgU2 definition satisfies the
theorems); the alignment to the .dat recipe is forced by the probe face
(`rfl` against generator-side leaf graphs, see gen_u2_demo.py).
"""
import argparse
import hashlib
import os
import re
import sys

REPO = "/Users/zhangzhuo/repos/kepler-conjecture-lean4"
SHARDS = ["Shard00", "Shard01", "Shard02"] + [f"Hard{i:02d}" for i in range(15)]
BATCH = 64

# ---------------------------------------------------------------- W6Data parse

TOK = re.compile(r"\s*(\.\w+|⟨|⟩|\[|\]|,|\"[^\"]*\"|\d+|false|true)")


def tokenize(s):
    toks, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            raise ValueError(f"tokenize fail at {s[i:i+40]!r}")
        toks.append(m.group(1))
        i = m.end()
    return toks


class P:
    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, want=None):
        tok = self.t[self.i]
        self.i += 1
        if want is not None and tok != want:
            raise ValueError(f"want {want!r} got {tok!r}")
        return tok

    def tree(self):
        """Parse `.terminal ⟨.pK, b, [], [], []⟩` / `.split ⟨.T, [..]⟩ [...]`."""
        kind = self.eat()
        if kind == ".terminal":
            self.eat("⟨")
            prec = self.eat()
            if not re.fullmatch(r"\.p[3-7]", prec):
                raise ValueError(f"bad precision {prec}")
            self.eat(",")
            infeas = self.eat()
            if infeas not in ("false", "true"):
                raise ValueError(f"bad infeas {infeas}")
            for want in (",", "[", "]", ",", "[", "]", ",", "[", "]"):
                self.eat(want)
            self.eat("⟩")
            return ("term", prec, infeas == "true")
        if kind == ".split":
            self.eat("⟨")
            stype = self.eat()
            self.eat(",")
            self.eat("[")
            face = []
            while self.peek() != "]":
                face.append(int(self.eat()))
                if self.peek() == ",":
                    self.eat(",")
            self.eat("]")
            self.eat("⟩")
            self.eat("[")
            kids = []
            while self.peek() != "]":
                kids.append(self.tree())
                if self.peek() == ",":
                    self.eat(",")
            self.eat("]")
            return ("split", stype, face, kids)
        raise ValueError(f"bad tree kind {kind}")


def parse_shard(path):
    """→ [(hid, hypermapString, tree_ast, tree_literal_string, index)]"""
    out = []
    n = 0
    for line in open(path):
        line = line.rstrip("\n")
        if not line.strip().startswith("⟨\""):
            continue
        m = re.match(r"\s*⟨\"([^\"]+)\",\s*(.+?)⟩,?\s*$", line)
        if not m:
            raise ValueError(f"{path}:{n}: bad cert line")
        hstr, treestr = m.group(1), m.group(2)
        hid = hstr.split()[0]
        pp = P(tokenize(treestr))
        ast = pp.tree()
        if pp.peek() is not None:
            raise ValueError(f"{hid}: trailing tokens at {pp.peek()!r}")
        out.append((hid, hstr, ast, treestr, n))
        n += 1
    return out


def dfs_terminals(t):
    """Exact mirror of `LpCaseTree.dfsTerminals`/`goList` (append order,
    ti = preorder index). Returns list of ('term',...) payloads."""
    def go(tree, i):
        if tree[0] == "term":
            return [(i, tree)]
        acc = []
        j = i
        for k in tree[3]:
            got = go(k, j)
            acc.extend(got)
            j += len(got)
        return acc

    return [c for _, c in go(t, 0)]


def tree_lit(t):
    # parsed tokens already carry the leading dot (.quad / .p4)
    if t[0] == "term":
        return f".terminal ⟨{t[1]}, {'true' if t[2] else 'false'}, [], [], []⟩"
    kids = ", ".join(tree_lit(k) for k in t[3])
    face = ", ".join(str(x) for x in t[2])
    return f".split ⟨{t[1]}, [{face}]⟩ [{kids}]"


def stype_lean(s):
    return s  # shard sources already use the Lean constructor names


def node_lit(t):
    face = ", ".join(str(x) for x in t[2])
    return f"⟨{t[1]}, [{face}]⟩"


# ---------------------------------------------------------------- M-05 manifest

def parse_manifest(path):
    """→ {hid: set(ti)}; rows kept in file order for graph ordering."""
    rows = []
    with open(path) as fh:
        head = fh.readline().rstrip("\n").split("\t")
        col = {c: i for i, c in enumerate(head)}
        for line in fh:
            f = line.rstrip("\n").split("\t")
            if len(f) < len(head):
                continue
            ident = f[col["id"]]
            hid, ti = ident.rsplit("_t", 1)
            rows.append((hid, int(ti)))
    per = {}
    for hid, ti in rows:
        per.setdefault(hid, set()).add(ti)
    order = []
    for hid, _ in rows:
        if hid not in order:
            order.append(hid)
    return per, order


def parse_infeas(path):
    """Extract `lpInfeasIds00` string ids (189) from the landed LPIds.lean."""
    s = open(path).read()
    m = re.search(r"def lpInfeasIds00 : List String :=\s*\[(.*?)\]", s, re.S)
    assert m, "lpInfeasIds00 not found"
    ids = re.findall(r'"(\w+_t\d+)"', m.group(1))
    assert len(ids) == 189, f"infeas count {len(ids)} != 189"
    per = {}
    for ident in ids:
        hid, ti = ident.rsplit("_t", 1)
        per.setdefault(hid, set()).add(int(ti))
    return per, set(ids)


# ---------------------------------------------------------------- emission

class GraphCtx:
    """Accumulates path terms for leaves/splits in DFS preorder."""

    def __init__(self, hid):
        self.hid = hid
        self.g0 = f"u2faces_{hid}"
        self.splits = []   # (acc_body_at_node, node_lit, n_kids, graph_term)
        self.leaves = []   # (ti, graph_term, acc_body)

    def acc_at(self, path):
        body = f"MainSatX {self.g0} P"
        g = self.g0
        for node, idx in path:
            body = f"({body}) ∧ ((bc {node} {idx} P) ∧ (ModelSatX (cgU2 {node} {idx} {g}) P))"
            g = f"(cgU2 {node} {idx} {g})"
        return body, g

    def walk(self, t, path):
        if t[0] == "term":
            body, g = self.acc_at(path)
            self.leaves.append((len(self.leaves), g, body))
            return
        body, g = self.acc_at(path)
        self.splits.append((body, node_lit(t), len(t[3]), g))
        for k, kid in enumerate(t[3]):
            self.walk(kid, path + [(node_lit(t), k)])


# assign ti/j indices before plumbing (second pass)
def emit_graph_full(hid, ast, meta, faces_lit, shard, idx):
    terms = dfs_terminals(ast)
    K = len(terms)
    # preorder ti assignment on terminals; j assignment on splits
    counters = {"ti": 0, "j": 0}

    def annotate(t):
        if t[0] == "term":
            nt = ("term", t[1], t[2], counters["ti"])
            counters["ti"] += 1
            return nt
        j = counters["j"]
        counters["j"] += 1
        kids = [annotate(k) for k in t[3]]
        return ("split", t[1], t[2], kids, j)

    ann = annotate(ast)
    ctx = GraphCtx(hid)
    ctx.walk_ann(ann, [])
    assert len(ctx.leaves) == K
    assert len(ctx.splits) == counters["j"]

    L = []
    L.append(f"/-- Root face table of `{hid}` (`parse_record` of the .dat")
    L.append("hypermap string; `gen_farkas` reader convention). -/")
    L.append(f"def u2faces_{hid} : GraphData := {{ faces := {faces_lit} }}")
    L.append("")
    L.append(f"/-- Certificate tree of `{hid}` (landed W6Data `{shard}.data[{idx}].rootCase`). -/")
    L.append(f"def u2tree_{hid} : LpCaseTree := {tree_lit(ast)}")
    L.append("")
    L.append(f"/-- Terminal-count tie: {K} M-05 bound records for `{hid}` -/")
    L.append("/- (manifest.tsv; generation-side SELFCHECK 2/3). -/")
    L.append(f"theorem u2cnt_{hid} : u2tree_{hid}.countTerminals = {K} := rfl")
    L.append("")
    L.append("/- Per-graph `TreeOKX` assembly: slots = one `TerminalRefutedX` per")
    L.append("terminal leaf (WO-2 packed-route closure target) + one coverage")
    L.append("obligation per split node (HOL split-lemma port target). -/")
    L.append(f"theorem u2asm_{hid} (bc : LpSplitNode → Nat → LpPointX → Prop)")
    for ti, g, body in ctx.leaves:
        L.append(f"    (hleaf_{ti} : TerminalRefutedX {g} (fun P => {body}))")
    for j, (body, nl, nk, g) in enumerate(ctx.splits):
        L.append(f"    (hsplit_{j} : ∀ P, NonnegX P → ModelSatX {g} P → {body} →")
        L.append(f"        ∃ i, ∃ _h : i < {nk}, bc {nl} i P ∧ ModelSatX (cgU2 {nl} i {g}) P)")
    L.append(f"    : TreeOKX bc cgU2 {ctx.g0} (fun P => MainSatX {ctx.g0} P) u2tree_{hid} := by")

    def plumb2(t, depth):
        pad = "  " * (depth + 1)
        if t[0] == "term":
            return [f"{pad}exact TreeOKX.terminal hleaf_{t[3]}"]
        out = [f"{pad}refine TreeOKX.split hsplit_{t[4]} ?_",
               f"{pad}intro i hi", f"{pad}match i, hi with"]
        for k, kid in enumerate(t[3]):
            cpad = "  " * (depth + 2)
            out.append(f"{cpad}| {k}, _ =>")
            out.extend(plumb2(kid, depth + 2))
        return out

    L.extend(plumb2(ann, 0))
    L.append("")
    L.append(f"#print axioms u2asm_{hid}")
    L.append(f"#print axioms u2cnt_{hid}")
    L.append("")
    return L


# GraphCtx.walk_ann = walk with annotated trees (leaf slots keyed by ti)
def _walk_ann(self, t, path):
    if t[0] == "term":
        body, g = self.acc_at(path)
        self.leaves.append((t[3], g, body))
        return
    body, g = self.acc_at(path)
    self.splits.append((body, node_lit_ann(t), len(t[3]), g))
    for k, kid in enumerate(t[3]):
        self.walk_ann(kid, path + [(node_lit_ann(t), k)])


def node_lit_ann(t):
    face = ", ".join(str(x) for x in t[2])
    return f"⟨{t[1]}, [{face}]⟩"


GraphCtx.walk_ann = _walk_ann


# ---------------------------------------------------------------- main

def parse_faces(hstr):
    """gen_farkas.parse_record mirror (id + card_node skipped)."""
    toks = hstr.split()
    faces = []
    i = 2
    while i < len(toks):
        n = int(toks[i])
        i += 1
        faces.append([int(toks[i + k]) for k in range(n)])
        i += n
    return faces


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", required=True)
    ap.add_argument("--mode", choices=["check", "pilot", "full"], default="check")
    ap.add_argument("--batch", type=int, default=BATCH)
    args = ap.parse_args()

    certs = []
    for sh in SHARDS:
        path = f"{REPO}/lean/Kepler/Text/LP/W6Data/{sh}.lean"
        got = parse_shard(path)
        for hid, hstr, ast, lit, idx in got:
            certs.append((hid, hstr, ast, lit, sh, idx))

    per, order = parse_manifest(f"{REPO}/lean/scripts/m05/manifest.tsv")

    # ---- SELFCHECK ----
    lines = ["U2 GEN SELFCHECK", f"certs={len(certs)} manifest_hids={len(order)} records={sum(len(v) for v in per.values())}"]
    assert len(certs) == 19715, f"cert count {len(certs)} != 19715"
    assert len(order) == 19715, f"manifest hid count {len(order)} != 19715"
    cids = [c[0] for c in certs]
    assert len(set(cids)) == 19715, "duplicate hids in W6Data"
    assert set(cids) == set(order), "hid set mismatch W6Data vs manifest"
    iper, iids = parse_infeas(f"{REPO}/lean/Kepler/Text/LP/LPIds.lean")
    bad = []
    tot_terms = 0
    for hid, hstr, ast, lit, sh, idx in certs:
        terms = dfs_terminals(ast)
        tot_terms += len(terms)
        tis = set(i for i, _ in enumerate(terms))
        want = per.get(hid, set()) | iper.get(hid, set())
        if tis != want:
            bad.append((hid, "ti-set", sorted(tis)[:6], sorted(want)[:6]))
        if hstr.split()[0] != hid:
            bad.append((hid, "hstr-token"))
    assert tot_terms == 43078, f"total tree terminals {tot_terms} != 43078"
    assert not bad, f"SELFCHECK failures: {bad[:5]}"
    lines.append("SELFCHECK 1 (counts/bijection): PASS (19715 certs, 19715 manifest hids)")
    lines.append("SELFCHECK 1b (tree terminals total == 43078 == 42889 bound + 189 infeas): PASS")
    lines.append("SELFCHECK 2/3 (per-hid tree tis == manifest bound tis + LPIds infeas tis): PASS")
    lines.append("SELFCHECK 4 (tree grammar): PASS")
    print("\n".join(lines))

    if args.mode == "check":
        return

    # ---- emission ----
    graphs = []
    for hid, hstr, ast, lit, sh, idx in certs:
        faces = parse_faces(hstr)
        assert sum(len(f) for f in faces) + 2 <= len(hstr.split()), hid
        faces_lit = "[" + ", ".join("[" + ", ".join(map(str, f)) + "]" for f in faces) + "]"
        graphs.append(dict(hid=hid, ast=ast, faces_lit=faces_lit, shard=sh, idx=idx,
                           K=len(dfs_terminals(ast))))

    order_idx = {h: i for i, h in enumerate(order)}
    graphs.sort(key=lambda g: order_idx[g["hid"]])

    if args.mode == "pilot":
        keep = {"229367313231", "204880136538", "211486284142"}
        sel = [g for g in graphs if g["hid"] in keep]
        # plus a few single-terminal neighbours for volume
        for g in graphs:
            if len(sel) >= 10:
                break
            if g not in sel and sum(1 for _ in dfs_terminals(g["ast"])) == 1:
                sel.append(g)
        graphs = sel

    os.makedirs(args.outdir, exist_ok=True)
    os.makedirs(os.path.join(args.outdir, "manifest"), exist_ok=True)
    mf = open(os.path.join(args.outdir, "manifest.tsv"), "w")
    mf.write("batch\tsha256\tgraphs\tleaves\tsplits\tbytes\n")
    nb = 0
    # leaf-aware batching: cap 64 graphs AND 800 terminals per batch (deep-tree
    # hard graphs make slot statements dominate; a single 150 MB module would
    # be unelaboratable)
    LEAF_CAP = 800
    chunks = []
    cur, cur_leaves = [], 0
    for g in graphs:
        gl = len(dfs_terminals(g["ast"]))
        if cur and (len(cur) >= args.batch or cur_leaves + gl > LEAF_CAP):
            chunks.append(cur)
            cur, cur_leaves = [], 0
        cur.append(g)
        cur_leaves += gl
    if cur:
        chunks.append(cur)
    for chunk in chunks:
        prefix = "P" if args.mode == "pilot" else "B"
        name = f"{prefix}{nb:04d}"
        path = os.path.join(args.outdir, f"{name}.lean")
        L = [f"/- U2 assembly batch `{name}`: {len(chunk)} graphs, "
             f"{sum(g['K'] for g in chunk)} terminal records. Generated by",
             "`gen/gen_u2.py` (lane lp-u2-treex-assembly-w1). Data module:",
             "trees are literal copies of the landed W6Data rootCase terms;",
             "faces are `parse_record` decodes of the landed hypermap strings.",
             "Not in git (lane artifact tar); island protocol, 4.32.2. -/",
             "import LpU2Asm",
             "",
             "set_option maxHeartbeats 0",
             "set_option maxRecDepth 1000000",
             "",
             "namespace Kepler.LP.U2Asm." + name,
             "",
             "open Kepler.Text.LP.G5 Kepler.Text.LP",
             ""]
        for g in chunk:
            L.extend(emit_graph_full(g["hid"], g["ast"], g, g["faces_lit"],
                                     g["shard"], g["idx"]))
        L.append(f"end Kepler.LP.U2Asm.{name}")
        src = "\n".join(L) + "\n"
        open(path, "w").write(src)
        sha = hashlib.sha256(src.encode()).hexdigest()
        leaves = sum(len(dfs_terminals(g["ast"])) for g in chunk)
        splits = sum(dfs_count_splits(g["ast"]) for g in chunk)
        mf.write(f"{name}\t{sha}\t{len(chunk)}\t{leaves}\t{splits}\t{len(src)}\n")
        nb += 1
    mf.close()
    print(f"emitted {nb} batch modules into {args.outdir}")


def dfs_count_splits(t):
    if t[0] == "term":
        return 0
    return 1 + sum(dfs_count_splits(k) for k in t[3])


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    main()
