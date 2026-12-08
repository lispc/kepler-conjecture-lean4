#!/usr/bin/env python3
"""gen_probe.py — U2 acceptance probe emitter (lane lp-u2-treex-assembly-w1).

Emits the git-side probe module `U2Probe.lean`:

  §0 axiom faces (generic layer, pilot batch theorems);
  §1 tree ties (`u2tree_<hid>` = landed W6Data `rootCase`, rfl over `getD`);
  §2 `cgU2` alignment (D1 root face table; G0 leaf-0 `cgU2` path = the
     generator-side split-adjusted hypermap — the forced Python/Lean check);
  §3 D1 whole-graph closure (single-terminal demo: the entire `TreeOKX`
     instance via `TermBound.sound_packed` + the four explicit slot facts);
  §4 G0 whole-graph closure (13-terminal quad-tree: leaf 0 closed via
     `sound_packed` with the acc-projection `hacc.1` extracting the main
     row; the other 12 leaves + all coverages stay explicit slots).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_u2 import GraphCtx, dfs_terminals, node_lit_ann, tree_lit  # noqa: E402
from gen_u2 import parse_shard, parse_faces, SHARDS  # noqa: E402

REPO = "/Users/zhangzhuo/repos/kepler-conjecture-lean4"

DEMO_G0 = "229367313231"
DEMO_D1 = "204880136538"
DEMO_PENT = "211486284142"


def load_certs():
    out = {}
    for sh in SHARDS:
        for hid, hstr, ast, lit, idx in parse_shard(
                f"{REPO}/lean/Kepler/Text/LP/W6Data/{sh}.lean"):
            out[hid] = (hstr, ast, sh, idx)
    return out


def slot_terms(hid, ast):
    ctx = GraphCtx(hid)
    ctx.walk_ann(annotate(ast), [])
    return ctx


def annotate(t):
    c = {"ti": 0, "j": 0}
    def go(t):
        if t[0] == "term":
            nt = ("term", t[1], t[2], c["ti"])
            c["ti"] += 1
            return nt
        j = c["j"]
        c["j"] += 1
        return ("split", t[1], t[2], [go(k) for k in t[3]], j)
    return go(t)


def acc_type(ctx, path):
    body, g = ctx.acc_at(path)
    return f"TerminalRefutedX {g} (fun P => {body})"


def leaf_path(ast, ti):
    """DFS path (node anns + child idx) to terminal #ti."""
    stack = [(annotate(ast), [])]
    order = []
    def go(t, path):
        if t[0] == "term":
            order.append((t[3], path))
            return
        for k, kid in enumerate(t[3]):
            go(kid, path + [(t, k)])
    go(annotate(ast), [])
    d = dict(order)
    return d[ti]


def main(outpath):
    certs = load_certs()

    # pilot graph hids (the same selection rule as gen_u2 --pilot: the two
    # demo hids + single-terminal neighbours, 10 total)
    # derive the pilot graph set from the EMITTED P0000 source (single source
    # of truth — the probe's ties must reference exactly what P0000 contains)
    import re as _re
    p0src = open("/tmp/lp-u2-treex-assembly-w1/gen/out/P0000.lean").read()
    pilot = _re.findall(r"def u2tree_(\d+) : LpCaseTree", p0src)
    assert len(pilot) == len(set(pilot)), "duplicate hids in P0000"

    g0 = certs[DEMO_G0]
    g0ast = annotate(g0[1])
    g0ctx = slot_terms(DEMO_G0, g0[1])
    d1ctx = slot_terms(DEMO_D1, certs[DEMO_D1][1])

    # G0 leaf-0 path pieces
    ti0, path0 = [p for p in g0ctx.leaves if p[0] == 0][0][0], None
    # rebuild leaf-0 path: first leaf in DFS order
    def first_term_path(t, path):
        if t[0] == "term":
            return path
        for k, kid in enumerate(t[3]):
            r = first_term_path(kid, path + [(t, k)])
            if r is not None:
                return r
        return None
    path0 = first_term_path(g0ast, [])
    leaf0_body, leaf0_g = g0ctx.acc_at([(node_lit_ann(n), k) for n, k in path0])

    # slot binder terms for G0 leaves 1..12 and splits 0..2 (raw slots)
    # emit slot binders with the probe's own abbrev (single constant identity
    # with the leaf0-closure and the align theorems)
    others = []
    for ti, g, body in g0ctx.leaves:
        g = g.replace("u2faces_229367313231", "u2faces_G0")
        body = body.replace("u2faces_229367313231", "u2faces_G0")
        if ti != 0:
            others.append(f"    (hs{ti} : TerminalRefutedX {g} (fun P => {body}))")
    splits = []
    for j, (body, nl, nk, g) in enumerate(g0ctx.splits):
        g = g.replace("u2faces_229367313231", "u2faces_G0")
        body = body.replace("u2faces_229367313231", "u2faces_G0")
        splits.append(f"    (hv{j} : ∀ P, NonnegX P → ModelSatX {g} P → {body} → "
                      f"∃ i, ∃ _h : i < {nk}, bc {nl} i P ∧ ModelSatX (cgU2 {nl} i {g}) P)")

    tie_lines = []
    tie_shards = sorted({certs[h][2] for h in pilot})
    shard_imports = "\n".join(f"import Kepler.Text.LP.W6Data.{s}" for s in tie_shards)
    for hid in pilot:
        hstr, ast, sh, idx = certs[hid]
        tie_lines.append(
            f"theorem u2tie_{hid} :\n"
            f"    (Kepler.Text.LP.W6Data.{sh}.data.getD {idx} u2dflt).rootCase"
            f" = Kepler.LP.U2Asm.P0000.u2tree_{hid} := rfl")

    L = f'''/-
  U2Probe — U2 acceptance probe (lane `lp-u2-treex-assembly-w1`, 2026-12-08).

  Faces (all `#print axioms` at the bottom; every theorem kernel-proved, no
  `axiom`/`sorry`/`admit`/`native_decide`):

  * §0 generic-layer + pilot-batch axiom faces;
  * §1 tree ties: each pilot `u2tree_<hid>` is definitionally the landed
    W6Data `rootCase` (rfl over `getD`) — the byte-level anchor (negative
    control NC1 flips one token in a copy and this tie must fail);
  * §2 `cgU2` alignment: the D1 root face table and the G0 leaf-0 `cgU2`
    path graph equal the generator-side split-adjusted hypermaps (rfl) —
    the forced Python/Lean split-semantics check;
  * §3 D1 whole-graph closure: the single-terminal demo graph's complete
    `TreeOKX` instance from `TermBound.sound_packed` + the four explicit
    per-record slot facts (`hasm`/`hcols`/`hln`/insts-legal; the 2026-12-07
    packed-route trust basis keeps these as slots, never silent);
  * §4 G0 whole-graph closure: leaf 0 of the 13-terminal quad-tree closes
    via `sound_packed` with the acc-projection (`hacc.1`) extracting the
    main row; the other 12 leaves + all coverage obligations stay explicit
    supply slots (the HOL split-lemma port target).
-/
import LpU2Asm
import LpPackedEq
import Kepler.Text.LP.W6Data.Shard00
{shard_imports}
import Kepler.LP.M05.T{DEMO_D1}t0000
import Kepler.LP.M05.T{DEMO_G0}t0000
import Kepler.LP.M05.Packed.PackedD0000
import Kepler.LP.U2Asm.P0000
import Kepler.LP.U2Asm.DemoD1
import Kepler.LP.U2Asm.DemoG0
import Kepler.LP.U2Asm.DemoG0Leaves
import Kepler.LP.U2Asm.DemoPent

set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000

namespace Kepler.Text.LP.G5.U2Probe

open Kepler.Text.LP.G5 Kepler.Text.LP Kepler.LP

/-! ## §0 axiom faces (generic layer + pilot batch) -/

#print axioms Kepler.Text.LP.G5.toySplit13
#print axioms Kepler.Text.LP.G5.cgU2
#print axioms Kepler.LP.U2Asm.P0000.u2cnt_{DEMO_G0}
#print axioms Kepler.LP.U2Asm.P0000.u2asm_{DEMO_G0}
#print axioms Kepler.LP.U2Asm.P0000.u2asm_{DEMO_D1}

/-! ## §1 tree ties to the landed W6Data -/

/-- Root face tables of the two demo graphs (batch P0000). -/
abbrev u2faces_G0 : GraphData := Kepler.LP.U2Asm.P0000.u2faces_{DEMO_G0}
abbrev u2faces_D1 : GraphData := Kepler.LP.U2Asm.P0000.u2faces_{DEMO_D1}
abbrev u2faces_Pent : GraphData := Kepler.LP.U2Asm.P0000.u2faces_211486284142

def u2dflt : LpGraphCert := ⟨"", .terminal ⟨.p3, false, [], [], []⟩⟩

{chr(10).join(tie_lines)}

/-! ## §2 `cgU2` alignment (forced; the split-semantics Python/Lean check) -/

/-- D1 root face table == the generator-side hypermap (single-terminal:
the path graph is the root graph). -/
theorem align_D1 : Kepler.LP.U2Asm.P0000.u2faces_{DEMO_D1}
    = Kepler.LP.U2Asm.DemoD1.Gg := rfl

/-- G0 leaf-0: the `cgU2` path graph == the generator-side split-adjusted
hypermap (quad split at the face's dart (3,4), the `split_list` mirror). -/
theorem align_G0 :
    (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 0 Kepler.LP.U2Asm.P0000.u2faces_{DEMO_G0})
      = Kepler.LP.U2Asm.DemoG0.Gg := rfl

/-- G0 full-tree alignment: every leaf's `cgU2` path graph equals the
generator-side split-adjusted hypermap (13 rfl; every quad dispatch arm of
the root and nested split nodes exercised). -/
theorem align_G0_leaves :
    ((cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 0 u2faces_G0) = Kepler.LP.U2Asm.DemoG0Leaves.Gg0 ∧
     (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 0 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) = Kepler.LP.U2Asm.DemoG0Leaves.Gg1 ∧
     (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 0 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) = Kepler.LP.U2Asm.DemoG0Leaves.Gg2 ∧
     (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 1 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) = Kepler.LP.U2Asm.DemoG0Leaves.Gg3 ∧
     (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 2 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) = Kepler.LP.U2Asm.DemoG0Leaves.Gg4 ∧
     (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 3 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) = Kepler.LP.U2Asm.DemoG0Leaves.Gg5 ∧
     (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 4 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) = Kepler.LP.U2Asm.DemoG0Leaves.Gg6 ∧
     (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 2 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) = Kepler.LP.U2Asm.DemoG0Leaves.Gg7 ∧
     (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 3 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) = Kepler.LP.U2Asm.DemoG0Leaves.Gg8 ∧
     (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 4 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) = Kepler.LP.U2Asm.DemoG0Leaves.Gg9 ∧
     (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 2 u2faces_G0) = Kepler.LP.U2Asm.DemoG0Leaves.Gg10 ∧
     (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 3 u2faces_G0) = Kepler.LP.U2Asm.DemoG0Leaves.Gg11 ∧
     (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 4 u2faces_G0) = Kepler.LP.U2Asm.DemoG0Leaves.Gg12) := by decide

/-- Pent full-tree alignment: every leaf of the 11-terminal pent demo graph
(211486284142) has its `cgU2` path graph equal to the generator-side
split-adjusted hypermap — the forced check of the pent dispatch (identity
arm 0, singles 1-5, twos double-split 6-10). -/
theorem align_pent_leaves :
    ((cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 0 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg0 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 1 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg1 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 2 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg2 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 3 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg3 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 4 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg4 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 5 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg5 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 6 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg6 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 7 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg7 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 8 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg8 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 9 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg9 ∧
     (cgU2 ⟨.pent, [0, 1, 2, 3, 4]⟩ 10 u2faces_Pent) = Kepler.LP.U2Asm.DemoPent.Gg10) := by decide

/-! ## §3 D1 whole-graph closure (single-terminal demo) -/

/-- The complete `TreeOKX` instance for the D1 demo graph: the single leaf
closes via `TermBound.sound_packed` (WO-2 packed route) consuming the four
explicit slot facts.  `bc` is instantiated to the trivial predicate — the
leaf closure needs no branch conditions. -/
theorem D1_treeOKX
    (hasm : pinLpOf Kepler.LP.M05.T{DEMO_D1}t0000.Wc Kepler.LP.M05.T{DEMO_D1}t0000.Wr
        Kepler.LP.M05.T{DEMO_D1}t0000.lnStart Kepler.LP.M05.T{DEMO_D1}t0000.lnLen 467 753 Kepler.LP.M05.Packed.PackedD0000.t{DEMO_D1}t0000_LlC
        Kepler.LP.M05.Packed.PackedD0000.t{DEMO_D1}t0000_LlB
        = Kepler.LP.U2Asm.DemoD1.T.coreOfData)
    (hcols : ∀ e ∈ Kepler.LP.U2Asm.DemoD1.T.insts,
        ∀ t ∈ (rowOfDatX Kepler.LP.U2Asm.DemoD1.T.g Kepler.LP.U2Asm.DemoD1.T.p e.1 e.2).terms,
          t.1 ∈ Kepler.LP.U2Asm.DemoD1.T.cols)
    (hln : Kepler.LP.U2Asm.DemoD1.T.cols.filter TermB.isLnVar
        = Kepler.LP.U2Asm.DemoD1.T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hlegal : ∀ e ∈ Kepler.LP.U2Asm.DemoD1.T.insts,
        e.2 ∈ famIndicesX Kepler.LP.U2Asm.DemoD1.T.g e.1) :
    TreeOKX (fun _ _ _ => True) cgU2 Kepler.LP.U2Asm.P0000.u2faces_{DEMO_D1}
      (fun P => MainSatX Kepler.LP.U2Asm.P0000.u2faces_{DEMO_D1} P)
      Kepler.LP.U2Asm.P0000.u2tree_{DEMO_D1} :=
  Kepler.LP.U2Asm.P0000.u2asm_{DEMO_D1} (fun _ _ _ => True)
    (fun P hpos hM hacc =>
      TermBound.sound_packed (by decide : 3 ≤ Kepler.LP.U2Asm.DemoD1.T.p ∧ Kepler.LP.U2Asm.DemoD1.T.p ≤ 7)
        Kepler.LP.M05.T{DEMO_D1}t0000.pin rfl
        Kepler.LP.M05.Packed.PackedD0000.t{DEMO_D1}t0000_packed.1
        Kepler.LP.M05.Packed.PackedD0000.t{DEMO_D1}t0000_packed.2.1
        hasm P hpos
        (ModelSatX.hpre hM Kepler.LP.U2Asm.DemoD1.T.insts hlegal)
        hcols hln hacc)

/-! ## §4 G0 whole-graph closure (13-terminal quad-tree demo) -/

/-- The complete `TreeOKX` instance for the G0 demo graph: leaf 0 closes
via `sound_packed` (acc-projection `hacc.1` extracts the main row); the
other 12 leaves and the three split-coverage obligations stay explicit
supply slots. -/
theorem G0_treeOKX (bc : LpSplitNode → Nat → LpPointX → Prop)
    (hasm : pinLpOf Kepler.LP.M05.T{DEMO_G0}t0000.Wc Kepler.LP.M05.T{DEMO_G0}t0000.Wr
        Kepler.LP.M05.T{DEMO_G0}t0000.lnStart Kepler.LP.M05.T{DEMO_G0}t0000.lnLen 311 489 Kepler.LP.M05.Packed.PackedD0000.t{DEMO_G0}t0000_LlC
        Kepler.LP.M05.Packed.PackedD0000.t{DEMO_G0}t0000_LlB
        = Kepler.LP.U2Asm.DemoG0.T.coreOfData)
    (hcols : ∀ e ∈ Kepler.LP.U2Asm.DemoG0.T.insts,
        ∀ t ∈ (rowOfDatX Kepler.LP.U2Asm.DemoG0.T.g Kepler.LP.U2Asm.DemoG0.T.p e.1 e.2).terms,
          t.1 ∈ Kepler.LP.U2Asm.DemoG0.T.cols)
    (hln : Kepler.LP.U2Asm.DemoG0.T.cols.filter TermB.isLnVar
        = Kepler.LP.U2Asm.DemoG0.T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hlegal : ∀ e ∈ Kepler.LP.U2Asm.DemoG0.T.insts,
        e.2 ∈ famIndicesX Kepler.LP.U2Asm.DemoG0.T.g e.1)
{chr(10).join(others)}
{chr(10).join(splits)}
    : TreeOKX bc cgU2 Kepler.LP.U2Asm.P0000.u2faces_{DEMO_G0}
      (fun P => MainSatX Kepler.LP.U2Asm.P0000.u2faces_{DEMO_G0} P)
      Kepler.LP.U2Asm.P0000.u2tree_{DEMO_G0} :=
  Kepler.LP.U2Asm.P0000.u2asm_{DEMO_G0} bc
    (fun P hpos hM hacc =>
      TermBound.sound_packed (by decide : 3 ≤ Kepler.LP.U2Asm.DemoG0.T.p ∧ Kepler.LP.U2Asm.DemoG0.T.p ≤ 7)
        Kepler.LP.M05.T{DEMO_G0}t0000.pin rfl
        Kepler.LP.M05.Packed.PackedD0000.t{DEMO_G0}t0000_packed.1
        Kepler.LP.M05.Packed.PackedD0000.t{DEMO_G0}t0000_packed.2.1
        hasm P hpos
        (ModelSatX.hpre hM Kepler.LP.U2Asm.DemoG0.T.insts hlegal)
        hcols hln hacc.1)
{chr(10).join(f"    hs{ti}" for ti, _, _ in g0ctx.leaves if ti != 0)}
{chr(10).join(f"    hv{j}" for j in range(len(g0ctx.splits)))}

/-! ## §5 axiom probes -/

#print axioms align_D1
#print axioms align_G0
#print axioms align_G0_leaves
#print axioms align_pent_leaves
#print axioms D1_treeOKX
#print axioms G0_treeOKX
{chr(10).join(f"#print axioms u2tie_{hid}" for hid in pilot)}

end Kepler.Text.LP.G5.U2Probe
'''
    open(outpath, "w").write(L)
    print(f"wrote {outpath}")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "out/U2Probe.lean")
