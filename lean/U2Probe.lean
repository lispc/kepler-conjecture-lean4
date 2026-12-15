/-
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
import Kepler.LP.Legacy.LpU2Asm
import Kepler.LP.Legacy.LpPackedEq
import Kepler.LP.W6Data.Shard00
import Kepler.LP.W6Data.Shard00
import Kepler.LP.W6Data.Shard01
import Kepler.LP.M05.T204880136538t0000
import Kepler.LP.M05.T229367313231t0000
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
#print axioms Kepler.LP.U2Asm.P0000.u2cnt_229367313231
#print axioms Kepler.LP.U2Asm.P0000.u2asm_229367313231
#print axioms Kepler.LP.U2Asm.P0000.u2asm_204880136538

/-! ## §1 tree ties to the landed W6Data -/

/-- Root face tables of the two demo graphs (batch P0000). -/
abbrev u2faces_G0 : GraphData := Kepler.LP.U2Asm.P0000.u2faces_229367313231
abbrev u2faces_D1 : GraphData := Kepler.LP.U2Asm.P0000.u2faces_204880136538
abbrev u2faces_Pent : GraphData := Kepler.LP.U2Asm.P0000.u2faces_211486284142

def u2dflt : LpGraphCert := ⟨"", .terminal ⟨.p3, false, [], [], []⟩⟩

theorem u2tie_204880136538 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 1 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_204880136538 := rfl
theorem u2tie_211486284142 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 5282 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_211486284142 := rfl
theorem u2tie_229367313231 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 0 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_229367313231 := rfl
theorem u2tie_100018558245 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 4067 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_100018558245 := rfl
theorem u2tie_10002820534 :
    (Kepler.Text.LP.W6Data.Shard01.data.getD 2718 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_10002820534 := rfl
theorem u2tie_100046052666 :
    (Kepler.Text.LP.W6Data.Shard01.data.getD 5662 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_100046052666 := rfl
theorem u2tie_100056720306 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 818 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_100056720306 := rfl
theorem u2tie_100085964194 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 3955 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_100085964194 := rfl
theorem u2tie_100103058815 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 7110 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_100103058815 := rfl
theorem u2tie_100108565192 :
    (Kepler.Text.LP.W6Data.Shard01.data.getD 5359 u2dflt).rootCase = Kepler.LP.U2Asm.P0000.u2tree_100108565192 := rfl

/-! ## §2 `cgU2` alignment (forced; the split-semantics Python/Lean check) -/

/-- D1 root face table == the generator-side hypermap (single-terminal:
the path graph is the root graph). -/
theorem align_D1 : Kepler.LP.U2Asm.P0000.u2faces_204880136538
    = Kepler.LP.U2Asm.DemoD1.Gg := rfl

/-- G0 leaf-0: the `cgU2` path graph == the generator-side split-adjusted
hypermap (quad split at the face's dart (3,4), the `split_list` mirror). -/
theorem align_G0 :
    (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 0 Kepler.LP.U2Asm.P0000.u2faces_229367313231)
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
    (hasm : pinLpOf Kepler.LP.M05.T204880136538t0000.Wc Kepler.LP.M05.T204880136538t0000.Wr
        Kepler.LP.M05.T204880136538t0000.lnStart Kepler.LP.M05.T204880136538t0000.lnLen 467 753 Kepler.LP.M05.Packed.PackedD0000.t204880136538t0000_LlC
        Kepler.LP.M05.Packed.PackedD0000.t204880136538t0000_LlB
        = Kepler.LP.U2Asm.DemoD1.T.coreOfData)
    (hcols : ∀ e ∈ Kepler.LP.U2Asm.DemoD1.T.insts,
        ∀ t ∈ (rowOfDatX Kepler.LP.U2Asm.DemoD1.T.g Kepler.LP.U2Asm.DemoD1.T.p e.1 e.2).terms,
          t.1 ∈ Kepler.LP.U2Asm.DemoD1.T.cols)
    (hln : Kepler.LP.U2Asm.DemoD1.T.cols.filter TermB.isLnVar
        = Kepler.LP.U2Asm.DemoD1.T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hlegal : ∀ e ∈ Kepler.LP.U2Asm.DemoD1.T.insts,
        e.2 ∈ famIndicesX Kepler.LP.U2Asm.DemoD1.T.g e.1) :
    TreeOKX (fun _ _ _ => True) cgU2 Kepler.LP.U2Asm.P0000.u2faces_204880136538
      (fun P => MainSatX Kepler.LP.U2Asm.P0000.u2faces_204880136538 P)
      Kepler.LP.U2Asm.P0000.u2tree_204880136538 :=
  Kepler.LP.U2Asm.P0000.u2asm_204880136538 (fun _ _ _ => True)
    (fun P hpos hM hacc =>
      TermBound.sound_packed (by decide : 3 ≤ Kepler.LP.U2Asm.DemoD1.T.p ∧ Kepler.LP.U2Asm.DemoD1.T.p ≤ 7)
        Kepler.LP.M05.T204880136538t0000.pin rfl
        Kepler.LP.M05.Packed.PackedD0000.t204880136538t0000_packed.1
        Kepler.LP.M05.Packed.PackedD0000.t204880136538t0000_packed.2.1
        hasm P hpos
        (ModelSatX.hpre hM Kepler.LP.U2Asm.DemoD1.T.insts hlegal)
        hcols hln hacc)

/-! ## §4 G0 whole-graph closure (13-terminal quad-tree demo) -/

/-- The complete `TreeOKX` instance for the G0 demo graph: leaf 0 closes
via `sound_packed` (acc-projection `hacc.1` extracts the main row); the
other 12 leaves and the three split-coverage obligations stay explicit
supply slots. -/
theorem G0_treeOKX (bc : LpSplitNode → Nat → LpPointX → Prop)
    (hasm : pinLpOf Kepler.LP.M05.T229367313231t0000.Wc Kepler.LP.M05.T229367313231t0000.Wr
        Kepler.LP.M05.T229367313231t0000.lnStart Kepler.LP.M05.T229367313231t0000.lnLen 311 489 Kepler.LP.M05.Packed.PackedD0000.t229367313231t0000_LlC
        Kepler.LP.M05.Packed.PackedD0000.t229367313231t0000_LlB
        = Kepler.LP.U2Asm.DemoG0.T.coreOfData)
    (hcols : ∀ e ∈ Kepler.LP.U2Asm.DemoG0.T.insts,
        ∀ t ∈ (rowOfDatX Kepler.LP.U2Asm.DemoG0.T.g Kepler.LP.U2Asm.DemoG0.T.p e.1 e.2).terms,
          t.1 ∈ Kepler.LP.U2Asm.DemoG0.T.cols)
    (hln : Kepler.LP.U2Asm.DemoG0.T.cols.filter TermB.isLnVar
        = Kepler.LP.U2Asm.DemoG0.T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hlegal : ∀ e ∈ Kepler.LP.U2Asm.DemoG0.T.insts,
        e.2 ∈ famIndicesX Kepler.LP.U2Asm.DemoG0.T.g e.1)
    (hs1 : TerminalRefutedX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 0 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) (fun P => ((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 0 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 0 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))))
    (hs2 : TerminalRefutedX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 0 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) (fun P => (((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))) ∧ ((bc ⟨.quad, [11, 7, 5, 12]⟩ 0 P) ∧ (ModelSatX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 0 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) P))))
    (hs3 : TerminalRefutedX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 1 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) (fun P => (((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))) ∧ ((bc ⟨.quad, [11, 7, 5, 12]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 1 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) P))))
    (hs4 : TerminalRefutedX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 2 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) (fun P => (((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))) ∧ ((bc ⟨.quad, [11, 7, 5, 12]⟩ 2 P) ∧ (ModelSatX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 2 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) P))))
    (hs5 : TerminalRefutedX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 3 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) (fun P => (((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))) ∧ ((bc ⟨.quad, [11, 7, 5, 12]⟩ 3 P) ∧ (ModelSatX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 3 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) P))))
    (hs6 : TerminalRefutedX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 4 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) (fun P => (((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))) ∧ ((bc ⟨.quad, [11, 7, 5, 12]⟩ 4 P) ∧ (ModelSatX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ 4 (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) P))))
    (hs7 : TerminalRefutedX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 2 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) (fun P => ((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 2 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 2 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))))
    (hs8 : TerminalRefutedX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 3 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) (fun P => ((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 3 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 3 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))))
    (hs9 : TerminalRefutedX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 4 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) (fun P => ((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 4 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 4 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P))))
    (hs10 : TerminalRefutedX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 2 u2faces_G0) (fun P => (MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 2 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 2 u2faces_G0) P))))
    (hs11 : TerminalRefutedX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 3 u2faces_G0) (fun P => (MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 3 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 3 u2faces_G0) P))))
    (hs12 : TerminalRefutedX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 4 u2faces_G0) (fun P => (MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 4 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 4 u2faces_G0) P))))
    (hv0 : ∀ P, NonnegX P → ModelSatX u2faces_G0 P → MainSatX u2faces_G0 P → ∃ i, ∃ _h : i < 5, bc ⟨.quad, [0, 3, 4, 5]⟩ i P ∧ ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ i u2faces_G0) P)
    (hv1 : ∀ P, NonnegX P → ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P → (MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P)) → ∃ i, ∃ _h : i < 5, bc ⟨.quad, [6, 2, 8, 9]⟩ i P ∧ ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ i (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P)
    (hv2 : ∀ P, NonnegX P → ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P → ((MainSatX u2faces_G0 P) ∧ ((bc ⟨.quad, [0, 3, 4, 5]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0) P))) ∧ ((bc ⟨.quad, [6, 2, 8, 9]⟩ 1 P) ∧ (ModelSatX (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0)) P)) → ∃ i, ∃ _h : i < 5, bc ⟨.quad, [11, 7, 5, 12]⟩ i P ∧ ModelSatX (cgU2 ⟨.quad, [11, 7, 5, 12]⟩ i (cgU2 ⟨.quad, [6, 2, 8, 9]⟩ 1 (cgU2 ⟨.quad, [0, 3, 4, 5]⟩ 1 u2faces_G0))) P)
    : TreeOKX bc cgU2 Kepler.LP.U2Asm.P0000.u2faces_229367313231
      (fun P => MainSatX Kepler.LP.U2Asm.P0000.u2faces_229367313231 P)
      Kepler.LP.U2Asm.P0000.u2tree_229367313231 :=
  Kepler.LP.U2Asm.P0000.u2asm_229367313231 bc
    (fun P hpos hM hacc =>
      TermBound.sound_packed (by decide : 3 ≤ Kepler.LP.U2Asm.DemoG0.T.p ∧ Kepler.LP.U2Asm.DemoG0.T.p ≤ 7)
        Kepler.LP.M05.T229367313231t0000.pin rfl
        Kepler.LP.M05.Packed.PackedD0000.t229367313231t0000_packed.1
        Kepler.LP.M05.Packed.PackedD0000.t229367313231t0000_packed.2.1
        hasm P hpos
        (ModelSatX.hpre hM Kepler.LP.U2Asm.DemoG0.T.insts hlegal)
        hcols hln hacc.1)
    hs1
    hs2
    hs3
    hs4
    hs5
    hs6
    hs7
    hs8
    hs9
    hs10
    hs11
    hs12
    hv0
    hv1
    hv2

/-! ## §5 axiom probes -/

#print axioms align_D1
#print axioms align_G0
#print axioms align_G0_leaves
#print axioms align_pent_leaves
#print axioms D1_treeOKX
#print axioms G0_treeOKX
#print axioms u2tie_204880136538
#print axioms u2tie_211486284142
#print axioms u2tie_229367313231
#print axioms u2tie_100018558245
#print axioms u2tie_10002820534
#print axioms u2tie_100046052666
#print axioms u2tie_100056720306
#print axioms u2tie_100085964194
#print axioms u2tie_100103058815
#print axioms u2tie_100108565192

end Kepler.Text.LP.G5.U2Probe
