/-
Kepler.Text.TaylorSecond.NLI6.C5735387903.Common573 — lane `lp-5735-packed-close-w1`
(2026-12-08).

Shared certificate builders, template shape/preC proofs, `boxOkB` context & `dBoxOK`
adapter, packed K2T leaf terminals (`leafBank11`, `leafBank12`), and V4 fundamental-domain
pruning lemma (`prunedLeaf`).

Per leaf in a shard module, ONLY `boxOkB` and `pCheckFuseSymK2T` are kernel-decided;
`nodeShape`, `preC`, `dBoxOK`, and `NLCtx` are proved once here.

Generated whole-file by `emit_5735.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorSecond.NLI6.C5735387903.AlignP573
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2T

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C5735387903

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ toQ_le toQ_lt toQ_sub toQ_dZero)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6 mkCtx)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755

set_option autoImplicit false

/-! ## 1. Shared 89-node DAG template (nodes 0..81 + sqrt node 82 + nodes 83..88) -/

def nodesPre82 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.piLit⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 33, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 41, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 42, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 47, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 44, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 58, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 59, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 64, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 69, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 73, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 35, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]

def nodesPost82_11 : List (NNode 6) := [
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(213 : Int), 249⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 86, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]

def nodesPost82_12 : List (NNode 6) := [
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨12, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(213 : Int), 249⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 86, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]

def mkSqrtNode (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 81, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩

def mkNodes573_11 (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  nodesPre82 ++ [mkSqrtNode s0 s1 s2 s3] ++ nodesPost82_11

def mkNodes573_12 (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  nodesPre82 ++ [mkSqrtNode s0 s1 s2 s3] ++ nodesPost82_12

def mkCert573_11 (lo hi cq wq : Fin 6 → QR) (s0 s1 s2 s3 : QR) : NLICert6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := mkNodes573_11 s0 s1 s2 s3

def mkCert573_12 (lo hi cq wq : Fin 6 → QR) (s0 s1 s2 s3 : QR) : NLICert6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := mkNodes573_12 s0 s1 s2 s3

/-! ## 2. Leaf-independent `preC` and `nodeShape` theorems (proved once) -/

private theorem pre82_preC : nodesPre82.all preC = true := by decide +kernel
private theorem post11_preC : nodesPost82_11.all preC = true := by decide +kernel
private theorem post12_preC : nodesPost82_12.all preC = true := by decide +kernel

private theorem sqrtNode_preC (s0 s1 s2 s3 : QR) :
    preC (mkSqrtNode s0 s1 s2 s3) = true := rfl

theorem nodes573_11_preC (s0 s1 s2 s3 : QR) :
    (mkNodes573_11 s0 s1 s2 s3).all preC = true := by
  simp only [mkNodes573_11, List.all_append, List.all_cons, List.all_nil,
    pre82_preC, post11_preC, sqrtNode_preC, Bool.and_true]

theorem nodes573_12_preC (s0 s1 s2 s3 : QR) :
    (mkNodes573_12 s0 s1 s2 s3).all preC = true := by
  simp only [mkNodes573_12, List.all_append, List.all_cons, List.all_nil,
    pre82_preC, post12_preC, sqrtNode_preC, Bool.and_true]

private theorem sqrtNode_shape (s0 s1 s2 s3 : QR) :
    nodeShape (mkSqrtNode s0 s1 s2 s3) = ⟨6, 81, 0, dZero⟩ := rfl

private theorem nodes11_shape_base :
    (nodesPre82.map nodeShape) ++ [⟨6, 81, 0, dZero⟩] ++ (nodesPost82_11.map nodeShape) =
      templateShapes11 := by decide +kernel

private theorem nodes12_shape_base :
    (nodesPre82.map nodeShape) ++ [⟨6, 81, 0, dZero⟩] ++ (nodesPost82_12.map nodeShape) =
      templateShapes12 := by decide +kernel

theorem nodes573_11_shape (s0 s1 s2 s3 : QR) :
    (mkNodes573_11 s0 s1 s2 s3).map nodeShape = templateShapes11 := by
  simp only [mkNodes573_11, List.map_append, List.map_cons, List.map_nil, sqrtNode_shape]
  exact nodes11_shape_base

theorem nodes573_12_shape (s0 s1 s2 s3 : QR) :
    (mkNodes573_12 s0 s1 s2 s3).map nodeShape = templateShapes12 := by
  simp only [mkNodes573_12, List.map_append, List.map_cons, List.map_nil, sqrtNode_shape]
  exact nodes12_shape_base

/-! ## 3. Single-decision `QR` box checker (`boxOkB` → `NLCtx` + `dBoxOK` + `wq ≥ 0`) -/

def boxOkB (lo hi cq wq : Fin 6 → QR) : Bool :=
  (List.finRange 6).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    dZero.le (wq i))

theorem boxOkB_all {lo hi cq wq : Fin 6 → QR} (h : boxOkB lo hi cq wq = true) (i : Fin 6) :
    (lo i).toQ ≤ (cq i).toQ ∧ (cq i).toQ ≤ (hi i).toQ ∧
    (cq i).toQ - (lo i).toQ ≤ (wq i).toQ ∧ (hi i).toQ - (cq i).toQ ≤ (wq i).toQ ∧
    (0 : ℚ) ≤ (wq i).toQ := by
  have hi_b := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi_b
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hi_b
  refine ⟨(toQ_le _ _).mp h1, (toQ_le _ _).mp h2, ?_, ?_, ?_⟩
  · have h3' := (toQ_le _ _).mp h3
    rwa [toQ_sub] at h3'
  · have h4' := (toQ_le _ _).mp h4
    rwa [toQ_sub] at h4'
  · have h5' := (toQ_le _ _).mp h5
    rwa [toQ_dZero] at h5'

theorem dBoxOK_of_boxOkB (cert : NLICert6) (h : boxOkB cert.lo cert.hi cert.cq cert.wq = true) :
    NLI6.dBoxOK cert = true := by
  unfold NLI6.dBoxOK
  apply List.all_eq_true.mpr
  intro i _
  have ha := boxOkB_all h i
  exact (toQ_le _ _).mpr (le_trans ha.1 ha.2.1)

noncomputable def mkCtxOf573 (cert : NLICert6)
    (h : boxOkB cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkB_all h i).1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.2.2.1)

/-! ## 4. V4 fundamental domain and leaf terminals -/

/-- Fundamental domain of the Klein four-group V4 acting transitively on slots
`(1, 2, 4, 5)` (0-indexed `Fin 6`, corresponding to `x2, x3, x5, x6`). -/
def v4Dom (x : Fin 6 → ℝ) : Prop :=
  x 1 ≤ x 2 ∧ x 1 ≤ x 4 ∧ x 1 ≤ x 5

/-- Pruned leaf outside the V4 fundamental domain (`b.hi k < b.lo 1` for `k ∈ {2,4,5}`). -/
theorem prunedLeaf (b : Box6) (k : Fin 6)
    (hk : k = 2 ∨ k = 4 ∨ k = 5)
    (hsep : (b.hi k).lt (b.lo 1) = true) :
    ∀ x, b.mem x → v4Dom x → 0 < targetFun573 x := by
  intro x hx hd
  have hltQ : (b.hi k).toQ < (b.lo 1).toQ := (toQ_lt _ _).mp hsep
  have hltR : ((b.hi k).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by exact_mod_cast hltQ
  have h1 : ((b.lo 1).toQ : ℝ) ≤ x 1 := (hx 1).1
  have hk2 : x k ≤ ((b.hi k).toQ : ℝ) := (hx k).2
  have hdom : x 1 ≤ x k := by
    rcases hk with rfl | rfl | rfl
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2
  linarith

/-- Certified tag-11 leaf terminal via `PackedToNLI6LeafKitK2T.checkNLI6_of_packedK2T`. -/
theorem leafBank11 (lo hi cq wq : Fin 6 → QR) (s0 s1 s2 s3 : QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755
      (wp755 (mkCert573_11 lo hi cq wq s0 s1 s2 s3))
      (mkCert573_11 lo hi cq wq s0 s1 s2 s3) = true) :
    ∀ x, (Box6.mk lo hi).mem x → v4Dom x → 0 < targetFun573 x := by
  let cert := mkCert573_11 lo hi cq wq s0 s1 s2 s3
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert
      (fun i => (boxOkB_all hok i).2.2.2.2)
      (nodes573_11_preC s0 s1 s2 s3)
      (dBoxOK_of_boxOkB cert hok)
      hpack
  have hpos := leaf_target_pos573_11 cert (mkCtxOf573 cert hok) hchk (nodes573_11_shape s0 s1 s2 s3)
  intro x hx _
  exact hpos x hx

/-- Certified tag-12 leaf terminal via `PackedToNLI6LeafKitK2T.checkNLI6_of_packedK2T`. -/
theorem leafBank12 (lo hi cq wq : Fin 6 → QR) (s0 s1 s2 s3 : QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755
      (wp755 (mkCert573_12 lo hi cq wq s0 s1 s2 s3))
      (mkCert573_12 lo hi cq wq s0 s1 s2 s3) = true) :
    ∀ x, (Box6.mk lo hi).mem x → v4Dom x → 0 < targetFun573 x := by
  let cert := mkCert573_12 lo hi cq wq s0 s1 s2 s3
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert
      (fun i => (boxOkB_all hok i).2.2.2.2)
      (nodes573_12_preC s0 s1 s2 s3)
      (dBoxOK_of_boxOkB cert hok)
      hpack
  have hpos := leaf_target_pos573_12 cert (mkCtxOf573 cert hok) hchk (nodes573_12_shape s0 s1 s2 s3)
  intro x hx _
  exact hpos x hx

#print axioms prunedLeaf
#print axioms leafBank11
#print axioms leafBank12

end C5735387903
end NLI6
end Kepler.Text.TaylorSecond
