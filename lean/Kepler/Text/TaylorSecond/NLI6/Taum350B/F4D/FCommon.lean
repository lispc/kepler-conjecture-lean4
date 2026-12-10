/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.FCommon — lane `lp350-routeB-w1` (2026-12-10).
Step 3 F4D leaf banks (`targetFun4D x > 0 ∨ deltaPinX x < 98`) under `wingDom x`.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Common
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.AF0
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.AF1

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt)
open Kepler.Text.TaylorSecond.NLI6 (Box6)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.NLI6.LP542Res (boxOkB boxOkB_all mkCtxOf dBoxOK_of_boxOkB mkCertP mkNodesP_preC mkNodesP_shape)
open Kepler.Text.TaylorSecond.NLI6.Taum350B (targetFun4D deltaPinX wingDom)
set_option autoImplicit false

def res350Pred (x : Fin 6 → ℝ) : Prop := 0 < targetFun4D x ∨ deltaPinX x < 98

def nodesPreF0 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 33, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 35, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 50, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 55, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 63, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 61, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 12, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 66, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 69, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 67, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkSqrtF0_0 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 53, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrtF0_1 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 1, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrtF0_2 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 2, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrtF0_3 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 3, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def nodesMidF0_3 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 73, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 78, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 59, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 74, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 81, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 75, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 85, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 86, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 71, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 80, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 88, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.piLit⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 94, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 73, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 99, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 74, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 101, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 75, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 103, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 100, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 105, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.const1Lit⟩,
    ⟨4, 107, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 109, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(17573 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 111, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 112, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 113, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(17573 : Int), 19999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 115, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.sol0Lit⟩,
    ⟨3, 116, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(-1503 : Int), 999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 118, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 114, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 121, 120, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def nodesF0 (s : Fin 4 → Fin 4 → QR) : List (NNode 6) :=
    nodesPreF0 ++
    [mkSqrtF0_0 (s 0 0) (s 0 1) (s 0 2) (s 0 3)] ++
    [mkSqrtF0_1 (s 1 0) (s 1 1) (s 1 2) (s 1 3)] ++
    [mkSqrtF0_2 (s 2 0) (s 2 1) (s 2 2) (s 2 3)] ++
    [mkSqrtF0_3 (s 3 0) (s 3 1) (s 3 2) (s 3 3)] ++
    nodesMidF0_3

def mkCertF0 (lo hi cq wq : Fin 6 → QR) (s : Fin 4 → Fin 4 → QR) : NLICert6 where
  lo := lo; hi := hi; cq := cq; wq := wq
  nodes := nodesF0 s

private theorem nodesPreF0_preC : nodesPreF0.all preC = true := by decide +kernel
private theorem mkSqrtF0_0_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF0_0 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF0_0_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF0_0 s0 s1 s2 s3) = ⟨6, 53, 0, dZero⟩ := rfl
private theorem mkSqrtF0_1_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF0_1 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF0_1_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF0_1 s0 s1 s2 s3) = ⟨6, 1, 0, dZero⟩ := rfl
private theorem mkSqrtF0_2_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF0_2 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF0_2_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF0_2 s0 s1 s2 s3) = ⟨6, 2, 0, dZero⟩ := rfl
private theorem mkSqrtF0_3_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF0_3 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF0_3_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF0_3 s0 s1 s2 s3) = ⟨6, 3, 0, dZero⟩ := rfl
private theorem nodesMidF0_3_preC : nodesMidF0_3.all preC = true := by decide +kernel
theorem mkNodesF0_preC (s : Fin 4 → Fin 4 → QR) :
    (nodesF0 s).all preC = true := by
  simp only [nodesF0, List.all_append, List.all_cons, List.all_nil,
    nodesPreF0_preC, mkSqrtF0_0_preC, mkSqrtF0_1_preC, mkSqrtF0_2_preC, mkSqrtF0_3_preC, nodesMidF0_3_preC]
  trivial
theorem mkNodesF0_shape (s : Fin 4 → Fin 4 → QR) :
    (nodesF0 s).map nodeShape = Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.AF0.templateShapes := by
  simp only [nodesF0, List.map_append, List.map_cons, List.map_nil, mkSqrtF0_0_shape, mkSqrtF0_1_shape, mkSqrtF0_2_shape, mkSqrtF0_3_shape]
  rfl

theorem leafBankF0 (lo hi cq wq : Fin 6 → QR) (s : Fin 4 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertF0 lo hi cq wq s)) (mkCertF0 lo hi cq wq s) = true) :
    ∀ x, (Box6.mk lo hi).mem x → wingDom x → res350Pred x := by
  intro x hx _
  let cert := mkCertF0 lo hi cq wq s
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) (mkNodesF0_preC s) (dBoxOK_of_boxOkB cert hok) hpack
  left
  exact AF0.leaf_target_pos cert (mkCtxOf cert hok) hchk (mkNodesF0_shape s) x hx

def nodesPreF1 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 33, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 35, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 50, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 55, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 63, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 61, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 12, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 66, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 69, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 67, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkSqrtF1_0 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 53, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrtF1_1 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 1, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrtF1_2 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 2, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrtF1_3 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 3, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def nodesMidF1_3 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 73, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 78, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 59, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 74, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 81, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 75, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 85, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 86, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 71, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 80, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨12, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 88, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.piLit⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 94, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 73, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 99, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 74, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 101, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 75, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 103, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 100, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 105, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.const1Lit⟩,
    ⟨4, 107, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 109, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(17573 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 111, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 112, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 113, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(17573 : Int), 19999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 115, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.sol0Lit⟩,
    ⟨3, 116, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(-1503 : Int), 999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 118, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 114, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 121, 120, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def nodesF1 (s : Fin 4 → Fin 4 → QR) : List (NNode 6) :=
    nodesPreF1 ++
    [mkSqrtF1_0 (s 0 0) (s 0 1) (s 0 2) (s 0 3)] ++
    [mkSqrtF1_1 (s 1 0) (s 1 1) (s 1 2) (s 1 3)] ++
    [mkSqrtF1_2 (s 2 0) (s 2 1) (s 2 2) (s 2 3)] ++
    [mkSqrtF1_3 (s 3 0) (s 3 1) (s 3 2) (s 3 3)] ++
    nodesMidF1_3

def mkCertF1 (lo hi cq wq : Fin 6 → QR) (s : Fin 4 → Fin 4 → QR) : NLICert6 where
  lo := lo; hi := hi; cq := cq; wq := wq
  nodes := nodesF1 s

private theorem nodesPreF1_preC : nodesPreF1.all preC = true := by decide +kernel
private theorem mkSqrtF1_0_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF1_0 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF1_0_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF1_0 s0 s1 s2 s3) = ⟨6, 53, 0, dZero⟩ := rfl
private theorem mkSqrtF1_1_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF1_1 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF1_1_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF1_1 s0 s1 s2 s3) = ⟨6, 1, 0, dZero⟩ := rfl
private theorem mkSqrtF1_2_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF1_2 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF1_2_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF1_2 s0 s1 s2 s3) = ⟨6, 2, 0, dZero⟩ := rfl
private theorem mkSqrtF1_3_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtF1_3 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtF1_3_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtF1_3 s0 s1 s2 s3) = ⟨6, 3, 0, dZero⟩ := rfl
private theorem nodesMidF1_3_preC : nodesMidF1_3.all preC = true := by decide +kernel
theorem mkNodesF1_preC (s : Fin 4 → Fin 4 → QR) :
    (nodesF1 s).all preC = true := by
  simp only [nodesF1, List.all_append, List.all_cons, List.all_nil,
    nodesPreF1_preC, mkSqrtF1_0_preC, mkSqrtF1_1_preC, mkSqrtF1_2_preC, mkSqrtF1_3_preC, nodesMidF1_3_preC]
  trivial
theorem mkNodesF1_shape (s : Fin 4 → Fin 4 → QR) :
    (nodesF1 s).map nodeShape = Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.AF1.templateShapes := by
  simp only [nodesF1, List.map_append, List.map_cons, List.map_nil, mkSqrtF1_0_shape, mkSqrtF1_1_shape, mkSqrtF1_2_shape, mkSqrtF1_3_shape]
  rfl

theorem leafBankF1 (lo hi cq wq : Fin 6 → QR) (s : Fin 4 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertF1 lo hi cq wq s)) (mkCertF1 lo hi cq wq s) = true) :
    ∀ x, (Box6.mk lo hi).mem x → wingDom x → res350Pred x := by
  intro x hx _
  let cert := mkCertF1 lo hi cq wq s
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) (mkNodesF1_preC s) (dBoxOK_of_boxOkB cert hok) hpack
  left
  exact AF1.leaf_target_pos cert (mkCtxOf cert hok) hchk (mkNodesF1_shape s) x hx

theorem leafBankP (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertP lo hi cq wq)) (mkCertP lo hi cq wq) = true) :
    ∀ x, (Box6.mk lo hi).mem x → wingDom x → res350Pred x := by
  intro x hx _
  let cert := mkCertP lo hi cq wq
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) mkNodesP_preC (dBoxOK_of_boxOkB cert hok) hpack
  have hpos := Kepler.Text.TaylorSecond.NLI6.LP542Res.AP.leaf_target_pos0 cert (mkCtxOf cert hok) hchk mkNodesP_shape x hx
  right
  unfold Kepler.Text.TaylorSecond.NLI6.LP542Res.AP.targetFun at hpos
  unfold deltaPinX
  linarith

theorem prunedLeaf (b : Box6) (hsep : (b.hi 2).lt (b.lo 1) = true) :
    ∀ x, b.mem x → wingDom x → res350Pred x := by
  intro x hx hd
  exfalso
  have hltQ : (b.hi 2).toQ < (b.lo 1).toQ := (toQ_lt _ _).mp hsep
  have hltR : ((b.hi 2).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by exact_mod_cast hltQ
  have h1 : ((b.lo 1).toQ : ℝ) ≤ x 1 := (hx 1).1
  have h2 : x 2 ≤ ((b.hi 2).toQ : ℝ) := (hx 2).2
  have hx12 : x 1 ≤ x 2 := hd
  linarith

#print axioms leafBankF0
#print axioms leafBankF1
#print axioms leafBankP
#print axioms prunedLeaf
end Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D
