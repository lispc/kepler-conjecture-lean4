/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4.NCommon — lane `lp350-routeB-w1` (2026-12-10).
Leaf banks for Step 1 (`Ztarget y > 0 ∨ deltaPinY y < 98`) under `wingDom y`.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum350B.PyCommon
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4.NAlign

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt)
open Kepler.Text.TaylorSecond.NLI6 (Box6)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.NLI6.LP542Res (boxOkB boxOkB_all mkCtxOf dBoxOK_of_boxOkB)
open Kepler.Text.TaylorSecond.NLI6.Taum350B (deltaPinY wingDom)
set_option autoImplicit false

def num1Pred (y : Fin 6 → ℝ) : Prop := 0 < Ztarget y ∨ deltaPinY y < 98

def nodesN : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.const1Lit⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(7573 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 14, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 3, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 23, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 26, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 25, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 28, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 27, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 26, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 34, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 33, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 26, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 38, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 40, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 39, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 44, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 46, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 47, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 37, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 49, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 43, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 51, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 53, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 31, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 31, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 37, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 19, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 59, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkCertN (lo hi cq wq : Fin 6 → QR) : NLICert6 where
  lo := lo; hi := hi; cq := cq; wq := wq
  nodes := nodesN
theorem nodesN_preC : nodesN.all preC = true := by decide +kernel
theorem nodesN_shape : nodesN.map nodeShape = Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4.NAlign.templateShapes := rfl

theorem leafBankN (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertN lo hi cq wq)) (mkCertN lo hi cq wq) = true) :
    ∀ y, (Box6.mk lo hi).mem y → wingDom y → num1Pred y := by
  intro y hy _
  let cert := mkCertN lo hi cq wq
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) nodesN_preC (dBoxOK_of_boxOkB cert hok) hpack
  left
  exact NAlign.leaf_target_pos cert (mkCtxOf cert hok) hchk nodesN_shape y hy

theorem leafBankP (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (PyCommon.mkCertPy lo hi cq wq)) (PyCommon.mkCertPy lo hi cq wq) = true) :
    ∀ y, (Box6.mk lo hi).mem y → wingDom y → num1Pred y := by
  intro y hy _
  right
  exact PyCommon.leafBankPy_raw lo hi cq wq hok hpack y hy

theorem prunedLeaf (b : Box6) (hsep : (b.hi 2).lt (b.lo 1) = true) :
    ∀ y, b.mem y → wingDom y → num1Pred y := by
  intro y hy hd
  exfalso
  have hltQ : (b.hi 2).toQ < (b.lo 1).toQ := (toQ_lt _ _).mp hsep
  have hltR : ((b.hi 2).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by exact_mod_cast hltQ
  have h1 : ((b.lo 1).toQ : ℝ) ≤ y 1 := (hy 1).1
  have h2 : y 2 ≤ ((b.hi 2).toQ : ℝ) := (hy 2).2
  have hy12 : y 1 ≤ y 2 := hd
  linarith

#print axioms leafBankN
#print axioms leafBankP
#print axioms prunedLeaf
end Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4
