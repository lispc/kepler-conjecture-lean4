/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.PyCommon — lane `lp350-routeB-w1` (2026-12-10).
Shared y-space P-leaf cert builder and `leafBankPy_raw`.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Common
import Kepler.Text.TaylorSecond.NLI6.Taum350B.PyAlign

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.PyCommon

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6 (Box6)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.NLI6.LP542Res (boxOkB boxOkB_all mkCtxOf dBoxOK_of_boxOkB)
open Kepler.Text.TaylorSecond.NLI6.Taum350B (deltaPinY)
set_option autoImplicit false

def nodesPy : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 15, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 17, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 18, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 26, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 21, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 33, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 35, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 30, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 38, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 41, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 44, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 47, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 50, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 53, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(98 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 55, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkCertPy (lo hi cq wq : Fin 6 → QR) : NLICert6 where
  lo := lo; hi := hi; cq := cq; wq := wq
  nodes := nodesPy
theorem nodesPy_preC : nodesPy.all preC = true := by decide +kernel
theorem nodesPy_shape : nodesPy.map nodeShape = Kepler.Text.TaylorSecond.NLI6.Taum350B.PyAlign.templateShapes := rfl

theorem leafBankPy_raw (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertPy lo hi cq wq)) (mkCertPy lo hi cq wq) = true) :
    ∀ y, (Box6.mk lo hi).mem y → deltaPinY y < 98 := by
  intro y hy
  let cert := mkCertPy lo hi cq wq
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) nodesPy_preC (dBoxOK_of_boxOkB cert hok) hpack
  have hpos := PyAlign.leaf_target_pos cert (mkCtxOf cert hok) hchk nodesPy_shape y hy
  unfold Py.PyTarget at hpos
  linarith

#print axioms leafBankPy_raw
end Kepler.Text.TaylorSecond.NLI6.Taum350B.PyCommon
