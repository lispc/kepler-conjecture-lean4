/-
Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1.NCommon — lane `lp-batchA-close-w2` (2026-12-09).

Fixed node-list certificate builder + single-decision `boxOkB` context +
packed K2T leaf terminals for c50_1 num1 / LP #125 y4-slot (4652969746 1) (no sqrt/atan nodes; leaves
cover 100% of the root box, so leaf theorems carry no domain hypothesis).

Generated whole-file by `emit_num1.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1.NAlign
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2T

namespace Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ toQ_le toQ_lt toQ_sub toQ_dZero)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6 mkCtx)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755

set_option autoImplicit false

/-! ## 1. The fixed node list and certificate builder -/
def nodesAll : List (NNode 6) := [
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
    ⟨3, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 3, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 21, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 24, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 23, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 26, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 25, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 24, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 30, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 32, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 31, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 24, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 38, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 42, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 44, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 35, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 47, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 41, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 49, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 46, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 29, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 29, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 35, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 43, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 17, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 57, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 55, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 53, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]

theorem nodesAll_preC : nodesAll.all preC = true := by decide +kernel

theorem nodesAll_shape : nodesAll.map nodeShape = templateShapes0 := by
  rfl

def mkCert (lo hi cq wq : Fin 6 → QR) : NLICert6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := nodesAll

/-! ## 2. Single-decision `QR` box checker -/

def boxOkB (lo hi cq wq : Fin 6 → QR) : Bool :=
  (List.finRange 6).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    dZero.le (wq i))

theorem boxOkB_all {{lo hi cq wq : Fin 6 → QR}} (h : boxOkB lo hi cq wq = true) (i : Fin 6) :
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

noncomputable def mkCtxOf (cert : NLICert6)
    (h : boxOkB cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkB_all h i).1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.2.2.1)

/-! ## 3. Leaf terminal -/
/-- Certified leaf terminal (no domain hypothesis: leaves cover the full box). -/
theorem leafBank0 (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755
      (wp755 (mkCert lo hi cq wq))
      (mkCert lo hi cq wq) = true) :
    ∀ x, (Box6.mk lo hi).mem x → 0 < Ncert x := by
  let cert := mkCert lo hi cq wq
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert
      (fun i => (boxOkB_all hok i).2.2.2.2)
      nodesAll_preC
      (dBoxOK_of_boxOkB cert hok)
      hpack
  have hpos := leaf_target_pos0 cert (mkCtxOf cert hok) hchk nodesAll_shape
  intro x hx
  exact hpos x hx

#print axioms leafBank0

end Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1