/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1MCert — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  M1/M2 monotonicity P-certificates: P3d-form corner covers over [2,2.52]^3 plus lifted Pcert lemmas.
Generated whole-file by `emit_111.py`; every leaf re-verified through the
bit-exact packed K2 mirror (2^-96, allow_tag12=False) before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1MonoKit

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000

private theorem c_M1_slot0_0_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_0 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_0_l0)
private theorem covers_c_M1_slot0_0 : (tree_c_M1_slot0_0).coversB = true := by decide +kernel

private theorem c_M1_slot0_1_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_1 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_1_l0)
private theorem covers_c_M1_slot0_1 : (tree_c_M1_slot0_1).coversB = true := by decide +kernel

private theorem c_M1_slot0_2_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_2 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_2_l0)
private theorem covers_c_M1_slot0_2 : (tree_c_M1_slot0_2).coversB = true := by decide +kernel

private theorem c_M1_slot0_3_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_3 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_3_l0)
private theorem covers_c_M1_slot0_3 : (tree_c_M1_slot0_3).coversB = true := by decide +kernel

private theorem c_M1_slot0_4_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c_M1_slot0_4_l1 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c_M1_slot0_4_l2 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_4 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_4_l0)
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_4_l1)
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_4_l2)
    )
  )
private theorem covers_c_M1_slot0_4 : (tree_c_M1_slot0_4).coversB = true := by decide +kernel

private theorem c_M1_slot0_5_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_5 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_5_l0)
private theorem covers_c_M1_slot0_5 : (tree_c_M1_slot0_5).coversB = true := by decide +kernel

private theorem c_M1_slot0_6_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_6 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_6_l0)
private theorem covers_c_M1_slot0_6 : (tree_c_M1_slot0_6).coversB = true := by decide +kernel

private theorem c_M1_slot0_7_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot0_7 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot0_7_l0)
private theorem covers_c_M1_slot0_7 : (tree_c_M1_slot0_7).coversB = true := by decide +kernel

private theorem c_M1_slot1_0_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_0 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_0_l0)
private theorem covers_c_M1_slot1_0 : (tree_c_M1_slot1_0).coversB = true := by decide +kernel

private theorem c_M1_slot1_1_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_1 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_1_l0)
private theorem covers_c_M1_slot1_1 : (tree_c_M1_slot1_1).coversB = true := by decide +kernel

private theorem c_M1_slot1_2_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_2 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_2_l0)
private theorem covers_c_M1_slot1_2 : (tree_c_M1_slot1_2).coversB = true := by decide +kernel

private theorem c_M1_slot1_3_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_3 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_3_l0)
private theorem covers_c_M1_slot1_3 : (tree_c_M1_slot1_3).coversB = true := by decide +kernel

private theorem c_M1_slot1_4_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c_M1_slot1_4_l1 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c_M1_slot1_4_l2 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_4 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_4_l0)
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_4_l1)
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_4_l2)
    )
  )
private theorem covers_c_M1_slot1_4 : (tree_c_M1_slot1_4).coversB = true := by decide +kernel

private theorem c_M1_slot1_5_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_5 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_5_l0)
private theorem covers_c_M1_slot1_5 : (tree_c_M1_slot1_5).coversB = true := by decide +kernel

private theorem c_M1_slot1_6_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_6 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_6_l0)
private theorem covers_c_M1_slot1_6 : (tree_c_M1_slot1_6).coversB = true := by decide +kernel

private theorem c_M1_slot1_7_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot1_7 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot1_7_l0)
private theorem covers_c_M1_slot1_7 : (tree_c_M1_slot1_7).coversB = true := by decide +kernel

private theorem c_M1_slot2_0_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_0 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_0_l0)
private theorem covers_c_M1_slot2_0 : (tree_c_M1_slot2_0).coversB = true := by decide +kernel

private theorem c_M1_slot2_1_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_1 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_1_l0)
private theorem covers_c_M1_slot2_1 : (tree_c_M1_slot2_1).coversB = true := by decide +kernel

private theorem c_M1_slot2_2_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_2 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_2_l0)
private theorem covers_c_M1_slot2_2 : (tree_c_M1_slot2_2).coversB = true := by decide +kernel

private theorem c_M1_slot2_3_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_3 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_3_l0)
private theorem covers_c_M1_slot2_3 : (tree_c_M1_slot2_3).coversB = true := by decide +kernel

private theorem c_M1_slot2_4_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c_M1_slot2_4_l1 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c_M1_slot2_4_l2 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_4 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_4_l0)
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_4_l1)
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_4_l2)
    )
  )
private theorem covers_c_M1_slot2_4 : (tree_c_M1_slot2_4).coversB = true := by decide +kernel

private theorem c_M1_slot2_5_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_5 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_5_l0)
private theorem covers_c_M1_slot2_5 : (tree_c_M1_slot2_5).coversB = true := by decide +kernel

private theorem c_M1_slot2_6_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_6 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_6_l0)
private theorem covers_c_M1_slot2_6 : (tree_c_M1_slot2_6).coversB = true := by decide +kernel

private theorem c_M1_slot2_7_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M1_slot2_7 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M1_slot2_7_l0)
private theorem covers_c_M1_slot2_7 : (tree_c_M1_slot2_7).coversB = true := by decide +kernel

private theorem c_M2_slot0_0_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_0 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_0_l0)
private theorem covers_c_M2_slot0_0 : (tree_c_M2_slot0_0).coversB = true := by decide +kernel

private theorem c_M2_slot0_1_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_1 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_1_l0)
private theorem covers_c_M2_slot0_1 : (tree_c_M2_slot0_1).coversB = true := by decide +kernel

private theorem c_M2_slot0_2_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(613089 : Int), 39999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_2 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_2_l0)
private theorem covers_c_M2_slot0_2 : (tree_c_M2_slot0_2).coversB = true := by decide +kernel

private theorem c_M2_slot0_3_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_3 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_3_l0)
private theorem covers_c_M2_slot0_3 : (tree_c_M2_slot0_3).coversB = true := by decide +kernel

private theorem c_M2_slot0_4_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(1369 : Int), 99⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_4 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_4_l0)
private theorem covers_c_M2_slot0_4 : (tree_c_M2_slot0_4).coversB = true := by decide +kernel

private theorem c_M2_slot0_5_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(1369 : Int), 99⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_5 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_5_l0)
private theorem covers_c_M2_slot0_5 : (tree_c_M2_slot0_5).coversB = true := by decide +kernel

private theorem c_M2_slot0_6_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(90601 : Int), 9999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_6 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_6_l0)
private theorem covers_c_M2_slot0_6 : (tree_c_M2_slot0_6).coversB = true := by decide +kernel

private theorem c_M2_slot0_7_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot0_7 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot0_7_l0)
private theorem covers_c_M2_slot0_7 : (tree_c_M2_slot0_7).coversB = true := by decide +kernel

private theorem c_M2_slot2_0_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_0 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_0_l0)
private theorem covers_c_M2_slot2_0 : (tree_c_M2_slot2_0).coversB = true := by decide +kernel

private theorem c_M2_slot2_1_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(90601 : Int), 9999⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_1 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_1_l0)
private theorem covers_c_M2_slot2_1 : (tree_c_M2_slot2_1).coversB = true := by decide +kernel

private theorem c_M2_slot2_2_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(613089 : Int), 39999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_2 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_2_l0)
private theorem covers_c_M2_slot2_2 : (tree_c_M2_slot2_2).coversB = true := by decide +kernel

private theorem c_M2_slot2_3_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(90601 : Int), 9999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_3 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_3_l0)
private theorem covers_c_M2_slot2_3 : (tree_c_M2_slot2_3).coversB = true := by decide +kernel

private theorem c_M2_slot2_4_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(90601 : Int), 9999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_4 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_4_l0)
private theorem covers_c_M2_slot2_4 : (tree_c_M2_slot2_4).coversB = true := by decide +kernel

private theorem c_M2_slot2_5_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(90601 : Int), 9999⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_5 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_5_l0)
private theorem covers_c_M2_slot2_5 : (tree_c_M2_slot2_5).coversB = true := by decide +kernel

private theorem c_M2_slot2_6_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(1369 : Int), 99⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_6 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(1369 : Int), 99⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_6_l0)
private theorem covers_c_M2_slot2_6 : (tree_c_M2_slot2_6).coversB = true := by decide +kernel

private theorem c_M2_slot2_7_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ⟨(613089 : Int), 39999⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private def tree_c_M2_slot2_7 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) ((⟨(613089 : Int), 39999⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c_M2_slot2_7_l0)
private theorem covers_c_M2_slot2_7 : (tree_c_M2_slot2_7).coversB = true := by decide +kernel

theorem pos_c_M1_slot0_0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_0 covers_c_M1_slot0_0 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_1 covers_c_M1_slot0_1 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_2 covers_c_M1_slot0_2 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_3 covers_c_M1_slot0_3 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (9.0601) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_4 covers_c_M1_slot0_4 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_5 covers_c_M1_slot0_5 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_6 covers_c_M1_slot0_6 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot0_7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (13.69) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot0_7 covers_c_M1_slot0_7 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_0 covers_c_M1_slot1_0 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_1 covers_c_M1_slot1_1 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_2 covers_c_M1_slot1_2 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_3 covers_c_M1_slot1_3 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (9.0601) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_4 covers_c_M1_slot1_4 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_5 covers_c_M1_slot1_5 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_6 covers_c_M1_slot1_6 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot1_7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (13.69) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot1_7 covers_c_M1_slot1_7 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_0 covers_c_M1_slot2_0 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_1 covers_c_M1_slot2_1 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_2 covers_c_M1_slot2_2 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_3 covers_c_M1_slot2_3 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (9.0601) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_4 covers_c_M1_slot2_4 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_5 covers_c_M1_slot2_5 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_6 covers_c_M1_slot2_6 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M1_slot2_7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (13.69) (13.69) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M1_slot2_7 covers_c_M1_slot2_7 hx
  have h4 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_0 covers_c_M2_slot0_0 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (13.69) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_1 covers_c_M2_slot0_1 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (15.327225) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_2 covers_c_M2_slot0_2 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (15.327225) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_3 covers_c_M2_slot0_3 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (13.69) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_4 covers_c_M2_slot0_4 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (13.69) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_5 covers_c_M2_slot0_5 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (15.327225) (9.0601) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_6 covers_c_M2_slot0_6 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot0_7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (15.327225) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot0_7 covers_c_M2_slot0_7 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_0 covers_c_M2_slot2_0 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (9.0601) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_1 covers_c_M2_slot2_1 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (15.327225) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_2 covers_c_M2_slot2_2 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (9.0601) (15.327225) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_3 covers_c_M2_slot2_3 hx
  have h4 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (9.0601) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_4 covers_c_M2_slot2_4 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (9.0601) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_5 covers_c_M2_slot2_5 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (9.0601 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (15.327225) (13.69) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_6 covers_c_M2_slot2_6 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(1369 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (13.69 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

theorem pos_c_M2_slot2_7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (15.327225) (15.327225) (15.327225) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_c_M2_slot2_7 covers_c_M2_slot2_7 hx
  have h4 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(613089 : Int), 39999⟩ : QR).toQ : ℚ) : ℝ) = (15.327225 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h

end Kepler.Text.TaylorSecond.NLI6.Has1Family
