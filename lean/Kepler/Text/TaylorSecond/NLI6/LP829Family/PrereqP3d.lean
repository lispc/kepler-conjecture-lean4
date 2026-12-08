/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqP3d — lane `lp-829-wave1-close-w2` (2026-12-09).
Prereq 2: derivative numerator `P(y1,y2,y3, x4,x5,x6) > 0` at all 8 corners of
`(x4,x5,x6) ∈ {2, 3969/625} × {90601/10000, 1521/100} × {4, 3969/625}` (17 certified 3D leaves).
Generated whole-file by `emit_all_829.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829

namespace Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqP3d

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 8000000

private theorem c0_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c0_l1 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c0_l2 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c0_l3 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_0 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c0_l0)
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c0_l1))
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c0_l2)
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c0_l3)))
theorem covers_0 : tree_0.coversB = true := by decide +kernel
theorem corner0_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (2 / 1 : ℝ)
      (90601 / 10000 : ℝ)
      (4 / 1 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_0 covers_0 hx
  have h4 : (((⟨(2 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (2 / 1 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (90601 / 10000 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(4 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (4 / 1 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner0_pos

private theorem c1_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(3969 : Int), 624⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c1_l1 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(3969 : Int), 624⟩ ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c1_l2 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(3969 : Int), 624⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_1 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c1_l0)
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c1_l1))
    (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c1_l2))
theorem covers_1 : tree_1.coversB = true := by decide +kernel
theorem corner1_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (2 / 1 : ℝ)
      (90601 / 10000 : ℝ)
      (3969 / 625 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_1 covers_1 hx
  have h4 : (((⟨(2 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (2 / 1 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (90601 / 10000 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner1_pos

private theorem c2_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(1521 : Int), 99⟩ ⟨(4 : Int), 0⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c2_l1 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(1521 : Int), 99⟩ ⟨(4 : Int), 0⟩ ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c2_l2 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(1521 : Int), 99⟩ ⟨(4 : Int), 0⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c2_l3 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(1521 : Int), 99⟩ ⟨(4 : Int), 0⟩ ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_2 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c2_l0)
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c2_l1))
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c2_l2)
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c2_l3)))
theorem covers_2 : tree_2.coversB = true := by decide +kernel
theorem corner2_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (2 / 1 : ℝ)
      (1521 / 100 : ℝ)
      (4 / 1 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_2 covers_2 hx
  have h4 : (((⟨(2 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (2 / 1 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1521 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (1521 / 100 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(4 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (4 / 1 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner2_pos

private theorem c3_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(1521 : Int), 99⟩ ⟨(3969 : Int), 624⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
private theorem c3_l1 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(2 : Int), 0⟩ ⟨(1521 : Int), 99⟩ ⟨(3969 : Int), 624⟩ ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_3 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(2 : Int), 0⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c3_l0)
    (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c3_l1))
theorem covers_3 : tree_3.coversB = true := by decide +kernel
theorem corner3_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (2 / 1 : ℝ)
      (1521 / 100 : ℝ)
      (3969 / 625 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_3 covers_3 hx
  have h4 : (((⟨(2 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (2 / 1 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1521 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (1521 / 100 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner3_pos

private theorem c4_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(3969 : Int), 624⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_4 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c4_l0)
theorem covers_4 : tree_4.coversB = true := by decide +kernel
theorem corner4_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (3969 / 625 : ℝ)
      (90601 / 10000 : ℝ)
      (4 / 1 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_4 covers_4 hx
  have h4 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (90601 / 10000 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(4 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (4 / 1 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner4_pos

private theorem c5_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(3969 : Int), 624⟩ ⟨(90601 : Int), 9999⟩ ⟨(3969 : Int), 624⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_5 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(90601 : Int), 9999⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c5_l0)
theorem covers_5 : tree_5.coversB = true := by decide +kernel
theorem corner5_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (3969 / 625 : ℝ)
      (90601 / 10000 : ℝ)
      (3969 / 625 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_5 covers_5 hx
  have h4 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(90601 : Int), 9999⟩ : QR).toQ : ℚ) : ℝ) = (90601 / 10000 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner5_pos

private theorem c6_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(3969 : Int), 624⟩ ⟨(1521 : Int), 99⟩ ⟨(4 : Int), 0⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_6 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(4 : Int), 0⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c6_l0)
theorem covers_6 : tree_6.coversB = true := by decide +kernel
theorem corner6_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (3969 / 625 : ℝ)
      (1521 / 100 : ℝ)
      (4 / 1 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_6 covers_6 hx
  have h4 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1521 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (1521 / 100 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(4 : Int), 0⟩ : QR).toQ : ℚ) : ℝ) = (4 / 1 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner6_pos

private theorem c7_l0 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3).mem x → 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x :=
  leafP3d ⟨(3969 : Int), 624⟩ ⟨(1521 : Int), 99⟩ ⟨(3969 : Int), 624⟩ ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)
def tree_7 : PosTreeN 3 (fun x => 0 < targetP3d ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) ((⟨(1521 : Int), 99⟩ : QR).toQ : ℝ) ((⟨(3969 : Int), 624⟩ : QR).toQ : ℝ) x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 3) c7_l0)
theorem covers_7 : tree_7.coversB = true := by decide +kernel
theorem corner7_pos : ∀ x, rootBox3D.mem x →
    0 < targetP3d (3969 / 625 : ℝ)
      (1521 / 100 : ℝ)
      (3969 / 625 : ℝ) x := by
  intro x hx
  have h := PosTreeN.covers_point tree_7 covers_7 hx
  have h4 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  have h5 : (((⟨(1521 : Int), 99⟩ : QR).toQ : ℚ) : ℝ) = (1521 / 100 : ℝ) := by norm_num [QR.toQ]
  have h6 : (((⟨(3969 : Int), 624⟩ : QR).toQ : ℚ) : ℝ) = (3969 / 625 : ℝ) := by norm_num [QR.toQ]
  simpa only [h4, h5, h6] using h
#print axioms corner7_pos

end Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqP3d
