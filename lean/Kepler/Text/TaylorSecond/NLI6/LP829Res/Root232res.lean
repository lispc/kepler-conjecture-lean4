/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Root232res — lane `lp-v10-residual-w1` (2026-12-09).
End-to-end assembly for LP #110 (`2324429938`): two-condition 6D emptiness tree
(delta234-98 > 0 leaves / -deltaX4 > 0 leaves). Closes `lpIneqStatement_110` shape.
Generated whole-file by `emit_wave232.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align232
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh232_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh232_01
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh232_02
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh232_03

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

def rootBoxRes232 : BoxN 6 :=
  (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6)

def topTree232 : PosTreeN 6 res232Pred :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh232_00.sub_0_pos))
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh232_01.sub_1_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh232_01.sub_2_pos)))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh232_01.sub_3_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh232_02.sub_4_pos)))
      (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh232_03.sub_5_pos))))

theorem topTree232_covers : topTree232.coversB = true := by decide +kernel

theorem main232_pos : ∀ x, rootBoxRes232.mem x → res232Pred x :=
  fun _ hx => PosTreeN.covers_point topTree232 topTree232_covers hx

/-! ## Box membership helper -/

theorem mem_rootBoxRes232 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : (301 : ℝ) / 100 ≤ y4 ∧ y4 ≤ 84 / 25)
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBoxRes232.mem ![y1, y2, y3, y4, y5, y6] := by
  intro i
  fin_cases i
  · simp only [rootBoxRes232, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h1
  · simp only [rootBoxRes232, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h2
  · simp only [rootBoxRes232, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h3
  · simp only [rootBoxRes232, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h4
  · simp only [rootBoxRes232, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h5
  · simp only [rootBoxRes232, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h6

/-! ## Statement bridge for the statement shape of `lpIneqStatement_110` (`2324429938`) -/

/-- Local copy of the `delta234X X0 4 4` composition (Assembly-side `delta234X` is not
importable from Text; definitionally identical). -/
noncomputable def res232D234 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  deltaX (((2 : ℝ) * h0) ^ (2 : ℕ)) a2 a3 a4 4 4

theorem lp232_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y4 ∧ y4 ≤ (3.36 : ℝ)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((0 : ℝ) < (deltaY y1 y2 y3 y4 y5 y6))) ∨
        ((yOfX res232D234 y1 y2 y3 y4 y5 y6) < (98 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : (301 : ℝ) / 100 ≤ y4 ∧ y4 ≤ 84 / 25 := by norm_num at h4 ⊢; exact h4
  have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  have hm6 := mem_rootBoxRes232 hb1 hb2 hb3 hb4 hb5 hb6
  have hT := main232_pos ![y1, y2, y3, y4, y5, y6] hm6
  rcases hT with hA | hB
  · left
    have hAeq : res232TargetA ![y1, y2, y3, y4, y5, y6] =
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      simp only [res232TargetA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, deltaX]
      try norm_num
      try ring
    rw [hAeq] at hA
    have hdY : deltaY y1 y2 y3 y4 y5 y6 =
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
    rw [hdY]
    linarith
  · right
    have hBeq : res232TargetB ![y1, y2, y3, y4, y5, y6] =
        98 - deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
      simp only [res232TargetB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, deltaX]
      try norm_num
      try ring
    rw [hBeq] at hB
    have h234 : yOfX res232D234 y1 y2 y3 y4 y5 y6
        = deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
      simp only [yOfX, res232D234, h2h0]
      try norm_num
    rw [h234]
    linarith

#print axioms lp232_proved

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
