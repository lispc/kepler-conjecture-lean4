/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.RootGateres — lane `lp-v10-residual-w1` (2026-12-09).
End-to-end assembly for LP #122 (`3287695934` gate): sign tree (1 leaf) + main tree (24
leaves) + concave-quadratic monotonicity of delta in x4. Closes the statement shape of
`lpIneqStatement_122`. Generated whole-file by `emit_wave_gate.py`.
Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.AlignGate
import Kepler.Text.TaylorSecond.NLI6.LP829Res.ShGateS_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.ShGateM_00

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

def rootBoxResGate : BoxN 5 :=
  (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5)

def topTreeGateS : PosTreeN 5 (fun x => 0 < resGateTargetS x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (ShGateS_00.sub_0_pos))

theorem topTreeGateS_covers : topTreeGateS.coversB = true := by decide +kernel

theorem mainSGate_pos : ∀ x, rootBoxResGate.mem x → 0 < resGateTargetS x :=
  fun _ hx => PosTreeN.covers_point topTreeGateS topTreeGateS_covers hx

def topTreeGateM : PosTreeN 5 (fun x => 0 < resGateTargetM x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (ShGateM_00.sub_0_pos))

theorem topTreeGateM_covers : topTreeGateM.coversB = true := by decide +kernel

theorem mainMGate_pos : ∀ x, rootBoxResGate.mem x → 0 < resGateTargetM x :=
  fun _ hx => PosTreeN.covers_point topTreeGateM topTreeGateM_covers hx

/-! ## Box membership helper -/

theorem mem_rootBoxResGate {y1 y2 y3 y5 y6 : ℝ}
    (h1 : (437 : ℝ) / 100 ≤ y1 ∧ y1 ≤ 126 / 25) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25)
    (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBoxResGate.mem ![y1, y2, y3, y5, y6] := by
  intro i
  fin_cases i <;> simp only [rootBoxResGate, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6

/-! ## Statement bridge for the statement shape of `lpIneqStatement_122` (`3287695934`) -/

theorem lpGate_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((4.37 : ℝ) ≤ y1 ∧ y1 ≤ ((4 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      (((2 : ℝ) * h0) ≤ y4 ∧ y4 ≤ ((4 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((deltaY y1 y2 y3 y4 y5 y6) < (0 : ℝ)) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have h4h0 : (4 : ℝ) * h0 = 126 / 25 := by norm_num [h0]
  have hb1 : (437 : ℝ) / 100 ≤ y1 ∧ y1 ≤ 126 / 25 := ⟨by norm_num; linarith [h1.1],
    by linarith [h1.2, h4h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨by linarith [h2.1], by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨by linarith [h3.1], by linarith [h3.2, h2h0]⟩
  have hb4 : (63 : ℝ) / 25 ≤ y4 ∧ y4 ≤ 126 / 25 := ⟨by linarith [h4.1, h2h0],
    by linarith [h4.2, h4h0]⟩
  have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨by linarith [h5.1], by linarith [h5.2, h2h0]⟩
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨by linarith [h6.1], by linarith [h6.2, h2h0]⟩
  have hm5 := mem_rootBoxResGate hb1 hb2 hb3 hb5 hb6
  have hTS := mainSGate_pos ![y1, y2, y3, y5, y6] hm5
  have hTM := mainMGate_pos ![y1, y2, y3, y5, y6] hm5
  have hy1 : (0 : ℝ) ≤ y1 := by linarith [hb1.1]
  set x1 : ℝ := y1 * y1 with hx1
  set x2 : ℝ := y2 * y2 with hx2
  set x3 : ℝ := y3 * y3 with hx3
  set x4 : ℝ := y4 * y4 with hx4
  set x5 : ℝ := y5 * y5 with hx5
  set x6 : ℝ := y6 * y6 with hx6
  set D0 : ℝ := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6
      + x1 * (-x1 + x2 + x3 + x5 + x6) with hD0
  set C : ℝ := x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6)
      - x1 * x3 * x5 - x1 * x2 * x6 with hC
  set h : ℝ := (3969 : ℝ) / 625 with hh
  have hSeq : resGateTargetS ![y1, y2, y3, y5, y6] = 2 * x1 * h - D0 := by
    simp only [resGateTargetS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, hx1, hx2, hx3, hx5, hx6, hD0]
    norm_num
    all_goals ring
  have hMeq : resGateTargetM ![y1, y2, y3, y5, y6] = x1 * h * h - h * D0 - C := by
    simp only [resGateTargetM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, hx1, hx2, hx3, hx5, hx6, hD0, hC]
    norm_num
    all_goals ring
  rw [hSeq] at hTS
  rw [hMeq] at hTM
  rw [hh] at hTS
  rw [hh] at hTM
  have hx1nn : (0 : ℝ) ≤ y1 * y1 := by nlinarith [hb1.1]
  have hp : (0 : ℝ) ≤ (y4 * y4) - ((3969 : ℝ) / 625) := by nlinarith [hb4.1]
  have hA : (0 : ℝ) ≤ x1 * ((y4 * y4) - ((3969 : ℝ) / 625)) := by
    nlinarith [hx1nn, hp]
  have hD0le : D0 - 2 * x1 * ((3969 : ℝ) / 625)
      - x1 * ((y4 * y4) - ((3969 : ℝ) / 625)) ≤ 0 := by linarith
  have hdiff : deltaY y1 y2 y3 y4 y5 y6 - deltaY y1 y2 y3 ((63 : ℝ) / 25) y5 y6
      = ((y4 * y4) - ((3969 : ℝ) / 625)) * (D0 - 2 * x1 * ((3969 : ℝ) / 625)
        - x1 * ((y4 * y4) - ((3969 : ℝ) / 625))) := by
    have h1 : ∀ u : ℝ, deltaY y1 y2 y3 u y5 y6
        = C + D0 * (u * u) - x1 * (u * u) * (u * u) := by
      intro u
      unfold deltaY
      simp only [yOfX, deltaX, hx1, hx2, hx3, hx5, hx6, hD0, hC]
      ring
    rw [h1 y4, h1 (63 / 25)]
    ring
  have hprod : ((y4 * y4) - ((3969 : ℝ) / 625)) * (D0 - 2 * x1 * ((3969 : ℝ) / 625)
      - x1 * ((y4 * y4) - ((3969 : ℝ) / 625))) ≤ 0 := by
    nlinarith [hp, hD0le]
  have hsub : deltaY y1 y2 y3 y4 y5 y6 - deltaY y1 y2 y3 ((63 : ℝ) / 25) y5 y6 ≤ 0 := by
    rw [hdiff]
    exact hprod
  have hMval : deltaY y1 y2 y3 ((63 : ℝ) / 25) y5 y6
      = -(x1 * ((3969 : ℝ) / 625) * ((3969 : ℝ) / 625)
        - ((3969 : ℝ) / 625) * D0 - C) := by
    unfold deltaY
    simp only [yOfX, deltaX, hx1, hx2, hx3, hx5, hx6, hD0, hC]
    norm_num
    all_goals ring
  have hlt0 : deltaY y1 y2 y3 ((63 : ℝ) / 25) y5 y6 < 0 := by linarith [hMval, hTM]
  linarith [hsub, hlt0]

#print axioms lpGate_proved

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
