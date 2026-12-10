/-
Kepler.Text.IysSlotsCond — lane `sharp-exact-pilot-w1` (2026-12-01).

Conditional S1 closure of `bank_TSKAJXYIYOUOBFsharpv2`: the seven certificate
slots that the landed TM-hull families already prove unconditionally
(`IysD1Tree..IysD6Tree` = the six derivative-sign families, `IysL1Tree` = the
left value strip), consumed through the `evalReal` identities of `IysClose`,
reduce the bank to the **single remaining slot** `hL23`:

  `0 < γ4(y1,2,2,y4,2,2)` on `[2hplus,√8] × [2.05, 2·hminus]`.

That slot is exactly the L23 2-D value region which the earlier lane
`iyou-sharpv2-slots-w1` left BLOCKED (kernel-false 20:15 leaf data; see
`~/c17_backup/lane_snapshots/iyou-build-w1/DELIVERY.md` §6).  The statement
below is frozen verbatim from `IyouSharpV2.bank_TSKAJXYIYOUOBFsharpv2_of_slots`.

No new `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Banks.Tsk.IyouSharpV2
import Kepler.Interval.Cases.IysClose
import Kepler.Interval.Cases.IysD1Tree
import Kepler.Interval.Cases.IysD2Tree
import Kepler.Interval.Cases.IysD3Tree
import Kepler.Interval.Cases.IysD4Tree
import Kepler.Interval.Cases.IysD5Tree
import Kepler.Interval.Cases.IysD6Tree
import Kepler.Interval.Cases.IysL1Tree
import Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLS
import Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSAtan1Eval

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text

open Kepler.Interval Kepler.Interval.Cases

/-! ## Box-membership bridges -/

/-- The bank box places every point inside the full certificate box. -/
theorem iys_mem_full {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ Real.sqrt 8)
    (h2 : (2 : ℝ) ≤ y2) (h2' : y2 ≤ 2.001) (h3 : (2 : ℝ) ≤ y3) (h3' : y3 ≤ 2.001)
    (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2 * hminus)
    (h5 : (2 : ℝ) ≤ y5) (h5' : y5 ≤ 2.001) (h6 : (2 : ℝ) ≤ y6) (h6' : y6 ≤ 2.001) :
    boxMem iysFullBox ![y1, y2, y3, y4, y5, y6] := by
  intro i
  fin_cases i <;>
    simp only [iysFullBox, DInterval.mem, Dyadic.toReal_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.isValue,
      pow_zero, mul_one, Int.cast_ofNat, zpow_zero, zpow_one] <;>
    constructor <;> norm_num <;>
    (try norm_num) <;>
    first
      | exact le_rfl
      | linarith [h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6',
          iys_two_hplus, tsk_hi_sqrt8, (Kepler.NliBanks17.nb17_two_hminus_bounds).2]

/-- The corner-zone range places the slice point inside the zone box. -/
theorem iys_mem_zone {y1 y4 : ℝ}
    (h1 : (2.80 : ℝ) ≤ y1) (h1' : y1 ≤ Real.sqrt 8)
    (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2.05) :
    boxMem iysZoneBox ![y1, 2, 2, y4, 2, 2] := by
  intro i
  fin_cases i <;>
    simp only [iysZoneBox, DInterval.mem, Dyadic.toReal_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.isValue,
      pow_zero, mul_one, Int.cast_ofNat, zpow_zero, zpow_one] <;>
    constructor <;> norm_num <;>
    first
      | exact le_rfl
      | linarith [h1, h1', h4, h4', tsk_hi_sqrt8]

/-- The edge range places the slice point inside the edge box. -/
theorem iys_mem_edge {y4 : ℝ} (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2.05) :
    boxMem iysEdgeBox ![Real.sqrt 8, 2, 2, y4, 2, 2] := by
  have hlo : (3036971375 : ℝ) / 1073741824 < Real.sqrt 8 := by
    have h : ((3036971375 : ℝ) / 1073741824) ^ 2 < 8 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
  have hhi : Real.sqrt 8 ≤ (48593259987 : ℝ) / 17179869184 := by
    have h : (8 : ℝ) ≤ ((48593259987 : ℝ) / 17179869184) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
  intro i
  fin_cases i <;>
    simp only [iysEdgeBox, DInterval.mem, Dyadic.toReal_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.isValue,
      pow_zero, mul_one, Int.cast_ofNat, zpow_zero, zpow_one] <;>
    constructor <;> norm_num <;>
    first
      | exact le_rfl
      | linarith [h4, h4', hlo, hhi]

/-- The L1 range places the slice point inside the L1 box. -/
theorem iys_mem_l1 {y1 y4 : ℝ}
    (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ 2.80)
    (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2.05) :
    boxMem iysL1Box ![y1, 2, 2, y4, 2, 2] := by
  intro i
  fin_cases i <;>
    simp only [iysL1Box, DInterval.mem, Dyadic.toReal_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.isValue,
      pow_zero, mul_one, Int.cast_ofNat, zpow_zero, zpow_one] <;>
    constructor <;> norm_num <;>
    first
      | exact le_rfl
      | linarith [h1, h1', h4, h4', iys_two_hplus]

/-! ## The seven unconditional slots -/

theorem iysS2 (y1 y2 y3 y4 y5 y6 : ℝ) (hb : iysInBox y1 y2 y3 y4 y5 y6) :
    0 < g4dDVolY2 y1 y2 y3 y4 y5 y6 -
      g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have hm := iys_mem_full h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hp := iysD2_pos ![y1, y2, y3, y4, y5, y6] hm
  rw [iys_eval_D2] at hp
  simpa using hp

theorem iysS3 (y1 y2 y3 y4 y5 y6 : ℝ) (hb : iysInBox y1 y2 y3 y4 y5 y6) :
    0 < g4dDVolY3 y1 y2 y3 y4 y5 y6 -
      g4dDVol4f3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have hm := iys_mem_full h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hp := iysD3_pos ![y1, y2, y3, y4, y5, y6] hm
  rw [iys_eval_D3] at hp
  simpa using hp

theorem iysS5 (y1 y2 y3 y4 y5 y6 : ℝ) (hb : iysInBox y1 y2 y3 y4 y5 y6) :
    0 < g4dDVolY5 y1 y2 y3 y4 y5 y6 -
      g4dDVol4f5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have hm := iys_mem_full h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hp := iysD5_pos ![y1, y2, y3, y4, y5, y6] hm
  rw [iys_eval_D5] at hp
  simpa using hp

theorem iysS6 (y1 y2 y3 y4 y5 y6 : ℝ) (hb : iysInBox y1 y2 y3 y4 y5 y6) :
    0 < g4dDVolY6 y1 y2 y3 y4 y5 y6 -
      g4dDVol4f6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have hm := iys_mem_full h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hp := iysD6_pos ![y1, y2, y3, y4, y5, y6] hm
  rw [iys_eval_D6] at hp
  simpa using hp

theorem iysS1 (t y4 : ℝ) (h1 : (2.80 : ℝ) ≤ t) (h1' : t ≤ Real.sqrt 8)
    (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2.05) :
    g4dDVolY1 t 2 2 y4 2 2 - g4dDVol4f1 t 2 2 y4 2 2 0 < 0 := by
  have hm := iys_mem_zone h1 h1' h4 h4'
  have hp := iysD1_pos ![t, 2, 2, y4, 2, 2] hm
  have hneg : (IExpr.neg IysD1Expr).evalReal ![t, 2, 2, y4, 2, 2]
      = -IysD1Expr.evalReal ![t, 2, 2, y4, 2, 2] := rfl
  rw [hneg] at hp
  rw [iys_eval_D1] at hp
  have hp2 : 0 < -(g4dDVolY1 t 2 2 y4 2 2 - g4dDVol4f1 t 2 2 y4 2 2 0) := by
    simpa using hp
  linarith

theorem iysS4 (t : ℝ) (h4 : (2 : ℝ) ≤ t) (h4' : t ≤ 2.05) :
    0 < g4dDVolY4 (Real.sqrt 8) 2 2 t 2 2 -
      g4dDVol4f4 (Real.sqrt 8) 2 2 t 2 2 (-1 / (h0 - 1)) := by
  have hm := iys_mem_edge h4 h4'
  have hp := iysD4_pos ![Real.sqrt 8, 2, 2, t, 2, 2] hm
  rw [iys_eval_D4] at hp
  simpa using hp

theorem iysL1' (y1 y4 : ℝ) (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ (2.80 : ℝ))
    (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2.05) :
    0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := by
  have hm := iys_mem_l1 h1 h1' h4 h4'
  have hp := iysL1_pos ![y1, 2, 2, y4, 2, 2] hm
  rw [tsk_atan1_eval, tsk_eval] at hp
  simpa using hp

/-! ## The conditional bank closure (single remaining slot `hL23`) -/

/-- **`bank_TSKAJXYIYOUOBFsharpv2` from the seven proven slots and the single
remaining L23 value slot.**  `hL23` is the frozen statement of
`IyouSharpV2.bank_TSKAJXYIYOUOBFsharpv2_of_slots`'s last argument. -/
theorem bank_TSKAJXYIYOUOBFsharpv2_of_l23
    (hL23 : ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
      (2.05 : ℝ) ≤ y4 → y4 ≤ 2 * hminus → 0 < gamma4fgcy y1 2 2 y4 2 2 lmfun) :
    bank_TSKAJXYIYOUOBFsharpv2 :=
  bank_TSKAJXYIYOUOBFsharpv2_of_slots iysS2 iysS3 iysS5 iysS6
    (fun t y4 h1 h1' h4 h4' => iysS1 t y4 h1 h1' h4 h4')
    (fun t h4 h4' => iysS4 t h4 h4')
    iysL1' hL23

#print axioms iysS2
#print axioms iysS1
#print axioms iysS4
#print axioms iysL1'
#print axioms bank_TSKAJXYIYOUOBFsharpv2_of_l23

end Kepler.Text
