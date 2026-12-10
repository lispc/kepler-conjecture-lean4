/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.StmtBridge — lane `lp350-routeB-w1` (2026-12-10).

End-to-end Route B proof of `Kepler.Assembly.lpIneqStatement_111` (HOL LP #111 `3508342905`):
  1. WLOG `y2 ≤ y3` via `TaumMonoBridge.taumCombo_wing` and `delta234X` symmetry.
  2. If `P(y2, y3, y4) < 98`, close the right disjunct immediately.
  3. Otherwise `P(y2, y3, y4) ≥ 98`:
     - By `P_anti_y4`, `P(y2, y3, t) ≥ 98` for all `t ∈ [3.01, y4]`, hence `deltaY > 0`
       (via `LP829Res.lp232_proved`), `upsX > 0` (via `upsX_pos_box_336`), and `num1 > 0`
       (via `Num1Y4.num1_y4_pos`). `taumCombo_monoOn_y4` pins `y4 ↓ 3.01`.
     - On `{y4 = 3.01, P ≥ 98}`, `deltaY > 0`, `upsX 4 4 (xrr ...) > 0`, and
       `slotDerivY1 = dy1Target > 0` (via `slotDerivY1_eq_dy1Target` + `DY1.dy1Target_pos`).
       `taumCombo_monoOn_y1` pins `y1 ↓ 2`.
     - On `{y1 = 2, y4 = 3.01, P ≥ 98, y2 ≤ y3}`, `F4D.hleaf_wing` + `taumComboTarget_eq_add`
       certifies `taum + 0.7573 * dihY - 1.503 > 0`.

Trust: standard three only (`[propext, Classical.choice, Quot.sound]`); zero new axioms.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root232res
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Base
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4.NRoot
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.DRoot
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.FRoot

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false

private theorem delta234X_eq_deltaPinY (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ))
      y1 y2 y3 y4 y5 y6 = deltaPinY ![y1, y2, y3, y4, y5, y6] := by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  unfold yOfX Kepler.Assembly.delta234X deltaPinY
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2h0]
  norm_num

private theorem res232D234_eq_deltaPinY (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX Kepler.Text.TaylorSecond.NLI6.LP829Res.res232D234 y1 y2 y3 y4 y5 y6
      = deltaPinY ![y1, y2, y3, y4, y5, y6] := by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  unfold yOfX Kepler.Text.TaylorSecond.NLI6.LP829Res.res232D234 deltaPinY
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2h0]
  norm_num

private theorem deltaY_pos_of_P_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25)
    (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : (301 : ℝ) / 100 ≤ y4 ∧ y4 ≤ 84 / 25)
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25)
    (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25)
    (hP : (98 : ℝ) ≤ deltaPinY ![y1, y2, y3, y4, y5, y6]) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hres := Kepler.Text.TaylorSecond.NLI6.LP829Res.lp232_proved y1 y2 y3 y4 y5 y6
    ⟨h1.1, by linarith [h1.2, h2h0]⟩
    ⟨h2.1, by linarith [h2.2, h2h0]⟩
    ⟨h3.1, by linarith [h3.2, h2h0]⟩
    ⟨by linarith [h4.1], by linarith [h4.2]⟩
    ⟨h5.1, by linarith [h5.2, h2h0]⟩
    ⟨h6.1, by linarith [h6.2, h2h0]⟩
  rcases hres with hd | hlt
  · exact hd
  · rw [res232D234_eq_deltaPinY] at hlt
    linarith

set_option maxHeartbeats 2400000 in
/-- Wing-ordered (`y2 ≤ y3`) proof of `lpIneqStatement_111`. -/
private theorem lpIneqStatement_111_wing (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (2 : ℝ) * h0)
    (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (2 : ℝ) * h0)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (2 : ℝ) * h0)
    (h4 : (3.01 : ℝ) ≤ y4 ∧ y4 ≤ (3.36 : ℝ))
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ) * h0)
    (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (2 : ℝ) * h0)
    (h23 : y2 ≤ y3) :
    ((((((taum y1 y2 y3 y4 y5 y6) - (0.07 : ℝ)) + ((0.7573 : ℝ) * (dihY y1 y2 y3 y4 y5 y6))) - (1.433 : ℝ)) > (0 : ℝ))
      ∨ ((yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ)) y1 y2 y3 y4 y5 y6) < (98 : ℝ))) := by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : (301 : ℝ) / 100 ≤ y4 ∧ y4 ≤ 84 / 25 := ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hPlt : deltaPinY ![y1, y2, y3, y4, y5, y6] < 98
  · right
    rw [delta234X_eq_deltaPinY]
    exact hPlt
  · left
    have hPge : (98 : ℝ) ≤ deltaPinY ![y1, y2, y3, y4, y5, y6] := not_lt.mp hPlt
    have hP_on_t : ∀ (a1 t : ℝ), (301 : ℝ) / 100 ≤ t → t ≤ y4 →
        (98 : ℝ) ≤ deltaPinY ![a1, y2, y3, t, y5, y6] := by
      intro a1 t ht hty
      have hanti := P_anti_y4 hb2 hb3 ht hty hb4.2
      unfold deltaPinY at hPge ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hPge ⊢
      linarith
    -- Step 1: Pin y4 ↓ 301/100 via taumCombo_monoOn_y4
    have hmono4 := taumCombo_monoOn_y4 ((7573 : ℝ) / 10000) y1 y2 y3 ((301 : ℝ) / 100) y4 y5 y6
      (by linarith [hb1.1]) (by linarith [hb2.1]) (by linarith [hb3.1])
      (by norm_num) hb4.1
      (fun c hc => by
        have hc4 : (301 : ℝ) / 100 ≤ c ∧ c ≤ 84 / 25 := ⟨hc.1, le_trans hc.2 hb4.2⟩
        exact ⟨deltaY_pos_of_P_ge hb1 hb2 hb3 hc4 hb5 hb6 (hP_on_t y1 c hc.1 hc.2),
               upsX_pos_box_336 hb2 hb3 ⟨by linarith [hc4.1], hc4.2⟩⟩)
      (fun c hc => by
        have hc4 : (301 : ℝ) / 100 ≤ c ∧ c ≤ 84 / 25 := ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hb4.2⟩
        exact Num1Y4.num1_y4_pos hb1 hb2 hb3 hc4 hb5 hb6 h23 (hP_on_t y1 c (le_of_lt hc.1) (le_of_lt hc.2)))
    have hstep1 : taum y1 y2 y3 ((301 : ℝ) / 100) y5 y6 + ((7573 : ℝ) / 10000) * dihY y1 y2 y3 ((301 : ℝ) / 100) y5 y6
        ≤ taum y1 y2 y3 y4 y5 y6 + ((7573 : ℝ) / 10000) * dihY y1 y2 y3 y4 y5 y6 :=
      hmono4 ⟨le_refl _, hb4.1⟩ ⟨hb4.1, le_refl _⟩ hb4.1
    -- Step 2: Pin y1 ↓ 2 on {y4 = 301/100} via taumCombo_monoOn_y1
    have h301 : (301 : ℝ) / 100 ≤ (301 : ℝ) / 100 ∧ ((301 : ℝ) / 100 : ℝ) ≤ 84 / 25 := by norm_num
    have hmono1 := taumCombo_monoOn_y1 ((7573 : ℝ) / 10000) y1 y2 y3 2 y1 ((301 : ℝ) / 100) y5 y6
      (by linarith [hb2.1]) (by linarith [hb3.1]) (by norm_num) (by linarith [hb5.1]) (by linarith [hb6.1])
      (by norm_num) hb1.1
      (fun c hc => by
        have hc1 : (2 : ℝ) ≤ c ∧ c ≤ 63 / 25 := ⟨hc.1, le_trans hc.2 hb1.2⟩
        exact ⟨deltaY_pos_of_P_ge hc1 hb2 hb3 h301 hb5 hb6 (hP_on_t c ((301 : ℝ) / 100) (le_refl _) hb4.1),
               upsX_44_xrr_pos hc1 hb3 ⟨hb5.1, by linarith [hb5.2]⟩,
               upsX_44_xrr_pos hc1 hb2 ⟨hb6.1, by linarith [hb6.2]⟩⟩)
      (fun c hc => by
        have hc1 : (2 : ℝ) ≤ c ∧ c ≤ 63 / 25 := ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hb1.2⟩
        have hPc := hP_on_t c ((301 : ℝ) / 100) (le_refl _) hb4.1
        have hdc := deltaY_pos_of_P_ge hc1 hb2 hb3 h301 hb5 hb6 hPc
        have hu4 := upsX_pos_box_336 hb2 hb3 (by norm_num : (2 : ℝ) ≤ 301 / 100 ∧ (301 : ℝ) / 100 ≤ 84 / 25)
        have hu5 := upsX_pos_box_336 hc1 hb3 ⟨hb5.1, by linarith [hb5.2]⟩
        have hu6 := upsX_pos_box_336 hc1 hb2 ⟨hb6.1, by linarith [hb6.2]⟩
        rw [slotDerivY1_eq_dy1Target c y2 y3 ((301 : ℝ) / 100) y5 y6
          (by linarith [hc1.1]) (by linarith [hb2.1]) (by linarith [hb3.1]) hdc hu4 hu5 hu6]
        exact DY1.dy1Target_pos hc1 hb2 hb3 hb5 hb6 h23 hPc)
    have hstep2 : taum 2 y2 y3 ((301 : ℝ) / 100) y5 y6 + ((7573 : ℝ) / 10000) * dihY 2 y2 y3 ((301 : ℝ) / 100) y5 y6
        ≤ taum y1 y2 y3 ((301 : ℝ) / 100) y5 y6 + ((7573 : ℝ) / 10000) * dihY y1 y2 y3 ((301 : ℝ) / 100) y5 y6 :=
      hmono1 ⟨le_refl _, hb1.1⟩ ⟨hb1.1, le_refl _⟩ hb1.1
    -- Step 3: 4D x-space slice {y1 = 2, y4 = 301/100}
    set xf : Fin 6 → ℝ := ![4, y2 ^ 2, y3 ^ 2, ((301 : ℝ) / 100) ^ 2, y5 ^ 2, y6 ^ 2] with hxf
    have hmem : F4D.rootBox.mem xf := by
      intro i; fin_cases i
      · simp only [F4D.rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]
      · simp only [F4D.rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; constructor <;> nlinarith [hb2.1, hb2.2]
      · simp only [F4D.rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; constructor <;> nlinarith [hb3.1, hb3.2]
      · simp only [F4D.rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]
      · simp only [F4D.rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; constructor <;> nlinarith [hb5.1, hb5.2]
      · simp only [F4D.rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; constructor <;> nlinarith [hb6.1, hb6.2]
    have hwing : wingDom xf := by
      unfold wingDom
      simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hb2.1, hb3.1, h23]
    have hP2 := hP_on_t 2 ((301 : ℝ) / 100) (le_refl _) hb4.1
    rcases F4D.hleaf_wing xf hmem hwing with htgt | hPltX
    · have hd2 : 0 < deltaY 2 y2 y3 ((301 : ℝ) / 100) y5 y6 :=
        deltaY_pos_of_P_ge (by norm_num) hb2 hb3 h301 hb5 hb6 hP2
      have hd2' : 0 < deltaX ((2 : ℝ) ^ 2) (y2 ^ 2) (y3 ^ 2) (((301 : ℝ) / 100) ^ 2) (y5 ^ 2) (y6 ^ 2) := by
        simpa only [deltaY, pow_two] using hd2
      have hxf2 : xf = ![(2 : ℝ) ^ 2, y2 ^ 2, y3 ^ 2, ((301 : ℝ) / 100) ^ 2, y5 ^ 2, y6 ^ 2] := by
        rw [hxf]; norm_num
      have hface : targetFun4D xf =
          taum 2 y2 y3 ((301 : ℝ) / 100) y5 y6 + ((7573 : ℝ) / 10000) * dihY 2 y2 y3 ((301 : ℝ) / 100) y5 y6
            + (-1503 : ℝ) / 1000 + (0 : ℝ) / 1 * Real.pi := by
        unfold targetFun4D
        rw [hxf2]
        exact taumComboTarget_eq_add ((7573 : ℝ) / 10000) ((-1503 : ℝ) / 1000) ((0 : ℝ) / 1)
          2 y2 y3 ((301 : ℝ) / 100) y5 y6 (by norm_num) (by linarith [hb2.1]) (by linarith [hb3.1]) hd2'
      rw [hface] at htgt
      linarith [hstep1, hstep2, htgt]
    · have hPxEq : deltaPinX xf = deltaPinY ![2, y2, y3, (301 : ℝ) / 100, y5, y6] := by
        unfold deltaPinX deltaPinY
        simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_two]
      rw [hPxEq] at hPltX
      linarith

/-- End-to-end proof of `Kepler.Assembly.lpIneqStatement_111` (HOL LP #111 `3508342905`). -/
theorem lpIneqStatement_111_proved : Kepler.Assembly.lpIneqStatement_111 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  by_cases h23 : y2 ≤ y3
  · exact lpIneqStatement_111_wing y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have h32 : y3 ≤ y2 := le_of_not_ge h23
    have hsw := lpIneqStatement_111_wing y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    rcases hsw with hL | hR
    · left
      have hwing := taumCombo_wing ((7573 : ℝ) / 10000) y1 y2 y3 y4 y5 y6
      linarith
    · right
      have hPsw : yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ))
          y1 y3 y2 y4 y6 y5
        = yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ))
          y1 y2 y3 y4 y5 y6 := by
        unfold yOfX Kepler.Assembly.delta234X deltaX
        ring
      rwa [hPsw] at hR

#print axioms lpIneqStatement_111_proved

end Kepler.Text.TaylorSecond.NLI6.Taum350B
