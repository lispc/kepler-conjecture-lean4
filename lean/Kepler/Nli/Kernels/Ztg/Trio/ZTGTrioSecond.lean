/-
Kepler.Text.ZTGTrioSecond — lane `ztg-joint6-trio-w2`, C1: the `w = 2` slice
derivatives of the ZTG trio main functional.

On the `1_0_0_0` box the bank's main branch is

  `ztgMain 1 0 0 0 y = gamma4fgcy y lmfun / 2 - (aSpine5 + bSpine5 * dihY y)`

(`ztgW 1 0 0 0 = 2`, `ztgM 1 0 0 0 = 0`), so for one slot `i` the slice has

* first derivative  `ztgDTrioFirst_yi  = (g4dDVolY_i - g4dDVol4f_i L)/2 - b5*g4dDDihY_i`,
* second derivative `ztgDTrioSecond_yi = (ztgVolY2_yi - ztgDVol4f2_i L)/2 - b5*ztgDihY2_yi`,

with `HasDerivAt` / `HasDerivAt2` proved from the tree's `w = 1` kit.  The
second-derivative proofs consume `g4cp_hasDerivAt2_y*`
(`Kepler.Nli.Kernels.Gamma4.Gamma4ConcavePieces`), whose per-slot bracket
`2 ≤ yᵢ ≤ 2.8285` covers the trio's critical slot `y3 ≤ √8 < 2.8285`; the
`upsX` positivity facts come from `g4cp_upsX_sq_pos` (same bound).  The
bridge `ztg_g4cpCurv*_eq` rewrites `g4cpCurv*` into the
`ztgVolY2_y* − ztgDVol4f2_*` shape.

`ztgTrio1000_deltaY_pos` (`ZTGTrioWide`) supplies `0 < deltaY` on the box.

No `sorry`/`axiom`/`native_decide`; audited at the tail.
-/
import Kepler.Nli.Kernels.Ztg.ZTGJoint0000MainSecond
import Kepler.Nli.Kernels.Gamma4.Gamma4ConcavePieces
import Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioWide
import Kepler.Nli.Kernels.Ztg.ZTGJoint0000Continuous

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace Kepler.Text

open Kepler.NliBanksZTGIJCF4Route

/-! ## 1. The trios' per-slot bracket from the bank box -/

theorem ztgTrio_bracket_two_hminus : 2 * hminus ≤ 2.8285 := by
  have h := Kepler.NliBanks17.nb17_two_hminus_bounds
  linarith [h.2]

theorem ztgTrio_bracket_two_hplus : 2 * hplus ≤ 2.8285 := by
  rw [hplus]; norm_num

theorem ztgTrio_bracket_sqrt8 : Real.sqrt 8 ≤ 2.8285 := by
  have h : Real.sqrt 8 ≤ Real.sqrt ((2.8285 : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by norm_num)
  rwa [Real.sqrt_sq (by norm_num)] at h

/-- Every slot of the `1_0_0_0` box lies in the `[2, 2.8285]` brackets that the
`g4cp` second-derivative kit consumes. -/
theorem ztgTrio_box_brackets {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    2 ≤ y1 ∧ y1 ≤ 2.8285 ∧ 2 ≤ y2 ∧ y2 ≤ 2.8285 ∧
      2 ≤ y3 ∧ y3 ≤ 2.8285 ∧ 2 ≤ y4 ∧ y4 ≤ 2.8285 ∧
        2 ≤ y5 ∧ y5 ≤ 2.8285 ∧ 2 ≤ y6 ∧ y6 ≤ 2.8285 := by
  rcases hy with ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩
  have h2hm : (2 : ℝ) ≤ 2 * hminus := Kepler.NliBanksZTGIJCF4Route.two_le_two_hminus
  have hhm : 2 * hminus ≤ 2.8285 := ztgTrio_bracket_two_hminus
  have hhp : 2 * hplus ≤ 2.8285 := ztgTrio_bracket_two_hplus
  have hs8 : Real.sqrt 8 ≤ 2.8285 := ztgTrio_bracket_sqrt8
  have h3l' : (2 : ℝ) ≤ y3 := by
    have h := h3l; simp [bank_ZTGIJCF4lo] at h; linarith
  have h3h' : y3 ≤ 2.8285 := by
    have h := h3h; simp [bank_ZTGIJCF4hi] at h; linarith
  exact ⟨h2hm.trans h1l, h1h.trans hhp, h2l, h2h.trans hhm,
    h3l', h3h', h4l, h4h.trans hhm, h5l, h5h.trans hhm, h6l, h6h.trans hhm⟩

/-! ## 2. The `w = 2` closed forms -/
noncomputable def ztgDTrioFirst_y1 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (g4dDVolY1 y1 y2 y3 y4 y5 y6 - g4dDVol4f1 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * g4dDDihY1 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioFirst_y2 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * g4dDDihY2 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioFirst_y3 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (g4dDVolY3 y1 y2 y3 y4 y5 y6 - g4dDVol4f3 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * g4dDDihY3 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioFirst_y4 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (g4dDVolY4 y1 y2 y3 y4 y5 y6 - g4dDVol4f4 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * g4dDDihY4 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioFirst_y5 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (g4dDVolY5 y1 y2 y3 y4 y5 y6 - g4dDVol4f5 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * g4dDDihY5 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioFirst_y6 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (g4dDVolY6 y1 y2 y3 y4 y5 y6 - g4dDVol4f6 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * g4dDDihY6 y1 y2 y3 y4 y5 y6

noncomputable def ztgDTrioSecond_y1 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (ztgVolY2_y1 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_1 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * ztgDihY2_y1 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioSecond_y2 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (ztgVolY2_y2 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_2 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * ztgDihY2_y2 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioSecond_y3 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (ztgVolY2_y3 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_3 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * ztgDihY2_y3 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioSecond_y4 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (ztgVolY2_y4 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_4 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * ztgDihY2_y4 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioSecond_y5 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (ztgVolY2_y5 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_5 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * ztgDihY2_y5 y1 y2 y3 y4 y5 y6
noncomputable def ztgDTrioSecond_y6 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (ztgVolY2_y6 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_6 y1 y2 y3 y4 y5 y6 L) / 2 -
    bSpine5 * ztgDihY2_y6 y1 y2 y3 y4 y5 y6

/-! ## 3. Bridge to the `g4cp` closed forms -/

theorem ztg_g4cpCurv1_eq (y1 y2 y3 y4 y5 y6 L : ℝ) :
    g4cpCurv1 y1 y2 y3 y4 y5 y6 L = ztgVolY2_y1 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_1 y1 y2 y3 y4 y5 y6 L := by
  unfold g4cpCurv1 g4cpV2_1 g4cpS2_1 g4cpD2_1 ztgVolY2_y1 ztgDVol4f2_1
    ztgDSolY2_1 ztgDSolY2_4
  ring
theorem ztg_g4cpCurv2_eq (y1 y2 y3 y4 y5 y6 L : ℝ) :
    g4cpCurv2 y1 y2 y3 y4 y5 y6 L = ztgVolY2_y2 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_2 y1 y2 y3 y4 y5 y6 L := by
  unfold g4cpCurv2 g4cpV2_2 g4cpS2_2 g4cpD2_2 ztgVolY2_y2 ztgDVol4f2_2
    ztgDSolY2_2 ztgDSolY2_5
  ring
theorem ztg_g4cpCurv3_eq (y1 y2 y3 y4 y5 y6 L : ℝ) :
    g4cpCurv3 y1 y2 y3 y4 y5 y6 L = ztgVolY2_y3 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_3 y1 y2 y3 y4 y5 y6 L := by
  unfold g4cpCurv3 g4cpV2_3 g4cpS2_3 g4cpD2_3 ztgVolY2_y3 ztgDVol4f2_3
    ztgDSolY2_3 ztgDSolY2_6
  ring
theorem ztg_g4cpCurv4_eq (y1 y2 y3 y4 y5 y6 L : ℝ) :
    g4cpCurv4 y1 y2 y3 y4 y5 y6 L = ztgVolY2_y4 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_4 y1 y2 y3 y4 y5 y6 L := by
  unfold g4cpCurv4 g4cpV2_4 g4cpS2_4 g4cpD2_4 ztgVolY2_y4 ztgDVol4f2_4
    ztgDSolY2_4 ztgDSolY2_1
  ring
theorem ztg_g4cpCurv5_eq (y1 y2 y3 y4 y5 y6 L : ℝ) :
    g4cpCurv5 y1 y2 y3 y4 y5 y6 L = ztgVolY2_y5 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_5 y1 y2 y3 y4 y5 y6 L := by
  unfold g4cpCurv5 g4cpV2_5 g4cpS2_5 g4cpD2_5 ztgVolY2_y5 ztgDVol4f2_5
    ztgDSolY2_5 ztgDSolY2_2
  ring
theorem ztg_g4cpCurv6_eq (y1 y2 y3 y4 y5 y6 L : ℝ) :
    g4cpCurv6 y1 y2 y3 y4 y5 y6 L = ztgVolY2_y6 y1 y2 y3 y4 y5 y6 - ztgDVol4f2_6 y1 y2 y3 y4 y5 y6 L := by
  unfold g4cpCurv6 g4cpV2_6 g4cpS2_6 g4cpD2_6 ztgVolY2_y6 ztgDVol4f2_6
    ztgDSolY2_6 ztgDSolY2_3
  ring

/-! ## 4. `HasDerivAt` of the slices -/

theorem ztg_mainTrio_hasDerivAt_y1 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt (fun t => ztgMain 1 0 0 0 t y2 y3 y4 y5 y6) (ztgDTrioFirst_y1 y1 y2 y3 y4 y5 y6 L) y1 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg := gamma4fgcy_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 L
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd hf
  have hdih := dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have h := ((hg.div_const 2).sub (hdih.const_mul bSpine5)).sub_const aSpine5
  have hfun : (fun t => ztgMain 1 0 0 0 t y2 y3 y4 y5 y6) =
      fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun / 2 - bSpine5 * dihY t y2 y3 y4 y5 y6 - aSpine5 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  simpa only [Pi.sub_apply, ztgDTrioFirst_y1] using h
theorem ztg_mainTrio_hasDerivAt_y2 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt (fun t => ztgMain 1 0 0 0 y1 t y3 y4 y5 y6) (ztgDTrioFirst_y2 y1 y2 y3 y4 y5 y6 L) y2 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg := gamma4fgcy_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 L
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd hf
  have hdih := dihY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have h := ((hg.div_const 2).sub (hdih.const_mul bSpine5)).sub_const aSpine5
  have hfun : (fun t => ztgMain 1 0 0 0 y1 t y3 y4 y5 y6) =
      fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun / 2 - bSpine5 * dihY y1 t y3 y4 y5 y6 - aSpine5 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  simpa only [Pi.sub_apply, ztgDTrioFirst_y2] using h
theorem ztg_mainTrio_hasDerivAt_y3 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt (fun t => ztgMain 1 0 0 0 y1 y2 t y4 y5 y6) (ztgDTrioFirst_y3 y1 y2 y3 y4 y5 y6 L) y3 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg := gamma4fgcy_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 L
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd hf
  have hdih := dihY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have h := ((hg.div_const 2).sub (hdih.const_mul bSpine5)).sub_const aSpine5
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 t y4 y5 y6) =
      fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun / 2 - bSpine5 * dihY y1 y2 t y4 y5 y6 - aSpine5 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  simpa only [Pi.sub_apply, ztgDTrioFirst_y3] using h
theorem ztg_mainTrio_hasDerivAt_y4 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt (fun t => ztgMain 1 0 0 0 y1 y2 y3 t y5 y6) (ztgDTrioFirst_y4 y1 y2 y3 y4 y5 y6 L) y4 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg := gamma4fgcy_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 L
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd hf
  have hdih := dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have h := ((hg.div_const 2).sub (hdih.const_mul bSpine5)).sub_const aSpine5
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 y3 t y5 y6) =
      fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun / 2 - bSpine5 * dihY y1 y2 y3 t y5 y6 - aSpine5 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  simpa only [Pi.sub_apply, ztgDTrioFirst_y4] using h
theorem ztg_mainTrio_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 t y6) (ztgDTrioFirst_y5 y1 y2 y3 y4 y5 y6 L) y5 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg := gamma4fgcy_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 L
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd hf
  have hdih := dihY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have h := ((hg.div_const 2).sub (hdih.const_mul bSpine5)).sub_const aSpine5
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 t y6) =
      fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun / 2 - bSpine5 * dihY y1 y2 y3 y4 t y6 - aSpine5 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  simpa only [Pi.sub_apply, ztgDTrioFirst_y5] using h
theorem ztg_mainTrio_hasDerivAt_y6 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 y5 t) (ztgDTrioFirst_y6 y1 y2 y3 y4 y5 y6 L) y6 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg := gamma4fgcy_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 L
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd hf
  have hdih := dihY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have h := ((hg.div_const 2).sub (hdih.const_mul bSpine5)).sub_const aSpine5
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 y5 t) =
      fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun / 2 - bSpine5 * dihY y1 y2 y3 y4 y5 t - aSpine5 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  simpa only [Pi.sub_apply, ztgDTrioFirst_y6] using h

/-! ## 5. `HasDerivAt2` of the slices -/

theorem ztg_mainTrio_hasDerivAt2_y1 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt (fun t => ztgDTrioFirst_y1 t y2 y3 y4 y5 y6 L)
      (ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 L) y1 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg2 := g4cp_hasDerivAt2_y1 y1 y2 y3 y4 y5 y6 L
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hd hf
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    g4cp_upsX_sq_pos (b := y2) (c := y6) h1 h1' h2 h2' h6 h6'
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    g4cp_upsX_sq_pos (b := y3) (c := y5) h1 h1' h3 h3' h5 h5'
  have hdih2 := ztg_dihY_hasDerivAt2_y1 y1 y2 y3 y4 y5 y6 (by linarith) hd hu126 hu135
  have h := (hg2.div_const 2).sub (hdih2.const_mul bSpine5)
  rw [ztg_g4cpCurv1_eq] at h
  exact h
theorem ztg_mainTrio_hasDerivAt2_y2 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt (fun t => ztgDTrioFirst_y2 y1 t y3 y4 y5 y6 L)
      (ztgDTrioSecond_y2 y1 y2 y3 y4 y5 y6 L) y2 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg2 := g4cp_hasDerivAt2_y2 y1 y2 y3 y4 y5 y6 L
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hd hf
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    g4cp_upsX_sq_pos (b := y2) (c := y6) h1 h1' h2 h2' h6 h6'
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    g4cp_upsX_sq_pos (b := y3) (c := y5) h1 h1' h3 h3' h5 h5'
  have hdih2 := ztg_dihY_hasDerivAt2_y2 y1 y2 y3 y4 y5 y6 (by linarith) hd hu126 hu135
  have h := (hg2.div_const 2).sub (hdih2.const_mul bSpine5)
  rw [ztg_g4cpCurv2_eq] at h
  exact h
theorem ztg_mainTrio_hasDerivAt2_y3 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt (fun t => ztgDTrioFirst_y3 y1 y2 t y4 y5 y6 L)
      (ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 L) y3 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg2 := g4cp_hasDerivAt2_y3 y1 y2 y3 y4 y5 y6 L
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hd hf
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    g4cp_upsX_sq_pos (b := y2) (c := y6) h1 h1' h2 h2' h6 h6'
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    g4cp_upsX_sq_pos (b := y3) (c := y5) h1 h1' h3 h3' h5 h5'
  have hdih2 := ztg_dihY_hasDerivAt2_y3 y1 y2 y3 y4 y5 y6 (by linarith) hd hu126 hu135
  have h := (hg2.div_const 2).sub (hdih2.const_mul bSpine5)
  rw [ztg_g4cpCurv3_eq] at h
  exact h
theorem ztg_mainTrio_hasDerivAt2_y4 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt (fun t => ztgDTrioFirst_y4 y1 y2 y3 t y5 y6 L)
      (ztgDTrioSecond_y4 y1 y2 y3 y4 y5 y6 L) y4 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg2 := g4cp_hasDerivAt2_y4 y1 y2 y3 y4 y5 y6 L
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hd hf
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    g4cp_upsX_sq_pos (b := y2) (c := y6) h1 h1' h2 h2' h6 h6'
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    g4cp_upsX_sq_pos (b := y3) (c := y5) h1 h1' h3 h3' h5 h5'
  have hdih2 := ztg_dihY_hasDerivAt2_y4 y1 y2 y3 y4 y5 y6 (by linarith) hd hu126 hu135
  have h := (hg2.div_const 2).sub (hdih2.const_mul bSpine5)
  rw [ztg_g4cpCurv4_eq] at h
  exact h
theorem ztg_mainTrio_hasDerivAt2_y5 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt (fun t => ztgDTrioFirst_y5 y1 y2 y3 y4 t y6 L)
      (ztgDTrioSecond_y5 y1 y2 y3 y4 y5 y6 L) y5 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg2 := g4cp_hasDerivAt2_y5 y1 y2 y3 y4 y5 y6 L
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hd hf
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    g4cp_upsX_sq_pos (b := y2) (c := y6) h1 h1' h2 h2' h6 h6'
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    g4cp_upsX_sq_pos (b := y3) (c := y5) h1 h1' h3 h3' h5 h5'
  have hdih2 := ztg_dihY_hasDerivAt2_y5 y1 y2 y3 y4 y5 y6 (by linarith) hd hu126 hu135
  have h := (hg2.div_const 2).sub (hdih2.const_mul bSpine5)
  rw [ztg_g4cpCurv5_eq] at h
  exact h
theorem ztg_mainTrio_hasDerivAt2_y6 {y1 y2 y3 y4 y5 y6 L : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) (hf : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt (fun t => ztgDTrioFirst_y6 y1 y2 y3 y4 y5 t L)
      (ztgDTrioSecond_y6 y1 y2 y3 y4 y5 y6 L) y6 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hg2 := g4cp_hasDerivAt2_y6 y1 y2 y3 y4 y5 y6 L
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hd hf
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    g4cp_upsX_sq_pos (b := y2) (c := y6) h1 h1' h2 h2' h6 h6'
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    g4cp_upsX_sq_pos (b := y3) (c := y5) h1 h1' h3 h3' h5 h5'
  have hdih2 := ztg_dihY_hasDerivAt2_y6 y1 y2 y3 y4 y5 y6 (by linarith) hd hu126 hu135
  have h := (hg2.div_const 2).sub (hdih2.const_mul bSpine5)
  rw [ztg_g4cpCurv6_eq] at h
  exact h

/-! ## 6. Continuity of the slices -/

theorem ztg_mainTrio_continuousAt_y1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    ContinuousAt (fun t => ztgMain 1 0 0 0 t y2 y3 y4 y5 y6) y1 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hu := ztg_main_continuousAt_y1 y1 y2 y3 y4 y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd
  have hdh := ztg_continuousAt_dihY_y1 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have hfun : (fun t => ztgMain 1 0 0 0 t y2 y3 y4 y5 y6) =
      fun t => (ztgMain 0 0 0 0 t y2 y3 y4 y5 y6 - aSpine5 - bSpine5 * dihY t y2 y3 y4 y5 y6) / 2 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  exact ((hu.sub_const aSpine5).sub (hdh.const_mul bSpine5)).div_const 2
theorem ztg_mainTrio_continuousAt_y2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    ContinuousAt (fun t => ztgMain 1 0 0 0 y1 t y3 y4 y5 y6) y2 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hu := ztg_main_continuousAt_y2 y1 y2 y3 y4 y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd
  have hdh := ztg_continuousAt_dihY_y2 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have hfun : (fun t => ztgMain 1 0 0 0 y1 t y3 y4 y5 y6) =
      fun t => (ztgMain 0 0 0 0 y1 t y3 y4 y5 y6 - aSpine5 - bSpine5 * dihY y1 t y3 y4 y5 y6) / 2 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  exact ((hu.sub_const aSpine5).sub (hdh.const_mul bSpine5)).div_const 2
theorem ztg_mainTrio_continuousAt_y3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    ContinuousAt (fun t => ztgMain 1 0 0 0 y1 y2 t y4 y5 y6) y3 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hu := ztg_main_continuousAt_y3 y1 y2 y3 y4 y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd
  have hdh := ztg_continuousAt_dihY_y3 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 t y4 y5 y6) =
      fun t => (ztgMain 0 0 0 0 y1 y2 t y4 y5 y6 - aSpine5 - bSpine5 * dihY y1 y2 t y4 y5 y6) / 2 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  exact ((hu.sub_const aSpine5).sub (hdh.const_mul bSpine5)).div_const 2
theorem ztg_mainTrio_continuousAt_y4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    ContinuousAt (fun t => ztgMain 1 0 0 0 y1 y2 y3 t y5 y6) y4 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hu := ztg_main_continuousAt_y4 y1 y2 y3 y4 y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd
  have hdh := ztg_continuousAt_dihY_y4 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 y3 t y5 y6) =
      fun t => (ztgMain 0 0 0 0 y1 y2 y3 t y5 y6 - aSpine5 - bSpine5 * dihY y1 y2 y3 t y5 y6) / 2 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  exact ((hu.sub_const aSpine5).sub (hdh.const_mul bSpine5)).div_const 2
theorem ztg_mainTrio_continuousAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    ContinuousAt (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 t y6) y5 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hu := ztg_main_continuousAt_y5 y1 y2 y3 y4 y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd
  have hdh := ztg_continuousAt_dihY_y5 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 t y6) =
      fun t => (ztgMain 0 0 0 0 y1 y2 y3 y4 t y6 - aSpine5 - bSpine5 * dihY y1 y2 y3 y4 t y6) / 2 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  exact ((hu.sub_const aSpine5).sub (hdh.const_mul bSpine5)).div_const 2
theorem ztg_mainTrio_continuousAt_y6 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6) :
    ContinuousAt (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 y5 t) y6 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := ztgTrio_box_brackets hy
  have hd := ztgTrio1000_deltaY_pos hy
  have hu := ztg_main_continuousAt_y6 y1 y2 y3 y4 y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hd
  have hdh := ztg_continuousAt_dihY_y6 y1 y2 y3 y4 y5 y6 (by linarith) hd
  have hfun : (fun t => ztgMain 1 0 0 0 y1 y2 y3 y4 y5 t) =
      fun t => (ztgMain 0 0 0 0 y1 y2 y3 y4 y5 t - aSpine5 - bSpine5 * dihY y1 y2 y3 y4 y5 t) / 2 := by
    funext t
    simp [ztgMain, ztgW, ztgM, bankGenMid]
    ring
  rw [hfun]
  exact ((hu.sub_const aSpine5).sub (hdh.const_mul bSpine5)).div_const 2

/-! ## 7. Axiom audit -/

#print axioms ztgTrio_box_brackets
#print axioms ztg_mainTrio_continuousAt_y1
#print axioms ztg_mainTrio_continuousAt_y2
#print axioms ztg_mainTrio_continuousAt_y3
#print axioms ztg_mainTrio_continuousAt_y4
#print axioms ztg_mainTrio_continuousAt_y5
#print axioms ztg_mainTrio_continuousAt_y6
#print axioms ztg_g4cpCurv1_eq
#print axioms ztg_mainTrio_hasDerivAt_y1
#print axioms ztg_mainTrio_hasDerivAt2_y1
#print axioms ztg_mainTrio_hasDerivAt_y2
#print axioms ztg_mainTrio_hasDerivAt2_y2
#print axioms ztg_mainTrio_hasDerivAt_y3
#print axioms ztg_mainTrio_hasDerivAt2_y3
#print axioms ztg_mainTrio_hasDerivAt_y4
#print axioms ztg_mainTrio_hasDerivAt2_y4
#print axioms ztg_mainTrio_hasDerivAt_y5
#print axioms ztg_mainTrio_hasDerivAt2_y5
#print axioms ztg_mainTrio_hasDerivAt_y6
#print axioms ztg_mainTrio_hasDerivAt2_y6

end Kepler.Text
