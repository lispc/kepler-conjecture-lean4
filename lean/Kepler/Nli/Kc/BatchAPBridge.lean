/-
Kepler.Nli.Kc.BatchAPBridge — lane `lp-batchA-close-w2` (2026-12-09).

Per-dart bridge + node atoms discharging the 8 `NliKcblrqcSplit` Batch A debts
via the pre-built `KcArithKit` row templates (`kcRowR0_4_0/5_0/6_0/7_0`,
`kcRowFalse_3_0_3/4_0_2/6_0_1`, `kcRowTausum501`):

  * per-dart: `tauVEF_p2 (face y) = taum (yFan y)` (`dart3_tauFan_eq_taum`) and
    `azimDart y = dihY (yFan y)` (`azimDart_eq_dihY_clean` + `y4p_eq_y4`);
  * per-dart y-box bounds (Part02 `y*_lo/hi` kit);
  * node atoms from the Batch A LP debts (`StmtBridge.lpp1_proved` /
    `lpp2_proved` / `lpc501_proved` / `lpc502_proved`) via
    `mean_combo_of_forall` over the tri darts, plus the node-level case
    split for the case50 atom (`2.1771` bisection: witness dart via LP #125,
    all-≤-2.1771 via LP #124 + `anglesum_eq`);
  * `hTauR`/`hTauHi` from `Tame9aSupply` (`kcTau5_lo` / `kcTausumHi_std`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.KcArithKit
import Kepler.Nli.Kc.Tame9aSupply
import Kepler.Text.LP.GeoCore.LpGeoYBridge
import Kepler.Text.LP.GeoCore.LpGeoPoint
import Kepler.Text.LP.GeoCore.LpGeoOrbitSums
import Kepler.Text.TaylorSecond.NLI6.C3296257235.StmtBridge
import Kepler.Text.TaylorSecond.NLI6.C8519146937.StmtBridge
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.StmtBridge
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.StmtBridge

namespace Kepler.Nli.Kc.BatchAPBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Nli.KcArithKit
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.OrbitSums (lp_tau_estd)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. Per-dart bridges and y-box bounds -/

/-- Per-dart tau bridge: `tauVEF_p2 (face y) = taum (yFan y)` on a tri dart. -/
private theorem dart_tau_eq_taum (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) {y : V3 × V3}
    (hy : y ∈ dartsK 3 (kcH V hfan)) :
    tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
      = taum (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
          (y5Fan V (ESTD V) y) (y6Fan y) := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hnn := ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y hy
  have h1 := dart3_tauFan_eq_taum hfan hfs hsub hy hnn
  have h2 : tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
      = Kepler.Text.LP.GeoCore.Point.lptauFan V (ESTD V) ((kcH V hfan).face y) := by
    unfold Kepler.Text.LP.GeoCore.Point.lptauFan
    rw [abs_of_nonneg hnn]
  rw [h2]
  exact h1

/-- Per-dart azim bridge: `azimDart y = dihY (yFan y)` on a tri dart. -/
private theorem dart_azim_eq_dihY (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) (hy3 : y ∈ dartsK 3 (kcH V hfan)) :
    azimDart V (ESTD V) y
      = dihY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
          (y5Fan V (ESTD V) y) (y6Fan y) := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have haz := azimDart_eq_dihY_clean hfan hfs hy1
  rw [haz, y4p_eq_y4 hfan hy3]

/-- The y-box `[2, 2.52]^6` bounds for a dart's fan coordinates. -/
private theorem ybox6 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) :
    ((2 : ℝ) ≤ y1Fan y ∧ y1Fan y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y2Fan y ∧ y2Fan y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y3Fan V (ESTD V) y ∧ y3Fan V (ESTD V) y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y5Fan V (ESTD V) y ∧ y5Fan V (ESTD V) y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y6Fan y ∧ y6Fan y ≤ (2.52 : ℝ)) := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hE : ESTD V = ESTD V := rfl
  have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact ⟨⟨by linarith [y1_lo hfan hsub hy1], by linarith [y1_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y2_lo hfan hsub hy1], by linarith [y2_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y3_lo hfan hsub hy1], by linarith [y3_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y4_lo hfan hpack hy1], by linarith [y4_hi_std2 hfan hE hy1, hh0]⟩,
    ⟨by linarith [y5_lo hfan hpack hy1], by linarith [y5_hi_std2 hfan hE hy1, hh0]⟩,
    ⟨by linarith [y6_lo hfan hpack hy1], by linarith [y6_hi_std2 hE hy1, hh0]⟩⟩

/-- `setSum s f ≥ f y0` when `f` is pointwise nonnegative on the finite set `s`. -/
private theorem setSum_ge_single {α : Type*} [DecidableEq α] {s : Set α} {f : α → ℝ}
    (hs : s.Finite) {y0 : α} (hy0 : y0 ∈ s) (hge : ∀ y ∈ s, 0 ≤ f y) :
    f y0 ≤ setSum s f := by
  rw [setSum, dif_pos hs]
  have hmem : y0 ∈ hs.toFinset := (Set.Finite.mem_toFinset hs).mpr hy0
  have hsplit := Finset.sum_erase_add hs.toFinset f hmem
  have hrest : ∀ y ∈ hs.toFinset.erase y0, 0 ≤ f y := by
    intro y hy
    exact hge y ((Set.Finite.mem_toFinset hs).mp (Finset.mem_erase.mp hy).2)
  have hnn : 0 ≤ ∑ y ∈ hs.toFinset.erase y0, f y := Finset.sum_nonneg hrest
  linarith

/-- Bridge the kit's `2`-literal y-bounds to the `2.0`-literal form of the
StmtBridge exit statements. -/
private theorem up02 {y : ℝ} (h : (2 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ)) :
    (2.0 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ) := ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ## 2. Node atoms from the Batch A LP debts -/

/-- The p1 node atom (`a = 0.626, b = −0.77`): `0.77 ≤ kcTau3 + 0.626·kcAzim3`. -/
theorem kcAtomP1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (p q r : ℕ) (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hp : 0 < p) :
    (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hfins := triDarts_finite (kcH V hfan) d
  have hns : (triDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN3]; omega
  have h626 : ((626 : ℝ) / 1000) = 0.626 := by norm_num
  have hper : ∀ y ∈ triDarts (kcH V hfan) d,
      0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
        + ((626 : ℝ) / 1000) * azimDart V (ESTD V) y + (-0.77 : ℝ) := by
    intro y hy
    have hyk : y ∈ dartsK 3 (kcH V hfan) :=
      ⟨node_mem_darts (kcH V hfan) hHd hy.1, hy.2⟩
    have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem hyk.1
    have htau := dart_tau_eq_taum hmain V hfan hc hyk
    have haz := dart_azim_eq_dihY V hfan hc hyd1 hyk
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6 hmain V hfan hc hyd1
    have hlp := Kepler.Text.TaylorSecond.NLI6.C3296257235.lpp1_proved
      (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
      (y5Fan V (ESTD V) y) (y6Fan y) (up02 b1) (up02 b2) (up02 b3) (up02 b4) (up02 b5) (up02 b6)
    rw [htau, haz]
    linarith
  have hcombo := mean_combo_of_forall V hfan (triDarts (kcH V hfan) d)
    ((626 : ℝ) / 1000) (-0.77) hfins hns hper
  rw [h626] at hcombo
  unfold kcTau3 kcAzim3
  linarith

/-- The p2 node atom (`a = −0.259, b = 0.32`): `−0.32 ≤ kcTau3 − 0.259·kcAzim3`. -/
theorem kcAtomP2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (p q r : ℕ) (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hp : 0 < p) :
    (-0.32 : ℝ) ≤ kcTau3 V hfan d - 0.259 * kcAzim3 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hfins := triDarts_finite (kcH V hfan) d
  have hns : (triDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN3]; omega
  have hconv1 : ((-259 : ℝ) / 1000) = -0.259 := by norm_num
  have hconv2 : ((8 : ℝ) / 25) = 0.32 := by norm_num
  have hper : ∀ y ∈ triDarts (kcH V hfan) d,
      0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
        + ((-259 : ℝ) / 1000) * azimDart V (ESTD V) y + ((8 : ℝ) / 25) := by
    intro y hy
    have hyk : y ∈ dartsK 3 (kcH V hfan) :=
      ⟨node_mem_darts (kcH V hfan) hHd hy.1, hy.2⟩
    have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem hyk.1
    have htau := dart_tau_eq_taum hmain V hfan hc hyk
    have haz := dart_azim_eq_dihY V hfan hc hyd1 hyk
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6 hmain V hfan hc hyd1
    have hlp := Kepler.Text.TaylorSecond.NLI6.C8519146937.lpp2_proved
      (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
      (y5Fan V (ESTD V) y) (y6Fan y) (up02 b1) (up02 b2) (up02 b3) (up02 b4) (up02 b5) (up02 b6)
    rw [htau, haz]
    linarith
  have hcombo := mean_combo_of_forall V hfan (triDarts (kcH V hfan) d)
    ((-259 : ℝ) / 1000) ((8 : ℝ) / 25) hfins hns hper
  rw [hconv1, hconv2] at hcombo
  unfold kcTau3 kcAzim3
  linarith

/-- The case50 node atom: `0.04 ≤ 5·kcTau3` — node-level `2.1771` bisection.
Case A: some dart has `y4 > 2.1771` → LP #125 (`c50_1`) at the witness dart with
the other tau terms nonnegative (`lp_tau_estd`). Case B: all darts ≤ 2.1771 →
LP #124 (`c50_2`) per dart via `mean_combo_of_forall` with `a = −0.312` and the
exact identity `5·kcAzim3 = 2π` (`anglesum_eq`). -/
theorem kcAtomCase50 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 0, 0)) :
    (0.04 : ℝ) ≤ 5 * kcTau3 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN3 := triDarts_ncard_eq V hfan hc hd 5 0 0 htype
  have hfins := triDarts_finite (kcH V hfan) d
  have hns : (triDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN3]; omega
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have htauNN : ∀ f ∈ (kcH V hfan).faceSet, 0 ≤ tauVEF_p2 V (ESTD V) f :=
    lp_tau_estd hlpfan hc hmain
  by_cases hex : ∃ y ∈ triDarts (kcH V hfan) d, (2.1771 : ℝ) < y4Fan V (ESTD V) y
  · -- Case A: witness dart via LP #125 (`c50_1`)
    obtain ⟨y0, hy0mem, hy0gt⟩ := hex
    have hy0k : y0 ∈ dartsK 3 (kcH V hfan) :=
      ⟨node_mem_darts (kcH V hfan) hHd hy0mem.1, hy0mem.2⟩
    have hy0d1 : y0 ∈ dart1OfFan V (ESTD V) := dartsTl_mem hy0k.1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6 hmain V hfan hc hy0d1
    have hb4 : (2.1771 : ℝ) ≤ y4Fan V (ESTD V) y0 := le_of_lt hy0gt
    have hlp := Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.lpc501_proved
      (y1Fan y0) (y2Fan y0) (y3Fan V (ESTD V) y0) (y4Fan V (ESTD V) y0)
      (y5Fan V (ESTD V) y0) (y6Fan y0) b1 b2 b3 ⟨hb4, b4.2⟩ b5 b6
    have htau0 := dart_tau_eq_taum hmain V hfan hc hy0k
    rw [← htau0] at hlp
    -- Σ τ over tri darts ≥ τ(face y0) > 0.04; 5·kcTau3 = Σ τ (ncard = 5)
    have hmean : kcTau3 V hfan d
        = setSum (triDarts (kcH V hfan) d)
            (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
          / ((triDarts (kcH V hfan) d).ncard : ℝ) := rfl
    have hscal : 5 * kcTau3 V hfan d
        = setSum (triDarts (kcH V hfan) d)
            (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
      rw [hmean, hN3]
      ring
    have hge : tauVEF_p2 V (ESTD V) ((kcH V hfan).face y0)
        ≤ setSum (triDarts (kcH V hfan) d)
            (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) :=
      setSum_ge_single hfins hy0mem (fun y hy =>
        htauNN ((kcH V hfan).face y)
          (((kcH V hfan).mem_darts_iff_face_mem y).mp
            (node_mem_darts (kcH V hfan) hHd hy.1)))
    rw [hscal]
    linarith
  · -- Case B: all darts ≤ 2.1771 → LP #124 (`c50_2`) per dart + anglesum_eq
    push_neg at hex
    have hconv : ((-312 : ℝ) / 1000) = -0.312 := by norm_num
    have hb' : ((156 : ℝ) / 1250) * Real.pi - ((1 : ℝ) / 125)
        = 0.312 * (2 * Real.pi / 5) - 0.008 := by ring
    have hper : ∀ y ∈ triDarts (kcH V hfan) d,
        0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
          + ((-312 : ℝ) / 1000) * azimDart V (ESTD V) y
          + (((156 : ℝ) / 1250) * Real.pi - ((1 : ℝ) / 125)) := by
      intro y hy
      have hyk : y ∈ dartsK 3 (kcH V hfan) :=
        ⟨node_mem_darts (kcH V hfan) hHd hy.1, hy.2⟩
      have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem hyk.1
      have htau := dart_tau_eq_taum hmain V hfan hc hyk
      have haz := dart_azim_eq_dihY V hfan hc hyd1 hyk
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6 hmain V hfan hc hyd1
      have hb4 : (2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ (2.1771 : ℝ) :=
        ⟨b4.1, hex y hy⟩
      have hlp := Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.lpc502_proved
        (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) b1 b2 b3 hb4 b5 b6
      rw [htau, haz]
      linarith
    have hcombo := mean_combo_of_forall V hfan (triDarts (kcH V hfan) d)
      ((-312 : ℝ) / 1000) (((156 : ℝ) / 1250) * Real.pi - ((1 : ℝ) / 125)) hfins hns hper
    rw [hconv] at hcombo
    rw [hb'] at hcombo
    -- kcAzim3 = 2π/5 (anglesum_eq with (5,0,0))
    have hang := anglesum_eq V hfan hc d hd 5 0 0 htype
    have hscal : 5 * kcTau3 V hfan d
        = setSum (triDarts (kcH V hfan) d)
            (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
      have hmean : kcTau3 V hfan d
          = setSum (triDarts (kcH V hfan) d)
              (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
            / ((triDarts (kcH V hfan) d).ncard : ℝ) := rfl
      rw [hmean, hN3]
      ring
    have hscalaz : 5 * kcAzim3 V hfan d
        = setSum (triDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) := by
      rw [kcAzim3, hN3]
      ring
    have hsplit : (0.04 : ℝ) ≤ setSum (triDarts (kcH V hfan) d)
        (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
      have h2 : (5 : ℝ) * kcAzim3 V hfan d = 2 * Real.pi := by simpa using hang
      -- scale the mean combo by the tri-dart count 5, then kill the azim mass via
      -- the exact identity Σazim = 5·kcAzim3 = 2π (anglesum_eq)
      rw [hN3] at hcombo
      have h5x : (0 : ℝ) ≤ setSum (triDarts (kcH V hfan) d)
          (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
          + (-0.312 : ℝ) * setSum (triDarts (kcH V hfan) d)
              (fun y => azimDart V (ESTD V) y)
          + (5 : ℝ) * (((156 : ℝ) / 1250) * Real.pi - ((1 : ℝ) / 125)) := by
        linear_combination (5 : ℝ) * hcombo
      linarith [h5x, hscalaz, h2]
    rw [hscal]
    linarith

/-! ## 3. The 8 row discharges -/

/-- `NliKcblrqcSplit.nliKcblrqcR0_4_0` 的 Batch A 闭合。 -/
theorem kcR0_4_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 0, 0)) :
    bTame 4 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_4_0 hmain V hfan hc d hd htype
    (kcAtomP2 hmain V hfan hc d hd 4 0 0 htype (by omega))

/-- `NliKcblrqcSplit.nliKcblrqcR0_5_0` 的 Batch A 闭合（经 Case50Bridge 二分）。 -/
theorem kcR0_5_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 0, 0)) :
    bTame 5 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_5_0 hmain V hfan hc d hd htype (kcAtomCase50 hmain V hfan hc d hd htype)

/-- `NliKcblrqcSplit.nliKcblrqcR0_6_0` 的 Batch A 闭合。 -/
theorem kcR0_6_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (6, 0, 0)) :
    bTame 6 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_6_0 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 6 0 0 htype (by omega))

/-- `NliKcblrqcSplit.nliKcblrqcR0_7_0` 的 Batch A 闭合。 -/
theorem kcR0_7_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (7, 0, 0)) :
    bTame 7 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_7_0 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 7 0 0 htype (by omega))

/-- `NliKcblrqcSplit.nliKcblrqcFalse_3_0_3` 的 Batch A 闭合。 -/
theorem kcFalse_3_0_3 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 0, 3)) : False :=
  kcRowFalse_3_0_3 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 3 0 3 htype (by omega))
    (kcTau5_lo V hfan hc hmain d hd 3 0 3 htype (by norm_num))
    (kcTausumHi_std V hfan hc hmain d hd)

/-- `NliKcblrqcSplit.nliKcblrqcFalse_4_0_2` 的 Batch A 闭合。 -/
theorem kcFalse_4_0_2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 0, 2)) : False :=
  kcRowFalse_4_0_2 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 4 0 2 htype (by omega))
    (kcTau5_lo V hfan hc hmain d hd 4 0 2 htype (by norm_num))
    (kcTausumHi_std V hfan hc hmain d hd)

/-- `NliKcblrqcSplit.nliKcblrqcFalse_6_0_1` 的 Batch A 闭合。 -/
theorem kcFalse_6_0_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (6, 0, 1)) : False :=
  kcRowFalse_6_0_1 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 6 0 1 htype (by omega))
    (kcTau5_lo V hfan hc hmain d hd 6 0 1 htype (by norm_num))
    (kcTausumHi_std V hfan hc hmain d hd)

/-- `NliKcblrqcSplit.nliKcblrqcTausum501` 的 Batch A 闭合。 -/
theorem kcTausum501 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 0, 1)) :
    (0.6366 : ℝ) ≤ setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧
        f.ncard = 3} (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowTausum501 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 5 0 1 htype (by omega))

#print axioms kcR0_4_0
#print axioms kcR0_5_0
#print axioms kcR0_6_0
#print axioms kcR0_7_0
#print axioms kcFalse_3_0_3
#print axioms kcFalse_4_0_2
#print axioms kcFalse_6_0_1
#print axioms kcTausum501

end Kepler.Nli.Kc.BatchAPBridge
