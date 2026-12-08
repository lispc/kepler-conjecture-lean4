/-
  Kepler.Text.LP.GeoCore.LpDihBridge — the geo↔y-space bridges of the U1
  port (CK2a), lane `lp-u1-geoport-w1` (2026-12-08).

  HOL `lp_ineqs_proofs.vhl`'s `eq_ths` kit, re-exported publicly for the
  family supply (the originals are `private` in TameLp Part01):

  * `sigmaFan_mem_dart1` — σ-image of a dart is a dart
    (`wk_sigma_mem_dart1`, public re-proof);
  * `azimDart_eq_dihV` — `azim_dart = dihV 0 v w (σ v w)` under
    `FAN + FullySurrounded` (`wk_azimDart_eq_dihV`, public re-proof);
  * `dihV_eq_dihY_of_fan` — `dihV = dih_y` of the squared-length box
    (`DIHV_EQ_DIH_Y_4PT_B` at the fan's non-collinear darts);
  * `azimDart_eq_dihY` — **the HOL `azim_fan_eq_dih_y` shape**
    (lp_ineqs_proofs.vhl:1663): `azim_dart = dih_y (y1..y6)`;
  * `ly_eq_lmfun` / `sol0_pos` — the `ly`-band arithmetic;
  * `rhazimFan_eq_rhazim` — **the HOL `rhazim_fan_eq_rhazim` shape**
    (vhl:1670).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; axiom probes at
  the bottom.
-/
import Kepler.Text.LP.GeoCore.LpGeoPoint
import Kepler.Text.LocalAuto38Bridge

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.DihBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs

/-! ## §1 σ-membership and `azim_dart = dihV` -/

/-- dart1 上的 σ 像点仍是 dart1（`wk_sigma_mem_dart1` 公开重证）。 -/
theorem sigmaFan_mem_dart1 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := by
  have hmemV := FAN_in_setOfEdge 0 V E v w hfan hd
  have hs : sigmaFan 0 V E v w ∈ setOfEdge v V E :=
    sigma_fan_in_setOfEdge hfan hmemV.2.2.1
  exact (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr hs

/-- HOL `azim_dart_eq_dihV`（lp_ineqs_proofs:1096）：`FullySurrounded` 下
dart 方位角即二面角（`wk_azimDart_eq_dihV` 公开重证）。 -/
theorem azimDart_eq_dihV {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) = dihV 0 v w (sigmaFan 0 V E v w) := by
  have hπ : azimDart V E (v, w) < Real.pi := hfs (v, w) (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge v V E).ncard > 1
  · have hbr : azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
      show (if (v : V3) = w then (2 : ℝ) * Real.pi
        else if (setOfEdge v V E).ncard > 1
          then azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi)
        = azim 0 v w (sigmaFan 0 V E v w)
      rw [if_neg (edge_ne_of_fan hfan hd), if_pos hnc]
    rw [hbr] at hπ
    have hncol1 : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} hd
    have hd' : (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := sigmaFan_mem_dart1 hfan hd
    have hncol2 : ¬ Collinear3 0 v (sigmaFan 0 V E v w) :=
      hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} hd'
    rw [hbr, azim_dihv_same hncol1 hncol2 hπ]
  · have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      show (if (v : V3) = w then (2 : ℝ) * Real.pi
        else if (setOfEdge v V E).ncard > 1
          then azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi)
        = (2 : ℝ) * Real.pi
      rw [if_neg (edge_ne_of_fan hfan hd),
        if_neg (by omega : ¬ (setOfEdge v V E).ncard > 1)]
    rw [h2pi] at hπ
    linarith [Real.pi_pos]

/-- `dihV = dih_y` at the fan's non-collinear darts（`DIHV_EQ_DIH_Y_4PT_B`
的直接实例化）。 -/
theorem dihV_eq_dihY_of_fan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    dihV 0 v w (sigmaFan 0 V E v w) =
      dihY ‖v‖ ‖w‖ ‖sigmaFan 0 V E v w‖ (dist w (sigmaFan 0 V E v w))
        (dist v (sigmaFan 0 V E v w)) (dist v w) := by
  have hncol1 : ¬ Collinear ℝ ({0, v, w} : Set V3) := hfan.2.2.2.2.1 {v, w} hd
  have hd' : (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := sigmaFan_mem_dart1 hfan hd
  have hncol2 : ¬ Collinear ℝ ({0, v, sigmaFan 0 V E v w} : Set V3) :=
    hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} hd'
  have hmain := DIHV_EQ_DIH_Y_4PT_B 0 v w (sigmaFan 0 V E v w) hncol1 hncol2
  rw [hmain]
  simp only [dist_zero_left]

/-- **HOL `azim_fan_eq_dih_y`（lp_ineqs_proofs.vhl:1663）**：
`azim_dart (V,E) d = dih_y (y1_fan d) … (y6_fan d)`。 -/
theorem azimDart_eq_dihY {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) =
      dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  rw [azimDart_eq_dihV hfan hfs hd, dihV_eq_dihY_of_fan hfan hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq hfan hd
  rw [h1, h2, h3, h4, h5, h6]

/-! ## §2 `ly`-band arithmetic and `sol0 > 0` -/

/-- `0 < sol0`（`p6g_sol0_pos` 公开重证：`3·arccos(1/3) − π > 0`）。 -/
theorem sol0_pos : (0 : ℝ) < sol0 := by
  have h1 : Real.arccos (1/3) > Real.pi / 3 := by
    have hlt := Real.arccos_lt_arccos (x := Real.cos (Real.pi / 3)) (y := 1/3)
      (by rw [Real.cos_pi_div_three]; norm_num)
      (by rw [Real.cos_pi_div_three]; norm_num)
      (by norm_num)
    rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hlt
  unfold sol0
  linarith

/-- `lpConst1 = sol0 / π ≥ 0`。 -/
theorem lpConst1_nonneg : 0 ≤ lpConst1 :=
  div_nonneg (le_of_lt sol0_pos) (le_of_lt Real.pi_pos)

/-- `lmfun t ≤ 1` for `t ≥ 1`（`h0 = 1.26` 支内 `(h0−t)/(h0−1) ≤ 1`）。 -/
theorem lmfun_le_one {t : ℝ} (ht : 1 ≤ t) : lmfun t ≤ 1 := by
  unfold lmfun
  split
  · rename_i hle
    have hh0 : (0 : ℝ) < h0 - 1 := by
      have : h0 = 1.26 := rfl
      norm_num [this]
    rw [div_le_iff hh0]
    have : h0 = 1.26 := rfl
    nlinarith
  · norm_num

/-- `ly y = lmfun (y/2)` on the band `[2, 2·h0]`（`ly` 的线性支与
`lmfun` 的带内支一致；两常数均为 `h0 = 1.26` 的展开）。 -/
theorem ly_eq_lmfun {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 2 * h0) : ly y = lmfun (y / 2) := by
  have hh0 : h0 = 1.26 := rfl
  unfold ly lmfun
  rw [if_pos (by rw [hh0]; linarith)]
  rw [hh0]
  have hden : (2.52 : ℝ) - 2 = 0.52 := by norm_num
  rw [hden]
  field_simp
  ring

/-- **HOL `rhazim_fan_eq_rhazim`（lp_ineqs_proofs.vhl:1670）**：
`rhazim_fan (V,E) d = rhazim (y1_fan d) … (y6_fan d)`（abs 系数在带内非负
冗余；`h_dart = y1/2` 由 `ly_eq_lmfun` 落带）。 -/
theorem rhazimFan_eq_rhazim {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    lprhazimFan V E (v, w) =
      rhazim (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq hfan hd
  have hmemV : v ∈ V := (dart1OfFan_fst_snd_mem hfan hd).1
  have hb := yk_norm_v hsub hmemV
  have hly : ly ‖v‖ = lmfun (‖v‖ / 2) := ly_eq_lmfun hb
  have hL1 : lmfun (‖v‖ / 2) ≤ 1 := lmfun_le_one (by linarith [hb.1])
  have hinside : 0 ≤ 1 + lpConst1 * (1 - lmfun (‖v‖ / 2)) := by
    have h1' : 0 ≤ (1 : ℝ) - lmfun (‖v‖ / 2) := by linarith
    have h2' : 0 ≤ lpConst1 * (1 - lmfun (‖v‖ / 2)) :=
      mul_nonneg lpConst1_nonneg h1'
    linarith
  unfold lprhazimFan rhazim rhoICD
  rw [abs_of_nonneg hinside, azimDart_eq_dihY hfan hfs hd,
    h1, h2, h3, h4, h5, h6, ← hly]

/-! ## §3 Axiom probes -/

#print axioms sigmaFan_mem_dart1
#print axioms azimDart_eq_dihV
#print axioms dihV_eq_dihY_of_fan
#print axioms azimDart_eq_dihY
#print axioms sol0_pos
#print axioms lpConst1_nonneg
#print axioms lmfun_le_one
#print axioms ly_eq_lmfun
#print axioms rhazimFan_eq_rhazim

end Kepler.Text.LP.GeoCore.DihBridge
