/-
Kepler.Text.Local.LA35.PlaneMissOrtho — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.PlaneMissRungs

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## planemiss10 rungs (lkgrqui-planemiss10-w3, 2026-10-28)

The coplanar-triple squeeze endgame.  Three distinct axis-orthogonal annulus
points with all pairwise chords in `[2, cstab]` are contradictory: the three
azimuthal arcs around the axis sum to `2π`, each arc lands in
`[0, β] ∪ [2π-β, 2π]` with `β := arccos(-10601/80000) < 2π/3` (so at most one
"far" arc exists), and against the chord-`≥2` radius pinch the far-arc branch
collides with `dist ≤ cstab`.  This is the closed core of the root's step (i):
the blocked/same-side branch of the d = 2 squeeze needs no orientation data.
Insertion point: after `pmAzimOrthoGapGe_p35`, before the
`pmPlaneCrowding_p35` docstring. -/

/-- (pm10) **Far-arc split**: an axis-orthogonal annulus pair at chord
`≤ cstab` has its directed azimuth on one of the two near arcs:
`azim ≤ β` or `2π − azim ≤ β` where `β := arccos(−10601/80000) < 2π/3`. -/
theorem pmOrthoTriFarSplit_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : dist x y ≤ cstab) :
    azim 0 ax x y ≤ Real.arccos (-(10601 / 80000)) ∨
      2 * Real.pi - azim 0 ax x y ≤ Real.arccos (-(10601 / 80000)) := by
  have hcos := pmAzimOrthoFarCos_p35 hax0 hx0 hy0 hncx hncy hXX hYY hx2 hxa hy2 hya hd
  have h0 : (0:ℝ) ≤ azim 0 ax x y := azim_nonneg 0 ax x y
  rcases lt_or_ge Real.pi (azim 0 ax x y) with hgt | hle
  · refine Or.inr ?_
    have h2pi : azim 0 ax x y < 2 * Real.pi := azim_lt_two_pi 0 ax x y
    have hleπ : 2 * Real.pi - azim 0 ax x y ≤ Real.pi := by linarith
    have hge0 : (0:ℝ) ≤ 2 * Real.pi - azim 0 ax x y := by linarith
    have hper : Real.cos (2 * Real.pi - azim 0 ax x y) = Real.cos (azim 0 ax x y) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      ring
    rw [← hper] at hcos
    have h1 := Real.arccos_le_arccos hcos
    rwa [Real.arccos_cos hge0 hleπ] at h1
  · refine Or.inl ?_
    have h1 := Real.arccos_le_arccos hcos
    rwa [Real.arccos_cos h0 hle] at h1

/-- (pm10) An axis-orthogonal annulus pair at chord `≥ 2` has nonzero directed
azimuth (`cos ≤ 2719/3969 < 1 = cos 0`). -/
theorem pmOrthoTriAzimNe0_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist x y) : azim 0 ax x y ≠ 0 := by
  intro hz
  have hcos := pmAzimOrthoGap46_p35 hax0 hx0 hy0 hncx hncy hXX hYY hx2 hxa hy2 hya hd
  rw [hz] at hcos
  norm_num at hcos

/-- (pm10) The cosine value of `2π/3`. -/
theorem pmOrthoTriCos23_p35 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- (pm10) The far-arc constant is at most `2π/3`:
`arccos(−10601/80000) ≤ arccos(−1/2) = 2π/3`. -/
theorem pmOrthoTriBetaLe_p35 :
    Real.arccos (-(10601 / 80000)) ≤ 2 * Real.pi / 3 := by
  have h023 : (0:ℝ) ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hπ23 : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcomp : Real.arccos (-(10601 / 80000))
      ≤ Real.arccos (Real.cos (2 * Real.pi / 3)) :=
    Real.arccos_le_arccos (show Real.cos (2 * Real.pi / 3) ≤ -(10601 / 80000) by
      rw [pmOrthoTriCos23_p35]; norm_num)
  rw [Real.arccos_cos h023 hπ23] at hcomp
  exact hcomp

/-- (pm10) **The chord-`≥2` radius pinch**: two annulus points at chord `≥ 2`
whose azimuth cosine is `≥ w` have product of norms at least
`(4 − (2·h0−2)²) / (2(1−w))` — with `e := 2(1−w)`, `(2331/625)/e ≤ ‖x‖‖y‖`. -/
private theorem pmOrthoPinch_p35 {x y : V3} {δ w e : ℝ}
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hwe : e = 2 * ((1:ℝ) - w)) (hcos : Real.cos δ ≥ w)
    (hdot : (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)
      = Real.cos δ * (‖x‖ * ‖y‖))
    (hd : (2:ℝ) ≤ dist x y) :
    (2331 / 625) ≤ e * (‖x‖ * ‖y‖) := by
  have h02 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
  rw [h02] at hxa hya
  have hxp : (0:ℝ) ≤ ‖x‖ := by linarith
  have hyp : (0:ℝ) ≤ ‖y‖ := by linarith
  have hnp : (0:ℝ) ≤ ‖x‖ * ‖y‖ := by
    nlinarith [hxp, hyp]
  have hdn := pmDotNormDist_p35 x y
  rw [hdot] at hdn
  have h2 : 2 * Real.cos δ * (‖x‖ * ‖y‖) = ‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2 := by
    linarith
  have hsqid : (‖x‖ - ‖y‖)^2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖) := by ring
  have h13a : ‖x‖ - ‖y‖ ≤ 13 / 25 := by linarith
  have h13b : ‖y‖ - ‖x‖ ≤ 13 / 25 := by linarith
  have hsqle : (‖x‖ - ‖y‖)^2 ≤ (13 / 25)^2 := by
    nlinarith [h13a, h13b]
  have hstep1 : (4:ℝ) - (13 / 25)^2
      ≤ 2 * (‖x‖ * ‖y‖) - 2 * Real.cos δ * (‖x‖ * ‖y‖) := by
    have h4 : (4:ℝ) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * Real.cos δ * (‖x‖ * ‖y‖) := by
      rw [h2]; nlinarith [hd]
    nlinarith [h4, hsqid, hsqle]
  have hcw : 2 * w * (‖x‖ * ‖y‖) ≤ 2 * Real.cos δ * (‖x‖ * ‖y‖) := by
    nlinarith [hcos, hnp]
  rw [hwe]
  have hexpl : (2 - 2 * w) * (‖x‖ * ‖y‖)
      = 2 * (‖x‖ * ‖y‖) - 2 * w * (‖x‖ * ‖y‖) := by ring
  linarith

/-- (pm10) cosine values and bounds for the arc constants. -/
private theorem pmOrthoTriCosA_p35 :
    Real.cos (Real.arccos (2719 / 3969)) = 2719 / 3969 :=
  Real.cos_arccos (by norm_num : -1 ≤ (2719:ℝ) / 3969) (by norm_num : (2719:ℝ) / 3969 ≤ 1)

theorem pmOrthoTriCosB_p35 :
    Real.cos (Real.arccos (-(10601 / 80000))) = -(10601 / 80000) :=
  Real.cos_arccos (by norm_num : -1 ≤ -((10601:ℝ) / 80000)) (by norm_num : -((10601:ℝ) / 80000) ≤ 1)

theorem pmOrthoTriSinA_p35 :
    (7284:ℝ) / 10000 ≤ Real.sin (Real.arccos (2719 / 3969)) := by
  have h : Real.sin (Real.arccos (2719 / 3969)) = Real.sqrt (1 - (2719 / 3969) ^ 2) :=
    Real.sin_arccos (2719 / 3969)
  have h2 : ((7284:ℝ) / 10000) ^ 2 ≤ 1 - (2719 / 3969) ^ 2 := by norm_num
  have h3 := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ 1 - (2719 / 3969) ^ 2 by norm_num)).mpr h2
  rw [Real.sqrt_sq (show (0:ℝ) ≤ (7284:ℝ) / 10000 by norm_num)] at h3
  rw [h]
  exact h3

theorem pmOrthoTriSinB_p35 :
    (9911:ℝ) / 10000 ≤ Real.sin (Real.arccos (-(10601 / 80000))) := by
  have h : Real.sin (Real.arccos (-((10601:ℝ) / 80000)))
      = Real.sqrt (1 - (-(10601 / 80000)) ^ 2) := Real.sin_arccos (-((10601:ℝ) / 80000))
  have h2 : ((9911:ℝ) / 10000) ^ 2 ≤ 1 - (-(10601 / 80000)) ^ 2 := by norm_num
  have h3 := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ 1 - (-(10601 / 80000)) ^ 2 by norm_num)).mpr h2
  rw [Real.sqrt_sq (show (0:ℝ) ≤ (9911:ℝ) / 10000 by norm_num)] at h3
  rw [h]
  exact h3

/-- (pm10) the half-arc cosine lower bound `cos(β/2) ≥ 3283/5000`. -/
private theorem pmOrthoTriHalf_p35 :
    (3283:ℝ) / 5000 ≤ Real.cos (Real.arccos (-(10601 / 80000)) / 2) := by
  have hcm := Real.cos_half
    (show -(Real.pi:ℝ) ≤ Real.arccos (-((10601:ℝ) / 80000)) from
      by linarith [Real.arccos_nonneg (-((10601:ℝ) / 80000)), Real.pi_pos])
    (Real.arccos_le_pi (-((10601:ℝ) / 80000)))
  rw [pmOrthoTriCosB_p35] at hcm
  rw [hcm]
  have h2 : ((3283:ℝ)/5000)^2 ≤ (1 + -((10601:ℝ) / 80000)) / 2 := by norm_num
  have h3 := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ (1 + -((10601:ℝ) / 80000)) / 2 by norm_num)).mpr h2
  rw [Real.sqrt_sq (show (0:ℝ) ≤ (3283:ℝ)/5000 by norm_num)] at h3
  exact h3

/-- (pm10) the doubled-arc cosine value `cos(2α) = −967039/15752961`. -/
theorem pmOrthoTriCos2A_p35 :
    Real.cos (2 * Real.arccos (2719 / 3969)) = -(967039 / 15752961) := by
  have hcm := Real.cos_two_mul (Real.arccos (2719 / 3969))
  rw [pmOrthoTriCosA_p35] at hcm
  rw [hcm]
  norm_num

/-- (pm10) cosine is antitone on `[0, π]`. -/
theorem pmOrthoTriCosMono_p35 {x y : ℝ} (h1 : (0:ℝ) ≤ x) (h2 : x ≤ y)
    (h3 : y ≤ Real.pi) : Real.cos y ≤ Real.cos x :=
  Real.cos_le_cos_of_nonneg_of_le_pi h1 h3 h2

/-- (pm10) azimuthal cosine is direction-symmetric off the axis. -/
private theorem pmOrthoTriCosSym_p35 {ax x y : V3}
    (hncx : ¬ Collinear3 0 ax x) (hncy : ¬ Collinear3 0 ax y)
    (hne : azim 0 ax x y ≠ 0) :
    Real.cos (azim 0 ax x y) = Real.cos (azim 0 ax y x) := by
  have hcompl := azim_compl hncx hncy
  rw [if_neg hne] at hcompl
  rw [hcompl, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  ring

/-- (pm10) **The far-pair dead end**: axis-orthogonal annulus points `u, v, w`
with the `(v,w)` azimuth squeezed near (`cos ≥ 3283/5000`, i.e. arc `≤ β/2`)
and the `(u,v)` azimuth far (`cos ≤ −967039/15752961`): the `(u,v)` chord
bound `≤ cstab` collapses against the chord-`≥2` radius pinch
(`‖v‖ ≥ 25900/12019 ≈ 2.155`, `‖u‖ ≥ 2` forces `dist(u,v)² ≥ 9.17 > 9.0601`). -/
private theorem pmOrthoTriDead_p35 {ax u v w : V3} (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hv0 : v ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hncu : ¬ Collinear3 0 ax u) (hncv : ¬ Collinear3 0 ax v)
    (hncw : ¬ Collinear3 0 ax w)
    (hUU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hVV : (v : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hWW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hv2 : (2:ℝ) ≤ ‖v‖) (hva : ‖v‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hduv : dist u v ≤ cstab) (hduv2 : (2:ℝ) ≤ dist u v)
    (hdvw2 : (2:ℝ) ≤ dist v w)
    (hB : Real.cos (azim 0 ax v w) ≥ (3283:ℝ) / 5000)
    (hK : Real.cos (azim 0 ax u v) ≤ -((967039:ℝ) / 15752961)) : False := by
  have h02 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hcs : cstab = 301 / 100 := by norm_num [cstab]
  have hnp0 : (0:ℝ) ≤ ‖u‖ * ‖v‖ := by nlinarith [hu2]
  -- pinch on the (v,w) pair: ‖v‖·‖w‖ ≥ 9324/1717
  have hdotvw : (v : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)
      = Real.cos (azim 0 ax v w) * (‖v‖ * ‖w‖) :=
    (pmAzimOrthoCos_p35 hax0 hv0 hw0 hncv hncw hVV hWW).symm
  have hpinch := pmOrthoPinch_p35 (x := v) (y := w) (δ := azim 0 ax v w)
    (w := (3283:ℝ) / 5000) (e := (3434:ℝ) / 5000) hv2 hva hw2 hwa
    (by norm_num) hB hdotvw hdvw2
  have hnpub : ‖v‖ * ‖w‖ ≤ ((63:ℝ) / 25) * ‖v‖ := by
    have hwa' : ‖w‖ ≤ (63:ℝ) / 25 := by linarith
    nlinarith [hwa', hnp0]
  have hvge : (25900:ℝ) / 12019 ≤ ‖v‖ := by linarith
  -- the (u,v) chord identities
  have hcosuv := pmAzimOrthoCos_p35 hax0 hu0 hv0 hncu hncv hUU hVV
  have hdn := pmDotNormDist_p35 u v
  rw [hcosuv.symm] at hdn
  have h1 : dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * Real.cos (azim 0 ax u v) * (‖u‖ * ‖v‖) := by
    linarith
  have hu2sq : (4:ℝ) ≤ ‖u‖ ^ 2 := by nlinarith [hu2]
  have hv2sq : ((25900:ℝ)/12019)^2 ≤ ‖v‖ ^ 2 := by nlinarith [hvge]
  have hnp2 : (2:ℝ) * (25900:ℝ) / 12019 ≤ ‖u‖ * ‖v‖ := by nlinarith [hu2, hvge]
  have hcn : Real.cos (azim 0 ax u v) * (‖u‖ * ‖v‖)
      ≤ -((967039:ℝ) / 15752961) * (‖u‖ * ‖v‖) := by nlinarith [hK, hnp0]
  have hcoslo : -2 * Real.cos (azim 0 ax u v) * (‖u‖ * ‖v‖)
      ≥ (2 * (967039:ℝ) / 15752961) * ((2:ℝ) * (25900:ℝ) / 12019) := by
    linarith
  have hduvle : dist u v ≤ (301:ℝ) / 100 := by rw [hcs] at hduv; exact hduv
  have hd0 : (0:ℝ) ≤ dist u v := le_trans (by norm_num) hduv2
  have hkey : dist u v ^ 2 ≤ ((301:ℝ) / 100) ^ 2 := by nlinarith [hduvle, hd0]
  have hfin : (4:ℝ) + ((25900:ℝ) / 12019) ^ 2
      + ((2 * (967039:ℝ) / 15752961)) * ((2:ℝ) * (25900:ℝ) / 12019) ≤ dist u v ^ 2 := by
    linarith
  linarith

/-- (pm10) **The far-arc squeeze** (chain-order triple, exactly one far arc):
with the arc of pair `(p,q)` far and the arcs of `(q,r)`, `(r,p)` near, the
radius pinch on a near pair against the far pair's chord bound contradicts
`dist p q ≤ cstab`. -/
private theorem pmOrthoTriFar3_p35 {ax p q r : V3} (hax0 : ax ≠ (0:V3))
    (hp0 : p ≠ (0:V3)) (hq0 : q ≠ (0:V3)) (hr0 : r ≠ (0:V3))
    (hncp : ¬ Collinear3 0 ax p) (hncq : ¬ Collinear3 0 ax q)
    (hncr : ¬ Collinear3 0 ax r)
    (hPP : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hQQ : (q : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hRR : (r : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hp2 : (2:ℝ) ≤ ‖p‖) (hpa : ‖p‖ ≤ 2 * h0)
    (hq2 : (2:ℝ) ≤ ‖q‖) (hqa : ‖q‖ ≤ 2 * h0)
    (hr2 : (2:ℝ) ≤ ‖r‖) (hra : ‖r‖ ≤ 2 * h0)
    (hpq : dist p q ≤ cstab) (hqr : dist q r ≤ cstab) (hrp : dist r p ≤ cstab)
    (epq : (2:ℝ) ≤ dist p q) (eqr : (2:ℝ) ≤ dist q r) (erp : (2:ℝ) ≤ dist r p)
    (hsum : azim 0 ax p q + azim 0 ax q r + azim 0 ax r p = 2 * Real.pi)
    (h1f : 2 * Real.pi - azim 0 ax p q ≤ Real.arccos (-(10601 / 80000)))
    (h2n : azim 0 ax q r ≤ Real.arccos (-(10601 / 80000)))
    (h3n : azim 0 ax r p ≤ Real.arccos (-(10601 / 80000))) : False := by
  have hβπ : Real.arccos (-(10601 / 80000)) ≤ Real.pi :=
    le_trans pmOrthoTriBetaLe_p35 (le_of_lt (by linarith [Real.pi_pos]))
  have hB0 : (0:ℝ) ≤ azim 0 ax q r := azim_nonneg 0 ax q r
  have hC0 : (0:ℝ) ≤ azim 0 ax r p := azim_nonneg 0 ax r p
  have hBπ : azim 0 ax q r ≤ Real.pi := le_trans h2n hβπ
  have hCπ : azim 0 ax r p ≤ Real.pi := le_trans h3n hβπ
  -- both small arcs are at least α
  have hBα : Real.arccos (2719 / 3969) ≤ azim 0 ax q r := by
    have hcos := pmAzimOrthoGap46_p35 hax0 hq0 hr0 hncq hncr hQQ hRR hq2 hqa hr2 hra eqr
    have hacc := Real.arccos_cos hB0 hBπ
    have hle := Real.arccos_le_arccos hcos
    rw [hacc] at hle
    exact hle
  have hCα : Real.arccos (2719 / 3969) ≤ azim 0 ax r p := by
    have hcos := pmAzimOrthoGap46_p35 hax0 hr0 hp0 hncr hncp hRR hPP hr2 hra hp2 hpa erp
    have hacc := Real.arccos_cos hC0 hCπ
    have hle := Real.arccos_le_arccos hcos
    rw [hacc] at hle
    exact hle
  -- the small-arc sum is confined, and the far pair's cosine is at most cos(2α)
  have h2a : (2:ℝ) * Real.arccos (2719 / 3969) ≤ azim 0 ax q r + azim 0 ax r p := by
    linarith
  have hBCπ : azim 0 ax q r + azim 0 ax r p ≤ Real.pi := by
    have hBCle : azim 0 ax q r + azim 0 ax r p ≤ Real.arccos (-(10601 / 80000)) := by
      linarith
    linarith
  have hper : Real.cos (azim 0 ax p q) = Real.cos (azim 0 ax q r + azim 0 ax r p) := by
    have hp1 := Real.cos_periodic (azim 0 ax p q - 2 * Real.pi)
    rw [show azim 0 ax p q - 2 * Real.pi + 2 * Real.pi = azim 0 ax p q from by ring] at hp1
    rw [show azim 0 ax p q - 2 * Real.pi
        = -(azim 0 ax q r + azim 0 ax r p) from by linarith] at hp1
    rw [Real.cos_neg] at hp1
    exact hp1
  have hK : Real.cos (azim 0 ax p q) ≤ -((967039:ℝ) / 15752961) := by
    have hmono := pmOrthoTriCosMono_p35
      (show (0:ℝ) ≤ 2 * Real.arccos (2719 / 3969) from
        by linarith [Real.arccos_nonneg ((2719:ℝ) / 3969)])
      h2a hBCπ
    rw [pmOrthoTriCos2A_p35] at hmono
    rw [← hper] at hmono
    linarith
  -- exactly one of the two small arcs is at most β/2
  rcases lt_or_ge (azim 0 ax q r) (Real.arccos (-(10601 / 80000)) / 2) with hBh | hBg
  · exact pmOrthoTriDead_p35 hax0 hp0 hq0 hr0 hncp hncq hncr hPP hQQ hRR
      hp2 hpa hq2 hqa hr2 hra hpq epq eqr
      (show Real.cos (azim 0 ax q r) ≥ (3283:ℝ) / 5000 from
        by
          have h1 := pmOrthoTriHalf_p35
          have h2 := pmOrthoTriCosMono_p35 hB0 hBh.le
            (show Real.arccos (-(10601 / 80000)) / 2 ≤ Real.pi from
              by linarith [pmOrthoTriBetaLe_p35, Real.pi_pos])
          linarith)
      (show Real.cos (azim 0 ax p q) ≤ -((967039:ℝ) / 15752961) from hK)
  · have hCh : azim 0 ax r p ≤ Real.arccos (-(10601 / 80000)) / 2 := by linarith
    exact pmOrthoTriDead_p35 (ax := ax) (u := q) (v := p) (w := r) hax0 hq0 hp0 hr0
      hncq hncp hncr hQQ hPP hRR
      hq2 hqa hp2 hpa hr2 hra (by rw [dist_comm]; exact hpq) (by rw [dist_comm]; exact epq)
      (by rw [dist_comm]; exact erp)
      (show Real.cos (azim 0 ax p r) ≥ (3283:ℝ) / 5000 from
        by
          have hsym := pmOrthoTriCosSym_p35 hncr hncp
            (pmOrthoTriAzimNe0_p35 hax0 hr0 hp0 hncr hncp hRR hPP hr2 hra hp2 hpa
              erp)
          have h1 := pmOrthoTriHalf_p35
          have h2 := pmOrthoTriCosMono_p35 hC0 hCh
            (show Real.arccos (-(10601 / 80000)) / 2 ≤ Real.pi from
              by linarith [pmOrthoTriBetaLe_p35, Real.pi_pos])
          rw [← hsym]
          linarith)
      (show Real.cos (azim 0 ax q p) ≤ -((967039:ℝ) / 15752961) from
        by
          have hsym := pmOrthoTriCosSym_p35 hncp hncq
            (pmOrthoTriAzimNe0_p35 hax0 hp0 hq0 hncp hncq hPP hQQ hp2 hpa hq2 hqa epq)
          rw [← hsym]
          exact hK)

/-- (pm10) **The chain-order triple kill**: three distinct axis-orthogonal
annulus points, all pairwise chords in `[2, cstab]`, with the reference-frame
azimuths of the first two ordered.  The three cycle arcs sum to `2π` and each
lands in `[0, β] ∪ [2π−β, 2π]` with `β ≤ 2π/3`; either two arcs are far
(sum > `2π`), all are near (sum ≤ `3β < 2π` with the equality cascade forcing
`cos ≥ −1/2 > −10601/80000`), or one arc is far and the pinch applies. -/
private theorem pmOrthoTriCycleKill_p35 {ax p q r : V3} (hax0 : ax ≠ (0:V3))
    (hp0 : p ≠ (0:V3)) (hq0 : q ≠ (0:V3)) (hr0 : r ≠ (0:V3))
    (hncp : ¬ Collinear3 0 ax p) (hncq : ¬ Collinear3 0 ax q)
    (hncr : ¬ Collinear3 0 ax r)
    (hPP : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hQQ : (q : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hRR : (r : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hp2 : (2:ℝ) ≤ ‖p‖) (hpa : ‖p‖ ≤ 2 * h0)
    (hq2 : (2:ℝ) ≤ ‖q‖) (hqa : ‖q‖ ≤ 2 * h0)
    (hr2 : (2:ℝ) ≤ ‖r‖) (hra : ‖r‖ ≤ 2 * h0)
    (hpq : dist p q ≤ cstab) (hqr : dist q r ≤ cstab) (hrp : dist r p ≤ cstab)
    (epq : (2:ℝ) ≤ dist p q) (eqr : (2:ℝ) ≤ dist q r) (erp : (2:ℝ) ≤ dist r p)
    (hord : azim 0 ax p q ≤ azim 0 ax p r) : False := by
  have hne0pr : azim 0 ax p r ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hp0 hr0 hncp hncr hPP hRR hp2 hpa hr2 hra
      (by rw [dist_comm]; exact erp)
  have hchain := pmAzimNormalChain_p35 hax0 hncp hncq hncr hord
  have hcompl := azim_compl hncp hncr
  rw [if_neg hne0pr] at hcompl
  have hβπ : Real.arccos (-(10601 / 80000)) ≤ 2 * Real.pi / 3 := pmOrthoTriBetaLe_p35
  have hsum : azim 0 ax p q + azim 0 ax q r + azim 0 ax r p = 2 * Real.pi := by
    rw [← hchain, hcompl]
    ring
  have hf1 := pmOrthoTriFarSplit_p35 (x := p) (y := q) hax0 hp0 hq0 hncp hncq hPP hQQ
    hp2 hpa hq2 hqa hpq
  have hf2 := pmOrthoTriFarSplit_p35 (x := q) (y := r) hax0 hq0 hr0 hncq hncr hQQ hRR
    hq2 hqa hr2 hra hqr
  have hf3 := pmOrthoTriFarSplit_p35 (x := r) (y := p) hax0 hr0 hp0 hncr hncp hRR hPP
    hr2 hra hp2 hpa hrp
  have hC0 : (0:ℝ) ≤ azim 0 ax r p := azim_nonneg 0 ax r p
  have hA0 : (0:ℝ) ≤ azim 0 ax p q := azim_nonneg 0 ax p q
  have hB0c : (0:ℝ) ≤ azim 0 ax q r := azim_nonneg 0 ax q r
  rcases hf1 with h1n | h1f
  · rcases hf2 with h2n | h2f
    · rcases hf3 with h3n | h3f
      · -- all arcs near: the equality cascade
        have hβeq : Real.arccos (-(10601 / 80000)) = 2 * Real.pi / 3 := by
          have hsumle : azim 0 ax p q + azim 0 ax q r + azim 0 ax r p
              ≤ 3 * Real.arccos (-(10601 / 80000)) := by linarith
          linarith [hsum, hsumle, pmOrthoTriBetaLe_p35]
        have ht2 : azim 0 ax p q = Real.arccos (-(10601 / 80000)) := by linarith
        have hcA : Real.cos (azim 0 ax p q) = Real.cos (2 * Real.pi / 3) := by
          rw [ht2, hβeq]
        rw [pmOrthoTriCos23_p35] at hcA
        have hfar := pmAzimOrthoFarCos_p35 hax0 hp0 hq0 hncp hncq hPP hQQ hp2 hpa hq2 hqa hpq
        linarith
      · exact pmOrthoTriFar3_p35 (p := r) (q := p) (r := q) hax0 hr0 hp0 hq0 hncr hncp hncq
          hRR hPP hQQ hr2 hra hp2 hpa hq2 hqa hrp hpq hqr erp epq eqr
          (show azim 0 ax r p + azim 0 ax p q + azim 0 ax q r = 2 * Real.pi from
            by linarith)
          h3f h1n h2n
    · rcases hf3 with h3n | h3f
      · exact pmOrthoTriFar3_p35 (p := q) (q := r) (r := p) hax0 hq0 hr0 hp0 hncq hncr hncp
          hQQ hRR hPP hq2 hqa hr2 hra hp2 hpa hqr hrp hpq eqr erp epq
          (show azim 0 ax q r + azim 0 ax r p + azim 0 ax p q = 2 * Real.pi from
            by linarith)
          h2f h3n h1n
      · linarith [Real.pi_pos]
  · rcases hf2 with h2n | h2f
    · rcases hf3 with h3n | h3f
      · exact pmOrthoTriFar3_p35 hax0 hp0 hq0 hr0 hncp hncq hncr hPP hQQ hRR
          hp2 hpa hq2 hqa hr2 hra hpq hqr hrp epq eqr erp hsum h1f h2n h3n
      · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]

/-- (pm10) **THE COPLANAR-TRIPLE SQUEEZE** (the closed step-(i) core): three
distinct axis-orthogonal annulus points with all pairwise chords in
`[2, cstab]` cannot exist.  No orientation data is needed: the reference
azimuths are ordered (or the pair `q,r` is swapped, which permutes the
hypotheses), the three cycle arcs around the axis sum to `2π`, each arc is
confined to `[0, β] ∪ [2π−β, 2π]` with `β := arccos(−10601/80000) ≤ 2π/3`,
so either two arcs are far (sum > `2π`), all are near (sum ≤ `3β ≤ 2π` with
the equality cascade forcing `cos ≥ −1/2 > −10601/80000`), or one arc is far
and the chord-`≥2` radius pinch kills the remaining pair.  This discharges
the blocked/same-side branch of the root's d = 2 squeeze endgame (the
in-plane triple `u, x₁, w` of the dart plane with pairwise chords in
`[2, cstab]`); the d ≥ 3 winding account and the off-plane branch remain
for the next lanes. -/
theorem pmOrthoTriCstabKill_p35 {ax p q r : V3} (hax0 : ax ≠ (0:V3))
    (hp0 : p ≠ (0:V3)) (hq0 : q ≠ (0:V3)) (hr0 : r ≠ (0:V3))
    (hncp : ¬ Collinear3 0 ax p) (hncq : ¬ Collinear3 0 ax q)
    (hncr : ¬ Collinear3 0 ax r)
    (hPP : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hQQ : (q : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hRR : (r : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hp2 : (2:ℝ) ≤ ‖p‖) (hpa : ‖p‖ ≤ 2 * h0)
    (hq2 : (2:ℝ) ≤ ‖q‖) (hqa : ‖q‖ ≤ 2 * h0)
    (hr2 : (2:ℝ) ≤ ‖r‖) (hra : ‖r‖ ≤ 2 * h0)
    (hpq : dist p q ≤ cstab) (hqr : dist q r ≤ cstab) (hrp : dist r p ≤ cstab)
    (epq : (2:ℝ) ≤ dist p q) (eqr : (2:ℝ) ≤ dist q r) (erp : (2:ℝ) ≤ dist r p) :
    False := by
  rcases lt_or_ge (azim 0 ax p q) (azim 0 ax p r) with hle | hge
  · exact pmOrthoTriCycleKill_p35 hax0 hp0 hq0 hr0 hncp hncq hncr hPP hQQ hRR
      hp2 hpa hq2 hqa hr2 hra hpq hqr hrp epq eqr erp hle.le
  · exact pmOrthoTriCycleKill_p35 (p := p) (q := r) (r := q) hax0 hp0 hr0 hq0 hncp hncr hncq
      hPP hRR hQQ hp2 hpa hr2 hra hq2 hqa (by rw [dist_comm]; exact hrp)
      (by rw [dist_comm]; exact hqr) (by rw [dist_comm]; exact hpq)
      (by rw [dist_comm]; exact erp) (by rw [dist_comm]; exact eqr)
      (by rw [dist_comm]; exact epq) hge

/-! ## planemiss11 rungs (lkgrqui-planemiss11-w3, 2026-10-28)

The d >= 3 winding engine: the (b) direction-engine interface (3-step chain
+ cycle sum) and the (c) counting/radius-coupling arithmetic.  The root's
d >= 3 branch splits over the two ring arcs between the diagonal endpoints
`u, w` (both in the dart plane `span {a, b}`): each arc contributes its
azimuthal displacement, the chain rule turns a run of three consecutive
in-plane steps into the arc displacement, and the counting conjunct
(`isScsV39`, `k = 6`) closes the arithmetic feed for the hexagonal squeeze. -/

/-- (pm11) `sqrt(2)/2` exceeds `10601/80000` (used to bound the far arc
constant `beta` against `3*pi/4`). -/
private theorem pmOrthoSqrt2LtA_p35 : (10601:ℝ) / 80000 < Real.sqrt 2 / 2 := by
  have h2 : ((10601:ℝ) / 80000) * ((10601:ℝ) / 80000) < 1 / 2 := by norm_num
  by_contra hge
  have hge' : (10601:ℝ) / 80000 ≥ Real.sqrt 2 / 2 := le_of_not_gt hge
  have hmul : ((10601:ℝ) / 80000) * ((10601:ℝ) / 80000)
      ≥ Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) := by
    nlinarith [hge', Real.sqrt_nonneg 2,
      sq_nonneg ((10601:ℝ) / 80000 - Real.sqrt 2 / 2)]
  have hs22 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  rw [hs22] at hmul
  linarith

/-- (pm11) `sqrt(2)/2` exceeds `2719/3969` (used to bound the step constant
`alpha` below `pi/4`). -/
private theorem pmOrthoSqrt2HalfBig_p35 : (2719:ℝ) / 3969 < Real.sqrt 2 / 2 := by
  have h2 : ((2719:ℝ) / 3969) * ((2719:ℝ) / 3969) < 1 / 2 := by norm_num
  by_contra hge
  have hge' : (2719:ℝ) / 3969 ≥ Real.sqrt 2 / 2 := le_of_not_gt hge
  have hmul : ((2719:ℝ) / 3969) * ((2719:ℝ) / 3969)
      ≥ Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) := by
    nlinarith [hge', Real.sqrt_nonneg 2,
      sq_nonneg ((2719:ℝ) / 3969 - Real.sqrt 2 / 2)]
  have hs22 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  rw [hs22] at hmul
  linarith

/-- (pm11) **The 3-step chain** (direction-engine interface): with the
counterclockwise order premises along an in-plane run, the azimuth from the
run head to the run tail is the sum of the three consecutive step azimuths
(the FAN-free `triAzimAdd_p35` applied twice). -/
theorem pmOrthoArcChain3_p35 {ax p q r s : V3} (hax0 : ax ≠ (0:V3))
    (hncp : ¬ Collinear3 0 ax p) (hncq : ¬ Collinear3 0 ax q)
    (hncr : ¬ Collinear3 0 ax r) (hncs : ¬ Collinear3 0 ax s)
    (h1 : azim 0 ax p q ≤ azim 0 ax p r)
    (h2 : azim 0 ax p r ≤ azim 0 ax p s) :
    azim 0 ax p s
      = azim 0 ax p q + azim 0 ax q r + azim 0 ax r s := by
  have hstep1 := pmAzimNormalChain_p35 hax0 hncp hncq hncr h1
  have hstep2 := pmAzimNormalChain_p35 (a := p) (x := r) (y := s) hax0 hncp hncr hncs h2
  rw [hstep2, hstep1]

/-- (pm11) The step lower bound is unconditional: an axis-orthogonal annulus
pair at chord `>= 2` has directed azimuth at least `alpha` :=
`arccos(2719/3969)` (for azimuth beyond `pi` this is immediate). -/
theorem pmOrthoStepGeA_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist x y) :
    Real.arccos (2719 / 3969) ≤ azim 0 ax x y := by
  rcases lt_or_ge Real.pi (azim 0 ax x y) with hgt | hπ
  · have hαπ : Real.arccos (2719 / 3969) ≤ Real.pi :=
      Real.arccos_le_pi (2719 / 3969)
    linarith
  · exact pmAzimOrthoGapGe_p35 hax0 hx0 hy0 hncx hncy hXX hYY hx2 hxa hy2 hya hd
      (by linarith)

/-- (pm11) The step constant exceeds `pi/4`: since `cos(pi/4) = sqrt(2)/2 >
2719/3969` and cosine is antitone on `[0, pi]`,
`arccos(2719/3969) > pi/4`. -/
theorem pmOrthoStepGeQuart_p35 :
    Real.pi / 4 < Real.arccos (2719 / 3969) := by
  by_contra hle
  have hαle : Real.arccos (2719 / 3969) ≤ Real.pi / 4 := by linarith
  have hmono := pmOrthoTriCosMono_p35
    (show (0:ℝ) ≤ Real.arccos (2719 / 3969) from Real.arccos_nonneg _)
    hαle (show Real.pi / 4 ≤ Real.pi from by linarith [Real.pi_pos])
  rw [pmOrthoTriCosA_p35, Real.cos_pi_div_four] at hmono
  exact absurd hmono (not_le.mpr pmOrthoSqrt2HalfBig_p35)

/-- (pm11) The far constant is below `3*pi/4`: `cos(3*pi/4) = -sqrt(2)/2 <
-10601/80000 = cos(beta)` forces `beta < 3*pi/4`. -/
theorem pmOrthoTriBetaLt34_p35 :
    Real.arccos (-(10601 / 80000)) < 3 * Real.pi / 4 := by
  by_contra hge
  have hβge : 3 * Real.pi / 4 ≤ Real.arccos (-(10601 / 80000)) := by linarith
  have hmono := pmOrthoTriCosMono_p35
    (show (0:ℝ) ≤ 3 * Real.pi / 4 from by linarith [Real.pi_pos]) hβge
    (le_trans pmOrthoTriBetaLe_p35 (le_of_lt (by linarith [Real.pi_pos])))
  rw [pmOrthoTriCosB_p35] at hmono
  have hval : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h34 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h34, Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [hval] at hmono
  have hge' : (10601:ℝ) / 80000 ≥ Real.sqrt 2 / 2 := by linarith
  exact absurd hge' (not_le.mpr pmOrthoSqrt2LtA_p35)

/-- (pm11) **The k = 6 counting conjunct** (`isScsV39` feed): with `k = 6`
the `ncard + k <= 6` conjunct is at full strength, so the big-edge set is
empty and every edge carries `a = 2` (its lower bound is tight) and
`b <= 2*h0`. -/
theorem pmCountK6_p35 (s : ScsV39) (hscs : isScsV39 s) (hk6 : s.k = 6)
    (i : ℕ) (hi : i < 6) :
    s.a i (i + 1) = 2 ∧ s.b i (i + 1) ≤ 2 * h0 := by
  obtain ⟨-, -, -, -, -, -, -, hpa, -, -, -, -, -, -, -, hb3, -, -, -, -, hcard⟩ := hscs
  have hk4 : 4 ≤ s.k := by rw [hk6]; norm_num
  have hpos0 : (0:ℕ) < s.k :=
    Nat.lt_of_lt_of_le (show (0:ℕ) < 3 by norm_num)
      (le_trans (show (3:ℕ) ≤ 4 from by norm_num) hk4)
  have hcard' := hcard
  rw [hk6] at hcard'
  have hnc6 : {j | j < 6 ∧ (2 * h0 < s.b j (j + 1) ∨ 2 < s.a j (j + 1))}.ncard = 0 := by
    omega
  have hnc0 : {j | j < s.k ∧ (2 * h0 < s.b j (j + 1) ∨ 2 < s.a j (j + 1))}.ncard = 0 := by
    rw [hk6]
    exact hnc6
  have hik : i < s.k := by rw [hk6]; exact hi
  have hge : (2:ℝ) ≤ s.a i (i + 1) := by
    by_cases hlt : i + 1 < s.k
    · exact hb3 i (i + 1) ⟨hik, hlt, Nat.ne_of_lt (Nat.lt_succ_self i)⟩
    · have heq : i + 1 = s.k := by omega
      have h2 := (hpa i 0).2
      rw [Nat.zero_add] at h2
      rw [heq, h2]
      exact hb3 i 0 ⟨hik, hpos0, Nat.ne_of_gt
        (Nat.lt_of_lt_of_le (show (0:ℕ) < 3 by norm_num)
          (Nat.le_of_succ_le_succ (show 4 ≤ i + 1 from by rw [heq]; exact hk4)))⟩
  have hfin : ({j | j < s.k ∧ (2 * h0 < s.b j (j + 1) ∨ 2 < s.a j (j + 1))} : Set ℕ).Finite :=
    Set.Finite.subset (Set.finite_Iio s.k) (fun x hx => hx.1)
  have hnotin : ¬ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1)) := by
    intro hmem2
    have hpos : (0:ℕ) < {j | j < s.k ∧ (2 * h0 < s.b j (j + 1) ∨ 2 < s.a j (j + 1))}.ncard :=
      (Set.ncard_pos (hs := hfin)).mpr ⟨i, hik, hmem2⟩
    rw [hnc0] at hpos
    norm_num at hpos
  have hab : ¬ (2:ℝ) < s.a i (i + 1) := fun hc => hnotin (Or.inr hc)
  have hle : s.a i (i + 1) ≤ 2 := le_of_not_gt hab
  exact ⟨le_antisymm hle hge, le_of_not_gt (fun hc => hnotin (Or.inl hc))⟩

/-- (pm13) dot-product self-expansion for a one-dimensional split. -/
private theorem pmDotSelfAdd_p35 (p q : Fin 3 → ℝ) (t : ℝ) :
    (p + t • q) ⬝ᵥ (p + t • q)
      = p ⬝ᵥ p + 2 * t * (p ⬝ᵥ q) + t ^ 2 * (q ⬝ᵥ q) := by
  rw [pmDotAddL_p35, pmDotAddR_p35, pmDotAddR_p35, pmDotSmulL_p35, pmDotSmulR_p35,
    pmDotSmulL_p35, pmDotSmulR_p35, dotProduct_comm q p]
  ring

/-- (pm13) **Pythagoras, norm form**: splitting `y = y' + t * ax` with the
first summand axis-orthogonal splits the squared norm into the projection
squared norm plus the squared height `t ^ 2 * ‖ax‖ ^ 2`. -/
private theorem pmOrthoPythNorm_p35 {ax y y' : V3} {t : ℝ}
    (hy : y = y' + t • ax)
    (hyo : (y' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) :
    ‖y‖ ^ 2 = ‖y'‖ ^ 2 + t ^ 2 * ‖ax‖ ^ 2 := by
  have hcoe : ((y' + t • ax : V3) : Fin 3 → ℝ)
      = (y' : Fin 3 → ℝ) + t • (ax : Fin 3 → ℝ) := rfl
  rw [pmNormSqDot_p35 y, pmNormSqDot_p35 y', pmNormSqDot_p35 ax, hy, hcoe,
    pmDotSelfAdd_p35 (y' : Fin 3 → ℝ) (ax : Fin 3 → ℝ) t, hyo]
  ring

/-- (pm13) **Pythagoras, chord form**: for an axis-orthogonal base point
`u`, the chord to `y` splits into the chord of the projection `y'` plus
the squared height.  This is the master identity of the off-plane
coupling account. -/
theorem pmOrthoPythDist_p35 {ax u y y' : V3} {t : ℝ}
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy : y = y' + t • ax)
    (hyo : (y' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) :
    dist u y ^ 2 = dist u y' ^ 2 + t ^ 2 * ‖ax‖ ^ 2 := by
  have hdy := pmDotNormDist_p35 u y
  have hdy' := pmDotNormDist_p35 u y'
  have hcoe : ((y' + t • ax : V3) : Fin 3 → ℝ)
      = (y' : Fin 3 → ℝ) + t • (ax : Fin 3 → ℝ) := rfl
  have hdot : ((u : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ))
      = ((u : Fin 3 → ℝ) ⬝ᵥ (y' : Fin 3 → ℝ)) := by
    rw [hy, hcoe, pmDotAddR_p35, pmDotSmulR_p35,
      dotProduct_comm (ax : Fin 3 → ℝ) (u : Fin 3 → ℝ), hU, mul_zero, add_zero]
  have hny := pmOrthoPythNorm_p35 hy hyo
  linarith

/-- (pm13) **The general projection witness** (orthogonality): with the
scalar `c` cancelling the axis component (`y*ax - c * ax*ax = 0`) the
vector `y - c * ax` is axis-orthogonal. -/
private theorem pmOrthoProjGenOrtho_p35 {ax y : V3} {c : ℝ}
    (hc : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        - c * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) = 0) :
    (((y - c • ax : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) = 0 := by
  have hcoe : ((y - c • ax : V3) : Fin 3 → ℝ)
      = (y : Fin 3 → ℝ) - c • (ax : Fin 3 → ℝ) := rfl
  rw [hcoe, sub_eq_add_neg, ← neg_smul, pmDotAddL_p35, pmDotSmulL_p35]
  linear_combination hc

/-- (pm13) **The explicit projection** is axis-orthogonal: for `ax ≠ 0`
the vector `y - (y*ax / ax*ax) * ax` cancels the axis component. -/
theorem pmOrthoProjOrthoC_p35 {ax y : V3} (hax0 : ax ≠ (0:V3)) :
    (((y - ((y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) /
        ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ))) • ax : V3) : Fin 3 → ℝ) ⬝ᵥ
      (ax : Fin 3 → ℝ)) = 0 := by
  have haxne : ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) ≠ 0 := by
    rw [← pmNormSqDot_p35 ax]
    exact pow_ne_zero 2 (ne_of_gt (norm_pos_iff.mpr hax0))
  apply pmOrthoProjGenOrtho_p35
  field_simp
  ring

/-- (pm13) **The explicit projection decomposition**: `y` is the sum of
its axis-orthogonal projection and the axis component. -/
theorem pmOrthoProjRepr_p35 {ax y : V3} :
    y = (y - ((y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) /
        ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ))) • ax)
      + ((y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) /
        ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ))) • ax := by
  rw [sub_add_cancel]

/-- (pm13) **Projected chord upper window**: the projection inherits the
far bound — a chord of at most `cstab` to the lifted point projects to a
chord of at most `cstab`. -/
private theorem pmOrthoOffProjChordLe_p35 {ax u y y' : V3} {t : ℝ}
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy : y = y' + t • ax)
    (hyo : (y' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (huy : dist u y ≤ cstab) : dist u y' ≤ cstab := by
  have hdu := pmOrthoPythDist_p35 hU hy hyo
  have hsqc : t ^ 2 * ‖ax‖ ^ 2 = (t * ‖ax‖) ^ 2 := by ring
  have h1 : dist u y ^ 2 ≤ cstab ^ 2 :=
    pow_le_pow_left₀ (by simp : (0:ℝ) ≤ dist u y) huy 2
  have hsq : dist u y' ^ 2 ≤ cstab ^ 2 := by
    linarith [hdu, h1, hsqc, sq_nonneg (t * ‖ax‖)]
  by_contra hcon
  have hgt : cstab < dist u y' := not_le.mp hcon
  have hc0 : (0:ℝ) ≤ cstab := le_of_lt (by norm_num [cstab])
  have hlt : cstab ^ 2 < dist u y' ^ 2 :=
    (sq_lt_sq₀ hc0 (by simp)).mpr hgt
  linarith

/-- (pm13) **Cosine window, upper**: the chord lower bound `2` caps the
projection dot product — `2 * u*y' ≤ ‖u‖ ^ 2 + ‖y'‖ ^ 2 - 4 + h²`.  The
pair with `pmOrthoOffDotGe_p35` is the (a)-branch feed for the winding
account: the height term `h²` widens the window exactly by the amount the
lifted chord exceeds its in-plane shadow. -/
private theorem pmOrthoOffDotLe_p35 {ax u y y' : V3} {t : ℝ}
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy : y = y' + t • ax)
    (hyo : (y' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hge : (2:ℝ) ≤ dist u y) :
    2 * ((u : Fin 3 → ℝ) ⬝ᵥ (y' : Fin 3 → ℝ))
      ≤ ‖u‖ ^ 2 + ‖y'‖ ^ 2 - 4 + t ^ 2 * ‖ax‖ ^ 2 := by
  have hdy' := pmDotNormDist_p35 u y'
  have hdu := pmOrthoPythDist_p35 hU hy hyo
  have h1 : (2:ℝ) ^ 2 ≤ dist u y ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
  norm_num at h1
  linarith

/-- (pm13) **THE `k = 4`, `d = 2` KILL** (abstract form): four annulus
points `u → y → w → x2` around the axis, every ring chord in
`[2, cstab]`, the diagonal `u, w` in the axis plane with the diagonal
chord in `[2, cstab]` — then `False`.  Either `y` is in the axis plane
too and `u, y, w` is an in-plane triple at pairwise chords in
`[2, cstab]` (the pm10 kill), or `y` is off the plane and the forced
fourth vertex `x2` provides the in-plane triple `u, w, x2`.  Assembly
supplies `x2 ∈` axis plane through the forcing lemma
`pmOrthoOffFourthOrtho_p35` below; all non-collinearity premises are
derived in-body from the orthogonality data (`pmAxisOrthoNC_p35`). -/
theorem pmOrthoOffK4Kill_p35 {ax u w x2 y : V3} (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hx20 : x2 ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hX2 : (x2 : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hx22 : (2:ℝ) ≤ ‖x2‖) (hx2a : ‖x2‖ ≤ 2 * h0)
    (huy : dist u y ≤ cstab) (hyw : dist y w ≤ cstab)
    (hwx2 : dist w x2 ≤ cstab) (hx2u : dist x2 u ≤ cstab)
    (hdiag : dist u w ≤ cstab)
    (euy : (2:ℝ) ≤ dist u y) (eyw : (2:ℝ) ≤ dist y w)
    (ewx2 : (2:ℝ) ≤ dist w x2) (ex2u : (2:ℝ) ≤ dist x2 u)
    (ed : (2:ℝ) ≤ dist u w) :
    False := by
  by_cases hY : ((y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
  · -- y in the axis plane: the triple `u, y, w` dies by the pm10 kill
    have hncy : ¬ Collinear3 0 ax y := pmAxisOrthoNC_p35 hax0 hy0 hY
    have hncu : ¬ Collinear3 0 ax u := pmAxisOrthoNC_p35 hax0 hu0 hU
    have hncw : ¬ Collinear3 0 ax w := pmAxisOrthoNC_p35 hax0 hw0 hW
    exact pmOrthoTriCstabKill_p35 hax0 hu0 hy0 hw0 hncu hncy hncw hU hY hW
      hu2 hua hy2 hya hw2 hwa huy hyw (by rw [dist_comm]; exact hdiag)
      euy eyw (by rw [dist_comm]; exact ed)
  · -- y off the axis plane: the forced fourth vertex `x2` dies instead
    have hncu : ¬ Collinear3 0 ax u := pmAxisOrthoNC_p35 hax0 hu0 hU
    have hncw : ¬ Collinear3 0 ax w := pmAxisOrthoNC_p35 hax0 hw0 hW
    have hncx2 : ¬ Collinear3 0 ax x2 := pmAxisOrthoNC_p35 hax0 hx20 hX2
    exact pmOrthoTriCstabKill_p35 hax0 hu0 hw0 hx20 hncu hncw hncx2 hU hW hX2
      hu2 hua hw2 hwa hx22 hx2a hdiag hwx2 hx2u ed ewx2 ex2u

/-- (pm13) **Periodic shift**: a `k`-periodic ring can be shifted by
whole periods freely. -/
theorem pmOrthoPeriodicShift_p35 {vv : ℕ → V3} {k : ℕ}
    (hper : Periodic vv k) (m n : ℕ) : vv (m + k * n) = vv m := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    have hstep : m + k * (n + 1) = (m + k * n) + k := by ring
    rw [hstep, hper, ih]

/-- (pm14) division bridge for the window fractions: the projected
cosine bounds come out half-cross-multiplied, the `arccos` windows need
them divided by the norm product. -/
theorem pmOrthoOffDivBridge_p35 (B D : ℝ) (hD : D ≠ 0) :
    B / (2 * D) * D = B / 2 := by
  field_simp

/-- (pm14) `arccos` closing wrapper, near form: a cosine upper bound on
an azimuth in `[0, π]` lifts to the `arccos` floor window. -/
private theorem pmOrthoOffAzimGeOfCosLe_p35 {ax p q : V3} {c : ℝ}
    (hπ : azim 0 ax p q ≤ Real.pi)
    (h : Real.cos (azim 0 ax p q) ≤ c) :
    Real.arccos c ≤ azim 0 ax p q := by
  have h2 : Real.arccos (Real.cos (azim 0 ax p q)) = azim 0 ax p q :=
    Real.arccos_cos (azim_nonneg 0 ax p q) hπ
  rw [← h2]
  exact Real.arccos_le_arccos h

/-- (pm14) `arccos` closing wrapper, far form: a cosine lower bound on
an azimuth in `[0, π]` lifts to the `arccos` cap window. -/
theorem pmOrthoOffAzimLeOfCosGe_p35 {ax p q : V3} {c : ℝ}
    (hπ : azim 0 ax p q ≤ Real.pi)
    (h : c ≤ Real.cos (azim 0 ax p q)) :
    azim 0 ax p q ≤ Real.arccos c := by
  have h2 : Real.arccos (Real.cos (azim 0 ax p q)) = azim 0 ax p q :=
    Real.arccos_cos (azim_nonneg 0 ax p q) hπ
  rw [← h2]
  exact Real.arccos_le_arccos h

/-- (pm14) **Two-point height split** (the pair master identity): two
lifted points split their chord into the chord of the projections plus
the squared height DIFFERENCE.  The single-point master
`pmOrthoPythDist_p35` is the `t2 = 0` special case read at the base
point. -/
theorem pmOrthoOffTwoPythDist_p35 {ax y1 y2 y1' y2' : V3} {t1 t2 : ℝ}
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2 : y2 = y2' + t2 • ax)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) :
    dist y1 y2 ^ 2 = dist y1' y2' ^ 2 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2 := by
  have hdiff : y1 - y2 = (y1' - y2') + (t1 - t2) • ax := by
    rw [hy1, hy2]
    module
  have hcoeD : ((y1' - y2' : V3) : Fin 3 → ℝ)
      = (y1' : Fin 3 → ℝ) - (y2' : Fin 3 → ℝ) := rfl
  have hdo : ((y1' - y2' : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0 := by
    rw [hcoeD, sub_eq_add_neg, pmDotAddL_p35, pmDotNegL_p35, hy1o, hy2o]
    ring
  have hn := pmOrthoPythNorm_p35 (ax := ax) (y := y1 - y2)
    (y' := (y1' - y2' : V3)) (t := t1 - t2) hdiff hdo
  have hd1 : dist y1 y2 = ‖y1 - y2‖ := dist_eq_norm y1 y2
  have hd2 : dist y1' y2' = ‖y1' - y2'‖ := dist_eq_norm y1' y2'
  rw [hd1, hd2]
  exact hn

/-- (pm14) **Two-point cosine window, near**: a chord of at least `2`
between two lifted points caps the projection dot product — the
height-difference deficit is what the winding account absorbs. -/
private theorem pmOrthoOffTwoDotLe_p35 {ax y1 y2 y1' y2' : V3} {t1 t2 : ℝ}
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2 : y2 = y2' + t2 • ax)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hge : (2:ℝ) ≤ dist y1 y2) :
    2 * ((y1' : Fin 3 → ℝ) ⬝ᵥ (y2' : Fin 3 → ℝ))
      ≤ ‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2 := by
  have hsplit := pmOrthoOffTwoPythDist_p35 hy1 hy1o hy2 hy2o
  have hwin := pmDotNormDist_p35 y1' y2'
  have h1 : (2:ℝ) ^ 2 ≤ dist y1 y2 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hge 2
  norm_num at h1
  linarith

/-- (pm14) **The clean far window**: ANY axis-orthogonal pair at chord
`<= cstab` meets under an azimuth capped by the exact-norm `arccos`
fraction — no annulus data needed (the in-stack far windows pin the
constants `2719/3969` and `−10601/80000` through the annulus bounds;
this form keeps the norms free for the projected pairs whose norms are
not annulus bounds). -/
private theorem pmOrthoOffAzimWindowFar_p35 {ax p q : V3} (hax0 : ax ≠ (0:V3))
    (hp0 : p ≠ (0:V3)) (hq0 : q ≠ (0:V3))
    (hP : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hQ : (q : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hd : dist p q ≤ cstab)
    (hπ : azim 0 ax p q ≤ Real.pi) :
    azim 0 ax p q
      ≤ Real.arccos ((‖p‖ ^ 2 + ‖q‖ ^ 2 - cstab ^ 2) / (2 * (‖p‖ * ‖q‖))) := by
  have hncp := pmAxisOrthoNC_p35 hax0 hp0 hP
  have hncq := pmAxisOrthoNC_p35 hax0 hq0 hQ
  have hcos := pmAzimOrthoCos_p35 hax0 hp0 hq0 hncp hncq hP hQ
  have hdot := pmDotNormDist_p35 p q
  have hstep : (‖p‖ ^ 2 + ‖q‖ ^ 2 - cstab ^ 2) / 2
      ≤ Real.cos (azim 0 ax p q) * (‖p‖ * ‖q‖) := by
    rw [hcos, hdot]
    have h1 : dist p q ^ 2 ≤ cstab ^ 2 :=
      pow_le_pow_left₀ (by simp : (0:ℝ) ≤ dist p q) hd 2
    linarith
  have hd0 : (‖p‖ * ‖q‖ : ℝ) ≠ 0 := ne_of_gt
    (mul_pos (norm_pos_iff.mpr hp0) (norm_pos_iff.mpr hq0))
  have hkey : (‖p‖ ^ 2 + ‖q‖ ^ 2 - cstab ^ 2) / (2 * (‖p‖ * ‖q‖))
      ≤ Real.cos (azim 0 ax p q) := by
    have h2 := pmOrthoOffDivBridge_p35 (‖p‖ ^ 2 + ‖q‖ ^ 2 - cstab ^ 2)
      (‖p‖ * ‖q‖) hd0
    exact le_of_mul_le_mul_right (by rw [h2]; exact hstep)
      (mul_pos (norm_pos_iff.mpr hp0) (norm_pos_iff.mpr hq0))
  exact pmOrthoOffAzimLeOfCosGe_p35 hπ hkey

/-- (pm14) **The lifted-step near window**: the chord-`2` bound on the
LIFTED chord `dist u y` shifts the lower `arccos` window of the
projected azimuth by the squared height `t ^ 2 * ‖ax‖ ^ 2`.  This is
the azimuth-form twin of the pm13 dot window `pmOrthoOffDotLe_p35`. -/
private theorem pmOrthoOffStepAzimGe_p35 {ax u y y' : V3} {t : ℝ}
    (hax0 : ax ≠ (0:V3)) (hu0 : u ≠ (0:V3)) (hy0 : y' ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hyo : (y' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy : y = y' + t • ax)
    (hge : (2:ℝ) ≤ dist u y)
    (hπ : azim 0 ax u y' ≤ Real.pi) :
    Real.arccos ((‖u‖ ^ 2 + ‖y'‖ ^ 2 - 4 + t ^ 2 * ‖ax‖ ^ 2)
        / (2 * (‖u‖ * ‖y'‖))) ≤ azim 0 ax u y' := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncy := pmAxisOrthoNC_p35 hax0 hy0 hyo
  have hcos := pmAzimOrthoCos_p35 hax0 hu0 hy0 hncu hncy hU hyo
  have hwin := pmOrthoOffDotLe_p35 hU hy hyo hge
  have hstep : Real.cos (azim 0 ax u y') * (‖u‖ * ‖y'‖)
      ≤ (‖u‖ ^ 2 + ‖y'‖ ^ 2 - 4 + t ^ 2 * ‖ax‖ ^ 2) / 2 := by
    rw [hcos]; linarith
  have hd0 : (‖u‖ * ‖y'‖ : ℝ) ≠ 0 := ne_of_gt
    (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hy0))
  have hkey : Real.cos (azim 0 ax u y')
      ≤ (‖u‖ ^ 2 + ‖y'‖ ^ 2 - 4 + t ^ 2 * ‖ax‖ ^ 2) / (2 * (‖u‖ * ‖y'‖)) := by
    have h2 := pmOrthoOffDivBridge_p35
      (‖u‖ ^ 2 + ‖y'‖ ^ 2 - 4 + t ^ 2 * ‖ax‖ ^ 2) (‖u‖ * ‖y'‖) hd0
    exact le_of_mul_le_mul_right (by rw [h2]; exact hstep)
      (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hy0))
  exact pmOrthoOffAzimGeOfCosLe_p35 hπ hkey

/-- (pm14) **The lifted-pair near window**: the chord-`2` bound on the
lifted pair chord shifts the lower `arccos` window of the projected
azimuth by the squared height DIFFERENCE `(t1 - t2) ^ 2 * ‖ax‖ ^ 2`. -/
private theorem pmOrthoOffTwoStepAzimGe_p35 {ax y1 y2 y1' y2' : V3} {t1 t2 : ℝ}
    (hax0 : ax ≠ (0:V3)) (hy10 : y1' ≠ (0:V3)) (hy20 : y2' ≠ (0:V3))
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax)
    (hy2 : y2 = y2' + t2 • ax)
    (hge : (2:ℝ) ≤ dist y1 y2)
    (hπ : azim 0 ax y1' y2' ≤ Real.pi) :
    Real.arccos ((‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2)
        / (2 * (‖y1'‖ * ‖y2'‖))) ≤ azim 0 ax y1' y2' := by
  have hncy1 := pmAxisOrthoNC_p35 hax0 hy10 hy1o
  have hncy2 := pmAxisOrthoNC_p35 hax0 hy20 hy2o
  have hcos := pmAzimOrthoCos_p35 hax0 hy10 hy20 hncy1 hncy2 hy1o hy2o
  have hwin := pmOrthoOffTwoDotLe_p35 hy1 hy1o hy2 hy2o hge
  have hstep : Real.cos (azim 0 ax y1' y2') * (‖y1'‖ * ‖y2'‖)
      ≤ (‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2) / 2 := by
    rw [hcos]; linarith
  have hd0 : (‖y1'‖ * ‖y2'‖ : ℝ) ≠ 0 := ne_of_gt
    (mul_pos (norm_pos_iff.mpr hy10) (norm_pos_iff.mpr hy20))
  have hkey : Real.cos (azim 0 ax y1' y2')
      ≤ (‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2)
        / (2 * (‖y1'‖ * ‖y2'‖)) := by
    have h2 := pmOrthoOffDivBridge_p35
      (‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2)
      (‖y1'‖ * ‖y2'‖) hd0
    exact le_of_mul_le_mul_right (by rw [h2]; exact hstep)
      (mul_pos (norm_pos_iff.mpr hy10) (norm_pos_iff.mpr hy20))
  exact pmOrthoOffAzimGeOfCosLe_p35 hπ hkey

/-- (pm14) **THE INTERMEDIATE-ARC WINDOW PACKAGE** (the (iii) capstone):
the full `d = 3` arc `u → y1 → y2 → w` with the diagonal endpoints
`u, w` in the axis plane, both intermediate points lifted
(`y1 = y1' + t1 • ax`, `y2 = y2' + t2 • ax`), the three consecutive
chords in `[2, cstab]`, the direction-feed order premises on the
projected azimuths — packages the chain displacement
`azim u w = azim u y1' + azim y1' y2' + azim y2' w` together with ALL
SIX windows: each projected step is capped by the clean far window
(the chord bound inherits through the projection) and floored by the
height-shifted near window (the chord-`2` bound on the LIFTED chord
shifts by `t ^ 2 * ‖ax‖ ^ 2` resp. the difference shift).  This is the
single call the winding assembly makes per intermediate arc; the
remaining kill (radius-dependent window squeeze, `k ∈ {5, 6}` gap,
wrap `Σ = 2π`) is the next lane's input. -/
theorem pmOrthoOffMidArcWindows_p35 {ax u w y1 y2 y1' y2' : V3}
    {t1 t2 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hy10 : y1' ≠ (0:V3)) (hy20 : y2' ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax) (hy2 : y2 = y2' + t2 • ax)
    (e1 : dist u y1 ≤ cstab) (e2 : dist y1 y2 ≤ cstab)
    (e3 : dist y2 w ≤ cstab)
    (f1 : (2:ℝ) ≤ dist u y1) (f2 : (2:ℝ) ≤ dist y1 y2)
    (f3 : (2:ℝ) ≤ dist y2 w)
    (h1 : azim 0 ax u y1' ≤ azim 0 ax u y2')
    (h2 : azim 0 ax u y2' ≤ azim 0 ax u w)
    (hp1 : azim 0 ax u y1' ≤ Real.pi) (hp2 : azim 0 ax y1' y2' ≤ Real.pi)
    (hp3 : azim 0 ax y2' w ≤ Real.pi) :
    azim 0 ax u w
      = azim 0 ax u y1' + azim 0 ax y1' y2' + azim 0 ax y2' w
    ∧ azim 0 ax u y1'
        ≤ Real.arccos ((‖u‖ ^ 2 + ‖y1'‖ ^ 2 - cstab ^ 2)
          / (2 * (‖u‖ * ‖y1'‖)))
    ∧ Real.arccos ((‖u‖ ^ 2 + ‖y1'‖ ^ 2 - 4 + t1 ^ 2 * ‖ax‖ ^ 2)
          / (2 * (‖u‖ * ‖y1'‖))) ≤ azim 0 ax u y1'
    ∧ azim 0 ax y1' y2'
        ≤ Real.arccos ((‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - cstab ^ 2)
          / (2 * (‖y1'‖ * ‖y2'‖)))
    ∧ Real.arccos ((‖y1'‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + (t1 - t2) ^ 2 * ‖ax‖ ^ 2)
          / (2 * (‖y1'‖ * ‖y2'‖))) ≤ azim 0 ax y1' y2'
    ∧ azim 0 ax y2' w
        ≤ Real.arccos ((‖y2'‖ ^ 2 + ‖w‖ ^ 2 - cstab ^ 2)
          / (2 * (‖y2'‖ * ‖w‖)))
    ∧ Real.arccos ((‖w‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + t2 ^ 2 * ‖ax‖ ^ 2)
          / (2 * (‖y2'‖ * ‖w‖))) ≤ azim 0 ax y2' w := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  have hncy1 := pmAxisOrthoNC_p35 hax0 hy10 hy1o
  have hncy2 := pmAxisOrthoNC_p35 hax0 hy20 hy2o
  -- the projected chords inherit the far bounds
  have hd1' : dist u y1' ≤ cstab := pmOrthoOffProjChordLe_p35 hU hy1 hy1o e1
  have hd3' : dist w y2' ≤ cstab := by
    refine pmOrthoOffProjChordLe_p35 hW hy2 hy2o ?_
    rw [dist_comm]
    exact e3
  have hspl := pmOrthoOffTwoPythDist_p35 hy1 hy1o hy2 hy2o
  have hsqn : (0:ℝ) ≤ (t1 - t2) ^ 2 * ‖ax‖ ^ 2 :=
    mul_nonneg (sq_nonneg (t1 - t2)) (sq_nonneg ‖ax‖)
  have hd12 : dist y1' y2' ≤ cstab := by
    have hsq : dist y1 y2 ^ 2 ≤ cstab ^ 2 :=
      pow_le_pow_left₀ (by simp : (0:ℝ) ≤ dist y1 y2) e2 2
    have hsq2 : dist y1' y2' ^ 2 ≤ cstab ^ 2 := by linarith
    by_contra hcon
    have hgt : cstab < dist y1' y2' := not_le.mp hcon
    have hc0 : (0:ℝ) ≤ cstab := le_of_lt (by norm_num [cstab])
    have hlt : cstab ^ 2 < dist y1' y2' ^ 2 :=
      (sq_lt_sq₀ hc0 (by simp : (0:ℝ) ≤ dist y1' y2')).mpr hgt
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pmOrthoArcChain3_p35 hax0 hncu hncy1 hncy2 hncw h1 h2
  · exact pmOrthoOffAzimWindowFar_p35 hax0 hu0 hy10 hU hy1o hd1' hp1
  · exact pmOrthoOffStepAzimGe_p35 hax0 hu0 hy10 hU hy1o hy1 f1 hp1
  · exact pmOrthoOffAzimWindowFar_p35 hax0 hy10 hy20 hy1o hy2o hd12 hp2
  · exact pmOrthoOffTwoStepAzimGe_p35 hax0 hy10 hy20 hy1o hy2o hy1 hy2 f2 hp2
  · -- far window for the (y2', w) step: the chord bound inherits through
    -- the projection; the dot window is read at the in-plane endpoint and
    -- commuted to the arc direction
    have hcosF := pmAzimOrthoCos_p35 hax0 hy20 hw0 hncy2 hncw hy2o hW
    have hdotF := pmDotNormDist_p35 w y2'
    have hcomm : ((y2' : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ))
        = ((w : Fin 3 → ℝ) ⬝ᵥ (y2' : Fin 3 → ℝ)) :=
      dotProduct_comm (y2' : Fin 3 → ℝ) (w : Fin 3 → ℝ)
    have hstepF : (‖y2'‖ ^ 2 + ‖w‖ ^ 2 - cstab ^ 2) / 2
        ≤ Real.cos (azim 0 ax y2' w) * (‖y2'‖ * ‖w‖) := by
      rw [hcosF, hcomm, hdotF]
      have h1' : dist w y2' ^ 2 ≤ cstab ^ 2 :=
        pow_le_pow_left₀ (by simp : (0:ℝ) ≤ dist w y2') hd3' 2
      linarith
    have hd0F : (‖y2'‖ * ‖w‖ : ℝ) ≠ 0 := ne_of_gt
      (mul_pos (norm_pos_iff.mpr hy20) (norm_pos_iff.mpr hw0))
    have hkeyF : (‖y2'‖ ^ 2 + ‖w‖ ^ 2 - cstab ^ 2) / (2 * (‖y2'‖ * ‖w‖))
        ≤ Real.cos (azim 0 ax y2' w) := by
      have hbr := pmOrthoOffDivBridge_p35 (‖y2'‖ ^ 2 + ‖w‖ ^ 2 - cstab ^ 2)
        (‖y2'‖ * ‖w‖) hd0F
      exact le_of_mul_le_mul_right (by rw [hbr]; exact hstepF)
        (mul_pos (norm_pos_iff.mpr hy20) (norm_pos_iff.mpr hw0))
    exact pmOrthoOffAzimLeOfCosGe_p35 hp3 hkeyF
  · -- near window for the (y2', w) step: the chord-2 bound on the lifted
    -- pair (w, y2) shifts by the y2-height
    have hcos := pmAzimOrthoCos_p35 hax0 hy20 hw0 hncy2 hncw hy2o hW
    have hwin := pmOrthoOffDotLe_p35 hW hy2 hy2o (by rw [dist_comm]; exact f3)
    have hstep : Real.cos (azim 0 ax y2' w) * (‖y2'‖ * ‖w‖)
        ≤ (‖w‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + t2 ^ 2 * ‖ax‖ ^ 2) / 2 := by
      rw [hcos, dotProduct_comm (y2' : Fin 3 → ℝ) (w : Fin 3 → ℝ)]; linarith
    have hd0 : (‖y2'‖ * ‖w‖ : ℝ) ≠ 0 := ne_of_gt
      (mul_pos (norm_pos_iff.mpr hy20) (norm_pos_iff.mpr hw0))
    have hkey : Real.cos (azim 0 ax y2' w)
        ≤ (‖w‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + t2 ^ 2 * ‖ax‖ ^ 2)
          / (2 * (‖y2'‖ * ‖w‖)) := by
      have hbr := pmOrthoOffDivBridge_p35
        (‖w‖ ^ 2 + ‖y2'‖ ^ 2 - 4 + t2 ^ 2 * ‖ax‖ ^ 2) (‖y2'‖ * ‖w‖) hd0
      exact le_of_mul_le_mul_right (by rw [hbr]; exact hstep)
        (mul_pos (norm_pos_iff.mpr hy20) (norm_pos_iff.mpr hw0))
    exact pmOrthoOffAzimGeOfCosLe_p35 hp3 hkey

-- pm14 axcheck tail (probe only; dropped from the kit proper)
/-! ## planemiss15 rungs (lkgrqui-planemiss15-w3, 2026-10-28)

The (iii) branch continues with the two residual sub-blocks of the
off-plane intermediate-point account.  **(iii-b) the in-plane partner
specialization**: when the arc tail `y2` sits IN the axis plane
(`t2 = 0`), the pm13 height ceiling instantiates at the `(u, y2)` (resp.
`(w, y2)`) pair — the lifted `y1` has both its chords ring-bounded, so its
squared height drops under `cstab ^ 2 - dist u y2 ^ 2 / 4` (numeric form
`<= cstab ^ 2 - 1`), the projected radius picks up the coupling floor
`4 - cstab ^ 2 + dist u y2 ^ 2 / 4`, the step-2 near window degenerates to
the plain `t1`-shift, and a failed (iii-a) clamp quadrant forces the
narrowed norm cap `norm y1 ^ 2 < cstab ^ 2 + 25 / 4 - dist u y2 ^ 2 / 4`.
**(iii-a) the radius-coupled window squeeze, conditional-form core**: the
pm14 warning stands — ONE arc of four-point window data has free
instances, so the kill consumes the SECOND arc plus the wrap
`Sigma = 2 * pi`.  Engine: a projected pair with both norms `>= 2` and one
`>= 5/2` has its clean far window squeezed under `arccos (11899/100000)`
(`11899/100000` is the exact minimum of `(p^2 + q^2 - cstab^2)/(2 p q)` on
that region, attained at `(2, 5/2)`); three such steps sum under
`3 * phi`, `phi := arccos (11899/100000)`, and the triple-angle identity
gives `3 * phi < 2 * pi - beta` (`cos (3 phi) = 4 c^3 - 3 c
<= -35023/100000 < -10601/80000 = cos beta`), so EITHER arc's displacement
is too short against the far-arc split on the in-plane diagonal pair
`(w, u)` — both branches die through `azim_compl`.  The honest residual of
(iii-a): the sub-`5/2` projection quadrant (some lifted projection below
the clamp — the pm9 tiny-azimuth phenomenon) is NOT killed here; the
(iii-b) in-plane-partner coupling pieces are its designated feed.  All
pieces are new lemmas with zero `sorry`; the residual root
`pmPlaneCrowding_p35` is untouched. -/

/-- (pm15, iii-a) Triple-angle identity (private `sin`-free route through
both `cos 2x` forms). -/
theorem pmOrthoCosThreeMul_p35 (x : ℝ) :
    Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := by
  have h1 : Real.cos (3 * x) = Real.cos (2 * x + x) := by congr 1; ring
  rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  have hA := Real.cos_two_mul x
  have hB := Real.cos_two_mul' x
  have hs2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith
  linear_combination -2 * Real.cos x * hs2

/-- (pm12, G1a) **Span bridge**: a vector in the span of two dart vertices
dots the dart's cross-product axis to zero (`u, w` two-use: the root's `hu`
/ `hw` put both diagonal endpoints into the dart plane). -/
theorem pm12SpanDotCross_p35 {a b u : V3} {c d : ℝ}
    (hu : u - 0 = c • (a - 0) + d • (b - 0)) :
    (u : Fin 3 → ℝ) ⬝ᵥ
      (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ)) = 0 := by
  rw [sub_zero] at hu
  have hcoe : ((c • a + d • b : V3) : Fin 3 → ℝ)
      = c • ((a : V3) : Fin 3 → ℝ) + d • ((b : V3) : Fin 3 → ℝ) := rfl
  rw [hu]
  simp only [sub_zero]
  rw [hcoe, pmDotAddL_p35, pmDotSmulL_p35, pmDotSmulL_p35,
    dot_self_cross, dot_cross_self]
  ring

/-- (pm12, G1c) **Ring annulus**: every ring vertex sits in the closed
annulus `2 <= ‖vv i|| <= 2 * h0`. -/
theorem pm12Annulus_p35 {s : ScsV39} {vv : ℕ → V3} (hBB : BBsV39 s vv)
    (i : ℕ) : (2:ℝ) ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := by
  have hx : vv i ∈ ballAnnulus := hBB.1 (Set.mem_range_self i)
  unfold ballAnnulus at hx
  obtain ⟨h1, h2⟩ := hx
  have h2' : ¬ ‖vv i‖ < 2 := fun hl =>
    h2 (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
  have hb := Metric.mem_closedBall.mp h1
  rw [dist_zero_right] at hb
  exact ⟨le_of_not_gt h2', hb⟩

/-- (pm12, G1c) **Ring vertex nonzeroness** (annulus floor `2`). -/
theorem pm12Ne0_p35 {s : ScsV39} {vv : ℕ → V3} (hBB : BBsV39 s vv)
    (i : ℕ) : vv i ≠ (0:V3) := by
  intro hz
  have h2 := pm12Annulus_p35 hBB i
  rw [hz] at h2
  norm_num at h2

/-- (pm12, G1b) **Residue transport**: a `k`-periodic ring is invariant
under replacing an index by its residue. -/
theorem pm12ResDance_p35 {vv : ℕ → V3} {k : ℕ}
    (hper : Periodic vv k) (m : ℕ) : vv (m % k) = vv m := by
  have hstep : ∀ n : ℕ, vv (m % k + k * n) = vv (m % k) := by
    intro n
    induction n with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ n ih =>
      have hst : m % k + k * (n + 1) = (m % k + k * n) + k := by ring
      rw [hst, hper, ih]
  have hm : m % k + k * (m / k) = m := by
    have h := Nat.mod_add_div' m k
    rw [Nat.mul_comm (m / k) k] at h
    exact h
  have hz := hstep (m / k)
  rw [hm] at hz
  exact hz.symm


/-- (pm12, G1b) **Mod-4 arithmetic**: adding a full period is transparent. -/
theorem pm12Mod4Add4_p35 (x : ℕ) : (x + 4) % 4 = x % 4 := by
  rw [Nat.add_mod, Nat.mod_self, Nat.add_zero]
  exact Nat.mod_mod_of_dvd x (dvd_refl 4)

/-- (pm12, G1b) **Mod-4 arithmetic** (equational, no `omega` on compound
moduli): `y % 4 = (x + 3) % 4` is equivalent to `x % 4 = (y + 1) % 4`. -/
theorem pm12Mod4Sub3_p35 {x y : ℕ} (h : y % 4 = (x % 4 + 3) % 4) :
    x % 4 = (y + 1) % 4 := by
  have e1 : (y + 1) % 4 = (y % 4 + 1) % 4 := (Nat.mod_add_mod y 4 1).symm
  have e2 : (y % 4 + 1) % 4 = ((x % 4 + 3) % 4 + 1) % 4 := by rw [h]
  have e3 : ((x % 4 + 3) % 4 + 1) % 4 = (x % 4 + 4) % 4 := by
    rw [Nat.mod_add_mod]
  have h5 : (x % 4 + 4) % 4 = (x % 4) % 4 := pm12Mod4Add4_p35 (x % 4)
  rw [e1, e2, e3, h5, Nat.mod_mod_of_dvd x (dvd_refl 4)]

/-- (pm12, G1c) **Consecutive-edge floor**: the `a`-conjunct of `isScsV39`
(read at residues, transported by periodicity) gives
`2 <= dist (vv i) (vv (i + 1))` along the ring. -/
theorem pm12EdgeGe2_p35 {s : ScsV39} {vv : ℕ → V3} (hscs : isScsV39 s)
    (hBB : BBsV39 s vv) (hk0 : 0 < s.k) (i : ℕ) :
    (2:ℝ) ≤ dist (vv i) (vv (i + 1)) := by
  have hik : i % s.k < s.k := Nat.mod_lt _ hk0
  have hjk : (i + 1) % s.k < s.k := Nat.mod_lt _ hk0
  have hne : i % s.k ≠ (i + 1) % s.k := by
    intro he
    have h1 : i % s.k + i / s.k * s.k = i := Nat.mod_add_div' i s.k
    have h2 : (i + 1) % s.k + (i + 1) / s.k * s.k = i + 1 :=
      Nat.mod_add_div' (i + 1) s.k
    rw [← he] at h2
    have hle : i / s.k ≤ (i + 1) / s.k := Nat.div_le_div_right (Nat.le_succ i)
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at h2; omega
    · have hsucc : i / s.k + 1 ≤ (i + 1) / s.k := Nat.succ_le_of_lt hlt
      have hmul : i / s.k * s.k + s.k ≤ (i + 1) / s.k * s.k := by
        have h3 : i / s.k * s.k + s.k = (i / s.k + 1) * s.k := by ring
        rw [h3, Nat.mul_comm (i / s.k + 1) s.k, Nat.mul_comm ((i + 1) / s.k) s.k]
        exact Nat.mul_le_mul_left s.k hsucc
      have hk3 : 3 ≤ s.k := hscs.2.1
      omega
  have h16 := hscs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.left (i % s.k) ((i + 1) % s.k)
    ⟨hik, hjk, hne⟩
  have hd := (hBB.2.2.1 (i % s.k) ((i + 1) % s.k)).1
  rw [← pm12ResDance_p35 hBB.2.1 i, ← pm12ResDance_p35 hBB.2.1 (i + 1)]
  exact le_trans h16 hd

/-- (pm12, G1c) **Consecutive-edge ceiling**: `3 < k` makes the `b`-conjunct
clamp every consecutive chord: `dist (vv i) (vv (i+1)) <= cstab`. -/
theorem pm12EdgeLeCstab_p35 {s : ScsV39} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hBB : BBsV39 s vv) (hk4 : 4 ≤ s.k) (i : ℕ) :
    dist (vv i) (vv (i + 1)) ≤ cstab :=
  le_trans (hBB.2.2.1 i (i + 1)).2
    (hscs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.left i (by omega))

/-- (pm12, G1c) **Diagonal floor at residues**: two distinct in-range
residues meet at chord at least `2` (the pairwise `a`-conjunct + the `BB`
distance conjunct). -/
theorem pm12ChordGe2_p35 {s : ScsV39} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hBB : BBsV39 s vv) {i j : ℕ}
    (hi : i < s.k) (hj : j < s.k) (hne : i ≠ j) :
    (2:ℝ) ≤ dist (vv i) (vv j) :=
  le_trans (hscs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.left i j ⟨hi, hj, hne⟩)
    (hBB.2.2.1 i j).1

/-- (pm12, G1b) **The diagonal gap** (ring bookkeeping): two diagonal
residues `a, b` with `4 <= k`, neither equal nor consecutive on either side,
sit at forward gap `2, 3` or `4` — the forward arc from `vv a` to `vv b`
carries two, three, or four steps. -/
theorem pm12DiagGap_p35 {k a b : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6)
    (ha : a < k) (hb : b < k) (h0 : ¬(a = b)) (h1 : ¬((a + 1) % k = b))
    (h2 : ¬((b + 1) % k = a)) :
    b = (a + 2) % k ∨ b = (a + 3) % k ∨ b = (a + 4) % k := by
  rcases Nat.lt_or_ge a b with hlt | hle
  · -- forward gap g = b - a in {1, ..., k-1}
    have g1 : b - a ≠ 1 := by
      intro he
      refine h1 ?_
      rw [show a + 1 = b from by omega]
      exact Nat.mod_eq_of_lt hb
    have gk1 : b - a ≠ k - 1 := by
      intro he
      refine h2 ?_
      have hab : b + 1 = a + k := by omega
      rw [hab, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt ha
    rcases Nat.lt_or_ge (b - a) 5 with h5 | h5
    · rcases Nat.lt_or_ge (b - a) 4 with h4 | h4
      · have hgb : b - a = 2 ∨ b - a = 3 := by omega
        rcases hgb with hg | hg
        · refine Or.inl ?_
          rw [show a + 2 = b from by omega]
          exact (Nat.mod_eq_of_lt hb).symm
        · refine Or.inr (Or.inl ?_)
          rw [show a + 3 = b from by omega]
          exact (Nat.mod_eq_of_lt hb).symm
      · have hgb : b - a = 4 := by omega
        refine Or.inr (Or.inr ?_)
        rw [show a + 4 = b from by omega]
        exact (Nat.mod_eq_of_lt hb).symm
    · -- g = 5 with k <= 6 forces g = k - 1: dead
      omega
  · -- backward: forward gap g = b + k - a in {1, ..., k-1}
    have g1 : b + k - a ≠ 1 := by
      intro he
      refine h1 ?_
      have hab : a + 1 = b + k := by omega
      rw [hab, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hb
    have gk1 : b + k - a ≠ k - 1 := by
      intro he
      rcases Nat.lt_or_ge (b + 1) k with hbk | hbk
      · refine h2 ?_
        have hab : b + 1 = a := by omega
        rw [hab]
        exact Nat.mod_eq_of_lt ha
      · have hab : b + 1 = k := by omega
        have hak : a = k := by omega
        omega
    rcases Nat.lt_or_ge (b + k - a) 5 with h5 | h5
    · rcases Nat.lt_or_ge (b + k - a) 4 with h4 | h4
      · have hgb : b + k - a = 2 ∨ b + k - a = 3 := by omega
        rcases hgb with hg | hg
        · refine Or.inl ?_
          have hsum3 : a + 2 = b + k := by omega
          rw [hsum3, Nat.add_mod_right]
          exact (Nat.mod_eq_of_lt hb).symm
        · refine Or.inr (Or.inl ?_)
          have hsum3 : a + 3 = b + k := by omega
          rw [hsum3, Nat.add_mod_right]
          exact (Nat.mod_eq_of_lt hb).symm
      · have hgb : b + k - a = 4 := by omega
        refine Or.inr (Or.inr ?_)
        have hsum3 : a + 4 = b + k := by omega
        rw [hsum3, Nat.add_mod_right]
        exact (Nat.mod_eq_of_lt hb).symm
    · -- g >= 5 with k <= 6 forces g = k: dead
      omega

/-- (pm12, G1d) **The projection witness**: every ring vertex splits as
`vv i = y' + t • ax` with `y'` axis-orthogonal and `t >= 0` (the height is
the globalized dart half-space reading).  The nonvanishing of `y'` is the
open degeneracy branch (RECON R3) and is carried explicitly upstream. -/
theorem pm12ProjWit_p35 {vv : ℕ → V3} {ax : V3} (hax0 : ax ≠ (0:V3))
    (hdot : ∀ l : ℕ, (0:ℝ) ≤ (vv l : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) (i : ℕ) :
    ∃ y' : V3, ∃ t : ℝ, vv i = y' + t • ax ∧
      ((y' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0 ∧ (0:ℝ) ≤ t) := by
  have hpos : (0:ℝ) < ((ax : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) := by
    rw [← pmNormSqDot_p35 ax]
    exact pow_pos (norm_pos_iff.mpr hax0) 2
  refine ⟨vv i - ((vv i : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) /
      (((ax : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ))) • ax,
    (vv i : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) /
      (((ax : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)),
    pmOrthoProjRepr_p35, pmOrthoProjOrthoC_p35 hax0, ?_⟩
  exact div_nonneg (hdot i) (le_of_lt hpos)

/-- (pm12 W2a, T0) **Tri-orthogonal triple product**: for three vectors
orthogonal to a common nonzero axis, the scalar triple product vanishes. -/
theorem pm12OrthoTriple_p35 {ax x y z : Fin 3 → ℝ}
    (hax0 : ax ≠ 0) (hx : x ⬝ᵥ ax = 0) (hy : y ⬝ᵥ ax = 0)
    (hz : z ⬝ᵥ ax = 0) :
    x ⬝ᵥ crossProduct y z = 0 := by
  have hxe : x 0 * ax 0 + x 1 * ax 1 + x 2 * ax 2 = 0 := by
    have := hx
    simp [dotProduct, Fin.sum_univ_three] at this
    linarith
  have hye : y 0 * ax 0 + y 1 * ax 1 + y 2 * ax 2 = 0 := by
    have := hy
    simp [dotProduct, Fin.sum_univ_three] at this
    linarith
  have hze : z 0 * ax 0 + z 1 * ax 1 + z 2 * ax 2 = 0 := by
    have := hz
    simp [dotProduct, Fin.sum_univ_three] at this
    linarith
  have hd : x ⬝ᵥ crossProduct y z
      = x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2)
        + x 2 * (y 0 * z 1 - y 1 * z 0) := by
    rw [cross_apply]
    simp [dotProduct, Fin.sum_univ_three, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  rw [hd]
  by_cases ha0 : ax 0 = 0
  · by_cases ha1 : ax 1 = 0
    · have ha2n : ax 2 ≠ 0 := by
        intro hc
        exact hax0 (by funext i; fin_cases i <;> simp [ha0, ha1, hc])
      have hx2 : x 2 = 0 := by
        have h2 := hxe
        simp [ha0, ha1] at h2
        rcases h2 with hc | hc
        · exact hc
        · exact absurd hc ha2n
      have hy2 : y 2 = 0 := by
        have h2 := hye
        simp [ha0, ha1] at h2
        rcases h2 with hc | hc
        · exact hc
        · exact absurd hc ha2n
      have hz2 : z 2 = 0 := by
        have h2 := hze
        simp [ha0, ha1] at h2
        rcases h2 with hc | hc
        · exact hc
        · exact absurd hc ha2n
      simp [hx2, hy2, hz2]
    · have ha1n : ax 1 ≠ 0 := ha1
      have hx1 : x 1 = -(x 2 * ax 2) / ax 1 := by
        have h2 := hxe; simp [ha0] at h2; field_simp
        try linarith
      have hy1 : y 1 = -(y 2 * ax 2) / ax 1 := by
        have h2 := hye; simp [ha0] at h2; field_simp
        try linarith
      have hz1 : z 1 = -(z 2 * ax 2) / ax 1 := by
        have h2 := hze; simp [ha0] at h2; field_simp
        try linarith
      rw [hx1, hy1, hz1]
      field_simp
      ring
  · have ha0n : ax 0 ≠ 0 := ha0
    have hx0 : x 0 = -(x 1 * ax 1 + x 2 * ax 2) / ax 0 := by
      have h2 := hxe; field_simp
      try linarith
    have hy0 : y 0 = -(y 1 * ax 1 + y 2 * ax 2) / ax 0 := by
      have h2 := hye; field_simp
      try linarith
    have hz0 : z 0 = -(z 1 * ax 1 + z 2 * ax 2) / ax 0 := by
      have h2 := hze; field_simp
      try linarith
    rw [hx0, hy0, hz0]
    field_simp
    ring
/-! ## planemiss12 W3a rungs (pm12-w3a, 2026-10-28)

The `hFeed` slot audit.  pm12-w2a §3.4 carried the minimal-supplement
proposal "prove an in-ring polar-angle monotonicity lemma, then assemble
the twenty items".  This wave's finding OVERTURNS that proposal: the
twenty-item conjunction is INTERNALLY CONTRADICTORY — no monotonicity
lemma can assemble it, because the tau-frame (`w`-endpoint) items are the
complement-frame negations of the u-frame items:

* the order pair `g1` (`azim u y1' <= azim u y2'`) and the tau order
  `t1a` (`azim w y2' <= azim w y1'`) are, through the azimuth chain law
  (`pmAzimNormalChain_p35`, legality = `g1`/`g2`) and `azim_compl`, the
  two halves of `a <= b` and `b <= a` for `a := azim u y1'`,
  `b := azim u y2'` — forcing `a = b`;
* the `pi` bounds `gp1` + `tp3` (a pair of complementary directions)
  force `azim u y1' in {0, pi}`, and `gp3` + `tp1` force
  `azim y2' w = pi` exactly;
* chaining (`g2` legality) then reads
  `azim u w = azim u y2' + azim y2' w` with both summands pinned at
  `pi` — i.e. `azim u w = 2 * pi`, contradicting `azim_lt_two_pi`.

The same algebra exposes the escape azimuths (`azim u w in {0, pi}`, i.e.
`w` on the closed ray of `u`) and kills them by the annulus + diagonal
window.  It also shows what the CORRECT reversed-frame feed is: a
forward-ordered arc reads in the complement frame as the order-reversed
monotone triple `azim w u <= azim w y1' <= azim w y2'` with exact
complement identities — the honest closed form of the w2a "ring
polar-angle monotonicity" supplement.  Three closed pieces:

* `pm12w3aRayDistFalse_p35` — the two degenerate-ray kills.
* `pm12w3aRevFrame_p35` — the complement-frame monotonicity law (the
  corrected `tau`-frame feed, drop-in for any repaired consumer).
* `pm12w3aFeedContra_p35` — THE FEED-SLOT REFUTATION: the `hFeed`
  twenty-item conjunction (verbatim type) + the slot's own `hR3axis`
  consequence + the `u`/`w` annulus and diagonal window is `False`.

Assembly note (the frozen tree stays verbatim; total assembly is the
orchestrator's): at the `k = 6, d = 3` branch of `pm12HrootTree_p35`
every premise of `pm12w3aFeedContra_p35` is in context once `hFeed` is
instantiated at the branch axis and the four projections (the lane
DELIVERY carries the exact instantiation line).  Since the twenty azimuth
data are jointly unsatisfiable, the branch closes WITHOUT any deep-axis
analysis and WITHOUT `pm12K6Arc3_p35` / `hG5sub4720`. -/

/-- (pm12 W3a) **Degenerate-ray kill**: two annulus vectors of the axis
plane whose azimuth is degenerate (`0` — same closed ray, or `pi` —
opposite rays) violate the diagonal window: the same-ray case collapses
the distance under `2`, the opposite-ray case pushes it over `cstab`. -/
theorem pm12w3aRayDistFalse_p35 {ax u w : V3}
    (hax0 : ax ≠ (0:V3)) (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hdist2 : (2:ℝ) ≤ dist u w) (hdistc : dist u w ≤ cstab)
    (hC : azim 0 ax u w = 0 ∨ azim 0 ax u w = Real.pi) : False := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  have hcos := pmAzimOrthoCos_p35 hax0 hu0 hw0 hncu hncw hU hW
  have hdn := pmDotNormDist_p35 u w
  have hh02 : (2:ℝ) * h0 - 2 = 13 / 25 := by norm_num [h0]
  rcases hC with h0 | hpi
  · rw [h0, Real.cos_zero] at hcos
    have hcos2 : (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) = ‖u‖ * ‖w‖ := by
      rw [← hcos]; ring
    have hsq2 : dist u w ^ 2 = (‖u‖ - ‖w‖) ^ 2 := by
      have h1 : dist u w ^ 2
          = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * ((u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)) := by
        rw [hdn]; ring
      rw [h1, hcos2]; ring
    have e1 : ‖u‖ - ‖w‖ ≤ 13 / 25 := by linarith
    have e3 : -(13:ℝ) / 25 ≤ ‖u‖ - ‖w‖ := by linarith
    have hcap : (‖u‖ - ‖w‖) ^ 2 ≤ (13:ℝ) ^ 2 / (25:ℝ) ^ 2 := by
      nlinarith [e1, e3]
    have hge4 : (4:ℝ) ≤ dist u w ^ 2 := by
      nlinarith [hdist2, (show (0:ℝ) ≤ dist u w from dist_nonneg)]
    linarith
  · rw [hpi, Real.cos_pi] at hcos
    have hcos2 : (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) = -(‖u‖ * ‖w‖) := by
      rw [← hcos]; ring
    have hsq2 : dist u w ^ 2 = (‖u‖ + ‖w‖) ^ 2 := by
      have h1 : dist u w ^ 2
          = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * ((u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)) := by
        rw [hdn]; ring
      rw [h1, hcos2]; ring
    have h4 : (4:ℝ) ≤ ‖u‖ + ‖w‖ := by linarith
    have hge16 : (16:ℝ) ≤ dist u w ^ 2 := by
      nlinarith [hsq2, h4, (show (0:ℝ) ≤ ‖u‖ + ‖w‖ from by linarith)]
    have hge4 : (4:ℝ) ≤ dist u w := by
      nlinarith [hge16, (show (0:ℝ) ≤ dist u w from dist_nonneg)]
    have hc4 : (cstab:ℝ) < 4 := by norm_num [cstab]
    linarith

end Kepler.Text
