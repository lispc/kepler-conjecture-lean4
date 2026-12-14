/-
Kepler.Text.Local.LA35.PlaneMissW4 — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.PlaneMissW3

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## planemiss12 W4c rungs (pm12-w4corners, 2026-10-28)

Closing the two honest residual corners of the W3c delivery (§3):

* **R-w3c-1** — the `k = 5, gap-3` `p`-witness corner (`vv (p%5+1)` strictly
  off the dart plane, `vv (p%5+2)` lifted, `vv (p%5+4)` in the plane): the
  W3c sketch under-sized this kill (its two-step "clamp `‖w‖`, then push
  `‖v4‖ > 2h0`" chain has NEGATIVE margin at the true worst case); the
  working kill is a JOINT three-chord squeeze:
  - the free darts (the two lifted ring points read every in-plane ring
    point with strictly positive weight) pin `pi <= azim u w`,
    `azim w u <= pi`, `azim w v4 <= pi`, hence the diagonal sits in the
    small-azimuth window `2*alpha <= azim w u <= beta` and the edge
    `w–v4` in `[alpha, azim w u - alpha]`;
  - the arc-sum pin (`pm12w4cArcSumPin_p35`) lower-bounds the cosine PAIR
    `cos(azim w v4) + cos(azim w u - azim w v4)` by the endpoint value
    `(1 + cos th) * cos alpha + sin th * sin alpha` (reflection at `th/2`),
    rationalized via `sin beta >= 9911/10000`, `sin alpha >= 7284/10000`;
  - `b*E1 + a*E2` over the two edge chords plus the diagonal window
    `dist u w <= cstab` (with `cos(2 alpha) = -967039/15752961` exact)
    squeeze the norm sum `‖u‖ + ‖w‖` under `1033/250 = 4.132` while the
    chord geometry pushes it over `4 * S0 > 5.26` (Case A') or against the
    product cap `3969/625` (Case B') — contradiction on both branches.

* **R-w3c-2** — NOT closed this lane (honest gap, see the lane DELIVERY):
  the `k6d2` case-B `y1`-in-plane leaf splits into four height sub-cases of
  `v4`/`v5`, each needing a fresh window assembly of the same squeeze; the
  budget went to landing R-w3c-1 end-to-end first.

All pieces are new lemmas with zero `sorry`; the W1/W2a/W2b/W3a/W3b/W3c
kits, the G7 tree `pm12HrootTree_p35` and the residual root
`pmPlaneCrowding_p35` are untouched. -/

/-! ### W4c numeric window pieces -/

/-- (pm12 W4c) **Free-dart read, lifted head**: the ring dart `(x, y)` with
`y` lifted off the dart plane (`y = y' + t • ax`, `t > 0`) reads the
in-plane ring point `z` as `-t * ((x × z) ⬝ ax)`, forcing
`pi <= azim 0 ax x z`. -/
theorem pm12w4cDartHighHead_p35 {ax x y y' z : V3} {t : ℝ}
    (hax0 : ax ≠ (0:V3)) (hx0 : x ≠ (0:V3)) (hz0 : z ≠ (0:V3))
    (hX : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hZ : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hy : y = y' + t • ax)
    (hYo : ((y' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht : (0:ℝ) < t)
    (hncx : ¬ Collinear3 0 ax x) (hncz : ¬ Collinear3 0 ax z)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hz2 : (2:ℝ) ≤ ‖z‖) (hza : ‖z‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist x z)
    (hr : (0:ℝ) ≤ (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((y : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z : V3) : Fin 3 → ℝ)) :
    Real.pi ≤ azim 0 ax x z := by
  have hax0' : ((ax : V3) : Fin 3 → ℝ) ≠ 0 := fun h => hax0 (pmOfLpEqZero_p35 h)
  have hb1 : (crossProduct ((x : V3) : Fin 3 → ℝ)
        ((y : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z : V3) : Fin 3 → ℝ)
      = ((x : V3) : Fin 3 → ℝ) ⬝ᵥ
        crossProduct ((y : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) := by
    rw [pmDetCyc_p35, dotProduct_comm]
  have hb2 : (crossProduct ((x : V3) : Fin 3 → ℝ)
        ((z : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)
      = ((x : V3) : Fin 3 → ℝ) ⬝ᵥ
        crossProduct ((z : V3) : Fin 3 → ℝ) ((ax : V3) : Fin 3 → ℝ) := by
    rw [pmDetCyc_p35, dotProduct_comm]
  have hread := pm12w3cDartRead_p35 (ax := ((ax : V3) : Fin 3 → ℝ))
    (a := ((x : V3) : Fin 3 → ℝ)) (b := ((y : V3) : Fin 3 → ℝ))
    (x := ((z : V3) : Fin 3 → ℝ)) (a' := ((x : V3) : Fin 3 → ℝ))
    (b' := ((y' : V3) : Fin 3 → ℝ)) (s := 0) (t := t) hax0'
    (show ((x : V3) : Fin 3 → ℝ)
      = ((x : V3) : Fin 3 → ℝ) + 0 • ((ax : V3) : Fin 3 → ℝ) from by simp)
    (show ((y : V3) : Fin 3 → ℝ)
      = ((y' : V3) : Fin 3 → ℝ) + t • ((ax : V3) : Fin 3 → ℝ) from by rw [hy]; rfl)
    hX hYo hZ
  rw [zero_mul, zero_sub] at hread
  rw [hb1, hread] at hr
  -- hr : 0 <= -t * (x ⬝ (z × ax))
  have hprod : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ
      crossProduct ((z : V3) : Fin 3 → ℝ) ((ax : V3) : Fin 3 → ℝ) ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have hgt : (0:ℝ) < t * (((x : V3) : Fin 3 → ℝ) ⬝ᵥ
        crossProduct ((z : V3) : Fin 3 → ℝ) ((ax : V3) : Fin 3 → ℝ)) := by
      nlinarith
    linarith
  rw [← hb2] at hprod
  exact pm12w3cAzGe_p35 hax0 hx0 hz0 hX hZ hx2 hxa hz2 hza hd hprod

/-- (pm12 W4c) **Free-dart read, lifted tail**: the ring dart `(x, y)` with
`x` lifted off the dart plane (`x = x' + t • ax`, `t > 0`) reads the
in-plane ring point `z` as `t * ((y × z) ⬝ ax)`, forcing
`azim 0 ax y z <= pi`. -/
theorem pm12w4cDartHighTail_p35 {ax x x' y z : V3} {t : ℝ}
    (hax0 : ax ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hz0 : z ≠ (0:V3))
    (hY : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hZ : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hx : x = x' + t • ax)
    (hXo : ((x' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht : (0:ℝ) < t)
    (hncy : ¬ Collinear3 0 ax y) (hncz : ¬ Collinear3 0 ax z)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hz2 : (2:ℝ) ≤ ‖z‖) (hza : ‖z‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist y z)
    (hr : (0:ℝ) ≤ (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((y : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z : V3) : Fin 3 → ℝ)) :
    azim 0 ax y z ≤ Real.pi := by
  have hax0' : ((ax : V3) : Fin 3 → ℝ) ≠ 0 := fun h => hax0 (pmOfLpEqZero_p35 h)
  have hb1 : (crossProduct ((x : V3) : Fin 3 → ℝ)
        ((y : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z : V3) : Fin 3 → ℝ)
      = ((x : V3) : Fin 3 → ℝ) ⬝ᵥ
        crossProduct ((y : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) := by
    rw [pmDetCyc_p35, dotProduct_comm]
  have hsplit : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ
      crossProduct ((y : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ)
      = t * (crossProduct ((y : V3) : Fin 3 → ℝ)
        ((z : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) := by
    have hread := pm12w3cDartRead_p35 (ax := ((ax : V3) : Fin 3 → ℝ))
      (a := ((x : V3) : Fin 3 → ℝ)) (b := ((y : V3) : Fin 3 → ℝ))
      (x := ((z : V3) : Fin 3 → ℝ)) (a' := ((x' : V3) : Fin 3 → ℝ))
      (b' := ((y : V3) : Fin 3 → ℝ)) (s := t) (t := 0) hax0'
      (show ((x : V3) : Fin 3 → ℝ)
        = ((x' : V3) : Fin 3 → ℝ) + t • ((ax : V3) : Fin 3 → ℝ) from by rw [hx]; rfl)
      (show ((y : V3) : Fin 3 → ℝ)
        = ((y : V3) : Fin 3 → ℝ) + 0 • ((ax : V3) : Fin 3 → ℝ) from by simp)
      hXo hY hZ
    rw [hread, zero_mul, sub_zero,
      dotProduct_comm ((ax : V3) : Fin 3 → ℝ)
        (crossProduct ((y : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ))]
  rw [hb1, hsplit] at hr
  -- hr : 0 <= t * ((y × z) ⬝ ax)
  have hsign : (0:ℝ) ≤ (crossProduct ((y : V3) : Fin 3 → ℝ)
      ((z : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) := by
    by_contra hcon
    push_neg at hcon
    have hlt : (0:ℝ) > t * ((crossProduct ((y : V3) : Fin 3 → ℝ)
        ((z : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
      nlinarith
    linarith
  exact pm12w3cAzLe_p35 hax0 hy0 hz0 hY hZ hy2 hya hz2 hza hd hsign

/-! ### W4c the three-chord squeeze (the R-w3c-1 kill) -/

/-- (pm12 W4c-B2) monotone step: for `2 <= c <= 63/25` and `T <= 1 + 2719/3969`,
`t ↦ 8 - 2t² + 4tT` is minimized at `t = 63/25` (`2*(63/25 + t) > 4T`
throughout the interval), and shrinking `T` to `T0` only shrinks the value. -/
private theorem pm12w4cb2MonoStep2_p35 {c T T0 : ℝ}
    (hc2 : (2:ℝ) ≤ c) (hcM : c ≤ (63:ℝ)/25) (hT : T ≤ 1 + (2719:ℝ)/3969)
    (hT0 : T0 ≤ T) :
    (8:ℝ) - 2 * ((63:ℝ)/25) ^ 2 + 4 * ((63:ℝ)/25) * T0
      ≤ 8 - 2 * c ^ 2 + 4 * c * T := by
  have hf1 : (2:ℝ) * ((63:ℝ)/25 + c) - 4 * T ≥ 0 := by linarith
  have key : (0:ℝ) ≤ ((63:ℝ)/25 - c) * (2 * ((63:ℝ)/25 + c) - 4 * T) := by
    apply mul_nonneg <;> linarith
  have hid : ((63:ℝ)/25 - c) * (2 * ((63:ℝ)/25 + c) - 4 * T)
      = (8 - 2 * c ^ 2 + 4 * c * T)
        - (8 - 2 * ((63:ℝ)/25) ^ 2 + 4 * ((63:ℝ)/25) * T) := by ring
  have h4CM : (0:ℝ) ≤ 4 * ((63:ℝ)/25) := by norm_num
  have hT0s := mul_le_mul_of_nonneg hT0 h4CM
  linarith

/-- (pm12 W4c-B2) **THE BRANCH-2 JOINT-X KILL**: the three-chord
configuration of `pm12w4cTriChordSqueeze_p35` WITHOUT the product-side
hypothesis — the complementary branch `2*pp*S0 < s*(c1+2)` (which reads no
product side at all).  See the section docstring for the kill chain. -/
private theorem pm12w4cb2JointX_p35 {ax u w v4 : V3}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hv0 : v4 ≠ (0:V3))
    (hncu : ¬ Collinear3 0 ax u) (hncw : ¬ Collinear3 0 ax w)
    (hncv : ¬ Collinear3 0 ax v4)
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hV : ((v4 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hv2 : (2:ℝ) ≤ ‖v4‖) (hva : ‖v4‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hgwv : (2:ℝ) ≤ dist w v4)
    (hgvu : (2:ℝ) ≤ dist v4 u)
    (hwule : azim 0 ax w u ≤ Real.pi)
    (hvwle : azim 0 ax w v4 ≤ Real.pi)
    (hord : azim 0 ax u w ≤ azim 0 ax u v4) :
    False := by
  set th : ℝ := azim 0 ax w u with hthd
  set cw : ℝ := azim 0 ax w v4 with hcwd
  have hth0 : (0:ℝ) ≤ th := azim_nonneg 0 ax w u
  have hthπ : th ≤ Real.pi := hwule
  have hcw0 : (0:ℝ) ≤ cw := azim_nonneg 0 ax w v4
  -- complements (window pins)
  have hwune : azim 0 ax w u ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa hu2 hua
      (by rw [dist_comm]; exact hdguw)
  have hcomp1 := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := u) hncw hncu
  rw [if_neg hwune] at hcomp1
  have hvune : azim 0 ax u v4 ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hu0 hv0 hncu hncv hU hV hu2 hua hv2 hva
      (by rw [dist_comm]; exact hgvu)
  have hcomp2 := azim_compl (z := (0:V3)) (w := ax) (w1 := u) (w2 := v4) hncu hncv
  rw [if_neg hvune] at hcomp2
  have hchain := pmAzimNormalChain_p35 hax0 hncu hncw hncv hord
  have huv4ge : Real.pi ≤ azim 0 ax u v4 := by
    rw [hchain, hcomp1]
    linarith
  have hv4uπ : azim 0 ax v4 u ≤ Real.pi := by rw [hcomp2]; linarith
  -- the gap windows
  have hgapWV := pmAzimOrthoGap46_p35 hax0 hw0 hv0 hncw hncv hW hV hw2 hwa hv2 hva
    hgwv
  have hαw : Real.arccos (2719 / 3969) ≤ cw := by
    have h1 : Real.arccos (2719 / 3969) ≤ Real.arccos (Real.cos cw) :=
      Real.arccos_le_arccos hgapWV
    rwa [Real.arccos_cos hcw0 hvwle] at h1
  have hgapVU := pmAzimOrthoGap46_p35 hax0 hv0 hu0 hncv hncu hV hU hv2 hva hu2 hua
    hgvu
  have hαv4u : Real.arccos (2719 / 3969) ≤ azim 0 ax v4 u := by
    have h1 : Real.arccos (2719 / 3969) ≤ Real.arccos (Real.cos (azim 0 ax v4 u)) :=
      Real.arccos_le_arccos hgapVU
    rwa [Real.arccos_cos (azim_nonneg 0 ax v4 u) hv4uπ] at h1
  have hδid : azim 0 ax v4 u = th - cw := by
    rw [hcomp2, hchain, hcomp1]
    ring
  -- the theta window
  have hθ2α : 2 * Real.arccos (2719 / 3969) ≤ th := by
    have h1 : azim 0 ax u w + cw ≤ 2 * Real.pi - Real.arccos (2719 / 3969) := by
      rw [← hchain]
      linarith
    rw [hcomp1] at h1
    linarith
  have hcwθ : cw ≤ th - Real.arccos (2719 / 3969) := by
    have h1 : azim 0 ax u w + cw ≤ 2 * Real.pi - Real.arccos (2719 / 3969) := by
      rw [← hchain]
      linarith
    rw [hcomp1] at h1
    linarith
  have hfarUW := pmAzimOrthoFarCos_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2 hwa
    hduw
  have hcosUWth : Real.cos (azim 0 ax u w) = Real.cos th := by
    rw [hcomp1, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  have hθβ : th ≤ Real.arccos (-(10601 / 80000)) := by
    have h1 : Real.arccos (Real.cos th) ≤ Real.arccos (-(10601 / 80000)) := by
      rw [← hcosUWth]
      exact Real.arccos_le_arccos hfarUW
    rwa [Real.arccos_cos hth0 hthπ] at h1
  -- the gamma constant
  have hα0 : (0:ℝ) ≤ Real.arccos (2719 / 3969) := Real.arccos_nonneg _
  have hβπ : Real.arccos (-(10601 / 80000)) ≤ Real.pi := Real.arccos_le_pi _
  have hγ : (967039:ℝ) / 15752961 ≤ -Real.cos th := by
    have hmono : Real.cos th ≤ Real.cos (2 * Real.arccos (2719 / 3969)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        (show (0:ℝ) ≤ 2 * Real.arccos (2719 / 3969) from by linarith) hthπ hθ2α
    rw [pmOrthoTriCos2A_p35] at hmono
    linarith
  -- chord laws
  have hcosUW := pmAzimOrthoCos_p35 hax0 hu0 hw0 hncu hncw hU hW
  have hcosWV := pmAzimOrthoCos_p35 hax0 hw0 hv0 hncw hncv hW hV
  have hcosVU := pmAzimOrthoCos_p35 hax0 hv0 hu0 hncv hncu hV hU
  have hdnUW := pmDotNormDist_p35 u w
  have hdnWV := pmDotNormDist_p35 w v4
  have hdnVU := pmDotNormDist_p35 v4 u
  have hduw2 : dist u w ^ 2
      = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * Real.cos th * (‖u‖ * ‖w‖) := by
    rw [hcosUWth] at hcosUW
    linarith [hcosUW, hdnUW]
  have hdwv2 : dist w v4 ^ 2
      = ‖w‖ ^ 2 + ‖v4‖ ^ 2 - 2 * Real.cos cw * (‖w‖ * ‖v4‖) := by
    linarith [hcosWV, hdnWV]
  have hdvu2 : dist v4 u ^ 2
      = ‖v4‖ ^ 2 + ‖u‖ ^ 2 - 2 * Real.cos (th - cw) * (‖v4‖ * ‖u‖) := by
    rw [hδid] at hcosVU
    linarith [hcosVU, hdnVU]
  have hcst : cstab = 301 / 100 := by norm_num [cstab]
  have hpnn : (0:ℝ) ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have e0 : ‖u‖ ^ 2 + ‖w‖ ^ 2
      + 2 * (967039 / 15752961) * (‖u‖ * ‖w‖) ≤ 90601 / 10000 := by
    have hsq : dist u w ^ 2 ≤ (301 / 100) ^ 2 := by
      have hnn : (0:ℝ) ≤ dist u w := dist_nonneg
      nlinarith only [hduw, hnn, hcst]
    nlinarith only [hsq, hduw2, hγ, hpnn]
  have e1 : (4:ℝ) ≤ ‖v4‖ ^ 2 + ‖u‖ ^ 2
      - 2 * ‖v4‖ * ‖u‖ * Real.cos (th - cw) := by
    have hsq : (4:ℝ) ≤ dist v4 u ^ 2 := by
      have hnn : (0:ℝ) ≤ dist v4 u := dist_nonneg
      nlinarith only [hgvu, hnn]
    linarith only [hdvu2, hsq]
  have e2 : (4:ℝ) ≤ ‖w‖ ^ 2 + ‖v4‖ ^ 2
      - 2 * ‖w‖ * ‖v4‖ * Real.cos cw := by
    have hsq : (4:ℝ) ≤ dist w v4 ^ 2 := by
      have hnn : (0:ℝ) ≤ dist w v4 := dist_nonneg
      nlinarith only [hgwv, hnn]
    linarith only [hdwv2, hsq]
  have hunn : (0:ℝ) ≤ ‖u‖ := norm_nonneg _
  have hwnn : (0:ℝ) ≤ ‖w‖ := norm_nonneg _
  have hvnn : (0:ℝ) ≤ ‖v4‖ := norm_nonneg _
  -- ### Branch-2 joint edge-floor / diagonal-window squeeze
  have hab4 : (4:ℝ) ≤ ‖u‖ * ‖w‖ := by nlinarith only [hu2, hw2]
  have hc63 : ‖v4‖ ≤ (63:ℝ)/25 := by
    have h63 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
    rw [← h63]
    exact hva
  -- cos(beta - alpha) and its exact rational lower bound R_B > 0
  have hRBsub : (-(10601:ℝ)/80000) * (2719/3969)
      + (9911:ℝ)/10000 * (7284/10000)
      ≤ Real.cos (Real.arccos (-(10601 / 80000)) - Real.arccos (2719 / 3969)) := by
    have hsub := Real.cos_sub (Real.arccos (-(10601 / 80000)))
      (Real.arccos (2719 / 3969))
    rw [pmOrthoTriCosB_p35, pm12w3cAlphaCos_p35] at hsub
    have hsB := pmOrthoTriSinB_p35
    have hsA := pmOrthoTriSinA_p35
    nlinarith only [hsub, hsB, hsA]
  have hRBpos : (0:ℝ) < (-(10601:ℝ)/80000) * (2719/3969)
      + (9911:ℝ)/10000 * (7284/10000) := by norm_num
  -- both edge azimuths lie in [alpha, beta - alpha], hence positive cosine
  have hcoscwRB : Real.cos (Real.arccos (-(10601 / 80000)) - Real.arccos (2719 / 3969))
      ≤ Real.cos cw :=
    Real.cos_le_cos_of_nonneg_of_le_pi hcw0 (by linarith only [hβπ, hα0]) (by linarith only [hcwθ, hθβ])
  have hcosthcw : Real.cos (Real.arccos (-(10601 / 80000)) - Real.arccos (2719 / 3969))
      ≤ Real.cos (th - cw) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hcwθ, hα0]) (by linarith only [hβπ, hα0]) (by linarith only [hθβ, hαw])
  have hcostha : Real.cos (Real.arccos (-(10601 / 80000)) - Real.arccos (2719 / 3969))
      ≤ Real.cos (th - Real.arccos (2719 / 3969)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hθ2α, hα0]) (by linarith only [hβπ, hα0]) (by linarith only [hθβ])
  have hcosp : (0:ℝ) < Real.cos cw := by linarith only [hRBpos, hRBsub, hcoscwRB]
  have hcosq : (0:ℝ) < Real.cos (th - cw) := by linarith only [hRBpos, hRBsub, hcosthcw]
  -- edge floors with a, b >= 2 substituted into the cross terms
  have g1 : (4:ℝ) - ‖v4‖ ^ 2 + 4 * ‖v4‖ * Real.cos (th - cw) ≤ ‖u‖ ^ 2 := by
    have hp : (0:ℝ) ≤ (‖u‖ - 2) * (2 * ‖v4‖ * Real.cos (th - cw)) :=
      mul_nonneg (by linarith only [hu2]) (mul_nonneg (by linarith only [hvnn]) hcosq.le)
    linear_combination e1 + hp
  have g2 : (4:ℝ) - ‖v4‖ ^ 2 + 4 * ‖v4‖ * Real.cos cw ≤ ‖w‖ ^ 2 := by
    have hp : (0:ℝ) ≤ (‖w‖ - 2) * (2 * ‖v4‖ * Real.cos cw) :=
      mul_nonneg (by linarith only [hw2]) (mul_nonneg (by linarith only [hvnn]) hcosp.le)
    linear_combination e2 + hp
  -- arc-sum identity + reflection: cos cw + cos (th - cw) >= cos (th - alpha) + cos alpha
  have hC0 : (0:ℝ) ≤ Real.cos (th / 2) := by
    have h : Real.cos (Real.pi / 2) ≤ Real.cos (th / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ th / 2 from by linarith only [hth0])
        (show Real.pi / 2 ≤ Real.pi from by linarith only [Real.pi_pos])
        (show th / 2 ≤ Real.pi / 2 from by linarith only [hthπ])
    rwa [Real.cos_pi_div_two] at h
  have hsplit2 : Real.cos cw + Real.cos (th - cw)
      = 2 * Real.cos (th / 2) * Real.cos (cw - th / 2) := by
    have eA := Real.cos_add (th / 2) (cw - th / 2)
    have eB := Real.cos_sub (th / 2) (cw - th / 2)
    rw [show th / 2 + (cw - th / 2) = cw from by ring] at eA
    rw [show th / 2 - (cw - th / 2) = th - cw from by ring] at eB
    linarith only [eA, eB]
  have hrefl2 : Real.cos (th / 2 - Real.arccos (2719 / 3969))
      ≤ Real.cos (cw - th / 2) := by
    rcases le_or_gt cw (th / 2) with hc | hc
    · have heven : Real.cos (cw - th / 2) = Real.cos (th / 2 - cw) := by
        rw [← Real.cos_neg (th / 2 - cw)]
        congr 1
        ring
      have hmono : Real.cos (th / 2 - Real.arccos (2719 / 3969))
          ≤ Real.cos (th / 2 - cw) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hc]) (by linarith only [hthπ, hα0, Real.pi_pos]) (by linarith only [hαw])
      rw [heven]
      exact hmono
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hc]) (by linarith only [hthπ, hα0, Real.pi_pos])
        (by linarith only [hcwθ])
  have hc2 : Real.cos (th / 2) ^ 2 = (1 + Real.cos th) / 2 := by
    have h := Real.cos_two_mul (th / 2)
    rw [show (2:ℝ) * (th / 2) = th from by ring] at h
    linarith only [h]
  have hs2 : Real.sin th = 2 * (Real.sin (th / 2) * Real.cos (th / 2)) := by
    have h := Real.sin_two_mul (th / 2)
    rw [show (2:ℝ) * (th / 2) = th from by ring] at h
    linarith only [h]
  have hsubα : Real.cos (th / 2 - Real.arccos (2719 / 3969))
      = Real.cos (th / 2) * (2719 / 3969)
        + Real.sin (th / 2) * Real.sin (Real.arccos (2719 / 3969)) := by
    have h := Real.cos_sub (th / 2) (Real.arccos (2719 / 3969))
    rwa [pm12w3cAlphaCos_p35] at h
  have hkeyI : 2 * Real.cos (th / 2) * Real.cos (th / 2 - Real.arccos (2719 / 3969))
      = (1 + Real.cos th) * (2719 / 3969)
        + Real.sin th * Real.sin (Real.arccos (2719 / 3969)) := by
    linear_combination (2 * Real.cos (th / 2)) * hsubα
      + (2 * (2719 / 3969)) * hc2
      - Real.sin (Real.arccos (2719 / 3969)) * hs2
  have hsubθ : Real.cos (th - Real.arccos (2719 / 3969))
      = Real.cos th * (2719 / 3969)
        + Real.sin th * Real.sin (Real.arccos (2719 / 3969)) := by
    have h := Real.cos_sub th (Real.arccos (2719 / 3969))
    rwa [pm12w3cAlphaCos_p35] at h
  have hSumCos : Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969
      ≤ Real.cos cw + Real.cos (th - cw) := by
    have h1sum : 2 * Real.cos (th / 2)
        * Real.cos (th / 2 - Real.arccos (2719 / 3969))
        ≤ 2 * Real.cos (th / 2) * Real.cos (cw - th / 2) := by
      nlinarith only [hrefl2, hC0]
    linarith only [hsplit2, h1sum, hkeyI, hsubθ]
  -- the master inequality (gamma form)
  have hmaster0 : (8:ℝ) - 2 * ‖v4‖ ^ 2
      + 4 * ‖v4‖ * (Real.cos cw + Real.cos (th - cw))
      + 8 * (967039 / 15752961) ≤ 90601 / 10000 := by
    linarith only [e0, g1, g2, hab4]
  -- the two-band split on cos th vs -1/10
  rcases le_or_gt (-(1:ℝ)/10) (Real.cos th) with hcaseA | hcaseB
  · -- band A: th <= arccos(-1/10), so cos (th - alpha) >= cos (arccos(-1/10) - alpha)
    exfalso
    have hθub : th ≤ Real.arccos (-(1:ℝ)/10) := by
      have h1 : Real.arccos (Real.cos th) ≤ Real.arccos (-(1:ℝ)/10) :=
        Real.arccos_le_arccos hcaseA
      rwa [Real.arccos_cos hth0 hthπ] at h1
    have hθsπ : Real.arccos (-(1:ℝ)/10) ≤ Real.pi := Real.arccos_le_pi _
    have hcosA : Real.cos (Real.arccos (-(1:ℝ)/10) - Real.arccos (2719 / 3969))
        ≤ Real.cos (th - Real.arccos (2719 / 3969)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hθ2α, hα0]) (by linarith only [hθsπ, hα0]) (by linarith only [hθub])
    have hsubA : Real.cos (Real.arccos (-(1:ℝ)/10) - Real.arccos (2719 / 3969))
        = (-(1:ℝ)/10) * (2719 / 3969)
          + Real.sin (Real.arccos (-(1:ℝ)/10))
            * Real.sin (Real.arccos (2719 / 3969)) := by
      have h := Real.cos_sub (Real.arccos (-(1:ℝ)/10)) (Real.arccos (2719 / 3969))
      rw [Real.cos_arccos (by norm_num) (by norm_num), pm12w3cAlphaCos_p35] at h
      exact h
    have hsinA : (99:ℝ)/100 ≤ Real.sin (Real.arccos (-(1:ℝ)/10)) := by
      rw [Real.sin_arccos (-(1:ℝ)/10),
        show (1:ℝ) - (-(1:ℝ)/10) ^ 2 = (99:ℝ)/100 from by norm_num]
      have h2 : ((99:ℝ)/100) ^ 2 ≤ (99:ℝ)/100 := by norm_num
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (show (0:ℝ) ≤ (99:ℝ)/100 from by norm_num)] at h3
    have hRAge : (-(1:ℝ)/10) * (2719/3969) + (99:ℝ)/100 * (7284/10000)
        ≤ Real.cos (th - Real.arccos (2719 / 3969)) := by
      have hsA := pmOrthoTriSinA_p35
      have h01 : (0:ℝ) ≤ (99:ℝ)/100 := by norm_num
      have h02 : (0:ℝ) ≤ (7284:ℝ)/10000 := by norm_num
      have h4 := hcosA
      rw [hsubA] at h4
      nlinarith only [h4, hsinA, hsA, h01, h02]
    have hTle1 : Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969
        ≤ 1 + (2719:ℝ)/3969 := by
      have h1 : Real.cos (th - Real.arccos (2719 / 3969)) ≤ 1 := Real.cos_le_one _
      linarith only [h1]
    have hfinA := pm12w4cb2MonoStep2_p35 (c := ‖v4‖)
      (T := Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969)
      (T0 := (-(1:ℝ)/10) * (2719/3969) + (99:ℝ)/100 * (7284/10000)
        + (2719:ℝ)/3969) hv2 hc63 hTle1 (by linarith only [hRAge])
    -- hmaster0 rewritten in the (th - alpha) form
    have hmasterA : (8:ℝ) - 2 * ‖v4‖ ^ 2
        + 4 * ‖v4‖ * (Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969)
        + 8 * (967039 / 15752961) ≤ 90601 / 10000 := by
      have h1 : 4 * ‖v4‖ * (Real.cos (th - Real.arccos (2719 / 3969))
          + (2719:ℝ)/3969)
          ≤ 4 * ‖v4‖ * (Real.cos cw + Real.cos (th - cw)) :=
        by linear_combination hSumCos * (4 * ‖v4‖)
      linarith only [hmaster0, h1]
    linarith only [hmasterA, hfinA]
  · -- band B: -cos th > 1/10 replaces the gamma term; cos (th - alpha) >= cos (beta - alpha)
    exfalso
    have hdiagB : ‖u‖ ^ 2 + ‖w‖ ^ 2 + (1:ℝ)/5 * (‖u‖ * ‖w‖) ≤ 90601 / 10000 := by
      have hsq : dist u w ^ 2 ≤ (301 / 100) ^ 2 := by
        have hnn : (0:ℝ) ≤ dist u w := dist_nonneg
        nlinarith only [hduw, hnn, hcst]
      rw [hduw2] at hsq
      have hstep : (1:ℝ)/5 * (‖u‖ * ‖w‖) ≤ -2 * Real.cos th * (‖u‖ * ‖w‖) := by
        nlinarith only [hcaseB, hpnn]
      linarith only [hsq, hstep]
    have hmasterB : (8:ℝ) - 2 * ‖v4‖ ^ 2
        + 4 * ‖v4‖ * (Real.cos cw + Real.cos (th - cw)) + (4:ℝ)/5
        ≤ 90601 / 10000 := by
      linarith only [hdiagB, g1, g2, hab4]
    have hmasterB2 : (8:ℝ) - 2 * ‖v4‖ ^ 2
        + 4 * ‖v4‖ * (Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969)
        + (4:ℝ)/5 ≤ 90601 / 10000 := by
      have h1 : 4 * ‖v4‖ * (Real.cos (th - Real.arccos (2719 / 3969))
          + (2719:ℝ)/3969)
          ≤ 4 * ‖v4‖ * (Real.cos cw + Real.cos (th - cw)) :=
        by linear_combination hSumCos * (4 * ‖v4‖)
      linarith only [hmasterB, h1]
    have hTleB : Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969
        ≤ 1 + (2719:ℝ)/3969 := by
      have h1 : Real.cos (th - Real.arccos (2719 / 3969)) ≤ 1 := Real.cos_le_one _
      linarith only [h1]
    have hfinB := pm12w4cb2MonoStep2_p35 (c := ‖v4‖)
      (T := Real.cos (th - Real.arccos (2719 / 3969)) + (2719:ℝ)/3969)
      (T0 := (-(10601:ℝ)/80000) * (2719/3969) + (9911:ℝ)/10000 * (7284/10000)
        + (2719:ℝ)/3969) hv2 hc63 hTleB (by linarith only [hRBsub, hcostha])
    linarith only [hmasterB2, hfinB]

/-- (pm12 W4c-B2) **R-w3c-1 UNCONDITIONAL CORNER CLOSURE**: the three-chord
configuration (diagonal `u–w ∈ [2, cstab]`, both edges `w–v4`, `v4–u` ≥ 2,
azimuth pins `azim w u ≤ π`, `azim w v4 ≤ π`, arc order) is inconsistent on
BOTH product-side branches — `pm12w4cTriChordSqueeze_p35` on
`s*(c1+2) ≤ 2*pp*S0` (branch 1) and `pm12w4cb2JointX_p35` on the complement
(branch 2, where no product-side information is read). -/
private theorem pm12w4cb2TriChordFull_p35 {ax u w v4 : V3}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hv0 : v4 ≠ (0:V3))
    (hncu : ¬ Collinear3 0 ax u) (hncw : ¬ Collinear3 0 ax w)
    (hncv : ¬ Collinear3 0 ax v4)
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hV : ((v4 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hv2 : (2:ℝ) ≤ ‖v4‖) (hva : ‖v4‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hgwv : (2:ℝ) ≤ dist w v4)
    (hgvu : (2:ℝ) ≤ dist v4 u)
    (hwule : azim 0 ax w u ≤ Real.pi)
    (hvwle : azim 0 ax w v4 ≤ Real.pi)
    (hord : azim 0 ax u w ≤ azim 0 ax u v4) :
    False := by
  exact pm12w4cb2JointX_p35 hax0 hu0 hw0 hv0 hncu hncw hncv hU hW hV
    hu2 hua hw2 hwa hv2 hva hduw hdguw hgwv hgvu hwule hvwle hord
/-! ## planemiss12 wave W3c-2 rungs (pm12-w3c2, 2026-10-28)

Closing the LAST mathematical gap of the planemiss12 endgame, the R-w3c-2
corner: the `k = 6, d = 2` case-B witness leaf of the `hG6k6d2` slot
(`pm12HrootTree_p35`, consumption sites at the `d = 2` and `d = 4` branch
callers).  Configuration: the ring sextuple `u = vv a`, `y1 = vv (a+1)`,
`w = vv (a+2)`, `x3 = vv (a+3)`, `v4 = vv (a+4)`, `v5 = vv (a+5)` with `u`,
`w` in the dart plane and the WITNESS `x3` strictly off it (positive side of
the globalized dart half-space), in the sub-branch where `y1` is IN the
plane.  The kill found at execution RE-SIZES the W3c/b2 blueprint (which
sized four `v4`/`v5` height sub-cases, each a fresh three-chord window
assembly, plus a mirrored certificate for the far azimuth branch —
~300-400 lines + 1 certificate round):

* the witness's upstream dart `(w, x3)` is FREE (head strictly lifted), so
  its reads at the in-plane ring points force `pi <= azim w u` and
  `pi <= azim w y1` (`pm12w4cDartHighHead_p35` at the fan half-space reads);
* with the three chord windows (diagonal `u-w in [2, cstab]`, edges
  `u-y1`, `y1-w in [2, cstab]`) the in-plane TRIANGLE `(u, y1, w)` alone is
  inconsistent — the `v4`/`v5` heights are NEVER READ, so the four height
  sub-cases collapse into one piece with no fresh numerics;
* the azimuth split is a single `by_cases` on `azim u y1 <= pi`, and BOTH
  branches instantiate the ALREADY CERTIFIED unconditional closure
  `pm12w4cb2TriChordFull_p35` (the b2 DELIVERY-predicted "mirror
  certificate" for the `[2pi - b0, th]` branch is superseded — the W4a
  precedent): branch A (near window) at the triple `(w, u, y1)`, branch B
  (beyond pi) at the mirrored triple `(w, y1, u)`; the forward additive
  azimuth chain (`pm12w3bChainLe_p35`) plus `azim_compl` deliver each
  branch's `hord` pin by pure linear arithmetic over the shared windows.

Certificate (cert_w3c2.py, exact fractions + full-ring scan): both branch
mappings land in the certified `[2a0, b0] x [a0, th - a0]` window box on
400x400 grids; the shared face margins are `2139/10000` (band A) and
`3064/10000` (band B), true-system minimum `11.7588` vs `cstab^2 = 9.0601`
(margin `2.699`); the full six-point face (heights, fan signs, all 15 pair
floors, 7 caps) is scan-infeasible and the pin-sign implication has zero
counterexamples on fan-consistent samples.

Assembly note for the slot lane (NOT executed here — pure insertion only):
at the `d = 2` caller, `by_cases` on the two witness options; the
`vv (a+3)`-off-plane option with `vv (a+1)` in-plane instantiates this
piece with `u := vv a`, `w := vv (a+2)`, `y1 := vv (a+1)`, `x3 := vv (a+3)`
(the reads `hr1/hr2` are `pmCrossGeDart_p35` at dart index `a+2`; the lift
decomposition and `t > 0` come from `pm12ProjWit_p35` + the upper-half
bound + the off-plane hypothesis; the `y1`-off-plane option is the case-A
leaf, and the both-in-plane option is outside the slot's witness face).  At
the `d = 4` caller the same piece serves the `vv (q%6+1)`-mirrored witness
under the index relabeling `j := q % 6`. -/

set_option maxHeartbeats 20000000 in
/-- (pm12 W3c-2) **THE R-w3c-2 CORNER CLOSURE** (case-B witness, `y1`
in-plane): the in-plane triangle `u, y1, w` (diagonal `u-w` chord-capped,
edges `u-y1`, `y1-w` chord-capped) with a strictly lifted point `x3` whose
upstream dart `(w, x3)` reads `u` and `y1` through the fan half-space is
inconsistent — on BOTH azimuth branches, by direct instantiation of the
unconditional three-chord closure `pm12w4cb2TriChordFull_p35`. -/
theorem pm12w3c2CornerY1_p35 {ax u w y1 x3 x3' : V3} {t : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hy0 : y1 ≠ (0:V3))
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hY : ((y1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y1‖) (hya : ‖y1‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hduy : dist u y1 ≤ cstab) (hdguy : (2:ℝ) ≤ dist u y1)
    (hdyw : dist y1 w ≤ cstab) (hdyw2 : (2:ℝ) ≤ dist y1 w)
    (hx3 : x3 = x3' + t • ax)
    (hx3o : ((x3' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht : (0:ℝ) < t)
    (hr1 : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (hr2 : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ)) :
    False := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  have hncy := pmAxisOrthoNC_p35 hax0 hy0 hY
  -- the two free-dart reads (dart `(w, x3)` at the in-plane ring points)
  have hwu : Real.pi ≤ azim 0 ax w u :=
    pm12w4cDartHighHead_p35 hax0 hw0 hu0 hW hU hx3 hx3o ht hncw hncu
      hw2 hwa hu2 hua (by rw [dist_comm]; exact hdguw) hr1
  have hwy : Real.pi ≤ azim 0 ax w y1 :=
    pm12w4cDartHighHead_p35 hax0 hw0 hy0 hW hY hx3 hx3o ht hncw hncy
      hw2 hwa hy2 hya (by rw [dist_comm]; exact hdyw2) hr2
  -- azimuth nonvanishing (chord floors) and complements
  have hwune : azim 0 ax w u ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa hu2 hua
      (by rw [dist_comm]; exact hdguw)
  have hwyne : azim 0 ax w y1 ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hw0 hy0 hncw hncy hW hY hw2 hwa hy2 hya
      (by rw [dist_comm]; exact hdyw2)
  have huyne : azim 0 ax u y1 ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hu0 hy0 hncu hncy hU hY hu2 hua hy2 hya hdguy
  have hyune : azim 0 ax y1 u ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hy0 hu0 hncy hncu hY hU hy2 hya hu2 hua
      (by rw [dist_comm]; exact hdguy)
  have huwne : azim 0 ax u w ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2 hwa hdguw
  have hywne : azim 0 ax y1 w ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hy0 hw0 hncy hncw hY hW hy2 hya hw2 hwa hdyw2
  have hcompWU := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := u)
    hncw hncu
  rw [if_neg hwune] at hcompWU
  have hcompWY := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := y1)
    hncw hncy
  rw [if_neg hwyne] at hcompWY
  have hcompUY := azim_compl (z := (0:V3)) (w := ax) (w1 := u) (w2 := y1)
    hncu hncy
  rw [if_neg huyne] at hcompUY
  -- the near-window pins for `u` and `y1` (read complements)
  have hUwle : azim 0 ax u w ≤ Real.pi := by linarith
  have hYwle : azim 0 ax y1 w ≤ Real.pi := by linarith
  by_cases hon : azim 0 ax u y1 ≤ Real.pi
  · -- branch A: `y1` in the near window from `u` — squeeze at `(w, u, y1)`
    have hadd := (pm12w3bChainLe_p35 hax0 hu0 hy0 hw0 hU hY hW hon hUwle
      hYwle huyne huwne).2
    exact pm12w4cb2TriChordFull_p35 hax0 hw0 hu0 hy0 hncw hncu hncy hW hU hY
      hw2 hwa hu2 hua hy2 hya
      (by rw [dist_comm]; exact hduw) (by rw [dist_comm]; exact hdguw)
      hdguy hdyw2 hUwle hon
      (by have h0 : (0:ℝ) ≤ azim 0 ax u y1 := azim_nonneg 0 ax u y1
          linarith)
  · -- branch B: `y1` beyond pi from `u` — squeeze at the mirror `(w, y1, u)`
    have hneg : Real.pi < azim 0 ax u y1 := lt_of_not_ge hon
    have hYule : azim 0 ax y1 u ≤ Real.pi := by linarith
    have haddB := (pm12w3bChainLe_p35 hax0 hy0 hu0 hw0 hY hU hW hYule hYwle
      hUwle hyune hywne).2
    exact pm12w4cb2TriChordFull_p35 hax0 hw0 hy0 hu0 hncw hncy hncu hW hY hU
      hw2 hwa hy2 hya hu2 hua
      (by rw [dist_comm]; exact hdyw) (by rw [dist_comm]; exact hdyw2)
      (by rw [dist_comm]; exact hdguy) hdguw hYwle hYule
      (by have h0 : (0:ℝ) ≤ azim 0 ax y1 u := azim_nonneg 0 ax y1 u
          linarith)

end Kepler.Text
