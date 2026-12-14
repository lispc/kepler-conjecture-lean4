/-
Kepler.Text.Local.LA35.TecoxbmTree — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.PlaneMissK56

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

-- refactor-c1a split marker: end of preamble, verbatim body follows

/-! ## pm12-feedfree-w2 kit (planar squeeze leaf, feed-free `d = 3` kill)

The feed-free `d = 3` kill: the four in-plane ring points `u -> p -> q -> w`
(axis-orthogonal, annulus, three edge chords in `[2, 2*h0]` by the `k = 6`
counting cap `pmCountK6_p35`, the two jump-2 chords `>= 2`, the diagonal in
`[2, cstab]`) are contradictory.  Route: the far-arc split at the `63/25`
window constant `b25 := arccos (1031/5000)` on every step, the two-rendering
azimuth sum law, and the jump-2 two-sided windows kill all eight near/far
step patterns against the diagonal window `D in [a0, b0]` with `D < pi`.
No radius coupling and no deep-axis data are needed: the binding numerical
fact is `b25 < 2*a0` (margin `~15.4 deg`), which dissolves the
`cstab`-scale `~0.05 deg` pinch the w1 lane hand-computed (the certificate
scan `cert/cert_farstep.py` closes all eight patterns at the pure angle
level).  Insertion point: after `pm12ffDiagSplit_p35`, before the winding
root tree docstring. -/

/-- (pm12-feedfree-w2) The triple-angle cosine identity (pure real
arithmetic; used once for the `b0 + 3*b25 < 2*pi` constant fact). -/
private theorem pm12ffCos3_p35 (x : ℝ) :
    Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := by
  have h : 3 * x = 2 * x + x := by ring
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq x
    linarith
  rw [h, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  ring_nf
  rw [hs]
  ring

/-- (pm12-feedfree-w2) **The `63/25` chord cosine cap**: two annulus vectors
at chord `≤ 2 * h0` meet under a dot product of at least
`(1031/5000) * ‖x‖ * ‖y‖` (the annulus worst case is the small-radius corner
`‖x‖ = ‖y‖ = 2`, where the bound is met exactly).  This is the `63/25`-cap
twin of `pmFarCos_p35`. -/
private theorem pm12ffChordLe25_p35 {x y : V3} (hx2 : (2:ℝ) ≤ ‖x‖)
    (hx : ‖x‖ ≤ 2 * h0) (hy2 : (2:ℝ) ≤ ‖y‖) (hy : ‖y‖ ≤ 2 * h0)
    (hd : dist x y ≤ 2 * h0) :
    (1031:ℝ) / 5000 * (‖x‖ * ‖y‖) ≤ (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
  have h02 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
  rw [h02] at hx hy hd
  have hG : ‖x‖ ^ 2 + ‖y‖ ^ 2 - (1031 / 2500) * (‖x‖ * ‖y‖) - (3969 / 625) ≥ 0 := by
    have e : ‖x‖ ^ 2 + ‖y‖ ^ 2 - (1031 / 2500) * (‖x‖ * ‖y‖) - (3969 / 625)
        = (‖x‖ - 2) * (‖x‖ + 2 - (1031 / 2500) * ‖y‖)
          + (‖y‖ - 2) * (‖y‖ + 2 - (1031 / 1250)) := by ring
    rw [e]
    have p1 : 0 ≤ (‖x‖ - 2) * (‖x‖ + 2 - (1031 / 2500) * ‖y‖) :=
      mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (‖y‖ - 2) * (‖y‖ + 2 - (1031 / 1250)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hd2 : dist x y ^ 2 ≤ (63 / 25) ^ 2 :=
    by nlinarith [hd, (dist_nonneg : (0:ℝ) ≤ dist x y)]
  have hid := pmDotNormDist_p35 x y
  linarith

/-- (pm12-feedfree-w2) **The `63/25` far-arc cosine** (azimuth form): chord
`≤ 2 * h0` forces the azimuth cosine `≥ 1031/5000`. -/
private theorem pm12ffFarCos25_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : dist x y ≤ 2 * h0) :
    (1031:ℝ) / 5000 ≤ Real.cos (azim 0 ax x y) := by
  have h1 := pmAzimOrthoCos_p35 hax0 hx0 hy0 hncx hncy hXX hYY
  have h2 := pm12ffChordLe25_p35 hx2 hxa hy2 hya hd
  have hP : (0:ℝ) < ‖x‖ * ‖y‖ :=
    mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hP

/-- (pm12-feedfree-w2) **The `63/25` far-arc split**: an axis-orthogonal
annulus pair at chord `≤ 2 * h0` has its directed azimuth on one of the two
short arcs: `azim ≤ b25` or `2*pi - azim ≤ b25` with
`b25 := arccos (1031/5000)`. -/
private theorem pm12ffFarSplit25_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : dist x y ≤ 2 * h0) :
    azim 0 ax x y ≤ Real.arccos (1031 / 5000) ∨
      2 * Real.pi - azim 0 ax x y ≤ Real.arccos (1031 / 5000) := by
  have hcos := pm12ffFarCos25_p35 hax0 hx0 hy0 hncx hncy hXX hYY hx2 hxa hy2 hya hd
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

/-- (pm12-feedfree-w2) **The two-sided gap window** (jump-2 chords): an
axis-orthogonal annulus pair at chord `≥ 2` has its directed azimuth in
`[a0, 2*pi - a0]` with `a0 := arccos (2719/3969)`. -/
private theorem pm12ffGapTwoSide_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist x y) :
    Real.arccos (2719 / 3969) ≤ azim 0 ax x y ∧
      azim 0 ax x y ≤ 2 * Real.pi - Real.arccos (2719 / 3969) := by
  have hcos := pmAzimOrthoGap46_p35 hax0 hx0 hy0 hncx hncy hXX hYY hx2 hxa hy2 hya hd
  have h0 : (0:ℝ) ≤ azim 0 ax x y := azim_nonneg 0 ax x y
  have h2pi := azim_lt_two_pi 0 ax x y
  have ha0π : Real.arccos (2719 / 3969) ≤ Real.pi := by
    have hcomp := Real.arccos_le_arccos (show (0:ℝ) ≤ 2719 / 3969 by norm_num)
    rw [Real.arccos_zero] at hcomp
    linarith [hcomp, Real.pi_pos]
  rcases lt_or_ge Real.pi (azim 0 ax x y) with hgt | hle
  · refine ⟨by linarith, ?_⟩
    have hleπ : 2 * Real.pi - azim 0 ax x y ≤ Real.pi := by linarith
    have hge0 : (0:ℝ) ≤ 2 * Real.pi - azim 0 ax x y := by linarith
    have hper : Real.cos (2 * Real.pi - azim 0 ax x y) = Real.cos (azim 0 ax x y) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      ring
    rw [← hper] at hcos
    have h1 := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos hge0 hleπ] at h1
    linarith
  · refine ⟨?_, by linarith⟩
    have h1 := Real.arccos_le_arccos hcos
    rwa [Real.arccos_cos h0 hle] at h1

/-- (pm12-feedfree-w2) **The two-rendering azimuth sum law** (mod-`2*pi`
addition for the normal-axis azimuth, FAN-free): for three vectors never
collinear with the axis, the azimuth over the two-step hop is either the
plain sum of the two step azimuths or the sum minus a full turn. -/
private theorem pm12ffAzimSum2_p35 {ax x y z : V3} (hax0 : ax ≠ (0:V3))
    (hnx : ¬ Collinear3 0 ax x) (hny : ¬ Collinear3 0 ax y)
    (hnz : ¬ Collinear3 0 ax z) :
    azim 0 ax x z = azim 0 ax x y + azim 0 ax y z ∨
    azim 0 ax x z + 2 * Real.pi = azim 0 ax x y + azim 0 ax y z := by
  have h0x : (0:ℝ) ≤ azim 0 ax x y := azim_nonneg 0 ax x y
  have h0z : (0:ℝ) ≤ azim 0 ax x z := azim_nonneg 0 ax x z
  rcases le_or_gt (azim 0 ax x y) (azim 0 ax x z) with h1 | h1
  · exact Or.inl (triAzimAdd_p35 hax0 hnx hny hnz h1)
  · have hxy0 : azim 0 ax x y ≠ 0 := by
      intro h0; rw [h0] at h1; exact absurd h0z (by linarith)
    have hcomp1 : azim 0 ax y x = if azim 0 ax x y = 0 then 0
        else 2 * Real.pi - azim 0 ax x y := azim_compl hnx hny
    rw [if_neg hxy0] at hcomp1
    rcases le_or_gt (azim 0 ax y z) (azim 0 ax y x) with h3 | h3
    · -- the y-base ordering holds: azim y x = azim y z + azim z x
      have hchain := triAzimAdd_p35 hax0 hny hnz hnx h3
      rw [hcomp1] at hchain
      have hcomp2 : azim 0 ax z x = if azim 0 ax x z = 0 then 0
          else 2 * Real.pi - azim 0 ax x z := azim_compl hnx hnz
      rw [hcomp2] at hchain
      split at hchain
      · rename_i hxz0
        -- azim z x = 0: phi = 2*pi - A and B = 0: the wrapped rendering holds
        refine Or.inr ?_
        rw [hxz0]
        linarith
      · rename_i hxz0
        -- azim z x = 2*pi - B: the plain rendering holds
        refine Or.inl ?_
        linarith
    · -- the y-base ordering the other way: azim y z = azim y x + azim x z
      have hchain := triAzimAdd_p35 hax0 hny hnx hnz h3.le
      rw [hcomp1] at hchain
      refine Or.inr ?_
      linarith

/-- (pm12-feedfree-w2) Numeric core: the two window constants satisfy
`a0 := arccos (2719/3969) ≤ pi/2`, `b25 := arccos (1031/5000) ≤ pi/2`,
`pi/3 ≤ b25`, `a0 ≤ b25`, the key strict gap `b25 < 2*a0` (exact form
`2*(2719/3969)^2 - 1 < 1031/5000`, margin `~15.4 deg`), and
`b25 < 2*pi/3`. -/
private theorem pm12ffB25Core_p35 :
    Real.arccos (2719 / 3969) ≤ Real.pi / 2 ∧
    Real.arccos (1031 / 5000) ≤ Real.pi / 2 ∧
    Real.pi / 3 ≤ Real.arccos (1031 / 5000) ∧
    Real.arccos (2719 / 3969) ≤ Real.arccos (1031 / 5000) ∧
    Real.arccos (1031 / 5000) < 2 * Real.arccos (2719 / 3969) ∧
    Real.arccos (1031 / 5000) < 2 * Real.pi / 3 := by
  have hπ2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hπ3 : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have h023 : (0:ℝ) ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have ha0h : Real.arccos (2719 / 3969) ≤ Real.pi / 2 := by
    have hcomp := Real.arccos_le_arccos (show (0:ℝ) ≤ 2719 / 3969 by norm_num)
    rw [Real.arccos_zero] at hcomp
    exact hcomp
  have hb25h : Real.arccos (1031 / 5000) ≤ Real.pi / 2 := by
    have hcomp := Real.arccos_le_arccos (show (0:ℝ) ≤ 1031 / 5000 by norm_num)
    rw [Real.arccos_zero] at hcomp
    exact hcomp
  have hb253 : Real.pi / 3 ≤ Real.arccos (1031 / 5000) := by
    have hcomp := Real.arccos_le_arccos
      (show (1031:ℝ) / 5000 ≤ 1 / 2 by norm_num)
    rw [← Real.cos_pi_div_three] at hcomp
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) hπ3] at hcomp
    exact hcomp
  have hab : Real.arccos (2719 / 3969) ≤ Real.arccos (1031 / 5000) :=
    Real.arccos_le_arccos (show (1031:ℝ) / 5000 ≤ 2719 / 3969 by norm_num)
  have hb2a : Real.arccos (1031 / 5000) < 2 * Real.arccos (2719 / 3969) := by
    by_contra hle
    have h2a : 2 * Real.arccos (2719 / 3969) ≤ Real.arccos (1031 / 5000) :=
      le_of_not_gt hle
    have ha0nn : (0:ℝ) ≤ 2 * Real.arccos (2719 / 3969) := by
      have hn := Real.arccos_nonneg (2719 / 3969)
      linarith
    have hcc : Real.cos (2 * Real.arccos (2719 / 3969))
        = 2 * (2719 / 3969) ^ 2 - 1 := by
      rw [Real.cos_two_mul, Real.cos_arccos (by norm_num : -(1:ℝ) ≤ 2719/3969)
        (by norm_num : (2719:ℝ) / 3969 ≤ 1)]
    have hmono := pmOrthoTriCosMono_p35 ha0nn h2a
      (by linarith [hb25h, Real.pi_pos])
    rw [Real.cos_arccos (by norm_num : -(1:ℝ) ≤ 1031/5000)
      (by norm_num : (1031:ℝ) / 5000 ≤ 1), hcc] at hmono
    norm_num at hmono
  have hb23 : Real.arccos (1031 / 5000) < 2 * Real.pi / 3 := by
    by_contra hle
    have h23 : 2 * Real.pi / 3 ≤ Real.arccos (1031 / 5000) := le_of_not_gt hle
    have hmono := pmOrthoTriCosMono_p35 h023 h23
      (by linarith [hb25h, Real.pi_pos])
    rw [Real.cos_arccos (by norm_num : -(1:ℝ) ≤ 1031/5000)
      (by norm_num : (1031:ℝ) / 5000 ≤ 1), pmOrthoTriCos23_p35] at hmono
    norm_num at hmono
  exact ⟨ha0h, hb25h, hb253, hab, hb2a, hb23⟩

/-- (pm12-feedfree-w2) Numeric core 2: `b0 + 3*b25 < 2*pi` where
`b0 := arccos (-10601/80000)`, `b25 := arccos (1031/5000)` (exact margin:
`cos 3*b25 = 4*(1031/5000)^3 - 3*(1031/5000) < -10601/80000`). -/
private theorem pm12ffB0Add3B25_p35 :
    Real.arccos (-(10601 / 80000)) + 3 * Real.arccos (1031 / 5000)
      < 2 * Real.pi := by
  obtain ⟨-, hb25h, -, -, -, -⟩ := pm12ffB25Core_p35
  have hb0π : Real.arccos (-(10601 / 80000)) ≤ Real.pi := Real.arccos_le_pi _
  have hge : (0:ℝ) ≤ 2 * Real.pi - 3 * Real.arccos (1031 / 5000) := by
    have hp := Real.pi_pos
    linarith [hb25h, hp]
  rcases lt_or_ge (Real.arccos (-(10601 / 80000)) + 3 * Real.arccos (1031 / 5000))
      (2 * Real.pi) with hlt | hge2
  · exact hlt
  · have hleπ : 2 * Real.pi - 3 * Real.arccos (1031 / 5000)
        ≤ Real.arccos (-(10601 / 80000)) := by linarith
    have hmono := pmOrthoTriCosMono_p35 hge hleπ hb0π
    have hccos : Real.cos (3 * Real.arccos (1031 / 5000))
        = 4 * (1031 / 5000) ^ 3 - 3 * (1031 / 5000) := by
      rw [pm12ffCos3_p35, Real.cos_arccos (by norm_num : -(1:ℝ) ≤ 1031/5000)
        (by norm_num : (1031:ℝ) / 5000 ≤ 1)]
    have hper : Real.cos (2 * Real.pi - 3 * Real.arccos (1031 / 5000))
        = Real.cos (3 * Real.arccos (1031 / 5000)) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      ring
    rw [Real.cos_arccos (by norm_num : -(1:ℝ) ≤ -(10601 / (80000:ℝ)))
      (by norm_num : -(10601 / (80000:ℝ)) ≤ 1), hper, hccos] at hmono
    norm_num at hmono

/-- (pm12-feedfree-w2) **THE PLANAR SQUEEZE LEAF** (the feed-free `d = 3`
residual): four axis-orthogonal annulus points `u -> p -> q -> w` with the
three edge chords capped by the `k = 6` counting bound `2 * h0` and floored
by `2`, the two jump-2 chords `(u,q)`, `(p,w)` floored by `2`, the diagonal
in `[2, cstab]`, and the diagonal azimuth below `pi` — contradiction.
Derivation: far-split every step at `b25`, two-side-window the jump azimuths,
window the diagonal at `[a0, b0]`, and let the two-rendering sum law kill
all eight near/far patterns (the decisive gap is `b25 < 2*a0`, ~15 deg). -/
private theorem pm12ffPlanarSqueeze_p35 {ax u p q w : V3}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hp0 : p ≠ (0:V3)) (hq0 : q ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hP : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hQ : (q : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hp2 : (2:ℝ) ≤ ‖p‖) (hpa : ‖p‖ ≤ 2 * h0)
    (hq2 : (2:ℝ) ≤ ‖q‖) (hqa : ‖q‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (e1 : dist u p ≤ 2 * h0) (e2 : dist p q ≤ 2 * h0) (e3 : dist q w ≤ 2 * h0)
    (g1 : (2:ℝ) ≤ dist u p) (g2 : (2:ℝ) ≤ dist p q) (g3 : (2:ℝ) ≤ dist q w)
    (j1 : (2:ℝ) ≤ dist u q) (j2 : (2:ℝ) ≤ dist p w)
    (hdg : (2:ℝ) ≤ dist u w) (ed : dist u w ≤ cstab)
    (hdlt : azim 0 ax u w < Real.pi) : False := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncp := pmAxisOrthoNC_p35 hax0 hp0 hP
  have hncq := pmAxisOrthoNC_p35 hax0 hq0 hQ
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  obtain ⟨ha0h, hb25h, hb253, hab, hb2a, hb23⟩ := pm12ffB25Core_p35
  have hDge : Real.arccos (2719 / 3969) ≤ azim 0 ax u w :=
    pmAzimOrthoGapGe_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2 hwa hdg hdlt.le
  have hDle : azim 0 ax u w ≤ Real.arccos (-(10601 / 80000)) := by
    have hcos := pmAzimOrthoFarCos_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua
      hw2 hwa ed
    have h1 := Real.arccos_le_arccos hcos
    rwa [Real.arccos_cos (azim_nonneg 0 ax u w) hdlt.le] at h1
  have jt2 := pm12ffGapTwoSide_p35 hax0 hu0 hq0 hncu hncq hU hQ hu2 hua hq2 hqa j1
  have jdw := pm12ffGapTwoSide_p35 hax0 hp0 hw0 hncp hncw hP hW hp2 hpa hw2 hwa j2
  have gap1 := pm12ffGapTwoSide_p35 hax0 hu0 hp0 hncu hncp hU hP hu2 hua hp2 hpa g1
  have gap2 := pm12ffGapTwoSide_p35 hax0 hp0 hq0 hncp hncq hP hQ hp2 hpa hq2 hqa g2
  have gap3 := pm12ffGapTwoSide_p35 hax0 hq0 hw0 hncq hncw hQ hW hq2 hqa hw2 hwa g3
  have w1s := pm12ffFarSplit25_p35 hax0 hu0 hp0 hncu hncp hU hP hu2 hua hp2 hpa e1
  have w2s := pm12ffFarSplit25_p35 hax0 hp0 hq0 hncp hncq hP hQ hp2 hpa hq2 hqa e2
  have w3s := pm12ffFarSplit25_p35 hax0 hq0 hw0 hncq hncw hQ hW hq2 hqa hw2 hwa e3
  have r12 := pm12ffAzimSum2_p35 hax0 hncu hncp hncq
  have r13 := pm12ffAzimSum2_p35 hax0 hncu hncq hncw
  have r23 := pm12ffAzimSum2_p35 hax0 hncp hncq hncw
  have h3a0b0 : Real.arccos (-(10601 / 80000))
      < 3 * Real.arccos (2719 / 3969) := by
    have hq : Real.pi / 4 < Real.arccos (2719 / 3969) := pmOrthoStepGeQuart_p35
    have hb : Real.arccos (-(10601 / 80000)) < 3 * Real.pi / 4 :=
      pmOrthoTriBetaLt34_p35
    linarith [hq, hb, Real.pi_pos]
  have h0t2 : (0:ℝ) ≤ azim 0 ax u q := azim_nonneg 0 ax u q
  have h0dw : (0:ℝ) ≤ azim 0 ax p w := azim_nonneg 0 ax p w
  have h0D : (0:ℝ) ≤ azim 0 ax u w := azim_nonneg 0 ax u w
  have hltD : azim 0 ax u w < 2 * Real.pi := azim_lt_two_pi 0 ax u w
  have hltq : azim 0 ax u q < 2 * Real.pi := azim_lt_two_pi 0 ax u q
  have hltw : azim 0 ax p w < 2 * Real.pi := azim_lt_two_pi 0 ax p w
  rcases w1s with s1n | s1f
  · -- step 1 near
    rcases w2s with s2n | s2f
    · -- steps 1-2 near: the plain rendering t2 = s1+s2 carries on; the
      -- wrapped rendering would force t2 < 0
      rcases r12 with rt | rt
      · rcases w3s with s3n | s3f
        · -- (N,N,N): D = t2+s3 >= 3*a0 > b0 >= D
          rcases r13 with rd | rd
          · exfalso
            have ht2 : azim 0 ax u q ≥ 2 * Real.arccos (2719 / 3969) := by
              linarith [rt, gap1.1, gap2.1]
            have hD3 : azim 0 ax u w ≥ 3 * Real.arccos (2719 / 3969) := by
              linarith [rd, ht2, gap3.1]
            linarith [hD3, hDle, h3a0b0]
          · exfalso
            have hDup : azim 0 ax u q ≤ 2 * Real.arccos (1031 / 5000) := by
              linarith [rt, s1n, s2n]
            have hDlt : azim 0 ax u w < 0 := by
              linarith [rd, hDup, s3n, hb23, h0D, Real.pi_pos]
            linarith [hDlt, h0D]
        · -- (N,N,F): dw = s2+s3 is squeezed out of the (p,w) jump window
          rcases r23 with rq | rq
          · exfalso
            linarith [rq, gap2.1, s3f, jdw.2, hb2a]
          · exfalso
            linarith [rq, s2n, gap3.2, jdw.1, hb2a]
      · exfalso
        have hDlt : azim 0 ax u q < 0 := by
          linarith [rt, s1n, s2n, hb25h, h0t2, Real.pi_pos]
        linarith [hDlt, h0t2]
    · -- step 2 far: t2 squeezed against its jump window (both renderings)
      rcases r12 with rt | rt
      · exfalso
        linarith [rt, gap1.1, s2f, jt2.2, hb2a]
      · exfalso
        linarith [rt, s1n, s2f, jt2.1, hb2a]
  · -- step 1 far
    rcases w2s with s2n | s2f
    · -- (F,N,*): same jump-window squeeze on t2
      rcases r12 with rt | rt
      · exfalso
        linarith [rt, s1f, gap2.1, jt2.2, hb2a]
      · exfalso
        linarith [rt, gap1.2, s2n, jt2.1, hb2a]
    · -- steps 1-2 far: the wrapped rendering carries; the plain one dies
      rcases r12 with rt | rt
      · exfalso
        have hge : azim 0 ax u q ≥ 4 * Real.pi - 2 * Real.arccos (1031 / 5000) := by
          linarith [rt, s1f, s2f]
        linarith [hge, hltq, hb25h, Real.pi_pos]
      · rcases w3s with s3n | s3f
        · -- (F,F,N): D = t2+s3 >= 2*pi-2*b25+a0 > pi; wrapped rendering < 0
          rcases r13 with rd | rd
          · exfalso
            have hDgt : azim 0 ax u w ≥ 2 * Real.pi - 2 * Real.arccos (1031 / 5000)
                + Real.arccos (2719 / 3969) := by
              have ht2 : azim 0 ax u q ≥ 2 * Real.pi
                  - 2 * Real.arccos (1031 / 5000) := by
                linarith [rt, s1f, s2f]
              linarith [rd, ht2, gap3.1]
            have hπgt : 2 * Real.pi - 2 * Real.arccos (1031 / 5000)
                + Real.arccos (2719 / 3969) > Real.pi := by
              linarith [hb25h, hb2a, hb253, Real.pi_pos]
            linarith [hDgt, hπgt, hdlt]
          · exfalso
            have hDup : azim 0 ax u q ≤ 2 * Real.pi
                - 2 * Real.arccos (2719 / 3969) := by
              linarith [rt, gap1.2, gap2.2]
            have hDlt : azim 0 ax u w < 0 := by
              linarith [rd, hDup, s3n, hb2a, h0D]
            linarith [hDlt, h0D]
        · -- (F,F,F): D = t2+s3 >= 4*pi-3*b25 > 2*pi; wrapped >= 2*pi-3*b25 > b0
          rcases r13 with rd | rd
          · exfalso
            have hge : azim 0 ax u w ≥ 4 * Real.pi
                - 3 * Real.arccos (1031 / 5000) := by
              have ht2 : azim 0 ax u q ≥ 2 * Real.pi
                  - 2 * Real.arccos (1031 / 5000) := by
                linarith [rt, s1f, s2f]
              linarith [rd, ht2, s3f]
            linarith [hge, hltD, hb23, Real.pi_pos]
          · exfalso
            have hDge : azim 0 ax u w ≥ 2 * Real.pi
                - 3 * Real.arccos (1031 / 5000) := by
              have ht2 : azim 0 ax u q ≥ 2 * Real.pi
                  - 2 * Real.arccos (1031 / 5000) := by
                linarith [rt, s1f, s2f]
              linarith [rd, ht2, s3f]
            have hB : Real.arccos (-(10601 / 80000))
                + 3 * Real.arccos (1031 / 5000) < 2 * Real.pi := pm12ffB0Add3B25_p35
            linarith [hDge, hDle, hB]

/-- (pm12, G7) **THE WINDING-ROOT ASSEMBLY TREE** (honest frontier): from
the exact `hroot` context of `pmPlaneCrowding_p35` (same hypothesis face,
before the three-way sector split) the `k = 4` case is CLOSED outright, the
`k = 5` / `k = 6 (2+4)` cases die whenever the two-step arc midpoint is in
the dart plane (pm10 kill) and otherwise hand the residual configuration to
`hG6k5` (the one open slot), while the `k = 6 (2+4)` off-plane residual dies
by the slot-form retirements `pm12k6rCloseD2_p35` / `pm12k6rCloseD4_p35`
(pm12-k6d2-rest) and the `k = 6, d = 3` case dies by the W3a feed-slot
refutation `pm12w3aFeedContra_p35`, with the projection nonvanishing
discharged by `pm12w3bR3axis_p35`.  Assembly surgery (pm12-assembly-w1): the
tree block moved below the kit (its donor pieces are defined there), and the
`hR3axis`, `hG5sub4720`, and `hG6k6d2` slots are GONE from the signature
(discharged at their only consumption sites); the `hFeed` slot is retained -
the `d = 3` branch consumes it ONLY through the refutation, and no positive
donor can exist (W3a: the twenty items are jointly contradictory).
pm12-k5tree-w1: the LAST slot `hG6k5` is now GONE as well - the `k = 5`
off-plane witnesses die by the slot-form retirements `pm12k5tCloseD2_p35`
(witness `vv (p % 5 + 1)` = the case-A leaf `pm12k5tCaseA_p35`, witness
`vv (q % 5 + 1)` = the k6d2-rest case-B leaves at the ring offset `a5`) and
`pm12k5tCloseD3_p35` (both witnesses die at the relabeled offset `q % 5`).
The tree carries NO slot parameter beyond `hFeed`. -/
theorem pm12HrootTree_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0)) : False := by
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
  have hvne : ∀ i : ℕ, vv i ≠ (0:V3) := fun i => pm12Ne0_p35 hBB i
  have hncab : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hupR : ∀ y ∈ Set.range vv, (0:ℝ) ≤
      (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ) :=
    fun y hy => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan j y hy
  have hupU : ∀ l : ℕ, (0:ℝ) ≤ (vv l : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) := by
    intro l
    rw [dotProduct_comm]
    exact hupR (vv l) (Set.mem_range_self l)
  obtain ⟨cu, du, hcu⟩ := hu
  obtain ⟨cw, dw, hcw⟩ := hw
  have hUax : (u : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcu
  have hWax : (w : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcw
  set ax : V3 := (WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) with haxdef
  have hax0 : ax ≠ (0:V3) := by
    rw [haxdef]
    exact pmNormalAxisNe_p35 (hvne j) hncab
  have hap : p % s.k < s.k := Nat.mod_lt _ hk0
  have hbq : q % s.k < s.k := Nat.mod_lt _ hk0
  have hd21 : ¬((p % s.k + 1) % s.k = q % s.k) := by
    rw [Nat.mod_add_mod]
    exact hdiag.2.1
  have hd22 : ¬((q % s.k + 1) % s.k = p % s.k) := by
    intro hc
    rw [Nat.mod_add_mod] at hc
    exact hdiag.2.2 hc.symm
  have hgap := pm12DiagGap_p35 hk4 (by have := hscs.2.2.1; omega) hap hbq
    hdiag.1 hd21 hd22
  have hann : ∀ i : ℕ, (2:ℝ) ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 :=
    fun i => pm12Annulus_p35 hBB i
  have hdiagge : (2:ℝ) ≤ dist (vv (p % s.k)) (vv (q % s.k)) :=
    pm12ChordGe2_p35 hscs hBB hap hbq hdiag.1
  have hdiagUW : (2:ℝ) ≤ dist u w := by
    rw [← hp, ← hq]
    exact hdiagge
  have hduw : dist w u ≤ cstab := by rw [dist_comm]; exact hdist
  have hwuge : (2:ℝ) ≤ dist w u := by rw [dist_comm]; exact hdiagUW
  rcases Nat.lt_or_ge s.k 4 with hk4e | hk4ge
  · omega
  · -- k = 4 or 5
    rcases Nat.lt_or_ge s.k 5 with hk4c | hk5ge
    · -- ===== k = 4: CLOSED =====
      have hk4v : s.k = 4 := by omega
      rw [hk4v] at hdiag hgap
      have c43 : ¬(q % 4 = (p % 4 + 3) % 4) := fun he =>
        hdiag.2.2 (pm12Mod4Sub3_p35 he)
      have c44 : ¬(q % 4 = (p % 4 + 4) % 4) := by
        intro he
        rw [pm12Mod4Add4_p35, Nat.mod_mod_of_dvd p (dvd_refl 4)] at he
        exact hdiag.1 he.symm
      rcases hgap with hgap2 | hgap3 | hgap4
      · set a4 := p % 4 with ha4
        have hq4 : q % 4 = (a4 + 2) % 4 := hgap2
        have hu4 : u = vv a4 := by rw [← hp, hk4v, ← ha4]
        have hper4 : Periodic vv 4 := by rw [← hk4v]; exact hper
        have hdance : ∀ m : ℕ, vv (m % 4) = vv m := fun m =>
          pm12ResDance_p35 hper4 m
        have hw42 : vv ((a4 + 2) % 4) = vv (a4 + 2) := hdance (a4 + 2)
        have hw4 : w = vv (a4 + 2) := by rw [← hq, hk4v, hq4, hw42]
        have hx3 : vv (a4 + 4) = vv a4 := by
          have hz : a4 + 4 = a4 + 4 * 1 := by rw [Nat.mul_one]
          conv_lhs => rw [hz]
          exact pmOrthoPeriodicShift_p35 hper4 a4 1
        have hdA : (2:ℝ) ≤ dist (vv a4) (vv (a4 + 1)) :=
          pm12EdgeGe2_p35 hscs hBB hk0 a4
        have hdB : (2:ℝ) ≤ dist (vv (a4+1)) (vv (a4 + 2)) :=
          pm12EdgeGe2_p35 hscs hBB hk0 (a4 + 1)
        have hdC : (2:ℝ) ≤ dist (vv (a4+2)) (vv (a4 + 3)) :=
          pm12EdgeGe2_p35 hscs hBB hk0 (a4 + 2)
        have hdD : (2:ℝ) ≤ dist (vv (a4+3)) (vv (a4 + 4)) :=
          pm12EdgeGe2_p35 hscs hBB hk0 (a4 + 3)
        have hdA' : dist (vv a4) (vv (a4 + 1)) ≤ cstab :=
          pm12EdgeLeCstab_p35 hscs hBB (by omega) a4
        have hdB' : dist (vv (a4+1)) (vv (a4 + 2)) ≤ cstab :=
          pm12EdgeLeCstab_p35 hscs hBB (by omega) (a4 + 1)
        have hdC' : dist (vv (a4+2)) (vv (a4 + 3)) ≤ cstab :=
          pm12EdgeLeCstab_p35 hscs hBB (by omega) (a4 + 2)
        have hdD' : dist (vv (a4+3)) (vv (a4 + 4)) ≤ cstab :=
          pm12EdgeLeCstab_p35 hscs hBB (by omega) (a4 + 3)
        have hdiag42 : (2:ℝ) ≤ dist (vv a4) (vv (a4 + 2)) := by
          rw [← hu4, ← hw4]
          exact hdiagUW
        have hdist42 : dist (vv a4) (vv (a4 + 2)) ≤ cstab := by
          rw [← hu4, ← hw4]
          exact hdist
        have hU42 : ((vv a4 : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0 := by
          rw [← hu4]
          exact hUax
        have hW42 : ((vv (a4 + 2) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0 := by
          rw [← hw4]
          exact hWax
        have chD : dist (vv a4) (vv (a4 + 3)) ≤ cstab := by
          rw [dist_comm, ← hx3]
          exact hdD'
        have chD2 : (2:ℝ) ≤ dist (vv a4) (vv (a4 + 3)) := by
          rw [dist_comm, ← hx3]
          exact hdD
        by_cases hx1P : ((vv (a4 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0
        · refine @pmOrthoOffK4Kill_p35 ax (vv a4) (vv (a4 + 2)) (vv (a4 + 1))
            (vv (a4 + 3)) hax0 (hvne a4) (hvne (a4 + 2))
            (hvne (a4 + 1)) (hvne (a4 + 3)) hU42 hW42 hx1P
            (hann a4).1 (hann a4).2 (hann (a4+2)).1 (hann (a4+2)).2
            (hann (a4+3)).1 (hann (a4+3)).2 (hann (a4+1)).1 (hann (a4+1)).2
            chD (by rw [dist_comm]; exact hdC') (by rw [dist_comm]; exact hdB')
            (by rw [dist_comm]; exact hdA')
            hdist42 chD2
            (by rw [dist_comm]; exact hdC) (by rw [dist_comm]; exact hdB)
            (by rw [dist_comm]; exact hdA) hdiag42
        · by_cases hx2P : ((vv (a4 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
            = 0
          · refine @pmOrthoOffK4Kill_p35 ax (vv a4) (vv (a4 + 2)) (vv (a4 + 3))
              (vv (a4 + 1)) hax0 (hvne a4) (hvne (a4 + 2))
              (hvne (a4 + 3)) (hvne (a4 + 1)) hU42 hW42 hx2P
              (hann a4).1 (hann a4).2 (hann (a4+2)).1 (hann (a4+2)).2
              (hann (a4+1)).1 (hann (a4+1)).2 (hann (a4+3)).1 (hann (a4+3)).2
              hdA' hdB' hdC' (by rw [← hx3]; exact hdD')
              hdist42 hdA hdB hdC (by rw [← hx3]; exact hdD) hdiag42
          · exfalso
            have hvjDot : ((vv j : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0 := by
              rw [haxdef]
              exact dot_self_cross ((vv j : V3) : Fin 3 → ℝ)
                ((vv (j + 1) : V3) : Fin 3 → ℝ)
            have hvj1Dot : ((vv (j + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
                = 0 := by
              rw [haxdef]
              exact dot_cross_self ((vv j : V3) : Fin 3 → ℝ)
                ((vv (j + 1) : V3) : Fin 3 → ℝ)
            have hjt : ∀ t : ℕ, j % 4 = (a4 + t) % 4 →
                vv j = vv (a4 + t) ∧ vv (j + 1) = vv (a4 + t + 1) := by
              intro t ht
              have ht1 : (j + 1) % 4 = (a4 + t + 1) % 4 := by omega
              have hd1 : vv j = vv (j % 4) := (hdance j).symm
              have hd2 : vv (j + 1) = vv ((j + 1) % 4) := (hdance (j + 1)).symm
              rw [ht] at hd1
              rw [ht1] at hd2
              refine ⟨hd1.trans (hdance (a4 + t)),
                hd2.trans (hdance (a4 + t + 1))⟩
            have hja : j % 4 = a4 % 4 ∨ j % 4 = (a4 + 1) % 4 ∨
                j % 4 = (a4 + 2) % 4 ∨ j % 4 = (a4 + 3) % 4 := by omega
            rcases hja with hr | hr | hr | hr
            · obtain ⟨h1c, h2c⟩ := hjt 0 hr
              rw [h2c] at hvj1Dot
              exact hx1P hvj1Dot
            · obtain ⟨h1c, h2c⟩ := hjt 1 hr
              rw [h1c] at hvjDot
              exact hx1P hvjDot
            · obtain ⟨h1c, h2c⟩ := hjt 2 hr
              rw [h2c] at hvj1Dot
              exact hx2P hvj1Dot
            · obtain ⟨h1c, h2c⟩ := hjt 3 hr
              rw [h1c] at hvjDot
              exact hx2P hvjDot
      · exact absurd hgap3 c43
      · exact absurd hgap4 c44
    · -- k = 5 or 6
      rcases Nat.lt_or_ge s.k 6 with hk5t | hk6c
      · -- ===== k = 5 =====
        have hk5v : s.k = 5 := by omega
        -- keep the s.k-form diagonal for the slot-form retirement (the rw
        -- below rewrites hdiag into `scsDiag 5 p q`, which the donors do not
        -- take: their own `hk5` premise re-derives the k = 5 face)
        have hdiag0 : scsDiag s.k p q := hdiag
        rw [hk5v] at hdiag hgap
        have hper5 : Periodic vv 5 := by rw [← hk5v]; exact hper
        have hdance5 : ∀ m : ℕ, vv (m % 5) = vv m := fun m =>
          pm12ResDance_p35 hper5 m
        set a5 := p % 5 with ha5d
        have hu5 : u = vv a5 := by rw [← hp, hk5v, ← ha5d]
        rcases hgap with hgap2 | hgap3 | hgap4
        · have hq5 : q % 5 = (a5 + 2) % 5 := hgap2
          have hw52 : vv ((a5 + 2) % 5) = vv (a5 + 2) := hdance5 (a5 + 2)
          have hw5 : w = vv (a5 + 2) := by rw [← hq, hk5v, hq5, hw52]
          have hdA : (2:ℝ) ≤ dist (vv a5) (vv (a5 + 1)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 a5
          have hdB : (2:ℝ) ≤ dist (vv (a5+1)) (vv (a5 + 2)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 1)
          have hdA' : dist (vv a5) (vv (a5 + 1)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) a5
          have hdB' : dist (vv (a5+1)) (vv (a5 + 2)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a5 + 1)
          by_cases hx1P : ((vv (a5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
              = 0
          · have hn1 := pmAxisOrthoNC_p35 hax0 (hvne a5)
              (by rw [← hu5]; exact hUax)
            have hn2 := pmAxisOrthoNC_p35 hax0 (hvne (a5 + 1)) hx1P
            have hn3 := pmAxisOrthoNC_p35 hax0 (hvne (a5 + 2))
              (by rw [← hw5]; exact hWax)
            exact @pmOrthoTriCstabKill_p35 ax (vv a5) (vv (a5 + 1))
              (vv (a5 + 2)) hax0 (hvne a5) (hvne (a5 + 1)) (hvne (a5 + 2)) hn1
              hn2 hn3 (by rw [← hu5]; exact hUax) hx1P
              (by rw [← hw5]; exact hWax)
              (hann a5).1 (hann a5).2 (hann (a5+1)).1 (hann (a5+1)).2
              (hann (a5+2)).1 (hann (a5+2)).2
              hdA' hdB' (by rw [← hw5, ← hu5, dist_comm]; exact hdist)
              hdA hdB (by rw [← hw5, ← hu5, dist_comm]; exact hdiagUW)
          · exact pm12k5tCloseD2_p35 hscs hdiag0 hdist hp hq hBB hE hFF hk5v
              hgap2 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (a5 + 1), Or.inl (by rw [ha5d]), hx1P⟩
        · have hq5 : q % 5 = (a5 + 3) % 5 := hgap3
          have hw53 : vv ((a5 + 3) % 5) = vv (a5 + 3) := hdance5 (a5 + 3)
          have hw5 : w = vv (a5 + 3) := by rw [← hq, hk5v, hq5, hw53]
          have hx45 : (q % 5 + 1) % 5 = (a5 + 4) % 5 := by omega
          have hx4 : vv ((a5 + 4) % 5) = vv (a5 + 4) := hdance5 (a5 + 4)
          have hx4u : vv (a5 + 5) = vv a5 := by
            have hz : a5 + 5 = a5 + 5 * 1 := by rw [Nat.mul_one]
            conv_lhs => rw [hz]
            exact pmOrthoPeriodicShift_p35 hper5 a5 1
          have hdC : (2:ℝ) ≤ dist (vv (a5+3)) (vv (a5 + 4)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 3)
          have hdD : (2:ℝ) ≤ dist (vv (a5+4)) (vv (a5 + 5)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 4)
          have hdC' : dist (vv (a5+3)) (vv (a5 + 4)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a5 + 3)
          have hdD' : dist (vv (a5+4)) (vv (a5 + 5)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a5 + 4)
          by_cases hx4P : ((vv (a5 + 4) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
              = 0
          · have hn1 := pmAxisOrthoNC_p35 hax0 (hvne (a5 + 3))
              (by rw [← hw5]; exact hWax)
            have hn2 := pmAxisOrthoNC_p35 hax0 (hvne (a5 + 4)) hx4P
            have hn3 := pmAxisOrthoNC_p35 hax0 (hvne a5)
              (by rw [← hu5]; exact hUax)
            exact @pmOrthoTriCstabKill_p35 ax (vv (a5 + 3)) (vv (a5 + 4))
              (vv a5) hax0 (hvne (a5 + 3)) (hvne (a5 + 4)) (hvne a5) hn1 hn2
              hn3 (by rw [← hw5]; exact hWax) hx4P
              (by rw [← hu5]; exact hUax)
              (hann (a5+3)).1 (hann (a5+3)).2 (hann (a5+4)).1 (hann (a5+4)).2
              (hann a5).1 (hann a5).2
              hdC' (by rw [← hx4u]; exact hdD')
              (by rw [← hu5, ← hw5]; exact hdist)
              hdC (by rw [← hx4u]; exact hdD)
              (by rw [← hu5, ← hw5]; exact hdiagUW)
          · refine pm12k5tCloseD3_p35 hscs hdiag0 hdist hp hq hBB hE hFF hk5v
              hgap3 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (q % 5 + 1), Or.inr rfl, ?_⟩
            rw [(hdance5 (q % 5 + 1)).symm, hx45, hx4]
            exact hx4P
        · exfalso
          have hk05 : 0 < 5 := by rw [← hk5v]; exact hk0
          have hbq5 : q % 5 < 5 := Nat.mod_lt _ hk05
          have ha5b : a5 < 5 := by rw [ha5d]; omega
          have hsp : q % 5 = a5 + 4 ∨ q % 5 + 5 = a5 + 4 := by omega
          rcases hsp with hs | hs
          · exact hdiag.2.2 (by omega)
          · exact hdiag.2.2 (by omega)
      · -- ===== k = 6 =====
        have hk6v : s.k = 6 := by
          have hk6le := hscs.2.2.1
          omega
        -- keep the s.k-form diagonal for the slot-form retirements (the rw
        -- below rewrites hdiag into `scsDiag 6 p q`, which the donors do not
        -- take: their own `hk6` premise re-derives the k = 6 face)
        have hdiag0 : scsDiag s.k p q := hdiag
        rw [hk6v] at hdiag hgap
        have hper6 : Periodic vv 6 := by rw [← hk6v]; exact hper
        have hdance6 : ∀ m : ℕ, vv (m % 6) = vv m := fun m =>
          pm12ResDance_p35 hper6 m
        set a6 := p % 6 with ha6d
        have hu6 : u = vv a6 := by rw [← hp, hk6v, ← ha6d]
        have jump2 : ∀ m : ℕ, (2:ℝ) ≤ dist (vv m) (vv (m + 2)) := by
          intro m
          have hm6 : m % 6 < 6 := Nat.mod_lt _ (by rw [← hk6v]; exact hk0)
          have hn6 : (m + 2) % 6 < 6 := Nat.mod_lt _ (by rw [← hk6v]; exact hk0)
          have hj := pm12ChordGe2_p35 hscs hBB (i := m % s.k)
            (j := (m + 2) % s.k) (by rw [hk6v]; exact hm6)
            (by rw [hk6v]; exact hn6) (by rw [hk6v]; omega)
          rw [hk6v] at hj
          rw [← hdance6 m, ← hdance6 (m + 2)]
          exact hj
        rcases hgap with hgap2 | hgap3 | hgap4
        · have hq6 : q % 6 = (a6 + 2) % 6 := hgap2
          have hw62 : vv ((a6 + 2) % 6) = vv (a6 + 2) := hdance6 (a6 + 2)
          have hw6 : w = vv (a6 + 2) := by rw [← hq, hk6v, hq6, hw62]
          have hdA : (2:ℝ) ≤ dist (vv a6) (vv (a6 + 1)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 a6
          have hdB : (2:ℝ) ≤ dist (vv (a6+1)) (vv (a6 + 2)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 1)
          have hdA' : dist (vv a6) (vv (a6 + 1)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) a6
          have hdB' : dist (vv (a6+1)) (vv (a6 + 2)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 1)
          by_cases hx1P : ((vv (a6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
              = 0
          · have hn1 := pmAxisOrthoNC_p35 hax0 (hvne a6)
              (by rw [← hu6]; exact hUax)
            have hn2 := pmAxisOrthoNC_p35 hax0 (hvne (a6 + 1)) hx1P
            have hn3 := pmAxisOrthoNC_p35 hax0 (hvne (a6 + 2))
              (by rw [← hw6]; exact hWax)
            exact @pmOrthoTriCstabKill_p35 ax (vv a6) (vv (a6 + 1))
              (vv (a6 + 2)) hax0 (hvne a6) (hvne (a6 + 1)) (hvne (a6 + 2)) hn1
              hn2 hn3 (by rw [← hu6]; exact hUax) hx1P
              (by rw [← hw6]; exact hWax)
              (hann a6).1 (hann a6).2 (hann (a6+1)).1 (hann (a6+1)).2
              (hann (a6+2)).1 (hann (a6+2)).2
              hdA' hdB' (by rw [← hw6, ← hu6, dist_comm]; exact hdist)
              hdA hdB (by rw [← hw6, ← hu6, dist_comm]; exact hdiagUW)
          · exact pm12k6rCloseD2_p35 hscs hdiag0 hdist hp hq hBB hE hFF hk6v
              hgap2 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (a6 + 1), Or.inl (by rw [ha6d]), hx1P⟩
        · -- k = 6, d = 3: the G4 assembly
          have hq6 : q % 6 = (a6 + 3) % 6 := hgap3
          have hw63 : vv ((a6 + 3) % 6) = vv (a6 + 3) := hdance6 (a6 + 3)
          have hw6 : w = vv (a6 + 3) := by rw [← hq, hk6v, hq6, hw63]
          have hx6 : vv (a6 + 6) = vv a6 := by
            have hz : a6 + 6 = a6 + 6 * 1 := by rw [Nat.mul_one]
            conv_lhs => rw [hz]
            exact pmOrthoPeriodicShift_p35 hper6 a6 1
          have leA : dist (vv a6) (vv (a6 + 1)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) a6
          have leB : dist (vv (a6+1)) (vv (a6 + 2)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 1)
          have leC : dist (vv (a6+2)) (vv (a6 + 3)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 2)
          have leD : dist (vv (a6+3)) (vv (a6 + 4)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 3)
          have leE : dist (vv (a6+4)) (vv (a6 + 5)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 4)
          have leF : dist (vv (a6+5)) (vv (a6 + 6)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 5)
          have geA : (2:ℝ) ≤ dist (vv a6) (vv (a6 + 1)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 a6
          have geB : (2:ℝ) ≤ dist (vv (a6+1)) (vv (a6 + 2)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 1)
          have geC : (2:ℝ) ≤ dist (vv (a6+2)) (vv (a6 + 3)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 2)
          have geD : (2:ℝ) ≤ dist (vv (a6+3)) (vv (a6 + 4)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 3)
          have geE : (2:ℝ) ≤ dist (vv (a6+4)) (vv (a6 + 5)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 4)
          have geF : (2:ℝ) ≤ dist (vv (a6+5)) (vv (a6 + 6)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 5)
          obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 1)
          obtain ⟨y2', t2, hy2r, hy2o, ht2⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 2)
          obtain ⟨z1', s1, hz1r, hz1o, hs1⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 4)
          obtain ⟨z2', s2, hz2r, hz2o, hs2⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 5)
          have hduw66 : dist (vv a6) (vv (a6 + 3)) ≤ cstab := by
            rw [← hu6, ← hw6]
            exact hdist
          have hdg66 : (2:ℝ) ≤ dist (vv a6) (vv (a6 + 3)) := by
            rw [← hu6, ← hw6]
            exact hdiagUW
          have hread : ∀ (m n : ℕ), (0:ℝ) ≤
              (crossProduct ((vv m : V3) : Fin 3 → ℝ)
                ((vv (m + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv n : V3) : Fin 3 → ℝ) :=
            fun m n => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan m (vv n)
              (Set.mem_range_self n)
          have hNe := @pm12w3bR3axis_p35 ax (vv a6) (vv (a6 + 3)) (vv (a6 + 1))
            (vv (a6 + 2)) (vv (a6 + 4)) (vv (a6 + 5)) y1' y2' z1' z2' t1 t2 s1 s2
            hax0 (hvne a6) (hvne (a6 + 3))
            (by rw [← hu6]; exact hUax) (by rw [← hw6]; exact hWax)
            hy1o hy2o hz1o hz2o hy1r hy2r hz1r hz2r ht1 ht2 hs1 hs2
            (hann a6).1 (hann a6).2 (hann (a6 + 3)).1 (hann (a6 + 3)).2
            (hann (a6 + 1)).1 (hann (a6 + 1)).2 (hann (a6 + 2)).1 (hann (a6 + 2)).2
            (hann (a6 + 4)).1 (hann (a6 + 4)).2 (hann (a6 + 5)).1 (hann (a6 + 5)).2
            hdg66 hduw66
            geA geB geC geD geE (by rw [← hx6]; exact geF)
            leC (by rw [← hx6]; exact leF)
            (jump2 a6) (jump2 (a6 + 3))
            (by rw [dist_comm]; exact jump2 (a6 + 1))
            (by rw [dist_comm, ← hx6]; exact jump2 (a6 + 4))
            (hread a6 (a6 + 3)) (hread a6 (a6 + 4)) (hread a6 (a6 + 5))
            (hread (a6 + 3) a6) (hread (a6 + 3) (a6 + 1))
            (hread (a6 + 3) (a6 + 2))
            (hread (a6 + 4) (a6 + 1))
            (by rw [← hx6]; exact hread (a6 + 5) (a6 + 3))
            (by rw [← hx6]; exact hread (a6 + 5) (a6 + 1))
            (hread (a6 + 1) (a6 + 4)) (hread (a6 + 1) (a6 + 5))
            (hread (a6 + 2) a6) (hread (a6 + 2) (a6 + 4))
            (hread (a6 + 2) (a6 + 5))
            (hread (a6 + 4) (a6 + 2))
            (by rw [← hx6]; exact hread (a6 + 5) (a6 + 2))
            (by rw [← hx6]; exact hread (a6 + 5) (a6 + 3))
          -- FEED-FREE close (pm12-feedfree-w2): the diagonal orientation
          -- dichotomy splits the branch, each side kills its two lifted-tail
          -- cases by the dart-read contradiction and closes on the planar
          -- squeeze leaf over the surviving in-plane arcs (the `k = 6`
          -- counting cap `pmCountK6_p35` supplies the `2 * h0` edge bounds).
          have le25 : ∀ m : ℕ, dist (vv m) (vv (m + 1)) ≤ 2 * h0 := by
            intro m
            have hres6 := pmCountK6_p35 s hscs hk6v (m % 6)
              (Nat.mod_lt _ (by rw [← hk6v]; exact hk0))
            have hbb := (hBB.2.2.1 (m % 6) (m % 6 + 1)).2
            have hidx : (m % 6 + 1) % 6 = (m + 1) % 6 := by omega
            rw [← hdance6 m, ← hdance6 (m + 1), ← hidx, hdance6 (m % 6 + 1)]
            exact le_trans hbb hres6.2
          rcases pm12ffDiagSplit_p35 (u := u) (w := w) hax0
              (by rw [hu6]; exact hvne a6) (by rw [hw6]; exact hvne (a6 + 3))
              hUax hWax (by rw [hu6]; exact (hann a6).1)
              (by rw [hu6]; exact (hann a6).2)
              (by rw [hw6]; exact (hann (a6 + 3)).1)
              (by rw [hw6]; exact (hann (a6 + 3)).2)
              (by rw [hu6, hw6]; exact hdg66) (by rw [hu6, hw6]; exact hduw66)
              with hyd | hzd
          · by_cases ht1z : t1 = 0
            · by_cases ht2z : t2 = 0
              · have hy1v : vv (a6 + 1) = y1' := by
                  rw [hy1r, ht1z, zero_smul, add_zero]
                have hy2v : vv (a6 + 2) = y2' := by
                  rw [hy2r, ht2z, zero_smul, add_zero]
                have hy1n : y1' ≠ (0:V3) := by
                  rw [← hy1v]; exact hvne (a6 + 1)
                have hy2n : y2' ≠ (0:V3) := by
                  rw [← hy2v]; exact hvne (a6 + 2)
                have hp2p : (2:ℝ) ≤ ‖y1'‖ := by
                  rw [← hy1v]; exact (hann (a6 + 1)).1
                have hpap : ‖y1'‖ ≤ 2 * h0 := by
                  rw [← hy1v]; exact (hann (a6 + 1)).2
                have hq2p : (2:ℝ) ≤ ‖y2'‖ := by
                  rw [← hy2v]; exact (hann (a6 + 2)).1
                have hqap : ‖y2'‖ ≤ 2 * h0 := by
                  rw [← hy2v]; exact (hann (a6 + 2)).2
                have e1p : dist u y1' ≤ 2 * h0 := by
                  rw [hu6, ← hy1v]; exact le25 a6
                have e2p : dist y1' y2' ≤ 2 * h0 := by
                  rw [← hy1v, ← hy2v]; exact le25 (a6 + 1)
                have e3p : dist y2' w ≤ 2 * h0 := by
                  rw [← hy2v, hw6]; exact le25 (a6 + 2)
                have g1p : (2:ℝ) ≤ dist u y1' := by
                  rw [hu6, ← hy1v]; exact geA
                have g2p : (2:ℝ) ≤ dist y1' y2' := by
                  rw [← hy1v, ← hy2v]; exact geB
                have g3p : (2:ℝ) ≤ dist y2' w := by
                  rw [← hy2v, hw6]; exact geC
                have j1p : (2:ℝ) ≤ dist u y2' := by
                  rw [hu6, ← hy2v]; exact jump2 a6
                have j2p : (2:ℝ) ≤ dist y1' w := by
                  rw [← hy1v, hw6]; exact jump2 (a6 + 1)
                have hu2p : (2:ℝ) ≤ ‖u‖ := by
                  rw [hu6]; exact (hann a6).1
                have huap : ‖u‖ ≤ 2 * h0 := by
                  rw [hu6]; exact (hann a6).2
                have hw2p : (2:ℝ) ≤ ‖w‖ := by
                  rw [hw6]; exact (hann (a6 + 3)).1
                have hwap : ‖w‖ ≤ 2 * h0 := by
                  rw [hw6]; exact (hann (a6 + 3)).2
                have hdgp : (2:ℝ) ≤ dist u w := by
                  rw [hu6, hw6]; exact hdg66
                have edp : dist u w ≤ cstab := by
                  rw [hu6, hw6]; exact hduw66
                exact pm12ffPlanarSqueeze_p35 (u := u) (p := y1') (q := y2')
                  (w := w) hax0 (by rw [hu6]; exact hvne a6) hy1n hy2n
                  (by rw [hw6]; exact hvne (a6 + 3))
                  hUax hy1o hy2o hWax
                  hu2p huap hp2p hpap hq2p hqap hw2p hwap
                  e1p e2p e3p g1p g2p g3p j1p j2p hdgp edp hyd.2
              · have ht2p : (0:ℝ) < t2 :=
                  lt_of_le_of_ne ht2 (fun h => ht2z h.symm)
                exact pm12ffLiftTailKillW_p35 (u := u) (w := w) (p := y2')
                  (q := vv (a6 + 2)) (t := t2) hax0 hUax hWax hy2o ht2p hy2r
                  hyd.1 (by rw [hw6, hu6]; exact hread (a6 + 2) a6)
            · have ht1p : (0:ℝ) < t1 :=
                lt_of_le_of_ne ht1 (fun h => ht1z h.symm)
              exact pm12ffLiftTailKill_p35 (u := u) (w := w) (p := y1')
                (q := vv (a6 + 1)) (t := t1) hax0 hUax hWax hy1o ht1p hy1r
                hyd.1 (by rw [hu6, hw6]; exact hread a6 (a6 + 3))
          · by_cases hs1z : s1 = 0
            · by_cases hs2z : s2 = 0
              · have hz1v : vv (a6 + 4) = z1' := by
                  rw [hz1r, hs1z, zero_smul, add_zero]
                have hz2v : vv (a6 + 5) = z2' := by
                  rw [hz2r, hs2z, zero_smul, add_zero]
                have hz1n : z1' ≠ (0:V3) := by
                  rw [← hz1v]; exact hvne (a6 + 4)
                have hz2n : z2' ≠ (0:V3) := by
                  rw [← hz2v]; exact hvne (a6 + 5)
                have hp2p : (2:ℝ) ≤ ‖z1'‖ := by
                  rw [← hz1v]; exact (hann (a6 + 4)).1
                have hpap : ‖z1'‖ ≤ 2 * h0 := by
                  rw [← hz1v]; exact (hann (a6 + 4)).2
                have hq2p : (2:ℝ) ≤ ‖z2'‖ := by
                  rw [← hz2v]; exact (hann (a6 + 5)).1
                have hqap : ‖z2'‖ ≤ 2 * h0 := by
                  rw [← hz2v]; exact (hann (a6 + 5)).2
                have e1p : dist w z1' ≤ 2 * h0 := by
                  rw [hw6, ← hz1v]; exact le25 (a6 + 3)
                have e2p : dist z1' z2' ≤ 2 * h0 := by
                  rw [← hz1v, ← hz2v]; exact le25 (a6 + 4)
                have e3p : dist z2' u ≤ 2 * h0 := by
                  rw [← hz2v, hu6, ← hx6]; exact le25 (a6 + 5)
                have g1p : (2:ℝ) ≤ dist w z1' := by
                  rw [hw6, ← hz1v]; exact geD
                have g2p : (2:ℝ) ≤ dist z1' z2' := by
                  rw [← hz1v, ← hz2v]; exact geE
                have g3p : (2:ℝ) ≤ dist z2' u := by
                  rw [← hz2v, hu6, ← hx6]; exact geF
                have j1p : (2:ℝ) ≤ dist w z2' := by
                  rw [hw6, ← hz2v]; exact jump2 (a6 + 3)
                have j2p : (2:ℝ) ≤ dist z1' u := by
                  rw [← hz1v, hu6, ← hx6]; exact jump2 (a6 + 4)
                have hw2p : (2:ℝ) ≤ ‖w‖ := by
                  rw [hw6]; exact (hann (a6 + 3)).1
                have hwap : ‖w‖ ≤ 2 * h0 := by
                  rw [hw6]; exact (hann (a6 + 3)).2
                have hu2p : (2:ℝ) ≤ ‖u‖ := by
                  rw [hu6]; exact (hann a6).1
                have huap : ‖u‖ ≤ 2 * h0 := by
                  rw [hu6]; exact (hann a6).2
                exact pm12ffPlanarSqueeze_p35 (u := w) (p := z1') (q := z2')
                  (w := u) hax0 (by rw [hw6]; exact hvne (a6 + 3)) hz1n hz2n
                  (by rw [hu6]; exact hvne a6)
                  hWax hz1o hz2o hUax
                  hw2p hwap hp2p hpap hq2p hqap hu2p huap
                  e1p e2p e3p g1p g2p g3p j1p j2p hwuge hduw hzd.2
              · have hs2p : (0:ℝ) < s2 :=
                  lt_of_le_of_ne hs2 (fun h => hs2z h.symm)
                exact pm12ffLiftTailKillW_p35 (u := w) (w := u) (p := z2')
                  (q := vv (a6 + 5)) (t := s2) hax0 hWax hUax hz2o hs2p hz2r
                  hzd.1 (by rw [hu6, ← hx6, hw6]; exact hread (a6 + 5) (a6 + 3))
            · have hs1p : (0:ℝ) < s1 :=
                lt_of_le_of_ne hs1 (fun h => hs1z h.symm)
              exact pm12ffLiftTailKill_p35 (u := w) (w := u) (p := z1')
                (q := vv (a6 + 4)) (t := s1) hax0 hWax hUax hz1o hs1p hz1r
                hzd.1 (by rw [hw6, hu6]; exact hread (a6 + 3) a6)
        · have hq6 : q % 6 = (a6 + 4) % 6 := hgap4
          have hw64 : vv ((a6 + 4) % 6) = vv (a6 + 4) := hdance6 (a6 + 4)
          have hw6 : w = vv (a6 + 4) := by rw [← hq, hk6v, hq6, hw64]
          have hx56 : (q % 6 + 1) % 6 = (a6 + 5) % 6 := by omega
          have hx5 : vv ((a6 + 5) % 6) = vv (a6 + 5) := hdance6 (a6 + 5)
          have hx5u : vv (a6 + 6) = vv a6 := by
            have hz : a6 + 6 = a6 + 6 * 1 := by rw [Nat.mul_one]
            conv_lhs => rw [hz]
            exact pmOrthoPeriodicShift_p35 hper6 a6 1
          have hdE : (2:ℝ) ≤ dist (vv (a6+4)) (vv (a6 + 5)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 4)
          have hdF : (2:ℝ) ≤ dist (vv (a6+5)) (vv (a6 + 6)) :=
            pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 5)
          have hdE' : dist (vv (a6+4)) (vv (a6 + 5)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 4)
          have hdF' : dist (vv (a6+5)) (vv (a6 + 6)) ≤ cstab :=
            pm12EdgeLeCstab_p35 hscs hBB (by omega) (a6 + 5)
          by_cases hx5P : ((vv (a6 + 5) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
              = 0
          · have hn1 := pmAxisOrthoNC_p35 hax0 (hvne (a6 + 4))
              (by rw [← hw6]; exact hWax)
            have hn2 := pmAxisOrthoNC_p35 hax0 (hvne (a6 + 5)) hx5P
            have hn3 := pmAxisOrthoNC_p35 hax0 (hvne a6)
              (by rw [← hu6]; exact hUax)
            exact @pmOrthoTriCstabKill_p35 ax (vv (a6 + 4)) (vv (a6 + 5))
              (vv a6) hax0 (hvne (a6 + 4)) (hvne (a6 + 5)) (hvne a6) hn1 hn2
              hn3 (by rw [← hw6]; exact hWax) hx5P
              (by rw [← hu6]; exact hUax)
              (hann (a6+4)).1 (hann (a6+4)).2 (hann (a6+5)).1 (hann (a6+5)).2
              (hann a6).1 (hann a6).2
              hdE' (by rw [← hx5u]; exact hdF')
              (by rw [← hu6, ← hw6]; exact hdist)
              hdE (by rw [← hx5u]; exact hdF)
              (by rw [← hu6, ← hw6]; exact hdiagUW)
          · refine pm12k6rCloseD4_p35 hscs hdiag0 hdist hp hq hBB hE hFF hk6v
              hgap4 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (q % 6 + 1), Or.inr ?_, ?_⟩
            · have hd1 : vv (q % 6 + 1) = vv ((q % 6 + 1) % 6) :=
                (hdance6 (q % 6 + 1)).symm
              rw [hd1, hx56, hx5]
            · rw [(hdance6 (q % 6 + 1)).symm, hx56, hx5]
              exact hx5P

/-- **THE PLANE-CROWDING RESIDUAL** (lkgrqui-planemiss2-w3): two distinct,
mutually non-adjacent (scsDiag) ring vertices can not both lie in one dart
face plane `aff {0, vv j, vv (j+1)}`.  This single named root absorbs all
four azimuth corners C1–C4 of `sectorTriPlaneMiss_p35`: C1 at dart `j`
directly; C2 at dart `j + k - 1` (the span-face plane `aff {0, vv i,
vv (i+k-1)}` is the dart-`(i+k-1)` face plane by `wedgeVvAddK_p35`); C3/C4
at dart `j` with the flat-span rendering.  HOL route (TECOXBM.hl:311
`AFF_GT_INTER_AFF_SY` endgame): (i) the whole ring sits in every dart's
closed half-space (`pmCrossGeDart_p35`, closed in this file); (ii) an
in-plane vertex propagates plane membership to its ring neighbors by the
sign algebra `det(x, x⁺, b) = β·det(b, c, x⁺)`, `det(x, x⁺, c) =
-α·det(b, c, x⁺)` against the two neighbor darts' half-spaces; (iii) with
the whole ring coplanar, the planar winding + consecutive `b ≤ cstab` +
pairwise `2 ≤ a` at distinct residues (`isScsV39`) + `ncard + k ≤ 6` +
`dist u w ≤ cstab` contradict.

pm7 status (lkgrqui-planemiss7-w3): the statement is frozen verbatim; the
body now branches on the sector span `θ_j`.  Case `θ_j < π` is CLOSED: the
successor is forced off the dart plane (`pmEOffPlaneOfLtPi_p35`) and the
Fork-2 kill closes (`pmFork2Kill_p35`).  Case `θ_j = π` is reduced by the
closed flat-sector reducer (`pmBRootReduce_p35`): the span vertex `d` sits
in the plane on the negative `b`-side, and every placement of the successor
`e` either dies (cone kill / antipodal wedge) or leaves the winding-order
survivor data (negative `a`-coefficient, or the antipodal wedge with the
dart-`(j+1)` sector flat).  The residual root (single sorry below) is the
ring winding order + annulus metric squeeze over that survivor data.

pm8 status (lkgrqui-planemiss8-w3): the statement stays frozen verbatim; the
pm8 kit (between the flat-sector reducer and this theorem) globalizes every
residual leaf's dart half-space to the whole ring, flattens the successor
sector, and detects the capped-vertex quadrants, and its two globalizers are
wired into the case branches below; the residual root is now precisely the
planar winding order + annulus metric squeeze over that data (see the root
comment below for the exact next-lane roadmap).

pm9 status (lkgrqui-planemiss9-w3): the statement stays frozen verbatim; the
pm9 kit (between `pmFlatSuccPi_p35` and this theorem) closes the normal-axis
azimuth engine — the coerced cross-product axis is nonzero
(`pmNormalAxisNe_p35`), orthogonal plane vectors are never collinear with it
(`pmAxisOrthoNC_p35`), azimuth zero renders as open-ray + axis slack
(`pmAzimNormalRender0_p35`), the cosine identity `cos(azim 0 ax a x)·(‖a‖‖x‖)
= a⬝x` holds for axis-orthogonal `a, x` (`pmAzimOrthoCos_p35`, frame
computation), the cross-sign side placement `(a×x)·ax ≷ 0 ⟹ azim 0 ax a x ≶ π`
(`pmAzimOrthoSideGt/Lt_p35`), the FAN-free additive chain instance
(`pmAzimNormalChain_p35`), and the metric gap bounds (chord ≥ 2 ⟹ azimuthal
cos ≤ 2719/3969 `pmAzimOrthoGap46_p35`; chord ≤ cstab ⟹ cos ≥ −10601/80000
`pmAzimOrthoFarCos_p35`; the `[0, π]` arccos form `pmAzimOrthoGapGe_p35`).
All standard-three (axcheck-pm9.out). The residual root narrows to: the
azimuthal step bound is an IN-PLANE-pair statement — an off-plane vertex
(`n·v > 0`, small projection radius) admits an azimuthally tiny/backtracking
step at chord ∈ [2, cstab], so the winding kill needs the in-plane
run/squeeze endgame (see the root comment below). -/
theorem pmPlaneCrowding_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0)) : False := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  obtain ⟨-, hθle⟩ := wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan j
  -- THE SINGLE RESIDUAL ROOT (this theorem's own sorry, until closed): the
  -- winding-order root.  Leaves reaching it carry, after the two closed
  -- reducers: (R-flat) `θ_j = π` with `d = vv (j+k-1)` in the dart-`j`
  -- plane at negative `b`-coordinate, plus either the half-plane data
  -- (`α_u, α_w ≥ 0` when `e` is off the plane) or the antipodal-wedge data
  -- (`e` at negative `a`- and `b`-coordinate with the dart-`(j+1)` sector
  -- flat); or (R-tilt) the survivor `e` at negative `a`-coefficient.
  -- pm8 (lkgrqui-planemiss8-w3) globalizes every leaf's dart half-space to
  -- the whole ring (pmTiltUpperHalf_p35 / pmFlatAUpperHalf_p35, wired below),
  -- flattens the successor sector (`pmFlatSuccPi_p35`: the survivor forces
  -- `θ_{j+1} = π`), and detects capped-vertex quadrants (`pmCapQuadSucc_p35`
  -- / `pmCapQuadPred_p35`: an in-plane vertex with a capped neighbor is
  -- forced into `α ≤ 0 ∧ 0 ≤ β` resp. `0 ≤ α ∧ β ≤ 0`).  The remaining core
  -- is the planar winding order: polar angles via the normal-axis azimuth
  -- (`azim 0 (a×b) a y`, FAN-free chain by `azimAddTriple_p35` +
  -- `azim_compl`), the step bounds (chord ≤ cstab ⟹ step ≤ 97.63° by
  -- `pmFarCos_p35`; chord ≥ 2 ⟹ step ≥ 46.74° by `pmCosLe46_p35`), and the
  -- k ∈ {4,5,6} squeeze/counting (`pmDiag2Squeeze_p35` at the common
  -- run-neighbour; k = 6 via the counting conjunct, k ∈ {4,5} via
  -- ncard ≤ 2/1).  pm9 (lkgrqui-planemiss9-w3) closes the normal-axis
  -- azimuth ENGINE (pm9 kit above, all standard-three): with `axN := (a×b)`,
  -- `azim 0 axN a x` reads in-plane polar angles; azimuth zero = open
  -- `a`-ray (pmAzimNormalRender0_p35), `cos(azim)·(‖a‖‖x‖) = a⬝x`
  -- (pmAzimOrthoCos_p35), cross-sign placement `(a×x)·ax ≷ 0 ⟹ azim ≶ π`
  -- (pmAzimOrthoSideGt/Lt_p35), additive chain (pmAzimNormalChain_p35), and
  -- the metric gap bounds for axis-orthogonal pairs: chord ≥ 2 ⟹ azimuthal
  -- cos ≤ 2719/3969 (≥ 46.74° gap), chord ≤ cstab ⟹ cos ≥ −10601/80000
  -- (≤ 97.63° gap), plus the `[0, π]` arccos form (pmAzimOrthoGap46/
  -- FarCos/GapGe_p35).  REMAINING CORE (pm9 sizing finding): the step lower
  -- bound is an IN-PLANE-pair statement — an off-plane vertex with small
  -- projection radius admits an azimuthally tiny (even backtracking) step at
  -- chord ∈ [2, cstab], so the naive 3-step arc ≥ 140.2° account fails for
  -- off-plane runs; the kill needs (i) the d = 2 squeeze at the common
  -- in-plane neighbour (pmDiag2Squeeze_p35, blocked case via the quadrant
  -- route pmCapQuadSucc/Pred_p35 + pmNotSameRay_p35 — same-azimuth in-plane
  -- pairs are same-ray kills), (ii) the d = 3 counting/angle account after
  -- planarity of the arc is established (planarity propagation: a blocked
  -- in-plane triple forces neighbour darts' planes to coincide with P), and
  -- (iii) the wrap Σ gaps = 2π for in-plane runs.  DISCHARGES: next-lane
  -- input; the ladder pieces above are all closed (standard three).
  -- pm12-assembly-w1 ASSEMBLY: the root tree with four of its five slots
  -- retired.  `hG6k6d2` died by the slot-form retirements `pm12k6rCloseD2_p35`
  -- / `pm12k6rCloseD4_p35`; `hR3axis` by `pm12w3bR3axis_p35` at the `d = 3`
  -- branch; `hG5sub4720` lost its only consumer when the `d = 3` branch was
  -- closed by the W3a feed-slot refutation `pm12w3aFeedContra_p35`.  The
  -- `hFeed` slot is retained in the tree (the refutation consumes the twenty
  -- items) and is NOT positively supplyable - W3a proved the twenty items
  -- jointly contradictory, so no honest donor can exist; deleting the slot
  -- needs a feed-free `d = 3` kill (RevFrame-repaired consumers, new-evidence
  -- lane).  `hG6k5` is the k = 5, d ∈ {2, 3} off-plane-witness residual: all
  -- leaf tools are certified (`pm12w3cSlotKill_p35` / `pm12w3cPairRefine_p35`
  -- / `pm12w4cDartHighHead_p35` / `pm12w4cDartHighTail_p35` /
  -- `pm12w4cb2TriChordFull_p35` / `pm12w3c2CornerY1_p35`), the four branch
  -- assemblies are now BUILT (pm12-k5tree-w1): the slot-form donors
  -- `pm12k5tCloseD2_p35` / `pm12k5tCloseD3_p35` (case-A leaf
  -- `pm12k5tCaseA_p35` = the three-step in-plane chain kill `3*alpha0 > beta0`
  -- plus the two `pi`-sandwich tiers; case-B witnesses die by the k6d2-rest
  -- case-B leaves at the relabeled ring offsets) consume the two `k = 5`
  -- branch sites, so the tree signature carries NO slot parameter beyond
  -- `hFeed`.  THE RESIDUAL below is `hFeed` ALONE (the file's single bare
  -- sorry).
  have hroot : False := by
    exact pm12HrootTree_p35 hscs hdiag hdist hp hq hBB hE hFF j hu hw
  rcases lt_or_eq_of_le hθle with hθlt | hθeq
  · -- Case A: θ_j < π (Fork-2 closed; the survivor leaf globalizes the
    -- dart-(j+1) half-space by the pm8 kit)
    rcases pmEOffPlaneOfLtPi_p35 hscs hdiag hBB hE hFF j hθlt with heP | hop
    · exact pmFork2Kill_p35 hscs hdiag hp hq hBB hE hFF j hu hw heP hθlt
    · have hup : ∀ y ∈ Set.range vv, (0:ℝ) ≤
          (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ
            (y : Fin 3 → ℝ) :=
        fun y hy => pmTiltUpperHalf_p35 hscs hdiag hBB hE hFF j hop y hy
      exact hroot
  · -- Case B: θ_j = π: every reducer leaf globalizes the dart half-space
    -- (in-plane successor leaves via the survivor data, off-plane successor
    -- via the negative-b-side span vertex)
    obtain ⟨hdneg, hB1, hB2⟩ :=
      pmBRootReduce_p35 hscs hdiag hp hq hBB hE hFF j hu hw hθeq
    by_cases heP : ∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) +
      de • (vv (j + 1) - 0)
    · have hsurv : ∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) +
          de • (vv (j + 1) - 0) ∧ ce < 0 := by
        rcases hB2 heP with h | h
        · exact h
        · obtain ⟨hanti, -⟩ := h
          obtain ⟨ce, de, hM, hce, -⟩ := hanti
          exact ⟨ce, de, hM, hce⟩
      have hup : ∀ y ∈ Set.range vv, (0:ℝ) ≤
          (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ
            (y : Fin 3 → ℝ) :=
        fun y hy => pmTiltUpperHalf_p35 hscs hdiag hBB hE hFF j hsurv y hy
      exact hroot
    · have hup : ∀ y ∈ Set.range vv, (0:ℝ) ≤
          (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ
            (y : Fin 3 → ℝ) :=
        fun y hy => pmFlatAUpperHalf_p35 hscs hdiag hBB hE hFF j hdneg y hy
      exact hroot
  -- DISCHARGES (next-lane input): the winding kill is the planar polar-angle
  -- chain (normal-axis azimuth) + metric squeeze (k ∈ {4,5,6} from
  -- diagKGe4/scsKLe6), fed by the pm8 globalization/quadrant data.
/-- **THE SHARPENED NAMED RESIDUAL** (lkgrqui-sectortri-w2): the diagonal
endpoints never sit together in an azimuth corner of any dart sector.
With `φ_x(j) := azim 0 (vv j) (vv (j+1)) x` and
`θ_j := azim 0 (vv j) (vv (j+1)) (vv (j+s.k-1))` (the sector span, which
`wedgeSectorMem_p35` bounds by π and `dartSpanNeCyc_p35` unbounds from 0)
the four corners are: C1 `φ_u = φ_w = 0`, C2 `φ_u = φ_w = θ`, and — for
flat darts θ = π — C3 `(φ_u, φ_w) = (0, π)`, C4 `(φ_u, φ_w) = (π, 0)`.
This is the azimuth rendering of the dart-plane miss
`¬(u ∈ aff {0, vv j, vv (j+1)} ∧ w ∈ aff {…})`, i.e. the strictness core
of HOL `AFF_GT_INTER_AFF_SY` (TECOXBM.hl:311, QKNVMLB.hl 3838-4024):
the same-azimuth pairs with axial separation and the opposite-azimuth
pairs at flat darts satisfy every readable metric conjunct (annulus
norms, a-bounds at distinct residues, consecutive b ≤ cstab, and the
ConvexLocalFan conjunct itself — a span-π dart only forces the closed
half-space), so the exclusion must come from the full fan-theory route
(HOL route: DETERMINE_WEDGE_IN_FAN + PGSQVBL + LOFA_DETERMINE_AZIM_IN_FA
+ AZIM_PI_WEDGE_GE_CROSS_DOT + WEDGE_GE_EQ_AFF_GE + AZIM_CYCLE_EQ_SIGMA_FAN
+ sigma_fan_in_set_of_edge + UNIQUE_AZIM_0_POINT_FAN + FAN_IMP_EE_EQ_SET_OF_EDGE
+ LOFA_CARD_EE_V_1; Lean-world pieces `unique_azim0_point_fan`,
`unique_azim_point_fan`, `sum2_azim_fan`, `mono_sigma_fan`,
`permutes_sigma_fan` are in the closure and standard-three, probe
probes/probe1_fanvis.lean — the remaining chain is the next lane's
sizing input). -/
private theorem sectorTriPlaneMiss_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (_hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) :
    ∀ j : ℕ,
      ¬(azim 0 (vv j) (vv (j + 1)) u = 0 ∧ azim 0 (vv j) (vv (j + 1)) w = 0) ∧
      ¬(azim 0 (vv j) (vv (j + 1)) u = azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) ∧
        azim 0 (vv j) (vv (j + 1)) w = azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1))) ∧
      ¬(azim 0 (vv j) (vv (j + 1)) u = 0 ∧ azim 0 (vv j) (vv (j + 1)) w = Real.pi) ∧
      ¬(azim 0 (vv j) (vv (j + 1)) u = Real.pi ∧ azim 0 (vv j) (vv (j + 1)) w = 0) := by
  intro j
  have hk3 : 3 ≤ s.k := hscs.2.1
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · -- C1: both endpoints at azimuth 0 sit in the dart face plane
    obtain ⟨hu0, hw0⟩ := hc
    obtain ⟨huP, hwP, -⟩ := pmC1AtDart_p35 hscs hdiag hp hq hBB hE hFF j hu0 hw0
    exact pmPlaneCrowding_p35 hscs hdiag _hdist hp hq hBB hE hFF j huP hwP
  · -- C2: the span-face plane aff {0, vv j, vv (j+k-1)} is the dart
    -- (j+k-1) face plane (wedgeVvAddK_p35 rewrites vv (j+k) = vv j)
    obtain ⟨huθ, hwθ⟩ := hc
    obtain ⟨c1, d1, hu1⟩ := (pmC2AtDart_p35 hscs hdiag hp hq hBB hE hFF j huθ hwθ).1
    obtain ⟨c2, d2, hw1⟩ := (pmC2AtDart_p35 hscs hdiag hp hq hBB hE hFF j huθ hwθ).2.1
    have hj1 : (j + s.k - 1) + 1 = j + s.k := by omega
    have hvsi : vv (j + s.k - 1 + 1) = vv j := by
      rw [hj1]; exact wedgeVvAddK_p35 hBB.2.1 j
    refine pmPlaneCrowding_p35 hscs hdiag _hdist hp hq hBB hE hFF (j + s.k - 1) ?_ ?_
    · exact ⟨d1, c1, by rw [hu1, hvsi]; exact add_comm _ _⟩
    · exact ⟨d2, c2, by rw [hw1, hvsi]; exact add_comm _ _⟩
  · -- C3: u at azimuth 0, w at azimuth π (flat span)
    obtain ⟨hu0, hwπ⟩ := hc
    obtain ⟨huP, hwP, -, -⟩ := pmC3AtDart_p35 hscs hdiag hp hq hBB hE hFF j hu0 hwπ
    exact pmPlaneCrowding_p35 hscs hdiag _hdist hp hq hBB hE hFF j huP hwP
  · -- C4: u at azimuth π, w at azimuth 0 (flat span)
    obtain ⟨huπ, hw0⟩ := hc
    obtain ⟨huP, hwP, -, -⟩ := pmC4AtDart_p35 hscs hdiag hp hq hBB hE hFF j huπ hw0
    exact pmPlaneCrowding_p35 hscs hdiag _hdist hp hq hBB hE hFF j huP hwP
  -- DISCHARGES (lkgrqui-planemiss2-w3): source TECOXBM.hl:311
  -- (AFF_GT_INTER_AFF_SY) strictness core.  All four corners reduce to the
  -- named residual `pmPlaneCrowding_p35` (single sorryAx root): C1 @ dart
  -- j, C2 @ dart j+k-1, C3/C4 @ dart j via the π-rendering
  -- (pmRenderPi_p35).  Consumed by sectorTriCore_p35 unchanged.

/-- The on-axis x θ-boundary corner kill (new kit item). -/
private theorem axisBoundKill_p35 {b c d u w : V3} (θ' : ℝ)
    (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hncbc : ¬ Collinear3 0 b c) (hncdb : ¬ Collinear3 0 d b)
    (hθw : azim 0 b c w = azim 0 b c d)
    (hncbw : ¬ Collinear3 0 b w)
    (haxu : Collinear3 0 b u)
    (hC1 : ¬(azim 0 d b u = 0 ∧ azim 0 d b w = 0))
    (hC2 : ¬(azim 0 d b u = θ' ∧ azim 0 d b w = θ'))
    (hC3 : ¬(azim 0 d b u = 0 ∧ azim 0 d b w = Real.pi))
    (hC4 : ¬(azim 0 d b u = Real.pi ∧ azim 0 d b w = 0))
    (hbu : azim 0 d b u ≤ θ')
    (hθ'π : θ' ≤ Real.pi) : False := by
  have hbwd : ¬ Collinear3 0 b d := coll3swap_p35.not.mp hncdb
  obtain ⟨lam, hlam⟩ := (collinear3_iff_smul hb0).mp haxu
  obtain ⟨c1, hc1, c2, hc2⟩ :=
    (affGt_pair_iff (v0 := (0:V3)) (v1 := b) (x := d) (y := w)
      (Ne.symm hb0) hd0 (fun he => hncdb (by rw [he]; exact collinear3_pair_right rfl))).mp
      ((azim_eq_azim_iff hncbc hbwd hncbw).mp hθw.symm)
  have hu' : azim 0 d b u = 0 ∨ azim 0 d b u = Real.pi :=
    azimPlanePlace_p35 hd0 hb0 hncdb ⟨0, lam, by rw [hlam]; module⟩
  have hw' : azim 0 d b w = 0 ∨ azim 0 d b w = Real.pi :=
    azimPlanePlace_p35 hd0 hb0 hncdb ⟨c1, c2, hc2⟩
  rcases hu' with hu0' | huπ <;> rcases hw' with hw0' | hwπ
  · exact hC1 ⟨hu0', hw0'⟩
  · exact hC3 ⟨hu0', hwπ⟩
  · exact hC4 ⟨huπ, hw0'⟩
  · have hθ'eq : θ' = Real.pi := le_antisymm hθ'π (by rw [← huπ]; exact hbu)
    exact hC2 (by rw [hθ'eq]; exact ⟨huπ, hwπ⟩)


/-- **THE NAMED RESIDUAL** (lkgrqui-tecoxbm3-w2): the sector-triangle core,
k-generic — exactly `TECOXBMv2_p35` without the unused `hV` hypothesis.
Ladder status: L0/L1 (membership + consecutive non-collinearity), L2 (lune
rewrite, imported `wedge_eq_affGt`), L5 (cone transfer) and L6 (strict
sandwich, `azimSandwich_p35` above) are closed; the remaining roots L3/L4
are documented in the DISCHARGES note. -/
private theorem sectorTriCore_p35 (s : ScsV39) (p q : ℕ) (u w : V3)
    (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (_hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) :
    ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E := by
  -- kit extraction: k-guards, periodicity, injectivity, the fan structure
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk3lt : 3 < s.k := by omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  -- window vertices are nonzero (annulus), and the diag pair is a genuine pair
  have hvne : ∀ j : ℕ, vv j ≠ (0:V3) := by
    intro j hj
    have hm : vv j ∈ ballAnnulus := hBB.1 (Set.mem_range.mpr ⟨j, rfl⟩)
    exact hm.2 (by simp only [hj, ballAnnulus, Metric.mem_ball, dist_self]; norm_num)
  have hpk : p % s.k < s.k := Nat.mod_lt _ hk0
  have hqk : q % s.k < s.k := Nat.mod_lt _ hk0
  have huw : u ≠ w := by
    intro he
    have h : vv (p % s.k) = vv (q % s.k) := by rw [hp, hq]; exact he
    rw [periodic_mod_eq_p23 hper p, periodic_mod_eq_p23 hper q] at h
    have hm := vvModEq_p35 hk0 hper hinj h
    exact hdiag.1 hm
  have hu0 : u ≠ (0:V3) := by rw [← hp]; exact hvne _
  have hw0 : w ≠ (0:V3) := by rw [← hq]; exact hvne _
  -- the four corner exclusions at this dart and at the cyclically previous dart
  have hPM := sectorTriPlaneMiss_p35 hscs hdiag _hdist hp hq hBB hE hFF
  intro x hx
  obtain ⟨i, rfl⟩ : ∃ i, (vv i, vv (i + 1)) = x :=
    Set.mem_range.mp (by rw [hFF]; exact hx)
  rw [wedgeCyclic_p35 hk3 hper hinj hE i]
  intro t ht
  obtain ⟨β, γ, hβ, hγ, htr⟩ := (triMemAffGt_p35 (v0 := (0:V3)) (x := u) (y := w) (z := t)
    hu0 hw0 huw).mp ht
  have hbne : vv i ≠ (0:V3) := hvne i
  -- dart i facts: consecutive non-collinearity, sector span in (0, π]
  obtain ⟨hncbc, hncdb⟩ := vvNonCollStep_p35 hscs hBB hk3lt i
  have hspanπ : azim (0:V3) (vv i) (vv (i + 1)) (vv (i + s.k - 1)) ≤ Real.pi :=
    (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).2
  -- both diag endpoints sit in the closed sector at dart i
  have huR : u ∈ Set.range vv := Set.mem_range.mpr ⟨p % s.k, hp⟩
  have hwR : w ∈ Set.range vv := Set.mem_range.mpr ⟨q % s.k, hq⟩
  obtain ⟨huθ0, huθ⟩ := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).1 u huR
  obtain ⟨hwθ0, hwθ⟩ := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).1 w hwR
  -- far-dart bundle (dart i + k - 1, axis vv (i+k-1), start ray vv i), for the
  -- two boundary kills
  have hj1 : (i + s.k - 1) + 1 = i + s.k := by omega
  have hvsi : vv ((i + s.k - 1) + 1) = vv i := by
    rw [hj1]; exact wedgeVvAddK_p35 hper i
  obtain ⟨hC1f, hC2f, hC3f, hC4f⟩ := hPM (i + s.k - 1)
  rw [hvsi] at hC1f hC2f hC3f hC4f
  have hfarθ : azim (0:V3) (vv (i + s.k - 1)) (vv i) (vv (i + s.k - 1 + s.k - 1))
      ≤ Real.pi := by
    have h := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan (i + s.k - 1)).2
    rw [hvsi] at h
    exact h
  have hfaru : azim (0:V3) (vv (i + s.k - 1)) (vv i) u
      ≤ azim (0:V3) (vv (i + s.k - 1)) (vv i) (vv (i + s.k - 1 + s.k - 1)) := by
    obtain ⟨-, h1⟩ := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan (i + s.k - 1)).1 u huR
    rw [hvsi] at h1
    exact h1
  have hfarw : azim (0:V3) (vv (i + s.k - 1)) (vv i) w
      ≤ azim (0:V3) (vv (i + s.k - 1)) (vv i) (vv (i + s.k - 1 + s.k - 1)) := by
    obtain ⟨-, h1⟩ := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan (i + s.k - 1)).1 w hwR
    rw [hvsi] at h1
    exact h1
  -- the membership data: t = β•u + γ•w with β, γ > 0
  -- azimuth trichotomy of the diag pair at dart i
  rcases lt_trichotomy (azim (0:V3) (vv i) (vv (i + 1)) u)
      (azim (0:V3) (vv i) (vv (i + 1)) w) with hlt | heq | hgt
  · -- u strictly before w
    by_cases hφu0 : azim (0:V3) (vv i) (vv (i + 1)) u = 0
    · -- φu = 0: on-axis and in-plane sub-branches
      have hφwpos : 0 < azim (0:V3) (vv i) (vv (i + 1)) w := by linarith
      have hncbw : ¬ Collinear3 0 (vv i) w := fun hc =>
        ne_of_gt hφwpos (azimAxis_p35 hc)
      by_cases hxcol : Collinear3 0 (vv i) u
      · -- u on the dart axis: same-ray transfer, with the θ-boundary kill
        obtain ⟨lam, hlam⟩ := (collinear3_iff_smul hbne).mp hxcol
        have htin : t - 0 = γ • (w - 0) + (β * lam) • (vv i - 0) := by
          rw [htr, hlam]; module
        have hncbt : ¬ Collinear3 0 (vv i) t := by
          intro hc
          obtain ⟨α, hα⟩ := (collinear3_iff_smul hbne).mp hc
          apply hncbw
          have hk1 : γ • (w - 0) + (β * lam) • (vv i - 0) = α • (vv i - 0) := by
            rw [← htin, hα]
          have hk2 : γ • (w - 0) = (α - β * lam) • (vv i - 0) := by
            rw [sub_smul, eq_sub_iff_add_eq]
            exact hk1
          refine (collinear3_iff_smul hbne).mpr ⟨(α - β * lam) / γ, ?_⟩
          have hceq : γ * ((α - β * lam) / γ) = α - β * lam := by field_simp
          apply smul_right_injective V3 (ne_of_gt hγ)
          show γ • (w - 0) = γ • (((α - β * lam) / γ) • (vv i - 0))
          rw [smul_smul, hceq, hk2]
        have hwvne : w ≠ vv i := fun he =>
          hncbw (by rw [he]; exact collinear3_pair_right rfl)
        have htin2 : t ∈ affGt ({(0:V3), vv i} : Set V3) {w} :=
          (affGt_pair_iff (v0 := (0:V3)) (v1 := vv i) (x := w) (y := t)
            (Ne.symm hbne) hw0 hwvne).mpr ⟨γ, hγ, β * lam, htin⟩
        by_cases hwt : azim (0:V3) (vv i) (vv (i + 1)) w
            = azim (0:V3) (vv i) (vv (i + 1)) (vv (i + s.k - 1))
        · refine absurd hwt (fun hc => ?_)
          exact axisBoundKill_p35 (b := vv i) (c := vv (i + 1))
            (d := vv (i + s.k - 1)) (u := u) (w := w)
            (azim (0:V3) (vv (i + s.k - 1)) (vv i) (vv (i + s.k - 1 + s.k - 1)))
            hbne (hvne (i + s.k - 1)) hncbc hncdb hc hncbw hxcol hC1f hC2f hC3f hC4f
            hfaru hfarθ
        · have hφt : azim (0:V3) (vv i) (vv (i + 1)) t
              = azim (0:V3) (vv i) (vv (i + 1)) w :=
            ((azim_eq_azim_iff hncbc hncbw hncbt).mpr htin2).symm
          refine ⟨hncbt, ?_, ?_⟩
          · rw [hφt]; exact hφwpos
          · rw [hφt]; exact lt_of_le_of_ne hwθ hwt
      · -- u in the dart plane, off-axis: cone transfer then one sandwich step
        have hncbu : ¬ Collinear3 0 (vv i) u := hxcol
        have huw0 : azim 0 (vv i) u w = azim (0:V3) (vv i) (vv (i + 1)) w := by
          have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
            (w1 := u) (w2 := w) hbne hncbc hncbu hncbw
            (by rw [hφu0]; exact azim_nonneg 0 (vv i) (vv (i + 1)) w)
          rw [hφu0] at h
          linarith
        have hwlt : azim 0 (vv i) u w < Real.pi := by
          by_contra hge
          have hπ : azim (0:V3) (vv i) (vv (i + 1)) w = Real.pi := by
            have := hwθ
            linarith
          exact (hPM i).2.2.1 ⟨hφu0, hπ⟩
        obtain ⟨hncbt, hut0, hutw⟩ := coneMem_p35 (v0 := (0:V3)) (ax := vv i) (u := u)
          (w := w) (t := t) hncbu hncbw huw (by rw [huw0]; linarith) hwlt β γ hβ hγ htr
        have hφteq : azim (0:V3) (vv i) (vv (i + 1)) t = azim 0 (vv i) u t := by
          have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
            (w1 := u) (w2 := t) hbne hncbc hncbu hncbt
            (by rw [hφu0]; exact azim_nonneg 0 (vv i) (vv (i + 1)) t)
          rw [hφu0] at h
          linarith
        refine ⟨hncbt, ?_, ?_⟩
        · rw [hφteq]; exact hut0
        · rw [hφteq]; linarith [hutw, huw0]
    · -- 0 < φu ≤ φw: cone transfer (L5) + strict sandwich (L6)
      have hφup : 0 < azim (0:V3) (vv i) (vv (i + 1)) u :=
        lt_of_le_of_ne huθ0 (Ne.symm hφu0)
      have hncbu : ¬ Collinear3 0 (vv i) u := fun hc => hφu0 (azimAxis_p35 hc)
      have hφwp : 0 < azim (0:V3) (vv i) (vv (i + 1)) w := by linarith
      have hncbw : ¬ Collinear3 0 (vv i) w := fun hc =>
        ne_of_gt hφwp (azimAxis_p35 hc)
      have huw0 : azim 0 (vv i) u w
          = azim (0:V3) (vv i) (vv (i + 1)) w - azim (0:V3) (vv i) (vv (i + 1)) u := by
        have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
          (w1 := u) (w2 := w) hbne hncbc hncbu hncbw (le_of_lt hlt)
        linarith
      have hgapπ : azim 0 (vv i) u w < Real.pi := by linarith [huw0, hwθ, hφup]
      obtain ⟨hncbt, hut0, hutw⟩ := coneMem_p35 (v0 := (0:V3)) (ax := vv i) (u := u)
        (w := w) (t := t) hncbu hncbw huw (by rw [huw0]; linarith) hgapπ β γ hβ hγ htr
      obtain ⟨hφtp, hφtlt⟩ := azimSandwich_p35 (v0 := (0:V3)) (ax := vv i) (b := vv (i + 1))
        (p := u) (q := w) (r := t) (Ne.symm hbne) hncbc hncbu hncbw hncbt hφup
        (le_of_lt hlt) (hwθ.trans hspanπ) hut0 hutw
      refine ⟨hncbt, hφtp, ?_⟩
      linarith [hφtlt, hwθ]
  · -- equal azimuths: the whole cone collapses onto one interior ray
    have hφ0 : azim (0:V3) (vv i) (vv (i + 1)) u ≠ 0 := fun he0 =>
      (hPM i).1 ⟨he0, heq.symm.trans he0⟩
    have hφθ : azim (0:V3) (vv i) (vv (i + 1)) u
        ≠ azim (0:V3) (vv i) (vv (i + 1)) (vv (i + s.k - 1)) := fun he0 =>
      (hPM i).2.1 ⟨he0, heq.symm.trans he0⟩
    have hncbu : ¬ Collinear3 0 (vv i) u := fun hc => absurd (azimAxis_p35 hc) hφ0
    have hncbw : ¬ Collinear3 0 (vv i) w := fun hc =>
      absurd (heq.trans (azimAxis_p35 hc)) hφ0
    have hub : azim 0 (vv i) u w = 0 := by
      have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
        (w1 := u) (w2 := w) hbne hncbc hncbu hncbw (le_of_eq heq)
      linarith [h, heq]
    have hubne : u ≠ vv i := fun he2 =>
      hφ0 (by rw [he2]; exact azimAxis_p35 (collinear3_pair_right rfl))
    have hwray : w ∈ affGt ({(0:V3), vv i} : Set V3) {u} :=
      (azim_eq_zero_iff_alt hncbu hncbw).mp hub
    obtain ⟨c0, hc0, h1c, hc1⟩ := (affGt_pair_iff (v0 := (0:V3)) (v1 := vv i) (x := u)
      (y := w) (Ne.symm hbne) hu0 hubne).mp hwray
    have htray : t - 0 = (β + γ * c0) • (u - 0) + (γ * h1c) • (vv i - 0) := by
      rw [htr, hc1]; module
    have htin : t ∈ affGt ({(0:V3), vv i} : Set V3) {u} :=
      (affGt_pair_iff (v0 := (0:V3)) (v1 := vv i) (x := u) (y := t)
        (Ne.symm hbne) hu0 hubne).mpr ⟨β + γ * c0,
        by have hgc : 0 < γ * c0 := mul_pos hγ hc0; linarith, γ * h1c, htray⟩
    have hncbt : ¬ Collinear3 0 (vv i) t := by
      intro hc
      obtain ⟨α, hα⟩ := (collinear3_iff_smul hbne).mp hc
      apply hncbu
      have hk1 : (β + γ * c0) • (u - 0) + (γ * h1c) • (vv i - 0) = α • (vv i - 0) := by
        rw [← htray, hα]
      have hk2 : (β + γ * c0) • (u - 0) = (α - γ * h1c) • (vv i - 0) := by
        rw [sub_smul, eq_sub_iff_add_eq]
        exact hk1
      refine (collinear3_iff_smul hbne).mpr ⟨(α - γ * h1c) / (β + γ * c0), ?_⟩
      have hceq : (β + γ * c0) * ((α - γ * h1c) / (β + γ * c0)) = α - γ * h1c := by
        field_simp
      have hgc0 : 0 < γ * c0 := mul_pos hγ hc0
      have hpos : β + γ * c0 ≠ 0 := ne_of_gt (by linarith)
      apply smul_right_injective V3 hpos
      show (β + γ * c0) • (u - 0)
          = (β + γ * c0) • (((α - γ * h1c) / (β + γ * c0)) • (vv i - 0))
      rw [smul_smul, hceq, hk2]
    have hφt : azim (0:V3) (vv i) (vv (i + 1)) u = azim (0:V3) (vv i) (vv (i + 1)) t :=
      (azim_eq_azim_iff hncbc hncbu hncbt).mpr htin
    refine ⟨hncbt, ?_, ?_⟩
    · rw [← hφt]; exact lt_of_le_of_ne (azim_nonneg 0 (vv i) (vv (i + 1)) u) (Ne.symm hφ0)
    · rw [← hφt]; exact lt_of_le_of_ne huθ hφθ
  · -- w strictly before u: mirror of the first case
    by_cases hφw0 : azim (0:V3) (vv i) (vv (i + 1)) w = 0
    · -- φw = 0: on-axis and in-plane sub-branches
      have hφupos : 0 < azim (0:V3) (vv i) (vv (i + 1)) u := by linarith
      have hncbu : ¬ Collinear3 0 (vv i) u := fun hc =>
        ne_of_gt hφupos (azimAxis_p35 hc)
      by_cases hxwcol : Collinear3 0 (vv i) w
      · -- w on the dart axis: same-ray transfer, with the θ-boundary kill
        obtain ⟨lam, hlam⟩ := (collinear3_iff_smul hbne).mp hxwcol
        have htin : t - 0 = β • (u - 0) + (γ * lam) • (vv i - 0) := by
          rw [htr, hlam]; module
        have hncbt : ¬ Collinear3 0 (vv i) t := by
          intro hc
          obtain ⟨α, hα⟩ := (collinear3_iff_smul hbne).mp hc
          apply hncbu
          have hk1 : β • (u - 0) + (γ * lam) • (vv i - 0) = α • (vv i - 0) := by
            rw [← htin, hα]
          have hk2 : β • (u - 0) = (α - γ * lam) • (vv i - 0) := by
            rw [sub_smul, eq_sub_iff_add_eq]
            exact hk1
          refine (collinear3_iff_smul hbne).mpr ⟨(α - γ * lam) / β, ?_⟩
          have hceq : β * ((α - γ * lam) / β) = α - γ * lam := by field_simp
          apply smul_right_injective V3 (ne_of_gt hβ)
          show β • (u - 0) = β • (((α - γ * lam) / β) • (vv i - 0))
          rw [smul_smul, hceq, hk2]
        have huune : u ≠ vv i := fun he =>
          hncbu (by rw [he]; exact collinear3_pair_right rfl)
        have htin2 : t ∈ affGt ({(0:V3), vv i} : Set V3) {u} :=
          (affGt_pair_iff (v0 := (0:V3)) (v1 := vv i) (x := u) (y := t)
            (Ne.symm hbne) hu0 huune).mpr ⟨β, hβ, γ * lam, htin⟩
        by_cases hut : azim (0:V3) (vv i) (vv (i + 1)) u
            = azim (0:V3) (vv i) (vv (i + 1)) (vv (i + s.k - 1))
        · refine absurd hut (fun hc => ?_)
          exact axisBoundKill_p35 (b := vv i) (c := vv (i + 1))
            (d := vv (i + s.k - 1)) (u := w) (w := u)
            (azim (0:V3) (vv (i + s.k - 1)) (vv i) (vv (i + s.k - 1 + s.k - 1)))
            hbne (hvne (i + s.k - 1)) hncbc hncdb hc hncbu hxwcol
            (fun hc => hC1f ⟨hc.2, hc.1⟩) (fun hc => hC2f ⟨hc.2, hc.1⟩)
            (fun hc => hC4f ⟨hc.2, hc.1⟩) (fun hc => hC3f ⟨hc.2, hc.1⟩) hfarw hfarθ
        · have hφt : azim (0:V3) (vv i) (vv (i + 1)) t
              = azim (0:V3) (vv i) (vv (i + 1)) u :=
            ((azim_eq_azim_iff hncbc hncbu hncbt).mpr htin2).symm
          refine ⟨hncbt, ?_, ?_⟩
          · rw [hφt]; exact hφupos
          · rw [hφt]; exact lt_of_le_of_ne huθ hut
      · -- w in the dart plane, off-axis: cone transfer then one sandwich step
        have hncbw : ¬ Collinear3 0 (vv i) w := hxwcol
        have hwu0 : azim 0 (vv i) w u
            = azim (0:V3) (vv i) (vv (i + 1)) u - azim (0:V3) (vv i) (vv (i + 1)) w := by
          have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
            (w1 := w) (w2 := u) hbne hncbc hncbw hncbu (le_of_lt hgt)
          linarith
        have hwult : azim 0 (vv i) w u < Real.pi := by
          by_contra hge
          have hπ : azim (0:V3) (vv i) (vv (i + 1)) u = Real.pi := by
            have := huθ
            linarith
          have hz : azim (0:V3) (vv i) (vv (i + 1)) w = 0 := hφw0
          exact (hPM i).2.2.2 ⟨hπ, hz⟩
        have htw : t - 0 = γ • (w - 0) + β • (u - 0) := by rw [htr]; module
        obtain ⟨hncbt, hwt0, hwtu⟩ := coneMem_p35 (v0 := (0:V3)) (ax := vv i) (u := w)
          (w := u) (t := t) hncbw hncbu (Ne.symm huw)
          (by rw [hwu0]; linarith) hwult γ β hγ hβ htw
        have hφteq : azim (0:V3) (vv i) (vv (i + 1)) t = azim 0 (vv i) w t := by
          have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
            (w1 := w) (w2 := t) hbne hncbc hncbw hncbt
            (by rw [hφw0]; exact azim_nonneg 0 (vv i) (vv (i + 1)) t)
          rw [hφw0] at h
          linarith
        refine ⟨hncbt, ?_, ?_⟩
        · rw [hφteq]; exact hwt0
        · rw [hφteq]; linarith [hwtu, hwu0]
    · -- 0 < φw ≤ φu: cone transfer (L5) + strict sandwich (L6), w/u swapped
      have hφwp : 0 < azim (0:V3) (vv i) (vv (i + 1)) w :=
        lt_of_le_of_ne hwθ0 (Ne.symm hφw0)
      have hncbu : ¬ Collinear3 0 (vv i) u := fun hc =>
        ne_of_gt (lt_of_le_of_lt hwθ0 hgt) (azimAxis_p35 hc)
      have hncbw : ¬ Collinear3 0 (vv i) w := fun hc => hφw0 (azimAxis_p35 hc)
      have hwu0 : azim 0 (vv i) w u
          = azim (0:V3) (vv i) (vv (i + 1)) u - azim (0:V3) (vv i) (vv (i + 1)) w := by
        have h := triAzimAdd_p35 (x := (0:V3)) (v := vv i) (u := vv (i + 1))
          (w1 := w) (w2 := u) hbne hncbc hncbw hncbu (le_of_lt hgt)
        linarith
      have hwult : azim 0 (vv i) w u < Real.pi := by
        by_contra hge
        have hπ : azim (0:V3) (vv i) (vv (i + 1)) u = Real.pi := by
          have := huθ
          linarith
        have hz : azim (0:V3) (vv i) (vv (i + 1)) w = 0 := by linarith
        exact (hPM i).2.2.2 ⟨hπ, hz⟩
      have htw : t - 0 = γ • (w - 0) + β • (u - 0) := by rw [htr]; module
      obtain ⟨hncbt, hwt0, hwtu⟩ := coneMem_p35 (v0 := (0:V3)) (ax := vv i) (u := w)
        (w := u) (t := t) hncbw hncbu (Ne.symm huw)
        (by rw [hwu0]; linarith) hwult γ β hγ hβ htw
      obtain ⟨hφtp, hφtlt⟩ := azimSandwich_p35 (v0 := (0:V3)) (ax := vv i) (b := vv (i + 1))
        (p := w) (q := u) (r := t) (Ne.symm hbne) hncbc hncbw hncbu hncbt hφwp
        (le_of_lt hgt) (huθ.trans hspanπ) hwt0 hwtu
      refine ⟨hncbt, hφtp, ?_⟩
      linarith [hφtlt, huθ]
  -- DISCHARGES (lkgrqui-tecoxbm3-w2): source QKNVMLB.hl 3838-4024 via
  -- TECOXBM.hl:1456 (TECOXBM1).  Reduction obtained this lane: per dart
  -- `i`, `wedgeCyclic_p35` renders the target as
  -- `wedge 0 (vv i) (vv (i+1)) (vv (i+k-1))`; L1 gives the consecutive
  -- non-collinearity of the sector rays; the membership data is the
  -- open triangle `t = β•u + γ•w` (`triMemAffGt_p35`, 0 < β, 0 < γ);
  -- L2+L5 close the generic dart when 0 < azim(b,c) < π; L6
  -- (`azimSandwich_p35`) transfers the cone placement `azim(u,t) ∈
  -- (0, azim(u,w))` (itself from L2+L5 at the diag rays, needing
  -- `azim 0 (vv i) u w < π`) to the sector rays.
  -- REMAINING ROOT (lkgrqui-sectortri-w2 update): the flat-dart half of
  -- L3 is CLOSED below — `dartSpanNeCyc_p35` (Fan.unique_azim0_point_fan
  -- via the fan conjunct that `BBsV39` itself carries, `fanOfBB_p35`;
  -- NO LA11 Section C dependency) gives
  -- `azim 0 (vv i) (vv (i+1)) (vv (i+k-1)) ≠ 0`, and `wedgeSectorMem_p35`
  -- (above) gives the span ≤ π.  What remains is exactly the named
  -- residual `sectorTriPlaneMiss_p35` (below): the four azimuth-corner
  -- exclusions of the diag pair (u, w) at every dart — the azimuth
  -- rendering of the dart-plane miss `¬(u ∈ aff {0, vv j, vv (j+1)} ∧
  -- w ∈ aff {…})` = the strictness core of HOL AFF_GT_INTER_AFF_SY
  -- (TECOXBM.hl:311) — plus its azimuth assembly into this statement
  -- (est. ≈200–300 ln): trichotomy on `azim 0 (vv i) (vv (i+1)) u` vs
  -- `… w`; the θ-corner (C2) is consumed at dart `i+k-1`; the
  -- same-azimuth branch goes through `affGt_pair_iff` +
  -- `azim_eq_zero_iff_alt` + `triAzimAdd_p35` in both orders
  -- (`azim_compl` idempotence at 0).  `_hdist` is load-bearing: with
  -- step02 it feeds NONPARALLEL_BALL_ANNULUS, killing antipodal diag
  -- pairs (`¬ Collinear3 0 u w`).

/-- step02 (HOL 3775-3838; the per-case `SUBGOAL &2 <= norm (u - w)`, same
shape at k = 4/5/6): the diagonal distance is at least 2 — the `is_scs`
a-lower-bound at the diagonal indices transported by `BBs` (`a i j ≤
dist (vv i) (vv j)`; the NOT_EQ_DIAG_p35 core). -/
theorem TECOXBMv2_step02_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w) (hBB : BBsV39 s vv) :
    (2 : ℝ) ≤ dist u w := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hp' : p % s.k < s.k := Nat.mod_lt _ hk0
  have hq' : q % s.k < s.k := Nat.mod_lt _ hk0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd2, -, -, -, -, -⟩ := hscs
  have h2 : (2 : ℝ) ≤ s.a (p % s.k) (q % s.k) :=
    hd2 (p % s.k) (q % s.k) ⟨hp', hq', fun e => hdiag.1 e⟩
  have h3 : s.a (p % s.k) (q % s.k) ≤ dist u w := by
    have hb := (hBB.2.2.1 (p % s.k) (q % s.k)).1
    rwa [hp, hq] at hb
  exact h2.trans h3

/-- step03 (HOL 3774-3812 / 3874-3880 / 3954-3960; the per-case
`{u,w} SUBSET V_SY v` window assembly, `v = vector[vv 1;..;vv k;vv 0]`): the
diagonal endpoints lie in the k-window fan vertex set
`V_SY_p4 (cycRow_p23 vv k)` — the LocalAuto23 `IS_SCS_IN_V_SY_{4,5,6}_p23`
route replaces the HOL `IN_IMAGE_VV` + `V_E_FF_IS_SCS_CASES` combination. -/
theorem TECOXBMv2_step03_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
    (hscs : isScsV39 s) (_hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hk : s.k = 4 ∨ s.k = 5 ∨ s.k = 6) :
    {u, w} ⊆ V_SY_p4 (cycRow_p23 vv s.k) := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have mem : ∀ j : ℕ, j < s.k → vv j ∈ V_SY_p4 (cycRow_p23 vv s.k) := by
    intro j hj
    rcases hk with hk | hk | hk
    · rw [hk] at hj ⊢; exact IS_SCS_IN_V_SY_4_p23 vv j hj
    · rw [hk] at hj ⊢; exact IS_SCS_IN_V_SY_5_p23 vv j hj
    · rw [hk] at hj ⊢; exact IS_SCS_IN_V_SY_6_p23 vv j hj
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · rw [← hp]; exact mem _ (Nat.mod_lt _ hk0)
  · rw [← hq]; exact mem _ (Nat.mod_lt _ hk0)

/-- step04 (HOL 3838-3900: the `:2+2` window; `Tecoxbm.TECOXBM` consumption
TECOXBM.hl:1726): every k = 4 fan dart wedge contains the diagonal cone.
FROZEN RESIDUAL, assumption-form: `hIN`/`hVEF` are exactly the conclusions
of LocalAuto23 `IN_IS_SCS_CASE_4_p23` / `V_E_FF_IS_SCS_CASES_4_p23` (both
`sorry` there), and the wedge step itself is HOL `Tecoxbm.TECOXBM`
(TECOXBM.hl:1726 = TECOXBM1 hl:1456 + TECOXBM2 hl:1682), whose only Lean
ports are `TECOXBM1_p11`/`TECOXBM2_p11` (LocalAuto11:1515/1529) — both
  LocalAuto1 + LocalAuto2 clash on a duplicate `atn2PA18` via
  PackingAuto18/PackingAuto20, resolved by the atn2-merge wave 3
  single-sourcing into `SphereKit` (la35-access-recon-w1 ruling,
TECOXBMv2_p35 (template in its DISCHARGES note). -/
theorem TECOXBMv2_step04_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hk : s.k = 4) (hdiag : scsDiag s.k p q)
    (hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hIN : flattenRow_p23 vv 4 ∈
      {l : FinVec 4 3 | (∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus) ∧
        CONDITION1_SY_p4
          (fun i j => s.a (((i : ℕ) + 1) % 4) (((j : ℕ) + 1) % 4))
          (fun i j => s.b (((i : ℕ) + 1) % 4) (((j : ℕ) + 1) % 4))
          (cycRow_p23 vv 4) ∧
        CONDITION2_SY_p4 (cycRow_p23 vv 4)})
    (hVEF : V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
      E_SY_p4 (cycRow_p23 vv 4) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
      F_SY_p4 (cycRow_p23 vv 4) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ) :
    ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E := by
  exact sectorTriCore_p35 s p q u w E FF vv hscs hdiag hdist hp hq hBB hE hFF
  -- DISCHARGES (lkgrqui-tecoxbm3-w2): body closed by the k-generic named
  -- residual `sectorTriCore_p35` (kit above); hIN/hVEF stay hypothesis-form
  -- (LA23 feeders, S7 后收敛).

/-- step05 (HOL 3874-3960 / 3954-4024: the `:2+3` resp. `:3+3` windows;
`Tecoxbm.TECOXBM` consumption): the k = 5 / k = 6 twin of step04.
FROZEN RESIDUAL, assumption-form — same blockers as step04, with the
LocalAuto23 feeders taken per branch (`IN_IS_SCS_CASE_{5,6}_p23`,
`V_E_FF_IS_SCS_CASES_{5,6}_p23`, all `sorry`). -/
theorem TECOXBMv2_step05_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hk : s.k = 5 ∨ s.k = 6) (hdiag : scsDiag s.k p q)
    (hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hIN : (s.k = 5 → flattenRow_p23 vv 5 ∈
          {l : FinVec 5 3 | (∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus) ∧
            CONDITION1_SY_p4
              (fun i j => s.a (((i : ℕ) + 1) % 5) (((j : ℕ) + 1) % 5))
              (fun i j => s.b (((i : ℕ) + 1) % 5) (((j : ℕ) + 1) % 5))
              (cycRow_p23 vv 5) ∧
            CONDITION2_SY_p4 (cycRow_p23 vv 5)}) ∧
      (s.k = 6 → flattenRow_p23 vv 6 ∈
          {l : FinVec 6 3 | (∀ i : Fin 6, cycRow_p23 vv 6 i ∈ ballAnnulus) ∧
            CONDITION1_SY_p4
              (fun i j => s.a (((i : ℕ) + 1) % 6) (((j : ℕ) + 1) % 6))
              (fun i j => s.b (((i : ℕ) + 1) % 6) (((j : ℕ) + 1) % 6))
              (cycRow_p23 vv 6) ∧
            CONDITION2_SY_p4 (cycRow_p23 vv 6)}))
    (hVEF : (s.k = 5 → V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 5) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
          F_SY_p4 (cycRow_p23 vv 5) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ) ∧
      (s.k = 6 → V_SY_p4 (cycRow_p23 vv 6) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 6) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
          F_SY_p4 (cycRow_p23 vv 6) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ)) :
    ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E := by
  exact sectorTriCore_p35 s p q u w E FF vv hscs hdiag hdist hp hq hBB hE hFF
  -- DISCHARGES (lkgrqui-tecoxbm3-w2): same reduction as step04 — body
  -- closed by `sectorTriCore_p35`; hIN/hVEF stay hypothesis-form.

/-- step06 (HOL 4024 assembly: the three-case fold-back): the total
TECOXBMv2 conclusion from step01 and the per-case wedge statements.
Closed — so once step04/step05 close, `TECOXBMv2_p35` is the feeder
derivation + this lemma (template in its DISCHARGES note). -/
theorem TECOXBMv2_step06_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (vv : ℕ → V3) (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q)
    (h4 : s.k = 4 → ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E)
    (h56 : s.k = 5 ∨ s.k = 6 →
      ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E) :
    ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E := by
  rcases TECOXBMv2_step01_p35 s p q hscs hdiag with h | h | h
  · exact h4 h
  · exact h56 (Or.inl h)
  · exact h56 (Or.inr h)

/-! ### TECOXBMv2 wedge kit (lkgrqui-tecoxbm2-w2; TECOXBM.hl 1682/1456)

The `Tecoxbm.TECOXBM` consumption of step04/05 splits into the
non-collinearity half (TECOXBM2, TECOXBM.hl:1682) and the wedge-coverage
half (TECOXBM1, TECOXBM.hl:1456).  This kit closes the first half genuinely
(the HOL proof of TECOXBM2 is `MATCH_MP_TAC NONPARALLEL_BALL_ANNULUS`, and
the LocalAuto4 twin is proved) and concretizes the second half to the cyclic
two-point neighbour rendering, reducing step04/05 to the sector-triangle
core stated in their DISCHARGES notes. -/

/-- TECOXBM.hl:1682 `TECOXBM2`, conclusion core (annulus packaging): two
diagonal endpoints in the ball annulus at distance in `[2, cstab]` are
non-collinear with the origin.  The B_SY1/vecmats packaging transport is:
rows of a `B_SY1` table lie in `ballAnnulus` (first `B_SY1_p4` conjunct;
for the step04/05 consumption, `hBB.1`), `2 ≤ norm (u-w)` is step02 and
`norm (u-w) ≤ cstab` the `hdist` hypothesis. -/
theorem TECOXBM2_p35 (u w : V3) (hu : u ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (h2 : (2:ℝ) ≤ ‖u - w‖) (hc : ‖u - w‖ ≤ cstab) : ¬ Collinear3 0 u w :=
  NONPARALLEL_BALL_ANNULUS hu hw h2 hc


/-- HOL `TECOXBMv2` (QKNVMLB.hl:3730): the diag wedge contains every fan
face wedge. -/
theorem TECOXBMv2_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (V : Set V3)
    (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (_hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hBB : BBsV39 s vv) :
    ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E := by
  exact sectorTriCore_p35 s p q u w E FF vv hscs hdiag _hdist hp hq hBB hE hFF
  -- DISCHARGES (lkgrqui-tecoxbm-w2 2026-10-28; updated lkgrqui-tecoxbm2-w2;
  -- closed modulo the named residual by lkgrqui-tecoxbm3-w2): the body is
  -- the k-generic `sectorTriCore_p35` DIRECTLY (same conclusion, hV
  -- unused) — the step04/05/step06 route is recorded above but NOT taken:
  -- it would need the LA23 feeders (IN_IS_SCS_CASE_4_p23 etc., all sorry)
  -- for step04/05's hIN/hVEF, which the k-generic residual bypasses.
  -- Root set = {sectorTriCore_p35} exactly (probe-verified).
  -- source 3730-4024.  Steps 01/02/03/06 closed above (standard three); the
  -- residual debt is exactly `TECOXBMv2_step04_p35` + `TECOXBMv2_step05_p35`
  -- (per-case wedge coverage).  tecoxbm2 status: the TECOXBM2
  -- (non-collinearity) half of the giant is closed in-file
  -- (`TECOXBM2_p35`); the wedge half is reduced to the sector-triangle core
  -- documented at step04's DISCHARGES (HOL route = AFF_GT_INTER_AFF_SY +
  -- Planarity kit, no LA35-world Lean twin).  Closing template once those
  -- two close:
  --   refine TECOXBMv2_step06_p35 s p q u w E FF hscs hdiag ?_ ?_
  --   · intro _; exact TECOXBMv2_step04_p35 s p q u w E FF vv hscs rfl
  --       hdiag hdist hp hq hBB hE hFF (feeder fills)
  --   · intro h56; exact TECOXBMv2_step05_p35 s p q u w E FF vv hscs h56
  --       hdiag hdist hp hq hBB hE hFF (feeder fills)

end Kepler.Text
