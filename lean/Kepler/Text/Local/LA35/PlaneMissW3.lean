/-
Kepler.Text.Local.LA35.PlaneMissW3 — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.PlaneMissOrtho

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## planemiss12 W3b rungs (pm12-w3b, 2026-10-28)

**The `hR3axis` slot closure** (the R3 degeneracy branch of the
`k = 6, d = 3` assembly): a ring projection lying ON the dart axis kills the
configuration outright, so the W1 tree's `hR3axis` slot
(`y1' ≠ 0 ∧ y2' ≠ 0 ∧ z1' ≠ 0 ∧ z2' ≠ 0`) is discharged.  Structure:

* `pm12w3bOrthoParallel_p35` (T1): three axis-orthogonal vectors with a
  vanishing determinant force a linear dependence `x = c • a` — proved by
  applying T0 (`pm12OrthoTriple_p35`) to the vector `a × x` itself.
* `pm12w3bDartRead_p35` + the `ReadAxisPt` / `ReadAxisDot` /
  `ReadHighAxisL` micro-bridges: the master dart-read expansion
  `(p' + a•ax, q' + b•ax) ⬝ (x' + c•ax) = c·(p'×q')⬝ax − b·(p'×x')⬝ax
  + a·(q'×x')⬝ax` (T0 kills the in-plane term; `pmDetCyc_p35` rotates the
  rest).
* `pm12w3bPin_p35` (T2, the double-dart sandwich): a dart pair sharing the
  middle ring point `b` with both outer points lifted, read at an in-plane
  ring point `r`, pins `(b×r)⬝ax = 0`.
* The placement helpers (`pm12w3bSameRayLt_p35`, `pm12w3bAzim0Smul_p35`,
  `pm12w3bColinKill_p35`, `pm12w3bCollPi_p35`, `pm12w3bSideLe_p35`,
  `pm12w3bSideGeOrColin_p35`, `pm12w3bComplNe_p35`, `pm12w3bChainGe_p35`,
  `pm12w3bChainLe_p35`), the numeric budget `pm12w3bBudget_p35`
  (`arccos(-10601/80000) < 3·arccos(2719/3969)`: the `97.63°` far window is
  below the `3 × 46.74°` three-step floor) and its consumer
  `pm12w3bThreeStepKill_p35`.
* `pm12w3bAxis1Kill_p35` (axis point at the first arc vertex) and
  `pm12w3bAxis2Kill_p35` (axis point at the second arc vertex): the two
  normal forms.  The four degenerate cases of the W2a tree reduce to these
  two by the σ-rename `(u, w, y1, y2, z1, z2) ↦ (w, u, z1, z2, y1, y2)`
  (ring-position shift by 3; every dart maps to a dart, so the dart
  half-space data is preserved).
* `pm12w3bR3axis_p35` — the slot-shaped capstone: conclusion VERBATIM, with
  the four projection orthogonality facts + the minimal `k = 6, d = 3`
  configuration face (annulus bands, chord windows, lifts/heights, and the
  dart half-space readings at ring points).

All pieces are new lemmas with zero `sorry`; the W1/W2a/W2b kits and the
residual root `pmPlaneCrowding_p35` are untouched. -/

/-- (pm12-w3b) **Coe reflection**: equality of the `Fin 3 → ℝ` renderings of
two `V3` points forces equality of the points. -/
theorem pm12w3bCoeInj_p35 {x y : V3}
    (h : ((x : V3) : Fin 3 → ℝ) = ((y : V3) : Fin 3 → ℝ)) : x = y := by
  have h2 := congrArg (WithLp.toLp 2) h
  rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h2
  exact h2

/-- (pm12-w3b) **Coe nonzeroness**: a nonzero `V3` point renders nonzero. -/
theorem pm12w3bNe0Coe_p35 {x : V3} (hx0 : x ≠ (0:V3)) :
    ((x : V3) : Fin 3 → ℝ) ≠ 0 := by
  intro hh
  exact hx0 (pm12w3bCoeInj_p35 (by rw [hh]; rfl))

/-- (pm12-w3b) Scalar sign extraction from a positive scalar product. -/
private theorem pm12w3bMulGe_p35 {t Y : ℝ} (ht : (0:ℝ) < t) (h : (0:ℝ) ≤ t * Y) :
    (0:ℝ) ≤ Y := by
  by_contra hcon
  push_neg at hcon
  have h2 : t * Y < 0 := mul_neg_of_pos_of_neg ht hcon
  linarith

/-- (pm12-w3b) Scalar sign extraction from a negative scalar product. -/
private theorem pm12w3bMulLe_p35 {t Y : ℝ} (ht : (0:ℝ) < t) (h : (0:ℝ) ≤ -t * Y) :
    Y ≤ 0 := by
  have h2 : (0:ℝ) ≤ t * (-Y) := by rw [← neg_mul_comm]; exact h
  have h3 : (0:ℝ) ≤ -Y := pm12w3bMulGe_p35 ht h2
  linarith

/-- (pm12-w3b, T1) **Orthogonal parallel extraction**: two axis-orthogonal
vectors whose determinant with the axis vanishes are linearly dependent.
Proof: T0 applied to the vector `a × x` itself (axis-orthogonal whenever
`a, x` are) turns the determinant into `‖a × x‖² = 0`, and the coordinate
ratios then give the scalar. -/
theorem pm12w3bOrthoParallel_p35 {ax a x : Fin 3 → ℝ}
    (hax0 : ax ≠ 0) (haP : a ⬝ᵥ ax = 0) (hxP : x ⬝ᵥ ax = 0)
    (hR : ax ⬝ᵥ crossProduct a x = 0) (ha0 : a ≠ 0) :
    ∃ c : ℝ, x = c • a := by
  have hdet : crossProduct a x ⬝ᵥ ax = 0 := by
    rw [dotProduct_comm]
    exact hR
  have hself := pm12OrthoTriple_p35 (ax := ax) hax0 hdet haP hxP
  have hsq : (crossProduct a x) 0 * (crossProduct a x) 0
      + (crossProduct a x) 1 * (crossProduct a x) 1
      + (crossProduct a x) 2 * (crossProduct a x) 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hself
  have hz0 : (crossProduct a x) 0 = 0 := by
    have h1 : (crossProduct a x) 0 * (crossProduct a x) 0 = 0 := by
      nlinarith [sq_nonneg (crossProduct a x 1), sq_nonneg (crossProduct a x 2)]
    exact mul_self_eq_zero.mp h1
  have hz1 : (crossProduct a x) 1 = 0 := by
    have h1 : (crossProduct a x) 1 * (crossProduct a x) 1 = 0 := by
      nlinarith [sq_nonneg (crossProduct a x 0), sq_nonneg (crossProduct a x 2)]
    exact mul_self_eq_zero.mp h1
  have hz2 : (crossProduct a x) 2 = 0 := by
    have h1 : (crossProduct a x) 2 * (crossProduct a x) 2 = 0 := by
      nlinarith [sq_nonneg (crossProduct a x 0), sq_nonneg (crossProduct a x 1)]
    exact mul_self_eq_zero.mp h1
  have hn : crossProduct a x = 0 := by
    funext i
    fin_cases i <;> simp [hz0, hz1, hz2]
  rw [cross_apply] at hn
  have e0 : a 1 * x 2 - a 2 * x 1 = 0 := by
    have h2 := congrFun hn 0
    simpa using h2
  have e1 : a 2 * x 0 - a 0 * x 2 = 0 := by
    have h2 := congrFun hn 1
    simpa using h2
  have e2 : a 0 * x 1 - a 1 * x 0 = 0 := by
    have h2 := congrFun hn 2
    simpa using h2
  by_cases hk0 : a 0 = 0
  · by_cases hk1 : a 1 = 0
    · -- a0 = a1 = 0: the third coordinate carries the ratio
      have hk2n : a 2 ≠ 0 := by
        intro hc
        exact ha0 (by funext i; fin_cases i <;> simp [hc, hk0, hk1])
      have hx1 : x 1 = 0 := by
        have h20 : a 2 * x 1 = a 1 * x 2 := by linarith
        rw [hk1, zero_mul] at h20
        exact (mul_eq_zero.mp h20).resolve_left hk2n
      have hx0 : x 0 = 0 := by
        have h21 : a 2 * x 0 = a 0 * x 2 := by linarith
        rw [hk0, zero_mul] at h21
        exact (mul_eq_zero.mp h21).resolve_left hk2n
      refine ⟨x 2 / a 2, ?_⟩
      funext i
      fin_cases i
      · simp [hk0, hk1, hx0, hx1]
      · simp [hk0, hk1, hx0, hx1]
      · show x 2 = x 2 / a 2 * a 2
        exact (div_mul_cancel₀ _ hk2n).symm
    · -- a0 = 0, a1 ≠ 0: the second coordinate carries the ratio
      have hk1n : a 1 ≠ 0 := hk1
      have hx0 : x 0 = 0 := by
        have h10 : a 1 * x 0 = a 0 * x 1 := by linarith
        rw [hk0, zero_mul] at h10
        exact (mul_eq_zero.mp h10).resolve_left hk1n
      have eq0 : a 1 * x 2 = a 2 * x 1 := by linarith
      refine ⟨x 1 / a 1, ?_⟩
      funext i
      fin_cases i
      · simp [hk0, hx0]
      · show x 1 = x 1 / a 1 * a 1
        exact (div_mul_cancel₀ _ hk1n).symm
      · show x 2 = x 1 / a 1 * a 2
        rw [mul_comm (x 1 / a 1) (a 2), ← mul_div_assoc (a 2) (x 1) (a 1),
          ← eq0, mul_comm (a 1) (x 2), mul_div_assoc (x 2) (a 1) (a 1),
          div_self hk1n, mul_one]
  · -- a0 ≠ 0: the first coordinate carries the ratio
    have ha0n : a 0 ≠ 0 := hk0
    have eq2 : a 0 * x 1 = a 1 * x 0 := by linarith
    have eq1 : a 2 * x 0 = a 0 * x 2 := by linarith
    refine ⟨x 0 / a 0, ?_⟩
    funext i
    fin_cases i
    · show x 0 = x 0 / a 0 * a 0
      exact (div_mul_cancel₀ _ ha0n).symm
    · show x 1 = x 0 / a 0 * a 1
      rw [mul_comm (x 0 / a 0) (a 1), ← mul_div_assoc (a 1) (x 0) (a 0),
        ← eq2, mul_comm (a 0) (x 1), mul_div_assoc (x 1) (a 0) (a 0),
        div_self ha0n, mul_one]
    · show x 2 = x 0 / a 0 * a 2
      rw [mul_comm (x 0 / a 0) (a 2), ← mul_div_assoc (a 2) (x 0) (a 0),
        eq1, mul_comm (a 0) (x 2), mul_div_assoc (x 2) (a 0) (a 0),
        div_self ha0n, mul_one]

/-- (pm12-w3b) **Master dart-read expansion**: a dart
`(p' + a•ax, q' + b•ax)` read at `x' + c•ax` with `p', q', x'` axis-
orthogonal gives the signed plane-cross combination
`c·(p'×q')⬝ax − b·(p'×x')⬝ax + a·(q'×x')⬝ax`. -/
private theorem pm12w3bDartRead_p35 {ax p q x : Fin 3 → ℝ} {a b c : ℝ}
    (hax0 : ax ≠ 0) (hp : p ⬝ᵥ ax = 0) (hq : q ⬝ᵥ ax = 0) (hx : x ⬝ᵥ ax = 0) :
    (crossProduct (p + a • ax) (q + b • ax)) ⬝ᵥ (x + c • ax)
      = c * ((crossProduct p q) ⬝ᵥ ax) - b * ((crossProduct p x) ⬝ᵥ ax)
        + a * ((crossProduct q x) ⬝ᵥ ax) := by
  have h0 : (crossProduct p q) ⬝ᵥ x = 0 := by
    rw [dotProduct_comm]
    exact pm12OrthoTriple_p35 hax0 hx hp hq
  have hax1 : (crossProduct p ax) ⬝ᵥ x = -((crossProduct p x) ⬝ᵥ ax) := by
    rw [pmDetCyc_p35 p ax x, (cross_anticomm x ax).symm, pmDotNegL_p35,
      pmDetCyc_p35 x ax p, pmDetCyc_p35 ax p x]
  have hax2 : (crossProduct ax q) ⬝ᵥ x = (crossProduct q x) ⬝ᵥ ax :=
    pmDetCyc_p35 ax q x
  have hz1 : ax ⬝ᵥ (crossProduct ax q) = 0 := dot_self_cross ax q
  have hz2 : ax ⬝ᵥ (crossProduct p ax) = 0 := dot_cross_self p ax
  rw [pmCrossAddR_p35 (p + a • ax) q (b • ax), pmCrossAddL_p35 p (a • ax) q,
    pmCrossSmulL_p35 a ax q, pmCrossSmulR_p35 b (p + a • ax) ax,
    pmCrossAddL_p35 p (a • ax) ax, pmCrossSmulL_p35 a ax ax, cross_self,
    smul_zero, add_zero]
  simp only [pmDotAddL_p35, pmDotAddR_p35, pmDotSmulL_p35, pmDotSmulR_p35,
    h0, hax2, hax1, dotProduct_comm ax (crossProduct p q),
    dotProduct_comm (crossProduct ax q) ax, hz1,
    dotProduct_comm (crossProduct p ax) ax, hz2]
  ring

/-- (pm12-w3b) Dart with an axis-orthogonal head and a lifted tail, read at
an axis-orthogonal point. -/
theorem pm12w3bReadHighR_p35 {ax p q x : Fin 3 → ℝ} {t : ℝ}
    (hax0 : ax ≠ 0) (hp : p ⬝ᵥ ax = 0) (hq : q ⬝ᵥ ax = 0) (hx : x ⬝ᵥ ax = 0) :
    (crossProduct p (q + t • ax)) ⬝ᵥ x = -t * ((crossProduct p x) ⬝ᵥ ax) := by
  have h := pm12w3bDartRead_p35 (a := 0) (b := t) (c := 0) hax0 hp hq hx
  simp only [zero_smul, zero_add, mul_zero, add_zero] at h
  linarith

/-- (pm12-w3b) Dart with a lifted head and an axis-orthogonal tail, read at
an axis-orthogonal point. -/
theorem pm12w3bReadHighL_p35 {ax p q x : Fin 3 → ℝ} {t : ℝ}
    (hax0 : ax ≠ 0) (hp : p ⬝ᵥ ax = 0) (hq : q ⬝ᵥ ax = 0) (hx : x ⬝ᵥ ax = 0) :
    (crossProduct (p + t • ax) q) ⬝ᵥ x = t * ((crossProduct q x) ⬝ᵥ ax) := by
  have h := pm12w3bDartRead_p35 (a := t) (b := 0) (c := 0) hax0 hp hq hx
  simp only [zero_smul, zero_add, mul_zero, add_zero] at h
  linarith

/-- (pm12-w3b) An axis-point tail. -/
private theorem pm12w3bReadAxisPt_p35 {ax p x : Fin 3 → ℝ} {c : ℝ} :
    (crossProduct p (c • ax)) ⬝ᵥ x = -c * ((crossProduct p x) ⬝ᵥ ax) := by
  rw [pmCrossSmulR_p35 c p ax, pmDotSmulL_p35 c (crossProduct p ax) x,
    pmDetCyc_p35 p ax x, (cross_anticomm x ax).symm, pmDotNegL_p35,
    pmDetCyc_p35 x ax p, pmDetCyc_p35 ax p x]
  ring

/-- (pm12-w3b) Any dart read at an axis point. -/
private theorem pm12w3bReadAxisDot_p35 {ax p q : Fin 3 → ℝ} {c : ℝ} :
    (crossProduct p q) ⬝ᵥ (c • ax) = c * ((crossProduct p q) ⬝ᵥ ax) := by
  rw [pmDotSmulR_p35 c (crossProduct p q) ax, dotProduct_comm]

/-- (pm12-w3b) An axis-point head. -/
private theorem pm12w3bReadHighAxisL_p35 {ax q x : Fin 3 → ℝ} {c : ℝ} :
    (crossProduct (c • ax) q) ⬝ᵥ x = c * ((crossProduct q x) ⬝ᵥ ax) := by
  rw [pmCrossSmulL_p35 c ax q, pmDotSmulL_p35 c (crossProduct ax q) x,
    pmDetCyc_p35 ax q x]

/-- (pm12-w3b) **Same-ray squeeze**: a positive multiple of an annulus-band
vector sits closer than `2`. -/
private theorem pm12w3bSameRayLt_p35 {a x : V3} {c : ℝ} (hc : (0:ℝ) < c)
    (hxsm : x = c • a)
    (ha2 : (2:ℝ) ≤ ‖a‖) (haa : ‖a‖ ≤ 2 * h0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0) :
    dist a x < 2 := by
  have hna : ‖x‖ = c * ‖a‖ := by
    rw [hxsm, norm_smul c a, Real.norm_eq_abs, abs_of_pos hc]
  have h02 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have h1 : ‖a‖ - ‖x‖ ≤ 2 * h0 - 2 := by linarith
  have h2 : -(2 * h0 - 2) ≤ ‖a‖ - ‖x‖ := by linarith
  have habs : |‖a‖ - ‖x‖| ≤ 2 * h0 - 2 := by
    rw [abs_le]; exact ⟨h2, h1⟩
  have hd : dist a x = |1 - c| * ‖a‖ := by
    have hsplit : a - c • a = (1 - c) • a := by rw [sub_smul, one_smul]
    rw [hxsm, dist_eq_norm, hsplit, norm_smul (1 - c) a, Real.norm_eq_abs]
  have habs2 : |‖a‖ - ‖x‖| = |1 - c| * ‖a‖ := by
    rw [hna, show ‖a‖ - c * ‖a‖ = (1 - c) * ‖a‖ from by ring, abs_mul,
      abs_of_nonneg (norm_nonneg a)]
  rw [hd]
  linarith [habs, habs2, h02]

/-- (pm12-w3b) **Azimuth-zero rendering**: an axis-orthogonal pair at
azimuth `0` sits on the same ray. -/
private theorem pm12w3bAzim0Smul_p35 {ax a x : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hxP : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (h : azim 0 ax a x = 0) :
    ∃ c : ℝ, 0 < c ∧ x = c • a := by
  obtain ⟨e, cc, hcp, hre⟩ := pmAzimNormalRender0_p35 ha0
    (pmAxisOrthoNC_p35 hax0 ha0 haP) (pmAxisOrthoNC_p35 hax0 hx0 hxP) h
  have hxe : ((x : V3) : Fin 3 → ℝ)
      = e • ((ax : V3) : Fin 3 → ℝ) + cc • ((a : V3) : Fin 3 → ℝ) := by
    simpa [sub_zero] using congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hre
  have hsq : (0:ℝ) < ((ax : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) := by
    rw [← pmNormSqDot_p35 ax]
    exact pow_pos (norm_pos_iff.mpr hax0) 2
  have h1 : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)
      = e * (((ax : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ))
        + cc * (((a : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
    rw [hxe, pmDotAddL_p35, pmDotSmulL_p35, pmDotSmulL_p35]
  have hzero : e = 0 := by
    rw [hxP, haP, mul_zero, add_zero] at h1
    rcases mul_eq_zero.mp h1.symm with he | hq
    · exact he
    · exact absurd hq hsq.ne'
  refine ⟨cc, hcp, ?_⟩
  refine pm12w3bCoeInj_p35 ?_
  rw [hxe, hzero, zero_smul, zero_add]
  rfl

/-- (pm12-w3b) **Collinearity kill**: two annulus-band points collinear with
the origin at chord in `[2, cstab]` cannot coexist (same ray: the chord is
`|‖x‖ − ‖y‖| ≤ 2·h0 − 2 < 2`; opposite ray: `‖x‖ + ‖y‖ ≥ 4 > cstab`). -/
private theorem pm12w3bColinKill_p35 {x y : V3} (hx0 : x ≠ (0:V3))
    (hcol : Collinear3 (0:V3) x y)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd2 : (2:ℝ) ≤ dist x y) (hdc : dist x y ≤ cstab) : False := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := x) (w1 := y)
    hx0).mp hcol
  have hc0 : y = c • x := by
    simpa [sub_zero] using hc
  rcases le_or_gt c 0 with hcn | hcp
  · have hny : ‖y‖ = (-c) * ‖x‖ := by
      rw [hc0, norm_smul c x, Real.norm_eq_abs, abs_of_nonpos hcn]
    have hd : dist x y = ‖x‖ + ‖y‖ := by
      have hsplit : x - c • x = (1 - c) • x := by rw [sub_smul, one_smul]
      have hnorm1 : ‖x - c • x‖ = (1 - c) * ‖x‖ := by
        rw [hsplit, norm_smul (1 - c) x, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c)]
      rw [hc0, dist_eq_norm, hnorm1, ← hc0, hny]
      ring
    have hcstab : cstab = 301 / 100 := by norm_num [cstab]
    rw [hd] at hdc
    linarith
  · have hlt := pm12w3bSameRayLt_p35 hcp hc0 hx2 hxa hy2 hya
    linarith

/-- (pm12-w3b) Collinear axis-orthogonal pair with both norms in the annulus
band and chord `≥ 2` sits at azimuth exactly `π` (the same-ray rendering is
squeezed out by the annulus floor). -/
private theorem pm12w3bCollPi_p35 {ax a x : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hxP : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hcol : Collinear3 (0:V3) a x)
    (ha2 : (2:ℝ) ≤ ‖a‖) (haa : ‖a‖ ≤ 2 * h0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hd2 : (2:ℝ) ≤ dist a x) :
    azim 0 ax a x = Real.pi := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := x)
    ha0).mp hcol
  rcases azimPlanePlace_p35 (a := ax) (b := a) hax0 ha0
    (pmAxisOrthoNC_p35 hax0 ha0 haP) ⟨0, c, by rw [hc]; simp⟩ with h0 | hπ
  · exfalso
    obtain ⟨cc, hcp, hxsm⟩ := pm12w3bAzim0Smul_p35 hax0 ha0 hx0 haP hxP h0
    have hlt := pm12w3bSameRayLt_p35 hcp hxsm ha2 haa hx2 hxa
    linarith
  · exact hπ

/-- (pm12-w3b) **Nonnegative cross sign**: `(a×x)⬝ax ≥ 0` renders the
azimuth inside `[0, π]`. -/
private theorem pm12w3bSideLe_p35 {ax a x : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hxP : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hR : (0:ℝ) ≤ (crossProduct ((a : V3) : Fin 3 → ℝ)
        ((x : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) :
    azim 0 ax a x ≤ Real.pi := by
  rcases lt_or_eq_of_le hR with hgt | heq
  · exact (pmAzimOrthoSideGt_p35 ha0 hx0 (pmAxisOrthoNC_p35 hax0 ha0 haP)
      (pmAxisOrthoNC_p35 hax0 hx0 hxP) hgt).2.le
  · obtain ⟨c, hc⟩ := pm12w3bOrthoParallel_p35 (pm12w3bNe0Coe_p35 hax0) haP hxP
      (by rw [dotProduct_comm]; exact heq.symm) (pm12w3bNe0Coe_p35 ha0)
    have hV : x = c • a := by
      refine pm12w3bCoeInj_p35 ?_
      rw [hc]; rfl
    rcases azimPlanePlace_p35 (a := ax) (b := a) hax0 ha0
      (pmAxisOrthoNC_p35 hax0 ha0 haP)
      ⟨0, c, by simpa [sub_zero] using hV⟩ with h0 | hπ
    · rw [h0]; exact Real.pi_pos.le
    · rw [hπ]

/-- (pm12-w3b) **Nonpositive cross sign**: `(a×x)⬝ax ≤ 0` puts the azimuth
beyond `π`, or the pair collinear with the origin. -/
private theorem pm12w3bSideGeOrColin_p35 {ax a x : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hxP : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hR : (crossProduct ((a : V3) : Fin 3 → ℝ)
        ((x : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) ≤ 0) :
    Real.pi ≤ azim 0 ax a x ∨ Collinear3 (0:V3) a x := by
  rcases lt_or_eq_of_le hR with hlt | heq
  · exact Or.inl (pmAzimOrthoSideLt_p35 ha0 hx0 (pmAxisOrthoNC_p35 hax0 ha0 haP)
      (pmAxisOrthoNC_p35 hax0 hx0 hxP) hlt).1.le
  · obtain ⟨c, hc⟩ := pm12w3bOrthoParallel_p35 (pm12w3bNe0Coe_p35 hax0) haP hxP
      (by rw [dotProduct_comm]; exact heq) (pm12w3bNe0Coe_p35 ha0)
    have hV : x = c • a := by
      refine pm12w3bCoeInj_p35 ?_
      rw [hc]; rfl
    exact Or.inr ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := x)
      ha0).mpr ⟨c, by simpa [sub_zero] using hV⟩)

/-- (pm12-w3b) **Complement at a nonzero azimuth**. -/
private theorem pm12w3bComplNe_p35 {ax x y : V3}
    (hncx : ¬ Collinear3 (0:V3) ax x) (hncy : ¬ Collinear3 (0:V3) ax y)
    (h : azim 0 ax x y ≠ 0) :
    azim 0 ax x y + azim 0 ax y x = 2 * Real.pi := by
  have hcompl := azim_compl (z := (0:V3)) (w := ax) (w1 := x) (w2 := y)
    hncx hncy
  rw [if_neg h] at hcompl
  linarith

/-- (pm12-w3b) **Forward order from the beyond-π constellation**: with both
`a x` and `a y` beyond `π` but the direct step `x y` within `π`, the order is
forward and the azimuths chain. -/
private theorem pm12w3bChainGe_p35 {ax a x y : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hxP : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hyP : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (h1 : Real.pi ≤ azim 0 ax a x) (h2 : Real.pi ≤ azim 0 ax a y)
    (h3 : azim 0 ax x y ≤ Real.pi) :
    azim 0 ax a x ≤ azim 0 ax a y ∧
    azim 0 ax a y = azim 0 ax a x + azim 0 ax x y := by
  have hncA := pmAxisOrthoNC_p35 hax0 ha0 haP
  have hncX := pmAxisOrthoNC_p35 hax0 hx0 hxP
  have hncY := pmAxisOrthoNC_p35 hax0 hy0 hyP
  rcases le_or_gt (azim 0 ax a x) (azim 0 ax a y) with hle | hgt
  · exact ⟨hle, pmAzimNormalChain_p35 hax0 hncA hncX hncY hle⟩
  · exfalso
    have hchain := pmAzimNormalChain_p35 hax0 hncA hncY hncX (le_of_lt hgt)
    have hne : azim 0 ax y x ≠ 0 := by
      intro hz
      rw [hz, add_zero] at hchain
      exact hgt.ne' hchain
    have hlt : azim 0 ax y x < Real.pi := by
      have h2pi := azim_lt_two_pi 0 ax a x
      linarith
    have hcompl := azim_compl (z := (0:V3)) (w := ax) (w1 := y) (w2 := x)
      hncY hncX
    rw [if_neg hne] at hcompl
    linarith

/-- (pm12-w3b) **Forward order from the within-π constellation**: with both
`a x` and `a y` inside `[0, π]` and nonzero, and the direct step `x y` within
`π`, the order is forward and the azimuths chain. -/
theorem pm12w3bChainLe_p35 {ax a x y : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hxP : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hyP : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (h1 : azim 0 ax a x ≤ Real.pi) (h2 : azim 0 ax a y ≤ Real.pi)
    (h3 : azim 0 ax x y ≤ Real.pi)
    (hx1 : azim 0 ax a x ≠ 0) (hx2 : azim 0 ax a y ≠ 0) :
    azim 0 ax a x ≤ azim 0 ax a y ∧
    azim 0 ax a y = azim 0 ax a x + azim 0 ax x y := by
  have hncA := pmAxisOrthoNC_p35 hax0 ha0 haP
  have hncX := pmAxisOrthoNC_p35 hax0 hx0 hxP
  have hncY := pmAxisOrthoNC_p35 hax0 hy0 hyP
  rcases le_or_gt (azim 0 ax a x) (azim 0 ax a y) with hle | hgt
  · exact ⟨hle, pmAzimNormalChain_p35 hax0 hncA hncX hncY hle⟩
  · exfalso
    have hchain := pmAzimNormalChain_p35 hax0 hncA hncY hncX (le_of_lt hgt)
    have hne : azim 0 ax y x ≠ 0 := by
      intro hz
      rw [hz, add_zero] at hchain
      exact hgt.ne' hchain
    have hpos : (0:ℝ) < azim 0 ax y x := by
      have hge := azim_nonneg 0 ax y x
      linarith
    have hyxlt : azim 0 ax y x < Real.pi := by
      have hge := azim_nonneg 0 ax a y
      have hgt0 : (0:ℝ) < azim 0 ax a y := lt_of_le_of_ne hge (Ne.symm hx2)
      linarith
    have hcompl := azim_compl (z := (0:V3)) (w := ax) (w1 := y) (w2 := x)
      hncY hncX
    rw [if_neg hne] at hcompl
    linarith

/-- (pm12-w3b) **The three-step budget constant**: the `k = 6` far window
`β = arccos(-10601/80000) ≈ 97.63°` sits strictly below the three-step
floor `3·δ = 3·arccos(2719/3969) ≈ 140.2°`. -/
private theorem pm12w3bBudget_p35 :
    Real.arccos (-(10601 / 80000)) < 3 * Real.arccos (2719 / 3969) := by
  have hh1 : (0:ℝ) ≤ (1:ℝ) / 2 := by norm_num
  have hh2 : ((1:ℝ) / 2) ≤ 1 := by norm_num
  have hδ0 : (0:ℝ) ≤ Real.arccos (2719 / 3969) := Real.arccos_nonneg _
  have hπ3 : Real.arccos ((1:ℝ) / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hδπ : 3 * Real.arccos (2719 / 3969) ≤ Real.pi := by
    have h1 : Real.arccos (2719 / 3969) ≤ Real.pi / 3 :=
      (Real.arccos_le_arccos (by norm_num : (1:ℝ) / 2 ≤ 2719 / 3969)).trans
        hπ3.le
    linarith [Real.pi_pos]
  have hβ0 : (0:ℝ) ≤ Real.arccos (-(10601 / 80000)) := Real.arccos_nonneg _
  have hβπ : Real.arccos (-(10601 / 80000)) ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos (3 * Real.arccos (2719 / 3969))
      < Real.cos (Real.arccos (-(10601 / 80000))) := by
    rw [pmOrthoCosThreeMul_p35,
      Real.cos_arccos (by norm_num : (-1:ℝ) ≤ 2719 / 3969)
        (by norm_num : (2719:ℝ) / 3969 ≤ 1),
      Real.cos_arccos (by norm_num : (-1:ℝ) ≤ -(10601 / 80000))
        (by norm_num : (-(10601 / 80000):ℝ) ≤ 1)]
    norm_num
  have hyC : Real.cos (Real.arccos (-(10601 / 80000))) ≤ 1 := by
    rw [Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  calc Real.arccos (-(10601 / 80000))
      = Real.arccos (Real.cos (Real.arccos (-(10601 / 80000)))) :=
        (Real.arccos_cos hβ0 hβπ).symm
    _ < Real.arccos (Real.cos (3 * Real.arccos (2719 / 3969))) :=
        Real.arccos_lt_arccos
          (abs_le.mp (Real.abs_cos_le_one (3 * Real.arccos (2719 / 3969)))).1
          hcos hyC
    _ = 3 * Real.arccos (2719 / 3969) :=
        Real.arccos_cos (by linarith) hδπ

/-- (pm12-w3b) **The three-step kill**: a fully in-plane three-step chain
`a → b → c → d` with every step in `[0, π]` at chord `≥ 2` and all four
norms in the annulus band sums to the span, which the `cstab` far window
caps below the budget constant — contradiction. -/
private theorem pm12w3bThreeStepKill_p35 {ax a b c d : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hb0 : b ≠ (0:V3)) (hc0 : c ≠ (0:V3)) (hd0 : d ≠ (0:V3))
    (haP : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hbP : (b : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hcP : (c : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hdP : (d : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (h1 : azim 0 ax a b ≤ Real.pi) (h2 : azim 0 ax b c ≤ Real.pi)
    (h3 : azim 0 ax c d ≤ Real.pi)
    (ha2 : (2:ℝ) ≤ ‖a‖) (haa : ‖a‖ ≤ 2 * h0)
    (hb2 : (2:ℝ) ≤ ‖b‖) (hbb : ‖b‖ ≤ 2 * h0)
    (hc2 : (2:ℝ) ≤ ‖c‖) (hcc : ‖c‖ ≤ 2 * h0)
    (hd2 : (2:ℝ) ≤ ‖d‖) (hdd : ‖d‖ ≤ 2 * h0)
    (g1 : (2:ℝ) ≤ dist a b) (g2 : (2:ℝ) ≤ dist b c) (g3 : (2:ℝ) ≤ dist c d)
    (hchain : azim 0 ax a d = azim 0 ax a b + azim 0 ax b c + azim 0 ax c d)
    (hspanπ : azim 0 ax a d ≤ Real.pi)
    (hdc : dist a d ≤ cstab) : False := by
  have hncA := pmAxisOrthoNC_p35 hax0 ha0 haP
  have hncB := pmAxisOrthoNC_p35 hax0 hb0 hbP
  have hncC := pmAxisOrthoNC_p35 hax0 hc0 hcP
  have hncD := pmAxisOrthoNC_p35 hax0 hd0 hdP
  have hfc := pmAzimOrthoFarCos_p35 hax0 ha0 hd0 hncA hncD haP hdP ha2 haa
    hd2 hdd hdc
  have hspan := pmOrthoOffAzimLeOfCosGe_p35 hspanπ hfc
  have hs1 := pmAzimOrthoGapGe_p35 hax0 ha0 hb0 hncA hncB haP hbP ha2 haa
    hb2 hbb g1 h1
  have hs2 := pmAzimOrthoGapGe_p35 hax0 hb0 hc0 hncB hncC hbP hcP hb2 hbb
    hc2 hcc g2 h2
  have hs3 := pmAzimOrthoGapGe_p35 hax0 hc0 hd0 hncC hncD hcP hdP hc2 hcc
    hd2 hdd g3 h3
  rw [hchain] at hspan
  linarith [pm12w3bBudget_p35]

/-- (pm12-w3b, T2) **The double-dart pin (sandwich engine)**: a dart pair
sharing the middle ring point `b`, with both outer points lifted into the
dart half-space (`t > 0`), read at an in-plane ring point `r`, forces the
signed plane cross `(b×r)⬝ax` to vanish — the W2a "double-dart sandwich"
equation, after which T1 gives `r ∥ b`. -/
private theorem pm12w3bPin_p35 {ax a b c r ap cp : V3} {ta tc : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hb0 : b ≠ (0:V3)) (hr0 : r ≠ (0:V3))
    (hbP : (b : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hrP : (r : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (ha : a = ap + ta • ax) (haP : (ap : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hc : c = cp + tc • ax) (hcP : (cp : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hta : (0:ℝ) < ta) (htc : (0:ℝ) < tc)
    (hr1 : (0:ℝ) ≤ (crossProduct ((a : V3) : Fin 3 → ℝ)
        ((b : V3) : Fin 3 → ℝ)) ⬝ᵥ ((r : V3) : Fin 3 → ℝ))
    (hr2 : (0:ℝ) ≤ (crossProduct ((b : V3) : Fin 3 → ℝ)
        ((c : V3) : Fin 3 → ℝ)) ⬝ᵥ ((r : V3) : Fin 3 → ℝ)) :
    (crossProduct ((b : V3) : Fin 3 → ℝ)
        ((r : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
  have hcoeA : ((a : V3) : Fin 3 → ℝ)
      = ((ap : V3) : Fin 3 → ℝ) + ta • ((ax : V3) : Fin 3 → ℝ) := by
    rw [ha]; rfl
  have hcoeC : ((c : V3) : Fin 3 → ℝ)
      = ((cp : V3) : Fin 3 → ℝ) + tc • ((ax : V3) : Fin 3 → ℝ) := by
    rw [hc]; rfl
  have e1 := pm12w3bReadHighL_p35 (p := ((ap : V3) : Fin 3 → ℝ))
    (q := ((b : V3) : Fin 3 → ℝ)) (x := ((r : V3) : Fin 3 → ℝ)) (t := ta)
    (pm12w3bNe0Coe_p35 hax0) haP hbP hrP
  rw [← hcoeA] at e1
  have e2 := pm12w3bReadHighR_p35 (p := ((b : V3) : Fin 3 → ℝ))
    (q := ((cp : V3) : Fin 3 → ℝ)) (x := ((r : V3) : Fin 3 → ℝ)) (t := tc)
    (pm12w3bNe0Coe_p35 hax0) hbP hcP hrP
  rw [← hcoeC] at e2
  have hp1 : (0:ℝ) ≤ ta * ((crossProduct ((b : V3) : Fin 3 → ℝ)
      ((r : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
    rw [← e1]; exact hr1
  have hp2 : (0:ℝ) ≤ -tc * ((crossProduct ((b : V3) : Fin 3 → ℝ)
      ((r : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
    rw [← e2]; exact hr2
  nlinarith

/-! ### The two axis-kill normal forms -/

/-- (pm12-w3b) **Axis-kill normal form I**: the first arc vertex `y1` lies
on the dart axis (`y1 = t1 • ax`, `t1 > 0`).  Three cases on the lifts of
the second arc: the fully in-plane four-point budget (`s1 = s2 = 0`), the
sandwich at `u` (`s2 > 0`), and the double-dart pinch (`s1 > 0`).
Premises: the dart half-space readings at ring points (from
`pmCrossGeDart_p35` at every dart index), the annulus bands, the chord
windows, and the lifts. -/
private theorem pm12w3bAxis1Kill_p35 {ax u w y1 y2 z1 z2 y1' y2' z1' z2' : V3}
    {t1 t2 s1 s2 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hz1o : (z1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hz2o : (z2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax) (hy2 : y2 = y2' + t2 • ax)
    (hz1 : z1 = z1' + s1 • ax) (hz2 : z2 = z2' + s2 • ax)
    (hy1z : y1' = (0:V3))
    (ht1 : (0:ℝ) ≤ t1) (ht2 : (0:ℝ) ≤ t2) (hs1 : (0:ℝ) ≤ s1) (hs2 : (0:ℝ) ≤ s2)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hy12 : (2:ℝ) ≤ ‖y1‖)
    (hz12 : (2:ℝ) ≤ ‖z1‖) (hz1a : ‖z1‖ ≤ 2 * h0)
    (hz22 : (2:ℝ) ≤ ‖z2‖) (hz2a : ‖z2‖ ≤ 2 * h0)
    (hdg : (2:ℝ) ≤ dist u w) (ed : dist u w ≤ cstab)
    (gD : (2:ℝ) ≤ dist w z1) (gE : (2:ℝ) ≤ dist z1 z2)
    (gF : (2:ℝ) ≤ dist z2 u) (lF : dist z2 u ≤ cstab)
    (j4 : (2:ℝ) ≤ dist u z1)
    (r6w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r6z1 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z1 : V3) : Fin 3 → ℝ))
    (r6z2 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z2 : V3) : Fin 3 → ℝ))
    (r9u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((z1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (r9y1 : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((z1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r10y1 : (0:ℝ) ≤ (crossProduct ((z1 : V3) : Fin 3 → ℝ)
        ((z2 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r11w : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r11y1 : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ)) :
    False := by
  -- y1 sits exactly on the axis, at positive height
  have hy1c0 : ((y1 : V3) : Fin 3 → ℝ) = t1 • ((ax : V3) : Fin 3 → ℝ) := by
    rw [hy1, hy1z, zero_add]; rfl
  have ht1pos : (0:ℝ) < t1 := by
    by_contra hcon
    push_neg at hcon
    have ht0 : t1 = 0 := le_antisymm hcon ht1
    rw [hy1, hy1z, zero_add, ht0, zero_smul, norm_zero] at hy12
    norm_num at hy12
  -- the two universal pinch reads
  have q9u : (0:ℝ) ≤ -s1 * ((crossProduct ((w : V3) : Fin 3 → ℝ)
      ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
    have hz1c : ((z1 : V3) : Fin 3 → ℝ)
        = ((z1' : V3) : Fin 3 → ℝ) + s1 • ((ax : V3) : Fin 3 → ℝ) := by
      rw [hz1]; rfl
    rw [hz1c] at r9u
    have h := pm12w3bReadHighR_p35 (p := ((w : V3) : Fin 3 → ℝ))
      (q := ((z1' : V3) : Fin 3 → ℝ)) (x := ((u : V3) : Fin 3 → ℝ)) (t := s1)
      (pm12w3bNe0Coe_p35 hax0) hW hz1o hU
    rw [h] at r9u
    exact r9u
  have q6w : (0:ℝ) ≤ -t1 * ((crossProduct ((u : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
    rw [hy1c0] at r6w
    rw [pm12w3bReadAxisPt_p35] at r6w
    exact r6w
  by_cases hs1z : s1 = 0
  · by_cases hs2z : s2 = 0
    · -- ===== the fully in-plane four-point budget =====
      have hz1e : z1' = z1 := by
        rw [hz1, hs1z, zero_smul, add_zero]
      have hz2e : z2' = z2 := by
        rw [hz2, hs2z, zero_smul, add_zero]
      have hz1ne : z1' ≠ (0:V3) := by
        rw [hz1e]; exact fun hh => by rw [hh] at hz12; norm_num at hz12
      have hz2ne : z2' ≠ (0:V3) := by
        rw [hz2e]; exact fun hh => by rw [hh] at hz22; norm_num at hz22
      have hz1'2 : (2:ℝ) ≤ ‖z1'‖ := by rw [hz1e]; exact hz12
      have hz2'2 : (2:ℝ) ≤ ‖z2'‖ := by rw [hz2e]; exact hz22
      have hz1'a : ‖z1'‖ ≤ 2 * h0 := by rw [hz1e]; exact hz1a
      have hz2'a : ‖z2'‖ ≤ 2 * h0 := by rw [hz2e]; exact hz2a
      have hle1 : ((crossProduct ((u : V3) : Fin 3 → ℝ)
          ((z1' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) ≤ 0 := by
        rw [← hz1e] at r6z1
        rw [hy1c0] at r6z1
        rw [pm12w3bReadAxisPt_p35] at r6z1
        exact pm12w3bMulLe_p35 ht1pos r6z1
      have hle2 : ((crossProduct ((u : V3) : Fin 3 → ℝ)
          ((z2' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) ≤ 0 := by
        rw [← hz2e] at r6z2
        rw [hy1c0] at r6z2
        rw [pm12w3bReadAxisPt_p35] at r6z2
        exact pm12w3bMulLe_p35 ht1pos r6z2
      have hge1pre : (0:ℝ) ≤ t1 * ((crossProduct ((w : V3) : Fin 3 → ℝ)
          ((z1' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz1e] at r9y1
        rw [hy1c0] at r9y1
        rw [pm12w3bReadAxisDot_p35] at r9y1
        exact r9y1
      have hge2pre : (0:ℝ) ≤ t1 * ((crossProduct ((z1' : V3) : Fin 3 → ℝ)
          ((z2' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz1e] at r10y1
        rw [← hz2e] at r10y1
        rw [hy1c0] at r10y1
        rw [pm12w3bReadAxisDot_p35] at r10y1
        exact r10y1
      have hge3pre : (0:ℝ) ≤ t1 * ((crossProduct ((z2' : V3) : Fin 3 → ℝ)
          ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz2e] at r11y1
        rw [hy1c0] at r11y1
        rw [pm12w3bReadAxisDot_p35] at r11y1
        exact r11y1
      -- azimuth placement (collinear branches die by the collinearity kill)
      have hπuw : Real.pi ≤ azim 0 ax u w := by
        rcases pm12w3bSideGeOrColin_p35 hax0 hu0 hw0 hU hW
          (pm12w3bMulLe_p35 ht1pos q6w) with hπ | hcol
        · exact hπ
        · exact (pm12w3bColinKill_p35 hu0 hcol hu2 hua hw2 hwa hdg ed).elim
      have hπuz1 : Real.pi ≤ azim 0 ax u z1' := by
        rcases pm12w3bSideGeOrColin_p35 hax0 hu0 hz1ne hU hz1o hle1 with hπ |
          hcol
        · exact hπ
        · exact le_of_eq (pm12w3bCollPi_p35 hax0 hu0 hz1ne hU hz1o hcol hu2
            hua hz1'2 hz1'a (by rw [hz1e]; exact j4)).symm
      have hπuz2 : Real.pi ≤ azim 0 ax u z2' := by
        rcases pm12w3bSideGeOrColin_p35 hax0 hu0 hz2ne hU hz2o hle2 with hπ |
          hcol
        · exact hπ
        · exact (pm12w3bColinKill_p35 hu0 hcol hu2 hua hz2'2 hz2'a
            (by rw [hz2e, dist_comm]; exact gF)
            (by rw [hz2e, dist_comm]; exact lF)).elim
      have hwz1 := pm12w3bSideLe_p35 hax0 hw0 hz1ne hW hz1o
        (pm12w3bMulGe_p35 ht1pos hge1pre)
      have hz1z2 := pm12w3bSideLe_p35 hax0 hz1ne hz2ne hz1o hz2o
        (pm12w3bMulGe_p35 ht1pos hge2pre)
      have hz2u := pm12w3bSideLe_p35 hax0 hz2ne hu0 hz2o hU
        (pm12w3bMulGe_p35 ht1pos hge3pre)
      obtain ⟨o1, e1c⟩ := pm12w3bChainGe_p35 hax0 hu0 hw0 hz1ne hU hW hz1o
        hπuw hπuz1 hwz1
      obtain ⟨o2, e2c⟩ := pm12w3bChainGe_p35 hax0 hu0 hz1ne hz2ne hU hz1o
        hz2o hπuz1 hπuz2 hz1z2
      have hncuw := pmAxisOrthoNC_p35 hax0 hu0 hU
      have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
      have hncz2 := pmAxisOrthoNC_p35 hax0 hz2ne hz2o
      have hnez2 : azim 0 ax u z2' ≠ 0 := by
        intro hzr
        rw [hzr] at hπuz2
        linarith [Real.pi_pos]
      have hnew : azim 0 ax u w ≠ 0 := by
        intro hzr
        rw [hzr] at hπuw
        linarith [Real.pi_pos]
      have hcompl := pm12w3bComplNe_p35 hncuw hncz2 hnez2
      have hcompl2 := pm12w3bComplNe_p35 hncuw hncw hnew
      have hspanπ : azim 0 ax w u ≤ Real.pi := by
        have hge := azim_nonneg 0 ax w u
        linarith
      have hdcc : dist w u ≤ cstab := by rw [dist_comm]; exact ed
      have ggD : (2:ℝ) ≤ dist w z1' := by rw [hz1e]; exact gD
      have ggE : (2:ℝ) ≤ dist z1' z2' := by rw [hz1e, hz2e]; exact gE
      have ggF : (2:ℝ) ≤ dist z2' u := by rw [hz2e]; exact gF
      have hchain : azim 0 ax w u
          = azim 0 ax w z1' + azim 0 ax z1' z2' + azim 0 ax z2' u := by
        have hge := azim_nonneg 0 ax z2' u
        have hge2 := azim_nonneg 0 ax z1' z2'
        have hge3 := azim_nonneg 0 ax w z1'
        linarith
      exact pm12w3bThreeStepKill_p35 hax0 hw0 hz1ne hz2ne hu0 hW hz1o hz2o hU
        hwz1 hz1z2 hz2u hw2 hwa hz1'2 hz1'a hz2'2 hz2'a hu2 hua ggD ggE ggF
        hchain hspanπ hdcc
    · -- ===== s2 > 0: the sandwich at u (darts (z2,u) and (u,y1) at w) =====
      exfalso
      have hs2pos : (0:ℝ) < s2 := lt_of_le_of_ne hs2 (Ne.symm hs2z)
      have hpin := pm12w3bPin_p35 (a := z2) (b := u) (c := y1) (r := w)
        (ap := z2') (cp := y1') (ta := s2) (tc := t1)
        hax0 hu0 hw0 hU hW hz2 hz2o hy1 hy1o hs2pos ht1pos r11w r6w
      obtain ⟨c, hc⟩ := pm12w3bOrthoParallel_p35 (pm12w3bNe0Coe_p35 hax0) hU hW
        (by rw [dotProduct_comm]; exact hpin) (pm12w3bNe0Coe_p35 hu0)
      have hV : w = c • u := by
        refine pm12w3bCoeInj_p35 ?_
        rw [hc]; rfl
      exact pm12w3bColinKill_p35 hu0
        ((collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := w) hu0).mpr
          ⟨c, by simpa [sub_zero] using hV⟩)
        hu2 hua hw2 hwa hdg ed
  · -- ===== s1 > 0: the pinch (dart (w,z1) at u + dart (u,y1) at w) =====
    exfalso
    have hs1pos : (0:ℝ) < s1 := lt_of_le_of_ne hs1 (Ne.symm hs1z)
    have hle1 := pm12w3bMulLe_p35 hs1pos q9u
    have hle2 := pm12w3bMulLe_p35 ht1pos q6w
    have hanti : (crossProduct ((w : V3) : Fin 3 → ℝ) ((u : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)
        = -((crossProduct ((u : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
      rw [(cross_anticomm ((u : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)).symm,
        pmDotNegL_p35]
    rw [hanti] at hle1
    have hzero : (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
      linarith
    obtain ⟨c, hc⟩ := pm12w3bOrthoParallel_p35 (pm12w3bNe0Coe_p35 hax0) hU hW
      (by rw [dotProduct_comm]; exact hzero) (pm12w3bNe0Coe_p35 hu0)
    have hV : w = c • u := by
      refine pm12w3bCoeInj_p35 ?_
      rw [hc]; rfl
    exact pm12w3bColinKill_p35 hu0
      ((collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := w) hu0).mpr
        ⟨c, by simpa [sub_zero] using hV⟩)
      hu2 hua hw2 hwa hdg ed

/-- (pm12-w3b) **Axis-kill normal form II**: the second arc vertex `y2`
lies on the dart axis (`y2 = t2 • ax`, `t2 > 0`).  Three cases on the lifts
of the second arc: the fully in-plane four-point budget in the `w`-frame
(`s1 = s2 = 0`), the opposite-ray pinch (`s2 > 0`), and the sandwich at `w`
(`s1 > 0`). -/
private theorem pm12w3bAxis2Kill_p35 {ax u w y1 y2 z1 z2 y1' y2' z1' z2' : V3}
    {t1 t2 s1 s2 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hz1o : (z1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hz2o : (z2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax) (hy2 : y2 = y2' + t2 • ax)
    (hz1 : z1 = z1' + s1 • ax) (hz2 : z2 = z2' + s2 • ax)
    (hy2z : y2' = (0:V3))
    (ht1 : (0:ℝ) ≤ t1) (ht2 : (0:ℝ) ≤ t2) (hs1 : (0:ℝ) ≤ s1) (hs2 : (0:ℝ) ≤ s2)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hy22 : (2:ℝ) ≤ ‖y2‖)
    (hz12 : (2:ℝ) ≤ ‖z1‖) (hz1a : ‖z1‖ ≤ 2 * h0)
    (hz22 : (2:ℝ) ≤ ‖z2‖) (hz2a : ‖z2‖ ≤ 2 * h0)
    (hdg : (2:ℝ) ≤ dist u w) (ed : dist u w ≤ cstab)
    (gD : (2:ℝ) ≤ dist w z1) (gE : (2:ℝ) ≤ dist z1 z2)
    (gF : (2:ℝ) ≤ dist z2 u)
    (j2 : (2:ℝ) ≤ dist w z2)
    (rBu : (0:ℝ) ≤ (crossProduct ((y2 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (rBz1 : (0:ℝ) ≤ (crossProduct ((y2 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z1 : V3) : Fin 3 → ℝ))
    (rBz2 : (0:ℝ) ≤ (crossProduct ((y2 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z2 : V3) : Fin 3 → ℝ))
    (r9u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((z1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (rEy2 : (0:ℝ) ≤ (crossProduct ((z1 : V3) : Fin 3 → ℝ)
        ((z2 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y2 : V3) : Fin 3 → ℝ))
    (rFy2 : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y2 : V3) : Fin 3 → ℝ))
    (rFw : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ)) :
    False := by
  have hy2c0 : ((y2 : V3) : Fin 3 → ℝ) = t2 • ((ax : V3) : Fin 3 → ℝ) := by
    rw [hy2, hy2z, zero_add]; rfl
  have ht2pos : (0:ℝ) < t2 := by
    by_contra hcon
    push_neg at hcon
    have ht0 : t2 = 0 := le_antisymm hcon ht2
    rw [hy2, hy2z, zero_add, ht0, zero_smul, norm_zero] at hy22
    norm_num at hy22
  -- the w-frame base read
  have qBu : (0:ℝ) ≤ t2 * ((crossProduct ((w : V3) : Fin 3 → ℝ)
      ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
    rw [hy2c0] at rBu
    rw [pm12w3bReadHighAxisL_p35] at rBu
    exact rBu
  by_cases hs1z : s1 = 0
  · by_cases hs2z : s2 = 0
    · -- ===== the fully in-plane four-point budget, w-frame =====
      have hz1e : z1' = z1 := by
        rw [hz1, hs1z, zero_smul, add_zero]
      have hz2e : z2' = z2 := by
        rw [hz2, hs2z, zero_smul, add_zero]
      have hz1ne : z1' ≠ (0:V3) := by
        rw [hz1e]; exact fun hh => by rw [hh] at hz12; norm_num at hz12
      have hz2ne : z2' ≠ (0:V3) := by
        rw [hz2e]; exact fun hh => by rw [hh] at hz22; norm_num at hz22
      have hz1'2 : (2:ℝ) ≤ ‖z1'‖ := by rw [hz1e]; exact hz12
      have hz2'2 : (2:ℝ) ≤ ‖z2'‖ := by rw [hz2e]; exact hz22
      have hz1'a : ‖z1'‖ ≤ 2 * h0 := by rw [hz1e]; exact hz1a
      have hz2'a : ‖z2'‖ ≤ 2 * h0 := by rw [hz2e]; exact hz2a
      have hge1pre : (0:ℝ) ≤ t2 * ((crossProduct ((w : V3) : Fin 3 → ℝ)
          ((z1' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz1e] at rBz1
        rw [hy2c0] at rBz1
        rw [pm12w3bReadHighAxisL_p35] at rBz1
        exact rBz1
      have hge2pre : (0:ℝ) ≤ t2 * ((crossProduct ((w : V3) : Fin 3 → ℝ)
          ((z2' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz2e] at rBz2
        rw [hy2c0] at rBz2
        rw [pm12w3bReadHighAxisL_p35] at rBz2
        exact rBz2
      have hge3pre : (0:ℝ) ≤ t2 * ((crossProduct ((z1' : V3) : Fin 3 → ℝ)
          ((z2' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz1e] at rEy2
        rw [← hz2e] at rEy2
        rw [hy2c0] at rEy2
        rw [pm12w3bReadAxisDot_p35] at rEy2
        exact rEy2
      have hge4pre : (0:ℝ) ≤ t2 * ((crossProduct ((z2' : V3) : Fin 3 → ℝ)
          ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [← hz2e] at rFy2
        rw [hy2c0] at rFy2
        rw [pm12w3bReadAxisDot_p35] at rFy2
        exact rFy2
      -- w-frame placement
      have hWu := pm12w3bSideLe_p35 hax0 hw0 hu0 hW hU
        (pm12w3bMulGe_p35 ht2pos qBu)
      have hWz1 := pm12w3bSideLe_p35 hax0 hw0 hz1ne hW hz1o
        (pm12w3bMulGe_p35 ht2pos hge1pre)
      have hWz2 := pm12w3bSideLe_p35 hax0 hw0 hz2ne hW hz2o
        (pm12w3bMulGe_p35 ht2pos hge2pre)
      have hZ12 := pm12w3bSideLe_p35 hax0 hz1ne hz2ne hz1o hz2o
        (pm12w3bMulGe_p35 ht2pos hge3pre)
      have hZ2u := pm12w3bSideLe_p35 hax0 hz2ne hu0 hz2o hU
        (pm12w3bMulGe_p35 ht2pos hge4pre)
      have hnez1 : azim 0 ax w z1' ≠ 0 := by
        intro hzr
        obtain ⟨cc, hcp, hxsm⟩ := pm12w3bAzim0Smul_p35 hax0 hw0 hz1ne hW hz1o
          hzr
        have hlt := pm12w3bSameRayLt_p35 hcp hxsm hw2 hwa hz1'2 hz1'a
        have hgd : (2:ℝ) ≤ dist w z1' := by rw [hz1e]; exact gD
        linarith
      have hnez2 : azim 0 ax w z2' ≠ 0 := by
        intro hzr
        obtain ⟨cc, hcp, hxsm⟩ := pm12w3bAzim0Smul_p35 hax0 hw0 hz2ne hW hz2o
          hzr
        have hlt := pm12w3bSameRayLt_p35 hcp hxsm hw2 hwa hz2'2 hz2'a
        have hj2 : (2:ℝ) ≤ dist w z2' := by rw [hz2e]; exact j2
        linarith
      have hnew : azim 0 ax w u ≠ 0 := by
        intro hzr
        obtain ⟨cc, hcp, hxsm⟩ := pm12w3bAzim0Smul_p35 hax0 hw0 hu0 hW hU hzr
        have hlt := pm12w3bSameRayLt_p35 hcp hxsm hw2 hwa hu2 hua
        have hgd : (2:ℝ) ≤ dist w u := by rw [dist_comm]; exact hdg
        linarith
      obtain ⟨o1, e1c⟩ := pm12w3bChainLe_p35 hax0 hw0 hz1ne hz2ne hW hz1o
        hz2o hWz1 hWz2 hZ12 hnez1 hnez2
      obtain ⟨o2, e2c⟩ := pm12w3bChainLe_p35 hax0 hw0 hz2ne hu0 hW hz2o hU
        hWz2 hWu hZ2u hnez2 hnew
      have hchain : azim 0 ax w u
          = azim 0 ax w z1' + azim 0 ax z1' z2' + azim 0 ax z2' u := by
        have hge := azim_nonneg 0 ax z2' u
        have hge2 := azim_nonneg 0 ax z1' z2'
        have hge3 := azim_nonneg 0 ax w z1'
        linarith
      have hdcc : dist w u ≤ cstab := by rw [dist_comm]; exact ed
      have ggD : (2:ℝ) ≤ dist w z1' := by rw [hz1e]; exact gD
      have ggE : (2:ℝ) ≤ dist z1' z2' := by rw [hz1e, hz2e]; exact gE
      have ggF : (2:ℝ) ≤ dist z2' u := by rw [hz2e]; exact gF
      exact pm12w3bThreeStepKill_p35 hax0 hw0 hz1ne hz2ne hu0 hW hz1o hz2o hU
        hWz1 hZ12 hZ2u hw2 hwa hz1'2 hz1'a hz2'2 hz2'a hu2 hua ggD ggE ggF
        hchain hWu hdcc
    · -- ===== s2 > 0: the opposite-ray pinch (F@w + B@u) =====
      exfalso
      have hs2pos : (0:ℝ) < s2 := lt_of_le_of_ne hs2 (Ne.symm hs2z)
      have qFw2 : (0:ℝ) ≤ s2 * ((crossProduct ((u : V3) : Fin 3 → ℝ)
          ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        have hz2c : ((z2 : V3) : Fin 3 → ℝ)
            = ((z2' : V3) : Fin 3 → ℝ) + s2 • ((ax : V3) : Fin 3 → ℝ) := by
          rw [hz2]; rfl
        rw [hz2c] at rFw
        have h := pm12w3bReadHighL_p35 (p := ((z2' : V3) : Fin 3 → ℝ))
          (q := ((u : V3) : Fin 3 → ℝ)) (x := ((w : V3) : Fin 3 → ℝ)) (t := s2)
          (pm12w3bNe0Coe_p35 hax0) hz2o hU hW
        rw [h] at rFw
        exact rFw
      have hgeF := pm12w3bMulGe_p35 hs2pos qFw2
      have hgeB := pm12w3bMulGe_p35 ht2pos qBu
      have hanti : (crossProduct ((u : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)
        = -((crossProduct ((w : V3) : Fin 3 → ℝ) ((u : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
        rw [(cross_anticomm ((w : V3) : Fin 3 → ℝ) ((u : V3) : Fin 3 → ℝ)).symm,
          pmDotNegL_p35]
      rw [hanti] at hgeF
      have hzero : (crossProduct ((w : V3) : Fin 3 → ℝ)
          ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
        linarith
      obtain ⟨c, hc⟩ := pm12w3bOrthoParallel_p35 (pm12w3bNe0Coe_p35 hax0) hW hU
        (by rw [dotProduct_comm]; exact hzero) (pm12w3bNe0Coe_p35 hw0)
      have hV : u = c • w := by
        refine pm12w3bCoeInj_p35 ?_
        rw [hc]; rfl
      exact pm12w3bColinKill_p35 hw0
        ((collinear3_iff_smul (v := (0:V3)) (w := w) (w1 := u) hw0).mpr
          ⟨c, by simpa [sub_zero] using hV⟩)
        hw2 hwa hu2 hua (by rw [dist_comm]; exact hdg)
        (by rw [dist_comm]; exact ed)
  · -- ===== s1 > 0: the sandwich at w (darts (y2,w) and (w,z1) at u) =====
    exfalso
    have hs1pos : (0:ℝ) < s1 := lt_of_le_of_ne hs1 (Ne.symm hs1z)
    have hpin := pm12w3bPin_p35 (a := y2) (b := w) (c := z1) (r := u)
      (ap := y2') (cp := z1') (ta := t2) (tc := s1)
      hax0 hw0 hu0 hW hU hy2 hy2o hz1 hz1o ht2pos hs1pos rBu r9u
    obtain ⟨c, hc⟩ := pm12w3bOrthoParallel_p35 (pm12w3bNe0Coe_p35 hax0) hW hU
      (by rw [dotProduct_comm]; exact hpin) (pm12w3bNe0Coe_p35 hw0)
    have hV : u = c • w := by
      refine pm12w3bCoeInj_p35 ?_
      rw [hc]; rfl
    exact pm12w3bColinKill_p35 hw0
      ((collinear3_iff_smul (v := (0:V3)) (w := w) (w1 := u) hw0).mpr
        ⟨c, by simpa [sub_zero] using hV⟩)
      hw2 hwa hu2 hua (by rw [dist_comm]; exact hdg)
      (by rw [dist_comm]; exact ed)

/-! ### The slot-shaped capstone -/

/-- (pm12-w3b) **THE `hR3axis` SLOT CLOSURE** (conclusion VERBATIM): no
`k = 6, d = 3` arc projection lies on the dart axis.  Premises beyond the
slot's own four orthogonality facts: the minimal `k = 6, d = 3`
configuration face — the dart axis, the in-plane diagonal endpoints, the
four lifts with nonnegative heights, the annulus bands, the six chord
floors with the `z2→u` / `y2→w` ceilings, the four jump floors, and the
dart half-space readings at ring points (each a `pmCrossGeDart_p35`
instance).  The four degenerate cases dispatch to the two axis-kill normal
forms via the σ-rename. -/
theorem pm12w3bR3axis_p35 {ax u w y1 y2 z1 z2 y1' y2' z1' z2' : V3}
    {t1 t2 s1 s2 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1o : (y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy2o : (y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hz1o : (z1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hz2o : (z2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax) (hy2 : y2 = y2' + t2 • ax)
    (hz1 : z1 = z1' + s1 • ax) (hz2 : z2 = z2' + s2 • ax)
    (ht1 : (0:ℝ) ≤ t1) (ht2 : (0:ℝ) ≤ t2) (hs1 : (0:ℝ) ≤ s1) (hs2 : (0:ℝ) ≤ s2)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hy12 : (2:ℝ) ≤ ‖y1‖) (hy1a : ‖y1‖ ≤ 2 * h0)
    (hy22 : (2:ℝ) ≤ ‖y2‖) (hy2a : ‖y2‖ ≤ 2 * h0)
    (hz12 : (2:ℝ) ≤ ‖z1‖) (hz1a : ‖z1‖ ≤ 2 * h0)
    (hz22 : (2:ℝ) ≤ ‖z2‖) (hz2a : ‖z2‖ ≤ 2 * h0)
    (hdg : (2:ℝ) ≤ dist u w) (ed : dist u w ≤ cstab)
    (gA : (2:ℝ) ≤ dist u y1) (gB : (2:ℝ) ≤ dist y1 y2)
    (gC : (2:ℝ) ≤ dist y2 w) (gD : (2:ℝ) ≤ dist w z1)
    (gE : (2:ℝ) ≤ dist z1 z2) (gF : (2:ℝ) ≤ dist z2 u)
    (leC : dist y2 w ≤ cstab) (leF : dist z2 u ≤ cstab)
    (j1 : (2:ℝ) ≤ dist u y2) (j2 : (2:ℝ) ≤ dist w z2)
    (j3 : (2:ℝ) ≤ dist w y1) (j4 : (2:ℝ) ≤ dist u z1)
    (r6w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r6z1 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z1 : V3) : Fin 3 → ℝ))
    (r6z2 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z2 : V3) : Fin 3 → ℝ))
    (r9u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((z1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (r9y1 : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((z1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r9y2 : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((z1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y2 : V3) : Fin 3 → ℝ))
    (r10y1 : (0:ℝ) ≤ (crossProduct ((z1 : V3) : Fin 3 → ℝ)
        ((z2 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r11w : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r11y1 : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r12z1 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((y2 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z1 : V3) : Fin 3 → ℝ))
    (r12z2 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((y2 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z2 : V3) : Fin 3 → ℝ))
    (rBu : (0:ℝ) ≤ (crossProduct ((y2 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (rBz1 : (0:ℝ) ≤ (crossProduct ((y2 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z1 : V3) : Fin 3 → ℝ))
    (rBz2 : (0:ℝ) ≤ (crossProduct ((y2 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z2 : V3) : Fin 3 → ℝ))
    (rEy2 : (0:ℝ) ≤ (crossProduct ((z1 : V3) : Fin 3 → ℝ)
        ((z2 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y2 : V3) : Fin 3 → ℝ))
    (rFy2 : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y2 : V3) : Fin 3 → ℝ))
    (rFw : (0:ℝ) ≤ (crossProduct ((z2 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ)) :
    y1' ≠ (0:V3) ∧ y2' ≠ (0:V3) ∧ z1' ≠ (0:V3) ∧ z2' ≠ (0:V3) := by
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · -- y1' = 0: normal form I, identity frame
    exact pm12w3bAxis1Kill_p35 hax0 hu0 hw0 hU hW hy1o hy2o hz1o hz2o
      hy1 hy2 hz1 hz2 hz ht1 ht2 hs1 hs2 hu2 hua hw2 hwa hy12
      hz12 hz1a hz22 hz2a hdg ed gD gE gF leF j4
      r6w r6z1 r6z2 r9u r9y1 r10y1 r11w r11y1
  · -- y2' = 0: normal form II, identity frame
    exact pm12w3bAxis2Kill_p35 hax0 hu0 hw0 hU hW hy1o hy2o hz1o hz2o
      hy1 hy2 hz1 hz2 hz ht1 ht2 hs1 hs2 hu2 hua hw2 hwa hy22
      hz12 hz1a hz22 hz2a hdg ed gD gE gF j2
      rBu rBz1 rBz2 r9u rEy2 rFy2 rFw
  · -- z1' = 0: normal form I, σ-rename (u↔w, first arc ↔ second arc)
    exact pm12w3bAxis1Kill_p35 (ax := ax) (u := w) (w := u) (y1 := z1)
      (y2 := z2) (z1 := y1) (z2 := y2) (y1' := z1') (y2' := z2')
      (z1' := y1') (z2' := y2') (t1 := s1) (t2 := s2) (s1 := t1) (s2 := t2)
      hax0 hw0 hu0 hW hU hz1o hz2o hy1o hy2o hz1 hz2 hy1 hy2 hz
      hs1 hs2 ht1 ht2 hw2 hwa hu2 hua hz12
      hy12 hy1a hy22 hy2a (by rw [dist_comm]; exact hdg)
      (by rw [dist_comm]; exact ed) gA gB gC leC j3
      r9u r9y1 r9y2 r6w r6z1 r12z1 rBu rBz1
  · -- z2' = 0: normal form II, σ-rename
    exact pm12w3bAxis2Kill_p35 (ax := ax) (u := w) (w := u) (y1 := z1)
      (y2 := z2) (z1 := y1) (z2 := y2) (y1' := z1') (y2' := z2')
      (z1' := y1') (z2' := y2') (t1 := s1) (t2 := s2) (s1 := t1) (s2 := t2)
      hax0 hw0 hu0 hW hU hz1o hz2o hy1o hy2o hz1 hz2 hy1 hy2 hz
      hs1 hs2 ht1 ht2 hw2 hwa hu2 hua hz22
      hy12 hy1a hy22 hy2a (by rw [dist_comm]; exact hdg)
      (by rw [dist_comm]; exact ed) gA gB gC j1
      r11w r11y1 rFy2 r6w r12z2 rBz2 rBu
/-! ## planemiss12 W3c rungs (pm12-w3c, 2026-10-28)

Closing wave for the two G6 slots of `pm12HrootTree_p35` (`hG6k5` and
`hG6k6d2`).  The W2a blueprint sized these as 150-350-line squeezed case
trees; the re-derivation found a UNIFORM INSTANT KILL that supersedes the
trees: the off-plane slot witness `xm` (the two-step-arc midpoint handed
over by the G6 dispatch) is always ring-ADJACENT to one of the two in-plane
diagonal endpoints `z in {u, w}`, and the two ring darts flanking `z` read
OPPOSITE signed multiples of the SAME scalar triple product
`det[z, z', ax]` at the other endpoint `z'`:

* the low flank dart reads `t_low * det[z, z', ax] >= 0` (its projection
  height is only `>= 0` — no case split needed);
* the high flank dart (the one with the witness as its head) reads
  `-t_xm * det[z, z', ax] >= 0` with the STRICT height `t_xm > 0` (the
  witness is off the dart plane and the half-space heights are
  nonnegative), forcing `det[z, z', ax] <= 0`;

so `det[z, z', ax] = 0`, the T1 parallelism lemma makes the diagonal pair
`u, w` parallel, and the annulus squeeze (`2 <= norms <= 2*h0`,
`2 <= dist u w <= cstab` on the scsDiag pair) kills both ray directions:
same-ray pairs die by `pmNotSameRay_p35`, opposite rays force
`dist u w = |u| + |w| >= 4 > cstab`.  The three-case trees of W2a
§3.1/§3.2 (sandwich kills, azimuth windows, `theta(v4)` pins, the gap-2
midpoint-projection squeeze) are never reached.

Pieces:
* `pm12w3cDartRead_p35` — the master dart-reading expansion: splitting both
  dart endpoints along the axis (`a = a' + s*ax`, `b = b' + t*ax`), the
  reading at an axis-orthogonal point `x` collapses to
  `s * (ax ⬝ b' × x) - t * (a' ⬝ x × ax)` (the `a' ⬝ b' × x` term dies by
  the W2a T0 triple product, the `ax ⬝ ax × x` term by `dot_cross_self`,
  and the mixed terms rotate onto the dets by cyclicity).
* `pm12w3cOrthoParallel_p35` (T1) — two nonzero axis-orthogonal vectors
  with vanishing triple product are parallel (the pairwise cross-ratio
  identities `(x_i y_j - x_j y_i) * |ax|^2 = det * ax_k` from the T0-style
  coordinate expansion, then pick a nonzero coordinate of `x`).
* `pm12w3cSandwich_p35` (T2, annulus squeeze form) — parallel annulus
  points at chord in `[2, cstab]` are impossible.
* `pm12w3cSlotKill_p35` — the packaged instant kill (flank readings + T1 +
  T2), stated once and consumed by both slot theorems in both
  orientations.
* `pm12w3cG6k5_p35` / `pm12w3cG6k6d2_p35` — the slot-shaped theorems
  (conclusion = the `hG6k5` / `hG6k6d2` conjunct of `pm12HrootTree_p35`
  verbatim; extra premises = the hroot face plus the gap branch).

All pieces are new lemmas with zero `sorry`; the W1/W2a/W2b kits and the
residual root `pmPlaneCrowding_p35` are untouched. -/

/-- (pm12 W3c) **THE MASTER DART-READING EXPANSION**: with both dart
endpoints split along the axis, the reading at an axis-orthogonal point is
the height-weighted difference of two dets. -/
theorem pm12w3cDartRead_p35 {ax a b x a' b' : Fin 3 → ℝ} {s t : ℝ}
    (hax0 : ax ≠ 0) (ha : a = a' + s • ax) (hb : b = b' + t • ax)
    (ha' : a' ⬝ᵥ ax = 0) (hb' : b' ⬝ᵥ ax = 0) (hx : x ⬝ᵥ ax = 0) :
    a ⬝ᵥ crossProduct b x
      = s * (ax ⬝ᵥ crossProduct b' x) - t * (a' ⬝ᵥ crossProduct x ax) := by
  have hT0 : a' ⬝ᵥ crossProduct b' x = 0 :=
    pm12OrthoTriple_p35 hax0 ha' hb' hx
  have hself : ax ⬝ᵥ crossProduct ax x = 0 := dot_self_cross ax x
  have hmix1 : a' ⬝ᵥ crossProduct ax x = -(a' ⬝ᵥ crossProduct x ax) := by
    rw [dotProduct_comm,
      show crossProduct ax x = -(crossProduct x ax) from (cross_anticomm x ax).symm,
      pmDotNegL_p35, dotProduct_comm]
  have hmix2 : ax ⬝ᵥ crossProduct b' x = b' ⬝ᵥ crossProduct x ax := by
    rw [dotProduct_comm, pmDetCyc_p35 b' x ax, dotProduct_comm]
  have hT0c : (crossProduct b' x) ⬝ᵥ a' = 0 := by
    rw [dotProduct_comm]; exact hT0
  have hmix1c : (crossProduct ax x) ⬝ᵥ a' = -(crossProduct x ax ⬝ᵥ a') := by
    rw [dotProduct_comm (crossProduct ax x) a', dotProduct_comm (crossProduct x ax) a']
    exact hmix1
  have hmix2c : (crossProduct b' x) ⬝ᵥ ax = b' ⬝ᵥ crossProduct x ax := by
    rw [dotProduct_comm (crossProduct b' x) ax]; exact hmix2
  have hselfc : (crossProduct ax x) ⬝ᵥ ax = 0 := by
    rw [dotProduct_comm]; exact hself
  rw [ha, hb]
  simp only [pmCrossAddL_p35, pmCrossSmulL_p35, pmDotAddL_p35, pmDotAddR_p35,
    pmDotSmulL_p35, pmDotSmulR_p35, dotProduct_comm, hT0, hT0c, hmix1,
    hmix1c, hmix2, hmix2c, hself, hselfc]
  ring

/-- (pm12 W3c, T1) **Orthogonal parallelism**: two nonzero axis-orthogonal
vectors with vanishing scalar triple product are parallel. -/
private theorem pm12w3cOrthoParallel_p35 {ax x y : Fin 3 → ℝ}
    (hax0 : ax ≠ 0) (hx0 : x ≠ 0) (hx : x ⬝ᵥ ax = 0) (hy : y ⬝ᵥ ax = 0)
    (hdet : (crossProduct x y) ⬝ᵥ ax = 0) :
    ∃ c : ℝ, y = c • x := by
  have hxe : x 0 * ax 0 + x 1 * ax 1 + x 2 * ax 2 = 0 := by
    have h := hx
    simp [dotProduct, Fin.sum_univ_three] at h
    linarith
  have hye : y 0 * ax 0 + y 1 * ax 1 + y 2 * ax 2 = 0 := by
    have h := hy
    simp [dotProduct, Fin.sum_univ_three] at h
    linarith
  have hdeX : (crossProduct x y) ⬝ᵥ ax
      = (x 1 * y 2 - x 2 * y 1) * ax 0 + (x 2 * y 0 - x 0 * y 2) * ax 1
        + (x 0 * y 1 - x 1 * y 0) * ax 2 := by
    rw [cross_apply]
    simp [dotProduct, Fin.sum_univ_three, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  have hde : (x 1 * y 2 - x 2 * y 1) * ax 0 + (x 2 * y 0 - x 0 * y 2) * ax 1
      + (x 0 * y 1 - x 1 * y 0) * ax 2 = 0 := by
    rw [← hdeX]
    exact hdet
  -- the pairwise cross-ratio identities (expanded, atom-linear form)
  have rE : x 1 * y 2 * ax 1 - x 2 * y 1 * ax 1
      = x 2 * y 0 * ax 0 - x 0 * y 2 * ax 0 := by
    have h1 : x 0 * y 2 * ax 0 = -(x 1 * y 2 * ax 1) - x 2 * y 2 * ax 2 := by
      linear_combination hxe * y 2
    have h2 : x 2 * y 0 * ax 0 = -(x 2 * y 1 * ax 1) - x 2 * y 2 * ax 2 := by
      linear_combination hye * x 2
    linarith
  have rC : x 0 * y 1 * ax 1 - x 1 * y 0 * ax 1
      = x 2 * y 0 * ax 2 - x 0 * y 2 * ax 2 := by
    have h1 : x 0 * y 0 * ax 0 + x 1 * y 0 * ax 1 + x 2 * y 0 * ax 2 = 0 := by
      linear_combination hxe * y 0
    have h2 : x 0 * y 0 * ax 0 + x 0 * y 1 * ax 1 + x 0 * y 2 * ax 2 = 0 := by
      linear_combination hye * x 0
    linarith
  have rD : x 0 * y 1 * ax 0 - x 1 * y 0 * ax 0
      = x 1 * y 2 * ax 2 - x 2 * y 1 * ax 2 := by
    have h1 : x 0 * y 1 * ax 0 + x 1 * y 1 * ax 1 + x 2 * y 1 * ax 2 = 0 := by
      linear_combination hxe * y 1
    have h2 : x 1 * y 0 * ax 0 + x 1 * y 1 * ax 1 + x 1 * y 2 * ax 2 = 0 := by
      linear_combination hye * x 1
    linarith
  have hS : (0:ℝ) < ax 0 * ax 0 + ax 1 * ax 1 + ax 2 * ax 2 := by
    have h0 : (0:ℝ) ≤ ax 0 * ax 0 := mul_self_nonneg (ax 0)
    have h1 : (0:ℝ) ≤ ax 1 * ax 1 := mul_self_nonneg (ax 1)
    have h2 : (0:ℝ) ≤ ax 2 * ax 2 := mul_self_nonneg (ax 2)
    by_contra hle
    push_neg at hle
    have ha0 : ax 0 = 0 := mul_self_eq_zero.mp (by linarith)
    have ha1 : ax 1 = 0 := mul_self_eq_zero.mp (by linarith)
    have ha2 : ax 2 = 0 := mul_self_eq_zero.mp (by linarith)
    exact hax0 (by funext i; fin_cases i <;> simp [ha0, ha1, ha2])
  have hSne : ax 0 * ax 0 + ax 1 * ax 1 + ax 2 * ax 2 ≠ 0 := ne_of_gt hS
  have key0 : (x 1 * y 2 - x 2 * y 1) * (ax 0 * ax 0 + ax 1 * ax 1
      + ax 2 * ax 2) = 0 := by
    linear_combination hde * ax 0 + rE * ax 1 - rD * ax 2
  have key1 : (x 2 * y 0 - x 0 * y 2) * (ax 0 * ax 0 + ax 1 * ax 1
      + ax 2 * ax 2) = 0 := by
    linear_combination hde * ax 1 - rE * ax 0 - rC * ax 2
  have key2 : (x 0 * y 1 - x 1 * y 0) * (ax 0 * ax 0 + ax 1 * ax 1
      + ax 2 * ax 2) = 0 := by
    linear_combination hde * ax 2 + rD * ax 0 + rC * ax 1
  have e01 : x 0 * y 1 = x 1 * y 0 :=
    mul_right_cancel₀ (b := ax 0 * ax 0 + ax 1 * ax 1 + ax 2 * ax 2) hSne
      (by linear_combination key2)
  have e02 : x 0 * y 2 = x 2 * y 0 :=
    mul_right_cancel₀ (b := ax 0 * ax 0 + ax 1 * ax 1 + ax 2 * ax 2) hSne
      (by linear_combination -key1)
  have e12 : x 1 * y 2 = x 2 * y 1 :=
    mul_right_cancel₀ (b := ax 0 * ax 0 + ax 1 * ax 1 + ax 2 * ax 2) hSne
      (by linear_combination key0)
  by_cases hx0z : x 0 = 0
  · by_cases hx1z : x 1 = 0
    · have hx2n : x 2 ≠ 0 := by
        intro hc
        exact hx0 (by funext i; fin_cases i <;> simp [hc, hx0z, hx1z])
      have ey0 : y 0 = 0 := by
        have h : x 2 * y 0 = 0 := by rw [← e02, hx0z, zero_mul]
        rcases mul_eq_zero.mp h with hz | hy
        · exact absurd hz hx2n
        · exact hy
      have ey1 : y 1 = 0 := by
        have h : x 2 * y 1 = 0 := by rw [← e12, hx1z, zero_mul]
        rcases mul_eq_zero.mp h with hz | hy
        · exact absurd hz hx2n
        · exact hy
      refine ⟨y 2 / x 2, ?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [hx0z, ey0]
      · simp [hx1z, ey1]
      · show y 2 = y 2 / x 2 * x 2
        field_simp
    · have hx1n : x 1 ≠ 0 := hx1z
      have ey0 : y 0 = 0 := by
        have h : x 1 * y 0 = 0 := by rw [← e01, hx0z, zero_mul]
        rcases mul_eq_zero.mp h with hz | hy
        · exact absurd hz hx1n
        · exact hy
      refine ⟨y 1 / x 1, ?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [hx0z, ey0]
      · show y 1 = y 1 / x 1 * x 1
        field_simp
      · show y 2 = y 1 / x 1 * x 2
        field_simp
        rw [mul_comm (y 2) (x 1), mul_comm (y 1) (x 2)]
        exact e12
  · have hx0n : x 0 ≠ 0 := hx0z
    refine ⟨y 0 / x 0, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · show y 0 = y 0 / x 0 * x 0
      field_simp
    · show y 1 = y 0 / x 0 * x 1
      field_simp
      rw [mul_comm (y 1) (x 0), mul_comm (y 0) (x 1)]
      exact e01
    · show y 2 = y 0 / x 0 * x 2
      field_simp
      rw [mul_comm (y 2) (x 0), mul_comm (y 0) (x 2)]
      exact e02

/-- (pm12 W3c) A strictly-between-`0` and `π` angle has cosine strictly
between `-1` and `1`. -/
private theorem pm12w3cCosMidLo_p35 {z : ℝ} (h0 : 0 < z) (hp : z < Real.pi) :
    -1 < Real.cos z ∧ Real.cos z < 1 := by
  have h1 : Real.cos Real.pi < Real.cos z :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt h0) (le_refl _) hp
  have h2 : Real.cos z < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl _) (le_of_lt hp) h0
  rw [Real.cos_pi] at h1
  rw [Real.cos_zero] at h2
  exact ⟨by linarith, by linarith⟩

/-- (pm12 W3c) A strictly-between-`π` and `2π` angle has cosine strictly
between `-1` and `1`. -/
private theorem pm12w3cCosMidHi_p35 {z : ℝ} (hp : Real.pi < z) (h2 : z < 2 * Real.pi) :
    -1 < Real.cos z ∧ Real.cos z < 1 := by
  have hz0 : (0:ℝ) < 2 * Real.pi - z := by linarith
  have hzp : 2 * Real.pi - z < Real.pi := by linarith
  have hcos : Real.cos (2 * Real.pi - z) = Real.cos z := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  obtain ⟨h1, h2'⟩ := pm12w3cCosMidLo_p35 hz0 hzp
  constructor
  · rw [← hcos]
    exact h1
  · rw [← hcos]
    exact h2'

/-- (pm12 W3c) A point on the opposite ray has azimuthal cosine `-1`. -/
private theorem pm12w3cCosM1_p35 {ax x y : V3} {c : ℝ}
    (hax0 : ax ≠ (0:V3)) (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (hX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hncx : ¬ Collinear3 0 ax x) (hncy : ¬ Collinear3 0 ax y)
    (hpar : y = c • x) (hcn : c < 0) :
    Real.cos (azim 0 ax x y) = -1 := by
  have hny : ‖y‖ = (-c) * ‖x‖ := by
    rw [hpar, norm_smul, Real.norm_eq_abs, abs_of_neg hcn]
  have hcf : ((y : V3) : Fin 3 → ℝ) = c • ((x : V3) : Fin 3 → ℝ) := by rw [hpar]; rfl
  have hcosid : Real.cos (azim 0 ax x y) * (‖x‖ * ‖y‖)
      = ((x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) :=
    pmAzimOrthoCos_p35 hax0 hx0 hy0 hncx hncy hX hY
  have hpos : (0:ℝ) < ‖x‖ * ‖y‖ :=
    mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
  have hsq : ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) = ‖x‖ * ‖x‖ := by
    rw [← sq, pmNormSqDot_p35]
  have h1 : Real.cos (azim 0 ax x y) * (‖x‖ * ‖y‖) = -(1:ℝ) * (‖x‖ * ‖y‖) := by
    rw [hcosid, hcf, pmDotSmulR_p35, hsq, hny]
    ring
  exact mul_right_cancel₀ (b := ‖x‖ * ‖y‖) (ne_of_gt hpos)
    (by rw [h1])

/-- (pm12 W3c) **Sign-to-azimuth, upper**: a nonnegative cross-sign puts the
target in the closed first half-turn. -/
theorem pm12w3cAzLe_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (hX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd2 : (2:ℝ) ≤ dist x y)
    (hsign : (0:ℝ) ≤ (crossProduct (x : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ
      (ax : Fin 3 → ℝ)) :
    azim 0 ax x y ≤ Real.pi := by
  have hncx := pmAxisOrthoNC_p35 hax0 hx0 hX
  have hncy := pmAxisOrthoNC_p35 hax0 hy0 hY
  have hxf : ((x : Fin 3 → ℝ)) ≠ 0 := fun h => hx0 (pmOfLpEqZero_p35 h)
  have hyf : ((y : Fin 3 → ℝ)) ≠ 0 := fun h => hy0 (pmOfLpEqZero_p35 h)
  have hax0f : ((ax : Fin 3 → ℝ)) ≠ 0 := fun h => hax0 (pmOfLpEqZero_p35 h)
  by_cases hz : (crossProduct (x : Fin 3 → ℝ) (y : Fin 3 → ℝ) ⬝ᵥ
      (ax : Fin 3 → ℝ)) = 0
  · -- degenerate: x, y parallel (T1), then read off the azimuth
    obtain ⟨c, hc⟩ := pm12w3cOrthoParallel_p35 hax0f hxf hX hY hz
    have hcoe : ((y - c • x : V3) : Fin 3 → ℝ) = 0 := by
      rw [show ((y - c • x : V3) : Fin 3 → ℝ)
          = (y : Fin 3 → ℝ) - c • (x : Fin 3 → ℝ) from rfl, hc, sub_self]
    have hpar : y = c • x := sub_eq_zero.mp (pmOfLpEqZero_p35 hcoe)
    rcases lt_or_ge c 0 with hcn | hcp
    · -- opposite rays: azimuth = pi (cos = -1)
      have hneg := pm12w3cCosM1_p35 hax0 hx0 hy0 hX hY hncx hncy hpar hcn
      rcases lt_or_ge (Real.pi) (azim 0 ax x y) with hlt | hle
      · exact absurd (show False by
          obtain ⟨hm1, -⟩ := pm12w3cCosMidHi_p35 hlt (azim_lt_two_pi 0 ax x y)
          rw [hneg] at hm1
          linarith) False.elim
      · exact hle
    · -- same closed ray: chord >= 2 excludes it outright
      exact absurd (pmNotSameRay_p35 hy2 hya hx2 hxa hcp (by simpa [sub_zero] using hpar)
        (by rw [dist_comm]; exact hd2)) (fun hf => hf)
  · exact (pmAzimOrthoSideGt_p35 hx0 hy0 hncx hncy
      (lt_of_le_of_ne hsign (fun h => hz h.symm))).2.le

/-- (pm12 W3c) **Sign-to-azimuth, lower**: a nonpositive cross-sign puts the
target in the closed second half-turn. -/
theorem pm12w3cAzGe_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (hX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd2 : (2:ℝ) ≤ dist x y)
    (hsign : (crossProduct (x : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ (ax : Fin 3 → ℝ)
      ≤ 0) :
    Real.pi ≤ azim 0 ax x y := by
  have hncx := pmAxisOrthoNC_p35 hax0 hx0 hX
  have hncy := pmAxisOrthoNC_p35 hax0 hy0 hY
  have hxf : ((x : Fin 3 → ℝ)) ≠ 0 := fun h => hx0 (pmOfLpEqZero_p35 h)
  have hyf : ((y : Fin 3 → ℝ)) ≠ 0 := fun h => hy0 (pmOfLpEqZero_p35 h)
  have hax0f : ((ax : Fin 3 → ℝ)) ≠ 0 := fun h => hax0 (pmOfLpEqZero_p35 h)
  by_cases hz : (crossProduct (x : Fin 3 → ℝ) (y : Fin 3 → ℝ) ⬝ᵥ
      (ax : Fin 3 → ℝ)) = 0
  · -- degenerate: x, y parallel (T1), then read off the azimuth
    obtain ⟨c, hc⟩ := pm12w3cOrthoParallel_p35 hax0f hxf hX hY hz
    have hcoe : ((y - c • x : V3) : Fin 3 → ℝ) = 0 := by
      rw [show ((y - c • x : V3) : Fin 3 → ℝ)
          = (y : Fin 3 → ℝ) - c • (x : Fin 3 → ℝ) from rfl, hc, sub_self]
    have hpar : y = c • x := sub_eq_zero.mp (pmOfLpEqZero_p35 hcoe)
    rcases lt_or_ge c 0 with hcn | hcp
    · -- opposite rays: azimuth = pi (cos = -1)
      have hneg := pm12w3cCosM1_p35 hax0 hx0 hy0 hX hY hncx hncy hpar hcn
      rcases lt_or_ge (azim 0 ax x y) (Real.pi) with hle | hgt
      · exact absurd (show False by
          have hne : azim 0 ax x y ≠ 0 :=
            pmOrthoTriAzimNe0_p35 hax0 hx0 hy0 hncx hncy hX hY hx2 hxa hy2 hya hd2
          obtain ⟨hm1, -⟩ := pm12w3cCosMidLo_p35
            (lt_of_le_of_ne (azim_nonneg 0 ax x y) (Ne.symm hne)) hle
          rw [hneg] at hm1
          linarith) False.elim
      · exact hgt
    · -- same closed ray: chord >= 2 excludes it outright
      exact absurd (pmNotSameRay_p35 hy2 hya hx2 hxa hcp (by simpa [sub_zero] using hpar)
        (by rw [dist_comm]; exact hd2)) (fun hf => hf)
  · exact (pmAzimOrthoSideLt_p35 hx0 hy0 hncx hncy
      (lt_of_le_of_ne hsign (fun h => hz h))).1.le

/-! ### W3c numeric window constants and the pair-window squeeze -/

/-- (pm12 W3c) `alpha` is positive and its cosine is the window fraction. -/
theorem pm12w3cAlphaCos_p35 :
    Real.cos (Real.arccos (2719 / 3969)) = 2719 / 3969 :=
  Real.cos_arccos (by norm_num) (by norm_num)
/-- (pm12 W3c) `alpha`, the minimal azimuthal step `arccos(2719/3969)`, is at
most a third of the half turn. -/
private theorem pm12w3cAlphaLePi3_p35 :
    Real.arccos (2719 / 3969) ≤ Real.pi / 3 := by
  by_contra hgt
  push_neg at hgt
  have hmono := pmOrthoTriCosMono_p35 (x := Real.pi / 3)
    (y := Real.arccos (2719 / 3969)) (by linarith [Real.pi_pos]) (le_of_lt hgt)
    (Real.arccos_le_pi _)
  rw [Real.cos_pi_div_three, pm12w3cAlphaCos_p35] at hmono
  norm_num at hmono


/-- (pm12 W3c) **The window constant**: `beta = arccos(-10601/80000)` is
strictly below three minimal steps `3 * alpha`. -/
theorem pm12w3cBetaLt3Alpha_p35 :
    Real.arccos (-(10601 / 80000)) < 3 * Real.arccos (2719 / 3969) := by
  have h3le : 3 * Real.arccos (2719 / 3969) ≤ Real.pi := by
    have h1 := pm12w3cAlphaLePi3_p35
    have hpi : (0:ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have h2 : (2:ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 := by ring
    have h3 : Real.pi - Real.pi / 3 = 2 * Real.pi / 3 := by ring
    linarith
  have hA : Real.arccos (2719 / 3969) = Real.arccos (2719 / 3969) := rfl
  have hcos3 : Real.cos (3 * Real.arccos (2719 / 3969))
      = 4 * (2719 / 3969) ^ 3 - 3 * (2719 / 3969) := by
    have h := Real.cos_add (2 * Real.arccos (2719 / 3969))
      (Real.arccos (2719 / 3969))
    rw [show (2:ℝ) * Real.arccos (2719 / 3969) + Real.arccos (2719 / 3969)
        = 3 * Real.arccos (2719 / 3969) from by ring, Real.cos_two_mul,
      Real.sin_two_mul, pm12w3cAlphaCos_p35] at h
    have hsq2 : Real.sin (Real.arccos (2719 / 3969)) ^ 2
        = 1 - (2719 / 3969) ^ 2 := by
      have ht := Real.sin_sq_add_cos_sq (Real.arccos (2719 / 3969))
      rw [pm12w3cAlphaCos_p35] at ht
      linarith
    linear_combination h - (2 * (2719 / 3969)) * hsq2
  rcases le_or_gt (3 * Real.arccos (2719 / 3969))
      (Real.arccos (-(10601 / 80000))) with hge | hlt
  · have hmono := pmOrthoTriCosMono_p35 (x := 3 * Real.arccos (2719 / 3969))
      (by linarith [Real.arccos_nonneg (2719 / 3969)]) hge
      (Real.arccos_le_pi _)
    have hbc : Real.cos (Real.arccos (-(10601 / 80000))) = -(10601 / 80000) :=
      Real.cos_arccos (show (-1:ℝ) ≤ -(10601 / 80000) by norm_num)
        (show -(10601 / 80000) ≤ 1 by norm_num)
    rw [hbc, hcos3] at hmono
    norm_num at hmono
  · exact hlt

end Kepler.Text
