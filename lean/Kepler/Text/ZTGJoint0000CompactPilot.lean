/-
Kepler.Text.ZTGJoint0000CompactPilot -- **compact (radical-free, division-free)
numerators** of the six `ztgDihY2_y*` dihedral second derivatives, of the
`g4dDDihY1` first-derivative factor, and their identities with the closed
forms of `ZTGJoint0000MainSecond` / `ZTGJoint0000DihSecond`.

Lane `ztg-0000-compact-pilot-w1` (2026-12-01).  Pilot slot 6, box
`ztgBox 0 0 0 0` (the `nliRestZTGIJCF4_0_0_0_0` main branch).

## Normal form

Every `ztgDihY2_yk` is an odd power of `sqrt (deltaY)`, so multiplying by
`sqrt (deltaY)` clears every radical.  The identities below put each slot in
the shape already used by the w1 legacy kit (`ZTGJoint0000SignPilot`):

    ztgDihY2_yk a = 2 a1 sqrt(D) * ztgCNk (a_i^2) / (D^2 * V^2)

with `V` the relevant `upsX` factor (no `V` for `k = 4`) and `ztgCNk` a
**polynomial** in `x_i = a_i^2`: no `Real.sqrt`, no division.  These are the
numerators a `HullTreeC` / `checkPosTMHullC` certificate can consume
(`TMParams.empty`, every leaf a kernel `decide`).

`ztgSignN1` / `ztgDihY2_y1_compact` / `ztgDihY2_y1_nonpos_of_signN1` are the
w1 legacy slot-1 kit copied verbatim from `lean/legacy/Kepler/Text/
ZTGJoint0000SignPilot.lean` (that module is outside the build cone; the
statements and proofs are unchanged).

No `sorry` / `axiom` / `native_decide`; audited at the tail.

## Provenance

The numerators were derived offline (`build_poly.py`, exact rational
arithmetic) and verified against the closed forms at 60 dps in mpmath
(`verify_all.py`: 24/24 group ratios = 1 to 1.9e-60).  Node counts and the
certificate-cost measurement are in the lane `DELIVERY.md`.
-/
import Kepler.Nli.Kernels.Ztg.ZTGJoint0000MainSecond

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace Kepler.Text

open Kepler.NliBanksZTGIJCF4Route

/-- Compact numerator of `ztgDihY2_y2`. -/
noncomputable def ztgCN2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let D := deltaX x1 x2 x3 x4 x5 x6
  let P := g4dDX3 x1 x2 x3 x4 x5 x6
  let U := upsX x1 x2 x6
  let S := -x4 + x5 + x6
  let T := x1 + x6 - x2
  let R := g4dDX2 x1 x2 x3 x4 x5 x6
  U * (-(D * P) - 2 * x2 * D * S + x2 * R * P) + 4 * x2 * D * P * T

theorem ztgDihY2_y2_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6)
    (hu : 0 < upsX (a1 * a1) (a2 * a2) (a6 * a6)) :
    ztgDihY2_y2 a1 a2 a3 a4 a5 a6 =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
        ztgCN2 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) /
        ((deltaY a1 a2 a3 a4 a5 a6) ^ 2 * (upsX (a1 * a1) (a2 * a2) (a6 * a6)) ^ 2) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hApos : 0 < Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := Real.sqrt_pos.mpr hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hs2 : (Real.sqrt (deltaY a1 a2 a3 a4 a5 a6)) ^ 2 = deltaY a1 a2 a3 a4 a5 a6 :=
    Real.sq_sqrt hd.le
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hu' : 0 < upsX (a1 ^ 2) (a2 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hu
  have hspos' : 0 < Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) :=
    Real.sqrt_pos.mpr hD'
  have hs2' : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) :=
    Real.sq_sqrt hD'.le
  have hs3 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) by ring, hs2']
  have hs4 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) ^ 2 := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      ((Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2) ^ 2 by ring,
      hs2']
  simp only [deltaY] at hA hs2 hspos
  simp only [ztgDihY2_y2, ztgDihX2_x2, g4dDihX2, ztgCN2, deltaY]
  rw [hA]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  simp only [hs2', hs3, hs4]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  ring


/-- Compact numerator of `ztgDihY2_y3`. -/
noncomputable def ztgCN3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let D := deltaX x1 x2 x3 x4 x5 x6
  let P := g4dDX2 x1 x2 x3 x4 x5 x6
  let U := upsX x1 x3 x5
  let S := -x4 + x5 + x6
  let T := x1 + x5 - x3
  let R := g4dDX3 x1 x2 x3 x4 x5 x6
  U * (-(D * P) - 2 * x3 * D * S + x3 * R * P) + 4 * x3 * D * P * T

theorem ztgDihY2_y3_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6)
    (hu : 0 < upsX (a1 * a1) (a3 * a3) (a5 * a5)) :
    ztgDihY2_y3 a1 a2 a3 a4 a5 a6 =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
        ztgCN3 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) /
        ((deltaY a1 a2 a3 a4 a5 a6) ^ 2 * (upsX (a1 * a1) (a3 * a3) (a5 * a5)) ^ 2) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hApos : 0 < Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := Real.sqrt_pos.mpr hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hs2 : (Real.sqrt (deltaY a1 a2 a3 a4 a5 a6)) ^ 2 = deltaY a1 a2 a3 a4 a5 a6 :=
    Real.sq_sqrt hd.le
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hu' : 0 < upsX (a1 ^ 2) (a3 ^ 2) (a5 ^ 2) := by
    simpa only [pow_two] using hu
  have hspos' : 0 < Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) :=
    Real.sqrt_pos.mpr hD'
  have hs2' : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) :=
    Real.sq_sqrt hD'.le
  have hs3 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) by ring, hs2']
  have hs4 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) ^ 2 := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      ((Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2) ^ 2 by ring,
      hs2']
  simp only [deltaY] at hA hs2 hspos
  simp only [ztgDihY2_y3, ztgDihX2_x3, g4dDihX3, ztgCN3, deltaY]
  rw [hA]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  simp only [hs2', hs3, hs4]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  ring


/-- Compact numerator of `ztgDihY2_y5`. -/
noncomputable def ztgCN5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let D := deltaX x1 x2 x3 x4 x5 x6
  let P := g4dDX6 x1 x2 x3 x4 x5 x6
  let U := upsX x1 x3 x5
  let S := x2 + x3 - x4
  let T := x1 + x3 - x5
  let R := deltaX5 x1 x2 x3 x4 x5 x6
  U * (-(D * P) - 2 * x5 * D * S + x5 * R * P) + 4 * x5 * D * P * T

theorem ztgDihY2_y5_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6)
    (hu : 0 < upsX (a1 * a1) (a3 * a3) (a5 * a5)) :
    ztgDihY2_y5 a1 a2 a3 a4 a5 a6 =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
        ztgCN5 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) /
        ((deltaY a1 a2 a3 a4 a5 a6) ^ 2 * (upsX (a1 * a1) (a3 * a3) (a5 * a5)) ^ 2) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hApos : 0 < Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := Real.sqrt_pos.mpr hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hs2 : (Real.sqrt (deltaY a1 a2 a3 a4 a5 a6)) ^ 2 = deltaY a1 a2 a3 a4 a5 a6 :=
    Real.sq_sqrt hd.le
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hu' : 0 < upsX (a1 ^ 2) (a3 ^ 2) (a5 ^ 2) := by
    simpa only [pow_two] using hu
  have hspos' : 0 < Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) :=
    Real.sqrt_pos.mpr hD'
  have hs2' : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) :=
    Real.sq_sqrt hD'.le
  have hs3 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) by ring, hs2']
  have hs4 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) ^ 2 := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      ((Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2) ^ 2 by ring,
      hs2']
  simp only [deltaY] at hA hs2 hspos
  simp only [ztgDihY2_y5, ztgDihX2_x5, g4dDihX5, ztgCN5, deltaY]
  rw [hA]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  simp only [hs2', hs3, hs4]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  ring


/-- Compact numerator of `ztgDihY2_y6`. -/
noncomputable def ztgCN6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let D := deltaX x1 x2 x3 x4 x5 x6
  let P := deltaX5 x1 x2 x3 x4 x5 x6
  let U := upsX x1 x2 x6
  let S := x2 + x3 - x4
  let T := x1 + x2 - x6
  let R := g4dDX6 x1 x2 x3 x4 x5 x6
  U * (-(D * P) - 2 * x6 * D * S + x6 * R * P) + 4 * x6 * D * P * T

theorem ztgDihY2_y6_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6)
    (hu : 0 < upsX (a1 * a1) (a2 * a2) (a6 * a6)) :
    ztgDihY2_y6 a1 a2 a3 a4 a5 a6 =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
        ztgCN6 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) /
        ((deltaY a1 a2 a3 a4 a5 a6) ^ 2 * (upsX (a1 * a1) (a2 * a2) (a6 * a6)) ^ 2) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hApos : 0 < Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := Real.sqrt_pos.mpr hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hs2 : (Real.sqrt (deltaY a1 a2 a3 a4 a5 a6)) ^ 2 = deltaY a1 a2 a3 a4 a5 a6 :=
    Real.sq_sqrt hd.le
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hu' : 0 < upsX (a1 ^ 2) (a2 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hu
  have hspos' : 0 < Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) :=
    Real.sqrt_pos.mpr hD'
  have hs2' : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) :=
    Real.sq_sqrt hD'.le
  have hs3 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) by ring, hs2']
  have hs4 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) ^ 2 := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      ((Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2) ^ 2 by ring,
      hs2']
  simp only [deltaY] at hA hs2 hspos
  simp only [ztgDihY2_y6, ztgDihX2_x6, g4dDihX6, ztgCN6, deltaY]
  rw [hA]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  simp only [hs2', hs3, hs4]
  field_simp [ne_of_gt hD', ne_of_gt hu', ne_of_gt hspos']
  ring


/-- Compact numerator of `ztgDihY2_y4` (no `upsX` factor: `2 a1 D5/... ` form). -/
noncomputable def ztgCN4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  deltaX x1 x2 x3 x4 x5 x6 + x4 * g4sP44 x1 x2 x3 x4 x5 x6

theorem ztgDihY2_y4_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    ztgDihY2_y4 a1 a2 a3 a4 a5 a6 =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
        ztgCN4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) /
        ((deltaY a1 a2 a3 a4 a5 a6) ^ 2) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hspos : 0 < Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := Real.sqrt_pos.mpr hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hspos' : 0 < Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) :=
    Real.sqrt_pos.mpr hD'
  have hs2' : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) :=
    Real.sq_sqrt hD'.le
  have hs3 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) by ring, hs2']
  simp only [deltaY] at hA hspos
  simp only [ztgDihY2_y4, ztgDihX2_x4, g4dDihX4, ztgCN4, deltaY]
  rw [hA]
  field_simp [ne_of_gt hD', ne_of_gt hspos']
  simp only [hs2', hs3]
  field_simp [ne_of_gt hD', ne_of_gt hspos']



/-! ## Slot 1 (legacy w1 kit, verbatim) -/

noncomputable def ztgSignN1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let S := -2 * x1 + x2 + x3 - 2 * x4 + x5 + x6
  let P := g4dDX1 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4 x1 x2 x3 x4 x5 x6
  let D := deltaX x1 x2 x3 x4 x5 x6
  let U := upsX x1 x2 x6
  let V := upsX x1 x3 x5
  let K := d4 * D + x1 * d4 * P - 2 * x1 * D * S
  let M := -S * D + 2 * d4 * P - x1 * S * P - 2 * x1 * x4 * d4 + 4 * x1 * D
  let E := D + x1 * P
  let R := 2 * (x2 + x6 - x1) * V + 2 * (x3 + x5 - x1) * U
  (4 * K + 8 * x1 * M) * D * U * V - 8 * x1 * K * R * D - 4 * E * K * U * V

theorem ztgDihY2_y1_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6)
    (hu126 : 0 < upsX (a1 * a1) (a2 * a2) (a6 * a6))
    (hu135 : 0 < upsX (a1 * a1) (a3 * a3) (a5 * a5)) :
    ztgDihY2_y1 a1 a2 a3 a4 a5 a6 =
      Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
        ztgSignN1 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) /
        (2 * a1 * (deltaY a1 a2 a3 a4 a5 a6) ^ 2 *
          (upsX (a1 * a1) (a2 * a2) (a6 * a6)) ^ 2 *
          (upsX (a1 * a1) (a3 * a3) (a5 * a5)) ^ 2) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hu126' : 0 < upsX (a1 ^ 2) (a2 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hu126
  have hu135' : 0 < upsX (a1 ^ 2) (a3 ^ 2) (a5 ^ 2) := by
    simpa only [pow_two] using hu135
  have hspos' : 0 < Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) :=
    Real.sqrt_pos.mpr hD'
  have hs2 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) :=
    Real.sq_sqrt hD'.le
  have hs3 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 3 =
      (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2 *
        Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) by ring, hs2]
  have hs4 : (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) ^ 2 := by
    rw [show (Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 4 =
      ((Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2))) ^ 2) ^ 2 by ring, hs2]
  simp only [deltaY] at hA
  simp only [ztgDihY2_y1, ztgDihX2_x1, g4dDihX1, ztgSignN1, deltaY]
  rw [hA]
  field_simp [ne_of_gt hD', ne_of_gt hu126', ne_of_gt hu135', ne_of_gt hspos']
  simp only [hs2, hs3, hs4]
  field_simp [ne_of_gt hD', ne_of_gt hu126', ne_of_gt hu135', ne_of_gt hspos']
  ring

theorem ztgDihY2_y1_nonpos_of_signN1 (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6)
    (hu126 : 0 < upsX (a1 * a1) (a2 * a2) (a6 * a6))
    (hu135 : 0 < upsX (a1 * a1) (a3 * a3) (a5 * a5))
    (hN : ztgSignN1 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) ≤ 0) :
    ztgDihY2_y1 a1 a2 a3 a4 a5 a6 ≤ 0 := by
  rw [ztgDihY2_y1_compact a1 a2 a3 a4 a5 a6 ha1 hd hu126 hu135]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hN


/-! ## The spherical-excess / dihedral first-derivative factors -/

/-- `g4dDDihY1` in radical-free form:
`2 (D4 D + x1 D4 P - 2 x1 D S) / (sqrt D * U126 * U135)`. -/
theorem g4dDDihY1_compact (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1 : 0 < a1) (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    g4dDDihY1 a1 a2 a3 a4 a5 a6 =
      2 * (deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) *
              deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) +
            (a1 * a1) * deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) *
              g4dDX1 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) -
            2 * (a1 * a1) * deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) *
              (-2 * (a1 * a1) + (a2 * a2) + (a3 * a3) - 2 * (a4 * a4) + (a5 * a5) + (a6 * a6))) /
        (Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) *
          (upsX (a1 * a1) (a2 * a2) (a6 * a6) * upsX (a1 * a1) (a3 * a3) (a5 * a5))) := by
  have hD : 0 < deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) := hd
  have hA : Real.sqrt (4 * (a1 * a1) *
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)) =
      2 * a1 * Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := by
    rw [show 4 * (a1 * a1) *
        deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        (2 * a1) ^ 2 * deltaY a1 a2 a3 a4 a5 a6 by rw [deltaY]; ring]
    rw [Real.sqrt_mul (sq_nonneg (2 * a1)), Real.sqrt_sq (by positivity)]
  have hspos : 0 < Real.sqrt (deltaY a1 a2 a3 a4 a5 a6) := Real.sqrt_pos.mpr hd
  have hD' : 0 < deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2) := by
    simpa only [pow_two] using hD
  have hsne : Real.sqrt (deltaX (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a4 ^ 2) (a5 ^ 2) (a6 ^ 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hD')
  simp only [deltaY] at hA hspos
  simp only [g4dDDihY1, g4dDihX1, deltaY]
  rw [hA]
  field_simp

/-! ## Axiom audit -/

#print axioms ztgCN2
#print axioms ztgDihY2_y2_compact
#print axioms ztgCN3
#print axioms ztgDihY2_y3_compact
#print axioms ztgCN5
#print axioms ztgDihY2_y5_compact
#print axioms ztgSignN1
#print axioms ztgDihY2_y1_compact
#print axioms ztgDihY2_y1_nonpos_of_signN1
#print axioms g4dDDihY1_compact
#print axioms ztgCN4
#print axioms ztgDihY2_y4_compact
#print axioms ztgCN6
#print axioms ztgDihY2_y6_compact

end Kepler.Text
