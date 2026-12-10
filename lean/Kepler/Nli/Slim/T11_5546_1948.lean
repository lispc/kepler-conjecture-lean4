/-
Kepler.Nli.Slim.T11_5546_1948 — lane `slim-t11pilot-2b-w1` (2026-12-10).

Unified compact replacement for BOTH T11Pilot whales `5546286427` (396 files / 184,759 L / 0.882 GB)
AND `1948775510` (52 files / 114,497 L / 1.365 GB) — 2.247 GB `.olean` replaced by 2 files!

Shared core theorem `core_A5546`:
  On `{delta126(4h0^2, 4, 4) ≤ 0}` inside Box B:
  `taum(y1, y2, y3, 2, 3.01, y6) + flatTerm2_126(0, 4, 4) - 0.05*(2.52 - y3) > 0.496`.
  Proved via:
  1. 3D `BernPoly` (27 terms × 3 slabs): `delta126 ≤ 0 → y1 ≤ 2.21 ∧ y2 ≤ 2.21 ∧ y6 ≥ 3.10`.
  2. 1-leaf 3D `BernPoly` (175 terms) + `BoxBMono.flatTermX_edge2_ge`:
     `flatTerm2_126(0, 4, 4) ≥ flatTerm_t11 (2.3495 + 0.75*(y1-2) + 0.75*(y2-2) + 1.25*(3.237-y6))`.
  3. `BoxBMono.boxB_taum_sub_lin_anti_y6` pins `y6 = 3.237` (since `1.25 * sol0 / 0.52 ≥ 5/4`).
  4. `T11_5546_1948Cert.target5546_pos` closes the 3D slice in 46 `PackedFuseSymK2T` leaves.

From `core_A5546`:
- `mainEstimate_5546286427_proved`: combines `core_A5546` + `BoxBMono.boxB_taum_mono_y5` + `0.05*(2.52-y3) ≥ 0`.
- `mainEstimate_1948775510_proved`: combines `core_A5546` + `BoxBMono.box126_taum_lower_y5` (`∂taum/∂y5 ≥ 0.22`)
  + 9-leaf 3D `BernPoly` `B_1948` (`0.22*(y5-3.01) + 0.05*(2.52-y3) + mud135(2h0,2,2) > 0.120`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Slim.BoxBMono
import Kepler.Nli.Slim.T11_5546_1948Cert

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Slim.T11_5546_1948

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.BernPoly
open Kepler.Nli.Slim.BoxBMono
open Kepler.Nli.Slim.T11_5546_1948Cert

/-! ## 1. 3D `BernPoly` bounding box for `{delta126 ≤ 0}` (27 terms × 3 slabs) -/

/-- Exact integer polynomial equal to `2500^3 * deltaX(x1, x2, 3969/625, 4, 4, x6)`
with `x_i = (a_i + w_i * t_i) / 100`. -/
def d126SlabPoly (a1 w1 a2 w2 a6 w6 : ℤ) : Poly 3 :=
  let X1 : Poly 3 := pMul (pConst 25) (pAdd (pConst a1) (pMul (pConst w1) (pVar 0)))
  let X2 : Poly 3 := pMul (pConst 25) (pAdd (pConst a2) (pMul (pConst w2) (pVar 1)))
  let X3 : Poly 3 := pConst (4 * 3969)
  let X45 : Poly 3 := pConst 10000
  let X6 : Poly 3 := pMul (pConst 25) (pAdd (pConst a6) (pMul (pConst w6) (pVar 2)))
  let s1 := pAdd (pSub (pAdd X2 X3) X1) X6
  let s2 := pAdd (pSub (pAdd X1 X3) X2) X6
  let s3 := pAdd (pSub (pAdd X1 X2) X3) (pSub (pConst 20000) X6)
  pSub
    (pAdd (pMul (pMul X1 X45) s1)
      (pAdd (pMul (pMul X2 X45) s2) (pMul (pMul X3 X6) s3)))
    (pAdd (pMul (pMul X2 X3) X45)
      (pAdd (pMul (pMul X1 X3) X45)
        (pAdd (pMul (pMul X1 X2) X6) (pMul (pConst (10000 * 10000)) X6))))

private theorem eval_d126SlabPoly_alg (X1 X2 X6 : ℝ) :
    let X3 : ℝ := 15876
    let X45 : ℝ := 10000
    let s1 := X2 + X3 - X1 + X6
    let s2 := X1 + X3 - X2 + X6
    let s3 := X1 + X2 - X3 + (20000 - X6)
    X1 * X45 * s1 + (X2 * X45 * s2 + X3 * X6 * s3) -
      (X2 * X3 * X45 + (X1 * X3 * X45 + (X1 * X2 * X6 + 100000000 * X6))) =
      (2500 : ℝ) ^ 3 * deltaX (X1 / 2500) (X2 / 2500) ((3969 : ℝ) / 625) 4 4 (X6 / 2500) := by
  unfold deltaX; ring

private theorem eval_d126SlabPoly (a1 w1 a2 w2 a6 w6 : ℤ) (t : Fin 3 → ℝ) :
    evalPoly (d126SlabPoly a1 w1 a2 w2 a6 w6) t =
      (2500 : ℝ) ^ 3 *
        deltaX (((a1 : ℝ) + (w1 : ℝ) * t 0) / 100)
               (((a2 : ℝ) + (w2 : ℝ) * t 1) / 100)
               ((3969 : ℝ) / 625) 4 4
               (((a6 : ℝ) + (w6 : ℝ) * t 2) / 100) := by
  unfold d126SlabPoly
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  push_cast
  rw [eval_d126SlabPoly_alg]
  congr 1; congr 1 <;> ring

private def checkD126Slab (a1 w1 a2 w2 a6 w6 : ℤ) : Bool :=
  allPos (polyToUB (pTrim (d126SlabPoly a1 w1 a2 w2 a6 w6)))

private theorem d126_pos_of_cert {a1 w1 a2 w2 a6 w6 : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw2 : (0 : ℝ) < (w2 : ℝ)) (hw6 : (0 : ℝ) < (w6 : ℝ))
    (hcert : checkD126Slab a1 w1 a2 w2 a6 w6 = true)
    {x1 x2 x6 : ℝ}
    (h1l : (a1 : ℝ) / 100 ≤ x1) (h1h : x1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 100)
    (h2l : (a2 : ℝ) / 100 ≤ x2) (h2h : x2 ≤ ((a2 : ℝ) + (w2 : ℝ)) / 100)
    (h6l : (a6 : ℝ) / 100 ≤ x6) (h6h : x6 ≤ ((a6 : ℝ) + (w6 : ℝ)) / 100) :
    (0 : ℝ) < deltaX x1 x2 ((3969 : ℝ) / 625) 4 4 x6 := by
  let t : Fin 3 → ℝ :=
    ![(100 * x1 - (a1 : ℝ)) / (w1 : ℝ), (100 * x2 - (a2 : ℝ)) / (w2 : ℝ),
      (100 * x6 - (a6 : ℝ)) / (w6 : ℝ)]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw2.le, (div_le_one hw2).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw6.le, (div_le_one hw6).mpr (by linarith)⟩
  have hpos := evalPoly_pos_of_bern (d126SlabPoly a1 w1 a2 w2 a6 w6) t hcert ht
  rw [eval_d126SlabPoly] at hpos
  have e0 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 100 = x1 := by dsimp [t]; field_simp [ne_of_gt hw1]; ring
  have e1 : ((a2 : ℝ) + (w2 : ℝ) * t 1) / 100 = x2 := by dsimp [t]; field_simp [ne_of_gt hw2]; ring
  have e2 : ((a6 : ℝ) + (w6 : ℝ) * t 2) / 100 = x6 := by dsimp [t]; field_simp [ne_of_gt hw6]; ring
  rw [e0, e1, e2] at hpos
  linarith

private theorem cert_d126_s1 : checkD126Slab 488 148 400 236 906 142 = true := by decide
private theorem cert_d126_s2 : checkD126Slab 400 236 488 148 906 142 = true := by decide
private theorem cert_d126_s3 : checkD126Slab 400 236 400 236 906 55 = true := by decide

private theorem d126_hull {y1 y2 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000)
    (hd : deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6) ≤ 0) :
    y1 ≤ (221 : ℝ) / 100 ∧ y2 ≤ (221 : ℝ) / 100 ∧ (310 : ℝ) / 100 ≤ y6 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    have h1 : (488 : ℝ) / 100 ≤ y1 * y1 := by nlinarith
    have := d126_pos_of_cert (a1 := 488) (w1 := 148) (a2 := 400) (w2 := 236) (a6 := 906) (w6 := 142)
      (by norm_num) (by norm_num) (by norm_num) cert_d126_s1
      (x1 := y1 * y1) (x2 := y2 * y2) (x6 := y6 * y6)
      (by norm_num; linarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
    linarith
  · by_contra hgt
    have h2 : (488 : ℝ) / 100 ≤ y2 * y2 := by nlinarith
    have := d126_pos_of_cert (a1 := 400) (w1 := 236) (a2 := 488) (w2 := 148) (a6 := 906) (w6 := 142)
      (by norm_num) (by norm_num) (by norm_num) cert_d126_s2
      (x1 := y1 * y1) (x2 := y2 * y2) (x6 := y6 * y6)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; linarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
    linarith
  · by_contra hlt
    have h6 : y6 * y6 ≤ (961 : ℝ) / 100 := by nlinarith
    have := d126_pos_of_cert (a1 := 400) (w1 := 236) (a2 := 400) (w2 := 236) (a6 := 906) (w6 := 55)
      (by norm_num) (by norm_num) (by norm_num) cert_d126_s3
      (x1 := y1 * y1) (x2 := y2 * y2) (x6 := y6 * y6)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; linarith)
    linarith

/-! ## 2. 1-leaf 3D `BernPoly` parabola lower bound `L_126` (175 terms) -/

private noncomputable def L126 (y1 y2 y6 : ℝ) : ℝ :=
  (23495 : ℝ) / 10000 + (75 : ℝ) / 100 * (y1 - 2) + (75 : ℝ) / 100 * (y2 - 2) +
    (125 : ℝ) / 100 * ((3237 : ℝ) / 1000 - y6)

/-- Exact integer polynomial equal to `10^30 * deltaX(L126^2, y1^2, y2^2, y6^2, 4, 4)`
on `[2, 2.21] × [2, 2.21] × [3.10, 3.237]`. -/
def polyL126 : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst 2000) (pMul (pConst 210) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst 2000) (pMul (pConst 210) (pVar 1))
  let Y6 : Poly 3 := pAdd (pConst 3100) (pMul (pConst 137) (pVar 2))
  let L := pAdd (pConst 234950)
    (pAdd (pMul (pConst 75) (pSub (pAdd Y1 Y2) (pConst 4000)))
          (pMul (pConst 125) (pSub (pConst 3237) Y6)))
  let U1 := pMul L L
  let U2 := pMul (pConst 10000) (pMul Y1 Y1)
  let U3 := pMul (pConst 10000) (pMul Y2 Y2)
  let U4 := pMul (pConst 10000) (pMul Y6 Y6)
  let U56 : Poly 3 := pConst (4 * 10000000000)
  let s1 := pAdd (pSub (pAdd U2 U3) U1) (pSub (pAdd U56 U56) U4)
  let s2 := pAdd (pSub (pAdd U1 U3) U2) U4
  let s3 := pAdd (pSub (pAdd U1 U2) U3) U4
  pSub
    (pAdd (pMul (pMul U1 U4) s1)
      (pAdd (pMul (pMul U2 U56) s2) (pMul (pMul U3 U56) s3)))
    (pAdd (pMul (pMul U2 U3) U4)
      (pAdd (pMul (pMul U1 U3) U56)
        (pAdd (pMul (pMul U1 U2) U56) (pMul (pMul U4 U56) U56))))

private theorem eval_polyL126 (t : Fin 3 → ℝ) :
    evalPoly polyL126 t =
      (10000000000 : ℝ) ^ 3 *
        deltaX (L126 ((2000 + 210 * t 0) / 1000) ((2000 + 210 * t 1) / 1000) ((3100 + 137 * t 2) / 1000) *
                L126 ((2000 + 210 * t 0) / 1000) ((2000 + 210 * t 1) / 1000) ((3100 + 137 * t 2) / 1000))
               (((2000 + 210 * t 0) / 1000) * ((2000 + 210 * t 0) / 1000))
               (((2000 + 210 * t 1) / 1000) * ((2000 + 210 * t 1) / 1000))
               (((3100 + 137 * t 2) / 1000) * ((3100 + 137 * t 2) / 1000)) 4 4 := by
  unfold polyL126
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  unfold L126 deltaX; push_cast; ring

private theorem cert_L126 : allPos (polyToUB (pTrim polyL126)) = true := by decide

private theorem flatTerm2_126_ge_L126 {y1 y2 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (221 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (221 : ℝ) / 100)
    (h6l : (310 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    flatTerm_t11 (L126 y1 y2 y6) ≤
      yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 2 2 2 y6 := by
  let t : Fin 3 → ℝ :=
    ![(1000 * y1 - 2000) / 210, (1000 * y2 - 2000) / 210, (1000 * y6 - 3100) / 137]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
  have hpos := evalPoly_pos_of_bern polyL126 t cert_L126 ht
  rw [eval_polyL126] at hpos
  have e0 : (2000 + 210 * t 0) / 1000 = y1 := by dsimp [t]; ring
  have e1 : (2000 + 210 * t 1) / 1000 = y2 := by dsimp [t]; ring
  have e2 : (3100 + 137 * t 2) / 1000 = y6 := by dsimp [t]; ring
  rw [e0, e1, e2] at hpos
  have hd : (0 : ℝ) ≤ deltaX (L126 y1 y2 y6 * L126 y1 y2 y6) (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by
    have hsc : (0 : ℝ) < (10000000000 : ℝ) ^ 3 := by positivity
    linarith [pos_of_mul_pos_right hpos hsc.le]
  have hLnn : 0 ≤ L126 y1 y2 y6 := by unfold L126; linarith
  unfold yOfX flatTerm2_126x_t11
  exact flatTermX_edge2_ge hLnn (by nlinarith) hd

/-! ## 3. Shared 3D K2T bridge `core_A5546` (powers BOTH `5546286427` AND `1948775510`!) -/

private theorem target5546_eq {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 2 ((301 : ℝ) / 100) ((3237 : ℝ) / 1000)) :
    target5546 ![y1, y2, y3, 0, 0, 0] =
      taum y1 y2 y3 2 ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) +
        flatTerm_t11 (L126 y1 y2 ((3237 : ℝ) / 1000)) -
        (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y3) - (496 : ℝ) / 1000 := by
  set v : Fin 6 → ℝ := ![y1, y2, y3, 0, 0, 0]
  have hv0 : v 0 = y1 := rfl; have hv1 : v 1 = y2 := rfl; have hv2 : v 2 = y3 := rfl
  have hdx : f44 v = deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) := by
    simp only [f44, f36, f34, f32, f33, f35, f43, f39, f37, f38, f42, f40, f41,
      f23, f24, f25, f26, f27, f28, f31, f18, f17, f20, f19, f22, f21,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX]
    norm_num; ring
  have hD1 : f51 v = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) := by
    simp only [f51, f47, f46, f50, f48, f49, f24, f25, f26, f29, f18, f17,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hD2 : f57 v = deltaX4 (y2 * y2) (y3 * y3) (y1 * y1)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) ((2 : ℝ) * 2) := by
    simp only [f57, f53, f52, f56, f54, f55, f25, f23, f27, f30, f20, f19,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hD3 : f63 v = deltaX4 (y3 * y3) (y1 * y1) (y2 * y2)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) ((2 : ℝ) * 2) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) := by
    simp only [f63, f59, f58, f62, f60, f61, f23, f24, f28, f31, f22, f21,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hsD : f45 v = Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000))) := by
    simp only [f45, hdx]
  have ht1 : f78 v = Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000))) *
      (y1 * (2 * f45 v))⁻¹) := by
    simp only [f78, f69, f66, f68, f67, f65, f64, f0, f1, hv0, hD1]; congr 1; norm_num
  have ht2 : f79 v = Real.arctan (-(deltaX4 (y2 * y2) (y3 * y3) (y1 * y1)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) ((2 : ℝ) * 2)) *
      (y2 * (2 * f45 v))⁻¹) := by
    simp only [f79, f73, f70, f72, f71, f65, f64, f0, f2, hv1, hD2]; congr 1; norm_num
  have ht3 : f80 v = Real.arctan (-(deltaX4 (y3 * y3) (y1 * y1) (y2 * y2)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) ((2 : ℝ) * 2) (((301 : ℝ) / 100) * ((301 : ℝ) / 100))) *
      (y3 * (2 * f45 v))⁻¹) := by
    simp only [f80, f77, f74, f76, f75, f65, f64, f0, f3, hv2, hD3]; congr 1; norm_num
  have hcomp := taum_eq_compact hy1 hy2 hy3 hd
  dsimp only at hcomp
  rw [hcomp]
  unfold flatTerm_t11 L126
  have hh0 : (2 : ℝ) * h0 = (63 : ℝ) / 25 := by norm_num [h0]
  rw [hh0]
  simp only [target5546, f116, f115, f114, f112, f110, f111, f113, f109, f108, f107, f106,
    f105, f103, f104, f101, f96, f94, f95, f100, f98, f99, f93, f97, f102,
    f86, f85, f84, f89, f88, f87, f92, f91, f90, f82, f81, f83, f64, f13, f12, f11, f10,
    f1, f2, f3, hv0, hv1, hv2, ht1, ht2, ht3, hsD]
  norm_num; ring

private theorem core_A5546 {y1 y2 y3 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (221 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (221 : ℝ) / 100)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h6l : (310 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    (496 : ℝ) / 1000 <
      taum y1 y2 y3 2 ((301 : ℝ) / 100) y6 +
        yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 2 ((301 : ℝ) / 100) y6 -
        (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y3) := by
  have h1h' : y1 ≤ (63 : ℝ) / 25 := by linarith
  have h2h' : y2 ≤ (63 : ℝ) / 25 := by linarith
  have h6l' : (301 : ℝ) / 100 ≤ y6 := by linarith
  have hft_ge : flatTerm_t11 (L126 y1 y2 y6) ≤
      yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 2 ((301 : ℝ) / 100) y6 := by
    have h := flatTerm2_126_ge_L126 h1l h1h h2l h2h h6l h6h
    unfold yOfX flatTerm2_126x_t11 at h ⊢; exact h
  set s6 : ℝ := sol0 * ((125 : ℝ) / 100) / ((2 : ℝ) * h0 - 2)
  have hs6 : (5 : ℝ) / 4 ≤ s6 := by
    dsimp only [s6]
    have hsol := sol0_bounds.1
    have hden : (2 : ℝ) * h0 - 2 = (13 : ℝ) / 25 := by norm_num [h0]
    rw [hden]; linarith
  have hpin6 := boxB_taum_sub_lin_anti_y6 hs6 h1l h1h' h2l h2h' h3l h3h (le_rfl) (by norm_num) h6l' h6h
  have hft_split : flatTerm_t11 (L126 y1 y2 y6) =
      flatTerm_t11 (L126 y1 y2 ((3237 : ℝ) / 1000)) + s6 * ((3237 : ℝ) / 1000 - y6) := by
    unfold flatTerm_t11 L126; dsimp only [s6]; ring
  have hmem : rootBox5546.mem ![y1, y2, y3, 0, 0, 0] := by
    intro i; fin_cases i
    · simp only [rootBox5546, QR.toQ]; norm_num; exact ⟨h1l, h1h⟩
    · simp only [rootBox5546, QR.toQ]; norm_num; exact ⟨h2l, h2h⟩
    · simp only [rootBox5546, QR.toQ]; norm_num; exact ⟨h3l, h3h⟩
    · simp only [rootBox5546, QR.toQ]; norm_num
    · simp only [rootBox5546, QR.toQ]; norm_num
    · simp only [rootBox5546, QR.toQ]; norm_num
  have hd_slice : 0 < deltaY y1 y2 y3 2 ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := by
    linarith [boxB_deltaY_gt_144 h1l h1h' h2l h2h' h3l h3h (le_rfl) (by norm_num) (by norm_num) (le_rfl)]
  have hA5 := target5546_pos ![y1, y2, y3, 0, 0, 0] hmem
  rw [target5546_eq (by linarith) (by linarith) (by linarith) hd_slice] at hA5
  linarith

/-! ## 4. Proof of Whale #5: `mainEstimate_5546286427_proved` -/

/-- Pure Standard-Three compact replacement for `mainEstimate_5546286427`. -/
theorem mainEstimate_5546286427_proved : mainEstimate_5546286427 := by
  unfold mainEstimate_5546286427
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  dsimp only
  have hy4 : y4 = 2 := le_antisymm h4h h4l
  subst hy4
  by_cases hd126 : yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 2 y5 y6 > (0 : ℝ)
  · exact Or.inr hd126
  left
  have h1h' : y1 ≤ (63 : ℝ) / 25 := by norm_num at h1h ⊢; linarith
  have h2h' : y2 ≤ (63 : ℝ) / 25 := by norm_num at h2h ⊢; linarith
  have h3h' : y3 ≤ (63 : ℝ) / 25 := by norm_num at h3h ⊢; linarith
  have h5l' : (301 : ℝ) / 100 ≤ y5 := by norm_num at h5l ⊢; linarith
  have h5h' : y5 ≤ (3237 : ℝ) / 1000 := by norm_num at h5h ⊢; linarith
  have h6l' : (301 : ℝ) / 100 ≤ y6 := by norm_num at h6l ⊢; linarith
  have h6h' : y6 ≤ (3237 : ℝ) / 1000 := by norm_num at h6h ⊢; linarith
  have h4h0 : (4 : ℝ) * h0 * h0 = (3969 : ℝ) / 625 := by norm_num [h0]
  have hd126' : deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6) ≤ 0 := by
    have := le_of_not_gt hd126; unfold yOfX delta126x_t11 at this; rw [h4h0] at this; exact this
  obtain ⟨h1_221, h2_221, h6_310⟩ := d126_hull h1l h1h' h2l h2h' h6l' h6h' hd126'
  have hm5 := boxB_taum_mono_y5 h1l h1h' h2l h2h' h3l h3h' h5l' h5h' h6l' h6h'
  have hcore := core_A5546 h1l h1_221 h2l h2_221 h3l h3h' h6_310 h6h'
  have hft_eq : yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 2 ((301 : ℝ) / 100) y6 =
      yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 2 y5 y6 := rfl
  rw [hft_eq] at hcore
  norm_num
  linarith

/-! ## 5. 9-leaf 3D `BernPoly` proof of `B_1948` and Whale #3: `mainEstimate_1948775510_proved` -/

private noncomputable def R19 (y3 y5 : ℝ) : ℝ :=
  (120 : ℝ) / 1000 - (22 : ℝ) / 100 * (y5 - (301 : ℝ) / 100) - (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y3)

private noncomputable def comboB19 (c y1 y3 y5 : ℝ) : ℝ :=
  let d := deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)
  let mu := (12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)
  (mu * mu * d - R19 y3 y5 * R19 y3 y5) + c * (20 - d)

/-- Exact integer polynomial equal to `10^28 * comboB19 (cNum/10000) y1 y3 y5`
with `y_i = (a_i + w_i * t_i) / 1000`. -/
def polyB19 (a1 w1 a3 w3 a5 w5 cNum : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let Y3 : Poly 3 := pAdd (pConst a3) (pMul (pConst w3) (pVar 1))
  let Y5 : Poly 3 := pAdd (pConst a5) (pMul (pConst w5) (pVar 2))
  let X1 := pMul Y1 Y1
  let X2 := pMul Y3 Y3
  let X3 : Poly 3 := pConst 6350400
  let X45 : Poly 3 := pConst 4000000
  let X6 := pMul Y5 Y5
  let s1 := pAdd (pSub (pAdd X2 X3) X1) X6
  let s2 := pAdd (pSub (pAdd X1 X3) X2) X6
  let s3 := pAdd (pSub (pAdd X1 X2) X3) (pSub (pConst 8000000) X6)
  let DL := pSub
    (pAdd (pMul (pMul X1 X45) s1)
      (pAdd (pMul (pMul X2 X45) s2) (pMul (pMul X3 X6) s3)))
    (pAdd (pMul (pMul X2 X3) X45)
      (pAdd (pMul (pMul X1 X3) X45)
        (pAdd (pMul (pMul X1 X2) X6) (pMul (pConst (4000000 * 4000000)) X6))))
  let M := pSub (pConst 6240) (pAdd Y1 Y3)
  let RP := pSub (pSub (pConst 12000) (pMul (pConst 22) (pSub Y5 (pConst 3010))))
                 (pMul (pConst 5) (pSub (pConst 2520) Y3))
  let F_int := pSub (pMul (pMul M M) DL) (pMul (pConst (1000000 ^ 3)) (pMul RP RP))
  let G_int := pSub (pConst (20 * 1000000 ^ 3)) DL
  pAdd F_int (pMul (pConst (cNum * 1000000)) G_int)

private theorem eval_polyB19_alg (Y1 Y3 Y5 cNum : ℝ) :
    let X1 := Y1 * Y1
    let X2 := Y3 * Y3
    let X3 : ℝ := 6350400
    let X45 : ℝ := 4000000
    let X6 := Y5 * Y5
    let s1 := X2 + X3 - X1 + X6
    let s2 := X1 + X3 - X2 + X6
    let s3 := X1 + X2 - X3 + (8000000 - X6)
    let DL := X1 * X45 * s1 + (X2 * X45 * s2 + X3 * X6 * s3) -
      (X2 * X3 * X45 + (X1 * X3 * X45 + (X1 * X2 * X6 + 16000000000000 * X6)))
    let M := 6240 - (Y1 + Y3)
    let RP := 12000 - 22 * (Y5 - 3010) - 5 * (2520 - Y3)
    M * M * DL - 1000000000000000000 * (RP * RP) + cNum * 1000000 * (20000000000000000000 - DL) =
      (100000 : ℝ) ^ 2 * (1000000 : ℝ) ^ 3 *
        comboB19 (cNum / 10000) (Y1 / 1000) (Y3 / 1000) (Y5 / 1000) := by
  unfold comboB19 R19 deltaX; ring

private theorem eval_polyB19 (a1 w1 a3 w3 a5 w5 cNum : ℤ) (t : Fin 3 → ℝ) :
    evalPoly (polyB19 a1 w1 a3 w3 a5 w5 cNum) t =
      (100000 : ℝ) ^ 2 * (1000000 : ℝ) ^ 3 *
        comboB19 ((cNum : ℝ) / 10000)
          (((a1 : ℝ) + (w1 : ℝ) * t 0) / 1000)
          (((a3 : ℝ) + (w3 : ℝ) * t 1) / 1000)
          (((a5 : ℝ) + (w5 : ℝ) * t 2) / 1000) := by
  unfold polyB19
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  push_cast
  exact eval_polyB19_alg ((a1 : ℝ) + (w1 : ℝ) * t 0) ((a3 : ℝ) + (w3 : ℝ) * t 1)
    ((a5 : ℝ) + (w5 : ℝ) * t 2) (cNum : ℝ)

private def checkB19 (a1 w1 a3 w3 a5 w5 cNum : ℤ) : Bool :=
  allPos (polyToUB (pTrim (polyB19 a1 w1 a3 w3 a5 w5 cNum)))

private theorem B19_of_cert {a1 w1 a3 w3 a5 w5 cNum : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw3 : (0 : ℝ) < (w3 : ℝ)) (hw5 : (0 : ℝ) < (w5 : ℝ))
    (hc : (0 : ℝ) ≤ (cNum : ℝ))
    (hcert : checkB19 a1 w1 a3 w3 a5 w5 cNum = true)
    {y1 y3 y5 : ℝ}
    (h1l : (a1 : ℝ) / 1000 ≤ y1) (h1h : y1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 1000)
    (h3l : (a3 : ℝ) / 1000 ≤ y3) (h3h : y3 ≤ ((a3 : ℝ) + (w3 : ℝ)) / 1000)
    (h5l : (a5 : ℝ) / 1000 ≤ y5) (h5h : y5 ≤ ((a5 : ℝ) + (w5 : ℝ)) / 1000)
    (hy1_le : y1 ≤ (63 : ℝ) / 25) (hy3_le : y3 ≤ (63 : ℝ) / 25)
    (hd20 : (20 : ℝ) ≤ deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)) :
    (120 : ℝ) / 1000 < (22 : ℝ) / 100 * (y5 - (301 : ℝ) / 100) +
      (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y3) +
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)) *
        Real.sqrt (deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)) := by
  set d := deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)
  set mu := (12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)
  have hmu : 0 < mu := by dsimp only [mu]; linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  by_cases hR : R19 y3 y5 ≤ 0
  · clear hcert; unfold R19 at hR; linarith [mul_pos hmu hsd]
  · have hRpos : 0 < R19 y3 y5 := lt_of_not_ge hR
    let t : Fin 3 → ℝ :=
      ![(1000 * y1 - (a1 : ℝ)) / (w1 : ℝ), (1000 * y3 - (a3 : ℝ)) / (w3 : ℝ),
        (1000 * y5 - (a5 : ℝ)) / (w5 : ℝ)]
    have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
      intro i; fin_cases i
      · dsimp [t]; exact ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
      · dsimp [t]; exact ⟨div_nonneg (by linarith) hw3.le, (div_le_one hw3).mpr (by linarith)⟩
      · dsimp [t]; exact ⟨div_nonneg (by linarith) hw5.le, (div_le_one hw5).mpr (by linarith)⟩
    have hpos := evalPoly_pos_of_bern (polyB19 a1 w1 a3 w3 a5 w5 cNum) t hcert ht
    clear hcert
    rw [eval_polyB19] at hpos
    have e0 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 1000 = y1 := by dsimp [t]; field_simp [ne_of_gt hw1]; ring
    have e1 : ((a3 : ℝ) + (w3 : ℝ) * t 1) / 1000 = y3 := by dsimp [t]; field_simp [ne_of_gt hw3]; ring
    have e2 : ((a5 : ℝ) + (w5 : ℝ) * t 2) / 1000 = y5 := by dsimp [t]; field_simp [ne_of_gt hw5]; ring
    rw [e0, e1, e2] at hpos
    have hsc : (0 : ℝ) < (100000 : ℝ) ^ 2 * (1000000 : ℝ) ^ 3 := by positivity
    have hcb := pos_of_mul_pos_right hpos hsc.le
    unfold comboB19 at hcb
    have hF : 0 < mu * mu * d - R19 y3 y5 * R19 y3 y5 := by
      have hterm : ((cNum : ℝ) / 10000) * (20 - d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc (by norm_num)) (by linarith)
      dsimp only [mu, d] at hterm ⊢
      linarith
    have hsq : R19 y3 y5 * R19 y3 y5 < (mu * Real.sqrt d) * (mu * Real.sqrt d) := by
      have : (mu * Real.sqrt d) * (mu * Real.sqrt d) = mu * mu * (Real.sqrt d * Real.sqrt d) := by ring
      rw [this, Real.mul_self_sqrt (by linarith)]; linarith
    have hlt : R19 y3 y5 < mu * Real.sqrt d := by nlinarith [mul_pos hmu hsd]
    unfold R19 at hlt; linarith

-- The 9 kernel-checked Bernstein leaves for B_1948 + 1 negative control
private theorem cb19_0 : checkB19 2000 210 2000 130 3010 56 0 = true := by decide
private theorem cb19_1 : checkB19 2000 105 2000 130 3066 57 4 = true := by decide
private theorem cb19_2 : checkB19 2105 105 2000 130 3066 57 0 = true := by decide
private theorem cb19_3 : checkB19 2000 210 2130 130 3010 113 0 = true := by decide
private theorem cb19_4 : checkB19 2000 105 2000 130 3123 57 4 = true := by decide
private theorem cb19_5 : checkB19 2105 105 2000 130 3123 57 2 = true := by decide
private theorem cb19_6 : checkB19 2000 210 2000 130 3180 57 4 = true := by decide
private theorem cb19_7 : checkB19 2000 210 2130 130 3123 114 3 = true := by decide
private theorem cb19_8 : checkB19 2000 210 2260 260 3010 227 0 = true := by decide

/-- Negative control: unsplit `B_1948` root box with `c = 0` must be rejected. -/
theorem nc_B19_unsplit_c0 : checkB19 2000 210 2000 520 3010 227 0 = false := by decide

private theorem B19_all {y1 y3 y5 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (221 : ℝ) / 100)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (hd20 : (20 : ℝ) ≤ deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)) :
    (120 : ℝ) / 1000 < (22 : ℝ) / 100 * (y5 - (301 : ℝ) / 100) +
      (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y3) +
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)) *
        Real.sqrt (deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)) := by
  have hy1_le : y1 ≤ (63 : ℝ) / 25 := by linarith
  by_cases s3a : y3 ≤ (2260 : ℝ) / 1000
  · by_cases s5a : y5 ≤ (3123 : ℝ) / 1000
    · by_cases s3b : y3 ≤ (2130 : ℝ) / 1000
      · by_cases s5b : y5 ≤ (3066 : ℝ) / 1000
        · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_0
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
        · by_cases s1a : y1 ≤ (2105 : ℝ) / 1000
          · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_1
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
          · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_2
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
      · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_3
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
    · by_cases s3b : y3 ≤ (2130 : ℝ) / 1000
      · by_cases s5b : y5 ≤ (3180 : ℝ) / 1000
        · by_cases s1a : y1 ≤ (2105 : ℝ) / 1000
          · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_4
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
          · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_5
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
        · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_6
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
      · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_7
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20
  · exact B19_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb19_8
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) hy1_le h3h hd20

/-- Pure Standard-Three compact replacement for `mainEstimate_1948775510`. -/
theorem mainEstimate_1948775510_proved : mainEstimate_1948775510 := by
  unfold mainEstimate_1948775510
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l
  subst hy4
  by_cases hd135 : yOfX (delta135x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 2 y5 y6 < (20 : ℝ)
  · exact Or.inr (Or.inl hd135)
  by_cases hd126 : yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 2 y5 y6 > (0 : ℝ)
  · exact Or.inr (Or.inr hd126)
  left
  have h1h' : y1 ≤ (63 : ℝ) / 25 := by norm_num at h1h ⊢; linarith
  have h2h' : y2 ≤ (63 : ℝ) / 25 := by norm_num at h2h ⊢; linarith
  have h3h' : y3 ≤ (63 : ℝ) / 25 := by norm_num at h3h ⊢; linarith
  have h5l' : (301 : ℝ) / 100 ≤ y5 := by norm_num at h5l ⊢; linarith
  have h5h' : y5 ≤ (3237 : ℝ) / 1000 := by norm_num at h5h ⊢; linarith
  have h6l' : (301 : ℝ) / 100 ≤ y6 := by norm_num at h6l ⊢; linarith
  have h6h' : y6 ≤ (3237 : ℝ) / 1000 := by norm_num at h6h ⊢; linarith
  have h4h0 : (4 : ℝ) * h0 * h0 = (3969 : ℝ) / 625 := by norm_num [h0]
  have hd126' : deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6) ≤ 0 := by
    have := le_of_not_gt hd126; unfold yOfX delta126x_t11 at this; rw [h4h0] at this; exact this
  have hdsym : deltaX (y1 * y1) ((3969 : ℝ) / 625) (y3 * y3) 4 (y5 * y5) 4 =
      deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5) := by
    unfold deltaX; ring
  have hd135' : (20 : ℝ) ≤ deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5) := by
    have := le_of_not_gt hd135; unfold yOfX delta135x_t11 at this; rw [h4h0, hdsym] at this; exact this
  obtain ⟨h1_221, h2_221, h6_310⟩ := d126_hull h1l h1h' h2l h2h' h6l' h6h' hd126'
  -- Step 1: Decouple y5 via ∂taum/∂y5 ≥ 0.22 on box126
  have htm5 := box126_taum_lower_y5 h1l h1_221 h2l h2_221 h3l h3h' h5l' h5h' h6_310 h6h'
  -- Step 2: Shared core A_5546 > 0.496
  have hcore := core_A5546 h1l h1_221 h2l h2_221 h3l h3h' h6_310 h6h'
  have hft_eq : yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 2 ((301 : ℝ) / 100) y6 =
      yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 2 y5 y6 := rfl
  rw [hft_eq] at hcore
  -- Step 3: 9-leaf B_1948 > 0.120
  have hB19 := B19_all h1l h1_221 h3l h3h' h5l' h5h' hd135'
  have hmud_eq : yOfX (mud135xV1_t11 ((2 : ℝ) * h0) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 2 y5 y6 =
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)) *
        Real.sqrt (deltaX (y1 * y1) (y3 * y3) ((3969 : ℝ) / 625) 4 4 (y5 * y5)) := by
    unfold yOfX mud135xV1_t11 delta135x_t11 muY_t11
    rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
    have hh01 : (2 : ℝ) * h0 * (2 * h0) = (3969 : ℝ) / 625 := by norm_num [h0]
    have hh02 : (2 : ℝ) * h0 = (63 : ℝ) / 25 := by norm_num [h0]
    have h22 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [hh01, hh02, h22, hdsym]; norm_num
  rw [hmud_eq]
  norm_num
  linarith

#print axioms mainEstimate_5546286427_proved
#print axioms mainEstimate_1948775510_proved
#print axioms nc_B19_unsplit_c0

end Kepler.Nli.Slim.T11_5546_1948
