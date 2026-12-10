/-
Kepler.Nli.Slim.T11_8875146520 — lane `slim-t11pilot-2b-w1` (2026-12-10).

Compact replacement for T11Pilot whale `8875146520` (the #1 `.olean` whale in the repo:
replacing 96 files / 215,206 lines / 2.493 GB `.olean` with 2 files / ~2,000 lines / ~6 MB `.olean`):
  ∀ y1,y2,y3 ∈ [2, 2.52], y4 = 2, y5,y6 ∈ [3.01, 3.237],
    taum + flatTerm2_135(20,4,4) + (0.012 + 0.01*(5.04 - y1 - y3))*4.47 + mud126(2h0,2,2) > 0.616
    ∨ delta135(4h0^2,4,4) > 20 ∨ delta126(4h0^2,4,4) < 20.

Proof structure:
1. 3D `BernPoly` (27 terms × 3 slabs): `delta135 ≤ 20 → y1 ≤ 2.29 ∧ y3 ≤ 2.29 ∧ y5 ≥ 3.05`.
2. `BoxBMono.box135_taum_lower_y6`: `taum(y6) ≥ taum(3.01) + 0.15*(y6 - 3.01)`, decoupling `y6`.
3. 10-leaf 3D `BernPoly` (`B_8875`): on `{d126 ≥ 20, y1 ≤ 2.29}`,
   `0.15*(y6 - 3.01) + 0.05*(2.52 - y2) + mud126(2h0,2,2) > 0.110`.
4. 1-leaf 3D `BernPoly` (175 terms) + `BoxBMono.flatTermX_edge2_ge`:
   `flatTerm2_135(20,4,4) ≥ flatTerm_t11 (2.268 + 0.77*(y1-2) + 0.77*(y3-2) + 1.27*(3.237-y5))`.
5. `BoxBMono.boxB_taum_sub_lin_anti_y5` pins `y5 = 3.237` (since `1.27 * sol0 / 0.52 ≥ 5/4`).
6. `T11_8875146520Cert.target8875_pos` closes the remaining 3D slice `A_8875 > 0.506` in 38 K2T leaves.
   Summing `0.506 + 0.110 = 0.616` closes `mainEstimate_8875146520`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Slim.BoxBMono
import Kepler.Nli.Slim.T11_8875146520Cert

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Slim.T11_8875146520

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.BernPoly
open Kepler.Nli.Slim.BoxBMono
open Kepler.Nli.Slim.T11_8875146520Cert

/-! ## 1. 3D `BernPoly` bounding box for `{delta135 ≤ 20}` (27 terms × 3 slabs) -/

/-- Exact integer polynomial equal to `1000000 * 625^3 * (deltaX(x1, 3969/625, x3, 4, x5, 4) - 20)`
with `x_i = (a_i + w_i * t_i) / 100`. -/
def d135SlabPoly (a1 w1 a3 w3 a5 w5 : ℤ) : Poly 3 :=
  let X1 : Poly 3 := pMul (pConst 25) (pAdd (pConst a1) (pMul (pConst w1) (pVar 0)))
  let X2 : Poly 3 := pConst (4 * 3969)
  let X3 : Poly 3 := pMul (pConst 25) (pAdd (pConst a3) (pMul (pConst w3) (pVar 1)))
  let X4 : Poly 3 := pConst 10000
  let X5 : Poly 3 := pMul (pConst 25) (pAdd (pConst a5) (pMul (pConst w5) (pVar 2)))
  let X6 : Poly 3 := pConst 10000
  let s1 := pAdd (pSub (pAdd X2 X3) X1) (pSub (pAdd X5 X6) X4)
  let s2 := pAdd (pSub (pAdd X1 X3) X2) (pSub (pAdd X4 X6) X5)
  let s3 := pAdd (pSub (pAdd X1 X2) X3) (pSub (pAdd X4 X5) X6)
  let DL := pSub
    (pAdd (pMul (pMul X1 X4) s1)
      (pAdd (pMul (pMul X2 X5) s2) (pMul (pMul X3 X6) s3)))
    (pAdd (pMul (pMul X2 X3) X4)
      (pAdd (pMul (pMul X1 X3) X5)
        (pAdd (pMul (pMul X1 X2) X6) (pMul (pMul X4 X5) X6))))
  pSub DL (pConst (20 * 2500 ^ 3))

private theorem eval_d135SlabPoly_alg (X1 X3 X5 : ℝ) :
    let X2 : ℝ := 15876
    let X4 : ℝ := 10000
    let X6 : ℝ := 10000
    let s1 := X2 + X3 - X1 + (X5 + X6 - X4)
    let s2 := X1 + X3 - X2 + (X4 + X6 - X5)
    let s3 := X1 + X2 - X3 + (X4 + X5 - X6)
    X1 * X4 * s1 + (X2 * X5 * s2 + X3 * X6 * s3) -
      (X2 * X3 * X4 + (X1 * X3 * X5 + (X1 * X2 * X6 + X4 * X5 * X6))) - 312500000000 =
      (2500 : ℝ) ^ 3 * (deltaX (X1 / 2500) ((3969 : ℝ) / 625) (X3 / 2500) 4 (X5 / 2500) 4 - 20) := by
  unfold deltaX; ring

private theorem eval_d135SlabPoly (a1 w1 a3 w3 a5 w5 : ℤ) (t : Fin 3 → ℝ) :
    evalPoly (d135SlabPoly a1 w1 a3 w3 a5 w5) t =
      (2500 : ℝ) ^ 3 *
        (deltaX (((a1 : ℝ) + (w1 : ℝ) * t 0) / 100) ((3969 : ℝ) / 625)
                (((a3 : ℝ) + (w3 : ℝ) * t 1) / 100) 4
                (((a5 : ℝ) + (w5 : ℝ) * t 2) / 100) 4 - 20) := by
  unfold d135SlabPoly
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  push_cast
  rw [eval_d135SlabPoly_alg]
  congr 1; congr 1; congr 1 <;> ring

private def checkD135Slab (a1 w1 a3 w3 a5 w5 : ℤ) : Bool :=
  allPos (polyToUB (pTrim (d135SlabPoly a1 w1 a3 w3 a5 w5)))

private theorem d135_gt_20_of_cert {a1 w1 a3 w3 a5 w5 : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw3 : (0 : ℝ) < (w3 : ℝ)) (hw5 : (0 : ℝ) < (w5 : ℝ))
    (hcert : checkD135Slab a1 w1 a3 w3 a5 w5 = true)
    {x1 x3 x5 : ℝ}
    (h1l : (a1 : ℝ) / 100 ≤ x1) (h1h : x1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 100)
    (h3l : (a3 : ℝ) / 100 ≤ x3) (h3h : x3 ≤ ((a3 : ℝ) + (w3 : ℝ)) / 100)
    (h5l : (a5 : ℝ) / 100 ≤ x5) (h5h : x5 ≤ ((a5 : ℝ) + (w5 : ℝ)) / 100) :
    (20 : ℝ) < deltaX x1 ((3969 : ℝ) / 625) x3 4 x5 4 := by
  let t : Fin 3 → ℝ :=
    ![(100 * x1 - (a1 : ℝ)) / (w1 : ℝ), (100 * x3 - (a3 : ℝ)) / (w3 : ℝ),
      (100 * x5 - (a5 : ℝ)) / (w5 : ℝ)]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw3.le, (div_le_one hw3).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw5.le, (div_le_one hw5).mpr (by linarith)⟩
  have hpos := evalPoly_pos_of_bern (d135SlabPoly a1 w1 a3 w3 a5 w5) t hcert ht
  rw [eval_d135SlabPoly] at hpos
  have e0 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 100 = x1 := by dsimp [t]; field_simp [ne_of_gt hw1]; ring
  have e1 : ((a3 : ℝ) + (w3 : ℝ) * t 1) / 100 = x3 := by dsimp [t]; field_simp [ne_of_gt hw3]; ring
  have e2 : ((a5 : ℝ) + (w5 : ℝ) * t 2) / 100 = x5 := by dsimp [t]; field_simp [ne_of_gt hw5]; ring
  rw [e0, e1, e2] at hpos
  linarith

private theorem cert_d135_s1 : checkD135Slab 524 112 400 236 906 142 = true := by decide
private theorem cert_d135_s2 : checkD135Slab 400 236 524 112 906 142 = true := by decide
private theorem cert_d135_s3 : checkD135Slab 400 236 400 236 906 25 = true := by decide

private theorem d135_hull {y1 y3 y5 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (hd : deltaX (y1 * y1) ((3969 : ℝ) / 625) (y3 * y3) 4 (y5 * y5) 4 ≤ 20) :
    y1 ≤ (229 : ℝ) / 100 ∧ y3 ≤ (229 : ℝ) / 100 ∧ (305 : ℝ) / 100 ≤ y5 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    have h1 : (524 : ℝ) / 100 ≤ y1 * y1 := by nlinarith
    have := d135_gt_20_of_cert (a1 := 524) (w1 := 112) (a3 := 400) (w3 := 236) (a5 := 906) (w5 := 142)
      (by norm_num) (by norm_num) (by norm_num) cert_d135_s1
      (x1 := y1 * y1) (x3 := y3 * y3) (x5 := y5 * y5)
      (by norm_num; linarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
    linarith
  · by_contra hgt
    have h3 : (524 : ℝ) / 100 ≤ y3 * y3 := by nlinarith
    have := d135_gt_20_of_cert (a1 := 400) (w1 := 236) (a3 := 524) (w3 := 112) (a5 := 906) (w5 := 142)
      (by norm_num) (by norm_num) (by norm_num) cert_d135_s2
      (x1 := y1 * y1) (x3 := y3 * y3) (x5 := y5 * y5)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; linarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
    linarith
  · by_contra hlt
    have h5 : y5 * y5 ≤ (931 : ℝ) / 100 := by nlinarith
    have := d135_gt_20_of_cert (a1 := 400) (w1 := 236) (a3 := 400) (w3 := 236) (a5 := 906) (w5 := 25)
      (by norm_num) (by norm_num) (by norm_num) cert_d135_s3
      (x1 := y1 * y1) (x3 := y3 * y3) (x5 := y5 * y5)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; nlinarith)
      (by norm_num; nlinarith) (by norm_num; linarith)
    linarith

/-! ## 2. 1-leaf 3D `BernPoly` parabola lower bound `L_135` (175 terms) -/

private noncomputable def L135 (y1 y3 y5 : ℝ) : ℝ :=
  (2268 : ℝ) / 1000 + (77 : ℝ) / 100 * (y1 - 2) + (77 : ℝ) / 100 * (y3 - 2) +
    (127 : ℝ) / 100 * ((3237 : ℝ) / 1000 - y5)

/-- Exact integer polynomial equal to `10^30 * (deltaX(L135^2, y1^2, y3^2, y5^2, 4, 4) - 20)`
on `[2, 2.29] × [2, 2.29] × [3.05, 3.237]`. -/
def polyL135 : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst 2000) (pMul (pConst 290) (pVar 0))
  let Y3 : Poly 3 := pAdd (pConst 2000) (pMul (pConst 290) (pVar 1))
  let Y5 : Poly 3 := pAdd (pConst 3050) (pMul (pConst 187) (pVar 2))
  let L := pAdd (pConst 226800)
    (pAdd (pMul (pConst 77) (pSub (pAdd Y1 Y3) (pConst 4000)))
          (pMul (pConst 127) (pSub (pConst 3237) Y5)))
  let U1 := pMul L L
  let U2 := pMul (pConst 10000) (pMul Y1 Y1)
  let U3 := pMul (pConst 10000) (pMul Y3 Y3)
  let U4 := pMul (pConst 10000) (pMul Y5 Y5)
  let U56 : Poly 3 := pConst (4 * 10000000000)
  let s1 := pAdd (pSub (pAdd U2 U3) U1) (pSub (pAdd U56 U56) U4)
  let s2 := pAdd (pSub (pAdd U1 U3) U2) U4
  let s3 := pAdd (pSub (pAdd U1 U2) U3) U4
  let DL := pSub
    (pAdd (pMul (pMul U1 U4) s1)
      (pAdd (pMul (pMul U2 U56) s2) (pMul (pMul U3 U56) s3)))
    (pAdd (pMul (pMul U2 U3) U4)
      (pAdd (pMul (pMul U1 U3) U56)
        (pAdd (pMul (pMul U1 U2) U56) (pMul (pMul U4 U56) U56))))
  pSub DL (pConst (20 * 10000000000 ^ 3))

private theorem eval_polyL135 (t : Fin 3 → ℝ) :
    evalPoly polyL135 t =
      (10000000000 : ℝ) ^ 3 *
        (deltaX (L135 ((2000 + 290 * t 0) / 1000) ((2000 + 290 * t 1) / 1000) ((3050 + 187 * t 2) / 1000) *
                 L135 ((2000 + 290 * t 0) / 1000) ((2000 + 290 * t 1) / 1000) ((3050 + 187 * t 2) / 1000))
                (((2000 + 290 * t 0) / 1000) * ((2000 + 290 * t 0) / 1000))
                (((2000 + 290 * t 1) / 1000) * ((2000 + 290 * t 1) / 1000))
                (((3050 + 187 * t 2) / 1000) * ((3050 + 187 * t 2) / 1000)) 4 4 - 20) := by
  unfold polyL135
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  unfold L135 deltaX; push_cast; ring

private theorem cert_L135 : allPos (polyToUB (pTrim polyL135)) = true := by decide

private theorem flatTerm2_135_ge_L135 {y1 y3 y5 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (229 : ℝ) / 100)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (229 : ℝ) / 100)
    (h5l : (305 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000) :
    flatTerm_t11 (L135 y1 y3 y5) ≤
      yOfX (flatTerm2_135x_t11 20 4 4) y1 2 y3 2 y5 2 := by
  let t : Fin 3 → ℝ :=
    ![(1000 * y1 - 2000) / 290, (1000 * y3 - 2000) / 290, (1000 * y5 - 3050) / 187]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
  have hpos := evalPoly_pos_of_bern polyL135 t cert_L135 ht
  rw [eval_polyL135] at hpos
  have e0 : (2000 + 290 * t 0) / 1000 = y1 := by dsimp [t]; ring
  have e1 : (2000 + 290 * t 1) / 1000 = y3 := by dsimp [t]; ring
  have e2 : (3050 + 187 * t 2) / 1000 = y5 := by dsimp [t]; ring
  rw [e0, e1, e2] at hpos
  have hd : (20 : ℝ) ≤ deltaX (L135 y1 y3 y5 * L135 y1 y3 y5) (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by
    have hsc : (0 : ℝ) < (10000000000 : ℝ) ^ 3 := by positivity
    linarith [pos_of_mul_pos_right hpos hsc.le]
  have hLnn : 0 ≤ L135 y1 y3 y5 := by unfold L135; linarith
  unfold yOfX flatTerm2_135x_t11
  exact flatTermX_edge2_ge hLnn (by nlinarith) hd

/-! ## 3. 10-leaf 3D `BernPoly` proof of `B_8875` (`0.15(y6-3.01) + 0.05(2.52-y2) + mud126 > 0.110`) -/

private noncomputable def R8 (y2 y6 : ℝ) : ℝ :=
  (110 : ℝ) / 1000 - (15 : ℝ) / 100 * (y6 - (301 : ℝ) / 100) - (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y2)

private noncomputable def comboB8 (c y1 y2 y6 : ℝ) : ℝ :=
  let d := deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)
  let mu := (12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y2)
  (mu * mu * d - R8 y2 y6 * R8 y2 y6) + c * (20 - d)

/-- Exact integer polynomial equal to `10^28 * comboB8 (cNum/10000) y1 y2 y6`
with `y_i = (a_i + w_i * t_i) / 1000`. -/
def polyB8 (a1 w1 a2 w2 a6 w6 cNum : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst a2) (pMul (pConst w2) (pVar 1))
  let Y6 : Poly 3 := pAdd (pConst a6) (pMul (pConst w6) (pVar 2))
  let X1 := pMul Y1 Y1
  let X2 := pMul Y2 Y2
  let X3 : Poly 3 := pConst 6350400
  let X45 : Poly 3 := pConst 4000000
  let X6 := pMul Y6 Y6
  let s1 := pAdd (pSub (pAdd X2 X3) X1) X6
  let s2 := pAdd (pSub (pAdd X1 X3) X2) X6
  let s3 := pAdd (pSub (pAdd X1 X2) X3) (pSub (pConst 8000000) X6)
  let DL := pSub
    (pAdd (pMul (pMul X1 X45) s1)
      (pAdd (pMul (pMul X2 X45) s2) (pMul (pMul X3 X6) s3)))
    (pAdd (pMul (pMul X2 X3) X45)
      (pAdd (pMul (pMul X1 X3) X45)
        (pAdd (pMul (pMul X1 X2) X6) (pMul (pConst (4000000 * 4000000)) X6))))
  let M := pSub (pConst 6240) (pAdd Y1 Y2)
  let RP := pSub (pSub (pConst 11000) (pMul (pConst 15) (pSub Y6 (pConst 3010))))
                 (pMul (pConst 5) (pSub (pConst 2520) Y2))
  let F_int := pSub (pMul (pMul M M) DL) (pMul (pConst (1000000 ^ 3)) (pMul RP RP))
  let G_int := pSub (pConst (20 * 1000000 ^ 3)) DL
  pAdd F_int (pMul (pConst (cNum * 1000000)) G_int)

private theorem eval_polyB8_alg (Y1 Y2 Y6 cNum : ℝ) :
    let X1 := Y1 * Y1
    let X2 := Y2 * Y2
    let X3 : ℝ := 6350400
    let X45 : ℝ := 4000000
    let X6 := Y6 * Y6
    let s1 := X2 + X3 - X1 + X6
    let s2 := X1 + X3 - X2 + X6
    let s3 := X1 + X2 - X3 + (8000000 - X6)
    let DL := X1 * X45 * s1 + (X2 * X45 * s2 + X3 * X6 * s3) -
      (X2 * X3 * X45 + (X1 * X3 * X45 + (X1 * X2 * X6 + 16000000000000 * X6)))
    let M := 6240 - (Y1 + Y2)
    let RP := 11000 - 15 * (Y6 - 3010) - 5 * (2520 - Y2)
    M * M * DL - 1000000000000000000 * (RP * RP) + cNum * 1000000 * (20000000000000000000 - DL) =
      (100000 : ℝ) ^ 2 * (1000000 : ℝ) ^ 3 *
        comboB8 (cNum / 10000) (Y1 / 1000) (Y2 / 1000) (Y6 / 1000) := by
  unfold comboB8 R8 deltaX; ring

private theorem eval_polyB8 (a1 w1 a2 w2 a6 w6 cNum : ℤ) (t : Fin 3 → ℝ) :
    evalPoly (polyB8 a1 w1 a2 w2 a6 w6 cNum) t =
      (100000 : ℝ) ^ 2 * (1000000 : ℝ) ^ 3 *
        comboB8 ((cNum : ℝ) / 10000)
          (((a1 : ℝ) + (w1 : ℝ) * t 0) / 1000)
          (((a2 : ℝ) + (w2 : ℝ) * t 1) / 1000)
          (((a6 : ℝ) + (w6 : ℝ) * t 2) / 1000) := by
  unfold polyB8
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  push_cast
  exact eval_polyB8_alg ((a1 : ℝ) + (w1 : ℝ) * t 0) ((a2 : ℝ) + (w2 : ℝ) * t 1)
    ((a6 : ℝ) + (w6 : ℝ) * t 2) (cNum : ℝ)

private def checkB8 (a1 w1 a2 w2 a6 w6 cNum : ℤ) : Bool :=
  allPos (polyToUB (pTrim (polyB8 a1 w1 a2 w2 a6 w6 cNum)))

private theorem B8_of_cert {a1 w1 a2 w2 a6 w6 cNum : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw2 : (0 : ℝ) < (w2 : ℝ)) (hw6 : (0 : ℝ) < (w6 : ℝ))
    (hc : (0 : ℝ) ≤ (cNum : ℝ))
    (hcert : checkB8 a1 w1 a2 w2 a6 w6 cNum = true)
    {y1 y2 y6 : ℝ}
    (h1l : (a1 : ℝ) / 1000 ≤ y1) (h1h : y1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 1000)
    (h2l : (a2 : ℝ) / 1000 ≤ y2) (h2h : y2 ≤ ((a2 : ℝ) + (w2 : ℝ)) / 1000)
    (h6l : (a6 : ℝ) / 1000 ≤ y6) (h6h : y6 ≤ ((a6 : ℝ) + (w6 : ℝ)) / 1000)
    (hy1_le : y1 ≤ (63 : ℝ) / 25) (hy2_le : y2 ≤ (63 : ℝ) / 25)
    (hd20 : (20 : ℝ) ≤ deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)) :
    (110 : ℝ) / 1000 < (15 : ℝ) / 100 * (y6 - (301 : ℝ) / 100) +
      (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y2) +
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y2)) *
        Real.sqrt (deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)) := by
  set d := deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)
  set mu := (12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y2)
  have hmu : 0 < mu := by dsimp only [mu]; linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  by_cases hR : R8 y2 y6 ≤ 0
  · clear hcert; unfold R8 at hR; linarith [mul_pos hmu hsd]
  · have hRpos : 0 < R8 y2 y6 := lt_of_not_ge hR
    let t : Fin 3 → ℝ :=
      ![(1000 * y1 - (a1 : ℝ)) / (w1 : ℝ), (1000 * y2 - (a2 : ℝ)) / (w2 : ℝ),
        (1000 * y6 - (a6 : ℝ)) / (w6 : ℝ)]
    have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
      intro i; fin_cases i
      · dsimp [t]; exact ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
      · dsimp [t]; exact ⟨div_nonneg (by linarith) hw2.le, (div_le_one hw2).mpr (by linarith)⟩
      · dsimp [t]; exact ⟨div_nonneg (by linarith) hw6.le, (div_le_one hw6).mpr (by linarith)⟩
    have hpos := evalPoly_pos_of_bern (polyB8 a1 w1 a2 w2 a6 w6 cNum) t hcert ht
    clear hcert
    rw [eval_polyB8] at hpos
    have e0 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 1000 = y1 := by dsimp [t]; field_simp [ne_of_gt hw1]; ring
    have e1 : ((a2 : ℝ) + (w2 : ℝ) * t 1) / 1000 = y2 := by dsimp [t]; field_simp [ne_of_gt hw2]; ring
    have e2 : ((a6 : ℝ) + (w6 : ℝ) * t 2) / 1000 = y6 := by dsimp [t]; field_simp [ne_of_gt hw6]; ring
    rw [e0, e1, e2] at hpos
    have hsc : (0 : ℝ) < (100000 : ℝ) ^ 2 * (1000000 : ℝ) ^ 3 := by positivity
    have hcb := pos_of_mul_pos_right hpos hsc.le
    unfold comboB8 at hcb
    have hF : 0 < mu * mu * d - R8 y2 y6 * R8 y2 y6 := by
      have hterm : ((cNum : ℝ) / 10000) * (20 - d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc (by norm_num)) (by linarith)
      dsimp only [mu, d] at hterm ⊢
      linarith
    have hsq : R8 y2 y6 * R8 y2 y6 < (mu * Real.sqrt d) * (mu * Real.sqrt d) := by
      have : (mu * Real.sqrt d) * (mu * Real.sqrt d) = mu * mu * (Real.sqrt d * Real.sqrt d) := by ring
      rw [this, Real.mul_self_sqrt (by linarith)]; linarith
    have hlt : R8 y2 y6 < mu * Real.sqrt d := by nlinarith [mul_pos hmu hsd]
    unfold R8 at hlt; linarith

-- The 10 kernel-checked Bernstein leaves for B_8875 + 1 negative control
private theorem cb8_0 : checkB8 2000 145 2000 260 3010 113 3 = true := by decide
private theorem cb8_1 : checkB8 2145 145 2000 260 3010 113 0 = true := by decide
private theorem cb8_2 : checkB8 2000 145 2000 130 3123 57 4 = true := by decide
private theorem cb8_3 : checkB8 2000 145 2000 130 3180 57 5 = true := by decide
private theorem cb8_4 : checkB8 2000 145 2130 130 3123 57 2 = true := by decide
private theorem cb8_5 : checkB8 2000 72 2130 130 3180 57 4 = true := by decide
private theorem cb8_6 : checkB8 2072 73 2130 130 3180 57 2 = true := by decide
private theorem cb8_7 : checkB8 2145 145 2000 130 3123 114 3 = true := by decide
private theorem cb8_8 : checkB8 2145 145 2130 130 3123 114 0 = true := by decide
private theorem cb8_9 : checkB8 2000 290 2260 260 3010 227 0 = true := by decide

/-- Negative control: unsplit `B_8875` root box with `c = 0` must be rejected. -/
theorem nc_B8_unsplit_c0 : checkB8 2000 290 2000 520 3010 227 0 = false := by decide

private theorem B8_all {y1 y2 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (229 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000)
    (hd20 : (20 : ℝ) ≤ deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)) :
    (110 : ℝ) / 1000 < (15 : ℝ) / 100 * (y6 - (301 : ℝ) / 100) +
      (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y2) +
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y2)) *
        Real.sqrt (deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)) := by
  have hy1_le : y1 ≤ (63 : ℝ) / 25 := by linarith
  by_cases s2a : y2 ≤ (2260 : ℝ) / 1000
  · by_cases s6a : y6 ≤ (3123 : ℝ) / 1000
    · by_cases s1a : y1 ≤ (2145 : ℝ) / 1000
      · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_0
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
      · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_1
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
    · by_cases s1a : y1 ≤ (2145 : ℝ) / 1000
      · by_cases s2b : y2 ≤ (2130 : ℝ) / 1000
        · by_cases s6b : y6 ≤ (3180 : ℝ) / 1000
          · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_2
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
          · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_3
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
        · by_cases s6b : y6 ≤ (3180 : ℝ) / 1000
          · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_4
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
          · by_cases s1b : y1 ≤ (2072 : ℝ) / 1000
            · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_5
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
                (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
            · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_6
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
                (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
      · by_cases s2b : y2 ≤ (2130 : ℝ) / 1000
        · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_7
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
        · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_8
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20
  · exact B8_of_cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) cb8_9
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) hy1_le h2h hd20

/-! ## 4. K2T bridge for 3D slice `A_8875` and final theorem -/

private theorem target8875_eq {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 2 ((3237 : ℝ) / 1000) ((301 : ℝ) / 100)) :
    target8875 ![y1, y2, y3, 0, 0, 0] =
      taum y1 y2 y3 2 ((3237 : ℝ) / 1000) ((301 : ℝ) / 100) +
        flatTerm_t11 (L135 y1 y3 ((3237 : ℝ) / 1000)) +
        ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)) * ((447 : ℝ) / 100) -
        (5 : ℝ) / 100 * ((63 : ℝ) / 25 - y2) - (506 : ℝ) / 1000 := by
  set v : Fin 6 → ℝ := ![y1, y2, y3, 0, 0, 0]
  have hv0 : v 0 = y1 := rfl; have hv1 : v 1 = y2 := rfl; have hv2 : v 2 = y3 := rfl
  have hdx : f44 v = deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) := by
    simp only [f44, f36, f34, f32, f33, f35, f43, f39, f37, f38, f42, f40, f41,
      f23, f24, f25, f26, f27, f28, f31, f18, f17, f20, f19, f22, f21,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX]
    norm_num; ring
  have hD1 : f51 v = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) := by
    simp only [f51, f47, f46, f50, f48, f49, f24, f25, f26, f29, f18, f17,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hD2 : f57 v = deltaX4 (y2 * y2) (y3 * y3) (y1 * y1)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2) := by
    simp only [f57, f53, f52, f56, f54, f55, f25, f23, f27, f30, f20, f19,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hD3 : f63 v = deltaX4 (y3 * y3) (y1 * y1) (y2 * y2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) := by
    simp only [f63, f59, f58, f62, f60, f61, f23, f24, f28, f31, f22, f21,
      f14, f15, f16, f4, f5, f6, f7, f8, f9, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hsD : f45 v = Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100))) := by
    simp only [f45, hdx]
  have ht1 : f78 v = Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100))) *
      (y1 * (2 * f45 v))⁻¹) := by
    simp only [f78, f69, f66, f68, f67, f65, f64, f0, f1, hv0, hD1]; congr 1; norm_num
  have ht2 : f79 v = Real.arctan (-(deltaX4 (y2 * y2) (y3 * y3) (y1 * y1)
      (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2)) *
      (y2 * (2 * f45 v))⁻¹) := by
    simp only [f79, f73, f70, f72, f71, f65, f64, f0, f2, hv1, hD2]; congr 1; norm_num
  have ht3 : f80 v = Real.arctan (-(deltaX4 (y3 * y3) (y1 * y1) (y2 * y2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2) (((3237 : ℝ) / 1000) * ((3237 : ℝ) / 1000))) *
      (y3 * (2 * f45 v))⁻¹) := by
    simp only [f80, f77, f74, f76, f75, f65, f64, f0, f3, hv2, hD3]; congr 1; norm_num
  have hcomp := taum_eq_compact hy1 hy2 hy3 hd
  dsimp only at hcomp
  rw [hcomp]
  unfold flatTerm_t11 L135
  have hh0 : (2 : ℝ) * h0 = (63 : ℝ) / 25 := by norm_num [h0]
  rw [hh0]
  simp only [target8875, f121, f120, f119, f117, f115, f116, f118, f114, f112, f113, f109, f111, f108,
    f106, f107, f110, f105, f103, f104, f101, f97, f94, f96, f100, f98, f99, f93, f95, f102,
    f86, f85, f84, f89, f88, f87, f92, f91, f90, f82, f81, f83, f64, f13, f12, f11, f10,
    f1, f2, f3, hv0, hv1, hv2, ht1, ht2, ht3, hsD]
  norm_num; ring

/-- Pure Standard-Three compact replacement for `mainEstimate_8875146520`. -/
theorem mainEstimate_8875146520_proved : mainEstimate_8875146520 := by
  unfold mainEstimate_8875146520
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l
  subst hy4
  by_cases hd135 : yOfX (delta135x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 2 y5 y6 > (20 : ℝ)
  · exact Or.inr (Or.inl hd135)
  by_cases hd126 : yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 2 y5 y6 < (20 : ℝ)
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
  have hd135' : deltaX (y1 * y1) ((3969 : ℝ) / 625) (y3 * y3) 4 (y5 * y5) 4 ≤ 20 := by
    have := le_of_not_gt hd135; unfold yOfX delta135x_t11 at this; rw [h4h0] at this; exact this
  have hd126' : (20 : ℝ) ≤ deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6) := by
    have := le_of_not_gt hd126; unfold yOfX delta126x_t11 at this; rw [h4h0] at this; exact this
  obtain ⟨h1_229, h3_229, h5_305⟩ := d135_hull h1l h1h' h3l h3h' h5l' h5h' hd135'
  -- Step 1: Decouple y6 via ∂taum/∂y6 ≥ 0.15 on box135
  have htm6 := box135_taum_lower_y6 h1l h1_229 h2l h2h' h3l h3_229 h5_305 h5h' h6l' h6h'
  -- Step 2: B_8875 > 0.110 on {d126 ≥ 20, y1 ≤ 2.29}
  have hB8 := B8_all h1l h1_229 h2l h2h' h6l' h6h' hd126'
  have hmud_eq : yOfX (mud126xV1_t11 ((2 : ℝ) * h0) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 2 y5 y6 =
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y2)) *
        Real.sqrt (deltaX (y1 * y1) (y2 * y2) ((3969 : ℝ) / 625) 4 4 (y6 * y6)) := by
    unfold yOfX mud126xV1_t11 delta126x_t11 muY_t11
    rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
    have hh01 : (2 : ℝ) * h0 * (2 * h0) = (3969 : ℝ) / 625 := by norm_num [h0]
    have hh02 : (2 : ℝ) * h0 = (63 : ℝ) / 25 := by norm_num [h0]
    rw [hh01, hh02]; norm_num
  -- Step 3: Parabola lower bound on flatTerm2_135(20,4,4)
  have hft_ge : flatTerm_t11 (L135 y1 y3 y5) ≤
      yOfX (flatTerm2_135x_t11 20 4 4) y1 y2 y3 2 y5 y6 := by
    have h := flatTerm2_135_ge_L135 h1l h1_229 h3l h3_229 h5_305 h5h'
    unfold yOfX flatTerm2_135x_t11 at h ⊢; exact h
  -- Step 4: Pin y5 = 3.237 via ∂taum/∂y5 ≤ 5/4 < 1.27 * sol0 / 0.52
  set s5 : ℝ := sol0 * ((127 : ℝ) / 100) / ((2 : ℝ) * h0 - 2)
  have hs5 : (5 : ℝ) / 4 ≤ s5 := by
    dsimp only [s5]
    have hsol := sol0_bounds.1
    have hden : (2 : ℝ) * h0 - 2 = (13 : ℝ) / 25 := by norm_num [h0]
    rw [hden]; linarith
  have hpin5 := boxB_taum_sub_lin_anti_y5 hs5 h1l h1h' h2l h2h' h3l h3h' h5l' h5h' (le_rfl) (by norm_num)
  have hft_split : flatTerm_t11 (L135 y1 y3 y5) =
      flatTerm_t11 (L135 y1 y3 ((3237 : ℝ) / 1000)) + s5 * ((3237 : ℝ) / 1000 - y5) := by
    unfold flatTerm_t11 L135; dsimp only [s5]; ring
  -- Step 5: 3D K2T slice A_8875 > 0.506
  have hmem : rootBox8875.mem ![y1, y2, y3, 0, 0, 0] := by
    intro i; fin_cases i
    · simp only [rootBox8875, QR.toQ]; norm_num; exact ⟨h1l, h1_229⟩
    · simp only [rootBox8875, QR.toQ]; norm_num; exact ⟨h2l, h2h'⟩
    · simp only [rootBox8875, QR.toQ]; norm_num; exact ⟨h3l, h3_229⟩
    · simp only [rootBox8875, QR.toQ]; norm_num
    · simp only [rootBox8875, QR.toQ]; norm_num
    · simp only [rootBox8875, QR.toQ]; norm_num
  have hd_slice : 0 < deltaY y1 y2 y3 2 ((3237 : ℝ) / 1000) ((301 : ℝ) / 100) := by
    linarith [boxB_deltaY_gt_144 h1l h1h' h2l h2h' h3l h3h' (by norm_num) (le_rfl) (le_rfl) (by norm_num)]
  have hA8 := target8875_pos ![y1, y2, y3, 0, 0, 0] hmem
  rw [target8875_eq (by linarith) (by linarith) (by linarith) hd_slice] at hA8
  have hlin_eq : ((0.012 : ℝ) + (0.01 : ℝ) * ((2.52 : ℝ) * (2 : ℝ) - y1 - y3)) * (4.47 : ℝ) =
      ((12 : ℝ) / 1000 + (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y1 - y3)) * ((447 : ℝ) / 100) := by
    norm_num
  rw [hlin_eq, hmud_eq]
  norm_num
  linarith

#print axioms mainEstimate_8875146520_proved
#print axioms nc_B8_unsplit_c0

end Kepler.Nli.Slim.T11_8875146520
