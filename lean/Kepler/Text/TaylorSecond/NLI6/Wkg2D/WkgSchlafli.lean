/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgSchlafli — lane `tsk-wkguesb-2d-close-w3`
(2026-12-09).

Mathematical bridge for the 6D derivative-Q certificate:
* `pi_div2_add_atn2_neg` — `π/2 + atn2 A (-B) = arctan (A / B)` for `A, B > 0`
  (also reused by `WkgFace2DId`);
* `dihY_p231564_eq_arctan` — `dihY y2 y3 y1 y5 y6 y4 = arctan (2 y2 √Δ / Δ₅)`
  (exact π cancellation via `Δ₄(231564) = Δ₅`);
* `QalgNum` / `QpadeTerm` / `Qalg` and `QexprF_eq` — modular 9-atom alignment
  of the 155-node mechanical DAG `QexprF` with `Qalg` (no giant `ring`);
* `schlafli_main` — `√Δ * (g4dDVolY2 - g4dDVol4f2 (-50/13)) = QalgNum - wC25 * √Δ * arctan(2 y2 √Δ / Δ₅)`;
* `pade_arctan_le` — `arctan t ≤ t*(15+4t²)/(15+9t²)` for `t ≥ 0`;
* `wkg_d2_pos_of_QexprF_pos` — `0 < QexprF ![y1,y2,y3,y4,y5,y6]` implies
  `0 < g4dDVolY2 - g4dDVol4f2 (-1/(h0-1))`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDeltaPos
import Kepler.Text.Gamma4Deriv8
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-! ## 0. Rational coefficients and positivity -/

noncomputable def wC41 : ℝ := 4 * mm1 / Real.pi
noncomputable def wC25 : ℝ := (8 * mm2 / Real.pi) * (25 / 13 : ℝ)
noncomputable def wCSOL : ℝ := wC41 - (8 * mm2 / Real.pi) * (63 / 13 : ℝ)

theorem wVal0_eq : wVal 0 = wCSOL := rfl
theorem wVal1_eq : wVal 1 = wC41 := rfl
theorem wVal2_eq : wVal 2 = wC25 := rfl

theorem wC25_pos : 0 < wC25 := by
  unfold wC25
  have hmm2 : 0 < mm2 := lt_of_lt_of_le mm2V_lo_pos mm2_mem'.1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-! ## 1. Exact π cancellation for `atn2` and `dihY` -/

/-- For `A > 0` and `B > 0`, `π/2 + atn2 A (-B) = arctan (A / B)`.
Used both here (for `dihY y2 y3 y1 y5 y6 y4`) and in `WkgFace2DId`. -/
theorem pi_div2_add_atn2_neg {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.pi / 2 + atn2 A (-B) = Real.arctan (A / B) := by
  unfold atn2
  by_cases h1 : |-B| < A
  · rw [if_pos h1]
    have hBA : 0 < B / A := div_pos hB hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp [ne_of_gt hA, ne_of_gt hB]
    rw [neg_div, Real.arctan_neg, hrec, Real.arctan_inv_of_pos hBA]
    ring
  · rw [if_neg h1]
    have hnot : ¬ (0 < -B) := by linarith
    have hneg : -B < 0 := by linarith
    rw [if_neg hnot, if_pos hneg, div_neg, Real.arctan_neg]
    ring

theorem deltaX4_p231564_eq_deltaX5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x2 x3 x1 x5 x6 x4 = deltaX5 x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX4, deltaX5]; ring

private theorem sqrt_4_sq_mul {a D : ℝ} (ha : 0 < a) :
    Real.sqrt (4 * (a * a) * D) = 2 * a * Real.sqrt D := by
  rw [show 4 * (a * a) * D = (2 * a) ^ 2 * D by ring,
      Real.sqrt_mul (sq_nonneg (2 * a)), Real.sqrt_sq (by linarith)]

/-- Exact π-free form of `dihY y2 y3 y1 y5 y6 y4` when `y2 > 0`, `Δ > 0`, `Δ₅ > 0`. -/
theorem dihY_p231564_eq_arctan {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd5 : 0 < deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    dihY y2 y3 y1 y5 y6 y4 =
      Real.arctan (2 * y2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
        / deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
  unfold dihY dihXf
  rw [g4d_deltaX_p231564 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6), deltaX4_p231564_eq_deltaX5]
  have hd' : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hd
  rw [sqrt_4_sq_mul hy2]
  have hA : 0 < 2 * y2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hd')
  exact pi_div2_add_atn2_neg hA hd5

/-! ## 2. Closed form `Qalg` and fast modular `QexprF_eq` -/

noncomputable def QalgNum (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  (y2 * g4dDX2 x1 x2 x3 x4 x5 x6) / 12
    + 2 * ((((wC41 - wC25 * y1) * (y1 * y2) - wCSOL * x1) * g4dDX3 x1 x2 x3 x4 x5 x6
              + wCSOL * (y6 * (y2 - y6)) * deltaX4 x1 x2 x3 x4 x5 x6) / upsX x1 x2 x6
          + (wCSOL * (y3 * (y2 - y3)) * g4dDX1 x1 x2 x3 x4 x5 x6
              + ((wC41 - wC25 * y4) * (y4 * y2) - wCSOL * x4) * g4dDX6 x1 x2 x3 x4 x5 x6) / upsX x4 x2 x3
          + wCSOL * (y5 * (y5 - y2)))

noncomputable def QpadeTerm (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let D := deltaX x1 x2 x3 x4 x5 x6
  let D5 := deltaX5 x1 x2 x3 x4 x5 x6
  (8 / 9 : ℝ) * (y2 * D) / D5
    + (50 / 9 : ℝ) * (y2 * D * D5) / (5 * (D5 * D5) + 12 * (x2 * D))

noncomputable def Qalg (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  QalgNum y1 y2 y3 y4 y5 y6 - wC25 * QpadeTerm y1 y2 y3 y4 y5 y6

/-! Modular decomposition of the 155-node `QexprF` let-chain: 9 small polynomial
atoms (`v49, v57, v62, v67, v72, v77, v82, v88, v93`) + the opaque tail `qDagTail`. -/

private noncomputable def qDagTail (v0 v1 v2 v3 v4 v5 v6 v7 v9 v12
    v49 v57 v62 v67 v72 v77 v82 v88 v93 v94 v95 v96 : ℝ) : ℝ :=
  let v97 := v0 * v1
  let v98 := v3 * v1
  let v99 := v96 * v0
  let v100 := v95 - v99
  let v101 := v100 * v97
  let v102 := v94 * v6
  let v103 := v101 - v102
  let v104 := v96 * v3
  let v105 := v95 - v104
  let v106 := v105 * v98
  let v107 := v94 * v9
  let v108 := v106 - v107
  let v109 := v1 - v5
  let v110 := v5 * v109
  let v111 := v94 * v110
  let v112 := v1 - v2
  let v113 := v2 * v112
  let v114 := v94 * v113
  let v115 := v4 - v1
  let v116 := v4 * v115
  let v117 := v94 * v116
  let v118 := v103 * v77
  let v119 := v111 * v62
  let v120 := v118 + v119
  let v121 := v114 * v57
  let v122 := v108 * v82
  let v123 := v121 + v122
  let v124 := (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v125 := v1 * v67
  let v126 := v124 * v125
  let v127 := (v88)⁻¹
  let v128 := (v93)⁻¹
  let v129 := v120 * v127
  let v130 := v123 * v128
  let v131 := v129 + v130
  let v132 := v131 + v117
  let v133 := v12 * v132
  let v134 := v126 + v133
  let v135 := v1 * v49
  let v136 := v72 * v72
  let v137 := v7 * v49
  let v138 := (((((⟨(5 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(5 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v139 := (((((⟨(12 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(12 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v140 := v138 * v136
  let v141 := v139 * v137
  let v142 := v140 + v141
  let v143 := (v72)⁻¹
  let v144 := (v142)⁻¹
  let v145 := (((((⟨(8 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(8 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v146 := (((((⟨(50 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(50 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v147 := v135 * v143
  let v148 := v145 * v147
  let v149 := v135 * v72
  let v150 := v149 * v144
  let v151 := v146 * v150
  let v152 := v148 + v151
  let v153 := v96 * v152
  let v154 := v134 - v153
  v154

private theorem qDagTail_eq (v0 v1 v2 v3 v4 v5 v6 v7 v9
    v49 v57 v62 v67 v72 v77 v82 v88 v93 c0 c1 c2 : ℝ) :
    qDagTail v0 v1 v2 v3 v4 v5 v6 v7 v9
      (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
      v49 v57 v62 v67 v72 v77 v82 v88 v93 c0 c1 c2 =
    ((v1 * v67) / 12
      + 2 * ((((c1 - c2 * v0) * (v0 * v1) - c0 * v6) * v77
                + c0 * (v5 * (v1 - v5)) * v62) / v88
            + (c0 * (v2 * (v1 - v2)) * v57
                + ((c1 - c2 * v3) * (v3 * v1) - c0 * v9) * v82) / v93
            + c0 * (v4 * (v4 - v1))))
    - c2 * ((8 / 9 : ℝ) * (v1 * v49) / v72
            + (50 / 9 : ℝ) * (v1 * v49 * v72) / (5 * (v72 * v72) + 12 * (v7 * v49))) := by
  unfold qDagTail
  have hc2 : (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 2 := by norm_num
  have hc12 : (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 1 / 12 := by norm_num
  have hc5 : (((((⟨(5 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(5 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 5 := by norm_num
  have hc12b : (((((⟨(12 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(12 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 12 := by norm_num
  have hc89 : (((((⟨(8 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(8 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 8 / 9 := by norm_num
  have hc509 : (((((⟨(50 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(50 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 50 / 9 := by norm_num
  simp only [hc2, hc12, hc5, hc12b, hc89, hc509]
  ring

/-- The 155-node mechanical DAG `QexprF` equals `Qalg` (modular 9-atom alignment,
zero giant `ring`). -/
theorem QexprF_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    QexprF ![y1, y2, y3, y4, y5, y6] = Qalg y1 y2 y3 y4 y5 y6 := by
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let v13 := x1 + x4; let v14 := x2 + x5; let v15 := x3 + x6
  let v16 := x1 * x4; let v17 := x2 * x5; let v18 := x3 * x6
  let v19 := v14 + v15; let v20 := v19 - v13
  let v21 := v13 + v15; let v22 := v21 - v14
  let v23 := v13 + v14; let v24 := v23 - v15
  let v25 := x1 * x2; let v26 := x1 * x3; let v27 := x1 * x5; let v28 := x1 * x6
  let v29 := x2 * x3; let v30 := x2 * x4; let v31 := x2 * x6
  let v32 := x3 * x4; let v33 := x3 * x5; let v34 := x4 * x5; let v35 := x4 * x6
  let v36 := x5 * x6
  let v49 := (v16 * v20 + v17 * v22 + v18 * v24) - ((v29 * x4 + v26 * x5) + (v25 * x6 + v34 * x6))
  let v50 := v17 + v18; let v51 := v16 + v18; let v52 := v16 + v17
  let v57 := (x4 * (v20 - x1) + v50) - (v33 + v31)
  let v62 := (x1 * (v20 - x4) + v50) - (v29 + v36)
  let v67 := (x5 * (v22 - x2) + v51) - (v32 + v28)
  let v72 := (x2 * (v22 - x5) + v51) - (v26 + v35)
  let v77 := (x6 * (v24 - x3) + v52) - (v30 + v27)
  let v82 := (x3 * (v24 - x6) + v52) - (v25 + v34)
  let v83 := (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v88 := v83 * v25 - ((x1 + x2) - x6) * ((x1 + x2) - x6)
  let v93 := v83 * v30 - ((x4 + x2) - x3) * ((x4 + x2) - x3)
  have hfold : QexprF ![y1, y2, y3, y4, y5, y6] =
      qDagTail y1 y2 y3 y4 y5 y6 x1 x2 x4
        (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
        v49 v57 v62 v67 v72 v77 v82 v88 v93 wCSOL wC41 wC25 := rfl
  have hc4 : v83 = 4 := by dsimp only [v83]; norm_num
  have h49 : v49 = deltaX x1 x2 x3 x4 x5 x6 := by simp only [v49, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v29, v34, deltaX]; ring
  have h57 : v57 = g4dDX1 x1 x2 x3 x4 x5 x6 := by simp only [v57, v13, v14, v15, v17, v18, v19, v20, v31, v33, v50, g4dDX1]; ring
  have h62 : v62 = deltaX4 x1 x2 x3 x4 x5 x6 := by simp only [v62, v13, v14, v15, v17, v18, v19, v20, v29, v36, v50, deltaX4]; ring
  have h67 : v67 = g4dDX2 x1 x2 x3 x4 x5 x6 := by simp only [v67, v13, v14, v15, v16, v18, v21, v22, v28, v32, v51, g4dDX2]; ring
  have h72 : v72 = deltaX5 x1 x2 x3 x4 x5 x6 := by simp only [v72, v13, v14, v15, v16, v18, v21, v22, v26, v35, v51, deltaX5]; ring
  have h77 : v77 = g4dDX3 x1 x2 x3 x4 x5 x6 := by simp only [v77, v13, v14, v15, v16, v17, v23, v24, v27, v30, v52, g4dDX3]; ring
  have h82 : v82 = g4dDX6 x1 x2 x3 x4 x5 x6 := by simp only [v82, v13, v14, v15, v16, v17, v23, v24, v25, v34, v52, g4dDX6]; ring
  have h88 : v88 = upsX x1 x2 x6 := by simp only [v88, hc4, v25, upsX]; ring
  have h93 : v93 = upsX x4 x2 x3 := by simp only [v93, hc4, v30, upsX]; ring
  rw [hfold, h49, h57, h62, h67, h72, h77, h82, h88, h93]
  exact qDagTail_eq y1 y2 y3 y4 y5 y6 x1 x2 x4 _ _ _ _ _ _ _ _ _ wCSOL wC41 wC25

/-! ## 3. √Δ-rationalisation of the 12+6 `g4dDDihY` terms in `g4dDVol4f2` -/

private theorem sd_cancel_div {S a k num u : ℝ} (ha : a ≠ 0) (hS : S ≠ 0) :
    S * (2 * k * (-2 * (a * a) * num / (2 * a * S * u))) = -2 * a * k * num / u := by
  by_cases hu : u = 0
  · subst hu; simp
  · field_simp [ha, hS, hu]

private theorem sd_cancel_x4 {S a k : ℝ} (ha : a ≠ 0) (hS : S ≠ 0) :
    S * (2 * k * (2 * (a * a) / (2 * a * S))) = 2 * k * a := by
  field_simp [ha, hS]

private theorem sd_d1_a {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY2 y1 y2 y3 y4 y5 y6 =
      -2 * y1 * y2 * g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y1*y1) (y2*y2) (y6*y6) := by
  unfold g4dDDihY2 g4dDihX2 deltaY
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy1]
  exact sd_cancel_div (ne_of_gt hy1) (ne_of_gt (Real.sqrt_pos.mpr hd'))

private theorem sd_d1_b {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY5 y1 y5 y6 y4 y2 y3 =
      -2 * y1 * y2 * g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y1*y1) (y2*y2) (y6*y6) := by
  unfold g4dDDihY5 g4dDihX5 deltaY
  rw [g4d_deltaX_p156423 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy1]
  have hdx : g4dDX6 (y1*y1) (y5*y5) (y6*y6) (y4*y4) (y2*y2) (y3*y3)
      = g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [g4dDX6, g4dDX3]; ring
  have hu : upsX (y1*y1) (y6*y6) (y2*y2) = upsX (y1*y1) (y2*y2) (y6*y6) := by
    simp only [upsX]; ring
  rw [hdx, hu]
  exact sd_cancel_div (ne_of_gt hy1) (ne_of_gt (Real.sqrt_pos.mpr hd'))

private theorem sd_d2_poly_a (x1 x2 x3 x4 x5 x6 : ℝ) :
    2 * (deltaX4 x2 x3 x1 x5 x6 x4 * deltaX x2 x3 x1 x5 x6 x4
        + x2 * deltaX4 x2 x3 x1 x5 x6 x4 * g4dDX1 x2 x3 x1 x5 x6 x4
        - 2 * x2 * deltaX x2 x3 x1 x5 x6 x4 * (-2 * x2 + x3 + x1 - 2 * x5 + x6 + x4))
    = 2 * (x1 * g4dDX3 x1 x2 x3 x4 x5 x6 + x6 * deltaX4 x1 x2 x3 x4 x5 x6) * upsX x4 x2 x3
      + 2 * (x3 * g4dDX1 x1 x2 x3 x4 x5 x6 + x4 * g4dDX6 x1 x2 x3 x4 x5 x6) * upsX x1 x2 x6
      - 2 * x5 * (upsX x1 x2 x6 * upsX x4 x2 x3) := by
  simp only [deltaX, deltaX4, g4dDX1, g4dDX3, g4dDX6, upsX]; ring

private theorem sd_d2_poly_b (x1 x2 x3 x4 x5 x6 : ℝ) :
    2 * (deltaX4 x2 x6 x4 x5 x3 x1 * deltaX x2 x6 x4 x5 x3 x1
        + x2 * deltaX4 x2 x6 x4 x5 x3 x1 * g4dDX1 x2 x6 x4 x5 x3 x1
        - 2 * x2 * deltaX x2 x6 x4 x5 x3 x1 * (-2 * x2 + x6 + x4 - 2 * x5 + x3 + x1))
    = 2 * (x1 * g4dDX3 x1 x2 x3 x4 x5 x6 + x6 * deltaX4 x1 x2 x3 x4 x5 x6) * upsX x4 x2 x3
      + 2 * (x3 * g4dDX1 x1 x2 x3 x4 x5 x6 + x4 * g4dDX6 x1 x2 x3 x4 x5 x6) * upsX x1 x2 x6
      - 2 * x5 * (upsX x1 x2 x6 * upsX x4 x2 x3) := by
  simp only [deltaX, deltaX4, g4dDX1, g4dDX3, g4dDX6, upsX]; ring

private theorem sd_d2_a {y1 y2 y3 y4 y5 y6 : ℝ} (hy2 : 0 < y2)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : upsX (y1*y1) (y2*y2) (y6*y6) ≠ 0)
    (hu3 : upsX (y4*y4) (y2*y2) (y3*y3) ≠ 0) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY1 y2 y3 y1 y5 y6 y4 =
      2 * ((y1*y1) * g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
           + (y6*y6) * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
        / upsX (y1*y1) (y2*y2) (y6*y6)
      + 2 * ((y3*y3) * g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
           + (y4*y4) * g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
        / upsX (y4*y4) (y2*y2) (y3*y3)
      - 2 * (y5*y5) := by
  unfold g4dDDihY1 g4dDihX1 deltaY
  have hnum := sd_d2_poly_a (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  rw [hnum, g4d_deltaX_p231564 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy2]
  have hua : upsX (y2*y2) (y3*y3) (y4*y4) = upsX (y4*y4) (y2*y2) (y3*y3) := by simp only [upsX]; ring
  have hub : upsX (y2*y2) (y1*y1) (y6*y6) = upsX (y1*y1) (y2*y2) (y6*y6) := by simp only [upsX]; ring
  rw [hua, hub]
  set S := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
  set U1 := upsX (y1*y1) (y2*y2) (y6*y6)
  set U3 := upsX (y4*y4) (y2*y2) (y3*y3)
  have hs : S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd')
  field_simp [ne_of_gt hy2, hs, hu1, hu3]

private theorem sd_d2_b {y1 y2 y3 y4 y5 y6 : ℝ} (hy2 : 0 < y2)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : upsX (y1*y1) (y2*y2) (y6*y6) ≠ 0)
    (hu3 : upsX (y4*y4) (y2*y2) (y3*y3) ≠ 0) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY1 y2 y6 y4 y5 y3 y1 =
      2 * ((y1*y1) * g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
           + (y6*y6) * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
        / upsX (y1*y1) (y2*y2) (y6*y6)
      + 2 * ((y3*y3) * g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
           + (y4*y4) * g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
        / upsX (y4*y4) (y2*y2) (y3*y3)
      - 2 * (y5*y5) := by
  unfold g4dDDihY1 g4dDihX1 deltaY
  have hnum := sd_d2_poly_b (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  rw [hnum, g4d_deltaX_p264531 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy2]
  have hua : upsX (y2*y2) (y6*y6) (y1*y1) = upsX (y1*y1) (y2*y2) (y6*y6) := by simp only [upsX]; ring
  have hub : upsX (y2*y2) (y4*y4) (y3*y3) = upsX (y4*y4) (y2*y2) (y3*y3) := by simp only [upsX]; ring
  rw [hua, hub]
  set S := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
  set U1 := upsX (y1*y1) (y2*y2) (y6*y6)
  set U3 := upsX (y4*y4) (y2*y2) (y3*y3)
  have hs : S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd')
  field_simp [ne_of_gt hy2, hs, hu1, hu3]

private theorem sd_d3_a {y1 y2 y3 y4 y5 y6 : ℝ} (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY3 y3 y1 y2 y6 y4 y5 =
      -2 * y2 * y3 * g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y4*y4) (y2*y2) (y3*y3) := by
  unfold g4dDDihY3 g4dDihX3 deltaY
  rw [g4d_deltaX_p312645 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy3]
  have hdx : g4dDX2 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5)
      = g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [g4dDX2, g4dDX1]; ring
  have hu : upsX (y3*y3) (y2*y2) (y4*y4) = upsX (y4*y4) (y2*y2) (y3*y3) := by simp only [upsX]; ring
  rw [hdx, hu]
  rw [sd_cancel_div (ne_of_gt hy3) (ne_of_gt (Real.sqrt_pos.mpr hd'))]
  ring

private theorem sd_d3_b {y1 y2 y3 y4 y5 y6 : ℝ} (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY6 y3 y4 y5 y6 y1 y2 =
      -2 * y2 * y3 * g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y4*y4) (y2*y2) (y3*y3) := by
  unfold g4dDDihY6 g4dDihX6 deltaY
  rw [g4d_deltaX_p345612 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy3]
  have hdx : deltaX5 (y3*y3) (y4*y4) (y5*y5) (y6*y6) (y1*y1) (y2*y2)
      = g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [deltaX5, g4dDX1]; ring
  have hu : upsX (y3*y3) (y4*y4) (y2*y2) = upsX (y4*y4) (y2*y2) (y3*y3) := by simp only [upsX]; ring
  rw [hdx, hu]
  rw [sd_cancel_div (ne_of_gt hy3) (ne_of_gt (Real.sqrt_pos.mpr hd'))]
  ring

private theorem sd_d4_a {y1 y2 y3 y4 y5 y6 : ℝ} (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY5 y4 y5 y3 y1 y2 y6 =
      -2 * y2 * y4 * g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y4*y4) (y2*y2) (y3*y3) := by
  unfold g4dDDihY5 g4dDihX5 deltaY
  rw [g4d_deltaX_p453126 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy4]
  have hdx : g4dDX6 (y4*y4) (y5*y5) (y3*y3) (y1*y1) (y2*y2) (y6*y6)
      = g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [g4dDX6]; ring
  have hu : upsX (y4*y4) (y3*y3) (y2*y2) = upsX (y4*y4) (y2*y2) (y3*y3) := by simp only [upsX]; ring
  rw [hdx, hu]
  rw [sd_cancel_div (ne_of_gt hy4) (ne_of_gt (Real.sqrt_pos.mpr hd'))]
  ring

private theorem sd_d4_b {y1 y2 y3 y4 y5 y6 : ℝ} (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY2 y4 y2 y6 y1 y5 y3 =
      -2 * y2 * y4 * g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y4*y4) (y2*y2) (y3*y3) := by
  unfold g4dDDihY2 g4dDihX2 deltaY
  rw [g4d_deltaX_p426153 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy4]
  have hdx : g4dDX3 (y4*y4) (y2*y2) (y6*y6) (y1*y1) (y5*y5) (y3*y3)
      = g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [g4dDX3, g4dDX6]; ring
  rw [hdx]
  rw [sd_cancel_div (ne_of_gt hy4) (ne_of_gt (Real.sqrt_pos.mpr hd'))]
  ring

private theorem sd_d5_a {y1 y2 y3 y4 y5 y6 : ℝ} (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY4 y5 y6 y1 y2 y3 y4 = 2 * y2 * y5 := by
  unfold g4dDDihY4 g4dDihX4 deltaY
  rw [g4d_deltaX_p561234 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy5]
  exact sd_cancel_x4 (ne_of_gt hy5) (ne_of_gt (Real.sqrt_pos.mpr hd'))

private theorem sd_d5_b {y1 y2 y3 y4 y5 y6 : ℝ} (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY4 y5 y3 y4 y2 y6 y1 = 2 * y2 * y5 := by
  unfold g4dDDihY4 g4dDihX4 deltaY
  rw [g4d_deltaX_p534261 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy5]
  exact sd_cancel_x4 (ne_of_gt hy5) (ne_of_gt (Real.sqrt_pos.mpr hd'))

private theorem sd_d5_c {y1 y2 y3 y4 y5 y6 : ℝ} (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY4 y5 y1 y6 y2 y4 y3 = 2 * y2 * y5 := by
  unfold g4dDDihY4 g4dDihX4 deltaY
  rw [g4d_deltaX_p516243 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy5]
  exact sd_cancel_x4 (ne_of_gt hy5) (ne_of_gt (Real.sqrt_pos.mpr hd'))

private theorem sd_d6_a {y1 y2 y3 y4 y5 y6 : ℝ} (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY6 y6 y1 y5 y3 y4 y2 =
      -2 * y2 * y6 * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y1*y1) (y2*y2) (y6*y6) := by
  unfold g4dDDihY6 g4dDihX6 deltaY
  rw [g4d_deltaX_p615342 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy6]
  have hdx : deltaX5 (y6*y6) (y1*y1) (y5*y5) (y3*y3) (y4*y4) (y2*y2)
      = deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [deltaX5, deltaX4]; ring
  have hu : upsX (y6*y6) (y1*y1) (y2*y2) = upsX (y1*y1) (y2*y2) (y6*y6) := by simp only [upsX]; ring
  rw [hdx, hu]
  rw [sd_cancel_div (ne_of_gt hy6) (ne_of_gt (Real.sqrt_pos.mpr hd'))]
  ring

private theorem sd_d6_b {y1 y2 y3 y4 y5 y6 : ℝ} (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY3 y6 y4 y2 y3 y1 y5 =
      -2 * y2 * y6 * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
        / upsX (y1*y1) (y2*y2) (y6*y6) := by
  unfold g4dDDihY3 g4dDihX3 deltaY
  rw [g4d_deltaX_p642315 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)]
  have hd' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := hd
  rw [sqrt_4_sq_mul hy6]
  have hdx : g4dDX2 (y6*y6) (y4*y4) (y2*y2) (y3*y3) (y1*y1) (y5*y5)
      = deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [g4dDX2, deltaX4]; ring
  have hu : upsX (y6*y6) (y2*y2) (y1*y1) = upsX (y1*y1) (y2*y2) (y6*y6) := by simp only [upsX]; ring
  rw [hdx, hu]
  rw [sd_cancel_div (ne_of_gt hy6) (ne_of_gt (Real.sqrt_pos.mpr hd'))]
  ring

/-! ## 4. `lmfun` branch evaluations and the Schläfli main identity -/

theorem lmfun_zero_of_gt {y : ℝ} (hy : 2 * h0 < y) : lmfun (y / 2) = 0 := by
  unfold lmfun
  rw [if_neg (by linarith)]

theorem lmfun_affine_of_le {y : ℝ} (hy : y ≤ 2 * h0) :
    lmfun (y / 2) = (63 - 25 * y) / 13 := by
  unfold lmfun h0
  have hle : y / 2 ≤ (1.26 : ℝ) := by
    have : h0 = (1.26 : ℝ) := rfl
    linarith
  rw [if_pos hle]
  ring

theorem wkg_L_eq : (-1 : ℝ) / (h0 - 1) = -(50 / 13 : ℝ) := by
  unfold h0; norm_num

/-- **Schläfli main identity**:
`√Δ · (∂₂volY − ∂₂vol4f) = QalgNum − wC25 · √Δ · arctan(2 y₂ √Δ / Δ₅)`. -/
theorem schlafli_main {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 * h0 < y1) (hy4 : 2 * h0 < y4)
    (hy2p : 0 < y2) (hy2 : y2 ≤ 2 * h0)
    (hy3p : 0 < y3) (hy3 : y3 ≤ 2 * h0)
    (hy5p : 0 < y5) (hy5 : y5 ≤ 2 * h0)
    (hy6p : 0 < y6) (hy6 : y6 ≤ 2 * h0)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd5 : 0 < deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
    (hu1 : upsX (y1*y1) (y2*y2) (y6*y6) ≠ 0)
    (hu3 : upsX (y4*y4) (y2*y2) (y3*y3) ≠ 0) :
    Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
        (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) =
      QalgNum y1 y2 y3 y4 y5 y6 -
        wC25 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
          Real.arctan (2 * y2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
            / deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
  have hy1p : 0 < y1 := by have : h0 = (1.26 : ℝ) := rfl; linarith
  have hy4p : 0 < y4 := by have : h0 = (1.26 : ℝ) := rfl; linarith
  have hsD : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hvol : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDVolY2 y1 y2 y3 y4 y5 y6 =
      y2 * g4dDX2 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) / 12 := by
    unfold g4dDVolY2; field_simp [hsD]
  have hf1 := lmfun_zero_of_gt hy1
  have hf4 := lmfun_zero_of_gt hy4
  have hf2 := lmfun_affine_of_le hy2
  have hf3 := lmfun_affine_of_le hy3
  have hf5 := lmfun_affine_of_le hy5
  have hf6 := lmfun_affine_of_le hy6
  have hdih := dihY_p231564_eq_arctan hy2p hd hd5
  have e1a := sd_d1_a hy1p hd
  have e1b := sd_d1_b hy1p hd
  have e2a := sd_d2_a hy2p hd hu1 hu3
  have e2b := sd_d2_b hy2p hd hu1 hu3
  have e3a := sd_d3_a hy3p hd
  have e3b := sd_d3_b hy3p hd
  have e4a := sd_d4_a hy4p hd
  have e4b := sd_d4_b hy4p hd
  have e5a := sd_d5_a hy5p hd
  have e5b := sd_d5_b hy5p hd
  have e5c := sd_d5_c hy5p hd
  have e6a := sd_d6_a hy6p hd
  have e6b := sd_d6_b hy6p hd
  rw [mul_sub, hvol]
  unfold g4dDVol4f2 g4dDSolY2 g4dDSolY5
  rw [hf1, hf2, hf3, hf4, hf5, hf6, wkg_L_eq, hdih]
  -- Distribute √Δ onto every `g4dDDihY` term and rewrite via `e1a..e6b`
  set S := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  have hdist :
      S * ((2 * mm1 / Real.pi) *
            ((g4dDDihY2 y1 y2 y3 y4 y5 y6 + g4dDDihY1 y2 y3 y1 y5 y6 y4 + g4dDDihY3 y3 y1 y2 y6 y4 y5)
             + (g4dDDihY5 y1 y5 y6 y4 y2 y3 + g4dDDihY4 y5 y6 y1 y2 y3 y4 + g4dDDihY6 y6 y1 y5 y3 y4 y2)
             + (g4dDDihY5 y4 y5 y3 y1 y2 y6 + g4dDDihY4 y5 y3 y4 y2 y6 y1 + g4dDDihY6 y3 y4 y5 y6 y1 y2)
             + (g4dDDihY2 y4 y2 y6 y1 y5 y3 + g4dDDihY1 y2 y6 y4 y5 y3 y1 + g4dDDihY3 y6 y4 y2 y3 y1 y5))
          - (8 * mm2 / Real.pi) *
            (0 * g4dDDihY2 y1 y2 y3 y4 y5 y6
             + (63 - 25 * y2) / 13 * g4dDDihY1 y2 y3 y1 y5 y6 y4
             + (63 - 25 * y3) / 13 * g4dDDihY3 y3 y1 y2 y6 y4 y5
             + 0 * g4dDDihY6 y4 y3 y5 y1 y6 y2
             + (63 - 25 * y5) / 13 * g4dDDihY4 y5 y1 y6 y2 y4 y3
             + (63 - 25 * y6) / 13 * g4dDDihY6 y6 y1 y5 y3 y4 y2
             + -(50 / 13) / 2 * Real.arctan (2 * y2 * S / deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
      = (2 * mm1 / Real.pi) *
            ((S * g4dDDihY2 y1 y2 y3 y4 y5 y6 + S * g4dDDihY1 y2 y3 y1 y5 y6 y4 + S * g4dDDihY3 y3 y1 y2 y6 y4 y5)
             + (S * g4dDDihY5 y1 y5 y6 y4 y2 y3 + S * g4dDDihY4 y5 y6 y1 y2 y3 y4 + S * g4dDDihY6 y6 y1 y5 y3 y4 y2)
             + (S * g4dDDihY5 y4 y5 y3 y1 y2 y6 + S * g4dDDihY4 y5 y3 y4 y2 y6 y1 + S * g4dDDihY6 y3 y4 y5 y6 y1 y2)
             + (S * g4dDDihY2 y4 y2 y6 y1 y5 y3 + S * g4dDDihY1 y2 y6 y4 y5 y3 y1 + S * g4dDDihY3 y6 y4 y2 y3 y1 y5))
          - (8 * mm2 / Real.pi) *
            ((63 - 25 * y2) / 13 * (S * g4dDDihY1 y2 y3 y1 y5 y6 y4)
             + (63 - 25 * y3) / 13 * (S * g4dDDihY3 y3 y1 y2 y6 y4 y5)
             + (63 - 25 * y5) / 13 * (S * g4dDDihY4 y5 y1 y6 y2 y4 y3)
             + (63 - 25 * y6) / 13 * (S * g4dDDihY6 y6 y1 y5 y3 y4 y2))
          + wC25 * S * Real.arctan (2 * y2 * S / deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    unfold wC25; ring
  rw [hdist, e1a, e1b, e2a, e2b, e3a, e3b, e4a, e4b, e5a, e5b, e5c, e6a, e6b]
  unfold QalgNum wCSOL wC41 wC25
  field_simp [hu1, hu3]
  ring

/-! ## 5. Padé [3/2] upper bound for `arctan` -/

/-- Padé `[3/2]` upper bound: `arctan t ≤ t·(15 + 4t²) / (15 + 9t²)` for `t ≥ 0`. -/
theorem pade_arctan_le {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ t * (15 + 4 * t ^ 2) / (15 + 9 * t ^ 2) := by
  have hden : ∀ x : ℝ, 15 + 9 * x ^ 2 ≠ 0 := fun x => by positivity
  have hC : Continuous (fun x : ℝ => x * (15 + 4 * x ^ 2) / (15 + 9 * x ^ 2) - Real.arctan x) := by
    refine Continuous.sub ?_ Real.continuous_arctan
    exact (continuous_id.mul (continuous_const.add (continuous_const.mul (continuous_pow 2)))).div
      (continuous_const.add (continuous_const.mul (continuous_pow 2))) hden
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => y * (15 + 4 * y ^ 2) / (15 + 9 * y ^ 2) - Real.arctan y)
      (36 * x ^ 6 / ((15 + 9 * x ^ 2) ^ 2 * (1 + x ^ 2))) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hnum : HasDerivAt (fun y : ℝ => y * (15 + 4 * y ^ 2))
        (1 * (15 + 4 * x ^ 2) + x * (0 + 4 * (2 * x))) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x (15 : ℝ)).add (hsq.const_mul 4))
    have hbot : HasDerivAt (fun y : ℝ => 15 + 9 * y ^ 2) (0 + 9 * (2 * x)) x :=
      (hasDerivAt_const x (15 : ℝ)).add (hsq.const_mul 9)
    have hq := (hnum.div hbot (hden x)).sub (Real.hasDerivAt_arctan x)
    refine hq.congr_deriv ?_
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hden x, h1x]
    ring
  have hD : Differentiable ℝ (fun x : ℝ => x * (15 + 4 * x ^ 2) / (15 + 9 * x ^ 2) - Real.arctan x) :=
    fun x => (hderiv x).differentiableAt
  have hnn := Kepler.NliBanks12.nb12_nonneg_of_deriv hC hD (by simp)
    (fun x _ => by rw [(hderiv x).deriv]; positivity) t ht
  linarith

private theorem pade_alg_ident {y D D5 S : ℝ} (hS : S * S = D) (hD : 0 < D) (hD5 : 0 < D5) :
    S * ((2 * y * S / D5) * (15 + 4 * (2 * y * S / D5) ^ 2) / (15 + 9 * (2 * y * S / D5) ^ 2)) =
      (8 / 9 : ℝ) * (y * D) / D5
        + (50 / 9 : ℝ) * (y * D * D5) / (5 * (D5 * D5) + 12 * (y * y * D)) := by
  have hD5ne : D5 ≠ 0 := ne_of_gt hD5
  have hbot2 : 5 * (D5 * D5) + 12 * (y * y * D) ≠ 0 := by
    have : 0 ≤ y * y * D := mul_nonneg (mul_self_nonneg y) (le_of_lt hD)
    have : 0 < D5 * D5 := mul_pos hD5 hD5
    linarith
  have hbot3 : 15 * (D5 * D5) + 36 * (y * y * D) ≠ 0 := by
    have : 0 ≤ y * y * D := mul_nonneg (mul_self_nonneg y) (le_of_lt hD)
    have : 0 < D5 * D5 := mul_pos hD5 hD5
    linarith
  have ht2 : (2 * y * S / D5) ^ 2 = 4 * (y * y) * D / (D5 * D5) := by
    rw [div_pow, show (2 * y * S) ^ 2 = 4 * (y * y) * (S * S) by ring, hS]; ring
  have hSt : S * (2 * y * S / D5) = 2 * y * D / D5 := by
    rw [show S * (2 * y * S / D5) = 2 * y * (S * S) / D5 by ring, hS]
  rw [show S * ((2 * y * S / D5) * (15 + 4 * (2 * y * S / D5) ^ 2) / (15 + 9 * (2 * y * S / D5) ^ 2)) =
      (S * (2 * y * S / D5)) * (15 + 4 * (2 * y * S / D5) ^ 2) / (15 + 9 * (2 * y * S / D5) ^ 2) by ring,
      hSt, ht2]
  have hden : 15 + 9 * (4 * (y * y) * D / (D5 * D5)) =
      (15 * (D5 * D5) + 36 * (y * y * D)) / (D5 * D5) := by
    field_simp [hD5ne]; ring
  rw [hden]
  field_simp [hD5ne, hbot2, hbot3]
  ring

theorem sqrtD_pade_eq_QpadeTerm {y1 y2 y3 y4 y5 y6 : ℝ}
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd5 : 0 < deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :
    let S := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    let D5 := deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    let t := 2 * y2 * S / D5
    S * (t * (15 + 4 * t ^ 2) / (15 + 9 * t ^ 2)) = QpadeTerm y1 y2 y3 y4 y5 y6 :=
  pade_alg_ident (Real.mul_self_sqrt (le_of_lt hd)) hd hd5

/-! ## 6. Assembled positivity of `∂₂γ₄` from `0 < QexprF` -/

/-- **Main derivative bridge**: wherever `QexprF > 0` on `B_ext` (with `Δ, Δ₅, u1, u3 > 0`),
the exact `y2`-partial `g4dDVolY2 - g4dDVol4f2 (-1/(h0-1))` is strictly positive. -/
theorem wkg_d2_pos_of_QexprF_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 * h0 < y1) (hy4 : 2 * h0 < y4)
    (hy2p : 0 < y2) (hy2 : y2 ≤ 2 * h0)
    (hy3p : 0 < y3) (hy3 : y3 ≤ 2 * h0)
    (hy5p : 0 < y5) (hy5 : y5 ≤ 2 * h0)
    (hy6p : 0 < y6) (hy6 : y6 ≤ 2 * h0)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd5 : 0 < deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
    (hu1 : 0 < upsX (y1*y1) (y2*y2) (y6*y6))
    (hu3 : 0 < upsX (y4*y4) (y2*y2) (y3*y3))
    (hQ : 0 < QexprF ![y1, y2, y3, y4, y5, y6]) :
    0 < g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  have hSpos : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have hQalg : 0 < Qalg y1 y2 y3 y4 y5 y6 := by rwa [← QexprF_eq]
  have hsch := schlafli_main hy1 hy4 hy2p hy2 hy3p hy3 hy5p hy5 hy6p hy6 hd hd5
    (ne_of_gt hu1) (ne_of_gt hu3)
  set S := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  set D5 := deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  set t := 2 * y2 * S / D5
  have ht0 : 0 ≤ t := by positivity
  have hpade := pade_arctan_le ht0
  have hSpade := sqrtD_pade_eq_QpadeTerm hd hd5
  have hmul : wC25 * S * Real.arctan t ≤ wC25 * QpadeTerm y1 y2 y3 y4 y5 y6 := by
    have h1 : wC25 * S * Real.arctan t ≤ wC25 * S * (t * (15 + 4 * t ^ 2) / (15 + 9 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hpade (mul_nonneg (le_of_lt wC25_pos) (le_of_lt hSpos))
    have h2 : wC25 * S * (t * (15 + 4 * t ^ 2) / (15 + 9 * t ^ 2)) =
        wC25 * (S * (t * (15 + 4 * t ^ 2) / (15 + 9 * t ^ 2))) := by ring
    rw [h2, hSpade] at h1
    exact h1
  have hSd2 : 0 < S * (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) := by
    rw [hsch]
    unfold Qalg at hQalg
    linarith
  exact (mul_pos_iff_of_pos_left hSpos).mp hSd2

#print axioms QexprF_eq
#print axioms schlafli_main
#print axioms pade_arctan_le
#print axioms wkg_d2_pos_of_QexprF_pos

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
