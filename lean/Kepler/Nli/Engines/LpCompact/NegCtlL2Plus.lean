/-
Kepler.Nli.Engines.LpCompact.NegCtlL2Plus — Pure-Kernel Negative Controls & Real JSON End-to-End Pilots for `LpCompact` L2+.

Contents:
1. **6 Pure-Kernel Negative Controls** (`= false := by decide +kernel`):
   - `negctl_dualChol_zero_lam`: zeroing `lam` on a genuine `dualChol` leaf from `nliLp_2390583444` -> `false`.
   - `negctl_dualChol_tampered_vlo`: tightening `Lc0` by `+1/200` on `nliLp_2390583444`'s `dualChol` leaf -> `false`.
   - `negctl_verifyDualChol_bad_vlo`: direct `verifyDualCholWitness` rejection when `root.v.lo` is tampered negative -> `false`.
   - `negctl_bad_sqrt_bracket`: doubling `s0` sqrt bracket on `nliLp_2390583444`'s `dualChol` leaf -> `false`.
   - `negctl_bad_bisect_cut`: out-of-range `bisect` cut (missing branch) -> `false`.
   - `negctl_oob_disj_and_bad_guard`: out-of-range `disj` index & non-pruned `guardPrune` -> `false`.
2. **2 End-to-End Real JSON Pilots** (generated directly by `codegen/nli_lp_compact/emit_lp_l2plus.py`
   from `certs_json/shared_C3_s8_30_y4.json` and `certs_json/nliLp_2390583444.json` into `PilotL2Plus.lean`):
   - `pilot_C3_s8_30_y4_unimodal`: full unrestricted `y4 ∈ [√8, 3]` unimodality of `taum` on `[2, 2.52]^3 × [√8, 3] × [2, 2.52]^2`
     (8 leaves including 1 `dualChol`, `Z_2` symmetry `y2 ≤ y3`, `M_only` weighted unimodality!).
   - `pilot_nliLp_2390583444 : Kepler.Assembly.lpIneqStatement_021`: verbatim closure of HOL `lp_ineqs` #21 (`2390583444`)
     (13 leaves including 2 `dualChol`, 0-`atan` `CosElim`!).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Nli.Slim.DeltaXCorners
import Kepler.Nli.Engines.LpCompact.BridgesL2Plus
import Kepler.Nli.Engines.LpCompact.PilotL2Plus

namespace Kepler.Nli.Engines.LpCompact.NegCtlL2Plus

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners
open Kepler.Assembly (lpIneqStatement_021)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Six Pure-Kernel Negative Controls (`= false := by decide +kernel`) -/

/-- The exact `dualChol` sub-box inside `nliLp_2390583444_cos_elim_t0`:
`[2, 2.18] × [2, 2] × [2.18, 2.18] × [2, 17/8] × [2, 2] × [2.25, 2.25]`. -/
private def negDualBox : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩⟩

/-- The valid `sqrt` brackets for `negDualBox` from `nliLp_2390583444`. -/
private def negDualSqrts : List QR :=
  [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
   ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩,
   ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
   ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩]

private def negCosElimDag : Nat → List QR → List (NNode 6) :=
  mkCosElimAdapter 0 false ⟨(32809221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩

/-- Positive sanity check: with genuine `lam = [43405, 0, 0, 66468, 0, 0]`, `negDualBox` passes! -/
theorem posctl_dualChol_valid :
    checkLpTreeL2Plus [negCosElimDag] none [] negDualBox
      (.dualChol 0 negDualSqrts (vec6Nat 43405 0 0 66468 0 0)) = true := by
  decide +kernel

/-- Negative Control 1: zeroing `dualChol` `lam` (`0,0,0,0,0,0`) on the real `dualChol` leaf -> `false`. -/
theorem negctl_dualChol_zero_lam :
    checkLpTreeL2Plus [negCosElimDag] none [] negDualBox
      (.dualChol 0 negDualSqrts (vec6Nat 0 0 0 0 0 0)) = false := by
  decide +kernel

/-- Negative Control 2: tightening `Lc0` by `+1/50` (lowering `v_lo` below validity) -> `false`. -/
private def negCosElimTightDag : Nat → List QR → List (NNode 6) :=
  mkCosElimAdapter 0 false ⟨(33609221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩

theorem negctl_dualChol_tampered_vlo :
    checkLpTreeL2Plus [negCosElimTightDag] none [] negDualBox
      (.dualChol 0 negDualSqrts (vec6Nat 43405 0 0 66468 0 0)) = false := by
  decide +kernel

/-- Negative Control 3: direct `verifyDualCholWitness` rejects tampered negative `root.v.lo` -> `false`. -/
private def negTamperedJet : OxI.PJet 6 :=
  { v := ⟨⟨-1⟩, ⟨1⟩⟩
    g := fun _ => ⟨⟨0⟩, ⟨0⟩⟩
    e := fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩ }

theorem negctl_verifyDualChol_bad_vlo :
    verifyDualCholWitness (wpOfBox negDualBox) negTamperedJet (vec6Nat 1024 1024 1024 1024 1024 1024)
      (fun i j => if i == j then cholSL else 0) (fun _ => pS) (fun _ => 0) = false := by
  decide +kernel

/-- Negative Control 4: corrupting `s0` sqrt bracket (`×2`) on `negDualBox` -> `false`. -/
private def negBadSqrts : List QR :=
  [⟨(15357422783786 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
   ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩,
   ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
   ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩]

theorem negctl_bad_sqrt_bracket :
    checkLpTreeL2Plus [negCosElimDag] none [] negDualBox
      (.dualChol 0 negBadSqrts (vec6Nat 43405 0 0 66468 0 0)) = false := by
  decide +kernel

/-- Negative Control 5: out-of-range `bisect` cut (`cut = 3 ∉ (2, 109/50)`) / missing branch -> `false`. -/
theorem negctl_bad_bisect_cut :
    checkLpTreeL2Plus [negCosElimDag] none [] negDualBox
      (.bisect 0 ⟨(3 : Int), 0⟩
        (.dualChol 0 negDualSqrts (vec6Nat 43405 0 0 66468 0 0))
        (.dualChol 0 negDualSqrts (vec6Nat 43405 0 0 66468 0 0))) = false := by
  decide +kernel

/-- Negative Control 6: out-of-range `disj` DAG index (`1` on a 1-DAG list) & non-pruned `guardPrune` -> `false`. -/
private def negDemoGuard : LpGuard :=
  { c0 := ⟨(-1 : Int), 0⟩
    cy := fun _ => ⟨(0 : Int), 0⟩ }

theorem negctl_oob_disj_and_bad_guard :
    (checkLpTreeL2Plus [negCosElimDag] none [] negDualBox
      (.disj 1 (.dualChol 0 negDualSqrts (vec6Nat 43405 0 0 66468 0 0))) ||
     checkLpTreeL2Plus [negCosElimDag] (some negDemoGuard) [] negDualBox .guardPrune) = false := by
  decide +kernel

/-! ## 2. Real End-to-End JSON Pilot 1: `C3_s8_30_y4` (8 leaves, `dualChol` + `M_only`) -/

private theorem upsX_pos_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

private theorem deltaY_pos_C3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : Real.sqrt 8 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 80000 90000 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    constructor <;> (try norm_num) <;> nlinarith

/-- **Real JSON Pilot 1 (`shared_C3_s8_30_y4.json`)**:
Unrestricted `y4 ∈ [√8, 3]` endpoint-minimum property of `taum` on `[2, 2.52]^3 × [√8, 3] × [2, 2.52]^2`,
proved end-to-end from `PilotL2Plus.cert_C3_s8_30_y4_c3_m_only` (8 leaves, 1 `dualChol`, `M_only`). -/
theorem pilot_C3_s8_30_y4_unimodal {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : Real.sqrt 8 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    min (taum y1 y2 y3 (Real.sqrt 8) y5 y6) (taum y1 y2 y3 3 y5 y6) ≤
      taum y1 y2 y3 y4 y5 y6 := by
  have hord : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (Real.sqrt 8 ≤ a4 ∧ a4 ≤ 3) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) → a2 ≤ a3 →
      min (taum a1 a2 a3 (Real.sqrt 8) a5 a6) (taum a1 a2 a3 3 a5 a6) ≤
        taum a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23
    have hs8_lo : (1414213562373 / 500000000000 : ℝ) ≤ Real.sqrt 8 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    refine taum_min_at_endpoints_of_mOnly (by linarith) (by linarith) (by linarith) hs8_pos
      (fun q hq => deltaY_pos_C3 ha1 ha2 ha3 hq ha5 ha6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1])
        (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1]))
      (fun q hq => ?_) ha4
    set x : Fin 6 → ℝ := vec6 a1 a2 a3 q a5 a6
    have hxmem : (tBox box_C3_s8_30_y4_c3_m_only).mem x := by
      intro i
      fin_cases i <;>
        (dsimp [x, box_C3_s8_30_y4_c3_m_only, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
      · exact ha1
      · exact ha2
      · exact ha3
      · exact ⟨by linarith [hq.1], le_of_lt hq.2⟩
      · exact ha5
      · exact ha6
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp at hp; subst hp; exact h23
    have hpos := mOnly_pos_of_treeL2Plus 0 none box_C3_s8_30_y4_c3_m_only [(1, 2)]
      tree_C3_s8_30_y4_c3_m_only cert_C3_s8_30_y4_c3_m_only x hxmem hsym trivial
    simpa [mOnlyTarget, x, vec6] using le_of_lt hpos
  by_cases h23 : y2 ≤ y3
  · exact hord y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have h32 : y3 ≤ y2 := le_of_not_ge h23
    have h := hord y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    rw [← (taum_sym2 y1 y2 y3 (Real.sqrt 8) y5 y6).2, ← (taum_sym2 y1 y2 y3 3 y5 y6).2,
        ← (taum_sym2 y1 y2 y3 y4 y5 y6).2] at h
    exact h

/-! ## 3. Real End-to-End JSON Pilot 2: `nliLp_2390583444` (`lpIneqStatement_021`, 13 L, 2 `dualChol`) -/

private theorem deltaY_pos_2390583444 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 109 / 50) (h2 : 2 ≤ y2 ∧ y2 ≤ 109 / 50)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 109 / 50) (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    constructor <;> (try norm_num) <;> nlinarith

/-- **Real JSON Pilot 2 (`nliLp_2390583444.json`)**:
Verbatim end-to-end proof of `Kepler.Assembly.lpIneqStatement_021` (`2390583444`) wired directly
from `PilotL2Plus.cert_nliLp_2390583444_cos_elim` (13 leaves, 2 `dualChol`, 0-`atan` `CosElim`). -/
theorem pilot_nliLp_2390583444 : lpIneqStatement_021 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 109 / 50 := ⟨hy1.1, by linarith [hy1.2, (show (2.18 : ℝ) = 109 / 50 by norm_num)]⟩
  have h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 109 / 50 := ⟨hy2.1, by linarith [hy2.2, (show (2.18 : ℝ) = 109 / 50 by norm_num)]⟩
  have h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 109 / 50 := ⟨hy3.1, by linarith [hy3.2, (show (2.18 : ℝ) = 109 / 50 by norm_num)]⟩
  have h4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 9 / 4 := ⟨hy4.1, by linarith [hy4.2, (show (2.25 : ℝ) = 9 / 4 by norm_num)]⟩
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 9 / 4 := ⟨hy5.1, by linarith [hy5.2, (show (2.25 : ℝ) = 9 / 4 by norm_num)]⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 9 / 4 := ⟨hy6.1, by linarith [hy6.2, (show (2.25 : ℝ) = 9 / 4 by norm_num)]⟩
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hxmem : (tBox box_nliLp_2390583444_cos_elim).mem x := by
    intro i
    fin_cases i <;>
      (dsimp [x, box_nliLp_2390583444_cos_elim, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hpos_cert := cosElim_pos_of_treeL2Plus 0 false
    ⟨(32809221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩
    none box_nliLp_2390583444_cos_elim [] tree_nliLp_2390583444_cos_elim
    cert_nliLp_2390583444_cos_elim x hxmem (fun _ h => by cases h) trivial
  have hLc_cast : (qrToQ ⟨(32809221 : Int), 39999999⟩ : ℝ) = 32809221 / 40000000 := by
    dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hRm_cast : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = 1 / 1000000000000 := by
    dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hLy_cast : (fun i : Fin 6 => (qrToQ (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩
      ⟨(-99653 : Int), 499999⟩ ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩ i) : ℝ)) =
      vec6 (159149 / 1000000) (-(6203 / 31250)) (-(99653 / 500000))
           (590083 / 1000000) (-(888111 / 10000000)) (-(440923 / 5000000)) := by
    funext i
    fin_cases i <;>
      (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  rw [hLc_cast, hLy_cast, hRm_cast] at hpos_cert
  set L : ℝ := 32809221 / 40000000 +
    (y1 * (159149 / 1000000) + y2 * -(6203 / 31250) + y3 * -(99653 / 500000) +
     y4 * (590083 / 1000000) + y5 * -(888111 / 10000000) + y6 * -(440923 / 5000000))
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hL_lo : (105 / 100 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_hi : L ≤ (135 / 100 : ℝ) := by dsimp only [L]; linarith
  have hL_abs : |L - Real.pi / 2| ≤ 53 / 100 := by
    rw [abs_le]; constructor <;> linarith
  have hrem_ok : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ 1 / 1000000000000 := by
    have hpow : |L - Real.pi / 2| ^ 13 ≤ (53 / 100 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (abs_nonneg _) hL_abs 13
    have hnum : (53 / 100 : ℝ) ^ 13 / 6227020800 ≤ 1 / 1000000000000 := by norm_num
    linarith
  have hcert_eq : (negSinPoly11 (L - Real.pi / 2) - 1 / 1000000000000) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) * Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      cosElimTarget 0 false (32809221 / 40000000)
        (vec6 (159149 / 1000000) (-(6203 / 31250)) (-(99653 / 500000))
              (590083 / 1000000) (-(888111 / 10000000)) (-(440923 / 5000000)))
        (1 / 1000000000000) x := by
    unfold cosElimTarget
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.sum_univ_six, x, vec6, L]
  have hgt := dihY_gt_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    (L := L) (rem := 1 / 1000000000000)
    (by linarith) (deltaY_pos_2390583444 h1 h2 h3 h4 h5 h6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (by linarith) (by linarith) hrem_ok (by rw [hcert_eq]; exact hpos_cert)
  have hf1 : (0.0012 : ℝ) = 3 / 2500 := by norm_num
  have hf2 : (1.08627 : ℝ) = 108627 / 100000 := by norm_num
  have hf3 : (0.159149 : ℝ) = 159149 / 1000000 := by norm_num
  have hf4 : (0.198496 : ℝ) = 6203 / 31250 := by norm_num
  have hf5 : (2.1 : ℝ) = 21 / 10 := by norm_num
  have hf6 : (0.199306 : ℝ) = 99653 / 500000 := by norm_num
  have hf7 : (0.590083 : ℝ) = 590083 / 1000000 := by norm_num
  have hf8 : (0.0888111 : ℝ) = 888111 / 10000000 := by norm_num
  have hf9 : (2.25 : ℝ) = 9 / 4 := by norm_num
  have hf10 : (0.0881846 : ℝ) = 440923 / 5000000 := by norm_num
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
  dsimp only [L] at hgt
  linarith

end Kepler.Nli.Engines.LpCompact.NegCtlL2Plus
