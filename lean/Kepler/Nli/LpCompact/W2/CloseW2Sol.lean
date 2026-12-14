/-
Kepler.Nli.LpCompact.W2.CloseW2Sol — Wave W2 SolTan LP NLI Closures (all 4 theorems).
Uses `useSq=false` on `nliLp_7726998381` (6 shards) and `nliLp_8611785756` (4 shards).
Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Nli.LpCompact.W2.HelpersW2
import Kepler.Nli.LpCompact.W2.Cert_nliLp_8611785756_sol_tan_S0
import Kepler.Nli.LpCompact.W2.Cert_nliLp_8611785756_sol_tan_S1
import Kepler.Nli.LpCompact.W2.Cert_nliLp_8611785756_sol_tan_S2
import Kepler.Nli.LpCompact.W2.Cert_nliLp_8611785756_sol_tan_S3
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S0
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S1
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S2
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S3
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S4
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S5
import Kepler.Nli.LpCompact.W2.Cert_nliLp_6224332984_sol_tan_S6
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7726998381_sol_tan_S0
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7726998381_sol_tan_S1
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7726998381_sol_tan_S2
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7726998381_sol_tan_S3
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7726998381_sol_tan_S4
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7726998381_sol_tan_S5
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S0
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S1
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S2
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S3
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S4
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S5
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S6
import Kepler.Nli.LpCompact.W2.Cert_nliLp_7394240696_sol_tan_S7

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_050 lpIneqStatement_062 lpIneqStatement_083 lpIneqStatement_084)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

theorem lpW2_8611785756 : lpIneqStatement_050 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → (25 / 4 : ℝ) ≤ y4 + y5 + y6 → y1 ≤ y2 → y2 ≤ y3 → 2 * ((1029 / 2000 : ℝ) + (y1 * -(3 / 25 : ℝ) + y2 * -(3 / 25 : ℝ) + y3 * -(3 / 25 : ℝ) + y4 * (2 / 25 : ℝ) + y5 * (2 / 25 : ℝ) + y6 * (2 / 25 : ℝ))) < solY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.16 : ℝ) = (4 / 25 : ℝ) := (by norm_num); have hfl2 : (0.24 : ℝ) = (6 / 25 : ℝ) := (by norm_num); have hfl3 : (0.589 : ℝ) = (589 / 1000 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl7 : (6.0 : ℝ) = (6 : ℝ) := (by norm_num); have hfl8 : (6.25 : ℝ) = (25 / 4 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    by_cases hg : y4 + y5 + y6 < 25 / 4
    · exact Or.inr hg
    · refine Or.inl ?_
      have hge : (25 / 4 : ℝ) ≤ y4 + y5 + y6 := le_of_not_gt hg
      have hcmp : 2 * ((1029 / 2000 : ℝ) + (y1 * -(3 / 25 : ℝ) + y2 * -(3 / 25 : ℝ) + y3 * -(3 / 25 : ℝ) + y4 * (2 / 25 : ℝ) + y5 * (2 / 25 : ℝ) + y6 * (2 / 25 : ℝ))) < solY y1 y2 y3 y4 y5 y6 := s3_sort_6 (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (25 / 4 : ℝ) ≤ a4 + a5 + a6 → 2 * ((1029 / 2000 : ℝ) + (a1 * -(3 / 25 : ℝ) + a2 * -(3 / 25 : ℝ) + a3 * -(3 / 25 : ℝ) + a4 * (2 / 25 : ℝ) + a5 * (2 / 25 : ℝ) + a6 * (2 / 25 : ℝ))) < solY a1 a2 a3 a4 a5 a6)
        (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 hga => by have := h h2 h1 h3 h5 h4 h6 (by linarith); rw [← solY_swap12 a1 a2 a3 a4 a5 a6] at this; linarith)
        (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 hga => by have := h h1 h3 h2 h4 h6 h5 (by linarith); rw [← solY_swap23 a1 a2 a3 a4 a5 a6] at this; linarith)
        (fun a1 a2 a3 a4 a5 a6 h12 h23 h1 h2 h3 h4 h5 h6 hga => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hga h12 h23)
        y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 hge
      linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hge hsp0 hsp1
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have huc_c : (qrToQ ⟨(1029 : Int), 1999⟩ : ℝ) = (1029 / 2000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 499999999999⟩ : ℝ) = (1 / 500000000000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have huy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-3 : Int), 24⟩ ⟨(-3 : Int), 24⟩ ⟨(-3 : Int), 24⟩ ⟨(2 : Int), 24⟩ ⟨(2 : Int), 24⟩ ⟨(2 : Int), 24⟩ i) : ℝ)) = vec6 (-(3 / 25 : ℝ)) (-(3 / 25 : ℝ)) (-(3 / 25 : ℝ)) ((2 / 25 : ℝ)) ((2 / 25 : ℝ)) ((2 / 25 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkSolTanAdapter false false ⟨(1029 : Int), 1999⟩ (vec6 ⟨(-3 : Int), 24⟩ ⟨(-3 : Int), 24⟩ ⟨(-3 : Int), 24⟩ ⟨(2 : Int), 24⟩ ⟨(2 : Int), 24⟩ ⟨(2 : Int), 24⟩) ⟨(1 : Int), 499999999999⟩] (some ⟨⟨(25 : Int), 3⟩, vec6 ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩⟩) [(0, 1), (1, 2)] b t → (tBox b).mem x → 0 < solTanTarget false false (1029 / 2000 : ℝ) (vec6 (-(3 / 25 : ℝ)) (-(3 / 25 : ℝ)) (-(3 / 25 : ℝ)) ((2 / 25 : ℝ)) ((2 / 25 : ℝ)) ((2 / 25 : ℝ))) (1 / 500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := solTan_pos_of_treeOK false false ⟨(1029 : Int), 1999⟩ (vec6 ⟨(-3 : Int), 24⟩ ⟨(-3 : Int), 24⟩ ⟨(-3 : Int), 24⟩ ⟨(2 : Int), 24⟩ ⟨(2 : Int), 24⟩ ⟨(2 : Int), 24⟩) ⟨(1 : Int), 499999999999⟩ (some ⟨⟨(25 : Int), 3⟩, vec6 ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩⟩) b [(0, 1), (1, 2)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact hsp0; exact hsp1) (by dsimp [guardActive, guardVal, x]; simp only [Fin.sum_univ_six, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num; linarith); rwa [huc_c, huy_c, hRm_c] at hp
  have hpos : 0 < solTanTarget false false (1029 / 2000 : ℝ) (vec6 (-(3 / 25 : ℝ)) (-(3 / 25 : ℝ)) (-(3 / 25 : ℝ)) ((2 / 25 : ℝ)) ((2 / 25 : ℝ)) ((2 / 25 : ℝ))) (1 / 500000000000 : ℝ) x := by
    by_cases hc_3_4610 : y4 ≤ (113 / 50 : ℝ)
    · by_cases hc_5_3492 : y6 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_6179 : y5 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_8611785756_sol_tan_s0 tree_nliLp_8611785756_sol_tan_s0 (lpCert cert_nliLp_8611785756_sol_tan_s0) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_8611785756_sol_tan_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hc_3_4610⟩; exact ⟨hb5.1, hc_4_6179⟩; exact ⟨hb6.1, hc_5_3492⟩
        · exact hrun box_nliLp_8611785756_sol_tan_s1 tree_nliLp_8611785756_sol_tan_s1 (lpCert cert_nliLp_8611785756_sol_tan_s1) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_8611785756_sol_tan_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hc_3_4610⟩; exact ⟨le_of_not_ge hc_4_6179, hb5.2⟩; exact ⟨hb6.1, hc_5_3492⟩
      · exact hrun box_nliLp_8611785756_sol_tan_s2 tree_nliLp_8611785756_sol_tan_s2 (lpCert cert_nliLp_8611785756_sol_tan_s2) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_8611785756_sol_tan_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hc_3_4610⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨le_of_not_ge hc_5_3492, hb6.2⟩
    · exact hrun box_nliLp_8611785756_sol_tan_s3 tree_nliLp_8611785756_sol_tan_s3 (lpCert cert_nliLp_8611785756_sol_tan_s3) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_8611785756_sol_tan_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨le_of_not_ge hc_3_4610, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := solY_of_solTan_box (U_up := (3993 / 10000 : ℝ)) false false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) (by norm_num) (by norm_num) (fun hsq => by cases hsq) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW2_6224332984 : lpIneqStatement_062 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → (25 / 4 : ℝ) ≤ y4 + y5 + y6 → y1 ≤ y2 → y2 ≤ y3 → 2 * ((5841 / 8000 : ℝ) + (y1 * -(39 / 200 : ℝ) + y2 * -(39 / 200 : ℝ) + y3 * -(39 / 200 : ℝ) + y4 * (47 / 400 : ℝ) + y5 * (47 / 400 : ℝ) + y6 * (47 / 400 : ℝ))) < solY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.235 : ℝ) = (47 / 200 : ℝ) := (by norm_num); have hfl2 : (0.39 : ℝ) = (39 / 100 : ℝ) := (by norm_num); have hfl3 : (0.589 : ℝ) = (589 / 1000 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (6.0 : ℝ) = (6 : ℝ) := (by norm_num); have hfl7 : (6.25 : ℝ) = (25 / 4 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    by_cases hg : y4 + y5 + y6 < 25 / 4
    · exact Or.inr hg
    · refine Or.inl ?_
      have hge : (25 / 4 : ℝ) ≤ y4 + y5 + y6 := le_of_not_gt hg
      have hcmp : 2 * ((5841 / 8000 : ℝ) + (y1 * -(39 / 200 : ℝ) + y2 * -(39 / 200 : ℝ) + y3 * -(39 / 200 : ℝ) + y4 * (47 / 400 : ℝ) + y5 * (47 / 400 : ℝ) + y6 * (47 / 400 : ℝ))) < solY y1 y2 y3 y4 y5 y6 := s3_sort_6 (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (25 / 4 : ℝ) ≤ a4 + a5 + a6 → 2 * ((5841 / 8000 : ℝ) + (a1 * -(39 / 200 : ℝ) + a2 * -(39 / 200 : ℝ) + a3 * -(39 / 200 : ℝ) + a4 * (47 / 400 : ℝ) + a5 * (47 / 400 : ℝ) + a6 * (47 / 400 : ℝ))) < solY a1 a2 a3 a4 a5 a6)
        (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 hga => by have := h h2 h1 h3 h5 h4 h6 (by linarith); rw [← solY_swap12 a1 a2 a3 a4 a5 a6] at this; linarith)
        (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 hga => by have := h h1 h3 h2 h4 h6 h5 (by linarith); rw [← solY_swap23 a1 a2 a3 a4 a5 a6] at this; linarith)
        (fun a1 a2 a3 a4 a5 a6 h12 h23 h1 h2 h3 h4 h5 h6 hga => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hga h12 h23)
        y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 hge
      linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hge hsp0 hsp1
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have huc_c : (qrToQ ⟨(5841 : Int), 7999⟩ : ℝ) = (5841 / 8000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 249999999999⟩ : ℝ) = (1 / 250000000000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have huy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-39 : Int), 199⟩ ⟨(-39 : Int), 199⟩ ⟨(-39 : Int), 199⟩ ⟨(47 : Int), 399⟩ ⟨(47 : Int), 399⟩ ⟨(47 : Int), 399⟩ i) : ℝ)) = vec6 (-(39 / 200 : ℝ)) (-(39 / 200 : ℝ)) (-(39 / 200 : ℝ)) ((47 / 400 : ℝ)) ((47 / 400 : ℝ)) ((47 / 400 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkSolTanAdapter false false ⟨(5841 : Int), 7999⟩ (vec6 ⟨(-39 : Int), 199⟩ ⟨(-39 : Int), 199⟩ ⟨(-39 : Int), 199⟩ ⟨(47 : Int), 399⟩ ⟨(47 : Int), 399⟩ ⟨(47 : Int), 399⟩) ⟨(1 : Int), 249999999999⟩] (some ⟨⟨(25 : Int), 3⟩, vec6 ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩⟩) [(0, 1), (1, 2)] b t → (tBox b).mem x → 0 < solTanTarget false false (5841 / 8000 : ℝ) (vec6 (-(39 / 200 : ℝ)) (-(39 / 200 : ℝ)) (-(39 / 200 : ℝ)) ((47 / 400 : ℝ)) ((47 / 400 : ℝ)) ((47 / 400 : ℝ))) (1 / 250000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := solTan_pos_of_treeOK false false ⟨(5841 : Int), 7999⟩ (vec6 ⟨(-39 : Int), 199⟩ ⟨(-39 : Int), 199⟩ ⟨(-39 : Int), 199⟩ ⟨(47 : Int), 399⟩ ⟨(47 : Int), 399⟩ ⟨(47 : Int), 399⟩) ⟨(1 : Int), 249999999999⟩ (some ⟨⟨(25 : Int), 3⟩, vec6 ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(0 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩ ⟨(-1 : Int), 0⟩⟩) b [(0, 1), (1, 2)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact hsp0; exact hsp1) (by dsimp [guardActive, guardVal, x]; simp only [Fin.sum_univ_six, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num; linarith); rwa [huc_c, huy_c, hRm_c] at hp
  have hpos : 0 < solTanTarget false false (5841 / 8000 : ℝ) (vec6 (-(39 / 200 : ℝ)) (-(39 / 200 : ℝ)) (-(39 / 200 : ℝ)) ((47 / 400 : ℝ)) ((47 / 400 : ℝ)) ((47 / 400 : ℝ))) (1 / 250000000000 : ℝ) x := by
    by_cases hc_0_7747 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_3579 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_2_5632 : y3 ≤ (113 / 50 : ℝ)
        · by_cases hc_3_8442 : y4 ≤ (113 / 50 : ℝ)
          · by_cases hc_4_4216 : y5 ≤ (113 / 50 : ℝ)
            · exact hrun box_nliLp_6224332984_sol_tan_s0 tree_nliLp_6224332984_sol_tan_s0 (lpCert cert_nliLp_6224332984_sol_tan_s0) fun i => by
                fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_7747⟩; exact ⟨hb2.1, hc_1_3579⟩; exact ⟨hb3.1, hc_2_5632⟩; exact ⟨hb4.1, hc_3_8442⟩; exact ⟨hb5.1, hc_4_4216⟩; exact ⟨hb6.1, hb6.2⟩
            · exact hrun box_nliLp_6224332984_sol_tan_s1 tree_nliLp_6224332984_sol_tan_s1 (lpCert cert_nliLp_6224332984_sol_tan_s1) fun i => by
                fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_7747⟩; exact ⟨hb2.1, hc_1_3579⟩; exact ⟨hb3.1, hc_2_5632⟩; exact ⟨hb4.1, hc_3_8442⟩; exact ⟨le_of_not_ge hc_4_4216, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_6224332984_sol_tan_s2 tree_nliLp_6224332984_sol_tan_s2 (lpCert cert_nliLp_6224332984_sol_tan_s2) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_7747⟩; exact ⟨hb2.1, hc_1_3579⟩; exact ⟨hb3.1, hc_2_5632⟩; exact ⟨le_of_not_ge hc_3_8442, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
        · by_cases hc_3_8442 : y4 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_6224332984_sol_tan_s3 tree_nliLp_6224332984_sol_tan_s3 (lpCert cert_nliLp_6224332984_sol_tan_s3) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_7747⟩; exact ⟨hb2.1, hc_1_3579⟩; exact ⟨le_of_not_ge hc_2_5632, hb3.2⟩; exact ⟨hb4.1, hc_3_8442⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_6224332984_sol_tan_s4 tree_nliLp_6224332984_sol_tan_s4 (lpCert cert_nliLp_6224332984_sol_tan_s4) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_7747⟩; exact ⟨hb2.1, hc_1_3579⟩; exact ⟨le_of_not_ge hc_2_5632, hb3.2⟩; exact ⟨le_of_not_ge hc_3_8442, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_6224332984_sol_tan_s5 tree_nliLp_6224332984_sol_tan_s5 (lpCert cert_nliLp_6224332984_sol_tan_s5) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_7747⟩; exact ⟨le_of_not_ge hc_1_3579, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_6224332984_sol_tan_s6 tree_nliLp_6224332984_sol_tan_s6 (lpCert cert_nliLp_6224332984_sol_tan_s6) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_6224332984_sol_tan_s6, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge hc_0_7747, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := solY_of_solTan_box (U_up := (44843 / 100000 : ℝ)) false false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) (by norm_num) (by norm_num) (fun hsq => by cases hsq) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW2_7726998381 : lpIneqStatement_083 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y1 ≤ y2 → y2 ≤ y3 → solY y1 y2 y3 y4 y5 y6 < 2 * (-(4819 / 20000 : ℝ) + (y1 * -(151 / 2000 : ℝ) + y2 * -(151 / 2000 : ℝ) + y3 * -(151 / 2000 : ℝ) + y4 * (101 / 625 : ℝ) + y5 * (101 / 625 : ℝ) + y6 * (101 / 625 : ℝ))) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.151 : ℝ) = (151 / 1000 : ℝ) := (by norm_num); have hfl2 : (0.3232 : ℝ) = (202 / 625 : ℝ) := (by norm_num); have hfl3 : (0.5513 : ℝ) = (5513 / 10000 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (6.0 : ℝ) = (6 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hcmp : solY y1 y2 y3 y4 y5 y6 < 2 * (-(4819 / 20000 : ℝ) + (y1 * -(151 / 2000 : ℝ) + y2 * -(151 / 2000 : ℝ) + y3 * -(151 / 2000 : ℝ) + y4 * (101 / 625 : ℝ) + y5 * (101 / 625 : ℝ) + y6 * (101 / 625 : ℝ))) := s3_sort_6 (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → solY a1 a2 a3 a4 a5 a6 < 2 * (-(4819 / 20000 : ℝ) + (a1 * -(151 / 2000 : ℝ) + a2 * -(151 / 2000 : ℝ) + a3 * -(151 / 2000 : ℝ) + a4 * (101 / 625 : ℝ) + a5 * (101 / 625 : ℝ) + a6 * (101 / 625 : ℝ))))
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h2 h1 h3 h5 h4 h6; rw [← solY_swap12 a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← solY_swap23 a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h12 h23 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h12 h23)
      y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have huc_c : (qrToQ ⟨(-4819 : Int), 19999⟩ : ℝ) = -(4819 / 20000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hRm_c : (qrToQ ⟨(23 : Int), 999999999999⟩ : ℝ) = (23 / 1000000000000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have huy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-151 : Int), 1999⟩ ⟨(-151 : Int), 1999⟩ ⟨(-151 : Int), 1999⟩ ⟨(101 : Int), 624⟩ ⟨(101 : Int), 624⟩ ⟨(101 : Int), 624⟩ i) : ℝ)) = vec6 (-(151 / 2000 : ℝ)) (-(151 / 2000 : ℝ)) (-(151 / 2000 : ℝ)) ((101 / 625 : ℝ)) ((101 / 625 : ℝ)) ((101 / 625 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkSolTanAdapter true false ⟨(-4819 : Int), 19999⟩ (vec6 ⟨(-151 : Int), 1999⟩ ⟨(-151 : Int), 1999⟩ ⟨(-151 : Int), 1999⟩ ⟨(101 : Int), 624⟩ ⟨(101 : Int), 624⟩ ⟨(101 : Int), 624⟩) ⟨(23 : Int), 999999999999⟩] none [(0, 1), (1, 2)] b t → (tBox b).mem x → 0 < solTanTarget true false (-(4819 / 20000 : ℝ)) (vec6 (-(151 / 2000 : ℝ)) (-(151 / 2000 : ℝ)) (-(151 / 2000 : ℝ)) ((101 / 625 : ℝ)) ((101 / 625 : ℝ)) ((101 / 625 : ℝ))) (23 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := solTan_pos_of_treeOK true false ⟨(-4819 : Int), 19999⟩ (vec6 ⟨(-151 : Int), 1999⟩ ⟨(-151 : Int), 1999⟩ ⟨(-151 : Int), 1999⟩ ⟨(101 : Int), 624⟩ ⟨(101 : Int), 624⟩ ⟨(101 : Int), 624⟩) ⟨(23 : Int), 999999999999⟩ none b [(0, 1), (1, 2)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact hsp0; exact hsp1) trivial; rwa [huc_c, huy_c, hRm_c] at hp
  have hpos : 0 < solTanTarget true false (-(4819 / 20000 : ℝ)) (vec6 (-(151 / 2000 : ℝ)) (-(151 / 2000 : ℝ)) (-(151 / 2000 : ℝ)) ((101 / 625 : ℝ)) ((101 / 625 : ℝ)) ((101 / 625 : ℝ))) (23 / 1000000000000 : ℝ) x := by
    by_cases hc_0_5549 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_5714 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_2_9475 : y3 ≤ (113 / 50 : ℝ)
        · by_cases hc_3_3864 : y4 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_7726998381_sol_tan_s0 tree_nliLp_7726998381_sol_tan_s0 (lpCert cert_nliLp_7726998381_sol_tan_s0) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_7726998381_sol_tan_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_5549⟩; exact ⟨hb2.1, hc_1_5714⟩; exact ⟨hb3.1, hc_2_9475⟩; exact ⟨hb4.1, hc_3_3864⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_7726998381_sol_tan_s1 tree_nliLp_7726998381_sol_tan_s1 (lpCert cert_nliLp_7726998381_sol_tan_s1) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_7726998381_sol_tan_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_5549⟩; exact ⟨hb2.1, hc_1_5714⟩; exact ⟨hb3.1, hc_2_9475⟩; exact ⟨le_of_not_ge hc_3_3864, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_7726998381_sol_tan_s2 tree_nliLp_7726998381_sol_tan_s2 (lpCert cert_nliLp_7726998381_sol_tan_s2) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_7726998381_sol_tan_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_5549⟩; exact ⟨hb2.1, hc_1_5714⟩; exact ⟨le_of_not_ge hc_2_9475, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7726998381_sol_tan_s3 tree_nliLp_7726998381_sol_tan_s3 (lpCert cert_nliLp_7726998381_sol_tan_s3) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7726998381_sol_tan_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_5549⟩; exact ⟨le_of_not_ge hc_1_5714, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · by_cases hc_1_5714 : y2 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_7726998381_sol_tan_s4 tree_nliLp_7726998381_sol_tan_s4 (lpCert cert_nliLp_7726998381_sol_tan_s4) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7726998381_sol_tan_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge hc_0_5549, hb1.2⟩; exact ⟨hb2.1, hc_1_5714⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7726998381_sol_tan_s5 tree_nliLp_7726998381_sol_tan_s5 (lpCert cert_nliLp_7726998381_sol_tan_s5) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7726998381_sol_tan_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge hc_0_5549, hb1.2⟩; exact ⟨le_of_not_ge hc_1_5714, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := solY_of_solTan_box (U_up := (2111 / 4000 : ℝ)) true false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) (by norm_num) (by norm_num) (fun hsq => by cases hsq) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW2_7394240696 : lpIneqStatement_084 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y1 ≤ y2 → y2 ≤ y3 → 2 * ((6621 / 8000 : ℝ) + (y1 * -(19 / 100 : ℝ) + y2 * -(19 / 100 : ℝ) + y3 * -(19 / 100 : ℝ) + y4 * (49 / 500 : ℝ) + y5 * (49 / 500 : ℝ) + y6 * (49 / 500 : ℝ))) < solY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.196 : ℝ) = (49 / 250 : ℝ) := (by norm_num); have hfl2 : (0.38 : ℝ) = (19 / 50 : ℝ) := (by norm_num); have hfl3 : (0.55125 : ℝ) = (441 / 800 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (6.0 : ℝ) = (6 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hcmp : 2 * ((6621 / 8000 : ℝ) + (y1 * -(19 / 100 : ℝ) + y2 * -(19 / 100 : ℝ) + y3 * -(19 / 100 : ℝ) + y4 * (49 / 500 : ℝ) + y5 * (49 / 500 : ℝ) + y6 * (49 / 500 : ℝ))) < solY y1 y2 y3 y4 y5 y6 := s3_sort_6 (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → 2 * ((6621 / 8000 : ℝ) + (a1 * -(19 / 100 : ℝ) + a2 * -(19 / 100 : ℝ) + a3 * -(19 / 100 : ℝ) + a4 * (49 / 500 : ℝ) + a5 * (49 / 500 : ℝ) + a6 * (49 / 500 : ℝ))) < solY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h2 h1 h3 h5 h4 h6; rw [← solY_swap12 a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← solY_swap23 a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h12 h23 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h12 h23)
      y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have huc_c : (qrToQ ⟨(6621 : Int), 7999⟩ : ℝ) = (6621 / 8000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have huy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ i) : ℝ)) = vec6 (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkSolTanAdapter false false ⟨(6621 : Int), 7999⟩ (vec6 ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩) ⟨(3 : Int), 999999999999⟩] none [(0, 1), (1, 2)] b t → (tBox b).mem x → 0 < solTanTarget false false (6621 / 8000 : ℝ) (vec6 (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := solTan_pos_of_treeOK false false ⟨(6621 : Int), 7999⟩ (vec6 ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩) ⟨(3 : Int), 999999999999⟩ none b [(0, 1), (1, 2)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact hsp0; exact hsp1) trivial; rwa [huc_c, huy_c, hRm_c] at hp
  have hpos : 0 < solTanTarget false false (6621 / 8000 : ℝ) (vec6 (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    by_cases hc_0_9299 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_8977 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_2_3957 : y3 ≤ (113 / 50 : ℝ)
        · by_cases hc_3_6047 : y4 ≤ (113 / 50 : ℝ)
          · by_cases hc_4_7294 : y5 ≤ (113 / 50 : ℝ)
            · by_cases hc_5_4042 : y6 ≤ (113 / 50 : ℝ)
              · exact hrun box_nliLp_7394240696_sol_tan_s0 tree_nliLp_7394240696_sol_tan_s0 (lpCert cert_nliLp_7394240696_sol_tan_s0) fun i => by
                  fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨hb2.1, hc_1_8977⟩; exact ⟨hb3.1, hc_2_3957⟩; exact ⟨hb4.1, hc_3_6047⟩; exact ⟨hb5.1, hc_4_7294⟩; exact ⟨hb6.1, hc_5_4042⟩
              · exact hrun box_nliLp_7394240696_sol_tan_s1 tree_nliLp_7394240696_sol_tan_s1 (lpCert cert_nliLp_7394240696_sol_tan_s1) fun i => by
                  fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨hb2.1, hc_1_8977⟩; exact ⟨hb3.1, hc_2_3957⟩; exact ⟨hb4.1, hc_3_6047⟩; exact ⟨hb5.1, hc_4_7294⟩; exact ⟨le_of_not_ge hc_5_4042, hb6.2⟩
            · exact hrun box_nliLp_7394240696_sol_tan_s2 tree_nliLp_7394240696_sol_tan_s2 (lpCert cert_nliLp_7394240696_sol_tan_s2) fun i => by
                fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨hb2.1, hc_1_8977⟩; exact ⟨hb3.1, hc_2_3957⟩; exact ⟨hb4.1, hc_3_6047⟩; exact ⟨le_of_not_ge hc_4_7294, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_7394240696_sol_tan_s3 tree_nliLp_7394240696_sol_tan_s3 (lpCert cert_nliLp_7394240696_sol_tan_s3) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨hb2.1, hc_1_8977⟩; exact ⟨hb3.1, hc_2_3957⟩; exact ⟨le_of_not_ge hc_3_6047, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
        · by_cases hc_3_6047 : y4 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_7394240696_sol_tan_s4 tree_nliLp_7394240696_sol_tan_s4 (lpCert cert_nliLp_7394240696_sol_tan_s4) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨hb2.1, hc_1_8977⟩; exact ⟨le_of_not_ge hc_2_3957, hb3.2⟩; exact ⟨hb4.1, hc_3_6047⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_7394240696_sol_tan_s5 tree_nliLp_7394240696_sol_tan_s5 (lpCert cert_nliLp_7394240696_sol_tan_s5) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨hb2.1, hc_1_8977⟩; exact ⟨le_of_not_ge hc_2_3957, hb3.2⟩; exact ⟨le_of_not_ge hc_3_6047, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7394240696_sol_tan_s6 tree_nliLp_7394240696_sol_tan_s6 (lpCert cert_nliLp_7394240696_sol_tan_s6) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s6, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨hb1.1, hc_0_9299⟩; exact ⟨le_of_not_ge hc_1_8977, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_7394240696_sol_tan_s7 tree_nliLp_7394240696_sol_tan_s7 (lpCert cert_nliLp_7394240696_sol_tan_s7) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7394240696_sol_tan_s7, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge hc_0_9299, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := solY_of_solTan_box (U_up := (42851 / 100000 : ℝ)) false false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) (by norm_num) (by norm_num) (fun hsq => by cases hsq) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

end Kepler.Nli.LpCompact.W2
