/-
Kepler.Nli.LpCompact.CloseW1Simplex — Wave W1 Simplex & Shared-C1 Closures (`7761782916`, `1395142356`).

- `lpW1_7761782916` (`lpIneqStatement_063`): `C1_std6_c171` + `simplex_dir_conc` (3 shards) + 4 faces.
- `lpW1_1395142356` (`lpIneqStatement_085`): `C1_std6_c171` + 3 faces + 0-leaf face-L0 `HHH ← 7761782916@HHH`.

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Nli.LpCompact.CloseW1Shared
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_simplex_dir_conc_S0
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_simplex_dir_conc_S1
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_simplex_dir_conc_S2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_face_3d_LLH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_face_3d_LHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_face_3d_HHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7761782916_face_3d_SimpVtx_225_2_2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1395142356_face_3d_LLL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1395142356_face_3d_LLH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1395142356_face_3d_LHH

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_063 lpIneqStatement_085)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

/-! ## 1. Simplex Directional Concavity on `[2, 2.52]^3 × {2} × [2, 9/4]^2`, `y5 + y6 ≤ 17/4` -/

private theorem simplexConc_pos_sorted {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4)
    (h12 : y1 ≤ y2) (hsum : y5 + y6 ≤ 17 / 4) :
    0 < simplexConcTarget (vec6 y1 y2 y3 2 y5 y6) := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 2 y5 y6
  have hsym : ∀ p ∈ ([(0, 1)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
    intro p hp; simp at hp; subst hp; exact h12
  have hgd : guardActive (some ⟨⟨-17, 3⟩, vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩⟩) x := by
    show guardVal _ x ≤ 0
    unfold guardVal; simp only [Fin.sum_univ_six, x, vec6, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
    norm_num; linarith
  by_cases hc1 : y1 ≤ 113 / 50
  · by_cases hc2 : y2 ≤ 113 / 50
    · exact simplexConc_pos_of_treeOK _ _ _ _ (lpCert cert_nliLp_7761782916_simplex_dir_conc_s0) x (fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7761782916_simplex_dir_conc_s0, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith)) hsym hgd
    · exact simplexConc_pos_of_treeOK _ _ _ _ (lpCert cert_nliLp_7761782916_simplex_dir_conc_s1) x (fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7761782916_simplex_dir_conc_s1, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith)) hsym hgd
  · exact simplexConc_pos_of_treeOK _ _ _ _ (lpCert cert_nliLp_7761782916_simplex_dir_conc_s2) x (fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7761782916_simplex_dir_conc_s2, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith)) hsym hgd

/-- Segment endpoint minimum on `y4 + y5 = 25/4 - y6` without requiring `y1 ≤ y2`. -/
private theorem taum_simplex_seg_min {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6) (hsum : y4 + y5 + y6 = 25 / 4) :
    min (taum y1 y2 y3 (17 / 4 - y6) 2 y6) (taum y1 y2 y3 2 (17 / 4 - y6) y6) ≤
      taum y1 y2 y3 y4 y5 y6 := by
  have hcore : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      a1 ≤ a2 → 2 ≤ a4 → 2 ≤ a5 → 2 ≤ a6 → a4 + a5 + a6 = 25 / 4 →
      min (taum a1 a2 a3 (17 / 4 - a6) 2 a6) (taum a1 a2 a3 2 (17 / 4 - a6) a6) ≤
        taum a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 h12 ha4 ha5 ha6 hsm
    have ha4_eq : a4 = 25 / 4 - a6 - a5 := by linarith
    have ha5_mem : a5 ∈ Set.Icc (2 : ℝ) (17 / 4 - a6) := ⟨ha5, by linarith⟩
    have ha6_le : a6 ≤ 9 / 4 := by linarith
    have hseg := taum_simplex_min_at_endpoints (y1 := a1) (y2 := a2) (y3 := a3) (y6 := a6)
      (a := 2) (b := 17 / 4 - a6) (t := a5)
      (by linarith) (by linarith) (by linarith)
      (fun s hs => deltaY_pos_252_30_4 ha1 ha2 ha3 ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨hs.1, by linarith [hs.2]⟩ ⟨ha6, by linarith⟩)
      (fun s hs => upsX_pos_tri (by linarith) (by linarith) (by linarith [hs.2])
        (by linarith [hs.1, ha2.1, ha3.1]) (by linarith [hs.2, ha2.1, ha3.2]) (by linarith [hs.2, ha2.2, ha3.1]))
      (fun s hs => upsX_pos_tri (by linarith) (by linarith) (by linarith [hs.1])
        (by linarith [hs.2, ha1.1, ha3.1]) (by linarith [hs.1, ha1.1, ha3.2]) (by linarith [hs.1, ha1.2, ha3.1]))
      (upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith [ha1.1, ha2.1]) (by linarith [ha1.1, ha2.2]) (by linarith [ha1.2, ha2.1]))
      (fun s hs => simplexConc_pos_sorted ha1 ha2 ha3 ⟨le_of_lt hs.1, by linarith [hs.2]⟩
        ⟨ha6, ha6_le⟩ h12 (by linarith [hs.2]))
      ha5_mem
    have he1 : 25 / 4 - a6 - 2 = 17 / 4 - a6 := by ring
    have he2 : 25 / 4 - a6 - (17 / 4 - a6) = 2 := by ring
    rw [he1, he2, ← ha4_eq] at hseg
    exact hseg
  by_cases h12 : y1 ≤ y2
  · exact hcore y1 y2 y3 y4 y5 y6 h1 h2 h3 h12 h4 h5 h6 hsum
  · have h := hcore y2 y1 y3 y5 y4 y6 h2 h1 h3 (le_of_not_ge h12) h5 h4 h6 (by linarith)
    rw [taum_swap12 y2 y1 y3 (17 / 4 - y6) 2 y6, taum_swap12 y2 y1 y3 2 (17 / 4 - y6) y6,
      taum_swap12 y2 y1 y3 y5 y4 y6, min_comm] at h
    exact h

/-- Full 2-simplex vertex reduction on `y4, y5, y6 ≥ 2, y4 + y5 + y6 = 25/4`. -/
private theorem taum_simplex_ge_vertices {y1 y2 y3 y4 y5 y6 K : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6) (hsum : y4 + y5 + y6 = 25 / 4)
    (hv4 : K < taum y1 y2 y3 (9 / 4) 2 2)
    (hv5 : K < taum y1 y2 y3 2 (9 / 4) 2)
    (hv6 : K < taum y1 y2 y3 2 2 (9 / 4)) :
    K < taum y1 y2 y3 y4 y5 y6 := by
  have h17 : (17 / 4 - 2 : ℝ) = 9 / 4 := by norm_num
  have hstep1 := taum_simplex_seg_min h1 h2 h3 h4 h5 h6 hsum
  have he1 : K < taum y1 y2 y3 (17 / 4 - y6) 2 y6 := by
    rw [taum_swap23]
    have hs := taum_simplex_seg_min h1 h3 h2 (y4 := 17 / 4 - y6) (y5 := y6) (y6 := 2)
      (by linarith) h6 (by norm_num) (by ring)
    rw [h17, ← taum_swap23 y1 y2 y3 (9 / 4) 2 2, ← taum_swap23 y1 y2 y3 2 2 (9 / 4)] at hs
    exact lt_of_lt_of_le (lt_min hv4 hv6) hs
  have he2 : K < taum y1 y2 y3 2 (17 / 4 - y6) y6 := by
    rw [taum_cyc]
    have hs := taum_simplex_seg_min h2 h3 h1 (y4 := 17 / 4 - y6) (y5 := y6) (y6 := 2)
      (by linarith) h6 (by norm_num) (by ring)
    rw [h17, ← taum_cyc y1 y2 y3 2 (9 / 4) 2, ← taum_cyc y1 y2 y3 2 2 (9 / 4)] at hs
    exact lt_of_lt_of_le (lt_min hv5 hv6) hs
  exact lt_of_lt_of_le (lt_min he1 he2) hstep1

/-! ## 2. Certified `HHH` Face of `7761782916` (also reused 0-leaf by `1395142356`) -/

private theorem eval_7761782916_face {b : CBox6} {t : LpTreeL2Plus} {sp : List (Fin 6 × Fin 6)}
    (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨3669, 1999⟩
      (vec6 ⟨-137, 999⟩ ⟨-137, 999⟩ ⟨-137, 999⟩ ⟨-17, 99⟩ ⟨-17, 99⟩ ⟨-17, 99⟩)] none sp b t)
    {a1 a2 a3 a4 a5 a6 : ℝ} (hm : (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6))
    (hsp : ∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) :
    0 < taum a1 a2 a3 a4 a5 a6 + -(17 / 100 : ℝ) * a4 + -(17 / 100 : ℝ) * a5 + -(17 / 100 : ℝ) * a6 +
      (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3) := by
  have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
  simp only [Fin.sum_univ_six, vec6, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp
  norm_num at hp; linarith

theorem face_7761782916_HHH {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    0 < taum y1 y2 y3 (63 / 25) (63 / 25) (63 / 25) +
      -(17 / 100 : ℝ) * (63 / 25) + -(17 / 100 : ℝ) * (63 / 25) + -(17 / 100 : ℝ) * (63 / 25) +
      (3669 / 2000 - 137 / 1000 * y1 - 137 / 1000 * y2 - 137 / 1000 * y3) := by
  have hsub : ∀ x, (tBox box_nliLp_7761782916_face_3d_HHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := by
    intro x hx i; have hi := hx i
    fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_HHH, tBox, vec6, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
  refine s3_sort_taum (P := fun a1 a2 a3 a4 a5 a6 =>
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      a4 = 63 / 25 → a5 = 63 / 25 → a6 = 63 / 25 →
      0 < taum a1 a2 a3 a4 a5 a6 + -(17 / 100 : ℝ) * a4 + -(17 / 100 : ℝ) * a5 + -(17 / 100 : ℝ) * a6 +
        (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3))
    (fun a1 a2 a3 a4 a5 a6 h b1 b2 b3 e4 e5 e6 => by rw [taum_swap12]; have := h b2 b1 b3 e5 e4 e6; linarith)
    (fun a1 a2 a3 a4 a5 a6 h b1 b2 b3 e4 e5 e6 => by rw [taum_swap23]; have := h b1 b3 b2 e4 e6 e5; linarith)
    (fun a1 a2 a3 a4 a5 a6 h12 h23 b1 b2 b3 e4 e5 e6 => by
      subst e4; subst e5; subst e6
      exact eval_7761782916_face hsub (lpCert cert_nliLp_7761782916_face_3d_HHH) (fun i => by
        fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_HHH, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;>
          first | exact b1 | exact b2 | exact b3))
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact h12; exact h23))
    y1 y2 y3 (63 / 25) (63 / 25) (63 / 25) h1 h2 h3 rfl rfl rfl

/-! ## 3. Closure of `nliLp_7761782916` (`lpIneqStatement_063`) -/

theorem lpW1_7761782916 : lpIneqStatement_063 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := by norm_num
  have hf2 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf3 : (0.05 : ℝ) = 1 / 20 := by norm_num
  have hf4 : (0.137 : ℝ) = 137 / 1000 := by norm_num
  have hf5 : (0.17 : ℝ) = 17 / 100 := by norm_num
  have hf6 : (6.0 : ℝ) = 6 := by norm_num
  have hf7 : (6.25 : ℝ) = 25 / 4 := by norm_num
  simp only [hf1, hf2] at hy1 hy2 hy3 hy4 hy5 hy6
  rw [hf3, hf4, hf5, hf6, hf7]
  by_cases hsum : y4 + y5 + y6 < 25 / 4
  · exact Or.inr hsum
  push Not at hsum
  left
  set K : ℝ := 3669 / 2000 - 137 / 1000 * y1 - 137 / 1000 * y2 - 137 / 1000 * y3
  set F : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    taum y1 y2 y3 p.1.1 p.1.2 p.2 + -(17 / 100 : ℝ) * p.1.1 + -(17 / 100 : ℝ) * p.1.2 + -(17 / 100 : ℝ) * p.2 + K
  suffices hF : 0 < F ((y4, y5), y6) by dsimp [F, K] at hF; linarith
  have hwing : ∀ {b t} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨3669, 1999⟩
        (vec6 ⟨-137, 999⟩ ⟨-137, 999⟩ ⟨-137, 999⟩ ⟨-17, 99⟩ ⟨-17, 99⟩ ⟨-17, 99⟩)] none [(1, 2)] b t)
      {a1 a2 a3 q4 q5 : ℝ}, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (∀ b2 b3, (2 ≤ b2 ∧ b2 ≤ 63 / 25) → (2 ≤ b3 ∧ b3 ≤ 63 / 25) → (tBox b).mem (vec6 a1 b2 b3 q4 q5 q5)) →
      0 < taum a1 a2 a3 q4 q5 q5 + -(17 / 100 : ℝ) * q4 + -(17 / 100 : ℝ) * q5 + -(17 / 100 : ℝ) * q5 +
        (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3) := by
    intro b t hsub hc a1 a2 a3 q4 q5 b1 b2 b3 hm
    by_cases h23 : a2 ≤ a3
    · exact eval_7761782916_face hsub hc (hm a2 a3 b2 b3) fun p hp => by simp at hp; subst hp; exact h23
    · rw [taum_swap23]
      have := eval_7761782916_face hsub hc (hm a3 a2 b3 b2) (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23)
      linarith
  have hLLH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      0 < taum a1 a2 a3 (63 / 25) 2 2 + -(17 / 100 : ℝ) * (63 / 25) + -(17 / 100 : ℝ) * 2 + -(17 / 100 : ℝ) * 2 +
        (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3) := fun a1 a2 a3 b1 b2 b3 =>
    hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
      (lpCert cert_nliLp_7761782916_face_3d_LLH) b1 b2 b3 fun c2 c3 hc2 hc3 i => by fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact b1 | exact hc2 | exact hc3)
  have hLHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      0 < taum a1 a2 a3 2 (63 / 25) (63 / 25) + -(17 / 100 : ℝ) * 2 + -(17 / 100 : ℝ) * (63 / 25) + -(17 / 100 : ℝ) * (63 / 25) +
        (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3) := fun a1 a2 a3 b1 b2 b3 =>
    hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
      (lpCert cert_nliLp_7761782916_face_3d_LHH) b1 b2 b3 fun c2 c3 hc2 hc3 i => by fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact b1 | exact hc2 | exact hc3)
  have hVtx : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      0 < taum a1 a2 a3 (9 / 4) 2 2 + -(17 / 100 : ℝ) * (9 / 4) + -(17 / 100 : ℝ) * 2 + -(17 / 100 : ℝ) * 2 +
        (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3) := fun a1 a2 a3 b1 b2 b3 =>
    hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_SimpVtx_225_2_2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
      (lpCert cert_nliLp_7761782916_face_3d_SimpVtx_225_2_2) b1 b2 b3 fun c2 c3 hc2 hc3 i => by fin_cases i <;> (dsimp [box_nliLp_7761782916_face_3d_SimpVtx_225_2_2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact b1 | exact hc2 | exact hc3)
  set S : Set ((ℝ × ℝ) × ℝ) := (Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc (2 : ℝ) (63 / 25)
  set P : Set ((ℝ × ℝ) × ℝ) := S ∩ {p | (25 / 4 : ℝ) ≤ p.1.1 + p.1.2 + p.2}
  have hP_comp : IsCompact P :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).add continuous_snd))
  obtain ⟨⟨⟨t4, t5⟩, t6⟩, ⟨⟨⟨ht4, ht5⟩, ht6⟩, htsum⟩, ht_min⟩ :=
    hP_comp.exists_isMinOn ⟨((y4, y5), y6), ⟨⟨⟨hy4, hy5⟩, hy6⟩, hsum⟩⟩ ((continuousOn_taum_y456 hy1 hy2 hy3).mono Set.inter_subset_left)
  have ht_min' : ∀ p ∈ P, F ((t4, t5), t6) ≤ F p := fun p hp => isMinOn_iff.mp ht_min p hp
  suffices hpos_t : 0 < F ((t4, t5), t6) from lt_of_lt_of_le hpos_t (ht_min' ((y4, y5), y6) ⟨⟨⟨hy4, hy5⟩, hy6⟩, hsum⟩)
  by_cases heq : t4 + t5 + t6 = 25 / 4
  · have hv4 : -(K - 17 / 100 * (25 / 4)) < taum y1 y2 y3 (9 / 4) 2 2 := by have := hVtx y1 y2 y3 hy1 hy2 hy3; dsimp [K]; linarith
    have hv5 : -(K - 17 / 100 * (25 / 4)) < taum y1 y2 y3 2 (9 / 4) 2 := by rw [taum_cyc]; have := hVtx y2 y3 y1 hy2 hy3 hy1; dsimp [K]; linarith
    have hv6 : -(K - 17 / 100 * (25 / 4)) < taum y1 y2 y3 2 2 (9 / 4) := by rw [taum_cyc2]; have := hVtx y3 y1 y2 hy3 hy1 hy2; dsimp [K]; linarith
    have hgt := taum_simplex_ge_vertices hy1 hy2 hy3 ht4.1 ht5.1 ht6.1 heq hv4 hv5 hv6
    dsimp [F]; linarith
  · have hts : (25 / 4 : ℝ) < t4 + t5 + t6 := lt_of_le_of_ne htsum (Ne.symm heq)
    obtain ⟨hb4, hb5, hb6⟩ := c1_std6_all_bd_of_locMin (c4 := -(17 / 100 : ℝ)) (c5 := -(17 / 100 : ℝ)) (c6 := -(17 / 100 : ℝ)) (K := K)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy1 hy2 hy3 ht4 ht5 ht6
      (fun hlo hhi => Filter.eventually_of_mem (Ioo_mem_nhds (max_lt hlo (show (25 / 4 : ℝ) - t5 - t6 < t4 by linarith)) hhi) fun q hq =>
        ht_min' ((q, t5), t6) ⟨⟨⟨⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq.1), le_of_lt hq.2⟩, ht5⟩, ht6⟩, show (25 / 4 : ℝ) ≤ q + t5 + t6 by linarith [lt_of_le_of_lt (le_max_right _ _) hq.1]⟩)
      (fun hlo hhi => Filter.eventually_of_mem (Ioo_mem_nhds (max_lt hlo (show (25 / 4 : ℝ) - t4 - t6 < t5 by linarith)) hhi) fun q hq =>
        ht_min' ((t4, q), t6) ⟨⟨⟨ht4, ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq.1), le_of_lt hq.2⟩⟩, ht6⟩, show (25 / 4 : ℝ) ≤ t4 + q + t6 by linarith [lt_of_le_of_lt (le_max_right _ _) hq.1]⟩)
      (fun hlo hhi => Filter.eventually_of_mem (Ioo_mem_nhds (max_lt hlo (show (25 / 4 : ℝ) - t4 - t5 < t6 by linarith)) hhi) fun q hq =>
        ht_min' ((t4, t5), q) ⟨⟨⟨ht4, ht5⟩, ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq.1), le_of_lt hq.2⟩⟩, show (25 / 4 : ℝ) ≤ t4 + t5 + q by linarith [lt_of_le_of_lt (le_max_right _ _) hq.1]⟩)
    rcases hb4 with rfl | rfl <;> rcases hb5 with rfl | rfl <;> rcases hb6 with rfl | rfl
    · norm_num at hts
    · dsimp [F, K]; rw [taum_cyc2]; have := hLLH y3 y1 y2 hy3 hy1 hy2; linarith
    · dsimp [F, K]; rw [taum_cyc]; have := hLLH y2 y3 y1 hy2 hy3 hy1; linarith
    · dsimp [F, K]; exact hLHH y1 y2 y3 hy1 hy2 hy3
    · dsimp [F, K]; exact hLLH y1 y2 y3 hy1 hy2 hy3
    · dsimp [F, K]; rw [taum_cyc]; have := hLHH y2 y3 y1 hy2 hy3 hy1; linarith
    · dsimp [F, K]; rw [taum_cyc2]; have := hLHH y3 y1 y2 hy3 hy1 hy2; linarith
    · dsimp [F, K]; exact face_7761782916_HHH hy1 hy2 hy3

/-! ## 4. Closure of `nliLp_1395142356` (`lpIneqStatement_085`, 0-leaf Face-L0 `HHH`) -/

theorem lpW1_1395142356 : lpIneqStatement_085 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := by norm_num
  have hf2 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf3 : (0.001 : ℝ) = 1 / 1000 := by norm_num
  have hf4 : (0.18 : ℝ) = 9 / 50 := by norm_num
  have hf5 : (0.125 : ℝ) = 1 / 8 := by norm_num
  have hf6 : (6.0 : ℝ) = 6 := by norm_num
  simp only [hf1, hf2] at hy1 hy2 hy3 hy4 hy5 hy6
  rw [hf3, hf4, hf5, hf6]
  have heval : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨1831, 999⟩
        (vec6 ⟨-9, 49⟩ ⟨-9, 49⟩ ⟨-9, 49⟩ ⟨-1, 7⟩ ⟨-1, 7⟩ ⟨-1, 7⟩)] none sp b t)
      {a1 a2 a3 a4 a5 a6 : ℝ}, (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6) →
      (∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) →
      0 < taum a1 a2 a3 a4 a5 a6 + -(1 / 8 : ℝ) * a4 + -(1 / 8 : ℝ) * a5 + -(1 / 8 : ℝ) * a6 +
        (1831 / 1000 - 9 / 50 * a1 - 9 / 50 * a2 - 9 / 50 * a3) := by
    intro b t sp hsub hc a1 a2 a3 a4 a5 a6 hm hsp
    have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
    simp only [Fin.sum_univ_six, vec6, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp
    norm_num at hp; linarith
  have hLLH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      0 < taum a1 a2 a3 (63 / 25) 2 2 + -(1 / 8 : ℝ) * (63 / 25) + -(1 / 8 : ℝ) * 2 + -(1 / 8 : ℝ) * 2 +
        (1831 / 1000 - 9 / 50 * a1 - 9 / 50 * a2 - 9 / 50 * a3) := by
    intro a1 a2 a3 b1 b2 b3
    have hsub : ∀ x, (tBox box_nliLp_1395142356_face_3d_LLH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := by
      intro x hx i; have hi := hx i
      fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LLH, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
    by_cases h23 : a2 ≤ a3
    · exact heval hsub (lpCert cert_nliLp_1395142356_face_3d_LLH) (fun i => by
        fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LLH, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;>
          first | exact b1 | exact b2 | exact b3))
        (fun p hp => by simp at hp; subst hp; exact h23)
    · rw [taum_swap23]
      have := heval (a1 := a1) (a2 := a3) (a3 := a2) (a4 := 63 / 25) (a5 := 2) (a6 := 2)
        hsub (lpCert cert_nliLp_1395142356_face_3d_LLH) (fun i => by
        fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LLH, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;>
          first | exact b1 | exact b3 | exact b2))
        (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23)
      linarith
  have hLHH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      0 < taum a1 a2 a3 2 (63 / 25) (63 / 25) + -(1 / 8 : ℝ) * 2 + -(1 / 8 : ℝ) * (63 / 25) + -(1 / 8 : ℝ) * (63 / 25) +
        (1831 / 1000 - 9 / 50 * a1 - 9 / 50 * a2 - 9 / 50 * a3) := by
    intro a1 a2 a3 b1 b2 b3
    have hsub : ∀ x, (tBox box_nliLp_1395142356_face_3d_LHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := by
      intro x hx i; have hi := hx i
      fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LHH, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
    by_cases h23 : a2 ≤ a3
    · exact heval hsub (lpCert cert_nliLp_1395142356_face_3d_LHH) (fun i => by
        fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LHH, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;>
          first | exact b1 | exact b2 | exact b3))
        (fun p hp => by simp at hp; subst hp; exact h23)
    · rw [taum_swap23]
      have := heval (a1 := a1) (a2 := a3) (a3 := a2) (a4 := 2) (a5 := 63 / 25) (a6 := 63 / 25)
        hsub (lpCert cert_nliLp_1395142356_face_3d_LHH) (fun i => by
        fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LHH, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;>
          first | exact b1 | exact b3 | exact b2))
        (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23)
      linarith
  have hres := c1_std6_pos_of_corners
    (c4 := -(1 / 8 : ℝ)) (c5 := -(1 / 8 : ℝ)) (c6 := -(1 / 8 : ℝ))
    (K := 1831 / 1000 - 9 / 50 * y1 - 9 / 50 * y2 - 9 / 50 * y3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hy1 hy2 hy3 hy4 hy5 hy6 ?_
  · linarith
  · intro a4 ha4 a5 ha5 a6 ha6
    rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
    · have hsub : ∀ x, (tBox box_nliLp_1395142356_face_3d_LLL).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := by
        intro x hx i; have hi := hx i
        fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LLL, tBox, vec6, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
      exact s3_sort_taum (P := fun b1 b2 b3 b4 b5 b6 =>
          (2 ≤ b1 ∧ b1 ≤ 63 / 25) → (2 ≤ b2 ∧ b2 ≤ 63 / 25) → (2 ≤ b3 ∧ b3 ≤ 63 / 25) →
          b4 = 2 → b5 = 2 → b6 = 2 →
          0 < taum b1 b2 b3 b4 b5 b6 + -(1 / 8 : ℝ) * b4 + -(1 / 8 : ℝ) * b5 + -(1 / 8 : ℝ) * b6 +
            (1831 / 1000 - 9 / 50 * b1 - 9 / 50 * b2 - 9 / 50 * b3))
        (fun b1 b2 b3 b4 b5 b6 h c1 c2 c3 e4 e5 e6 => by rw [taum_swap12]; have := h c2 c1 c3 e5 e4 e6; linarith)
        (fun b1 b2 b3 b4 b5 b6 h c1 c2 c3 e4 e5 e6 => by rw [taum_swap23]; have := h c1 c3 c2 e4 e6 e5; linarith)
        (fun b1 b2 b3 b4 b5 b6 h12 h23 c1 c2 c3 e4 e5 e6 => by
          subst e4; subst e5; subst e6
          exact heval hsub (lpCert cert_nliLp_1395142356_face_3d_LLL) (fun i => by
            fin_cases i <;> (dsimp [box_nliLp_1395142356_face_3d_LLL, tBox, vec6, qrToQ,
              Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;>
              first | exact c1 | exact c2 | exact c3))
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact h12; exact h23))
        y1 y2 y3 2 2 2 hy1 hy2 hy3 rfl rfl rfl
    · rw [taum_cyc2]; have := hLLH y3 y1 y2 hy3 hy1 hy2; linarith
    · rw [taum_cyc]; have := hLLH y2 y3 y1 hy2 hy3 hy1; linarith
    · exact hLHH y1 y2 y3 hy1 hy2 hy3
    · exact hLLH y1 y2 y3 hy1 hy2 hy3
    · rw [taum_cyc]; have := hLHH y2 y3 y1 hy2 hy3 hy1; linarith
    · rw [taum_cyc2]; have := hLHH y3 y1 y2 hy3 hy1 hy2; linarith
    · -- 0-leaf Face-L0: `1395142356@HHH` ≥ `7761782916@HHH` + 0.01162 > 0!
      have h77 := face_7761782916_HHH hy1 hy2 hy3
      linarith [hy1.2, hy2.2, hy3.2]

end Kepler.Nli.LpCompact.CloseW1
