/-
Kepler.Nli.LpCompact.CloseW1Shared — Shared `C1_225_y456` & `C1_std6_c171` Endpoint-Minimum
Theorems + Closures of `nliLp_9225295803`, `nliLp_4491491732`, `nliLp_3636849632`.

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Nli.LpCompact.CloseW1Helpers
import Kepler.Nli.LpCompact.W1.Cert_C1_225_y456_c1_225_mu22_S0
import Kepler.Nli.LpCompact.W1.Cert_C1_225_y456_c1_225_mu22_S1
import Kepler.Nli.LpCompact.W1.Cert_C1_225_y456_c1_225_mu22_S2
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S0
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S1
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S2
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S3
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S4
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S5
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S6
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S7
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S8
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_6d_s3_S9
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_5d_lo_S0
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_5d_lo_S1
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_5d_lo_S2
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_5d_hi
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_4d_ll
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_4d_lh
import Kepler.Nli.LpCompact.W1.Cert_C1_std6_c171_c1_4d_hh
import Kepler.Nli.LpCompact.W1.Cert_nliLp_9225295803_face_3d_LLL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_9225295803_face_3d_LLH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_9225295803_face_3d_LHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_9225295803_face_3d_HHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4491491732_face_3d_LLL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4491491732_face_3d_LLH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4491491732_face_3d_LHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4491491732_face_3d_HHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3636849632_face_3d_LLL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3636849632_face_3d_LLH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3636849632_face_3d_LHH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3636849632_face_3d_HLL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3636849632_face_3d_HLH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3636849632_face_3d_HHH

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_041 lpIneqStatement_052 lpIneqStatement_065)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-! ## 1. Shared Lemma `C1_225_y456` (`muCore (-11/50) > 0` + `dmPoly > 0` on `[2,2.52]^3 × [2,2.25]^3`) -/

private noncomputable def boxC1_225 : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨9, 3⟩ ⟨9, 3⟩ ⟨9, 3⟩⟩

private theorem dm_pos_C1_225 : dmSlotCornersOkB 0 boxC1_225 = true := by decide +kernel

theorem muCore_c22_pos_on_225 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < muCore (-(11 / 50 : ℝ)) y1 y2 y3 y4 y5 y6 := by
  have hord : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 9 / 4) → (2 ≤ a5 ∧ a5 ≤ 9 / 4) → (2 ≤ a6 ∧ a6 ≤ 9 / 4) → a2 ≤ a3 →
      0 < muCore (-(11 / 50 : ℝ)) a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23
    set x := vec6 a1 a2 a3 a4 a5 a6
    have hc : (qrToQ ⟨(-11 : Int), 49⟩ : ℝ) = -(11 / 50 : ℝ) := by
      dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp at hp; subst hp; exact h23
    have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus),
        CheckLpTreeOK [mkMuAdapter 0 ⟨(-11 : Int), 49⟩] none [(1, 2)] b t →
        (tBox b).mem x → 0 < muCore (-(11 / 50 : ℝ)) a1 a2 a3 a4 a5 a6 := by
      intro b t hchk hmem
      have hp := mu_pos_of_treeOK 0 ⟨(-11 : Int), 49⟩ none b [(1, 2)] t hchk x hmem hsym trivial
      simpa [muTarget, x, vec6, hc] using hp
    by_cases c0 : a1 ≤ 113 / 50
    · by_cases c1 : a2 ≤ 113 / 50
      · exact hrun box_C1_225_y456_c1_225_mu22_s0 tree_C1_225_y456_c1_225_mu22_s0 (lpCert cert_C1_225_y456_c1_225_mu22_s0) fun i => by
          fin_cases i <;> (dsimp [x, box_C1_225_y456_c1_225_mu22_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
          · exact ⟨ha1.1, c0⟩
          · exact ⟨ha2.1, c1⟩
          · exact ha3
          · exact ha4
          · exact ha5
          · exact ha6
      · exact hrun box_C1_225_y456_c1_225_mu22_s1 tree_C1_225_y456_c1_225_mu22_s1 (lpCert cert_C1_225_y456_c1_225_mu22_s1) fun i => by
          fin_cases i <;> (dsimp [x, box_C1_225_y456_c1_225_mu22_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
          · exact ⟨ha1.1, c0⟩
          · exact ⟨le_of_not_ge c1, ha2.2⟩
          · exact ha3
          · exact ha4
          · exact ha5
          · exact ha6
    · exact hrun box_C1_225_y456_c1_225_mu22_s2 tree_C1_225_y456_c1_225_mu22_s2 (lpCert cert_C1_225_y456_c1_225_mu22_s2) fun i => by
        fin_cases i <;> (dsimp [x, box_C1_225_y456_c1_225_mu22_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
        · exact ⟨le_of_not_ge c0, ha1.2⟩
        · exact ha2
        · exact ha3
        · exact ha4
        · exact ha5
        · exact ha6
  by_cases h23 : y2 ≤ y3
  · exact hord y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have h := hord y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 (le_of_not_ge h23)
    have hsym_mu : muCore (-(11 / 50 : ℝ)) y1 y3 y2 y4 y6 y5 = muCore (-(11 / 50 : ℝ)) y1 y2 y3 y4 y5 y6 := by
      unfold muCore mPolyCore mpPolyCore deltaY deltaX deltaX4; ring
    rwa [hsym_mu] at h

theorem c1_225_y4_min_endpoints {c y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(11 / 50 : ℝ) ≤ c) (hcne : c ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    min (taum y1 y2 y3 2 y5 y6 + c * 2) (taum y1 y2 y3 (9 / 4) y5 y6 + c * (9 / 4)) ≤
      taum y1 y2 y3 y4 y5 y6 + c * y4 := by
  refine taum_min_at_endpoints_of_mu (cLin := c) (by linarith) (by linarith) (by linarith) (by norm_num)
    (fun q hq => deltaY_pos_252_30_4 h1 h2 h3 ⟨hq.1, by linarith [hq.2]⟩
      ⟨h5.1, by linarith [h5.2]⟩ ⟨h6.1, by linarith [h6.2]⟩)
    (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1])
      (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1]))
    (fun q hq => ?_) h4
  have hqI : 2 ≤ q ∧ q ≤ 9 / 4 := ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have hmem : (tBox boxC1_225).mem (vec6 y1 y2 y3 q y5 y6) := fun i => by
    fin_cases i <;> (dsimp [boxC1_225, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    · exact h1
    · exact h2
    · exact h3
    · exact hqI
    · exact h5
    · exact h6
  have hdm : 0 < dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (q * q) (y5 * y5) (y6 * y6) := by
    simpa [dmPolySlot, vec6] using dmSlotCornersOkB_sound 0 boxC1_225 dm_pos_C1_225 _ hmem
  exact le_of_lt (muCore_pos_of_le (by norm_num) hcne hc (by linarith) (by linarith) (by linarith [hqI.1])
    (deltaY_pos_252_30_4 h1 h2 h3 ⟨hqI.1, by linarith [hqI.2]⟩ ⟨h5.1, by linarith [h5.2]⟩ ⟨h6.1, by linarith [h6.2]⟩)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith [hqI.1]) (by linarith [hqI.2]) (by linarith [hqI.1]) (by linarith [hqI.1]))
    hdm (muCore_c22_pos_on_225 h1 h2 h3 hqI h5 h6))

/-- Full 3D corner reduction on `[2, 2.52]^3 × [2, 2.25]^3` for `taum + c*(y4+y5+y6) + K` (`-11/50 ≤ c, c ≠ 0`). -/
theorem c1_225_pos_of_corners {c K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(11 / 50 : ℝ) ≤ c) (hcne : c ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4)
    (hcor : ∀ a4 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ), ∀ a5 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ),
      ∀ a6 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ), 0 < taum y1 y2 y3 a4 a5 a6 + c * (a4 + a5 + a6) + K) :
    0 < taum y1 y2 y3 y4 y5 y6 + c * (y4 + y5 + y6) + K := by
  have hstep6 : ∀ a4 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ), ∀ a5 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ),
      0 < taum y1 y2 y3 a4 a5 y6 + c * (a4 + a5 + y6) + K := by
    intro a4 ha4 a5 ha5
    have ha4b : 2 ≤ a4 ∧ a4 ≤ 9 / 4 := by rcases ha4 with rfl | rfl <;> constructor <;> norm_num
    have ha5b : 2 ≤ a5 ∧ a5 ≤ 9 / 4 := by rcases ha5 with rfl | rfl <;> constructor <;> norm_num
    have hm := c1_225_y4_min_endpoints hc hcne h3 h1 h2 h6 ha4b ha5b
    rw [← taum_cyc2 y1 y2 y3 a4 a5 2, ← taum_cyc2 y1 y2 y3 a4 a5 (9 / 4), ← taum_cyc2 y1 y2 y3 a4 a5 y6] at hm
    have h0 := hcor a4 ha4 a5 ha5 2 (Or.inl rfl)
    have h1' := hcor a4 ha4 a5 ha5 (9 / 4) (Or.inr rfl)
    linarith [lt_min_iff.mpr ⟨show -(c * (a4 + a5) + K) < taum y1 y2 y3 a4 a5 2 + c * 2 by linarith,
                              show -(c * (a4 + a5) + K) < taum y1 y2 y3 a4 a5 (9 / 4) + c * (9 / 4) by linarith⟩]
  have hstep5 : ∀ a4 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ),
      0 < taum y1 y2 y3 a4 y5 y6 + c * (a4 + y5 + y6) + K := by
    intro a4 ha4
    have ha4b : 2 ≤ a4 ∧ a4 ≤ 9 / 4 := by rcases ha4 with rfl | rfl <;> constructor <;> norm_num
    have hm := c1_225_y4_min_endpoints hc hcne h2 h3 h1 h5 h6 ha4b
    rw [← taum_cyc y1 y2 y3 a4 2 y6, ← taum_cyc y1 y2 y3 a4 (9 / 4) y6, ← taum_cyc y1 y2 y3 a4 y5 y6] at hm
    have h0 := hstep6 a4 ha4 2 (Or.inl rfl)
    have h1' := hstep6 a4 ha4 (9 / 4) (Or.inr rfl)
    linarith [lt_min_iff.mpr ⟨show -(c * (a4 + y6) + K) < taum y1 y2 y3 a4 2 y6 + c * 2 by linarith,
                              show -(c * (a4 + y6) + K) < taum y1 y2 y3 a4 (9 / 4) y6 + c * (9 / 4) by linarith⟩]
  have hm := c1_225_y4_min_endpoints hc hcne h1 h2 h3 h4 h5 h6
  have h0 := hstep5 2 (Or.inl rfl)
  have h1' := hstep5 (9 / 4) (Or.inr rfl)
  linarith [lt_min_iff.mpr ⟨show -(c * (y5 + y6) + K) < taum y1 y2 y3 2 y5 y6 + c * 2 by linarith,
                            show -(c * (y5 + y6) + K) < taum y1 y2 y3 (9 / 4) y5 y6 + c * (9 / 4) by linarith⟩]

/-! ## 2. Reusable 3D `eulerTaum` Face Helper on Sub-boxes of `[2, 2.52]^6` -/

theorem eulerTaum_pos_on_sub252 {c0 : QR} {cy : Fin 6 → QR} {root : CBox6}
    {sp : List (Fin 6 × Fin 6)} {tree : LpTreeL2Plus}
    (hsub : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none sp root tree)
    {x : Fin 6 → ℝ} (hx : (tBox root).mem x) (hsp : ∀ p ∈ sp, x p.1 ≤ x p.2) :
    0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) + ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) := by
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
    dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hp := eulerTaum_pos_of_treeOK ⟨0, 0⟩ c0 cy none root sp tree
    (lpDeltaCond_of_sub252 hsub)
    (fun z hz => upsX_pos_tri (by linarith [(hsub z hz 0).1]) (by linarith [(hsub z hz 1).1]) (by linarith [(hsub z hz 5).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 1).1, (hsub z hz 5).2])
      (by linarith [(hsub z hz 0).2, (hsub z hz 1).1, (hsub z hz 5).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 1).2, (hsub z hz 5).1]))
    (fun z hz => upsX_pos_tri (by linarith [(hsub z hz 1).1]) (by linarith [(hsub z hz 2).1]) (by linarith [(hsub z hz 3).1])
      (by linarith [(hsub z hz 1).1, (hsub z hz 2).1, (hsub z hz 3).2])
      (by linarith [(hsub z hz 1).2, (hsub z hz 2).1, (hsub z hz 3).1])
      (by linarith [(hsub z hz 1).1, (hsub z hz 2).2, (hsub z hz 3).1]))
    (fun z hz => upsX_pos_tri (by linarith [(hsub z hz 0).1]) (by linarith [(hsub z hz 2).1]) (by linarith [(hsub z hz 4).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 2).1, (hsub z hz 4).2])
      (by linarith [(hsub z hz 0).2, (hsub z hz 2).1, (hsub z hz 4).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 2).2, (hsub z hz 4).1]))
    (fun z hz => twoEulerAY_pos_wide (hsub z hz 0) (hsub z hz 1) (hsub z hz 2)
      ⟨(hsub z hz 3).1, by linarith [(hsub z hz 3).2]⟩
      ⟨(hsub z hz 4).1, by linarith [(hsub z hz 4).2]⟩
      ⟨(hsub z hz 5).1, by linarith [(hsub z hz 5).2]⟩)
    hchk x hx hsp trivial
  simpa [eulerTaumTarget, h0] using hp

/-! ## 3. Closures of `nliLp_9225295803` (`lpIneqStatement_065`) and `nliLp_4491491732` (`lpIneqStatement_052`) -/

private theorem close_s3_225_family {bhi c0_r ca_r cb_r : ℝ} {c0_q : QR} {cy_q : Fin 6 → QR}
    (hbhi : 2 ≤ bhi ∧ bhi ≤ 63 / 25)
    (hcb : -(11 / 50 : ℝ) ≤ cb_r) (hcb_ne : cb_r ≠ 0)
    (hc0 : (qrToQ c0_q : ℝ) = c0_r)
    (hcy : ∀ i : Fin 6, (qrToQ (cy_q i) : ℝ) = if i.val < 3 then ca_r else cb_r)
    {bLLL bLLH bLHH bHHH : CBox6} {tLLL tLLH tLHH tHHH : LpTreeL2Plus}
    (hsubLLL : ∀ x, (tBox bLLL).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hsubLLH : ∀ x, (tBox bLLH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hsubLHH : ∀ x, (tBox bLHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hsubHHH : ∀ x, (tBox bHHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hLLL : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0_q cy_q] none [(0, 1), (1, 2)] bLLL tLLL)
    (hLLH : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0_q cy_q] none [(1, 2)] bLLH tLLH)
    (hLHH : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0_q cy_q] none [(1, 2)] bLHH tLHH)
    (hHHH : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0_q cy_q] none [(0, 1), (1, 2)] bHHH tHHH)
    (hmLLL : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox bLLL).mem (vec6 a1 a2 a3 2 2 2))
    (hmLLH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox bLLH).mem (vec6 a1 a2 a3 (9 / 4) 2 2))
    (hmLHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox bLHH).mem (vec6 a1 a2 a3 2 (9 / 4) (9 / 4)))
    (hmHHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox bHHH).mem (vec6 a1 a2 a3 (9 / 4) (9 / 4) (9 / 4)))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ bhi) (h2 : 2 ≤ y2 ∧ y2 ≤ bhi) (h3 : 2 ≤ y3 ∧ y3 ≤ bhi)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < taum y1 y2 y3 y4 y5 y6 + c0_r + ca_r * (y1 + y2 + y3) + cb_r * (y4 + y5 + y6) := by
  have heval : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0_q cy_q] none sp b t)
      {a1 a2 a3 a4 a5 a6 : ℝ}, (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6) →
      (∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) →
      0 < taum a1 a2 a3 a4 a5 a6 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (a4 + a5 + a6) := by
    intro b t sp hsub hc a1 a2 a3 a4 a5 a6 hm hsp
    have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
    simp only [Fin.sum_univ_six, vec6, hc0, hcy] at hp
    norm_num at hp; linarith
  have fLLL : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 2 2 2 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (2 + 2 + 2) := by
    have hs := s3_sort_taum
      (P := fun a1 a2 a3 _ _ _ => (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
        0 < taum a1 a2 a3 2 2 2 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (2 + 2 + 2))
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap12]; have := h ha2 ha1 ha3; linarith)
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap23]; have := h ha1 ha3 ha2; linarith)
      (fun a1 a2 a3 _ _ _ h12 h23 ha1 ha2 ha3 => heval hsubLLL hLLL (hmLLL a1 a2 a3 ha1 ha2 ha3) fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact h12; exact h23)
    exact fun a1 a2 a3 => hs a1 a2 a3 2 2 2
  have fHHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 (9 / 4) (9 / 4) (9 / 4) + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (9 / 4 + 9 / 4 + 9 / 4) := by
    have hs := s3_sort_taum
      (P := fun a1 a2 a3 _ _ _ => (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
        0 < taum a1 a2 a3 (9 / 4) (9 / 4) (9 / 4) + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (9 / 4 + 9 / 4 + 9 / 4))
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap12]; have := h ha2 ha1 ha3; linarith)
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap23]; have := h ha1 ha3 ha2; linarith)
      (fun a1 a2 a3 _ _ _ h12 h23 ha1 ha2 ha3 => heval hsubHHH hHHH (hmHHH a1 a2 a3 ha1 ha2 ha3) fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact h12; exact h23)
    exact fun a1 a2 a3 => hs a1 a2 a3 (9 / 4) (9 / 4) (9 / 4)
  have fLLH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 (9 / 4) 2 2 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (9 / 4 + 2 + 2) := by
    intro a1 a2 a3 ha1 ha2 ha3
    by_cases h23 : a2 ≤ a3
    · exact heval hsubLLH hLLH (hmLLH a1 a2 a3 ha1 ha2 ha3) fun p hp => by simp at hp; subst hp; exact h23
    · rw [taum_swap23]
      have := heval hsubLLH hLLH (hmLLH a1 a3 a2 ha1 ha3 ha2) fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23
      linarith
  have fLHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 2 (9 / 4) (9 / 4) + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (2 + 9 / 4 + 9 / 4) := by
    intro a1 a2 a3 ha1 ha2 ha3
    by_cases h23 : a2 ≤ a3
    · exact heval hsubLHH hLHH (hmLHH a1 a2 a3 ha1 ha2 ha3) fun p hp => by simp at hp; subst hp; exact h23
    · rw [taum_swap23]
      have := heval hsubLHH hLHH (hmLHH a1 a3 a2 ha1 ha3 ha2) fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23
      linarith
  have hres := c1_225_pos_of_corners (K := c0_r + ca_r * (y1 + y2 + y3)) hcb hcb_ne
    ⟨h1.1, le_trans h1.2 hbhi.2⟩ ⟨h2.1, le_trans h2.2 hbhi.2⟩ ⟨h3.1, le_trans h3.2 hbhi.2⟩ h4 h5 h6 ?_
  · linarith
  · intro a4 ha4 a5 ha5 a6 ha6
    rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
    · have := fLLL y1 y2 y3 h1 h2 h3; linarith
    · rw [taum_cyc2]; have := fLLH y3 y1 y2 h3 h1 h2; linarith
    · rw [taum_cyc]; have := fLLH y2 y3 y1 h2 h3 h1; linarith
    · have := fLHH y1 y2 y3 h1 h2 h3; linarith
    · have := fLLH y1 y2 y3 h1 h2 h3; linarith
    · rw [taum_cyc]; have := fLHH y2 y3 y1 h2 h3 h1; linarith
    · rw [taum_cyc2]; have := fLHH y3 y1 y2 h3 h1 h2; linarith
    · have := fHHH y1 y2 y3 h1 h2 h3; linarith

theorem lpW1_9225295803 : lpIneqStatement_065 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have h225 : (2.25 : ℝ) = 9 / 4 := by norm_num
  have hf1 : (0.0034 : ℝ) = 17 / 5000 := by norm_num
  have hf2 : (0.166 : ℝ) = 83 / 500 := by norm_num
  have hf3 : (6.0 : ℝ) = 6 := by norm_num
  have hf4 : (0.22 : ℝ) = 11 / 50 := by norm_num
  have hf0 : (0.0 : ℝ) = 0 := by norm_num
  simp only [h20, h252, h225, hf1, hf2, hf3, hf4, hf0] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hres := close_s3_225_family (bhi := 63 / 25) (c0_r := 11597 / 5000) (ca_r := -(83 / 500)) (cb_r := -(11 / 50))
    (c0_q := ⟨11597, 4999⟩) (cy_q := vec6 ⟨-83, 499⟩ ⟨-83, 499⟩ ⟨-83, 499⟩ ⟨-11, 49⟩ ⟨-11, 49⟩ ⟨-11, 49⟩)
    ⟨by norm_num, le_rfl⟩ (le_rfl) (by norm_num)
    (by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    (fun i => by fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_LLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_HHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (lpCert cert_nliLp_9225295803_face_3d_LLL) (lpCert cert_nliLp_9225295803_face_3d_LLH) (lpCert cert_nliLp_9225295803_face_3d_LHH) (lpCert cert_nliLp_9225295803_face_3d_HHH)
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_LLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_9225295803_face_3d_HHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    hy1 hy2 hy3 hy4 hy5 hy6
  linarith

theorem lpW1_4491491732 : lpIneqStatement_052 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h218 : (2.18 : ℝ) = 109 / 50 := by norm_num
  have h225 : (2.25 : ℝ) = 9 / 4 := by norm_num
  have hf1 : (0.0008 : ℝ) = 1 / 1250 := by norm_num
  have hf2 : (0.1631 : ℝ) = 1631 / 10000 := by norm_num
  have hf3 : (6.0 : ℝ) = 6 := by norm_num
  have hf4 : (0.2127 : ℝ) = 2127 / 10000 := by norm_num
  have hf0 : (0.0 : ℝ) = 0 := by norm_num
  simp only [h218, h225, hf1, hf2, hf3, hf4, hf0] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hres := close_s3_225_family (bhi := 109 / 50) (c0_r := 5639 / 2500) (ca_r := -(1631 / 10000)) (cb_r := -(2127 / 10000))
    (c0_q := ⟨5639, 2499⟩) (cy_q := vec6 ⟨-1631, 9999⟩ ⟨-1631, 9999⟩ ⟨-1631, 9999⟩ ⟨-2127, 9999⟩ ⟨-2127, 9999⟩ ⟨-2127, 9999⟩)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    (fun i => by fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_LLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_HHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
    (lpCert cert_nliLp_4491491732_face_3d_LLL) (lpCert cert_nliLp_4491491732_face_3d_LLH) (lpCert cert_nliLp_4491491732_face_3d_LHH) (lpCert cert_nliLp_4491491732_face_3d_HHH)
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_LLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    (fun a1 a2 a3 h1 h2 h3 i => by fin_cases i <;> (dsimp [box_nliLp_4491491732_face_3d_HHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact h1 | exact h2 | exact h3))
    hy1 hy2 hy3 hy4 hy5 hy6
  linarith

/-! ## 4. Shared Lemma `C1_std6_c171` (S3 3-var / Z2 2-var / 1-var Fermat Disjunction + `Dm > 0`) -/

private def c171Q : QR := ⟨(-171 : Int), 999⟩

private theorem c171Q_toR : (qrToQ c171Q : ℝ) = -(171 / 1000 : ℝ) := by
  dsimp [c171Q, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num

private def c1SlotCond (slot : Fin 3) (x : Fin 6 → ℝ) : Prop :=
  0 < cleanDerivLinTarget slot false (-(171 / 1000 : ℝ)) 0 x ∨
  0 < pureConcTarget slot x ∨
  (0 < muTarget slot (-(171 / 1000 : ℝ)) x ∧ 0 < dmPolySlot slot x)

/-- Core contradiction: if `c1SlotCond 0 (vec6 y1 y2 y3 y4 y5 y6)` holds and `-(171/1000) ≤ c`,
then `q ↦ taum y1 y2 y3 q y5 y6 + c * q + K` CANNOT have a local minimum at `y4`! -/
theorem not_localMin_of_c1SlotCond_0 {c K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(171 / 1000 : ℝ) ≤ c) (hcne : c ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 < y4 ∧ y4 < 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hcond : c1SlotCond 0 (vec6 y1 y2 y3 y4 y5 y6)) :
    ¬ IsLocalMin (fun q => taum y1 y2 y3 q y5 y6 + c * q + K) y4 := by
  intro hloc
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  have hy4 : 0 < y4 := by linarith [h4.1]
  have h4I : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨le_of_lt h4.1, le_of_lt h4.2⟩
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 h1 h2 h3 ⟨h4I.1, by linarith [h4I.2]⟩ h5 h6
  have hU : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) :=
    upsX_pos_tri (by linarith) (by linarith) (by linarith [h4.1]) (by linarith [h4.2]) (by linarith [h4.1]) (by linarith [h4.1])
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6 + c * q + K
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
      (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + c
  have hderiv : ∀ q ∈ Set.Icc (2 : ℝ) (63 / 25), HasDerivAt g (g' q) q := by
    intro q hq
    have hDq := deltaY_pos_252_30_4 h1 h2 h3 ⟨hq.1, by linarith [hq.2]⟩ h5 h6
    have hUq : 0 < upsX (y2 * y2) (y3 * y3) (q * q) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])
    have ht := taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 (by linarith [hq.1]) hDq hUq
    have ht' : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q := by
      simpa using ht
    have hlin : HasDerivAt (fun s => c * s) c q := by simpa using (hasDerivAt_id q).const_mul c
    exact (ht'.add hlin).add_const K
  have hd0 : g' y4 = 0 := hloc.hasDerivAt_eq_zero (hderiv y4 h4I)
  have hg_ev : ∀ᶠ s in 𝓝 y4, HasDerivAt g (g' s) s := by
    filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs; exact hderiv s hs
  rcases hcond with hlin | hpc | ⟨hmu, hdm⟩
  · -- Disjunct 1: `cleanDerivLinTarget 0 false (-171/1000) 0 > 0` ⇒ `g' y4 > 0`, contradiction!
    simp only [cleanDerivLinTarget, cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, vec6, add_zero] at hlin
    rw [if_neg (by norm_num)] at hlin
    have hden : 0 < y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
      have := Real.sqrt_pos.mpr hD; positivity
    have hgp : 0 < g' y4 := by
      dsimp only [g']
      rw [div_add' _ _ _ (ne_of_gt hden)]
      exact div_pos (by nlinarith) hden
    linarith
  · -- Disjunct 2: `pureConcTarget 0 > 0` ⇒ `g'' y4 < 0` (with weight `W ≡ 1`), contradiction!
    simp only [pureConcTarget, Fin.val_zero, vec6] at hpc
    have h2d := (taum_second_deriv_y4_eq_pureConc hy1 hy2 hy3 hy4 hD hU).add_const c
    have h2d' : HasDerivAt (fun s => 1 * g' s)
        (-pureConcCore y1 y2 y3 y4 y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 := by
      simpa [g', one_mul] using h2d
    have hden : 0 < y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
      have := Real.sqrt_pos.mpr hD; positivity
    exact not_isLocalMin_of_weighted_deriv_neg (hderiv y4 h4I) hd0
      (Filter.Eventually.of_forall fun _ => by norm_num) hg_ev h2d' (div_neg_of_neg_of_pos (by linarith) hden) hloc
  · -- Disjunct 3: `muTarget 0 (-171/1000) > 0 ∧ dmPoly > 0` ⇒ `muCore c > 0` ⇒ `(W * g')' < 0`, contradiction!
    simp only [muTarget, dmPolySlot, Fin.val_zero, vec6] at hmu hdm
    have hmu_c := muCore_pos_of_le (by norm_num) hcne hc hy2 hy3 hy4 hD hU hdm hmu
    have hW_deriv := taum_weighted_deriv_mu (cLin := c) hy1 hy2 hy3 hy4 hD hU
    simp only [hcne, ↓reduceIte] at hW_deriv
    have hW_ev : ∀ᶠ s in 𝓝 y4, 0 < y2 * y3 * Real.sqrt (deltaY y1 y2 y3 s y5 y6) / s := by
      filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs
      have hDs := deltaY_pos_252_30_4 h1 h2 h3 ⟨hs.1, by linarith [hs.2]⟩ h5 h6
      have hsd := Real.sqrt_pos.mpr hDs
      have hs0 : 0 < s := by linarith [hs.1]
      positivity
    have hneg : -(y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4)) * muCore c y1 y2 y3 y4 y5 y6 < 0 := by
      have hfac : 0 < y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4) := by positivity
      nlinarith
    exact not_isLocalMin_of_weighted_deriv_neg (hderiv y4 h4I) hd0 hW_ev hg_ev hW_deriv hneg hloc

-- Verified `Dm > 0` on every `mkMuNodes` leaf of all 16 `C1_std6_c171` shards!
private def muSlot9 : Nat → Option (Fin 3)
  | 2 => some 0 | 5 => some 1 | 8 => some 2 | _ => none
private def muSlot6 : Nat → Option (Fin 3)
  | 2 => some 1 | 5 => some 2 | _ => none
private def muSlot3 : Nat → Option (Fin 3)
  | 2 => some 2 | _ => none

private theorem dm_6d_s0 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s0 tree_C1_std6_c171_c1_6d_s3_s0 = true := by decide +kernel
private theorem dm_6d_s1 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s1 tree_C1_std6_c171_c1_6d_s3_s1 = true := by decide +kernel
private theorem dm_6d_s2 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s2 tree_C1_std6_c171_c1_6d_s3_s2 = true := by decide +kernel
private theorem dm_6d_s3 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s3 tree_C1_std6_c171_c1_6d_s3_s3 = true := by decide +kernel
private theorem dm_6d_s4 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s4 tree_C1_std6_c171_c1_6d_s3_s4 = true := by decide +kernel
private theorem dm_6d_s5 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s5 tree_C1_std6_c171_c1_6d_s3_s5 = true := by decide +kernel
private theorem dm_6d_s6 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s6 tree_C1_std6_c171_c1_6d_s3_s6 = true := by decide +kernel
private theorem dm_6d_s7 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s7 tree_C1_std6_c171_c1_6d_s3_s7 = true := by decide +kernel
private theorem dm_6d_s8 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s8 tree_C1_std6_c171_c1_6d_s3_s8 = true := by decide +kernel
private theorem dm_6d_s9 : checkTreeMuDmPos muSlot9 box_C1_std6_c171_c1_6d_s3_s9 tree_C1_std6_c171_c1_6d_s3_s9 = true := by decide +kernel
private theorem dm_5d_lo0 : checkTreeMuDmPos muSlot6 box_C1_std6_c171_c1_5d_lo_s0 tree_C1_std6_c171_c1_5d_lo_s0 = true := by decide +kernel
private theorem dm_5d_lo1 : checkTreeMuDmPos muSlot6 box_C1_std6_c171_c1_5d_lo_s1 tree_C1_std6_c171_c1_5d_lo_s1 = true := by decide +kernel
private theorem dm_5d_lo2 : checkTreeMuDmPos muSlot6 box_C1_std6_c171_c1_5d_lo_s2 tree_C1_std6_c171_c1_5d_lo_s2 = true := by decide +kernel
private theorem dm_5d_hi : checkTreeMuDmPos muSlot6 box_C1_std6_c171_c1_5d_hi tree_C1_std6_c171_c1_5d_hi = true := by decide +kernel
private theorem dm_4d_ll : checkTreeMuDmPos muSlot3 box_C1_std6_c171_c1_4d_ll tree_C1_std6_c171_c1_4d_ll = true := by decide +kernel
private theorem dm_4d_lh : checkTreeMuDmPos muSlot3 box_C1_std6_c171_c1_4d_lh tree_C1_std6_c171_c1_4d_lh = true := by decide +kernel
private theorem dm_4d_hh : checkTreeMuDmPos muSlot3 box_C1_std6_c171_c1_4d_hh tree_C1_std6_c171_c1_4d_hh = true := by decide +kernel

private theorem c1_run9 {b : CBox6} {t : LpTreeL2Plus} {x : Fin 6 → ℝ}
    (hchk : CheckLpTreeOK [mkCleanDerivLinAdapter 0 false c171Q ⟨0, 0⟩, mkPureConcAdapter 0, mkMuAdapter 0 c171Q,
      mkCleanDerivLinAdapter 1 false c171Q ⟨0, 0⟩, mkPureConcAdapter 1, mkMuAdapter 1 c171Q,
      mkCleanDerivLinAdapter 2 false c171Q ⟨0, 0⟩, mkPureConcAdapter 2, mkMuAdapter 2 c171Q] none [(0, 1), (1, 2)] b t)
    (hdm : checkTreeMuDmPos muSlot9 b t = true)
    (hx : (tBox b).mem x) (h12 : x 0 ≤ x 1) (h23 : x 1 ≤ x 2) :
    c1SlotCond 0 x ∨ c1SlotCond 1 x ∨ c1SlotCond 2 x := by
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
    dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hres := checkLpTreeOK_sound_muDm
    [mkCleanDerivLinAdapter 0 false c171Q ⟨0, 0⟩, mkPureConcAdapter 0, mkMuAdapter 0 c171Q,
     mkCleanDerivLinAdapter 1 false c171Q ⟨0, 0⟩, mkPureConcAdapter 1, mkMuAdapter 1 c171Q,
     mkCleanDerivLinAdapter 2 false c171Q ⟨0, 0⟩, mkPureConcAdapter 2, mkMuAdapter 2 c171Q]
    [cleanDerivLinTarget 0 false (qrToQ c171Q : ℝ) (qrToQ ⟨0, 0⟩ : ℝ), pureConcTarget 0, muTarget 0 (qrToQ c171Q : ℝ),
     cleanDerivLinTarget 1 false (qrToQ c171Q : ℝ) (qrToQ ⟨0, 0⟩ : ℝ), pureConcTarget 1, muTarget 1 (qrToQ c171Q : ℝ),
     cleanDerivLinTarget 2 false (qrToQ c171Q : ℝ) (qrToQ ⟨0, 0⟩ : ℝ), pureConcTarget 2, muTarget 2 (qrToQ c171Q : ℝ)]
    muSlot9 b rfl
    (fun idx mk F hmk hF => by
      match idx with
      | 0 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 0 false c171Q ⟨0, 0⟩ (by decide) b
      | 1 => simp at hmk hF; subst hmk hF; exact spec_pureConc 0 b
      | 2 => simp at hmk hF; subst hmk hF; exact spec_mu 0 c171Q (by decide) b
      | 3 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 1 false c171Q ⟨0, 0⟩ (by decide) b
      | 4 => simp at hmk hF; subst hmk hF; exact spec_pureConc 1 b
      | 5 => simp at hmk hF; subst hmk hF; exact spec_mu 1 c171Q (by decide) b
      | 6 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 false c171Q ⟨0, 0⟩ (by decide) b
      | 7 => simp at hmk hF; subst hmk hF; exact spec_pureConc 2 b
      | 8 => simp at hmk hF; subst hmk hF; exact spec_mu 2 c171Q (by decide) b
      | _ + 9 => simp at hmk)
    t [(0, 1), (1, 2)] b (fun _ h => h) hchk hdm x hx fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exact h12; exact h23
  rcases hres with ⟨d, F, hF, hFpos, hdm_d⟩
  rw [c171Q_toR, h0] at hF
  match d with
  | 0 => simp at hF; subst hF; exact Or.inl (Or.inl hFpos)
  | 1 => simp at hF; subst hF; exact Or.inl (Or.inr (Or.inl hFpos))
  | 2 => simp at hF; subst hF; exact Or.inl (Or.inr (Or.inr ⟨hFpos, hdm_d 0 rfl⟩))
  | 3 => simp at hF; subst hF; exact Or.inr (Or.inl (Or.inl hFpos))
  | 4 => simp at hF; subst hF; exact Or.inr (Or.inl (Or.inr (Or.inl hFpos)))
  | 5 => simp at hF; subst hF; exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hFpos, hdm_d 1 rfl⟩)))
  | 6 => simp at hF; subst hF; exact Or.inr (Or.inr (Or.inl hFpos))
  | 7 => simp at hF; subst hF; exact Or.inr (Or.inr (Or.inr (Or.inl hFpos)))
  | 8 => simp at hF; subst hF; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hFpos, hdm_d 2 rfl⟩)))
  | _ + 9 => simp at hF

private theorem c1_run6 {b : CBox6} {t : LpTreeL2Plus} {x : Fin 6 → ℝ}
    (hchk : CheckLpTreeOK [mkCleanDerivLinAdapter 1 false c171Q ⟨0, 0⟩, mkPureConcAdapter 1, mkMuAdapter 1 c171Q,
      mkCleanDerivLinAdapter 2 false c171Q ⟨0, 0⟩, mkPureConcAdapter 2, mkMuAdapter 2 c171Q] none [(1, 2)] b t)
    (hdm : checkTreeMuDmPos muSlot6 b t = true)
    (hx : (tBox b).mem x) (h23 : x 1 ≤ x 2) :
    c1SlotCond 1 x ∨ c1SlotCond 2 x := by
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
    dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hres := checkLpTreeOK_sound_muDm
    [mkCleanDerivLinAdapter 1 false c171Q ⟨0, 0⟩, mkPureConcAdapter 1, mkMuAdapter 1 c171Q,
     mkCleanDerivLinAdapter 2 false c171Q ⟨0, 0⟩, mkPureConcAdapter 2, mkMuAdapter 2 c171Q]
    [cleanDerivLinTarget 1 false (qrToQ c171Q : ℝ) (qrToQ ⟨0, 0⟩ : ℝ), pureConcTarget 1, muTarget 1 (qrToQ c171Q : ℝ),
     cleanDerivLinTarget 2 false (qrToQ c171Q : ℝ) (qrToQ ⟨0, 0⟩ : ℝ), pureConcTarget 2, muTarget 2 (qrToQ c171Q : ℝ)]
    muSlot6 b rfl
    (fun idx mk F hmk hF => by
      match idx with
      | 0 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 1 false c171Q ⟨0, 0⟩ (by decide) b
      | 1 => simp at hmk hF; subst hmk hF; exact spec_pureConc 1 b
      | 2 => simp at hmk hF; subst hmk hF; exact spec_mu 1 c171Q (by decide) b
      | 3 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 false c171Q ⟨0, 0⟩ (by decide) b
      | 4 => simp at hmk hF; subst hmk hF; exact spec_pureConc 2 b
      | 5 => simp at hmk hF; subst hmk hF; exact spec_mu 2 c171Q (by decide) b
      | _ + 6 => simp at hmk)
    t [(1, 2)] b (fun _ h => h) hchk hdm x hx fun p hp => by simp at hp; subst hp; exact h23
  rcases hres with ⟨d, F, hF, hFpos, hdm_d⟩
  rw [c171Q_toR, h0] at hF
  match d with
  | 0 => simp at hF; subst hF; exact Or.inl (Or.inl hFpos)
  | 1 => simp at hF; subst hF; exact Or.inl (Or.inr (Or.inl hFpos))
  | 2 => simp at hF; subst hF; exact Or.inl (Or.inr (Or.inr ⟨hFpos, hdm_d 1 rfl⟩))
  | 3 => simp at hF; subst hF; exact Or.inr (Or.inl hFpos)
  | 4 => simp at hF; subst hF; exact Or.inr (Or.inr (Or.inl hFpos))
  | 5 => simp at hF; subst hF; exact Or.inr (Or.inr (Or.inr ⟨hFpos, hdm_d 2 rfl⟩))
  | _ + 6 => simp at hF

private theorem c1_run3 {b : CBox6} {t : LpTreeL2Plus} {x : Fin 6 → ℝ}
    (hchk : CheckLpTreeOK [mkCleanDerivLinAdapter 2 false c171Q ⟨0, 0⟩, mkPureConcAdapter 2, mkMuAdapter 2 c171Q] none [] b t)
    (hdm : checkTreeMuDmPos muSlot3 b t = true)
    (hx : (tBox b).mem x) :
    c1SlotCond 2 x := by
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
    dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hres := checkLpTreeOK_sound_muDm
    [mkCleanDerivLinAdapter 2 false c171Q ⟨0, 0⟩, mkPureConcAdapter 2, mkMuAdapter 2 c171Q]
    [cleanDerivLinTarget 2 false (qrToQ c171Q : ℝ) (qrToQ ⟨0, 0⟩ : ℝ), pureConcTarget 2, muTarget 2 (qrToQ c171Q : ℝ)]
    muSlot3 b rfl
    (fun idx mk F hmk hF => by
      match idx with
      | 0 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 false c171Q ⟨0, 0⟩ (by decide) b
      | 1 => simp at hmk hF; subst hmk hF; exact spec_pureConc 2 b
      | 2 => simp at hmk hF; subst hmk hF; exact spec_mu 2 c171Q (by decide) b
      | _ + 3 => simp at hmk)
    t [] b (fun _ h => h) hchk hdm x hx (fun _ h => by cases h)
  rcases hres with ⟨d, F, hF, hFpos, hdm_d⟩
  rw [c171Q_toR, h0] at hF
  match d with
  | 0 => simp at hF; subst hF; exact Or.inl hFpos
  | 1 => simp at hF; subst hF; exact Or.inr (Or.inl hFpos)
  | 2 => simp at hF; subst hF; exact Or.inr (Or.inr ⟨hFpos, hdm_d 2 rfl⟩)
  | _ + 3 => simp at hF

private theorem c1SlotCond_0_wing (a1 a2 a3 a4 a5 a6 : ℝ) :
    c1SlotCond 0 (vec6 a1 a2 a3 a4 a5 a6) → c1SlotCond 0 (vec6 a1 a3 a2 a4 a6 a5) := by
  have hd : deltaY a1 a2 a3 a4 a5 a6 = deltaY a1 a3 a2 a4 a6 a5 := by unfold deltaY deltaX; ring
  have hu : upsX (a2 * a2) (a3 * a3) (a4 * a4) = upsX (a3 * a3) (a2 * a2) (a4 * a4) := by unfold upsX; ring
  have hm : mPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mPolyCore deltaX4; ring
  have hmp : mpPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mpPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mpPolyCore deltaX4; ring
  have hdm : dmPoly (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
      dmPoly (a1 * a1) (a3 * a3) (a2 * a2) (a4 * a4) (a6 * a6) (a5 * a5) := by unfold dmPoly; ring
  have hd4 : deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
      deltaX4 (a1 * a1) (a3 * a3) (a2 * a2) (a4 * a4) (a6 * a6) (a5 * a5) := by unfold deltaX4; ring
  have ha1 : a2 * a2 + a3 * a3 - a4 * a4 = a3 * a3 + a2 * a2 - a4 * a4 := by ring
  have hmul : a2 * a3 = a3 * a2 := mul_comm a2 a3
  have hmul2 : a2 * a2 * (a3 * a3) = a3 * a3 * (a2 * a2) := by ring
  have hdm_poly :
      a1 * a1 * (a4 * a4 * (a4 * a4) - (a2 * a2 - a3 * a3) * (a2 * a2 - a3 * a3)) -
        a2 * a2 * ((a1 * a1 + a3 * a3 - a5 * a5) * (a1 * a1 + a3 * a3 - a5 * a5)) -
        a3 * a3 * ((a1 * a1 + a2 * a2 - a6 * a6) * (a1 * a1 + a2 * a2 - a6 * a6)) +
        (a2 * a2 + a3 * a3) * ((a1 * a1 + a3 * a3 - a5 * a5) * (a1 * a1 + a2 * a2 - a6 * a6)) =
      a1 * a1 * (a4 * a4 * (a4 * a4) - (a3 * a3 - a2 * a2) * (a3 * a3 - a2 * a2)) -
        a3 * a3 * ((a1 * a1 + a2 * a2 - a6 * a6) * (a1 * a1 + a2 * a2 - a6 * a6)) -
        a2 * a2 * ((a1 * a1 + a3 * a3 - a5 * a5) * (a1 * a1 + a3 * a3 - a5 * a5)) +
        (a3 * a3 + a2 * a2) * ((a1 * a1 + a2 * a2 - a6 * a6) * (a1 * a1 + a3 * a3 - a5 * a5)) := by ring
  intro h
  simp only [c1SlotCond, cleanDerivLinTarget, pureConcTarget, muTarget, dmPolySlot, Fin.val_zero, vec6] at h ⊢
  rcases h with h | h | ⟨h1, h2⟩
  · left
    simp only [cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢
    rwa [hm, hmul, hu, hd] at h
  · right; left
    simp only [pureConcCore] at h ⊢
    rwa [hm, hmp, ha1, hmul2, hd, hd4] at h
  · right; right
    constructor
    · simp only [muCore] at h1 ⊢
      rwa [hm, hmp, ha1, hmul, hmul2, hdm_poly, hd] at h1
    · rwa [hdm] at h2

private theorem c1SlotCond_1_iff (a1 a2 a3 a4 a5 a6 : ℝ) :
    c1SlotCond 1 (vec6 a1 a2 a3 a4 a5 a6) ↔ c1SlotCond 0 (vec6 a2 a3 a1 a5 a6 a4) := by
  simp only [c1SlotCond, cleanDerivLinTarget, pureConcTarget, muTarget, dmPolySlot, Fin.val_zero, Fin.val_one, vec6, add_zero]

private theorem c1SlotCond_2_iff (a1 a2 a3 a4 a5 a6 : ℝ) :
    c1SlotCond 2 (vec6 a1 a2 a3 a4 a5 a6) ↔ c1SlotCond 0 (vec6 a3 a1 a2 a6 a4 a5) := by
  simp only [c1SlotCond, cleanDerivLinTarget, pureConcTarget, muTarget, dmPolySlot, Fin.val_zero, Fin.val_two, vec6, add_zero]

private theorem c1SlotCond_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    (c1SlotCond 0 (vec6 y2 y1 y3 y5 y4 y6) → c1SlotCond 1 (vec6 y1 y2 y3 y4 y5 y6)) ∧
    (c1SlotCond 1 (vec6 y2 y1 y3 y5 y4 y6) → c1SlotCond 0 (vec6 y1 y2 y3 y4 y5 y6)) ∧
    (c1SlotCond 2 (vec6 y2 y1 y3 y5 y4 y6) → c1SlotCond 2 (vec6 y1 y2 y3 y4 y5 y6)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact (c1SlotCond_1_iff y1 y2 y3 y4 y5 y6).mpr (c1SlotCond_0_wing y2 y1 y3 y5 y4 y6 h)
  · intro h; exact c1SlotCond_0_wing y1 y3 y2 y4 y6 y5 ((c1SlotCond_1_iff y2 y1 y3 y5 y4 y6).mp h)
  · intro h; exact (c1SlotCond_2_iff y1 y2 y3 y4 y5 y6).mpr (c1SlotCond_0_wing y3 y2 y1 y6 y5 y4 ((c1SlotCond_2_iff y2 y1 y3 y5 y4 y6).mp h))

private theorem c1SlotCond_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    (c1SlotCond 0 (vec6 y1 y3 y2 y4 y6 y5) → c1SlotCond 0 (vec6 y1 y2 y3 y4 y5 y6)) ∧
    (c1SlotCond 1 (vec6 y1 y3 y2 y4 y6 y5) → c1SlotCond 2 (vec6 y1 y2 y3 y4 y5 y6)) ∧
    (c1SlotCond 2 (vec6 y1 y3 y2 y4 y6 y5) → c1SlotCond 1 (vec6 y1 y2 y3 y4 y5 y6)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact c1SlotCond_0_wing y1 y3 y2 y4 y6 y5 h
  · intro h; exact (c1SlotCond_2_iff y1 y2 y3 y4 y5 y6).mpr (c1SlotCond_0_wing y3 y2 y1 y6 y5 y4 ((c1SlotCond_1_iff y1 y3 y2 y4 y6 y5).mp h))
  · intro h; exact (c1SlotCond_1_iff y1 y2 y3 y4 y5 y6).mpr (c1SlotCond_0_wing y2 y1 y3 y5 y4 y6 ((c1SlotCond_2_iff y1 y3 y2 y4 y6 y5).mp h))

/-- **Master 6D `C1_std6_c171` Theorem**: on ALL of `[2, 63/25]^6` (no ordering required!),
at least one of slots `0, 1, 2` satisfies `c1SlotCond`! -/
theorem c1_std6_6d {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    c1SlotCond 0 (vec6 y1 y2 y3 y4 y5 y6) ∨ c1SlotCond 1 (vec6 y1 y2 y3 y4 y5 y6) ∨ c1SlotCond 2 (vec6 y1 y2 y3 y4 y5 y6) := by
  have hs := s3_sort_taum
    (P := fun a1 a2 a3 a4 a5 a6 => (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      c1SlotCond 0 (vec6 a1 a2 a3 a4 a5 a6) ∨ c1SlotCond 1 (vec6 a1 a2 a3 a4 a5 a6) ∨ c1SlotCond 2 (vec6 a1 a2 a3 a4 a5 a6))
    (fun a1 a2 a3 a4 a5 a6 h ha1 ha2 ha3 ha4 ha5 ha6 => by
      have s := c1SlotCond_swap12 a1 a2 a3 a4 a5 a6
      rcases h ha2 ha1 ha3 ha5 ha4 ha6 with h0 | h1' | h2'
      · exact Or.inr (Or.inl (s.1 h0))
      · exact Or.inl (s.2.1 h1')
      · exact Or.inr (Or.inr (s.2.2 h2')))
    (fun a1 a2 a3 a4 a5 a6 h ha1 ha2 ha3 ha4 ha5 ha6 => by
      have s := c1SlotCond_swap23 a1 a2 a3 a4 a5 a6
      rcases h ha1 ha3 ha2 ha4 ha6 ha5 with h0 | h1' | h2'
      · exact Or.inl (s.1 h0)
      · exact Or.inr (Or.inr (s.2.1 h1'))
      · exact Or.inr (Or.inl (s.2.2 h2')))
    (fun a1 a2 a3 a4 a5 a6 h12 h23 ha1 ha2 ha3 ha4 ha5 ha6 => by
      set x := vec6 a1 a2 a3 a4 a5 a6
      by_cases c0 : a1 ≤ 113 / 50
      · by_cases c1 : a2 ≤ 113 / 50
        · by_cases c2 : a3 ≤ 113 / 50
          · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s0) dm_6d_s0 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨ha1.1, c0⟩; exact ⟨ha2.1, c1⟩; exact ⟨ha3.1, c2⟩; exact ha4; exact ha5; exact ha6) h12 h23
          · by_cases c3 : a4 ≤ 113 / 50
            · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s1) dm_6d_s1 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨ha1.1, c0⟩; exact ⟨ha2.1, c1⟩; exact ⟨le_of_not_ge c2, ha3.2⟩; exact ⟨ha4.1, c3⟩; exact ha5; exact ha6) h12 h23
            · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s2) dm_6d_s2 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨ha1.1, c0⟩; exact ⟨ha2.1, c1⟩; exact ⟨le_of_not_ge c2, ha3.2⟩; exact ⟨le_of_not_ge c3, ha4.2⟩; exact ha5; exact ha6) h12 h23
        · by_cases c2 : a3 ≤ 113 / 50
          · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s3) dm_6d_s3 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨ha1.1, c0⟩; exact ⟨le_of_not_ge c1, ha2.2⟩; exact ⟨ha3.1, c2⟩; exact ha4; exact ha5; exact ha6) h12 h23
          · by_cases c3 : a4 ≤ 113 / 50
            · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s4) dm_6d_s4 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨ha1.1, c0⟩; exact ⟨le_of_not_ge c1, ha2.2⟩; exact ⟨le_of_not_ge c2, ha3.2⟩; exact ⟨ha4.1, c3⟩; exact ha5; exact ha6) h12 h23
            · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s5) dm_6d_s5 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨ha1.1, c0⟩; exact ⟨le_of_not_ge c1, ha2.2⟩; exact ⟨le_of_not_ge c2, ha3.2⟩; exact ⟨le_of_not_ge c3, ha4.2⟩; exact ha5; exact ha6) h12 h23
      · by_cases c1 : a2 ≤ 113 / 50
        · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s6) dm_6d_s6 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s6, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge c0, ha1.2⟩; exact ⟨ha2.1, c1⟩; exact ha3; exact ha4; exact ha5; exact ha6) h12 h23
        · by_cases c2 : a3 ≤ 113 / 50
          · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s7) dm_6d_s7 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s7, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge c0, ha1.2⟩; exact ⟨le_of_not_ge c1, ha2.2⟩; exact ⟨ha3.1, c2⟩; exact ha4; exact ha5; exact ha6) h12 h23
          · by_cases c3 : a4 ≤ 113 / 50
            · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s8) dm_6d_s8 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s8, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge c0, ha1.2⟩; exact ⟨le_of_not_ge c1, ha2.2⟩; exact ⟨le_of_not_ge c2, ha3.2⟩; exact ⟨ha4.1, c3⟩; exact ha5; exact ha6) h12 h23
            · exact c1_run9 (lpCert cert_C1_std6_c171_c1_6d_s3_s9) dm_6d_s9 (fun i => by fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_6d_s3_s9, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num); exact ⟨le_of_not_ge c0, ha1.2⟩; exact ⟨le_of_not_ge c1, ha2.2⟩; exact ⟨le_of_not_ge c2, ha3.2⟩; exact ⟨le_of_not_ge c3, ha4.2⟩; exact ha5; exact ha6) h12 h23)
  exact hs y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6

theorem c1_std6_5d_lo {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    c1SlotCond 1 (vec6 y1 y2 y3 2 y5 y6) ∨ c1SlotCond 2 (vec6 y1 y2 y3 2 y5 y6) := by
  have hord : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) → a2 ≤ a3 →
      c1SlotCond 1 (vec6 a1 a2 a3 2 a5 a6) ∨ c1SlotCond 2 (vec6 a1 a2 a3 2 a5 a6) := by
    intro a1 a2 a3 a5 a6 ha1 ha2 ha3 ha5 ha6 h23
    set x := vec6 a1 a2 a3 2 a5 a6
    by_cases c0 : a1 ≤ 113 / 50
    · by_cases c1 : a2 ≤ 113 / 50
      · exact c1_run6 (lpCert cert_C1_std6_c171_c1_5d_lo_s0) dm_5d_lo0 (fun i => by
          fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_5d_lo_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
          · exact ⟨ha1.1, c0⟩
          · exact ⟨ha2.1, c1⟩
          · exact ha3
          · exact ha5
          · exact ha6) h23
      · exact c1_run6 (lpCert cert_C1_std6_c171_c1_5d_lo_s1) dm_5d_lo1 (fun i => by
          fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_5d_lo_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
          · exact ⟨ha1.1, c0⟩
          · exact ⟨le_of_not_ge c1, ha2.2⟩
          · exact ha3
          · exact ha5
          · exact ha6) h23
    · exact c1_run6 (lpCert cert_C1_std6_c171_c1_5d_lo_s2) dm_5d_lo2 (fun i => by
        fin_cases i <;> (dsimp [x, box_C1_std6_c171_c1_5d_lo_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
        · exact ⟨le_of_not_ge c0, ha1.2⟩
        · exact ha2
        · exact ha3
        · exact ha5
        · exact ha6) h23
  by_cases h23 : y2 ≤ y3
  · exact hord y1 y2 y3 y5 y6 h1 h2 h3 h5 h6 h23
  · have s := c1SlotCond_swap23 y1 y2 y3 2 y5 y6
    rcases hord y1 y3 y2 y6 y5 h1 h3 h2 h6 h5 (le_of_not_ge h23) with h' | h'
    · exact Or.inr (s.2.1 h')
    · exact Or.inl (s.2.2 h')

theorem c1_std6_5d_hi {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    c1SlotCond 1 (vec6 y1 y2 y3 (63 / 25) y5 y6) ∨ c1SlotCond 2 (vec6 y1 y2 y3 (63 / 25) y5 y6) := by
  have hord : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) → a2 ≤ a3 →
      c1SlotCond 1 (vec6 a1 a2 a3 (63 / 25) a5 a6) ∨ c1SlotCond 2 (vec6 a1 a2 a3 (63 / 25) a5 a6) := by
    intro a1 a2 a3 a5 a6 ha1 ha2 ha3 ha5 ha6 h23
    exact c1_run6 (lpCert cert_C1_std6_c171_c1_5d_hi) dm_5d_hi (fun i => by
      fin_cases i <;> (dsimp [box_C1_std6_c171_c1_5d_hi, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
      · exact ha1
      · exact ha2
      · exact ha3
      · exact ha5
      · exact ha6) h23
  by_cases h23 : y2 ≤ y3
  · exact hord y1 y2 y3 y5 y6 h1 h2 h3 h5 h6 h23
  · have s := c1SlotCond_swap23 y1 y2 y3 (63 / 25) y5 y6
    rcases hord y1 y3 y2 y6 y5 h1 h3 h2 h6 h5 (le_of_not_ge h23) with h' | h'
    · exact Or.inr (s.2.1 h')
    · exact Or.inl (s.2.2 h')

theorem c1_std6_4d_edge {y1 y2 y3 a4 a5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ha4 : a4 = 2 ∨ a4 = 63 / 25) (ha5 : a5 = 2 ∨ a5 = 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    c1SlotCond 2 (vec6 y1 y2 y3 a4 a5 y6) := by
  rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl
  · exact c1_run3 (lpCert cert_C1_std6_c171_c1_4d_ll) dm_4d_ll fun i => by
      fin_cases i <;> (dsimp [box_C1_std6_c171_c1_4d_ll, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
      · exact h1
      · exact h2
      · exact h3
      · exact h6
  · exact c1_run3 (lpCert cert_C1_std6_c171_c1_4d_lh) dm_4d_lh fun i => by
      fin_cases i <;> (dsimp [box_C1_std6_c171_c1_4d_lh, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
      · exact h1
      · exact h2
      · exact h3
      · exact h6
  · have s := c1SlotCond_swap12 y1 y2 y3 (63 / 25) 2 y6
    exact s.2.2 (c1_run3 (lpCert cert_C1_std6_c171_c1_4d_lh) dm_4d_lh fun i => by
      fin_cases i <;> (dsimp [box_C1_std6_c171_c1_4d_lh, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
      · exact h2
      · exact h1
      · exact h3
      · exact h6)
  · exact c1_run3 (lpCert cert_C1_std6_c171_c1_4d_hh) dm_4d_hh fun i => by
      fin_cases i <;> (dsimp [box_C1_std6_c171_c1_4d_hh, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
      · exact h1
      · exact h2
      · exact h3
      · exact h6

/-- Helper: `c1SlotCond s` forbids a local minimum in variable `y_{4+s}`! -/
theorem not_localMin_slot {s : Fin 3} {c4 c5 c6 K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc4 : -(171 / 1000 : ℝ) ≤ c4) (hc4n : c4 ≠ 0)
    (hc5 : -(171 / 1000 : ℝ) ≤ c5) (hc5n : c5 ≠ 0)
    (hc6 : -(171 / 1000 : ℝ) ≤ c6) (hc6n : c6 ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hcond : c1SlotCond s (vec6 y1 y2 y3 y4 y5 y6)) :
    match s.val with
    | 0 => (2 < y4 ∧ y4 < 63 / 25) → ¬ IsLocalMin (fun q => taum y1 y2 y3 q y5 y6 + c4 * q + c5 * y5 + c6 * y6 + K) y4
    | 1 => (2 < y5 ∧ y5 < 63 / 25) → ¬ IsLocalMin (fun q => taum y1 y2 y3 y4 q y6 + c4 * y4 + c5 * q + c6 * y6 + K) y5
    | _ => (2 < y6 ∧ y6 < 63 / 25) → ¬ IsLocalMin (fun q => taum y1 y2 y3 y4 y5 q + c4 * y4 + c5 * y5 + c6 * q + K) y6 := by
  fin_cases s
  · intro h4o hloc
    refine not_localMin_of_c1SlotCond_0 (c := c4) (K := c5 * y5 + c6 * y6 + K) hc4 hc4n h1 h2 h3 h4o h5 h6 hcond ?_
    have heq : (fun q => taum y1 y2 y3 q y5 y6 + c4 * q + (c5 * y5 + c6 * y6 + K)) =
        (fun q => taum y1 y2 y3 q y5 y6 + c4 * q + c5 * y5 + c6 * y6 + K) := by funext q; ring
    rwa [heq]
  · intro h5o hloc
    have hc' : c1SlotCond 0 (vec6 y2 y3 y1 y5 y6 y4) := by
      rcases hcond with h | h | ⟨ha, hb⟩
      · exact Or.inl (by simpa [cleanDerivLinTarget, vec6] using h)
      · exact Or.inr (Or.inl (by simpa [pureConcTarget, vec6] using h))
      · exact Or.inr (Or.inr ⟨by simpa [muTarget, vec6] using ha, by simpa [dmPolySlot, vec6] using hb⟩)
    refine not_localMin_of_c1SlotCond_0 (c := c5) (K := c4 * y4 + c6 * y6 + K) hc5 hc5n h2 h3 h1 h5o h6 h4 hc' ?_
    have heq : (fun q => taum y2 y3 y1 q y6 y4 + c5 * q + (c4 * y4 + c6 * y6 + K)) =
        (fun q => taum y1 y2 y3 y4 q y6 + c4 * y4 + c5 * q + c6 * y6 + K) := by
      funext q; rw [← taum_cyc]; ring
    rwa [heq]
  · intro h6o hloc
    have hc' : c1SlotCond 0 (vec6 y3 y1 y2 y6 y4 y5) := by
      rcases hcond with h | h | ⟨ha, hb⟩
      · exact Or.inl (by simpa [cleanDerivLinTarget, vec6] using h)
      · exact Or.inr (Or.inl (by simpa [pureConcTarget, vec6] using h))
      · exact Or.inr (Or.inr ⟨by simpa [muTarget, vec6] using ha, by simpa [dmPolySlot, vec6] using hb⟩)
    refine not_localMin_of_c1SlotCond_0 (c := c6) (K := c4 * y4 + c5 * y5 + K) hc6 hc6n h3 h1 h2 h6o h4 h5 hc' ?_
    have heq : (fun q => taum y3 y1 y2 q y4 y5 + c6 * q + (c4 * y4 + c5 * y5 + K)) =
        (fun q => taum y1 y2 y3 y4 y5 q + c4 * y4 + c5 * y5 + c6 * q + K) := by
      funext q; rw [← taum_cyc2]; ring
    rwa [heq]

/-- Continuity of `(y4, y5, y6) ↦ taum y1 y2 y3 y4 y5 y6 + c4*y4 + c5*y5 + c6*y6 + K` on `[2, 63/25]^3`. -/
theorem continuousOn_taum_y456 {c4 c5 c6 K y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        taum y1 y2 y3 p.1.1 p.1.2 p.2 + c4 * p.1.1 + c5 * p.1.2 + c6 * p.2 + K)
      ((Set.Icc 2 (63 / 25) ×ˢ Set.Icc 2 (63 / 25)) ×ˢ Set.Icc 2 (63 / 25)) := by
  have hD : ∀ p ∈ ((Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc (2 : ℝ) (63 / 25)),
      0 < deltaY y1 y2 y3 p.1.1 p.1.2 p.2 := fun p hp =>
    deltaY_pos_252_30_4 h1 h2 h3 ⟨hp.1.1.1, by linarith [hp.1.1.2]⟩ hp.1.2 hp.2
  have hdih : ∀ (a b c : ℝ) (f4 f5 f6 : (ℝ × ℝ) × ℝ → ℝ),
      0 < a → Continuous f4 → Continuous f5 → Continuous f6 →
      (∀ p ∈ ((Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc (2 : ℝ) (63 / 25)),
        0 < deltaY a b c (f4 p) (f5 p) (f6 p)) →
      ContinuousOn (fun p => dihY a b c (f4 p) (f5 p) (f6 p))
        ((Set.Icc 2 (63 / 25) ×ˢ Set.Icc 2 (63 / 25)) ×ˢ Set.Icc 2 (63 / 25)) := by
    intro a b c f4 f5 f6 ha hf4 hf5 hf6 hDp
    refine ContinuousOn.congr (f := fun p => Real.pi / 2 + Real.arctan (-deltaX4 (a * a) (b * b) (c * c) (f4 p * f4 p) (f5 p * f5 p) (f6 p * f6 p) *
        (Real.sqrt (4 * (a * a) * deltaY a b c (f4 p) (f5 p) (f6 p)))⁻¹)) ?_ ?_
    · refine continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_)
      refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ ?_ ?_)
      · exact ((by unfold deltaX4; fun_prop : Continuous fun p => -deltaX4 (a * a) (b * b) (c * c) (f4 p * f4 p) (f5 p * f5 p) (f6 p * f6 p))).continuousOn
      · exact ((by unfold deltaY deltaX; fun_prop : Continuous fun p => Real.sqrt (4 * (a * a) * deltaY a b c (f4 p) (f5 p) (f6 p)))).continuousOn
      · intro p hp; exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by positivity) (hDp p hp)))
    · intro p hp; exact Kepler.Text.OxAtanBridge.dihY_eq_atn ha (hDp p hp)
  have heq : (fun p : (ℝ × ℝ) × ℝ => taum y1 y2 y3 p.1.1 p.1.2 p.2 + c4 * p.1.1 + c5 * p.1.2 + c6 * p.2 + K) =
      (fun p => rho y1 * dihY y1 y2 y3 p.1.1 p.1.2 p.2 + rho y2 * dihY y2 y3 y1 p.1.2 p.2 p.1.1 +
        rho y3 * dihY y3 y1 y2 p.2 p.1.1 p.1.2 - (Real.pi + sol0) + c4 * p.1.1 + c5 * p.1.2 + c6 * p.2 + K) := by
    funext p; rw [taum_eq_rhoDih]
  rw [heq]
  have hd1 := hdih y1 y2 y3 (fun p => p.1.1) (fun p => p.1.2) (fun p => p.2) (by linarith) (by fun_prop) (by fun_prop) (by fun_prop) hD
  have hd2 := hdih y2 y3 y1 (fun p => p.1.2) (fun p => p.2) (fun p => p.1.1) (by linarith) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun p hp => by have : deltaY y2 y3 y1 p.1.2 p.2 p.1.1 = deltaY y1 y2 y3 p.1.1 p.1.2 p.2 := by unfold deltaY deltaX; ring
                    rw [this]; exact hD p hp)
  have hd3 := hdih y3 y1 y2 (fun p => p.2) (fun p => p.1.1) (fun p => p.1.2) (by linarith) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun p hp => by have : deltaY y3 y1 y2 p.2 p.1.1 p.1.2 = deltaY y1 y2 y3 p.1.1 p.1.2 p.2 := by unfold deltaY deltaX; ring
                    rw [this]; exact hD p hp)
  exact (((((((continuousOn_const.mul hd1).add (continuousOn_const.mul hd2)).add (continuousOn_const.mul hd3)).sub continuousOn_const).add
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => c4 * p.1.1).continuousOn).add
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => c5 * p.1.2).continuousOn).add
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => c6 * p.2).continuousOn).add continuousOn_const

/-- **Reusable `C1_std6_c171` Boundary Elimination**: any `(t4, t5, t6) ∈ [2, 63/25]^3`
where interior coordinates are local minima MUST lie at a corner `{2, 63/25}^3`! -/
theorem c1_std6_all_bd_of_locMin {c4 c5 c6 K y1 y2 y3 t4 t5 t6 : ℝ}
    (hc4 : -(171 / 1000 : ℝ) ≤ c4) (hc4n : c4 ≠ 0)
    (hc5 : -(171 / 1000 : ℝ) ≤ c5) (hc5n : c5 ≠ 0)
    (hc6 : -(171 / 1000 : ℝ) ≤ c6) (hc6n : c6 ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht4 : 2 ≤ t4 ∧ t4 ≤ 63 / 25) (ht5 : 2 ≤ t5 ∧ t5 ≤ 63 / 25) (ht6 : 2 ≤ t6 ∧ t6 ≤ 63 / 25)
    (hloc4 : 2 < t4 → t4 < 63 / 25 → IsLocalMin (fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 + c6 * t6 + K) t4)
    (hloc5 : 2 < t5 → t5 < 63 / 25 → IsLocalMin (fun q => taum y1 y2 y3 t4 q t6 + c4 * t4 + c5 * q + c6 * t6 + K) t5)
    (hloc6 : 2 < t6 → t6 < 63 / 25 → IsLocalMin (fun q => taum y1 y2 y3 t4 t5 q + c4 * t4 + c5 * t5 + c6 * q + K) t6) :
    (t4 = 2 ∨ t4 = 63 / 25) ∧ (t5 = 2 ∨ t5 = 63 / 25) ∧ (t6 = 2 ∨ t6 = 63 / 25) := by
  have h1d : ∀ (a1 a2 a3 a4 a5 a6 c_4 c_5 c_6 : ℝ),
      (-(171 / 1000 : ℝ) ≤ c_4) → c_4 ≠ 0 → (-(171 / 1000 : ℝ) ≤ c_5) → c_5 ≠ 0 → (-(171 / 1000 : ℝ) ≤ c_6) → c_6 ≠ 0 →
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (a4 = 2 ∨ a4 = 63 / 25) → (a5 = 2 ∨ a5 = 63 / 25) → (2 < a6 ∧ a6 < 63 / 25) →
      ¬ IsLocalMin (fun q => taum a1 a2 a3 a4 a5 q + c_4 * a4 + c_5 * a5 + c_6 * q + K) a6 := by
    intro a1 a2 a3 a4 a5 a6 c_4 c_5 c_6 hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ha4 ha5 ha6o
    have ha4b : 2 ≤ a4 ∧ a4 ≤ 63 / 25 := by rcases ha4 with rfl | rfl <;> constructor <;> norm_num
    have ha5b : 2 ≤ a5 ∧ a5 ≤ 63 / 25 := by rcases ha5 with rfl | rfl <;> constructor <;> norm_num
    exact not_localMin_slot (s := 2) hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ha4b ha5b ⟨le_of_lt ha6o.1, le_of_lt ha6o.2⟩
      (c1_std6_4d_edge ha1 ha2 ha3 ha4 ha5 ⟨le_of_lt ha6o.1, le_of_lt ha6o.2⟩) ha6o
  have h2d : ∀ (a1 a2 a3 a4 a5 a6 c_4 c_5 c_6 : ℝ),
      (-(171 / 1000 : ℝ) ≤ c_4) → c_4 ≠ 0 → (-(171 / 1000 : ℝ) ≤ c_5) → c_5 ≠ 0 → (-(171 / 1000 : ℝ) ≤ c_6) → c_6 ≠ 0 →
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (a4 = 2 ∨ a4 = 63 / 25) → (2 < a5 ∧ a5 < 63 / 25) → (2 < a6 ∧ a6 < 63 / 25) →
      ¬ (IsLocalMin (fun q => taum a1 a2 a3 a4 q a6 + c_4 * a4 + c_5 * q + c_6 * a6 + K) a5 ∧
         IsLocalMin (fun q => taum a1 a2 a3 a4 a5 q + c_4 * a4 + c_5 * a5 + c_6 * q + K) a6) := by
    intro a1 a2 a3 a4 a5 a6 c_4 c_5 c_6 hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ha4 ha5o ha6o ⟨hl5, hl6⟩
    have ha5b : 2 ≤ a5 ∧ a5 ≤ 63 / 25 := ⟨le_of_lt ha5o.1, le_of_lt ha5o.2⟩
    have ha6b : 2 ≤ a6 ∧ a6 ≤ 63 / 25 := ⟨le_of_lt ha6o.1, le_of_lt ha6o.2⟩
    rcases ha4 with rfl | rfl
    · rcases c1_std6_5d_lo ha1 ha2 ha3 ha5b ha6b with h5c | h6c
      · exact not_localMin_slot (s := 1) hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ⟨le_rfl, by norm_num⟩ ha5b ha6b h5c ha5o hl5
      · exact not_localMin_slot (s := 2) hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ⟨le_rfl, by norm_num⟩ ha5b ha6b h6c ha6o hl6
    · rcases c1_std6_5d_hi ha1 ha2 ha3 ha5b ha6b with h5c | h6c
      · exact not_localMin_slot (s := 1) hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ha5b ha6b h5c ha5o hl5
      · exact not_localMin_slot (s := 2) hc4' hc4n' hc5' hc5n' hc6' hc6n' ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ha5b ha6b h6c ha6o hl6
  by_cases hb4 : t4 = 2 ∨ t4 = 63 / 25
  · by_cases hb5 : t5 = 2 ∨ t5 = 63 / 25
    · by_cases hb6 : t6 = 2 ∨ t6 = 63 / 25
      · exact ⟨hb4, hb5, hb6⟩
      · push Not at hb6; have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2 hb6.2⟩
        exact absurd (hloc6 h6o.1 h6o.2) (h1d y1 y2 y3 t4 t5 t6 c4 c5 c6 hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 hb4 hb5 h6o)
    · push Not at hb5; have h5o : 2 < t5 ∧ t5 < 63 / 25 := ⟨lt_of_le_of_ne ht5.1 (Ne.symm hb5.1), lt_of_le_of_ne ht5.2 hb5.2⟩
      by_cases hb6 : t6 = 2 ∨ t6 = 63 / 25
      · refine absurd (hloc5 h5o.1 h5o.2) fun hl5 => h1d y1 y3 y2 t4 t6 t5 c4 c6 c5 hc4 hc4n hc6 hc6n hc5 hc5n h1 h3 h2 hb4 hb6 h5o ?_
        rwa [show (fun q => taum y1 y3 y2 t4 t6 q + c4 * t4 + c6 * t6 + c5 * q + K) = fun q => taum y1 y2 y3 t4 q t6 + c4 * t4 + c5 * q + c6 * t6 + K by funext q; rw [← taum_swap23]; ring]
      · push Not at hb6; have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2 hb6.2⟩
        exact absurd ⟨hloc5 h5o.1 h5o.2, hloc6 h6o.1 h6o.2⟩ (h2d y1 y2 y3 t4 t5 t6 c4 c5 c6 hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 hb4 h5o h6o)
  · push Not at hb4; have h4o : 2 < t4 ∧ t4 < 63 / 25 := ⟨lt_of_le_of_ne ht4.1 (Ne.symm hb4.1), lt_of_le_of_ne ht4.2 hb4.2⟩
    by_cases hb5 : t5 = 2 ∨ t5 = 63 / 25
    · by_cases hb6 : t6 = 2 ∨ t6 = 63 / 25
      · refine absurd (hloc4 h4o.1 h4o.2) fun hl4 => h1d y2 y3 y1 t5 t6 t4 c5 c6 c4 hc5 hc5n hc6 hc6n hc4 hc4n h2 h3 h1 hb5 hb6 h4o ?_
        rwa [show (fun q => taum y2 y3 y1 t5 t6 q + c5 * t5 + c6 * t6 + c4 * q + K) = fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 + c6 * t6 + K by funext q; rw [← taum_cyc]; ring]
      · push Not at hb6; have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2 hb6.2⟩
        refine absurd (⟨hloc6 h6o.1 h6o.2, hloc4 h4o.1 h4o.2⟩ : _ ∧ _) fun ⟨hl6, hl4⟩ =>
          h2d y2 y3 y1 t5 t6 t4 c5 c6 c4 hc5 hc5n hc6 hc6n hc4 hc4n h2 h3 h1 hb5 h6o h4o ⟨?_, ?_⟩
        · rwa [show (fun q => taum y2 y3 y1 t5 q t4 + c5 * t5 + c6 * q + c4 * t4 + K) = fun q => taum y1 y2 y3 t4 t5 q + c4 * t4 + c5 * t5 + c6 * q + K by funext q; rw [← taum_cyc]; ring]
        · rwa [show (fun q => taum y2 y3 y1 t5 t6 q + c5 * t5 + c6 * t6 + c4 * q + K) = fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 + c6 * t6 + K by funext q; rw [← taum_cyc]; ring]
    · push Not at hb5; have h5o : 2 < t5 ∧ t5 < 63 / 25 := ⟨lt_of_le_of_ne ht5.1 (Ne.symm hb5.1), lt_of_le_of_ne ht5.2 hb5.2⟩
      by_cases hb6 : t6 = 2 ∨ t6 = 63 / 25
      · refine absurd (⟨hloc4 h4o.1 h4o.2, hloc5 h5o.1 h5o.2⟩ : _ ∧ _) fun ⟨hl4, hl5⟩ =>
          h2d y3 y1 y2 t6 t4 t5 c6 c4 c5 hc6 hc6n hc4 hc4n hc5 hc5n h3 h1 h2 hb6 h4o h5o ⟨?_, ?_⟩
        · rwa [show (fun q => taum y3 y1 y2 t6 q t5 + c6 * t6 + c4 * q + c5 * t5 + K) = fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 + c6 * t6 + K by funext q; rw [← taum_cyc2]; ring]
        · rwa [show (fun q => taum y3 y1 y2 t6 t4 q + c6 * t6 + c4 * t4 + c5 * q + K) = fun q => taum y1 y2 y3 t4 q t6 + c4 * t4 + c5 * q + c6 * t6 + K by funext q; rw [← taum_cyc2]; ring]
      · push Not at hb6; have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2 hb6.2⟩
        rcases c1_std6_6d h1 h2 h3 ht4 ht5 ht6 with hc0 | hc1 | hc2
        · exact absurd (hloc4 h4o.1 h4o.2) (not_localMin_slot (s := 0) hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 ht4 ht5 ht6 hc0 h4o)
        · exact absurd (hloc5 h5o.1 h5o.2) (not_localMin_slot (s := 1) hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 ht4 ht5 ht6 hc1 h5o)
        · exact absurd (hloc6 h6o.1 h6o.2) (not_localMin_slot (s := 2) hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 ht4 ht5 ht6 hc2 h6o)

/-- **Master `C1_std6_c171` Full-Cube Corner Positivity** on `[2, 63/25]^3`. -/
theorem c1_std6_pos_of_corners {c4 c5 c6 K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc4 : -(171 / 1000 : ℝ) ≤ c4) (hc4n : c4 ≠ 0)
    (hc5 : -(171 / 1000 : ℝ) ≤ c5) (hc5n : c5 ≠ 0)
    (hc6 : -(171 / 1000 : ℝ) ≤ c6) (hc6n : c6 ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hcor : ∀ a4 ∈ ({(2 : ℝ), 63 / 25} : Set ℝ), ∀ a5 ∈ ({(2 : ℝ), 63 / 25} : Set ℝ),
      ∀ a6 ∈ ({(2 : ℝ), 63 / 25} : Set ℝ), 0 < taum y1 y2 y3 a4 a5 a6 + c4 * a4 + c5 * a5 + c6 * a6 + K) :
    0 < taum y1 y2 y3 y4 y5 y6 + c4 * y4 + c5 * y5 + c6 * y6 + K := by
  let S : Set ((ℝ × ℝ) × ℝ) := (Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc (2 : ℝ) (63 / 25)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => taum y1 y2 y3 p.1.1 p.1.2 p.2 + c4 * p.1.1 + c5 * p.1.2 + c6 * p.2 + K
  have hcomp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hne : S.Nonempty := ⟨((2, 2), 2), ⟨⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ⟨le_rfl, by norm_num⟩⟩⟩
  have hcont : ContinuousOn F S := continuousOn_taum_y456 h1 h2 h3
  obtain ⟨⟨⟨t4, t5⟩, t6⟩, ⟨⟨ht4, ht5⟩, ht6⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hmin' : ∀ p ∈ S, F ((t4, t5), t6) ≤ F p := fun p hp => isMinOn_iff.mp hmin p hp
  suffices hpos : 0 < F ((t4, t5), t6) from lt_of_lt_of_le hpos (hmin' ((y4, y5), y6) ⟨⟨h4, h5⟩, h6⟩)
  have hl4 : ∀ (_ : 2 < t4) (_ : t4 < 63 / 25), IsLocalMin (fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 + c6 * t6 + K) t4 := by
    intro a b
    filter_upwards [Icc_mem_nhds a b] with s hs
    exact hmin' ((s, t5), t6) ⟨⟨hs, ht5⟩, ht6⟩
  have hl5 : ∀ (_ : 2 < t5) (_ : t5 < 63 / 25), IsLocalMin (fun q => taum y1 y2 y3 t4 q t6 + c4 * t4 + c5 * q + c6 * t6 + K) t5 := by
    intro a b
    filter_upwards [Icc_mem_nhds a b] with s hs
    exact hmin' ((t4, s), t6) ⟨⟨ht4, hs⟩, ht6⟩
  have hl6 : ∀ (_ : 2 < t6) (_ : t6 < 63 / 25), IsLocalMin (fun q => taum y1 y2 y3 t4 t5 q + c4 * t4 + c5 * t5 + c6 * q + K) t6 := by
    intro a b
    filter_upwards [Icc_mem_nhds a b] with s hs
    exact hmin' ((t4, t5), s) ⟨⟨ht4, ht5⟩, hs⟩
  obtain ⟨hb4, hb5, hb6⟩ := c1_std6_all_bd_of_locMin hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 ht4 ht5 ht6 hl4 hl5 hl6
  exact hcor t4 hb4 t5 hb5 t6 hb6

/-! ## 5. Closure of `nliLp_3636849632` (`lpIneqStatement_041`) via `C1_std6_c171` -/

theorem lpW1_3636849632 : lpIneqStatement_041 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h218 : (2.18 : ℝ) = 109 / 50 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf1 : (0.0345 : ℝ) = 69 / 2000 := by norm_num
  have hf2 : (0.185545 : ℝ) = 37109 / 200000 := by norm_num
  have hf3 : (0.193139 : ℝ) = 193139 / 1000000 := by norm_num
  have hf4 : (0.170148 : ℝ) = 42537 / 250000 := by norm_num
  have hf5 : (0.13195 : ℝ) = 2639 / 20000 := by norm_num
  simp only [h218, h252, hf1, hf2, hf3, hf4, hf5] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  set c0q : QR := ⟨20106401, 9999999⟩
  set cyq : Fin 6 → QR := vec6 ⟨-37109, 199999⟩ ⟨-193139, 999999⟩ ⟨-193139, 999999⟩
    ⟨-42537, 249999⟩ ⟨-2639, 19999⟩ ⟨-2639, 19999⟩
  have hc0 : (qrToQ c0q : ℝ) = 20106401 / 10000000 := by
    dsimp [c0q, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hcy : (fun i : Fin 6 => (qrToQ (cyq i) : ℝ)) =
      vec6 (-(37109 / 200000)) (-(193139 / 1000000)) (-(193139 / 1000000))
        (-(42537 / 250000)) (-(2639 / 20000)) (-(2639 / 20000)) := by
    funext i; fin_cases i <;> (dsimp [cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  have heval : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0q cyq] none sp b t)
      {a1 a2 a3 a4 a5 a6 : ℝ}, (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6) →
      (∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) →
      0 < taum a1 a2 a3 a4 a5 a6 + (-(42537 / 250000)) * a4 + (-(2639 / 20000)) * a5 + (-(2639 / 20000)) * a6 +
        (20106401 / 10000000 - 37109 / 200000 * a1 - 193139 / 1000000 * a2 - 193139 / 1000000 * a3) := by
    intro b t sp hsub hc a1 a2 a3 a4 a5 a6 hm hsp
    have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
    have hcyi : ∀ i : Fin 6, (qrToQ (cyq i) : ℝ) = vec6 (-(37109 / 200000)) (-(193139 / 1000000)) (-(193139 / 1000000))
        (-(42537 / 250000)) (-(2639 / 20000)) (-(2639 / 20000)) i := fun i => congrFun hcy i
    simp only [Fin.sum_univ_six, vec6, hc0, hcyi] at hp; linarith
  have hres := c1_std6_pos_of_corners
    (c4 := -(42537 / 250000)) (c5 := -(2639 / 20000)) (c6 := -(2639 / 20000))
    (K := 20106401 / 10000000 - 37109 / 200000 * y1 - 193139 / 1000000 * y2 - 193139 / 1000000 * y3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith [hy1.1], hy1.2⟩ ⟨hy2.1, by linarith [hy2.2]⟩ ⟨hy3.1, by linarith [hy3.2]⟩ hy4 hy5 hy6 ?_
  · linarith
  · intro a4 ha4 a5 ha5 a6 ha6
    have hwing : ∀ {b t} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
        (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0q cyq] none [(1, 2)] b t)
        {q4 q5 : ℝ},
        (∀ b2 b3, (2 ≤ b2 ∧ b2 ≤ 109 / 50) → (2 ≤ b3 ∧ b3 ≤ 109 / 50) → (tBox b).mem (vec6 y1 b2 b3 q4 q5 q5)) →
        0 < taum y1 y2 y3 q4 q5 q5 + (-(42537 / 250000)) * q4 + (-(2639 / 20000)) * q5 + (-(2639 / 20000)) * q5 +
          (20106401 / 10000000 - 37109 / 200000 * y1 - 193139 / 1000000 * y2 - 193139 / 1000000 * y3) := by
      intro b t hsub hc q4 q5 hmem
      by_cases h23 : y2 ≤ y3
      · exact heval hsub hc (hmem y2 y3 hy2 hy3) fun p hp => by simp at hp; subst hp; exact h23
      · rw [taum_swap23]
        have := heval hsub hc (hmem y3 y2 hy3 hy2) fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23
        linarith
    rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
    · exact hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_LLL) fun b2 b3 hb2 hb3 i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hb2 | exact hb3)
    · exact heval (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_LLH) (fun i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy2 | exact hy3))
        (fun _ h => by cases h)
    · rw [taum_swap23]
      have := heval (a1 := y1) (a2 := y3) (a3 := y2) (a4 := 2) (a5 := 2) (a6 := 63 / 25)
        (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_LLH) (fun i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy3 | exact hy2))
        (fun _ h => by cases h)
      linarith
    · exact hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_LHH) fun b2 b3 hb2 hb3 i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_LHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hb2 | exact hb3)
    · exact hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_HLL) fun b2 b3 hb2 hb3 i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HLL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hb2 | exact hb3)
    · exact heval (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_HLH) (fun i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy2 | exact hy3))
        (fun _ h => by cases h)
    · rw [taum_swap23]
      have := heval (a1 := y1) (a2 := y3) (a3 := y2) (a4 := 63 / 25) (a5 := 2) (a6 := 63 / 25)
        (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_HLH) (fun i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HLH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy3 | exact hy2))
        (fun _ h => by cases h)
      linarith
    · exact hwing (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩))
        (lpCert cert_nliLp_3636849632_face_3d_HHH) fun b2 b3 hb2 hb3 i => by
          fin_cases i <;> (dsimp [box_nliLp_3636849632_face_3d_HHH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hb2 | exact hb3)

end Kepler.Nli.LpCompact.CloseW1
