/-
LocalAuto28 — port of `scripts/local/NUXCOEA.hl` (7741 ln; 1 def + 100
theorems — the BBs/MMs annulus *deformation* bank of the appendix-to-Local-Fan
chapter).  The file is organised as the source: a shared deformation substrate
(`v3_defor_v4`/`v3_defor_v5`), the mod/annulus toolkit, the `MK` deformation
family around the index `l` (using `w (l+k-1)` as the fixed neighbour), the
`TWO_CASES` twins of the same family (using `w (SUC l)`), the local-fan
deformation tower, and the terminal `NUXCOEA` / `*v2` registry twins.

Encoding:
- HOL `real^3` <-> `V3`; `norm v pow 2` <-> `norm v ^ 2`; `dist(x,y)` <->
  `dist x y`; `SUC n` <-> `n + 1`; `w (l + k - 1)` kept verbatim.
- `collinear {vec 0, a, b}` <-> `Collinear ℝ ({0, a, b} : Set V3)`;
  `aff_gt {vec 0} {u, v}` <-> `affGt {0} {u, v}` (Kepler.Geom);
  `azim (vec 0) u v w` <-> `azim 0 u v w` (4-point `azim`, Kepler.Geom).
- scs accessors: `scs_k_v39 s` <-> `s.k`, `scs_a_v39` <-> `s.a`,
  `scs_b_v39` <-> `s.b`, `scs_J_v39 s l i` <-> `s.J l i`, `scs_diag k l i` <->
  `scsDiag k l i`; `is_scs_v39`/`MMs_v39`/`BBs_v39`/`BBprime_v39`/`taustar_v39`/
  `dsv_v39` <-> `isScsV39`/`MMsV39`/`BBsV39`/`BBprimeV39`/`taustarV39`/`dsvV39`
  (LocalAuto1); `ball_annulus`/`h0` <-> `ballAnnulus`/`h0` (PackingAuto2).
- `v3_defor_v1 a v1 v2 x1 x2 x5 x6 x3` <-> `v3DeforV1_p17` (LocalAuto17,
  EYYPQDW lane; `ups_x` <-> `upsX` (SphereKit canonical)).  `rho_node1` <-> `rhoNode1`,
  `interior_angle1` <-> `interiorAngle1`, `deformation` <-> `Deformation`,
  `lunar` <-> `Lunar`, `generic` <-> `Generic`, `convex_local_fan` <->
  `ConvexLocalFan` (LocalAuto1).
- `IMAGE w (:num)` <-> `Set.range w`; `IMAGE (\i. w i, w (SUC i)) (:num)` <->
  `Set.range fun i => (w i, w (i + 1))`; `ITER i f x` <-> `f^[i] x`;
  `@a. a, x IN FF` <-> `Classical.epsilon`, abbreviated `epPair_p28`;
  `--e < t /\ t < e` <-> `-ε < t ∧ t < ε`.
- `v3_defor_v4` (IMJXPHR.hl:87) is copied as `v3DeforV4_p28` — NEEDS: the
  IMJXPHR lane (same wave, LocalAuto29+) should delete this copy and import.
- The composed registry twins `NUXCOEA`/`NUXCOEAv2`/`IMJXPHRv2`/`ODXLSTCv2`
  are `mk_imp(ZLZTHIC_concl, mk_imp (MHAEYJN_concl, _concl))`; the two
  antecedents are carried as the hypothesis arguments `ZLZTHIC_concl` /
  `MHAEYJN_concl` (LocalAuto1 statements).  DISCHARGES: proving the local
  giants below discharges those registry `sorry`s.  `IMJXPHR_concl`
  (IMJXPHR.hl:9682) and `ODXLSTCv2_concl` (ODXLSTC.hl:1695) are restated
  verbatim (their owners are same-wave LocalAuto29-33; not imported).
- `check_completeness_claimA_concl` is commented out in the source
  (NUXCOEA.hl:7735) and is not ported.
- No `native_decide`; the proved items are mechanical (mod arithmetic,
  annulus membership, definitional unfolding of `v3_defor_v5`, continuity
  lift).  The deformation/fan giants are `sorry` (skeleton-first).
- FILL ROUND (2026-09): 76 -> 63 sorries.  Proved: `W_IN_BB_FUN_EQ`
  (quasi-injectivity via is_scs diag >= 2), the continuity/openness pair
  `EXISTS_SMALL_{LE,LT}_CONST_ADD` (via a `_p28` fill kit: local copies of
  LA17's private cross3/upsX bridges + the deformation identities
  `deforEval_p28` (`norm^2 = X3`, `norm(deform + v1)^2 = x2`) and
  `deforId_p28` (`deform(x5) + v1 = v2`, shimming the sorried IMJXPHR-lane
  `V3_DEFOR_ID`/`EYYPQDW_NORM*`)), the annulus membership
  `DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS`, the NOT_IN_V quartet + COM/EQ
  folds (sitting on the sorried LA34 `HYPER_MM_COLLINEAR(_TWO_CASES)`
  blockers), `DIST_V3_DEFOR_EDGE_SUC`, `EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE`
  (norm design), and the MK `V3_DEFOR_EQ_IN_FF_{MK,MK_SYM}` quartet
  (quasi-injectivity + residue arithmetic).  Fill-kit helpers are `private`.
- KNOWN MIS-PORTS (unprovable as stated, left `sorry` + NEEDS note):
  `V3_DEFOR_EQ_IN_FF_SUB_MK` and `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES`
  use the INCOMING epsilon (`epPair_p28`) where HOL's statement uses the
  OUTGOING one (`rhoNode1`-style); the incoming sets are singletons different
  from `deform`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto17
import Kepler.Text.LocalAuto34
import Kepler.Text.LocalAuto35
import Kepler.Text.LocalAuto37
import Kepler.Text.OdxlstcBridge
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Definitions -/

/-- HOL `v3_defor_v4 a x1 x2 x6 v1 w v t` (IMJXPHR.hl:87); the base
deformation fixing every point except `w`.  NEEDS: IMJXPHR lane copy. -/
noncomputable def v3DeforV4_p28 (a x1 x2 x6 : ℝ) (v1 w v : V3) (t : ℝ) : V3 :=
  if v = w then v3DeforV1_p17 a v1 w x1 x2 x6 x6 (x2 - t) else v

/-- HOL `v3_defor_v5 a x1 x5 x2 v1 v2 v t` (NUXCOEA.hl:152): the affine
re-centring of `v3_defor_v4` around `v1`. -/
noncomputable def v3DeforV5_p28 (a x1 x5 x2 : ℝ) (v1 v2 v : V3) (t : ℝ) : V3 :=
  v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (v - v1) t + v1

/-- HOL `@a. a, x IN FF` (epsilon witness of an edge at `x`). -/
noncomputable def epPair_p28 (FF : Set (V3 × V3)) (x : V3) : V3 :=
  Classical.epsilon fun a => (a, x) ∈ FF

/-! ## Section 0: mod arithmetic, annulus membership, scs mod-invariance -/

/-- HOL `EQ_SUC_K_SUB` (NUXCOEA.hl:156). -/
theorem EQ_SUC_K_SUB_p28 {k l i : ℕ} (h : l % k = (i + 1) % k) (hk : 1 < k) :
    (l + k - 1) % k = i % k := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h0k : 0 < k := by omega
    have hm : i % k < k := Nat.mod_lt _ h0k
    have h2 : i % k + 1 = k := by
      have h1 : (i + 1) % k = 0 := by simpa using h.symm
      rw [Nat.add_mod, Nat.mod_eq_of_lt hk] at h1
      rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hsub : i % k + 1 - k < k := by omega
        have e : i % k + 1 = i % k + 1 - k + k := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at h1
        omega
    rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega
  · have h' : ((l - 1) + 1) % k = (i + 1) % k := by rwa [Nat.sub_add_cancel hl]
    have h'' : (l - 1) % k = i % k :=
      Nat.ModEq.add_right_cancel' 1 h'
    have e1 : l + k - 1 = (l - 1) + k := by omega
    rw [e1, Nat.add_mod_right]
    exact h''

/-- HOL `EQ_SUC_K_SUB3` (NUXCOEA.hl:164); same statement, `3 < k`. -/
theorem EQ_SUC_K_SUB3_p28 {k l i : ℕ} (h : l % k = (i + 1) % k) (hk : 3 < k) :
    (l + k - 1) % k = i % k :=
  EQ_SUC_K_SUB_p28 h (by omega)

/-- One-index mod-folding under periodicity (shared by the `CHANGE_*` kit). -/
theorem modPeriodic_p28 {α : Sort u} {f : ℕ → α} {k : ℕ} (hk : 0 < k)
    (hper : ∀ i, f (i + k) = f i) {j j1 : ℕ} (hj : j % k = j1 % k) : f j = f j1 := by
  have key : ∀ q j : ℕ, f (j + q * k) = f j := by
    intro q
    induction q with
    | zero => intro j; simp
    | succ q ih =>
        intro j
        have e : j + Nat.succ q * k = (j + q * k) + k := by
          rw [Nat.succ_mul]; omega
        rw [e, hper, ih]
  rcases Nat.le_total j j1 with hle | hle
  · have h0k : 0 < k := hk
    have hm : j % k < k := Nat.mod_lt _ h0k
    have hr : (j1 - j) % k < k := Nat.mod_lt _ h0k
    have hjj : j + (j1 - j) = j1 := by omega
    have hsum : (j % k + (j1 - j) % k) % k = j % k := by
      rw [← Nat.add_mod, hjj, hj]
    rcases Nat.lt_or_ge (j % k + (j1 - j) % k) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hsum
      have hd0 : (j1 - j) % k = 0 := by omega
      have hkey := Nat.div_add_mod (j1 - j) k
      rw [hd0, Nat.mul_comm, Nat.add_zero] at hkey
      obtain ⟨q, hq⟩ : ∃ q, j1 - j = q * k := ⟨(j1 - j) / k, hkey.symm⟩
      have hje : j1 = j + q * k := by omega
      rw [hje, key]
    · have hsub : j % k + (j1 - j) % k - k < k := by omega
      have e : j % k + (j1 - j) % k = j % k + (j1 - j) % k - k + k := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hsum
      omega
  · have h0k : 0 < k := hk
    have hm : j1 % k < k := Nat.mod_lt _ h0k
    have hr : (j - j1) % k < k := Nat.mod_lt _ h0k
    have hjj : j1 + (j - j1) = j := by omega
    have hsum : (j1 % k + (j - j1) % k) % k = j1 % k := by
      rw [← Nat.add_mod, hjj, ← hj]
    rcases Nat.lt_or_ge (j1 % k + (j - j1) % k) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hsum
      have hd0 : (j - j1) % k = 0 := by omega
      have hkey := Nat.div_add_mod (j - j1) k
      rw [hd0, Nat.mul_comm, Nat.add_zero] at hkey
      obtain ⟨q, hq⟩ : ∃ q, j - j1 = q * k := ⟨(j - j1) / k, hkey.symm⟩
      have hje : j = j1 + q * k := by omega
      rw [hje, key]
    · have hsub : j1 % k + (j - j1) % k - k < k := by omega
      have e : j1 % k + (j - j1) % k = j1 % k + (j - j1) % k - k + k := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hsum
      omega

/-- HOL `WL_IN_V` (NUXCOEA.hl:177). -/
theorem WL_IN_V_p28 (w : ℕ → V3) (l : ℕ) : w l ∈ Set.range w := ⟨l, rfl⟩

/-- HOL `WL_IN_FF` (NUXCOEA.hl:185). -/
theorem WL_IN_FF_p28 (w : ℕ → V3) (l : ℕ) :
    (w l, w (l + 1)) ∈ Set.range (fun i : ℕ => (w i, w (i + 1))) := ⟨l, rfl⟩

/-- HOL `WL_IN_BALL_ANNULUS` (NUXCOEA.hl:192). -/
theorem WL_IN_BALL_ANNULUS_p28 (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : BBsV39 s w) :
    w l ∈ ballAnnulus := h.1 ⟨l, rfl⟩

/-- HOL `NORM_LE_2_IN_BBS` (NUXCOEA.hl:205). -/
theorem NORM_LE_2_IN_BBS_p28 (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : BBsV39 s w) :
    2 ≤ ‖w l‖ := by
  have h1 : w l ∈ ballAnnulus := h.1 ⟨l, rfl⟩
  have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
  rw [h2, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, sub_zero] at h1
  linarith

/-- HOL `MMS_IMP_BBS` (NUXCOEA.hl:213). -/
theorem MMS_IMP_BBS_p28 (s : ScsV39) (w : ℕ → V3) (h : w ∈ MMsV39 s) : BBsV39 s w := by
  simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at h
  exact h.1.1.1

/-- HOL `MMS_IMP_BBPRIME` (NUXCOEA.hl:217). -/
theorem MMS_IMP_BBPRIME_p28 (s : ScsV39) (w : ℕ → V3) (h : w ∈ MMsV39 s) :
    w ∈ BBprimeV39 s := by
  simp only [MMsV39, BBprime2V39, Set.mem_setOf_eq] at h
  exact h.1.1

/-- HOL `NORM_LE_2_IN_MMS` (NUXCOEA.hl:221). -/
theorem NORM_LE_2_IN_MMS_p28 (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : w ∈ MMsV39 s) :
    2 ≤ ‖w l‖ :=
  NORM_LE_2_IN_BBS_p28 s w l (MMS_IMP_BBS_p28 s w h)

/-- Mod-folding of the first scs index under `periodic2`. -/
theorem modPeriodic2_first_p28 {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ} (hk : 0 < k)
    (hper : Periodic2 f k) {j j1 l : ℕ} (hj : j % k = j1 % k) : f j l = f j1 l :=
  modPeriodic_p28 (f := fun i => f i l) hk (fun i => (hper i l).1) hj

/-- Mod-folding of the second scs index under `periodic2`. -/
theorem modPeriodic2_second_p28 {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ} (hk : 0 < k)
    (hper : Periodic2 f k) {j j1 l : ℕ} (hj : j % k = j1 % k) : f l j = f l j1 :=
  modPeriodic_p28 (f := fun i => f l i) hk (fun i => (hper l i).2) hj

/-- HOL `CHANGE_A_SCS_MODL` (NUXCOEA.hl:227). -/
theorem CHANGE_A_SCS_MODL_p28 (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
    (hj : j % s.k = j1 % s.k) : s.a j l = s.a j1 l :=
  modPeriodic2_first_p28 (by have := hs.2.1; omega) hs.2.2.2.2.2.2.2.1 hj

/-- HOL `CHANGE_A_SCS_MODR` (NUXCOEA.hl:239). -/
theorem CHANGE_A_SCS_MODR_p28 (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
    (hj : j % s.k = j1 % s.k) : s.a l j = s.a l j1 :=
  modPeriodic2_second_p28 (by have := hs.2.1; omega) hs.2.2.2.2.2.2.2.1 hj

/-- HOL `CHANGE_A_SCS_MOD` (NUXCOEA.hl:251). -/
theorem CHANGE_A_SCS_MOD_p28 (s : ScsV39) (hs : isScsV39 s) (j j1 l l1 : ℕ)
    (hj : j % s.k = j1 % s.k) (hl : l % s.k = l1 % s.k) : s.a l j = s.a l1 j1 :=
  (CHANGE_A_SCS_MODL_p28 s hs l l1 j hl).trans (CHANGE_A_SCS_MODR_p28 s hs j j1 l1 hj)

/-- HOL `CHANGE_B_SCS_MODL` (NUXCOEA.hl:263). -/
theorem CHANGE_B_SCS_MODL_p28 (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
    (hj : j % s.k = j1 % s.k) : s.b j l = s.b j1 l :=
  modPeriodic2_first_p28 (by have := hs.2.1; omega) hs.2.2.2.2.2.2.2.2.2.2.1 hj

/-- HOL `CHANGE_B_SCS_MODR` (NUXCOEA.hl:275). -/
theorem CHANGE_B_SCS_MODR_p28 (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
    (hj : j % s.k = j1 % s.k) : s.b l j = s.b l j1 :=
  modPeriodic2_second_p28 (by have := hs.2.1; omega) hs.2.2.2.2.2.2.2.2.2.2.1 hj

/-- HOL `CHANGE_B_SCS_MOD` (NUXCOEA.hl:287). -/
theorem CHANGE_B_SCS_MOD_p28 (s : ScsV39) (hs : isScsV39 s) (j j1 l l1 : ℕ)
    (hj : j % s.k = j1 % s.k) (hl : l % s.k = l1 % s.k) : s.b l j = s.b l1 j1 :=
  (CHANGE_B_SCS_MODL_p28 s hs l l1 j hl).trans (CHANGE_B_SCS_MODR_p28 s hs j j1 l1 hj)

/-- HOL `CHANGE_W_IN_BBS_MOD_LE3` (NUXCOEA.hl:299). -/
theorem CHANGE_W_IN_BBS_MOD_LE3_p28 (s : ScsV39) (w : ℕ → V3) (j j1 : ℕ)
    (hk : 3 ≤ s.k) (hbb : BBsV39 s w) (hj : j % s.k = j1 % s.k) : w j = w j1 :=
  modPeriodic_p28 (by omega) hbb.2.1 hj

/-- HOL `CHANGE_W_IN_BBS_MOD_IS_SCS` (NUXCOEA.hl:311). -/
theorem CHANGE_W_IN_BBS_MOD_IS_SCS_p28 (s : ScsV39) (w : ℕ → V3) (j j1 : ℕ)
    (hs : isScsV39 s) (hbb : BBsV39 s w) (hj : j % s.k = j1 % s.k) : w j = w j1 :=
  CHANGE_W_IN_BBS_MOD_LE3_p28 s w j j1 (by have := hs.2.1; omega) hbb hj

/-- HOL `EXPAND_PERIODIC` (NUXCOEA.hl:325). -/
theorem EXPAND_PERIODIC_p28 (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : BBsV39 s w) :
    w (l + s.k) = w l := h.2.1 l

/-- Origin-based three-point collinearity (the shape of every `collinear
{vec 0, _, _}` hypothesis in this file). -/
theorem collinear_origin_pair_p28 (a b : V3) :
    Collinear ℝ ({0, a, b} : Set V3) ↔
      ∃ v : V3, (∃ r : ℝ, a = r • v) ∧ ∃ r : ℝ, b = r • v := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, hv⟩
    obtain ⟨r0, h0⟩ := hv 0 (by simp)
    obtain ⟨ra, ha⟩ := hv a (by simp)
    obtain ⟨rb, hb⟩ := hv b (by simp)
    simp only [vadd_eq_add] at h0 ha hb
    have hpa : p₀ = -(r0 • v : V3) := by
      have h : p₀ + r0 • v = 0 := by rw [add_comm]; exact h0.symm
      rw [← eq_neg_iff_add_eq_zero] at h
      exact h
    refine ⟨v, ⟨ra - r0, ?_⟩, ⟨rb - r0, ?_⟩⟩
    · rw [ha, hpa, sub_smul, sub_eq_add_neg]
    · rw [hb, hpa, sub_smul, sub_eq_add_neg]
  · rintro ⟨v, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    refine ⟨(0:V3), v, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by rw [vadd_eq_add, add_zero, zero_smul]⟩
    · exact ⟨r1, by rw [hr1, vadd_eq_add, add_zero]⟩
    · exact ⟨r2, by rw [hr2, vadd_eq_add, add_zero]⟩

/-- HOL `COLLINEAR_EQ_SUB_NEG` (NUXCOEA.hl:329). -/
theorem COLLINEAR_EQ_SUB_NEG_p28 (v1 v2 : V3) :
    Collinear ℝ ({0, -v1, v2 - v1} : Set V3) ↔ Collinear ℝ ({0, v1, v2} : Set V3) := by
  rw [collinear_origin_pair_p28, collinear_origin_pair_p28]
  constructor
  · rintro ⟨v, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    refine ⟨v, ⟨-r1, ?_⟩, ⟨r2 - r1, ?_⟩⟩
    · rw [neg_smul, ← hr1, neg_neg]
    · have e1 : v1 = -(r1 • v) := by rw [← hr1, neg_neg]
      have h := hr2
      rw [e1, sub_eq_add_neg] at h
      rw [sub_smul]
      exact by rw [eq_sub_of_add_eq h, neg_neg]
  · rintro ⟨v, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    refine ⟨v, ⟨-r1, ?_⟩, ⟨r2 - r1, ?_⟩⟩
    · rw [neg_smul, ← hr1]
    · rw [sub_smul, hr2, hr1]

/-- HOL `MIN_LEAST` (NUXCOEA.hl:3664). -/
theorem MIN_LEAST_p28 (X : Set ℕ) (c : ℕ) (hc : c ∈ X) :
    minNum X ∈ X ∧ minNum X ≤ c := by
  have hne : X.Nonempty := ⟨c, hc⟩
  have hleast : ∃ y, y ∈ X ∧ ∀ m ∈ X, y ≤ m :=
    ⟨sInf X, Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩
  have hspec := Classical.epsilon_spec (p := fun n => n ∈ X ∧ ∀ m ∈ X, n ≤ m) hleast
  simp only [minNum]
  exact ⟨hspec.1, hspec.2 c hc⟩

/-- HOL `W_IN_BB_FUN_EQ` (NUXCOEA.hl:3647) — quasi-injectivity of an `MMs`
realisation modulo `k`. -/
theorem W_IN_BB_FUN_EQ_p28 (s : ScsV39) (w : ℕ → V3) (x y : ℕ) (hs : isScsV39 s)
    (hbb : BBsV39 s w) (h : w x = w y) : x % s.k = y % s.k := by
  obtain ⟨-, hk3le, -, -, -, -, -, -, -, -, -, -, -, -, -, htwo, -, -, -, -, -⟩ := hs
  have hk0 : 0 < s.k := by omega
  have hwx : w (x % s.k) = w x :=
    modPeriodic_p28 (f := w) hk0 hbb.2.1 (Nat.mod_mod x s.k)
  have hwy : w (y % s.k) = w y :=
    modPeriodic_p28 (f := w) hk0 hbb.2.1 (Nat.mod_mod y s.k)
  by_contra hne
  have hdist : dist (w (x % s.k)) (w (y % s.k)) = 0 := by
    rw [hwx, hwy, h, dist_self]
  have hle := (hbb.2.2.1 (x % s.k) (y % s.k)).1
  rw [hdist] at hle
  exact absurd (htwo (x % s.k) (y % s.k)
    ⟨Nat.mod_lt _ hk0, Nat.mod_lt _ hk0, fun hc => hne (by rw [hc])⟩)
    (by linarith)

/-! ## Section 1: the v3_defor_v5 substrate -/

/-- HOL `FUN_V3_DEFOR_V5` (NUXCOEA.hl:2817). -/
theorem FUN_V3_DEFOR_V5_p28 (a x1 x5 x2 : ℝ) (v1 w v : V3) :
    v3DeforV5_p28 a x1 x5 x2 v1 w v = fun t => v3DeforV5_p28 a x1 x5 x2 v1 w v t :=
  rfl

/-- HOL `V_DEFORMATION_V3_DEFOR_V5` (NUXCOEA.hl:2871). -/
theorem V_DEFORMATION_V3_DEFOR_V5_p28 (w : ℕ → V3) (x1 x5 x2 t : ℝ) (v1 v2 : V3) :
    Set.range (fun i => v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1) =
      (fun v => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) '' Set.range w := by
  ext x
  simp only [Set.mem_range, Set.mem_image, v3DeforV5_p28]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨w i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- HOL `E_DEFORMATION_V3_DEFOR_V5` (NUXCOEA.hl:2880). -/
theorem E_DEFORMATION_V3_DEFOR_V5_p28 (w : ℕ → V3) (x1 x5 x2 t : ℝ) (v1 v2 : V3) :
    Set.range (fun i => {v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
        v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1}) =
      (fun S => (fun v => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) '' S) ''
        Set.range (fun i : ℕ => {w i, w (i + 1)}) := by
  ext x
  simp only [Set.mem_range, Set.mem_image, v3DeforV5_p28]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨{w i, w (i + 1)}, ⟨i, rfl⟩, by simp [Set.image_pair]⟩
  · rintro ⟨S, ⟨i, rfl⟩, hx⟩
    rw [← hx]
    simp [Set.image_pair]

/-- HOL `F_DEFORMATION_V3_DEFOR_V5` (NUXCOEA.hl:2905). -/
theorem F_DEFORMATION_V3_DEFOR_V5_p28 (w : ℕ → V3) (x1 x5 x2 t : ℝ) (v1 v2 : V3) :
    Set.range (fun i => (v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
        v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1)) =
      (fun uv => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 t,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 t)) ''
        Set.range (fun i : ℕ => (w i, w (i + 1))) := by
  ext x
  simp only [Set.mem_range, Set.mem_image, v3DeforV5_p28]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(w i, w (i + 1)), ⟨i, rfl⟩, rfl⟩
  · rintro ⟨uv, ⟨i, rfl⟩, hxy⟩
    exact ⟨i, hxy⟩

/-- HOL `EYYPQDW_CONTINUOUS_LIFT_DIST_ADD` (NUXCOEA.hl:363); `lift` collapses
to the identity (LocalAuto11 convention). -/
theorem EYYPQDW_CONTINUOUS_LIFT_DIST_ADD_p28 (v1 v2 w v : V3)
    (x1 x2 x3 x4 x5 x6 a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (h6 : 0 < x6)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
    (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5) :
    ContinuousAt (fun y => dist (v3DeforV1_p17 a v1 v2 x1 x2 x5 x6 y + w) v) x3 := by
  have hc := EYYPQDW_CONTINUOUS_AT_X_p17 a v1 v2 x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
    hnc hx1 hx2 hx6 ha hups
  exact (hc.add continuousAt_const).dist continuousAt_const

/-- The deformed edge set `IMAGE (\uv. (v5 (FST uv) t, v5 (SND uv) t)) FF`
(abbreviation used in every azim/interior-angle statement below). -/
noncomputable def deformedFF_p28 (x1 x5 x2 : ℝ) (v1 v2 : V3) (t : ℝ)
    (FF : Set (V3 × V3)) : Set (V3 × V3) :=
  (fun uv => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 t,
    v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 t)) '' FF

/-! ## Section 1b: fill kit — local copies of the LA17 private cross3/upsX
bridges plus the `v3_defor_v5` evaluation identities (shim: LA17 keeps these
`private`, and the IMJXPHR lane parents (`V3_DEFOR_ID`, `EYYPQDW_NORMV3`,
`EYYPQDW_NORM_V3_V1`) are still sorried there). -/

private theorem coe_cross3_p28 (a b : V3) :
    ((cross3 a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) :=
  coe_toLp _

private theorem dot_coe_p28 (a b : V3) :
    (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) = a ⬝ᵥ b := by
  rw [← dot_toLp, WithLp.toLp_ofLp]

private theorem cross3_lagrange_p28 (a b : V3) :
    cross3 a (cross3 a b) = (a ⬝ᵥ b) • a - (a ⬝ᵥ a) • b := by
  rw [cross3, coe_cross3_p28,
    cross_cross_eq_smul_sub_smul' (a : Fin 3 → ℝ) (a : Fin 3 → ℝ) (b : Fin 3 → ℝ),
    WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_smul, dot_coe_p28, dot_coe_p28,
    WithLp.toLp_ofLp, WithLp.toLp_ofLp]

private theorem upsX_pos_p28 (v1 v2 : V3) (x1 x2 x6 : ℝ)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6) :
    0 < upsX x1 x2 x6 := by
  have hcross : cross3 v1 v2 ≠ 0 := by
    intro hzero
    refine hnc ?_
    by_cases hv1 : v1 = 0
    · subst hv1; simpa using collinear_pair ℝ (0:V3) v2
    have hsq : ‖cross3 v1 v2‖ ^ 2 =
        (v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) - (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) := by
      rw [show ‖cross3 v1 v2‖ ^ 2 = inner ℝ (cross3 v1 v2) (cross3 v1 v2) from
        (real_inner_self_eq_norm_sq _).symm, inner_eq_dot, coe_cross3_p28,
        cross_dot_cross]
    have hzero' : (v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) - (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) = 0 := by
      rw [← hsq, hzero]; simp
    have hD : (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) = (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖) := by
      have h11 : v1 ⬝ᵥ v1 = ‖v1‖ ^ 2 := (norm_sq_eq_dot v1).symm
      have h22 : v2 ⬝ᵥ v2 = ‖v2‖ ^ 2 := (norm_sq_eq_dot v2).symm
      have hcomm : (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) = (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) := by
        rw [dotProduct_comm (v2 : Fin 3 → ℝ) (v1 : Fin 3 → ℝ)]
      have hA : (v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) = (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) := by
        linarith [hzero']
      calc (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) = (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) := hcomm.symm
        _ = (v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) := hA.symm
        _ = (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖) := by rw [h11, h22]; ring
    have habs : |v1 ⬝ᵥ v2| = ‖v1‖ * ‖v2‖ :=
      (mul_self_inj_of_nonneg (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
        (by rw [abs_mul_abs_self]; exact hD)
    have hinner : ‖inner ℝ v1 v2‖ = ‖v1‖ * ‖v2‖ := by
      rw [inner_eq_dot, Real.norm_eq_abs]; exact habs
    rcases ((norm_inner_eq_norm_tfae ℝ v1 v2).out 1 3).mp hinner with h0 | ⟨c, hc⟩
    · exact absurd h0 hv1
    · exact collinear3_iff_smul (v := (0:V3)) (w := v1) (w1 := v2) hv1 |>.mpr
        ⟨c, by simpa using hc⟩
  have hsq : ‖cross3 v1 v2‖ ^ 2 =
      (v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) - (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) := by
    rw [show ‖cross3 v1 v2‖ ^ 2 = inner ℝ (cross3 v1 v2) (cross3 v1 v2) from
      (real_inner_self_eq_norm_sq _).symm, inner_eq_dot, coe_cross3_p28,
      cross_dot_cross]
  have h6 : ‖v1 - v2‖ ^ 2 = ‖v1‖ ^ 2 - 2 * (v1 ⬝ᵥ v2) + ‖v2‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_eq_dot]
  have hd6 : x6 = x1 + x2 - 2 * (v1 ⬝ᵥ v2) := by
    rw [← hx6, h6, hx1, hx2]; ring
  have hups : upsX x1 x2 x6 =
      4 * ((v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) - (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1)) := by
    rw [hd6]
    have h11 : v1 ⬝ᵥ v1 = x1 := (norm_sq_eq_dot v1).symm.trans hx1
    have h22 : v2 ⬝ᵥ v2 = x2 := (norm_sq_eq_dot v2).symm.trans hx2
    unfold upsX
    rw [h11, h22, dotProduct_comm (v2 : Fin 3 → ℝ) (v1 : Fin 3 → ℝ)]
    ring
  have hpos : 0 < (v1 ⬝ᵥ v1) * (v2 ⬝ᵥ v2) - (v1 ⬝ᵥ v2) * (v2 ⬝ᵥ v1) := by
    have h3 : 0 < ‖cross3 v1 v2‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcross) 2
    rw [hsq] at h3
    exact h3
  rw [hups]; linarith

/- Pi-level dot algebra (canonical form: coercions pushed to the variables). -/
private theorem pdot_neg_left_p28 (x y : Fin 3 → ℝ) : (-x) ⬝ᵥ y = -(x ⬝ᵥ y) :=
  neg_dotProduct x y

private theorem pdot_smul_left_p28 (t : ℝ) (x y : Fin 3 → ℝ) :
    (t • x) ⬝ᵥ y = t * (x ⬝ᵥ y) := by
  rw [smul_dotProduct t x y, smul_eq_mul]

private theorem pdot_smul_right_p28 (s : ℝ) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ (s • y) = s * (x ⬝ᵥ y) := by
  rw [dotProduct_smul s x y, smul_eq_mul]

private theorem pdot_smul_smul_p28 (r s : ℝ) (x y : Fin 3 → ℝ) :
    (r • x) ⬝ᵥ (s • y) = r * s * (x ⬝ᵥ y) := by
  rw [dotProduct_smul s (r • x) y, smul_dotProduct r x y, smul_smul, mul_comm s r,
    smul_eq_mul]

private theorem pdot_add_left_p28 (x y z : Fin 3 → ℝ) :
    (x + y) ⬝ᵥ z = x ⬝ᵥ z + y ⬝ᵥ z :=
  add_dotProduct x y z

private theorem pdot_comm_p28 (x y : Fin 3 → ℝ) : x ⬝ᵥ y = y ⬝ᵥ x :=
  dotProduct_comm x y

private theorem pdot_sub_right_p28 (x y z : Fin 3 → ℝ) :
    x ⬝ᵥ (y - z) = x ⬝ᵥ y - x ⬝ᵥ z :=
  dotProduct_sub x y z

private theorem dot_sub_self_p28 (x y : V3) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (x ⬝ᵥ y) + ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, ← inner_eq_dot]

private theorem norm_smul_sq_p28 (t : ℝ) (x : V3) : ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, (sq_abs t).symm]

/-- affineSpan triple characterisation (local copy of the LA34 kit lemma;
`_p34`'s is private). -/
private theorem w5cD_mem_affSpan3_iff_p28 {x v u z : V3} :
    z ∈ (affineSpan ℝ ({x, v, u} : Set V3) : Set V3) ↔
      z - x ∈ Submodule.span ℝ ({v - x, u - x} : Set V3) := by
  have hx : x ∈ (affineSpan ℝ ({x, v, u} : Set V3) : Set V3) :=
    mem_affineSpan _ (Set.mem_insert _ _)
  have hv : v ∈ ({x, v, u} : Set V3) := by simp
  have hdir : (affineSpan ℝ ({x, v, u} : Set V3)).direction =
      Submodule.span ℝ ({v - x, u - x} : Set V3) := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_left (k := ℝ) hv]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro d ⟨w, hw, he⟩
      subst he
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_zero, WithLp.ofLp_smul,
    WithLp.ofLp_toLp, WithLp.toLp_add, WithLp.toLp_sub, WithLp.toLp_neg, WithLp.toLp_zero,
    WithLp.toLp_smul, WithLp.toLp_ofLp, sub_zero, add_zero, zero_add, inner_eq_dot, norm_sq_eq_dot] at *
      rcases Set.mem_insert_iff.mp hw with he1 | hw'
      · rw [he1, vsub_eq_sub]
        exact Submodule.subset_span (by simp)
      · rcases Set.mem_insert_iff.mp hw' with he2 | hw''
        · rw [he2, vsub_self]
          exact Submodule.zero_mem _
        · rcases Set.mem_singleton_iff.mp hw'' with he3
          rw [he3, vsub_eq_sub, show (v : V3) - u = (v - x) - (u - x) from by module]
          exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      intro d hd
      rcases Set.mem_insert_iff.mp hd with he | hd'
      · rw [he]
        exact Submodule.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hd'
        rw [hd']
        rw [show (u : V3) - x = (v - x) - (v - u) from by module]
        exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
  constructor
  · intro hz
    have hd : z - x ∈ (affineSpan ℝ ({x, v, u} : Set V3)).direction :=
      AffineSubspace.vsub_mem_direction hz hx
    rwa [hdir] at hd
  · intro hspan
    have hd : z - x ∈ (affineSpan ℝ ({x, v, u} : Set V3)).direction := by
      rw [hdir]; exact hspan
    have hm := (AffineSubspace.vadd_mem_iff_mem_direction (v := z - x) hx).mpr hd
    simpa using hm

/-- The Cayley datum of the re-centred pair `(-v1, v2 - v1)`. -/
private theorem deforDatum_p28 (v1 v2 : V3) (x1 x2 x5 : ℝ)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    (-v1) ⬝ᵥ (v2 - v1) = (x1 - x2 + x5) / 2 ∧
      upsX x1 x5 x2 = 4 * x1 * x5 - (x1 - x2 + x5) ^ 2 := by
  have h11 : v1 ⬝ᵥ v1 = x1 := (norm_sq_eq_dot v1).symm.trans hx1
  have h22 : v2 ⬝ᵥ v2 = x2 := (norm_sq_eq_dot v2).symm.trans hx2
  have e : x5 = x1 - 2 * (v1 ⬝ᵥ v2) + x2 := by
    have h6' : ‖v1 - v2‖ ^ 2 = x5 := by rw [← hx5, norm_sub_rev v2 v1]
    have h6 : ‖v1 - v2‖ ^ 2 = x1 - 2 * (v1 ⬝ᵥ v2) + x2 := by
      rw [dot_sub_self_p28, hx1, hx2]
    rw [h6'] at h6
    exact h6
  have hd : v1 ⬝ᵥ v2 = (x1 + x2 - x5) / 2 := by linarith
  constructor
  · simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, pdot_neg_left_p28, pdot_sub_right_p28,
      hd, h11]
    ring
  · unfold upsX; ring

/-- Master evaluation of the re-centred deformation `v3_defor_v1 (-1) (-v1)
(v2 - v1) x1 x5 x2 x2 X3` (shim for the sorried IMJXPHR-lane norm designs
`EYYPQDW_NORMV3`/`EYYPQDW_NORM_V3_V1`, NUXCOEA.hl lane): the moving vertex
satisfies `‖deform‖² = X3` (distance to the origin slot) and
`‖deform + v1‖² = x2` (stays on the `‖v2‖`-sphere). -/
private theorem deforEval_p28 (v1 v2 : V3) (x1 x2 x5 X3 : ℝ)
    (h1 : 0 < x1) (hup : 0 < upsX x1 x5 x2) (hup3 : 0 ≤ upsX x1 X3 x2)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 X3‖ ^ 2 = X3 ∧
      v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 X3 ⬝ᵥ (-v1)
        = (x1 + X3 - x2) / 2 ∧
      ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 X3 + v1‖ ^ 2 = x2 := by
  obtain ⟨huw₀, hups⟩ := deforDatum_p28 v1 v2 x1 x2 x5 hx1 hx2 hx5
  set u : V3 := -v1 with hu
  set w : V3 := v2 - v1 with hw
  have hu1 : ‖u‖ ^ 2 = x1 := by rw [hu, norm_neg]; exact hx1
  have h5w : ‖w‖ ^ 2 = x5 := by rw [hw]; exact hx5
  have huu : u ⬝ᵥ u = x1 := (norm_sq_eq_dot u).symm.trans hu1
  have huw : u ⬝ᵥ w = (x1 - x2 + x5) / 2 := by rw [hu, hw]; exact huw₀
  have hc : cross3 u (cross3 u w) = (u ⬝ᵥ w) • u - (u ⬝ᵥ u) • w :=
    cross3_lagrange_p28 u w
  rw [huw, huu] at hc
  have huc : u ⬝ᵥ (cross3 u (cross3 u w)) = 0 := by
    rw [hc, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, pdot_sub_right_p28,
      pdot_smul_right_p28, pdot_smul_right_p28, huw, huu]
    ring
  have hcn2 : ‖cross3 u (cross3 u w)‖ ^ 2 = x1 * upsX x1 x5 x2 / 4 := by
    rw [hc, dot_sub_self_p28, WithLp.ofLp_smul, WithLp.ofLp_smul,
      pdot_smul_smul_p28, norm_smul_sq_p28, norm_smul_sq_p28,
      huw, hu1, h5w, hups]
    field_simp
    ring
  have hdeform : v3DeforV1_p17 (-1) u w x1 x5 x2 x2 X3
      = ((x1 + X3 - x2) / (2 * x1)) • u
        + ((-1 / x1) * Real.sqrt (upsX x1 X3 x2 / upsX x1 x5 x2)) •
          cross3 u (cross3 u w) := by
    simp only [v3DeforV1_p17]
  have hsqrt : Real.sqrt (upsX x1 X3 x2 / upsX x1 x5 x2) ^ 2
      = upsX x1 X3 x2 / upsX x1 x5 x2 :=
    Real.sq_sqrt (by positivity)
  have hdot : v3DeforV1_p17 (-1) u w x1 x5 x2 x2 X3 ⬝ᵥ u
      = (x1 + X3 - x2) / 2 := by
    rw [hdeform, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      pdot_add_left_p28, pdot_smul_left_p28, pdot_smul_left_p28,
      pdot_comm_p28 (cross3 u (cross3 u w)) u, huc, huu]
    field_simp
    ring
  have hB2 : ((-1 / x1) * Real.sqrt (upsX x1 X3 x2 / upsX x1 x5 x2)) ^ 2
      = upsX x1 X3 x2 / (upsX x1 x5 x2 * x1 ^ 2) := by
    rw [mul_pow, hsqrt]
    field_simp
  have hnorm : ‖v3DeforV1_p17 (-1) u w x1 x5 x2 x2 X3‖ ^ 2 = X3 := by
    rw [hdeform, norm_add_sq_real, inner_eq_dot, WithLp.ofLp_smul,
      WithLp.ofLp_smul, pdot_smul_smul_p28, huc,
      norm_smul_sq_p28, norm_smul_sq_p28, hB2, hu1, hcn2]
    rw [show upsX x1 X3 x2 = 4 * x1 * X3 - (x1 + X3 - x2) ^ 2 by unfold upsX; ring]
    field_simp
    ring
  refine ⟨hnorm, hdot, ?_⟩
  have e : v3DeforV1_p17 (-1) u w x1 x5 x2 x2 X3 + v1
      = v3DeforV1_p17 (-1) u w x1 x5 x2 x2 X3 - u := by
    rw [hu]
    abel
  rw [e, dot_sub_self_p28, hnorm, hdot, hu1]
  linarith

/-- The identity point of the re-centred deformation (shim for the sorried
IMJXPHR-lane `V3_DEFOR_ID`): at `X3 = x5` the moving vertex is exactly `v2`. -/
private theorem deforId_p28 (v1 v2 : V3) (x1 x2 x5 : ℝ)
    (h1 : 0 < x1) (hup : 0 < upsX x1 x5 x2)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 x5 + v1 = v2 := by
  obtain ⟨huw₀, -⟩ := deforDatum_p28 v1 v2 x1 x2 x5 hx1 hx2 hx5
  set u : V3 := -v1 with hu
  set w : V3 := v2 - v1 with hw
  have huu : u ⬝ᵥ u = x1 := (norm_sq_eq_dot u).symm.trans
    (by rw [hu, norm_neg]; exact hx1)
  have huw : u ⬝ᵥ w = (x1 - x2 + x5) / 2 := by rw [hu, hw]; exact huw₀
  have hr : upsX x1 x5 x2 / upsX x1 x5 x2 = 1 := div_self (ne_of_gt hup)
  have hsq1 : Real.sqrt (upsX x1 x5 x2 / upsX x1 x5 x2) = 1 := by
    rw [hr]; exact Real.sqrt_one
  have hv2 : v2 = w + v1 := by rw [hw, sub_add_cancel]
  have hdeform : v3DeforV1_p17 (-1) u w x1 x5 x2 x2 x5 + v1
      = ((x1 + x5 - x2) / (2 * x1)) • u
        + ((-1 / x1) * 1) • ((u ⬝ᵥ w) • u - (u ⬝ᵥ u) • w) + v1 := by
    simp only [v3DeforV1_p17, hsq1, cross3_lagrange_p28]
  have hcoef : (x1 + x5 - x2) / (2 * x1) + (-1 / x1) * ((x1 - x2 + x5) / 2) = 0 := by
    field_simp
    ring
  have hwcoef : -1 / x1 * x1 = -1 := by field_simp
  have hcz : ∀ y : ℝ, (x1 + x5 - x2) / (2 * x1) * y
      + (-1 / x1) * ((x1 - x2 + x5) / 2) * y = 0 := by
    intro y
    rw [← add_mul, hcoef, zero_mul]
  rw [hv2]
  refine PiLp.ext fun i => ?_
  simp only [v3DeforV1_p17, hsq1, cross3_lagrange_p28, huw, huu, WithLp.ofLp_smul,
    WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (norm := ring) hcz (u.ofLp i) - hwcoef * (w.ofLp i) - w.ofLp i

/-- `ups_x` stays positive along the re-centred segment `X3 = x5 - t`. -/
private theorem upsX_pos_seg_p28 (v1 v2 : V3) (x1 x2 x5 : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε → 0 < upsX x1 (x5 - t) x2 := by
  have hnc' : ¬ Collinear ℝ ({0, -v1, v2 - v1} : Set V3) := fun hc =>
    hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc)
  have hpos : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2 hnc' (by rw [norm_neg]; exact hx1) hx5
    (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hc : ContinuousAt (fun q : ℝ => upsX x1 q x2) x5 :=
    LIFT_UPS_CONTINUOUS_p17 (-v1) (v2 - v1) x1 x5 x2 hnc'
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (Ioi_mem_nhds hpos))
  refine ⟨δ, hδ, fun t ht => hd (x5 - t) ?_⟩
  rw [Metric.mem_ball, show dist (x5 - t) x5 = |t| by
    rw [Real.dist_eq, abs_sub_comm, sub_sub_cancel], abs_lt]
  exact ht

/-- Continuity at `t = 0` of the re-centred moving vertex, distance form. -/
private theorem deformDistCont_p28 (w : V3) (v1 v2 : V3) (x1 x2 x5 : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    ContinuousAt (fun t : ℝ =>
      dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w) 0 := by
  have hnc' : ¬ Collinear ℝ ({0, -v1, v2 - v1} : Set V3) := fun hc =>
    hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc)
  have hpos : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2 hnc' (by rw [norm_neg]; exact hx1) hx5
    (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hc := EYYPQDW_CONTINUOUS_LIFT_DIST_ADD_p28 (-v1) (v2 - v1) v1 w x1 x5 (x5 - 0) 1
    x2 x2 (-1) h1 h5 (by rwa [sub_zero]) one_pos h2 h2 hnc'
    (by rw [norm_neg]; exact hx1) hx5
    (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
    (by simp) (by rwa [sub_zero])
  exact hc.comp (show ContinuousAt (fun t : ℝ => x5 - t) 0 from by fun_prop)

/-- Shared non-degeneracy block of the re-centred family: the moving vertex
stays off every other realisation point for small `t` (shim: the collinearity
block sits on the sorried IMJXPHR-lane `HYPER_MM_COLLINEAR(_TWO_CASES)`
parents; the residue argument is the `W_IN_BB_FUN_EQ` quasi-injectivity). -/
private theorem notInV_aux_p28 (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
    (x1 x2 x5 a : ℝ)
    (hk3 : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hl : w l = v2) (hlk : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (i : ℕ) (hi : ¬(i % k = l % k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_TWO_CASES_p34 s k l w v1 v2 x1 x2 x5
    hkk hs hm hk3 hl hlk hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hne : w i ≠ v2 := fun con =>
    hi (by
      have h := W_IN_BB_FUN_EQ_p28 s w i l hs hbb (by rw [con, hl])
      rwa [hkk] at h)
  have hc := deformDistCont_p28 (w i) v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (Ioi_mem_nhds (show
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) (w i) from by
      rw [sub_zero, deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5]
      exact dist_pos.mpr (Ne.symm hne))))
  refine ⟨δ, hδ, fun t ht => hd t ?_⟩
  rw [Metric.mem_ball, show dist t 0 = |t| by rw [Real.dist_eq, sub_zero], abs_lt]
  exact ht

/-- `TWO_CASES` companion of `notInV_aux_p28` (fixed neighbour `w (l + 1)`). -/
private theorem notInVAuxTC_p28 (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
    (x1 x2 x5 a : ℝ)
    (hk3 : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (i : ℕ) (hi : ¬(i % k = l % k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hkk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hne : w i ≠ v2 := fun con =>
    hi (by
      have h := W_IN_BB_FUN_EQ_p28 s w i l hs hbb (by rw [con, hl])
      rwa [hkk] at h)
  have hc := deformDistCont_p28 (w i) v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (Ioi_mem_nhds (show
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) (w i) from by
      rw [sub_zero, deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5]
      exact dist_pos.mpr (Ne.symm hne))))
  refine ⟨δ, hδ, fun t ht => hd t ?_⟩
  rw [Metric.mem_ball, show dist t 0 = |t| by rw [Real.dist_eq, sub_zero], abs_lt]
  exact ht

/-- `k > 1` forbids consecutive equal residues. -/
private theorem succModNe_p28 {k i : ℕ} (hk : 1 < k) : (i + 1) % k ≠ i % k := by
  have hpos : 0 < k := lt_trans zero_lt_one hk
  have him : i % k < k := Nat.mod_lt _ hpos
  have h15 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  intro h
  rw [Nat.add_mod i 1 k, h15] at h
  rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have h4 : i % k + 1 - k < k := by omega
    have h2 : i % k + 1 = (i % k + 1 - k) + k := by omega
    rw [h2, Nat.add_mod_right] at h
    rw [Nat.mod_eq_of_lt h4] at h
    omega

/-! ## Section 2: the MK deformation family (companion `w (l + k - 1)`) -/

/-- HOL `DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS` (NUXCOEA.hl:336). -/
theorem DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28 (v1 v2 : V3) (x1 x2 x5 a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5) (hnorm : ‖v2‖ = 2)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (v2 - v1) t + v1 ∈ ballAnnulus := by
  rw [ha]
  obtain ⟨ε1, hε1, hseg⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  refine ⟨ε1, hε1, fun t ht => ?_⟩
  have heq : v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (v2 - v1) t + v1
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [v3DeforV4_p28, if_pos rfl]
  rw [heq]
  have hup3 : 0 ≤ upsX x1 (x5 - t) x2 := by
    have h := hseg t ht; linarith
  have hsq : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1‖ ^ 2 = x2 :=
    (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup hup3 hx1 hx2 hx5).2.2
  have hn2 : x2 = 4 := by
    have h2sq : ‖v2‖ ^ 2 = x2 := hx2
    rw [hnorm] at h2sq
    linarith
  have h2le : (2:ℝ) ≤ 2 * h0 := by norm_num [h0]
  have hval : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1‖ = 2 := by
    have hpos : 0 ≤ ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1‖ :=
      norm_nonneg _
    have heq2 : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1‖ ^ 2 = 2 ^ 2 := by
      rw [hsq, hn2]
      norm_num
    exact (sq_eq_sq₀ hpos (by norm_num)).mp heq2
  rw [show ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 from rfl,
    Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero, Metric.mem_ball,
    dist_eq_norm, sub_zero]
  constructor
  · rw [hval]
    exact h2le
  · rw [hval]
    exact not_lt.mpr le_rfl

/-- HOL `EXISTS_SMALL_LE_CONST_ADD` (NUXCOEA.hl:387). -/
theorem EXISTS_SMALL_LE_CONST_ADD_p28 (v1 v2 w : V3) (x1 x2 x5 c a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hlt : c < dist v2 w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      c < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w := by
  rw [ha]
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have h0 : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 x5 + v1 = v2 :=
    deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
  have hc := deformDistCont_p28 w v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  have hlt : c < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) w := by
    rw [show x5 - 0 = x5 from by rw [sub_zero]]
    rw [h0]
    exact hlt
  have hmem : (Set.Ioi c) ∈ nhds
      (dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) w) :=
    Ioi_mem_nhds hlt
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually hmem)
  refine ⟨δ, hδ, fun t ht => hd t ?_⟩
  rw [Metric.mem_ball, show dist t 0 = |t| by rw [Real.dist_eq, sub_zero], abs_lt]
  exact ht

/-- HOL `DEFORMATION_DIST_LE_MK_A` (NUXCOEA.hl:413). -/
theorem DEFORMATION_DIST_LE_MK_A_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k) (hk3 : 3 < k)
    (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) → s.a l i < dist v2 (w i)) :
    ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        s.a l i < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  intro i hcond
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_TWO_CASES_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  exact EXISTS_SMALL_LE_CONST_ADD_p28 v1 v2 (w i) x1 x2 x5 (s.a l i) (-1) h1 h2 h5 hnc
    hx1 hx2 hx5 rfl (hi i hcond)

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK` (NUXCOEA.hl:440). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
    (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) → s.a l i < dist v2 (w i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧
        ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) →
        s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set S : Finset ℕ := Finset.range k with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧
      (¬(l % k = r % k) ∧ ¬((l + 1) % k = r % k) → ∀ t : ℝ, -e < t ∧ t < e →
        s.a l r < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r)) := by
    intro r hr
    by_cases hcond : ¬(l % k = r % k) ∧ ¬((l + 1) % k = r % k)
    · obtain ⟨e0, he0, hprop0⟩ := DEFORMATION_DIST_LE_MK_A_p28 s w k l v1 v2 x1 x2 x5 (-1)
        hs hm hk hk3 hl hl1 hx1 hx2 hx5 rfl hi r hcond
      exact ⟨e0, he0, fun _ => hprop0⟩
    · exact ⟨1, one_pos, fun hc => absurd hc hcond⟩
  choose e he hprop using hstep
  have hSne : S.Nonempty := ⟨0, by rw [hS]; exact Finset.mem_range.mpr (by omega)⟩
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨f r0, by rw [hf0]; exact he r0 hr0, fun t i ht => ?_⟩
  have hmem : i % k ∈ S := by
    rw [hS]; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hf1 : f (i % k) = e (i % k) hmem := by simp only [f, dif_pos hmem]
  have hle : e r0 hr0 ≤ e (i % k) hmem := by
    have h' := hmin (i % k) hmem
    rwa [hf0, hf1] at h'
  have ht1 : t < e (i % k) hmem := by
    calc t < f r0 := ht.2.1
      _ = e r0 hr0 := hf0
      _ ≤ e (i % k) hmem := hle
  have ht2 : -e (i % k) hmem < t := by
    have h2 : -e (i % k) hmem ≤ -e r0 hr0 := neg_le_neg hle
    have h3 : -e r0 hr0 < t := by rw [← hf0]; exact ht.1
    linarith
  have hcondr : ¬(l % k = (i % k) % k) ∧ ¬((l + 1) % k = (i % k) % k) := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_mod]; exact ht.2.2.1
    · rw [Nat.mod_mod]; exact ht.2.2.2
  have hp := hprop (i % k) hmem hcondr t ⟨ht2, ht1⟩
  have hwi : w (i % k) = w i := by
    apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
    rw [hk, Nat.mod_mod]
  have hai : s.a l (i % k) = s.a l i := by
    apply CHANGE_A_SCS_MODR_p28 s hs (i % k) i l
    rw [hk, Nat.mod_mod]
  rwa [hwi, hai] at hp

/-- HOL `EXISTS_SMALL_LT_CONST_ADD` (NUXCOEA.hl:569). -/
theorem EXISTS_SMALL_LT_CONST_ADD_p28 (v1 v2 w : V3) (x1 x2 x5 c a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hlt : dist v2 w < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w < c := by
  rw [ha]
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have h0 : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 x5 + v1 = v2 :=
    deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
  have hc := deformDistCont_p28 w v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  have hlt : dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) w < c := by
    rw [show x5 - 0 = x5 from by rw [sub_zero]]
    rw [h0]
    exact hlt
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (Iio_mem_nhds hlt))
  refine ⟨δ, hδ, fun t ht => hd t ?_⟩
  rw [Metric.mem_ball, show dist t 0 = |t| by rw [Real.dist_eq, sub_zero], abs_lt]
  exact ht

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_MK` (NUXCOEA.hl:595). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∀ i, scsDiag k l i → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  intro i hd
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_TWO_CASES_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hz2 : ‖v2‖ ≤ 2 * h0 := by
    have h := WL_IN_BALL_ANNULUS_p28 s w l hbb
    rw [hl] at h
    have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
    rw [h2, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h.1
  have hzi : ‖w i‖ ≤ 2 * h0 := by
    have h := WL_IN_BALL_ANNULUS_p28 s w i hbb
    have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
    rw [h2, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h.1
  have hle : dist v2 (w i) ≤ 4 * h0 := by
    have ht := dist_triangle v2 (0:V3) (w i)
    rw [dist_zero_right, dist_zero_left] at ht
    linarith
  exact EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 (w i) x1 x2 x5 (s.b l i) (-1) h1 h2 h5 hnc
    hx1 hx2 hx5 rfl (lt_of_le_of_lt hle (hdiag i hd))

/-- HOL `V3_DEFOR_IN_AFF_GT_V1_MK` (NUXCOEA.hl:655). -/
theorem V3_DEFOR_IN_AFF_GT_V1_MK_p28 (v1 v2 w : V3) (x1 x2 x5 a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hncw : ¬ Collinear ℝ ({0, v1, w} : Set V3))
    (haff : v2 ∈ affGt {0} {v1, w}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ∈ affGt {0} {v1, w} := by
  subst a
  have hncperm : ¬ Collinear ℝ ({0, v2, v1} : Set V3) := by
    intro hc
    apply hnc
    have hset : ({0, v2, v1} : Set V3) = ({0, v1, v2} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at hc
  obtain ⟨e', he', hsub⟩ := OPEN_RELA_AFF_GT_p34 v2 v1 w hncperm hncw haff
  obtain ⟨e'', he'', hdist⟩ :=
    EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 v2 x1 x2 x5 e' (-1) h1 h2 h5 hnc hx1 hx2 hx5
      rfl (by rw [dist_self]; exact he')
  refine ⟨min e' e'', lt_min he' he'', fun t ht => ?_⟩
  have ht1 : -e'' < t := by linarith [ht.1, min_le_right e' e'']
  have ht2 : t < e'' := lt_of_lt_of_le ht.2 (min_le_right e' e'')
  have hball : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ∈
      Metric.ball v2 e' :=
    Metric.mem_ball.mpr (hdist t ⟨ht1, ht2⟩)
  have hspan : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ∈
      Submodule.span ℝ ({v1, v2} : Set V3) := by
    have hv1mem : v1 ∈ Submodule.span ℝ ({v1, v2} : Set V3) :=
      Submodule.subset_span (by simp)
    have hv2mem : v2 ∈ Submodule.span ℝ ({v1, v2} : Set V3) :=
      Submodule.subset_span (by simp)
    have hdmem : v2 - v1 ∈ Submodule.span ℝ ({v1, v2} : Set V3) :=
      Submodule.sub_mem _ hv2mem hv1mem
    have hsqv : (-v1 : V3) ⬝ᵥ (-v1 : V3) = x1 := by
      have h := norm_sq_eq_dot (-v1)
      rw [norm_neg, hx1] at h
      exact h.symm
    have hlag : cross3 (-v1) (cross3 (-v1) (v2 - v1))
        = ((-v1) ⬝ᵥ (v2 - v1)) • (-v1) - x1 • (v2 - v1) := by
      rw [cross3_lagrange_p28, hsqv]
      simp only [WithLp.ofLp_sub]
    have hrw : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
        = (1 - ((x1 + (x5 - t) - x2) / (2 * x1)) -
              (((-1) / x1) * Real.sqrt (upsX x1 (x5 - t) x2 / upsX x1 x5 x2)) *
                ((-v1) ⬝ᵥ (v2 - v1))) • v1
          + (-((((-1) / x1) * Real.sqrt (upsX x1 (x5 - t) x2 / upsX x1 x5 x2))) * x1) •
              (v2 - v1) := by
      simp only [v3DeforV1_p17]
      rw [hlag]
      module
    rw [hrw]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1mem) (Submodule.smul_mem _ _ hdmem)
  have haffmem : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ∈
      (affineSpan ℝ ({0, v1, v2} : Set V3) : Set V3) := by
    rw [w5cD_mem_affSpan3_iff_p28 (x := (0:V3)) (v := v1) (u := v2), sub_zero]
    simpa only [sub_zero] using hspan
  exact hsub (Set.mem_inter hball haffmem)

/-- HOL `ANGLES_ADD_AFF_GE` (polar_fan.hl:74). -/
private theorem w5cD_angles_add_aff_ge_p28 {u v w x : V3} (hv : v ≠ u) (hw : w ≠ u) (hx : x ≠ u)
    (hmem : x ∈ affGt {u} {v, w}) :
    EuclideanGeometry.angle v u x + EuclideanGeometry.angle x u w
      = EuclideanGeometry.angle v u w := by
  by_cases hvw : v = w
  · -- degenerate: w = v, so x lies on the open ray u → v
    subst w
    have hmem1 : x ∈ affGt {u} {v} := by simpa using hmem
    obtain ⟨f, hfin, hxsum, hpos, hone⟩ := hmem1
    have hsum : ∑ z ∈ hfin.toFinset, f z = f u + f v := sum_insert_single_s hfin hv.symm
    have hsumv : ∑ z ∈ hfin.toFinset, f z • z = f u • u + f v • v :=
      sum_insert_single_v hfin hv.symm
    rw [hsum] at hone
    have hfv : 0 < f v := hpos v (by simp)
    have hxu : x - u = f v • (v - u) := by
      rw [hxsum, hsumv]
      have hfu : f u = 1 - f v := by linarith
      rw [hfu, sub_smul]
      module
    have h1 : EuclideanGeometry.angle v u x = EuclideanGeometry.angle v u v :=
      EuclideanGeometry.angle_smul_right_of_pos v hfv (by simpa [vsub_eq_sub] using hxu.symm)
    have h2 : EuclideanGeometry.angle x u v = EuclideanGeometry.angle v u v :=
      EuclideanGeometry.angle_smul_left_of_pos v hfv (by simpa [vsub_eq_sub] using hxu.symm)
    rw [h1, h2, EuclideanGeometry.angle_self_of_ne hv]
    ring
  · -- v ≠ w: extract x = u + f v • (v-u) + f w • (w-u) with positive coefficients
    obtain ⟨f, hfin, hxsum, hpos, hone⟩ := hmem
    have hsums : ∑ z ∈ hfin.toFinset, f z = f u + f v + f w :=
      sum_insert_pair_s hfin hv.symm hw.symm hvw
    have hsumv : ∑ z ∈ hfin.toFinset, f z • z = f u • u + f v • v + f w • w :=
      sum_insert_pair_v hfin hv.symm hw.symm hvw
    rw [hsums] at hone
    have hrv : 0 < f v := hpos v (by simp)
    have hsw : 0 < f w := hpos w (by simp)
    have hrs : 0 < f v + f w := add_pos hrv hsw
    have hrsne : f v + f w ≠ 0 := hrs.ne'
    have hxu : x - u = f v • (v - u) + f w • (w - u) := by
      rw [hxsum, hsumv]
      have hfu : f u = 1 - f v - f w := by linarith
      rw [hfu, sub_smul]
      module
    -- x' := u + (fv+fw)⁻¹ • (x-u) lies strictly inside the segment [v,w]
    let x' : V3 := u + (f v + f w)⁻¹ • (x - u)
    have hx'u : (f v + f w) • (x' - u) = x - u := by
      show (f v + f w) • (u + (f v + f w)⁻¹ • (x - u) - u) = x - u
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hrsne, one_smul]
    have hx'sub : x' - u =
        (f v / (f v + f w)) • (v - u) + (f w / (f v + f w)) • (w - u) := by
      show u + (f v + f w)⁻¹ • (x - u) - u = _
      rw [add_sub_cancel_left, hxu, smul_add, smul_smul, smul_smul, div_eq_inv_mul,
        div_eq_inv_mul]
    have hx'line : x' = AffineMap.lineMap v w (f w / (f v + f w)) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have hx' : x' = u + (x' - u) := by abel
      rw [hx', hx'sub]
      have hab : f v / (f v + f w) + f w / (f v + f w) = 1 := by
        rw [← add_div, div_self hrsne]
      have ha : f v / (f v + f w) = 1 - f w / (f v + f w) := by linarith
      rw [ha]
      module
    have hW : Wbtw ℝ v x' w := by
      rw [Wbtw, affineSegment, Set.mem_image]
      refine ⟨f w / (f v + f w), ⟨div_pos hsw hrs |>.le, ?_⟩, hx'line.symm⟩
      rw [div_le_one hrs]
      linarith
    have h1 : EuclideanGeometry.angle v u x = EuclideanGeometry.angle v u x' :=
      EuclideanGeometry.angle_smul_right_of_pos v hrs (by simpa [vsub_eq_sub] using hx'u)
    have h2 : EuclideanGeometry.angle x u w = EuclideanGeometry.angle x' u w :=
      EuclideanGeometry.angle_smul_left_of_pos w hrs (by simpa [vsub_eq_sub] using hx'u)
    calc EuclideanGeometry.angle v u x + EuclideanGeometry.angle x u w
        = EuclideanGeometry.angle v u x' + EuclideanGeometry.angle x' u w := by rw [h1, h2]
      _ = EuclideanGeometry.angle v u w :=
        EuclideanGeometry.angle_add_of_ne_of_ne hv.symm hw.symm hW

/-- `cos` of a three-point angle at the origin (vector form of Mathlib's
`InnerProductGeometry.cos_angle`). -/

private theorem w5cD_cos_angle_zero_p28 (a b : V3) :
    Real.cos (EuclideanGeometry.angle a 0 b) = inner ℝ a b / (‖a‖ * ‖b‖) := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub, sub_zero]
  exact InnerProductGeometry.cos_angle a b

private theorem w5cD_dist_gt_small_p28 (v1 v2 w : V3) (x1 x2 x5 c : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (hc : c < dist v2 w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      c < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w := by
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc' => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc'))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hcont := deformDistCont_p28 w v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  have h0 : dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) w
      = dist v2 w := by
    rw [sub_zero, deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5]
  have hmem0 : dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - 0) + v1) w
      ∈ Set.Ioi c := by
    rw [h0]; exact hc
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually (Ioi_mem_nhds hmem0))
  refine ⟨δ, hδ, fun t ht => hd t ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2

/-- HOL `V3_DEFOR_INCREASING_IN_ANGLE` (NUXCOEA.hl:705). -/
theorem V3_DEFOR_INCREASING_IN_ANGLE_p28 (v1 v2 w : V3) (x1 x2 x5 a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hncw : ¬ Collinear ℝ ({0, v1, w} : Set V3))
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (haff : v2 ∈ affGt {0} {v1, w}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      dist v2 w < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w := by
  subst ha
  have hnc' : ¬ Collinear ℝ ({0, -v1, v2 - v1} : Set V3) := fun hc =>
    hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc)
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2 hnc'
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨εs, hεs, hseg⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  obtain ⟨εa, hεa, hmem⟩ := V3_DEFOR_IN_AFF_GT_V1_MK_p28 v1 v2 w x1 x2 x5 (-1)
    h1 h2 h5 hnc hx1 hx2 hx5 rfl hncw haff
  have hv1ne : v1 ≠ 0 := by
    intro h
    apply hnc
    have e : ({0, v1, v2} : Set V3) = ({0, v2} : Set V3) := by
      rw [h]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e]; exact collinear_pair ℝ (0 : V3) v2
  have hwne : w ≠ 0 := by
    intro h
    apply hncw
    have e : ({0, v1, w} : Set V3) = ({0, v1} : Set V3) := by
      rw [h]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e]; exact collinear_pair ℝ (0 : V3) v1
  have hv2ne : v2 ≠ 0 := by
    intro h
    apply hnc
    have e : ({0, v1, v2} : Set V3) = ({0, v1} : Set V3) := by
      rw [h]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e]; exact collinear_pair ℝ (0 : V3) v1
  have hnv1 : 0 < ‖v1‖ := norm_pos_iff.mpr hv1ne
  have hnv2 : 0 < ‖v2‖ := norm_pos_iff.mpr hv2ne
  refine ⟨min (min εs εa) (x5 / 2), lt_min (lt_min hεs hεa) (by linarith), ?_⟩
  intro t ht
  have hts : t < εs := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hta : t < εa := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have htx : t < x5 / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hup3 : 0 < upsX x1 (x5 - t) x2 := hseg t ⟨by linarith, hts⟩
  have hx5t : 0 < x5 - t := by linarith
  set v : V3 := v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) with hv
  have hdn : ‖v‖ ^ 2 = x5 - t :=
    EYYPQDW_NORMV3_p17 (-v1) (v2 - v1) v x1 x5 (x5 - t) x2 x2 x2 (-1)
      h1 h5 hx5t h2 h2 h2 hnc' (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
      (by norm_num) hup3 (by rw [hv]; simp only [v3DeforV1_p17])
  have hvn : ‖v + v1‖ ^ 2 = x2 := by
    have h := EYYPQDW_NORM_V3_V1_p17 (-v1) (v2 - v1) v x1 x5 (x5 - t) x2 x2 x2 (-1)
      h1 h5 hx5t h2 h2 h2 hnc' (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
      (by norm_num) hup3 (by rw [hv]; simp only [v3DeforV1_p17])
    simpa only [sub_neg_eq_add] using h
  have hnv : ‖v + v1‖ = ‖v2‖ := by
    have h2' : ‖v + v1‖ ^ 2 = ‖v2‖ ^ 2 := by rw [hvn, hx2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2'
  -- ### the scalar identities (EYYPQDW norms, re-read as `cos` numerators)
  have hinner12 : inner ℝ v1 v2 = (x1 + x2 - x5) / 2 := by
    have h := norm_sub_sq_real (x := v2) (y := v1)
    rw [hx5, hx2, hx1] at h
    rw [real_inner_comm v1 v2] at h
    linarith
  have hinner2 : inner ℝ v1 (v + v1) = (x1 + x2 - (x5 - t)) / 2 := by
    have h := norm_sub_sq_real (x := v + v1) (y := v1)
    have e : (v + v1) - v1 = v := by abel
    rw [e, hdn, hvn, hx1] at h
    rw [real_inner_comm v1 (v + v1)] at h
    linarith
  -- ### first angle comparison: `∠ v1 0 (v+v1) < ∠ v1 0 v2`
  have hcos1 : Real.cos (EuclideanGeometry.angle v1 0 v2)
      = (x1 + x2 - x5) / (2 * (‖v1‖ * ‖v2‖)) := by
    rw [w5cD_cos_angle_zero_p28, hinner12, div_div]
  have hcos2 : Real.cos (EuclideanGeometry.angle v1 0 (v + v1))
      = (x1 + x2 - (x5 - t)) / (2 * (‖v1‖ * ‖v2‖)) := by
    rw [w5cD_cos_angle_zero_p28, hinner2, hnv, div_div]
  have hD : 0 < 2 * (‖v1‖ * ‖v2‖) := mul_pos (by norm_num) (mul_pos hnv1 hnv2)
  have hcoslt : Real.cos (EuclideanGeometry.angle v1 0 v2) <
      Real.cos (EuclideanGeometry.angle v1 0 (v + v1)) := by
    rw [hcos1, hcos2]
    exact div_lt_div_of_pos_right (by linarith) hD
  have hangle1 : EuclideanGeometry.angle v1 0 (v + v1) < EuclideanGeometry.angle v1 0 v2 := by
    rcases lt_trichotomy (EuclideanGeometry.angle v1 0 (v + v1))
      (EuclideanGeometry.angle v1 0 v2) with h | h | h
    · exact h
    · rw [h] at hcoslt; exact absurd hcoslt (lt_irrefl _)
    · exfalso
      have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
        (x := EuclideanGeometry.angle v1 0 v2)
        (y := EuclideanGeometry.angle v1 0 (v + v1))
        (EuclideanGeometry.angle_nonneg v1 0 v2)
        (EuclideanGeometry.angle_le_pi v1 0 (v + v1)) h
      linarith
  -- ### `ANGLES_ADD_AFF_GE` on both interior points
  have hvne : v + v1 ≠ 0 := by
    intro h0
    have h : ‖v + v1‖ ^ 2 = 0 := by rw [h0]; simp
    rw [hvn] at h
    linarith
  have hmemv : v + v1 ∈ affGt {0} {v1, w} := hmem t ⟨by linarith, hta⟩
  have hsum1 := w5cD_angles_add_aff_ge_p28 (u := (0 : V3)) (v := v1) (w := w) (x := v2)
    hv1ne hwne hv2ne haff
  have hsum2 := w5cD_angles_add_aff_ge_p28 (u := (0 : V3)) (v := v1) (w := w) (x := v + v1)
    hv1ne hwne hvne hmemv
  have hangle2 : EuclideanGeometry.angle v2 0 w < EuclideanGeometry.angle (v + v1) 0 w := by
    linarith [hsum1, hsum2, hangle1]
  -- ### second angle comparison: `∠ (v+v1) 0 w < ∠ v2 0 w` → distances
  have hinner3 : inner ℝ v2 w = (x2 + ‖w‖ ^ 2 - dist v2 w ^ 2) / 2 := by
    have h := norm_sub_sq_real (x := v2) (y := w)
    rw [hx2] at h
    rw [show ‖v2 - w‖ = dist v2 w from (dist_eq_norm v2 w).symm] at h
    linarith
  have hinner4 : inner ℝ (v + v1) w = (x2 + ‖w‖ ^ 2 - dist (v + v1) w ^ 2) / 2 := by
    have h := norm_sub_sq_real (x := v + v1) (y := w)
    rw [hvn] at h
    rw [show ‖(v + v1) - w‖ = dist (v + v1) w from
      (dist_eq_norm (v + v1) w).symm] at h
    linarith
  have hcos3 : Real.cos (EuclideanGeometry.angle v2 0 w)
      = (x2 + ‖w‖ ^ 2 - dist v2 w ^ 2) / (2 * (‖v2‖ * ‖w‖)) := by
    rw [w5cD_cos_angle_zero_p28, hinner3, div_div]
  have hcos4 : Real.cos (EuclideanGeometry.angle (v + v1) 0 w)
      = (x2 + ‖w‖ ^ 2 - dist (v + v1) w ^ 2) / (2 * (‖v2‖ * ‖w‖)) := by
    rw [w5cD_cos_angle_zero_p28, hinner4, hnv, div_div]
  have hD2 : 0 < 2 * (‖v2‖ * ‖w‖) :=
    mul_pos (by norm_num) (mul_pos hnv2 (norm_pos_iff.mpr hwne))
  have hcoslt2 : Real.cos (EuclideanGeometry.angle (v + v1) 0 w) <
      Real.cos (EuclideanGeometry.angle v2 0 w) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi
      (EuclideanGeometry.angle_nonneg v2 0 w)
      (EuclideanGeometry.angle_le_pi (v + v1) 0 w) hangle2
  rw [hcos3, hcos4] at hcoslt2
  have hsq : (dist v2 w) ^ 2 < (dist (v + v1) w) ^ 2 := by
    have h := (div_lt_div_iff_of_pos_right hD2).mp hcoslt2
    linarith
  nlinarith [dist_nonneg (x := v2) (y := w), dist_nonneg (x := v + v1) (y := w)]

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1` (NUXCOEA.hl:814). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
    (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (l + 1) % k = j % k) (haj : s.a l j = dist v2 (w j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      s.a l j < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hper : w ((l + k - 1) + 1) = w l := by
    have e : (l + k - 1) + 1 = l + k := by omega
    rw [e, ← hk]
    exact hbb.2.1 l
  have hmm := HYPER_MM_COLLINEAR_p34 s k (l + k - 1) w v2 v1 x2 x1 x5 hk hs hm hk3
    hl1 (by rw [hper, hl]) hx2 hx1 hx5
  obtain ⟨h2, h1, h5, hnc0'⟩ := hmm
  have hnc0 : ¬ Collinear ℝ ({0, v1, v2} : Set V3) := by
    intro hc
    apply hnc0'
    have e : ({0, v1, v2} : Set V3) = ({0, v2, v1} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e] at hc
  have hik : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  have hwj : w (l + 1) = w j :=
    CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (l + 1) j hs hbb (by rw [hk]; exact hj)
  have hsetnc : ({0, v1, w j} : Set V3) = ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) := by
    have e1 : v1 = w (l + (s.k - 1)) := by rw [hik]; exact hl1.symm
    rw [e1, hwj]
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hsetaff : ({v1, w j} : Set V3) = ({w (l + 1), w (l + (s.k - 1))} : Set V3) := by
    have e1 : v1 = w (l + (s.k - 1)) := by rw [hik]; exact hl1.symm
    rw [e1, hwj]
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hncw : ¬ Collinear ℝ ({0, v1, w j} : Set V3) := by
    rw [hsetnc]; exact hnc
  have haffv2 : v2 ∈ affGt {0} {v1, w j} := by
    rw [hsetaff, ← hl]
    exact haff
  obtain ⟨ε, hε, hlt⟩ := V3_DEFOR_INCREASING_IN_ANGLE_p28 v1 v2 (w j) x1 x2 x5 (-1)
    h1 h2 h5 hncw hnc0 hx1 hx2 hx5 rfl haffv2
  exact ⟨ε, hε, fun t ht => by rw [haj]; exact hlt t ht⟩

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK` (NUXCOEA.hl:848). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
    (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (l + 1) % k = j % k) (haj : s.a l j = dist v2 (w j))
    (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) → s.a l i < dist v2 (w i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
      s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hper : w ((l + k - 1) + 1) = w l := by
    have e : (l + k - 1) + 1 = l + k := by omega
    rw [e, ← hk]
    exact hbb.2.1 l
  have hmm := HYPER_MM_COLLINEAR_p34 s k (l + k - 1) w v2 v1 x2 x1 x5 hk hs hm hk3
    hl1 (by rw [hper, hl]) hx2 hx1 hx5
  obtain ⟨h2, h1, h5, hnc0'⟩ := hmm
  have hnc0 : ¬ Collinear ℝ ({0, v1, v2} : Set V3) := by
    intro hc
    apply hnc0'
    have e : ({0, v1, v2} : Set V3) = ({0, v2, v1} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e] at hc
  -- the neighbour bound (`i ≡ l+1`) from the closed successor-index fold
  obtain ⟨e1, he1, hlt1⟩ := DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28 s w k l j v1 v2 x1 x2 x5
    (-1) hs hm hk hk3 hl hl1 hx1 hx2 hx5 rfl hnc haff hj haj
  -- finite radius family over the admissible residues `r < k`, `r ≠ l % k`
  set S : Finset ℕ := (Finset.range k).filter (fun r => r ≠ l % k) with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧ (∀ t : ℝ, 0 < t ∧ t < e →
      s.a l r < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r)) := by
    intro r hr
    have hrng : r < k := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrne : r ≠ l % k := (Finset.mem_filter.mp hr).2
    by_cases hcase : (l + 1) % k = r % k
    · refine ⟨e1, he1, fun t ht => ?_⟩
      have hmod : r % s.k = j % s.k := by
        rw [hk]
        exact hcase.symm.trans hj
      have hwr : w r = w j := CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w r j hs hbb hmod
      have har : s.a l r = s.a l j := CHANGE_A_SCS_MODR_p28 s hs r j l hmod
      rw [hwr, har]
      exact hlt1 t ht
    · have hne : ¬(l % k = r % k) := by
        rw [Nat.mod_eq_of_lt hrng]
        exact fun h => hrne h.symm
      have hlt : s.a l r < dist v2 (w r) := hi r ⟨hne, hcase⟩
      exact w5cD_dist_gt_small_p28 v1 v2 (w r) x1 x2 x5 (s.a l r)
        h1 h2 h5 hnc0 hx1 hx2 hx5 hlt
  choose e he hprop using hstep
  have hSne : S.Nonempty := by
    rcases eq_or_ne (l % k) 0 with h0 | h0
    · refine ⟨1, ?_⟩
      rw [hS]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [h0]; omega⟩
    · refine ⟨0, ?_⟩
      rw [hS]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), fun h => h0 h.symm⟩
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨f r0, by rw [hf0]; exact he r0 hr0, fun t i ht => ?_⟩
  have hmem : i % k ∈ S := by
    rw [hS]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), fun h => ht.2.2 h.symm⟩
  have hf1 : f (i % k) = e (i % k) hmem := by simp only [f, dif_pos hmem]
  have hle : e r0 hr0 ≤ e (i % k) hmem := by
    have h' := hmin (i % k) hmem
    rwa [hf0, hf1] at h'
  have ht' : t < e r0 hr0 := by
    have h2' := ht.2.1
    rwa [hf0] at h2'
  have hp := hprop (i % k) hmem t ⟨ht.1, lt_of_lt_of_le ht' hle⟩
  have hwi : w (i % k) = w i := by
    apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
    rw [hk, Nat.mod_mod]
  have hai : s.a l (i % k) = s.a l i := by
    apply CHANGE_A_SCS_MODR_p28 s hs (i % k) i l
    rw [hk, Nat.mod_mod]
  rw [hwi, hai] at hp
  exact hp

/-- HOL `EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE` (NUXCOEA.hl:890). -/
theorem EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28 (v1 v2 w : V3) (x1 x2 x5 a : ℝ)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hncw : ¬ Collinear ℝ ({0, v1, w} : Set V3))
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (haff : v2 ∈ affGt {0} {v1, w}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) v1 < dist v2 v1 := by
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨ε1, hε1, hseg⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnc hx1 hx2 hx5
  have h50 : (0:ℝ) < x5 / 2 := by linarith
  refine ⟨min ε1 (x5 / 2), by rw [min_def]; split <;> assumption, fun t ht => ?_⟩
  have hup3 : 0 ≤ upsX x1 (x5 - t) x2 := by
    have hn1 : -ε1 < t := by linarith [ht.1, hε1]
    have ht1 : t < ε1 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have h := hseg t ⟨hn1, ht1⟩
    linarith
  set deform := v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) with hdefor
  have hdn : ‖deform‖ ^ 2 = x5 - t :=
    (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup hup3 hx1 hx2 hx5).1
  have hd : dist (deform + v1) v1 = Real.sqrt (x5 - t) := by
    have h2 : (dist (deform + v1) v1) ^ 2 = (Real.sqrt (x5 - t)) ^ 2 := by
      rw [dist_eq_norm, show deform + v1 - v1 = deform from by abel, hdn,
        Real.sq_sqrt (by linarith [hdn, sq_nonneg (‖deform‖)] : (0:ℝ) ≤ x5 - t)]
    exact (sq_eq_sq₀ (a := dist (deform + v1) v1) (b := Real.sqrt (x5 - t))
      dist_nonneg (Real.sqrt_nonneg _)).mp h2
  have hd2 : dist v2 v1 = Real.sqrt x5 := by
    have h2 : (dist v2 v1) ^ 2 = (Real.sqrt x5) ^ 2 := by
      rw [dist_eq_norm, hx5, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x5)]
    exact (sq_eq_sq₀ (a := dist v2 v1) (b := Real.sqrt x5)
      dist_nonneg (Real.sqrt_nonneg _)).mp h2
  rw [hd, hd2]
  exact Real.sqrt_lt_sqrt (by linarith [hdn, sq_nonneg (‖deform‖)]) (by linarith)

/-- HOL `HYPER_MM_COLLINEAR_TWO_CASES` (predecessor-index variant of
`HYPER_MM_COLLINEAR_p34`): derived locally from the *proved* successor version
by the index shift `l ↦ l+k-1` and the periodicity `w (l+k) = w l`.  The LA34
twin `HYPER_MM_COLLINEAR_TWO_CASES_p34` is still `sorry`, so it cannot be used
where an exact-standard-three surface is required. -/
private theorem w5cD_hyperMM_collinear_TWO_CASES_p28 (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
    (v1 v2 : V3) (x1 x2 x5 : ℝ)
    (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hk : 3 < k)
    (hl : w l = v2) (hlk : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    0 < x1 ∧ 0 < x2 ∧ 0 < x5 ∧ ¬Collinear ℝ ({0, v1, v2} : Set V3) := by
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hmw
  have hper : w ((l + k - 1) + 1) = w l := by
    have e : (l + k - 1) + 1 = l + k := by omega
    rw [e, ← hkk]
    exact hbb.2.1 l
  have h := HYPER_MM_COLLINEAR_p34 s k (l + k - 1) w v2 v1 x2 x1 x5 hkk hs hmw hk
    hlk (by rw [hper, hl]) hx2 hx1 hx5
  obtain ⟨h2, h1, h5, hnc⟩ := h
  refine ⟨h1, h2, h5, ?_⟩
  intro hc
  apply hnc
  have e : ({0, v1, v2} : Set V3) = ({0, v2, v1} : Set V3) := by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [e] at hc

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB` (NUXCOEA.hl:927). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))}) :
    ∀ j : ℕ, l % k = (j + 1) % k → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j := by
  intro j hj
  rw [ha]
  obtain ⟨h1, h2, h5, hnc0⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hik : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  have hncw : ¬ Collinear ℝ ({0, v1, w (l + 1)} : Set V3) := by
    have hnc' : ¬ Collinear ℝ ({0, w (l + 1), v1} : Set V3) := by
      simpa only [hik, hl1] using hnc
    intro hc
    apply hnc'
    have e : ({0, v1, w (l + 1)} : Set V3) = ({0, w (l + 1), v1} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e] at hc
  have haff' : v2 ∈ affGt {0} {v1, w (l + 1)} := by
    have haff'' : v2 ∈ affGt {0} {w (l + 1), v1} := by
      simpa only [hik, hl1, hl] using haff
    have e : ({w (l + 1), v1} : Set V3) = ({v1, w (l + 1)} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e] at haff''
  obtain ⟨ε, hε, hlt⟩ := EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28 v1 v2 (w (l + 1))
    x1 x2 x5 (-1) h1 h2 h5 hncw hnc0 hx1 hx2 hx5 rfl haff'
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hmod : (l + k - 1) % s.k = j % s.k := by
    rw [hk]
    exact EQ_SUC_K_SUB3_p28 hj hk3
  have hwj : w (l + k - 1) = w j :=
    CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (l + k - 1) j hs hbb hmod
  have hbi : s.b l (l + k - 1) = s.b l j :=
    CHANGE_B_SCS_MODR_p28 s hs (l + k - 1) j l hmod
  have hb : dist v2 v1 ≤ s.b l j := by
    rw [← hl, ← hl1]
    calc dist (w l) (w (l + k - 1)) ≤ s.b l (l + k - 1) :=
          (hbb.2.2.1 l (l + k - 1)).2
      _ = s.b l j := hbi
  rw [← hwj, hl1]
  exact lt_of_lt_of_le (hlt t ht) hb

/-- HOL `DIST_V3_DEFOR_EDGE_SUC` (NUXCOEA.hl:981). -/
theorem DIST_V3_DEFOR_EDGE_SUC_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j := by
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_TWO_CASES_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  exact EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 (w j) x1 x2 x5 (s.b l j) (-1) h1 h2 h5 hnc
    hx1 hx2 hx5 rfl hlt

/-- Clean copy of HOL `DIST_V3_DEFOR_EDGE_SUC` (NUXCOEA.hl:981) built on the
local predecessor-index helper (`DIST_V3_DEFOR_EDGE_SUC_p28` at L1114 consumes
the still-`sorry` LA34 `HYPER_MM_COLLINEAR_TWO_CASES_p34`). -/
private theorem w5cD_DIST_V3_DEFOR_EDGE_SUC_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j := by
  obtain ⟨h1, h2, h5, hnc⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  exact EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 (w j) x1 x2 x5 (s.b l j) (-1) h1 h2 h5 hnc
    hx1 hx2 hx5 rfl hlt

/-- Clean copy of HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_MK` (NUXCOEA.hl:595) built
on the local predecessor-index helper (`DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28`
at L939 has the same proof shape but consumes the still-`sorry` LA34 twin). -/
private theorem w5cD_B_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∀ i, scsDiag k l i → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  intro i hd
  obtain ⟨h1, h2, h5, hnc⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hz2 : ‖v2‖ ≤ 2 * h0 := by
    have h := WL_IN_BALL_ANNULUS_p28 s w l hbb
    rw [hl] at h
    have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
    rw [h2, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h.1
  have hzi : ‖w i‖ ≤ 2 * h0 := by
    have h := WL_IN_BALL_ANNULUS_p28 s w i hbb
    have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
    rw [h2, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h.1
  have hle : dist v2 (w i) ≤ 4 * h0 := by
    have ht := dist_triangle v2 (0:V3) (w i)
    rw [dist_zero_right, dist_zero_left] at ht
    linarith
  exact EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 (w i) x1 x2 x5 (s.b l i) (-1) h1 h2 h5 hnc
    hx1 hx2 hx5 rfl (lt_of_le_of_lt hle (hdiag i hd))

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1` (NUXCOEA.hl:1004). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j)
    (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∀ i : ℕ, ¬(l % k = i % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  intro i hne
  rw [ha]
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  by_cases hsucc : (l + 1) % k = i % k
  · have hij : i % k = j % k := by
      rw [← hsucc]
      exact hj
    have hij' : i % s.k = j % s.k := by rw [hk]; exact hij
    have hwi : w i = w j := CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w i j hs hbb hij'
    have hbi : s.b l i = s.b l j := CHANGE_B_SCS_MODR_p28 s hs i j l hij'
    have hlt' : dist v2 (w i) < s.b l i := by rw [hwi, hbi]; exact hlt
    obtain ⟨ε, hε, h⟩ := w5cD_DIST_V3_DEFOR_EDGE_SUC_p28 s w k l i v1 v2 x1 x2 x5 (-1)
      hk hk3 hs hm hl hl1 hx1 hx2 hx5 rfl hsucc hlt'
    exact ⟨ε, hε, fun t ht => h t ⟨by linarith [ht.1], ht.2⟩⟩
  · by_cases hpred : l % k = (i + 1) % k
    · exact DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28 s w k l v1 v2 x1 x2 x5 (-1)
        hk3 hs hm hk hl hl1 hx1 hx2 hx5 rfl hnc haff i hpred
    · have hd : scsDiag k l i := ⟨hne, hsucc, hpred⟩
      obtain ⟨ε, hε, h⟩ := w5cD_B_MK_p28 s w k l v1 v2 x1 x2 x5 (-1)
        hk hk3 hs hm hl hl1 hx1 hx2 hx5 rfl hdiag i hd
      exact ⟨ε, hε, fun t ht => h t ⟨by linarith [ht.1], ht.2⟩⟩

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK` (NUXCOEA.hl:1066). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j)
    (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set S : Finset ℕ := Finset.range k with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧
      (¬(l % k = r % k) → ∀ t : ℝ, 0 < t ∧ t < e →
        dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r) < s.b l r) := by
    intro r hr
    by_cases hne : ¬(l % k = r % k)
    · obtain ⟨e0, he0, hprop0⟩ := DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28 s w k l j
        v1 v2 x1 x2 x5 a hk3 hs hm hk hl hl1 hx1 hx2 hx5 ha hnc haff hj hlt hdiag r hne
      exact ⟨e0, he0, fun _ => hprop0⟩
    · exact ⟨1, one_pos, fun hc => absurd hc hne⟩
  choose e he hprop using hstep
  have hSne : S.Nonempty := ⟨0, by rw [hS]; exact Finset.mem_range.mpr (by omega)⟩
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨f r0, by rw [hf0]; exact he r0 hr0, fun t i ht => ?_⟩
  have hmem : i % k ∈ S := by
    rw [hS]; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hf1 : f (i % k) = e (i % k) hmem := by simp only [f, dif_pos hmem]
  have hle : e r0 hr0 ≤ e (i % k) hmem := by
    have h' := hmin (i % k) hmem
    rwa [hf0, hf1] at h'
  have ht1 : t < e (i % k) hmem := by
    calc t < f r0 := ht.2.1
      _ = e r0 hr0 := hf0
      _ ≤ e (i % k) hmem := hle
  have hcondr : ¬(l % k = (i % k) % k) := by
    rw [Nat.mod_mod]; exact ht.2.2
  have hp := hprop (i % k) hmem hcondr t ⟨ht.1, ht1⟩
  have hwi : w (i % k) = w i := by
    apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
    rw [hk, Nat.mod_mod]
  have hbi : s.b l (i % k) = s.b l i := by
    apply CHANGE_B_SCS_MODR_p28 s hs (i % k) i l
    rw [hk, Nat.mod_mod]
  rwa [hwi, hbi] at hp

/-- HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_MK` (NUXCOEA.hl:1189). -/
theorem DEFORMATION_V3_DEFOR_NOT_IN_V_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) :
    ∀ i : ℕ, ¬(i % k = l % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  intro i hi
  exact notInV_aux_p28 s k l w v1 v2 x1 x2 x5 a hk3 hk hs hm hl hl1 hx1 hx2 hx5 ha i hi

/-- HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK` (NUXCOEA.hl:1229). -/
theorem DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  have hk0 : 0 < k := by omega
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set T : Finset ℕ := (Finset.range k).filter (fun j => ¬(j % k = l % k)) with hT
  have hmem : ∀ i : ℕ, ¬(i % k = l % k) → i % k ∈ T := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk0),
      by rw [Nat.mod_mod i k]; exact hi⟩
  have hper : ∀ i : ℕ, w (i + k) = w i := fun i => by rw [← hk]; exact hbb.2.1 i
  have hmono' : ∀ (j : ℕ) (e : ℝ), (∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) →
      ∀ e' : ℝ, 0 < e' → e' ≤ e →
      (∀ t : ℝ, -e' < t ∧ t < e' →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) := by
    rintro j e hall e' he' hle t ht
    exact hall t ⟨lt_of_le_of_lt (neg_le_neg hle) ht.1, ht.2.trans_le hle⟩
  have hnon : T.Nonempty :=
    ⟨(l + 1) % k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (l + 1) (by omega)),
      fun hc => succModNe_p28 (k := k) (by omega)
        (by rw [Nat.mod_mod] at hc; exact hc)⟩⟩
  have hpar : ∀ j ∈ T, ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) :=
    fun j hj => notInV_aux_p28 s k l w v1 v2 x1 x2 x5 a hk3 hk hs hm hl hl1 hx1 hx2 hx5 ha j
      (Finset.mem_filter.mp hj).2
  obtain ⟨e0, he0, hall⟩ :=
    minWitness_p34 (R := fun j e => ∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j))
      (T := T) hmono' hnon hpar
  refine ⟨e0, he0, fun t i ht => ?_⟩
  rw [← modPeriodic_p28 (f := w) hk0 hper (Nat.mod_mod i k)]
  exact hall (i % k) (hmem i ht.2.2) t ⟨ht.1, ht.2.1⟩

/-- HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK` (NUXCOEA.hl:1325). -/
theorem DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ w i := by
  have hk0 : 0 < k := by omega
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set T : Finset ℕ := (Finset.range k).filter (fun j => ¬(j % k = l % k)) with hT
  have hmem : ∀ i : ℕ, ¬(i % k = l % k) → i % k ∈ T := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk0),
      by rw [Nat.mod_mod i k]; exact hi⟩
  have hper : ∀ i : ℕ, w (i + k) = w i := fun i => by rw [← hk]; exact hbb.2.1 i
  have hmono' : ∀ (j : ℕ) (e : ℝ), (∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) →
      ∀ e' : ℝ, 0 < e' → e' ≤ e →
      (∀ t : ℝ, -e' < t ∧ t < e' →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) := by
    rintro j e hall e' he' hle t ht
    exact hall t ⟨lt_of_le_of_lt (neg_le_neg hle) ht.1, ht.2.trans_le hle⟩
  have hnon : T.Nonempty :=
    ⟨(l + 1) % k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (l + 1) (by omega)),
      fun hc => succModNe_p28 (k := k) (by omega)
        (by rw [Nat.mod_mod] at hc; exact hc)⟩⟩
  have hpar : ∀ j ∈ T, ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) :=
    fun j hj => notInV_aux_p28 s k l w v1 v2 x1 x2 x5 a hk3 hk hs hm hl hl1 hx1 hx2 hx5 ha j
      (Finset.mem_filter.mp hj).2
  obtain ⟨e0, he0, hall⟩ :=
    minWitness_p34 (R := fun j e => ∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j))
      (T := T) hmono' hnon hpar
  refine ⟨e0, he0, fun t i hi => ?_⟩
  rw [← modPeriodic_p28 (f := w) hk0 hper (Nat.mod_mod i k)]
  have hd := hall (i % k) (hmem i hi.2.2) t ⟨hi.1, hi.2.1⟩
  intro con
  rw [con, dist_self] at hd
  exact lt_irrefl (0:ℝ) hd

/-- Dot product against a scalar multiple (right slot). -/
private theorem w5cD6_dot_smul_right_p28 (u x : V3) (c : ℝ) :
    (u ⬝ᵥ (c • x)) = c * (u ⬝ᵥ x) := by
  show (u : Fin 3 → ℝ) ⬝ᵥ ((c • x : V3) : Fin 3 → ℝ)
    = c * ((u : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ))
  rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]

/-- W6 (a) ingredient: three points on the line span{x} are collinear with 0. -/
private theorem w5cD6_collinear3_zero_of_eq_smul_p28 {u v x : V3} {c d : ℝ}
    (hu : u = c • x) (hv : v = d • x) : Collinear3 0 u v := by
  refine (collinear_iff_exists_forall_eq_smul_vadd ({0, u, v} : Set V3)).mpr ⟨0, x, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨c, by rw [hu]; simp⟩
  · exact ⟨d, by rw [hv]; simp⟩

/-- Distinctness of the three points of a non-collinear triple. -/
private theorem w5cD6_ne_of_not_collinear3_p28 {a b c : V3} (h : ¬ Collinear3 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab
    have hs : ({a, b, c} : Set V3) = ({a, c} : Set V3) := by ext t; simp [hab]
    exact h (by
      show Collinear ℝ ({a, b, c} : Set V3)
      rw [hs]
      exact collinear_pair ℝ a c)
  · intro hac
    have hs : ({a, b, c} : Set V3) = ({a, b} : Set V3) := by ext t; simp [hac, or_comm]
    exact h (by
      show Collinear ℝ ({a, b, c} : Set V3)
      rw [hs]
      exact collinear_pair ℝ a b)
  · intro hbc
    have hs : ({a, b, c} : Set V3) = ({a, b} : Set V3) := by ext t; simp [hbc]
    exact h (by
      show Collinear ℝ ({a, b, c} : Set V3)
      rw [hs]
      exact collinear_pair ℝ a b)

/-- Epsilon of a uniquely attained predicate. -/
private theorem w5cD6_epsilon_eq_of_unique_p28 {α : Sort*} [Nonempty α] {p : α → Prop} {a : α}
    (hp : p a) (hu : ∀ y, p y → y = a) : Classical.epsilon p = a := by
  have hpred : p = (fun y => y = a) := by
    funext y
    exact propext ⟨hu y, fun h => h ▸ hp⟩
  rw [hpred]
  exact Classical.epsilon_singleton a

/-- Linear independence of the two rays of a non-collinear triple. -/
private theorem w5cD6_indep_of_not_collinear3_p28 {u v : V3} (hnc : ¬ Collinear3 0 u v)
    {a b : ℝ} (h : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h0u, h0v, -⟩ := w5cD6_ne_of_not_collinear3_p28 hnc
  have hu0 : u ≠ 0 := fun h => h0u h.symm
  have hv0 : v ≠ 0 := fun h => h0v h.symm
  by_cases ha : a = 0
  · subst ha
    have hb : b • v = 0 := by simpa using h
    exact ⟨rfl, (smul_eq_zero.mp hb).resolve_right hv0⟩
  · exfalso
    have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left h
    have hu' : u = (-(b / a)) • v := by
      calc u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (-(b • v)) := by rw [h1]
        _ = (-(b / a)) • v := by
            rw [smul_neg, smul_smul, neg_smul]
            congr 1
            ring
    exact hnc (w5cD6_collinear3_zero_of_eq_smul_p28 (u := u) (v := v) (x := v)
      (c := -(b / a)) (d := 1) hu' (by simp))



/-- W6 (a): `x = r • u + s • v` with `r, s > 0` and `0, u, v` non-collinear
implies `azim 0 x u v = π`. -/
private theorem w5cD6_azim_pi_of_pos_combo_p28 {u v x : V3} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hnc : ¬ Collinear3 0 u v)
    (hx : x = r • u + s • v) :
    azim 0 x u v = Real.pi := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hsne : s ≠ 0 := ne_of_gt hs
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hnc (w5cD6_collinear3_zero_of_eq_smul_p28 (u := (0 : V3)) (v := v) (x := v)
      (c := 0) (d := 1) (by simp) (by simp))
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hnc (w5cD6_collinear3_zero_of_eq_smul_p28 (u := u) (v := (0 : V3)) (x := u)
      (c := 1) (d := 0) (by simp) (by simp))
  have hx0 : x ≠ 0 := by
    rintro h0
    apply hnc
    have hsum : r • u + s • v = 0 := by rw [← hx]; exact h0
    have hru : r • u = -(s • v) := eq_neg_of_add_eq_zero_left hsum
    have hu : u = (-(s / r)) • v := by
      calc u = r⁻¹ • (r • u) := by rw [smul_smul, inv_mul_cancel₀ hrne, one_smul]
        _ = r⁻¹ • (-(s • v)) := by rw [hru]
        _ = (-(s / r)) • v := by
            rw [smul_neg, smul_smul, neg_smul]
            congr 1
            ring
    exact w5cD6_collinear3_zero_of_eq_smul_p28 (u := u) (v := v) (x := v)
      (c := -(s / r)) (d := 1) hu (by simp)
  have hn1 : ¬ Collinear3 0 x u := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0 : V3)) (w := x) hx0).mp hcol
    have hu : u = c • x := by simpa using hc
    have hv : v = ((1 - r * c) / s) • x := by
      have hsv : s • v = x - r • u := by rw [hx]; module
      rw [hu] at hsv
      have h2 : s • v = (1 - r * c) • x := by
        rw [hsv]
        module
      calc v = s⁻¹ • (s • v) := by rw [smul_smul, inv_mul_cancel₀ hsne, one_smul]
        _ = s⁻¹ • ((1 - r * c) • x) := by rw [h2]
        _ = ((1 - r * c) / s) • x := by
            rw [smul_smul]
            congr 1
            field_simp
    exact hnc (w5cD6_collinear3_zero_of_eq_smul_p28 hu hv)
  have hn2 : ¬ Collinear3 0 x v := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0 : V3)) (w := x) hx0).mp hcol
    have hv : v = c • x := by simpa using hc
    have hu : u = ((1 - s * c) / r) • x := by
      have hru : r • u = x - s • v := by rw [hx]; module
      rw [hv] at hru
      have h2 : r • u = (1 - s * c) • x := by
        rw [hru]
        module
      calc u = r⁻¹ • (r • u) := by rw [smul_smul, inv_mul_cancel₀ hrne, one_smul]
        _ = r⁻¹ • ((1 - s * c) • x) := by rw [h2]
        _ = ((1 - s * c) / r) • x := by
            rw [smul_smul]
            congr 1
            field_simp
    exact hnc (w5cD6_collinear3_zero_of_eq_smul_p28 hu hv)
  refine azim_eq_of_spec hn1 hn2 ?_
  refine ⟨Real.pi_pos.le, by linarith [Real.pi_pos],
    (u ⬝ᵥ (‖x‖⁻¹ • x)) / ‖x‖, (v ⬝ᵥ (‖x‖⁻¹ • x)) / ‖x‖, ?_⟩
  intro e1 e2 e3 he hax hw
  set d : ℝ := ‖x‖ with hd
  have hdpos : 0 < d := by rw [hd]; exact norm_pos_iff.mpr hx0
  have hdne : d ≠ 0 := hdpos.ne'
  have hxd : x = d • e3 := by
    have h : x = dist x 0 • e3 := by simpa using hax
    rwa [dist_zero_right] at h
  have he3 : e3 = d⁻¹ • x := by
    rw [hxd, smul_smul, inv_mul_cancel₀ hdne, one_smul]
  have hzx : zOf e1 e2 (x - 0) = 0 := zOf_axis hax he
  have hzu_ne : zOf e1 e2 u ≠ 0 := by
    have h := (zOf_ne_zero_iff (v := (0 : V3)) (w := x) he hax hw u).mpr hn1
    simpa using h
  set ψ : ℝ := Complex.arg (zOf e1 e2 u) with hψ
  set r1 : ℝ := ‖zOf e1 e2 u‖ with hr1def
  have hr1pos : 0 < r1 := by rw [hr1def]; exact norm_pos_iff.mpr hzu_ne
  have hzu : zOf e1 e2 (u - 0) = (r1 : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [sub_zero, hψ, hr1def]
    exact (Complex.norm_mul_exp_arg_mul_I (zOf e1 e2 u)).symm
  have hrep_u := rep_of_zOf he hax hw u ψ r1 hzu
  have hcoef_u : (((u - 0 : V3) ⬝ᵥ e3) / dist x 0)
      = (u ⬝ᵥ (‖x‖⁻¹ • x)) / ‖x‖ := by
    rw [dist_zero_right, sub_zero, he3, hd]
    simp only [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]
  have hrep_u' : u - 0 = (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2
      + ((u ⬝ᵥ (‖x‖⁻¹ • x)) / ‖x‖) • (x - 0) := by
    rw [← hcoef_u]
    exact hrep_u
  have hsplit : v = s⁻¹ • x + (-(s⁻¹ * r)) • u := by
    have hsv : s • v = x - r • u := by rw [hx]; module
    calc v = s⁻¹ • (s • v) := by rw [smul_smul, inv_mul_cancel₀ hsne, one_smul]
      _ = s⁻¹ • (x - r • u) := by rw [hsv]
      _ = s⁻¹ • x + (-(s⁻¹ * r)) • u := by module
  have hexp : Complex.exp (((ψ + Real.pi : ℝ) : ℂ) * Complex.I)
      = -Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [show (((ψ + Real.pi : ℝ) : ℂ) * Complex.I)
        = (ψ : ℂ) * Complex.I + ((Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hvz : zOf e1 e2 (v - 0)
      = (((r / s) * r1 : ℝ) : ℂ) * Complex.exp (((ψ + Real.pi : ℝ) : ℂ) * Complex.I) := by
    have h1 : zOf e1 e2 (v - 0)
        = ((s⁻¹ : ℝ) : ℂ) * zOf e1 e2 x + ((-(s⁻¹ * r) : ℝ) : ℂ) * zOf e1 e2 u := by
      rw [sub_zero, hsplit, zOf_add, zOf_smul, zOf_smul]
    rw [h1, show zOf e1 e2 x = 0 from by rw [← sub_zero x]; exact hzx]
    rw [show zOf e1 e2 u = (r1 : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) from by
      simpa using hzu, hexp]
    push_cast
    ring
  have hcoef_v : (((v - 0 : V3) ⬝ᵥ e3) / dist x 0)
      = (v ⬝ᵥ (‖x‖⁻¹ • x)) / ‖x‖ := by
    rw [dist_zero_right, sub_zero, he3, hd]
    simp only [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]
  have hrep_v := rep_of_zOf he hax hw v (ψ + Real.pi) ((r / s) * r1) hvz
  have hrep_v' : v - 0 = (((r / s) * r1) * Real.cos (ψ + Real.pi)) • e1
      + (((r / s) * r1) * Real.sin (ψ + Real.pi)) • e2
      + ((v ⬝ᵥ (‖x‖⁻¹ • x)) / ‖x‖) • (x - 0) := by
    rw [← hcoef_v]
    exact hrep_v
  exact ⟨ψ, r1, (r / s) * r1, hrep_u', hrep_v', hr1pos, mul_pos (div_pos hr hs) hr1pos⟩

/-- W6 (b) ingredient: `Collinear3 0 w` is invariant under shifting along `w`
and positive scaling of the other point. -/
private theorem w5cD6_collinear3_shift_p28 {w z : V3} {c h : ℝ} (hc : 0 < c) :
    Collinear3 0 w (c • z + h • w) ↔ Collinear3 0 w z := by
  by_cases hw0 : w = 0
  · subst hw0
    have h1 : Collinear3 0 (0 : V3) (c • z + h • 0) := by
      show Collinear ℝ ({0, 0, c • z + h • 0} : Set V3)
      rw [show ({0, 0, c • z + h • 0} : Set V3) = ({0, c • z + h • 0} : Set V3) from by
        ext t; simp]
      exact collinear_pair ℝ 0 _
    have h2 : Collinear3 0 (0 : V3) z := by
      show Collinear ℝ ({0, 0, z} : Set V3)
      rw [show ({0, 0, z} : Set V3) = ({0, z} : Set V3) from by ext t; simp]
      exact collinear_pair ℝ 0 z
    exact ⟨fun _ => h2, fun _ => h1⟩
  · constructor
    · intro hcol
      obtain ⟨c', hc'⟩ := (collinear3_iff_smul (v := (0 : V3)) (w := w) hw0).mp hcol
      have h2 : c • z + h • w = c' • w := by simpa using hc'
      have h1 : c • z = (c' - h) • w := by
        have h3 : c • z = c' • w - h • w := by rw [← h2]; module
        rw [h3]; module
      have hz : z = ((c' - h) / c) • w := by
        calc z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
          _ = c⁻¹ • ((c' - h) • w) := by rw [h1]
          _ = ((c' - h) / c) • w := by
              rw [smul_smul]
              congr 1
              field_simp
      exact (collinear3_iff_smul (v := (0 : V3)) (w := w) hw0).mpr
        ⟨(c' - h) / c, by simpa using hz⟩
    · intro hcol
      obtain ⟨c', hc'⟩ := (collinear3_iff_smul (v := (0 : V3)) (w := w) hw0).mp hcol
      have hz : z = c' • w := by simpa using hc'
      refine (collinear3_iff_smul (v := (0 : V3)) (w := w) hw0).mpr ⟨c * c' + h, ?_⟩
      rw [hz]
      module

/-- W6 (b) spec step: shifting the third argument along the axis by a positive
multiple preserves `AzimSpec`. -/
private theorem w5cD6_azimSpec_shift_fst_p28 {w z z' : V3} {c h θ : ℝ} (hc : 0 < c)
    (hspec : AzimSpec 0 w z z' θ) :
    AzimSpec 0 w (c • z + h • w) z' θ := by
  obtain ⟨hθ0, hθ1, h1, h2, hframes⟩ := hspec
  refine ⟨hθ0, hθ1, c * h1 + h, h2, ?_⟩
  intro e1 e2 e3 he hax hw
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  refine ⟨ψ, c * r1, r2, ?_, hrep2, mul_pos hc hr1, hr2⟩
  have e : (c • z + h • w) - 0 = c • (z - 0) + h • (w - 0) := by simp
  rw [e, hrep1]
  module

/-- W6 (b) spec step: same for the fourth argument. -/
private theorem w5cD6_azimSpec_shift_snd_p28 {w z z' : V3} {c h θ : ℝ} (hc : 0 < c)
    (hspec : AzimSpec 0 w z z' θ) :
    AzimSpec 0 w z (c • z' + h • w) θ := by
  obtain ⟨hθ0, hθ1, h1, h2, hframes⟩ := hspec
  refine ⟨hθ0, hθ1, h1, c * h2 + h, ?_⟩
  intro e1 e2 e3 he hax hw
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  refine ⟨ψ, r1, c * r2, hrep1, ?_, hr1, mul_pos hc hr2⟩
  have e : (c • z' + h • w) - 0 = c • (z' - 0) + h • (w - 0) := by simp
  rw [e, hrep2]
  module

/-- W6 (b), third argument: `azim 0 w (c • z + h • w) z' = azim 0 w z z'`. -/
private theorem w5cD6_azim_shift_smul_fst_p28 (w z z' : V3) (c h : ℝ) (hc : 0 < c) :
    azim 0 w (c • z + h • w) z' = azim 0 w z z' := by
  have hcol := w5cD6_collinear3_shift_p28 (w := w) (z := z) (c := c) (h := h) hc
  by_cases hz' : Collinear3 0 w z'
  · have hL : Collinear3 0 w (c • z + h • w) ∨ Collinear3 0 w z' := Or.inr hz'
    have hR : Collinear3 0 w z ∨ Collinear3 0 w z' := Or.inr hz'
    unfold azim
    rw [if_pos hL, if_pos hR]
  · by_cases hz : Collinear3 0 w z
    · have hL : Collinear3 0 w (c • z + h • w) ∨ Collinear3 0 w z' := Or.inl (hcol.mpr hz)
      have hR : Collinear3 0 w z ∨ Collinear3 0 w z' := Or.inl hz
      unfold azim
      rw [if_pos hL, if_pos hR]
    · have hndR : ¬ (Collinear3 0 w z ∨ Collinear3 0 w z') := by tauto
      have hndL : ¬ (Collinear3 0 w (c • z + h • w) ∨ Collinear3 0 w z') := by
        rw [hcol]; tauto
      have hspecR : AzimSpec 0 w z z' (azim 0 w z z') := by
        unfold azim
        rw [if_neg hndR]
        exact Classical.epsilon_spec (azimSpec_exists (not_or.mp hndR).1 (not_or.mp hndR).2)
      have hspecL : AzimSpec 0 w (c • z + h • w) z' (azim 0 w z z') :=
        w5cD6_azimSpec_shift_fst_p28 (w := w) (z := z) (z' := z') hc hspecR
      rw [azim_eq_of_spec (not_or.mp hndL).1 (not_or.mp hndL).2 hspecL,
        azim_eq_of_spec (not_or.mp hndR).1 (not_or.mp hndR).2 hspecR]

/-- W6 (b), fourth argument: `azim 0 w z (c • z' + h • w) = azim 0 w z z'`. -/
private theorem w5cD6_azim_shift_smul_snd_p28 (w z z' : V3) (c h : ℝ) (hc : 0 < c) :
    azim 0 w z (c • z' + h • w) = azim 0 w z z' := by
  have hcol := w5cD6_collinear3_shift_p28 (w := w) (z := z') (c := c) (h := h) hc
  by_cases hz : Collinear3 0 w z
  · have hL : Collinear3 0 w z ∨ Collinear3 0 w (c • z' + h • w) := Or.inl hz
    have hR : Collinear3 0 w z ∨ Collinear3 0 w z' := Or.inl hz
    unfold azim
    rw [if_pos hL, if_pos hR]
  · by_cases hz' : Collinear3 0 w z'
    · have hL : Collinear3 0 w z ∨ Collinear3 0 w (c • z' + h • w) := Or.inr (hcol.mpr hz')
      have hR : Collinear3 0 w z ∨ Collinear3 0 w z' := Or.inr hz'
      unfold azim
      rw [if_pos hL, if_pos hR]
    · have hndR : ¬ (Collinear3 0 w z ∨ Collinear3 0 w z') := by tauto
      have hndL : ¬ (Collinear3 0 w z ∨ Collinear3 0 w (c • z' + h • w)) := by
        rw [hcol]; tauto
      have hspecR : AzimSpec 0 w z z' (azim 0 w z z') := by
        unfold azim
        rw [if_neg hndR]
        exact Classical.epsilon_spec (azimSpec_exists (not_or.mp hndR).1 (not_or.mp hndR).2)
      have hspecL : AzimSpec 0 w z (c • z' + h • w) (azim 0 w z z') :=
        w5cD6_azimSpec_shift_snd_p28 (w := w) (z := z) (z' := z') hc hspecR
      rw [azim_eq_of_spec (not_or.mp hndL).1 (not_or.mp hndL).2 hspecL,
        azim_eq_of_spec (not_or.mp hndR).1 (not_or.mp hndR).2 hspecR]

/-! ### (c) cone coefficient positivity -/

/-- W6 (c): coefficient of `v1` in `d(t) = A_t • v1 + B_t • v2`. -/
private noncomputable def w5cD6_cA (x1 x2 x5 t : ℝ) : ℝ :=
  1 - (x1 + (x5 - t) - x2) / (2 * x1) -
    (((x1 + x2 - x5) / 2) / x1) * Real.sqrt (upsX x1 (x5 - t) x2 / upsX x1 x5 x2)

/-- W6 (c): coefficient of `v2` in `d(t) = A_t • v1 + B_t • v2`. -/
private noncomputable def w5cD6_cB (x1 x2 x5 t : ℝ) : ℝ :=
  Real.sqrt (upsX x1 (x5 - t) x2 / upsX x1 x5 x2)

private theorem w5cD6_cB_pos (x1 x2 x5 t : ℝ)
    (hup : 0 < upsX x1 (x5 - t) x2) (hup5 : 0 < upsX x1 x5 x2) :
    0 < w5cD6_cB x1 x2 x5 t := by
  unfold w5cD6_cB
  exact Real.sqrt_pos.mpr (div_pos hup hup5)

/-- W6 (c): `A_t + B_t r₀ > 0` near `t = 0` whenever `r₀ > 0`
(continuity argument: the value at `t = 0` is exactly `r₀`). -/
private theorem w5cD6_cone_coeff_pos_p28 (x1 x2 x5 r0 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2)
    (h5 : 0 < x5) (hr0 : 0 < r0) (hup5 : 0 < upsX x1 x5 x2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      0 < w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0 := by
  have hcont : ContinuousAt
      (fun t : ℝ => w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0) 0 := by
    unfold w5cD6_cA w5cD6_cB
    have hden : upsX x1 x5 x2 ≠ 0 := ne_of_gt hup5
    have hnum : ContinuousAt (fun t : ℝ => upsX x1 (x5 - t) x2) 0 := by
      refine Continuous.continuousAt ?_
      unfold upsX
      fun_prop
    have hq : ContinuousAt (fun t : ℝ => upsX x1 (x5 - t) x2 / upsX x1 x5 x2) 0 :=
      hnum.div continuousAt_const hden
    have hsq : ContinuousAt
        (fun t : ℝ => Real.sqrt (upsX x1 (x5 - t) x2 / upsX x1 x5 x2)) 0 :=
      (Real.continuous_sqrt.continuousAt).comp hq
    have hlin : ContinuousAt (fun t : ℝ => x1 + (x5 - t) - x2) 0 := by fun_prop
    exact ((continuousAt_const.sub (hlin.div_const (2 * x1))).sub
      (continuousAt_const.mul hsq)).add (hsq.mul continuousAt_const)
  have hsq0 : Real.sqrt (upsX x1 (x5 - 0) x2 / upsX x1 x5 x2) = 1 := by
    rw [sub_zero, div_self (ne_of_gt hup5), Real.sqrt_one]
  have hA0 : w5cD6_cA x1 x2 x5 0 = 0 := by
    have hx1 : (x1 : ℝ) ≠ 0 := ne_of_gt h1
    show 1 - (x1 + (x5 - 0) - x2) / (2 * x1)
      - (((x1 + x2 - x5) / 2) / x1) * Real.sqrt (upsX x1 (x5 - 0) x2 / upsX x1 x5 x2) = 0
    rw [hsq0]
    field_simp
    ring
  have hB0 : w5cD6_cB x1 x2 x5 0 = 1 := by
    show Real.sqrt (upsX x1 (x5 - 0) x2 / upsX x1 x5 x2) = 1
    exact hsq0
  have hval : w5cD6_cA x1 x2 x5 0 + w5cD6_cB x1 x2 x5 0 * r0 = r0 := by
    rw [hA0, hB0, zero_add, one_mul]
  have hpos : 0 < w5cD6_cA x1 x2 x5 0 + w5cD6_cB x1 x2 x5 0 * r0 := by
    rw [hval]; exact hr0
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually (Ioi_mem_nhds hpos))
  refine ⟨δ, hδ, fun t ht => hd t ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]


/-- The re-centred deformation fixes every point except the moving vertex. -/
private theorem v5apply_p28 (x1 x5 x2 : ℝ) (v1 v2 v : V3) (t : ℝ) :
    v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t =
      if v = v2 then v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      else v := by
  by_cases hv : v = v2
  · subst hv
    simp [v3DeforV5_p28, v3DeforV4_p28]
  · rw [if_neg hv]
    simp only [v3DeforV5_p28, v3DeforV4_p28,
      if_neg (fun hcon : v - v1 = v2 - v1 => hv (by
        have h2 := congrArg (fun z : V3 => z + v1) hcon
        simpa using h2)),
      sub_add_cancel]


/-- W6 (c) companion: the moving vertex splits as `A_t • v1 + B_t • v2` with the
explicit coefficients `w5cD6_cA` / `w5cD6_cB` (from `v3_defor_v1` unfolding plus
the Lagrange identity `cross3 u (cross3 u w) = (u·w) u - (u·u) w`). -/
private theorem w5cD6_dt_split_p28 (v1 v2 : V3) (x1 x2 x5 t : ℝ) (h1 : 0 < x1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
  obtain ⟨huw0, -⟩ := deforDatum_p28 v1 v2 x1 x2 x5 hx1 hx2 hx5
  have hx1ne : (x1 : ℝ) ≠ 0 := ne_of_gt h1
  set u : V3 := -v1 with hu
  set w : V3 := v2 - v1 with hw
  have hu1 : ‖u‖ ^ 2 = x1 := by rw [hu, norm_neg]; exact hx1
  have huu : u ⬝ᵥ u = x1 := (norm_sq_eq_dot u).symm.trans hu1
  have huw : u ⬝ᵥ w = (x1 - x2 + x5) / 2 := by rw [hu, hw]; exact huw0
  have hc : cross3 u (cross3 u w) = ((x1 - x2 + x5) / 2) • u - x1 • w := by
    rw [cross3_lagrange_p28, huw, huu]
  have hv1 : v1 = -u := by rw [hu, neg_neg]
  have hv2 : v2 = w - u := by rw [hw, hv1]; module
  rw [v5apply_p28, if_pos rfl]
  unfold w5cD6_cA w5cD6_cB
  rw [← hu, ← hw]
  simp only [v3DeforV1_p17]
  rw [hc]
  conv_lhs => rw [hv1]
  conv_rhs => rw [hv1, hv2]
  refine PiLp.ext fun i => ?_
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

/-- Membership in the deformed edge set unfolds to the moved endpoints. -/
private theorem deFFmem_p28 {w : ℕ → V3} {x1 x5 x2 : ℝ} {v1 v2 : V3} {t : ℝ}
    {FF : Set (V3 × V3)} {u v : V3}
    (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF) :
    (u, v) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      ∃ i : ℕ, u = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t ∧
        v = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t := by
  rw [deformedFF_p28, ← hFF, Set.mem_image]
  constructor
  · rintro ⟨p, ⟨i, rfl⟩, huv⟩
    rw [Prod.mk.injEq] at huv
    exact ⟨i, huv.1.symm, huv.2.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨(w i, w (i + 1)), ⟨i, rfl⟩, rfl⟩

/-- W7 helper: the outgoing star of a vertex `u` that is neither `v2` nor its
predecessor `w (l + k - 1)` is untouched by the deformation (the `huniq` step
of the `V3_DEFOR_EQ_IN_FF_NOT_MK` port, factored out). -/
private theorem w5cD6_eqInFF_out_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hl : w l = v2) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ u y : V3, u ≠ v2 → u ≠ w (l + k - 1) → u ∈ V →
      ((u, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (u, y) ∈ FF) := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hV' : ∀ u : V3, u ∈ V → ∃ j : ℕ, w j = u := by
    intro u hu
    have hmem : u ∈ Set.range w := by rw [hV]; exact hu
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = w (l + k - 1) := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
      rwa [hk] at h
    have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
    rw [h, hj1]
  have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = w (l + 1) := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + 1) % k := by
      rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
    rw [← hj2, h]
  have hdval : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [v5apply_p28, if_pos rfl]
  have hdall_of : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 →
      ∀ j : ℕ, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ w j := by
    intro hdv2 j hcon
    have hwi2 : w (j % k) = w j := by
      apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (j % k) j hs hbb
      rw [hk, Nat.mod_mod]
    rw [← hwi2] at hcon
    by_cases hres : (j % k) % k = l % k
    · have hwv : w (j % k) = v2 := by
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := j % k) (j1 := l) (by rw [hk]; exact hres)
        rwa [hl] at h
      rw [hwv] at hcon
      exact hdv2 hcon
    · exact hni t (j % k) ⟨het, hte, hres⟩ (hdval.symm.trans hcon)
  intro u y hu2 huep huV
  constructor
  · intro hmem
    rw [deFFmem_p28 hFF] at hmem
    obtain ⟨i, hu, hy⟩ := hmem
    rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hu
    rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hy
    by_cases hwi : w i = v2
    · rw [if_pos hwi] at hu
      have hdv2 : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 := by
        intro hcon
        exact hu2 (hu.trans (hdval.symm.trans hcon))
      obtain ⟨jj, hj⟩ := hV' u huV
      have hu' : u = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t := hu.trans hdval.symm
      exact absurd (hu'.symm.trans hj.symm) (hdall_of hdv2 jj)
    · rw [if_neg hwi] at hu
      by_cases hw2 : w (i + 1) = v2
      · rw [if_pos hw2] at hy
        have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          refine ⟨i, ?_⟩
          show (w i, w (i + 1)) = (u, v2)
          rw [Prod.mk.injEq]
          exact ⟨hu.symm, hw2⟩
        exact absurd (hpred u hpair) huep
      · rw [if_neg hw2] at hy
        rw [← hFF]
        refine ⟨i, ?_⟩
        show (w i, w (i + 1)) = (u, y)
        rw [Prod.mk.injEq]
        exact ⟨hu.symm, hy.symm⟩
  · intro hmem
    have hmem' : (u, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
      rwa [← hFF] at hmem
    obtain ⟨i, hi⟩ := hmem'
    rw [Prod.mk.injEq] at hi
    obtain ⟨hi1, hi2⟩ := hi
    rw [deFFmem_p28 hFF]
    refine ⟨i, ?_, ?_⟩
    · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t, if_neg (by rw [hi1]; exact hu2)]
      exact hi1.symm
    · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t]
      by_cases hw2 : w (i + 1) = v2
      · exfalso
        have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          refine ⟨i, ?_⟩
          show (w i, w (i + 1)) = (u, v2)
          rw [Prod.mk.injEq]
          exact ⟨hi1, hw2⟩
        exact huep (hpred u hpair)
      · rw [if_neg hw2]
        exact hi2.symm

/-- W7 helper: the incoming star of a vertex `u` that is neither `v2` nor its
successor `w (l + 1)` is untouched by the deformation. -/
private theorem w5cD6_eqInFF_in_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hl : w l = v2) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ y u : V3, u ≠ v2 → u ≠ w (l + 1) → u ∈ V →
      ((y, u) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (y, u) ∈ FF) := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hV' : ∀ u : V3, u ∈ V → ∃ j : ℕ, w j = u := by
    intro u hu
    have hmem : u ∈ Set.range w := by rw [hV]; exact hu
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = w (l + k - 1) := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
      rwa [hk] at h
    have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
    rw [h, hj1]
  have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = w (l + 1) := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + 1) % k := by
      rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
    rw [← hj2, h]
  have hdval : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [v5apply_p28, if_pos rfl]
  have hdall_of : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 →
      ∀ j : ℕ, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ w j := by
    intro hdv2 j hcon
    have hwi2 : w (j % k) = w j := by
      apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (j % k) j hs hbb
      rw [hk, Nat.mod_mod]
    rw [← hwi2] at hcon
    by_cases hres : (j % k) % k = l % k
    · have hwv : w (j % k) = v2 := by
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := j % k) (j1 := l) (by rw [hk]; exact hres)
        rwa [hl] at h
      rw [hwv] at hcon
      exact hdv2 hcon
    · exact hni t (j % k) ⟨het, hte, hres⟩ (hdval.symm.trans hcon)
  intro y u hu2 huW huV
  obtain ⟨jj, hj⟩ := hV' u huV
  constructor
  · intro hmem
    rw [deFFmem_p28 hFF] at hmem
    obtain ⟨i, hy, hu⟩ := hmem
    rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hy
    rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hu
    by_cases hw2 : w (i + 1) = v2
    · rw [if_pos hw2] at hu
      have hdv2 : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 := by
        intro hcon
        exact hu2 (hu.trans (hdval.symm.trans hcon))
      have hu' : u = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t := hu.trans hdval.symm
      exact absurd (hu'.symm.trans hj.symm) (hdall_of hdv2 jj)
    · rw [if_neg hw2] at hu
      by_cases hwi : w i = v2
      · rw [if_pos hwi] at hy
        have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          refine ⟨i, ?_⟩
          show (w i, w (i + 1)) = (v2, u)
          rw [Prod.mk.injEq]
          exact ⟨hwi, hu.symm⟩
        exact absurd (hsucc u hpair) huW
      · rw [if_neg hwi] at hy
        rw [← hFF]
        refine ⟨i, ?_⟩
        show (w i, w (i + 1)) = (y, u)
        rw [Prod.mk.injEq]
        exact ⟨hy.symm, hu.symm⟩
  · intro hmem
    have hmem' : (y, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
      rwa [← hFF] at hmem
    obtain ⟨i, hi⟩ := hmem'
    rw [Prod.mk.injEq] at hi
    obtain ⟨hi1, hi2⟩ := hi
    rw [deFFmem_p28 hFF]
    refine ⟨i, ?_, ?_⟩
    · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t]
      by_cases hwi : w i = v2
      · exfalso
        have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          refine ⟨i, ?_⟩
          show (w i, w (i + 1)) = (v2, u)
          rw [Prod.mk.injEq]
          exact ⟨hwi, hi2⟩
        exact absurd (hsucc u hpair) huW
      · rw [if_neg hwi]
        exact hi1.symm
    · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg (by rw [hi2]; exact hu2)]
      exact hi2.symm

/-- HOL `V3_DEFOR_EQ_IN_FF_MK` (NUXCOEA.hl:1347). -/
theorem V3_DEFOR_EQ_IN_FF_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (v2, a') ∈ FF := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hk0 : 0 < s.k := by have := hs.2.1; omega
  have h15mod : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hD : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 :=
    (v5apply_p28 x1 x5 x2 v1 v2 v2 t).trans (if_pos rfl)
  have hqinj : ∀ j : ℕ, w j = v2 → j % k = l % k := by
    intro j hj
    have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj, hl])
    rwa [hk] at h
  have hres : ∀ j : ℕ, j % k = l % k → w j = v2 := by
    intro j hj
    have hj' : j % s.k = l % s.k := by rw [hk]; exact hj
    rw [modPeriodic_p28 (f := w) hk0 hbb.2.1 hj', hl]
  intro a'
  rw [deFFmem_p28 hFF]
  constructor
  · rintro ⟨i, hu, ha'⟩
    rw [hD] at hu
    by_cases hwl : w i = v2
    · have hil : i % k = l % k := hqinj i hwl
      have hn2 : w (i + 1) ≠ v2 := fun hcon => by
        have him : i % k < k := Nat.mod_lt _ (by omega)
        have h1c : (i + 1) % k = l % k := hqinj (i + 1) hcon
        have h2c : (i + 1) % k = (i % k + 1) % k := by rw [Nat.add_mod, h15mod]
        rw [h1c, ← hil] at h2c
        rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h2c
          omega
        · have h4 : i % k + 1 - k < k := by omega
          have h5 : i % k + 1 = (i % k + 1 - k) + k := by omega
          rw [h5, Nat.add_mod_right] at h2c
          rw [Nat.mod_eq_of_lt h4] at h2c
          omega
      rw [ha', v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hn2, ← hwl]
      rw [← hFF, Set.mem_range]
      exact ⟨i, rfl⟩
    · have hil : ¬(i % k = l % k) := fun hc => hwl (hres i hc)
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t, if_neg hwl] at hu
      exact absurd hu (hni t i ⟨het, hte, hil⟩)
  · intro hpair
    rw [← hFF, Set.mem_range] at hpair
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨i, hwi, hai⟩ := hpair
    have hw2 : w (i + 1) ≠ v2 := fun hcon => by
      have him : i % k < k := Nat.mod_lt _ (by omega)
      have h1c : (i + 1) % k = l % k := hqinj (i + 1) hcon
      have h2c : (i + 1) % k = (i % k + 1) % k := by rw [Nat.add_mod, h15mod]
      have hil : i % k = l % k := hqinj i hwi
      rw [h1c, ← hil] at h2c
      rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h2c
        omega
      · have h4 : i % k + 1 - k < k := by omega
        have h5 : i % k + 1 = (i % k + 1 - k) + k := by omega
        rw [h5, Nat.add_mod_right] at h2c
        rw [Nat.mod_eq_of_lt h4] at h2c
        omega
    exact ⟨i, by rw [← hwi], by rw [← hai, v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hw2]⟩

/-- HOL `V3_DEFOR_EQ_IN_FF_MK_SYM` (NUXCOEA.hl:1438). -/
theorem V3_DEFOR_EQ_IN_FF_MK_SYM_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (a', v2) ∈ FF := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hk0 : 0 < s.k := by have := hs.2.1; omega
  have h15mod : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hD : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 :=
    (v5apply_p28 x1 x5 x2 v1 v2 v2 t).trans (if_pos rfl)
  have hqinj : ∀ j : ℕ, w j = v2 → j % k = l % k := by
    intro j hj
    have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj, hl])
    rwa [hk] at h
  have hres : ∀ j : ℕ, j % k = l % k → w j = v2 := by
    intro j hj
    have hj' : j % s.k = l % s.k := by rw [hk]; exact hj
    rw [modPeriodic_p28 (f := w) hk0 hbb.2.1 hj', hl]
  have hfix : ∀ j : ℕ, w j ≠ v2 → v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t = w j := by
    intro j hj
    rw [v5apply_p28 x1 x5 x2 v1 v2 (w j) t, if_neg hj]
  intro a'
  rw [deFFmem_p28 hFF]
  constructor
  · rintro ⟨i, hu, hd_eq⟩
    rw [hD] at hd_eq
    by_cases hw2 : w (i + 1) = v2
    · have hil : (i + 1) % k = l % k := hqinj (i + 1) hw2
      have hwi2 : w i ≠ v2 := fun hcon => by
        have hq := hqinj i hcon
        rw [← hq] at hil
        exact succModNe_p28 (k := k) (by omega) hil
      rw [hu, hfix i hwi2, ← hFF, Set.mem_range]
      exact ⟨i, by rw [hres (i + 1) hil]⟩
    · have hd2 : w (i + 1) ≠ v2 := hw2
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hd2] at hd_eq
      have hnlne : ¬((i + 1) % k = l % k) := fun hc =>
        absurd (hres (i + 1) hc) hd2
      exact absurd hd_eq.symm (Ne.symm (hni t (i + 1) ⟨het, hte, hnlne⟩))
  · intro hpair
    rw [← hFF, Set.mem_range] at hpair
    obtain ⟨j, hpair⟩ := hpair
    have hpair' : (w j, w (j + 1)) = (a', v2) := hpair
    rw [Prod.mk.injEq] at hpair'
    obtain ⟨hwi, hai⟩ := hpair'
    have hw2 : w j ≠ v2 := fun hcon => by
      have hq := hqinj j hcon
      have hq2 := hqinj (j + 1) hai
      rw [← hq] at hq2
      exact succModNe_p28 (k := k) (by omega) hq2
    exact ⟨j, by rw [hfix j hw2]; exact hwi.symm, by rw [hai]⟩

/-- Common hypotheses block of the `DEFORMATION_AZIM_*` family (NUXCOEA.hl:1527). -/
theorem DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)) =
      azim 0 v2 (rhoNode1 FF v2) (epPair_p28 FF v2) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnch
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  have hidx : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  have hncZW : ¬ Collinear3 0 (w (l + 1)) v1 := by
    have h := hnc
    rw [hidx, hl1] at h
    exact h
  obtain ⟨h0w1, h0v1, hw1v1⟩ := w5cD6_ne_of_not_collinear3_p28 hncZW
  have haff' : v2 ∈ affGt {0} {w (l + 1), v1} := by
    have h := haff
    rw [hidx, hl1, hl] at h
    exact h
  obtain ⟨r0, s0, hr0, hs0, hcone⟩ : ∃ r0 s0 : ℝ, 0 < r0 ∧ 0 < s0 ∧
      v2 = r0 • w (l + 1) + s0 • v1 := by
    obtain ⟨f, hfin, hsum, hpos, hone⟩ := haff'
    rw [sum_insert_pair_v hfin h0w1 h0v1 hw1v1] at hsum
    exact ⟨f (w (l + 1)), f v1, hpos (w (l + 1)) (by simp), hpos v1 (by simp),
      by rw [hsum]; module⟩
  obtain ⟨ec, hec, hpropc⟩ := w5cD6_cone_coeff_pos_p28 x1 x2 x5 s0 h1 h2 h5 hs0 hup
  obtain ⟨ev, hev, hpropv⟩ := DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28 s w k l
    v1 v2 x1 x2 x5 (-1) hk3 hk hs hm hl hl1 hx1 hx2 hx5 rfl
  refine ⟨min (min e0 ec) ev, lt_min (lt_min he0 hec) hev, ?_⟩
  rintro t ⟨ht1, ht2⟩
  have hle0 : min (min e0 ec) ev ≤ e0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hlec : min (min e0 ec) ev ≤ ec := le_trans (min_le_left _ _) (min_le_right _ _)
  have hlev : min (min e0 ec) ev ≤ ev := min_le_right _ _
  have ht_e0 : -e0 < t ∧ t < e0 := ⟨by linarith, by linarith⟩
  have ht_ec : -ec < t ∧ t < ec := ⟨by linarith, by linarith⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hvid : ∀ u : V3, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u 0 = u := by
      intro u
      rw [v5apply_p28 x1 x5 x2 v1 v2 u 0]
      by_cases hu : u = v2
      · rw [if_pos hu, hu, sub_zero]
        exact deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
      · exact if_neg hu
    have hFF0 : deformedFF_p28 x1 x5 x2 v1 v2 0 FF = FF := by
      rw [deformedFF_p28]
      have hid : (fun uv : V3 × V3 => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 0,
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 0)) = id := by
        funext uv
        simp only [id, hvid]
      rw [hid, Set.image_id]
    rw [hvid v2, hFF0]
  · set d : V3 := v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t with hddef
    have hd_eq : d = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
      rw [hddef]
      exact w5cD6_dt_split_p28 v1 v2 x1 x2 x5 t h1 hx1 hx2 hx5
    have hBpos : 0 < w5cD6_cB x1 x2 x5 t :=
      w5cD6_cB_pos x1 x2 x5 t (hprop0 t ht_e0) hup
    have hdval : d = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
      rw [hddef, v5apply_p28, if_pos rfl]
    have hdv2 : d ≠ v2 := by
      intro hcon
      rw [hdval] at hcon
      have hde : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) = v2 - v1 :=
        eq_sub_of_add_eq hcon
      have hnorm := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup
        (le_of_lt (hprop0 t ht_e0)) hx1 hx2 hx5).1
      rw [hde, hx5] at hnorm
      exact ht0 (by linarith)
    have hdall : ∀ i : ℕ, d ≠ w i := by
      intro i hcon
      have hwi : w (i % k) = w i := by
        apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
        rw [hk, Nat.mod_mod]
      rw [← hwi] at hcon
      by_cases hres : (i % k) % k = l % k
      · have hwv : w (i % k) = v2 := by
          have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := i % k) (j1 := l) (by rw [hk]; exact hres)
          rwa [hl] at h
        rw [hwv] at hcon
        exact hdv2 hcon
      · rw [hdval] at hcon
        exact hpropv t (i % k) ⟨by linarith, by linarith, hres⟩ hcon
    have hw1ne : w (l + 1) ≠ v2 := by
      intro hcon
      have h : (l + 1) % k = l % k := by
        have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) l hs hbb (by rw [hcon, hl])
        rwa [hk] at hh
      exact succModNe_p28 (i := l) (by omega) h
    have hepne1 : w (l + k - 1) ≠ v2 := by
      intro hcon
      have h : (l + k - 1) % k = l % k := by
        have hh := W_IN_BB_FUN_EQ_p28 s w (l + k - 1) l hs hbb (by rw [hcon, hl])
        rwa [hk] at hh
      rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · subst hl0
        rw [Nat.zero_add, Nat.zero_mod] at h
        have hlt : k - 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have h1' : l + k - 1 = (l - 1) + k := by omega
        rw [h1', Nat.add_mod_right] at h
        have h2' : l = (l - 1) + 1 := by omega
        rw [h2'] at h
        exact succModNe_p28 (i := l - 1) (by omega) h.symm
    have hout : ∀ y : V3, (d, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → y = w (l + 1) := by
      intro y hy
      rw [deFFmem_p28 hFF] at hy
      obtain ⟨i, hdi, hyi⟩ := hy
      have hwi2 : w i = v2 := by
        by_contra hne
        rw [v5apply_p28, if_neg hne] at hdi
        exact hdall i hdi
      have hres : i % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w i l hs hbb (by rw [hwi2, hl])
        rwa [hk] at h
      have hres2 : (i + 1) % k = (l + 1) % k := by
        rw [Nat.add_mod i 1 k, Nat.add_mod l 1 k, hres]
      have hw1 : w (i + 1) = w (l + 1) :=
        modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := i + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
      rw [hyi, hw1, v5apply_p28, if_neg hw1ne]
    have hin : ∀ a : V3, (a, d) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF →
        a = w (l + k - 1) := by
      intro a ha
      rw [deFFmem_p28 hFF] at ha
      obtain ⟨i, hai, hdi⟩ := ha
      have hwi2 : w (i + 1) = v2 := by
        by_contra hne
        rw [v5apply_p28, if_neg hne] at hdi
        exact hdall (i + 1) hdi
      have hres : (i + 1) % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) l hs hbb (by rw [hwi2, hl])
        rwa [hk] at h
      have hres2 : (l + k - 1) % k = i % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
      have hwi : w i = w (l + k - 1) := by
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := l + k - 1) (j1 := i) (by rw [hk]; exact hres2)
        exact h.symm
      have hwit : w i ≠ v2 := by
        intro hcon
        have h : i % k = (i + 1) % k := by
          have hh := W_IN_BB_FUN_EQ_p28 s w i (i + 1) hs hbb (by rw [hcon, hwi2])
          rwa [hk] at hh
        exact succModNe_p28 (i := i) (by omega) h.symm
      have hepne' : w (l + k - 1) ≠ v2 := by rw [← hwi]; exact hwit
      rw [hai, hwi, v5apply_p28, if_neg hepne']
    have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
        x = w (l + k - 1) := by
      intro x hx
      obtain ⟨j, hj⟩ := hx
      rw [Prod.mk.injEq] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hres : (j + 1) % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
        rwa [hk] at h
      have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
      rw [h, hj1]
    have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
        y = w (l + 1) := by
      intro y hy
      obtain ⟨j, hj⟩ := hy
      rw [Prod.mk.injEq] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hres : j % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
        rwa [hk] at h
      have hres2 : (j + 1) % k = (l + 1) % k := by
        rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
      rw [← hj2, h]
    have hrhoFF : rhoNode1 FF v2 = w (l + 1) := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [← hFF]
        exact ⟨l, by rw [Prod.mk.injEq]; exact ⟨hl, rfl⟩⟩
      · intro y hy
        exact hsucc y (by rwa [← hFF] at hy)
    have hepFF : epPair_p28 FF v2 = v1 := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [← hFF]
        refine ⟨l + k - 1, ?_⟩
        show (w (l + k - 1), w ((l + k - 1) + 1)) = (v1, v2)
        rw [Prod.mk.injEq]
        refine ⟨hl1, ?_⟩
        rw [show (l + k - 1) + 1 = l + k by omega]
        rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
          (by rw [hk, Nat.add_mod_right])]
        exact hl
      · intro a ha
        have h := hpred a (by rwa [← hFF] at ha)
        rw [h, hl1]
    have hrhoL : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) d = w (l + 1) := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [deFFmem_p28 hFF]
        refine ⟨l, ?_, ?_⟩
        · rw [hl]
        · rw [v5apply_p28, if_neg hw1ne]
      · intro y hy
        exact hout y hy
    have hepL : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) d = w (l + k - 1) := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [deFFmem_p28 hFF]
        refine ⟨l + k - 1, ?_, ?_⟩
        · rw [v5apply_p28, if_neg hepne1]
        · rw [show (l + k - 1) + 1 = l + k by omega]
          rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
            (by rw [hk, Nat.add_mod_right])]
          rw [hl, ← hddef]
      · intro a ha
        exact hin a ha
    have hdcone : d = (w5cD6_cB x1 x2 x5 t * r0) • w (l + 1)
        + (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0) • v1 := by
      rw [hd_eq, hcone]
      module
    have hpi : azim 0 d (w (l + 1)) v1 = Real.pi :=
      w5cD6_azim_pi_of_pos_combo_p28
        (u := w (l + 1)) (v := v1) (x := d)
        (r := w5cD6_cB x1 x2 x5 t * r0)
        (s := w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0)
        (mul_pos hBpos hr0) (hpropc t ht_ec) hncZW hdcone
    have hRHS : azim 0 v2 (w (l + 1)) v1 = Real.pi := by
      rw [hidx, hl1, hl] at haz
      exact haz
    rw [hrhoL, hepL, hrhoFF, hepFF, hl1, hpi, hRHS]

/-- HOL `V3_DEFOR_EQ_IN_FF_SUB_MK` (NUXCOEA.hl:1655).
NEEDS (mis-port): HOL's statement is the OUTGOING epsilon
`@a. v5 v1 t, a IN dFF = deform` (singleton `{deform}` from the edge
`(v1, v2)`), but the ported `epPair_p28` is the INCOMING epsilon at `v1`
(single element `w (l + k - 2)`), so the ported statement is not provable as
stated; restating with `rhoNode1` (outgoing) would close it. -/
theorem V3_DEFOR_EQ_IN_FF_SUB_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t) =
      v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
  sorry

/-- HOL `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM` (NUXCOEA.hl:1740). -/
theorem V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (a', v1) ∈ FF := by
  intro a'
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnc
  have hv1W : v1 ≠ w (l + 1) := by
    intro hcon
    have h0 : ((l + 1) + (k - 2)) % k = ((l + 1) + 0) % k := by
      rw [Nat.add_zero, show (l + 1) + (k - 2) = l + k - 1 by omega]
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + k - 1) (l + 1) hs hbb (by rw [hl1, hcon])
      rw [hk] at hh
      exact hh
    have h2 : (k - 2) ≡ 0 [MOD k] := Nat.ModEq.add_left_cancel' (l + 1) h0
    have h3 : (k - 2) % k = 0 := by
      have h2' : (k - 2) % k = 0 % k := h2
      simpa using h2'
    rw [Nat.mod_eq_of_lt (by omega : k - 2 < k)] at h3
    omega
  have hv1V : v1 ∈ V := by
    rw [← hV]
    exact ⟨l + k - 1, hl1⟩
  rw [v5apply_p28 x1 x5 x2 v1 v2 v1 t, if_neg hv12]
  exact w5cD6_eqInFF_in_p28 s w k l v1 v2 x1 x2 x5 a e t FF V hk3 hk hs hm hl
    h1 h2 h5 hnc hx1 hx2 hx5 ha he het hni hte hFF hV a' v1 hv12 hv1W hv1V

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_SUB_MK` (NUXCOEA.hl:1859). -/
theorem DEFORMATION_AZIM_V3_DEFOR_SUB_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)) =
      azim 0 v1 (rhoNode1 FF v1) (epPair_p28 FF v1) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnch
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  refine ⟨min e0 x5, lt_min he0 h5, ?_⟩
  rintro t ⟨ht1, ht2⟩
  have ht_e0 : -e0 < t ∧ t < e0 :=
    ⟨by linarith [min_le_left e0 x5], by linarith [min_le_left e0 x5]⟩
  have ht_x5 : t < x5 := by linarith [min_le_right e0 x5]
  have hBpos : 0 < w5cD6_cB x1 x2 x5 t :=
    w5cD6_cB_pos x1 x2 x5 t (hprop0 t ht_e0) hup
  set d : V3 := v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t with hddef
  have hdval : d = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [hddef, v5apply_p28, if_pos rfl]
  have hd_eq : d = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
    rw [hddef]
    exact w5cD6_dt_split_p28 v1 v2 x1 x2 x5 t h1 hx1 hx2 hx5
  have hdv1 : d ≠ v1 := by
    intro hcon
    rw [hdval] at hcon
    have hde : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) = 0 := by
      calc v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t)
          = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 - v1 := by
            module
        _ = v1 - v1 := by rw [hcon]
        _ = 0 := by module
    have hnorm := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup
      (le_of_lt (hprop0 t ht_e0)) hx1 hx2 hx5).1
    have hnorm0 : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t)‖ ^ 2 = 0 := by
      rw [hde, norm_zero]
      norm_num
    rw [hnorm0] at hnorm
    linarith
  have hwk2ne : w (l + k - 2) ≠ v2 := by
    intro hcon
    have h : (l + k - 2) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + k - 2) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    have hidx2 : l + k - 2 = l + (k - 2) := by omega
    rw [hidx2] at h
    have hk2 : 0 < k - 2 := by omega
    have hk2' : k - 2 < k := by omega
    have hm : l % k < k := Nat.mod_lt _ (by omega)
    have h1' : (l + (k - 2)) % k = (l % k + (k - 2)) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hk2']
    rw [h1'] at h
    rcases Nat.lt_or_ge (l % k + (k - 2)) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have h3 : (l % k + (k - 2)) % k = l % k + (k - 2) - k := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [h3] at h
      have h4 : l % k + (k - 2) - k = l % k - 2 := by omega
      rw [h4] at h
      omega
  have hout : ∀ y : V3, (v1, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → y = d := by
    intro y hy
    rw [deFFmem_p28 hFF] at hy
    obtain ⟨i, hdi, hyi⟩ := hy
    have hwi2 : w i = v1 := by
      by_cases hcon : w i = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact hdv1 (hdval.trans hdi.symm)
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : i % k = (l + k - 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w i (l + k - 1) hs hbb (by rw [hwi2, hl1])
      rwa [hk] at h
    have hres2 : (i + 1) % k = (l + k) % k := by
      have h : (i + 1) % k = ((l + k - 1) + 1) % k := by
        rw [Nat.add_mod i 1 k, Nat.add_mod (l + k - 1) 1 k, hres]
      rwa [show (l + k - 1) + 1 = l + k by omega] at h
    have hw2 : w (i + 1) = w (l + k) :=
      modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := i + 1) (j1 := l + k)
        (by rw [hk]; exact hres2)
    have hw3 : w (l + k) = v2 := by
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
    rw [hyi, hw2, hw3, v5apply_p28, if_pos rfl, hddef, v5apply_p28, if_pos rfl]
  have hin : ∀ a : V3, (a, v1) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF →
      a = w (l + k - 2) := by
    intro a ha
    rw [deFFmem_p28 hFF] at ha
    obtain ⟨i, hai, hdi⟩ := ha
    have hwi2 : w (i + 1) = v1 := by
      by_cases hcon : w (i + 1) = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact hdv1 (hdval.trans hdi.symm)
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : (i + 1) % k = (l + k - 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) (l + k - 1) hs hbb (by rw [hwi2, hl1])
      rwa [hk] at h
    have hres2 : ((l + k - 1) + k - 1) % k = i % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h3 : (l + k - 2) % k = i % k := by
      rw [← hres2]
      rw [show (l + k - 1) + k - 1 = (l + k - 2) + k by omega, Nat.add_mod_right]
    have hwi : w i = w (l + k - 2) :=
      modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := i) (j1 := l + k - 2) (by rw [hk]; exact h3.symm)
    rw [hai, hwi, v5apply_p28, if_neg hwk2ne]
  have hsuccFF : ∀ y : V3, (v1, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = v2 := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = (l + k - 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j (l + k - 1) hs hbb (by rw [hj1, hl1])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + k) % k := by
      have h : (j + 1) % k = ((l + k - 1) + 1) % k := by
        rw [Nat.add_mod j 1 k, Nat.add_mod (l + k - 1) 1 k, hres]
      rwa [show (l + k - 1) + 1 = l + k by omega] at h
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + k) (by rw [hk]; exact hres2)
    have h2 : w (l + k) = v2 := by
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
    rw [← hj2, h, h2]
  have hpredFF : ∀ x : V3, (x, v1) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = w (l + k - 2) := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = (l + k - 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) (l + k - 1) hs hbb (by rw [hj2, hl1])
      rwa [hk] at h
    have hres2 : ((l + k - 1) + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h3 : (l + k - 2) % k = j % k := by
      rw [← hres2]
      rw [show (l + k - 1) + k - 1 = (l + k - 2) + k by omega, Nat.add_mod_right]
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := l + k - 2) (j1 := j) (by rw [hk]; exact h3)
    rw [h, hj1]
  have hrhoFF : rhoNode1 FF v1 = v2 := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      refine ⟨l + k - 1, ?_⟩
      show (w (l + k - 1), w ((l + k - 1) + 1)) = (v1, v2)
      rw [Prod.mk.injEq]
      refine ⟨hl1, ?_⟩
      rw [show (l + k - 1) + 1 = l + k by omega]
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
    · intro y hy
      exact hsuccFF y (by rwa [← hFF] at hy)
  have hepFF : epPair_p28 FF v1 = w (l + k - 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      refine ⟨l + k - 2, ?_⟩
      show (w (l + k - 2), w ((l + k - 2) + 1)) = (w (l + k - 2), v1)
      rw [Prod.mk.injEq]
      exact ⟨rfl, by rw [show (l + k - 2) + 1 = l + k - 1 by omega]; exact hl1⟩
    · intro a ha
      exact hpredFF a (by rwa [← hFF] at ha)
  have hrhoL : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v1 = d := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l + k - 1, ?_, ?_⟩
      · rw [hl1, v5apply_p28, if_neg hv12]
      · rw [show (l + k - 1) + 1 = l + k by omega]
        rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
          (by rw [hk, Nat.add_mod_right])]
        rw [hl, ← hddef]
    · intro y hy
      exact hout y hy
  have hepL : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v1 = w (l + k - 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l + k - 2, ?_, ?_⟩
      · rw [v5apply_p28, if_neg hwk2ne]
      · rw [show (l + k - 2) + 1 = l + k - 1 by omega, hl1, v5apply_p28, if_neg hv12]
    · intro a ha
      exact hin a ha
  rw [v5apply_p28 x1 x5 x2 v1 v2 v1 t, if_neg hv12, hrhoL, hepL, hrhoFF, hepFF]
  have hd2 : d = w5cD6_cB x1 x2 x5 t • v2 + w5cD6_cA x1 x2 x5 t • v1 := by
    rw [hd_eq]
    module
  rw [hd2]
  exact w5cD6_azim_shift_smul_fst_p28 v1 v2 (w (l + k - 2))
    (w5cD6_cB x1 x2 x5 t) (w5cD6_cA x1 x2 x5 t) hBpos

/-- HOL `V3_DEFOR_EQ_IN_FF_SUC_MK` (NUXCOEA.hl:2003). -/
theorem V3_DEFOR_EQ_IN_FF_SUC_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3,
      (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (w (l + 1), a') ∈ FF := by
  intro a'
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hw1ne : w (l + 1) ≠ v2 := by
    intro hcon
    have h : (l + 1) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    exact succModNe_p28 (i := l) (by omega) h
  have hw1pred : w (l + 1) ≠ w (l + k - 1) := by
    intro hcon
    have h0 : ((l + 1) + (k - 2)) % k = ((l + 1) + 0) % k := by
      rw [Nat.add_zero, show (l + 1) + (k - 2) = l + k - 1 by omega]
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) (l + k - 1) hs hbb hcon
      rw [hk] at hh
      exact hh.symm
    have h2 : (k - 2) ≡ 0 [MOD k] := Nat.ModEq.add_left_cancel' (l + 1) h0
    have h3 : (k - 2) % k = 0 := by
      have h2' : (k - 2) % k = 0 % k := h2
      simpa using h2'
    rw [Nat.mod_eq_of_lt (by omega : k - 2 < k)] at h3
    omega
  have hw1V : w (l + 1) ∈ V := by
    rw [← hV]
    exact ⟨l + 1, rfl⟩
  rw [v5apply_p28 x1 x5 x2 v1 v2 (w (l + 1)) t, if_neg hw1ne]
  exact w5cD6_eqInFF_out_p28 s w k l v1 v2 x1 x2 x5 a e t FF V hk3 hk hs hm hl
    h1 h2 h5 hnc hx1 hx2 hx5 ha he het hni hte hFF hV (w (l + 1)) a' hw1ne hw1pred hw1V

/-- HOL `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM` (NUXCOEA.hl:2116). -/
theorem V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t) =
      v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hw1ne : w (l + 1) ≠ v2 := by
    intro hcon
    have h : (l + 1) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    exact succModNe_p28 (i := l) (by omega) h
  have hw1pred : w (l + 1) ≠ w (l + k - 1) := by
    intro hcon
    have h0 : ((l + 1) + (k - 2)) % k = ((l + 1) + 0) % k := by
      rw [Nat.add_zero, show (l + 1) + (k - 2) = l + k - 1 by omega]
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) (l + k - 1) hs hbb hcon
      rw [hk] at hh
      exact hh.symm
    have h2 : (k - 2) ≡ 0 [MOD k] := Nat.ModEq.add_left_cancel' (l + 1) h0
    have h3 : (k - 2) % k = 0 := by
      have h2' : (k - 2) % k = 0 % k := h2
      simpa using h2'
    rw [Nat.mod_eq_of_lt (by omega : k - 2 < k)] at h3
    omega
  have hw1V : w (l + 1) ∈ V := by
    rw [← hV]
    exact ⟨l + 1, rfl⟩
  have hdval : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [v5apply_p28, if_pos rfl]
  rw [v5apply_p28 x1 x5 x2 v1 v2 (w (l + 1)) t, if_neg hw1ne]
  refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
  · rw [deFFmem_p28 hFF]
    refine ⟨l, ?_, ?_⟩
    · rw [hl]
      exact hdval.symm
    · rw [v5apply_p28, if_neg hw1ne]
  · intro a ha
    rw [deFFmem_p28 hFF] at ha
    obtain ⟨i, hai, hdi⟩ := ha
    have hwi2 : w (i + 1) = w (l + 1) := by
      by_cases hcon : w (i + 1) = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact (hni t (l + 1) ⟨het, hte, succModNe_p28 (i := l) (by omega)⟩) hdi.symm
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : (i + 1) % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) (l + 1) hs hbb (by rw [hwi2])
      rwa [hk] at h
    have hres2 : i % k = l % k := Nat.ModEq.add_right_cancel' 1 hres
    have hwi : w i = v2 := by
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := i) (j1 := l) (by rw [hk]; exact hres2)
      rwa [hl] at h
    rw [hai, hwi, v5apply_p28, if_pos rfl]

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_SUC_MK` (NUXCOEA.hl:2201). -/
theorem DEFORMATION_AZIM_V3_DEFOR_SUC_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t)) =
      azim 0 (w (l + 1)) (rhoNode1 FF (w (l + 1))) (epPair_p28 FF (w (l + 1))) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  have hidx : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  have hncPW : ¬ Collinear3 0 (w (l + 1)) v1 := by
    have h := hnc
    rw [hidx, hl1] at h
    exact h
  have hncPW' : ¬ Collinear3 0 v1 (w (l + 1)) := by
    intro hc
    apply hncPW
    have e : ({0, v1, w (l + 1)} : Set V3) = ({0, w (l + 1), v1} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    show Collinear ℝ ({0, w (l + 1), v1} : Set V3)
    rw [← e]
    exact hc
  obtain ⟨h0w1, h0v1, hw1v1⟩ := w5cD6_ne_of_not_collinear3_p28 hncPW
  have haff' : v2 ∈ affGt {0} {w (l + 1), v1} := by
    have h := haff
    rw [hidx, hl1, hl] at h
    exact h
  obtain ⟨r0, s0, hr0, hs0, hcone⟩ : ∃ r0 s0 : ℝ, 0 < r0 ∧ 0 < s0 ∧
      v2 = r0 • w (l + 1) + s0 • v1 := by
    obtain ⟨f, hfin, hsum, hpos, hone⟩ := haff'
    rw [sum_insert_pair_v hfin h0w1 h0v1 hw1v1] at hsum
    exact ⟨f (w (l + 1)), f v1, hpos (w (l + 1)) (by simp), hpos v1 (by simp),
      by rw [hsum]; module⟩
  obtain ⟨ec, hec, hpropc⟩ := w5cD6_cone_coeff_pos_p28 x1 x2 x5 s0 h1 h2 h5 hs0 hup
  refine ⟨min e0 ec, lt_min he0 hec, ?_⟩
  rintro t ⟨ht1, ht2⟩
  have ht_e0 : -e0 < t ∧ t < e0 :=
    ⟨by linarith [min_le_left e0 ec], by linarith [min_le_left e0 ec]⟩
  have ht_ec : -ec < t ∧ t < ec :=
    ⟨by linarith [min_le_right e0 ec], by linarith [min_le_right e0 ec]⟩
  have hBpos : 0 < w5cD6_cB x1 x2 x5 t :=
    w5cD6_cB_pos x1 x2 x5 t (hprop0 t ht_e0) hup
  set d : V3 := v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t with hddef
  have hdval : d = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [hddef, v5apply_p28, if_pos rfl]
  have hd_eq : d = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
    rw [hddef]
    exact w5cD6_dt_split_p28 v1 v2 x1 x2 x5 t h1 hx1 hx2 hx5
  have hdform : d = (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0) • v1
      + (w5cD6_cB x1 x2 x5 t * r0) • w (l + 1) := by
    rw [hd_eq, hcone]
    module
  have hdneP : d ≠ w (l + 1) := by
    intro hcon
    have hsum : (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0) • v1
        + ((w5cD6_cB x1 x2 x5 t * r0) - 1) • w (l + 1) = 0 := by
      have h2 : (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0) • v1
          + ((w5cD6_cB x1 x2 x5 t * r0) - 1) • w (l + 1)
          = (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0) • v1
            + (w5cD6_cB x1 x2 x5 t * r0) • w (l + 1) - w (l + 1) := by
        module
      rw [h2, ← hdform, hcon]
      module
    have hind := w5cD6_indep_of_not_collinear3_p28 (u := v1) (v := w (l + 1)) hncPW' hsum
    have hpos := hpropc t ht_ec
    linarith [hind.1]
  have hw1ne : w (l + 1) ≠ v2 := by
    intro hcon
    have h : (l + 1) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    exact succModNe_p28 (i := l) (by omega) h
  have hw2ne : w (l + 2) ≠ v2 := by
    intro hcon
    have h : (l + 2) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 2) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    have h2 : (2 : ℕ) ≡ 0 [MOD k] := by
      have h' : (l + 2) ≡ (l + 0) [MOD k] := by
        show (l + 2) % k = (l + 0) % k
        rw [Nat.add_zero]
        exact h
      exact Nat.ModEq.add_left_cancel' l h'
    have h2' : 2 % k = 0 % k := h2
    have h3 : 2 % k = 0 := by simpa using h2'
    rw [Nat.mod_eq_of_lt (by omega : 2 < k)] at h3
    omega
  have hsucc2 : ∀ y : V3, (w (l + 1), y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = w (l + 2) := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j (l + 1) hs hbb (by rw [hj1])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + 2) % k := by
      have h : (j + 1) % k = ((l + 1) + 1) % k := by
        rw [Nat.add_mod j 1 k, Nat.add_mod (l + 1) 1 k, hres]
      rwa [show l + 1 + 1 = l + 2 by omega] at h
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + 2) (by rw [hk]; exact hres2)
    rw [← hj2, h]
  have hpred2 : ∀ x : V3, (x, w (l + 1)) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = v2 := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) (l + 1) hs hbb (by rw [hj2])
      rwa [hk] at h
    have hres2 : j % k = l % k := Nat.ModEq.add_right_cancel' 1 hres
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j) (j1 := l) (by rw [hk]; exact hres2)
    rw [← hj1, h, hl]
  have hout : ∀ y : V3, (w (l + 1), y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF →
      y = w (l + 2) := by
    intro y hy
    rw [deFFmem_p28 hFF] at hy
    obtain ⟨i, hdi, hyi⟩ := hy
    have hwi2 : w i = w (l + 1) := by
      by_cases hcon : w i = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact hdneP (hdval.trans hdi.symm)
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : i % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w i (l + 1) hs hbb (by rw [hwi2])
      rwa [hk] at h
    have hres2 : (i + 1) % k = (l + 2) % k := by
      have h : (i + 1) % k = ((l + 1) + 1) % k := by
        rw [Nat.add_mod i 1 k, Nat.add_mod (l + 1) 1 k, hres]
      rwa [show l + 1 + 1 = l + 2 by omega] at h
    have hw2 : w (i + 1) = w (l + 2) :=
      modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := i + 1) (j1 := l + 2) (by rw [hk]; exact hres2)
    rw [hyi, hw2, v5apply_p28, if_neg hw2ne]
  have hin : ∀ a : V3, (a, w (l + 1)) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → a = d := by
    intro a ha
    rw [deFFmem_p28 hFF] at ha
    obtain ⟨i, hai, hdi⟩ := ha
    have hwi2 : w (i + 1) = w (l + 1) := by
      by_cases hcon : w (i + 1) = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact hdneP (hdval.trans hdi.symm)
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : (i + 1) % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) (l + 1) hs hbb (by rw [hwi2])
      rwa [hk] at h
    have hres2 : i % k = l % k := Nat.ModEq.add_right_cancel' 1 hres
    have hwi : w i = v2 := by
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := i) (j1 := l) (by rw [hk]; exact hres2)
      rwa [hl] at h
    rw [hai, hwi, v5apply_p28, if_pos rfl]
    exact hdval.symm
  have hrhoFF : rhoNode1 FF (w (l + 1)) = w (l + 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      exact ⟨l + 1, by rw [Prod.mk.injEq]; exact ⟨rfl, by rw [show l + 1 + 1 = l + 2 by omega]⟩⟩
    · intro y hy
      exact hsucc2 y (by rwa [← hFF] at hy)
  have hepFF : epPair_p28 FF (w (l + 1)) = v2 := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      exact ⟨l, by rw [Prod.mk.injEq]; exact ⟨hl, rfl⟩⟩
    · intro a ha
      exact hpred2 a (by rwa [← hFF] at ha)
  have hrhoL : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) (w (l + 1)) = w (l + 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l + 1, ?_, ?_⟩
      · rw [v5apply_p28, if_neg hw1ne]
      · rw [show l + 1 + 1 = l + 2 by omega, v5apply_p28, if_neg hw2ne]
    · intro y hy
      exact hout y hy
  have hepL : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) (w (l + 1)) = d := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l, ?_, ?_⟩
      · rw [hl, ← hddef]
      · rw [v5apply_p28, if_neg hw1ne]
    · intro a ha
      exact hin a ha
  rw [v5apply_p28 x1 x5 x2 v1 v2 (w (l + 1)) t, if_neg hw1ne, hrhoL, hepL, hrhoFF, hepFF]
  rw [hdform]
  rw [w5cD6_azim_shift_smul_snd_p28 (w (l + 1)) (w (l + 2)) v1
    (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * s0)
    (w5cD6_cB x1 x2 x5 t * r0) (hpropc t ht_ec)]
  rw [hcone, show r0 • w (l + 1) + s0 • v1 = s0 • v1 + r0 • w (l + 1) by module]
  rw [w5cD6_azim_shift_smul_snd_p28 (w (l + 1)) (w (l + 2)) v1 s0 r0 hs0]

/-- HOL `V3_DEFOR_EQ_IN_FF_NOT_MK` (NUXCOEA.hl:2344). -/
theorem V3_DEFOR_EQ_IN_FF_NOT_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) (hv1 : v ≠ v1) (hv2 : v ≠ v2) (hvs : v ≠ w (l + 1))
    (hvV : v ∈ V) :
    ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (v, a') ∈ FF := by
  intro a'
  rw [v5apply_p28 x1 x5 x2 v1 v2 v t, if_neg hv2]
  exact w5cD6_eqInFF_out_p28 s w k l v1 v2 x1 x2 x5 a e t FF V hk3 hk hs hm hl
    h1 h2 h5 hnc hx1 hx2 hx5 ha he het hni hte hFF hV v a' hv2
    (fun hc => hv1 (hc.trans hl1)) hvV

/-- HOL `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM` (NUXCOEA.hl:2452). -/
theorem V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) (hv1 : v ≠ v1) (hv2 : v ≠ v2) (hvs : v ≠ w (l + 1))
    (hvV : v ∈ V) :
    ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (a', v) ∈ FF := by
  intro a'
  rw [v5apply_p28 x1 x5 x2 v1 v2 v t, if_neg hv2]
  exact w5cD6_eqInFF_in_p28 s w k l v1 v2 x1 x2 x5 a e t FF V hk3 hk hs hm hl
    h1 h2 h5 hnc hx1 hx2 hx5 ha he het hni hte hFF hV a' v hv2 hvs hvV

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_NOT_MK` (NUXCOEA.hl:2560). -/
theorem DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ≠ v1 ∧ v ≠ v2 ∧ v ≠ w (l + 1) ∧
        v ∈ V →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
      azim 0 v (rhoNode1 FF v) (epPair_p28 FF v) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 hx5
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  obtain ⟨ev, hev, hpropv⟩ := DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28 s w k l
    v1 v2 x1 x2 x5 (-1) hk3 hk hs hm hl hl1 hx1 hx2 hx5 rfl
  refine ⟨min e0 ev, lt_min he0 hev, ?_⟩
  rintro t v ⟨ht1, ht2, hvne1, hvne2, hvneW, hvV⟩
  have ht_e0 : -e0 < t ∧ t < e0 :=
    ⟨by linarith [min_le_left e0 ev], by linarith [min_le_left e0 ev]⟩
  have ht_ev : -ev < t ∧ t < ev :=
    ⟨by linarith [min_le_right e0 ev], by linarith [min_le_right e0 ev]⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hvid : ∀ u : V3, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u 0 = u := by
      intro u
      rw [v5apply_p28 x1 x5 x2 v1 v2 u 0]
      by_cases hu : u = v2
      · rw [if_pos hu, hu, sub_zero]
        exact deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
      · exact if_neg hu
    have hFF0 : deformedFF_p28 x1 x5 x2 v1 v2 0 FF = FF := by
      rw [deformedFF_p28]
      have hid : (fun uv : V3 × V3 => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 0,
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 0)) = id := by
        funext uv
        simp only [id, hvid]
      rw [hid, Set.image_id]
    rw [hvid v, hFF0]
  · have hdv2 : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ v2 := by
      intro hcon
      have hde : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) = v2 - v1 :=
        eq_sub_of_add_eq hcon
      have hnorm := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup (le_of_lt (hprop0 t ht_e0))
        hx1 hx2 hx5).1
      rw [hde, hx5] at hnorm
      exact ht0 (by linarith)
    have hdall : ∀ i : ℕ, v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ w i := by
      intro i hcon
      have hwi : w (i % k) = w i := by
        apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
        rw [hk, Nat.mod_mod]
      rw [← hwi] at hcon
      by_cases hres : (i % k) % k = l % k
      · have hwv : w (i % k) = v2 := by
          have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := i % k) (j1 := l) (by rw [hk]; exact hres)
          rwa [hl] at h
        rw [hwv] at hcon
        exact hdv2 hcon
      · exact hpropv t (i % k) ⟨by linarith, by linarith, hres⟩ hcon
    have hV' : ∀ u : V3, u ∈ V → ∃ j : ℕ, w j = u := by
      intro u hu
      have hmem : u ∈ Set.range w := by rw [hV]; exact hu
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj⟩
    have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
        x = w (l + k - 1) := by
      intro x hx
      obtain ⟨j, hj⟩ := hx
      rw [Prod.mk.injEq] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hres : (j + 1) % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
        rwa [hk] at h
      have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
      rw [h, hj1]
    have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
        y = w (l + 1) := by
      intro y hy
      obtain ⟨j, hj⟩ := hy
      rw [Prod.mk.injEq] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hres : j % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
        rwa [hk] at h
      have hres2 : (j + 1) % k = (l + 1) % k := by
        rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
      rw [← hj2, h]
    have hmem1 : ∀ u y : V3, u ≠ v2 → u ≠ w (l + k - 1) → u ∈ V →
        ((u, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (u, y) ∈ FF) := by
      intro u y hu2 huep huV
      constructor
      · intro hmem
        rw [deFFmem_p28 hFF] at hmem
        obtain ⟨i, hu, hy⟩ := hmem
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hu
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hy
        by_cases hwi : w i = v2
        · rw [if_pos hwi] at hu
          obtain ⟨jj, hj⟩ := hV' u huV
          exact absurd (hu.symm.trans hj.symm) (hdall jj)
        · rw [if_neg hwi] at hu
          by_cases hw2 : w (i + 1) = v2
          · rw [if_pos hw2] at hy
            have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (u, v2)
              rw [Prod.mk.injEq]
              exact ⟨hu.symm, hw2⟩
            exact absurd (hpred u hpair) huep
          · rw [if_neg hw2] at hy
            rw [← hFF]
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (u, y)
            rw [Prod.mk.injEq]
            exact ⟨hu.symm, hy.symm⟩
      · intro hmem
        have hmem' : (u, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          rw [hFF]; exact hmem
        obtain ⟨i, hi⟩ := hmem'
        rw [Prod.mk.injEq] at hi
        obtain ⟨hi1, hi2⟩ := hi
        rw [deFFmem_p28 hFF]
        refine ⟨i, ?_, ?_⟩
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t, if_neg (by rw [hi1]; exact hu2)]
          exact hi1.symm
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t]
          by_cases hw2 : w (i + 1) = v2
          · exfalso
            have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (u, v2)
              rw [Prod.mk.injEq]
              exact ⟨hi1, hw2⟩
            exact huep (hpred u hpair)
          · rw [if_neg hw2]
            exact hi2.symm
    have hmem2 : ∀ y u : V3, u ≠ v2 → u ≠ w (l + 1) → u ∈ V →
        ((y, u) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (y, u) ∈ FF) := by
      intro y u hu2 huW huV
      obtain ⟨jj, hj⟩ := hV' u huV
      constructor
      · intro hmem
        rw [deFFmem_p28 hFF] at hmem
        obtain ⟨i, hy, hu⟩ := hmem
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hy
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hu
        by_cases hw2 : w (i + 1) = v2
        · rw [if_pos hw2] at hu
          exact absurd (hu.symm.trans hj.symm) (hdall jj)
        · rw [if_neg hw2] at hu
          by_cases hwi : w i = v2
          · rw [if_pos hwi] at hy
            have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (v2, u)
              rw [Prod.mk.injEq]
              exact ⟨hwi, hu.symm⟩
            exact absurd (hsucc u hpair) huW
          · rw [if_neg hwi] at hy
            rw [← hFF]
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (y, u)
            rw [Prod.mk.injEq]
            exact ⟨hy.symm, hu.symm⟩
      · intro hmem
        have hmem' : (y, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          rw [hFF]; exact hmem
        obtain ⟨i, hi⟩ := hmem'
        rw [Prod.mk.injEq] at hi
        obtain ⟨hi1, hi2⟩ := hi
        rw [deFFmem_p28 hFF]
        refine ⟨i, ?_, ?_⟩
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t]
          by_cases hwi : w i = v2
          · exfalso
            have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (v2, u)
              rw [Prod.mk.injEq]
              exact ⟨hwi, hi2⟩
            exact absurd (hsucc u hpair) huW
          · rw [if_neg hwi]
            exact hi1.symm
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t]
          rw [if_neg (by rw [hi2]; exact hu2)]
          exact hi2.symm
    have hrho : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v = rhoNode1 FF v := by
      simp only [rhoNode1]
      rw [funext fun y => propext (hmem1 v y hvne2 (fun hc => hvne1 (hc.trans hl1)) hvV)]
    have hep : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v = epPair_p28 FF v := by
      simp only [epPair_p28]
      rw [funext fun y => propext (hmem2 y v hvne2 hvneW hvV)]
    rw [v5apply_p28 x1 x5 x2 v1 v2 v t, if_neg hvne2, hrho, hep]

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK` (NUXCOEA.hl:2664). -/
theorem DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
      azim 0 v (rhoNode1 FF v) (epPair_p28 FF v) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨eA, heA, hA⟩ := DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1)
    FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl hFF hV
  obtain ⟨eB, heB, hB⟩ := DEFORMATION_AZIM_V3_DEFOR_SUB_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1)
    FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl hFF hV
  obtain ⟨eC, heC, hC⟩ := DEFORMATION_AZIM_V3_DEFOR_SUC_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1)
    FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl hFF hV
  obtain ⟨eD, heD, hD⟩ := DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1)
    FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl hFF hV
  refine ⟨min (min (min eA eB) eC) eD, lt_min (lt_min (lt_min heA heB) heC) heD, ?_⟩
  rintro t v ⟨ht1, ht2, hvV⟩
  have hleA : min (min (min eA eB) eC) eD ≤ eA :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hleB : min (min (min eA eB) eC) eD ≤ eB :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hleC : min (min (min eA eB) eC) eD ≤ eC :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hleD : min (min (min eA eB) eC) eD ≤ eD := min_le_right _ _
  have hvr : v ∈ Set.range w := by rw [hV]; exact hvV
  obtain ⟨j0, hj0⟩ := hvr
  by_cases h2 : j0 % k = l % k
  · have hv2 : v = v2 := by
      rw [← hj0]
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := j0) (j1 := l) (by rw [hk]; exact h2)
      rw [h, hl]
    rw [hv2]
    exact hA t ⟨by linarith, by linarith⟩
  · by_cases h1c : j0 % k = (l + 1) % k
    · have hvS : v = w (l + 1) := by
        rw [← hj0]
        exact modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := j0) (j1 := l + 1) (by rw [hk]; exact h1c)
      rw [hvS]
      exact hC t ⟨by linarith, by linarith⟩
    · by_cases hEc : j0 % k = (l + k - 1) % k
      · have hv1 : v = v1 := by
          rw [← hj0]
          rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := j0) (j1 := l + k - 1) (by rw [hk]; exact hEc)]
          exact hl1
        rw [hv1]
        exact hB t ⟨by linarith, by linarith⟩
      · have hvne2 : v ≠ v2 := by
          intro hcon
          have h := W_IN_BB_FUN_EQ_p28 s w j0 l hs hbb (by rw [hj0, hcon, hl])
          rw [hk] at h
          exact h2 h
        have hvne1 : v ≠ v1 := by
          intro hcon
          have h := W_IN_BB_FUN_EQ_p28 s w j0 (l + k - 1) hs hbb (by rw [hj0, hcon, hl1])
          rw [hk] at h
          exact hEc h
        have hvneS : v ≠ w (l + 1) := by
          intro hcon
          have h := W_IN_BB_FUN_EQ_p28 s w j0 (l + 1) hs hbb (by rw [hj0, hcon])
          rw [hk] at h
          exact h1c h
        exact hD t v ⟨by linarith, by linarith, hvne1, hvne2, hvneS, hvV⟩

/-- HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK` (NUXCOEA.hl:2741). -/
theorem DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28 (s : ScsV39) (k : ℕ)
    (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
    (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
      interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) = interiorAngle1 0 FF v := by
  obtain ⟨ε, hε, h⟩ := DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28 s k w l j v1 v2 x1 x2 x5 a
    FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 ha hFF hV
  exact ⟨ε, hε, fun t v ht => h t v ht⟩

/-- HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK` (NUXCOEA.hl:2776). -/
theorem DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28 (s : ScsV39) (k : ℕ)
    (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
    (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V ∧
        interiorAngle1 0 FF v = Real.pi →
      interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ≤ Real.pi := by
  obtain ⟨ε, hε, h⟩ := DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28 s k w l j v1 v2
    x1 x2 x5 a FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2
    hx5 ha hFF hV
  exact ⟨ε, hε, fun t v ht => by
    rw [h t v ⟨ht.1, ht.2.1, ht.2.2.1⟩, ht.2.2.2]⟩

/-- HOL `V3_DEFOR_DEFORMATION_V5` (NUXCOEA.hl:2820). -/
theorem V3_DEFOR_DEFORMATION_V5_p28 (v1 v2 : V3) (x1 x2 x5 : ℝ) (V : Set V3)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) :
    ∃ ε : ℝ, 0 < ε ∧ Deformation (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2) V (-ε) ε := by
  have hnc' : ¬ Collinear ℝ ({0, -v1, v2 - v1} : Set V3) :=
    fun h => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).mp h)
  have hx1' : ‖-v1‖ ^ 2 = x1 := by rw [norm_neg]; exact hx1
  have hx6' : ‖(-v1) - (v2 - v1)‖ ^ 2 = x2 := by
    rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2
  obtain ⟨e, he, hdef⟩ :=
    V3_DEFOR_DEFORMATION_p34 (-v1) (v2 - v1) ((fun v => v - v1) '' V) x1 x5 1 1 x2 (-1)
      h1 h5 one_pos one_pos h2 hnc' hx1' hx5 hx6' rfl
  obtain ⟨h0mem, hcont, hid⟩ := hdef
  refine ⟨e, he, ?_⟩
  rw [Deformation]
  refine ⟨h0mem, ?_, ?_⟩
  · intro v hv r hr
    have hv' : v - v1 ∈ (fun v => v - v1) '' V := ⟨v, hv, rfl⟩
    exact (hcont (v - v1) hv' r hr).add_const v1
  · intro v hv
    have hv' : v - v1 ∈ (fun v => v - v1) '' V := ⟨v, hv, rfl⟩
    have h := hid (v - v1) hv'
    show v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (v - v1) 0 + v1 = v
    rw [show v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (v - v1) 0 = v - v1 from h]
    abel


/-! ### W8 private helpers for the downstream assembly -/

/-- `setSum` congruence for a finite index set. -/
private theorem w5cD6_setSum_congr_p28 {S : Set ℕ} (hS : S.Finite) {f g : ℕ → ℝ}
    (h : ∀ i ∈ S, f i = g i) : setSum S f = setSum S g := by
  unfold setSum
  rw [dif_pos hS, dif_pos hS]
  exact Finset.sum_congr rfl fun i hi => h i (hS.mem_toFinset.mp hi)

/-- The re-centred deformation fixes every point except the moving vertex
(general coefficient `a`). -/
private theorem w5cD6_v5apply_gen_p28 (a x1 x5 x2 : ℝ) (v1 v2 v : V3) (t : ℝ) :
    v3DeforV5_p28 a x1 x5 x2 v1 v2 v t =
      if v = v2 then v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      else v := by
  by_cases hv : v = v2
  · subst hv
    simp [v3DeforV5_p28, v3DeforV4_p28]
  · rw [if_neg hv]
    simp only [v3DeforV5_p28, v3DeforV4_p28,
      if_neg (fun hcon : v - v1 = v2 - v1 => hv (by
        have h2 := congrArg (fun z : V3 => z + v1) hcon
        simpa using h2)),
      sub_add_cancel]

/-- The edge range of a `k`-periodic quasi-injective polygon has exactly `k`
elements. -/
private theorem w5cD6_card_ff_p28 (s : ScsV39) (w : ℕ → V3) (k : ℕ) (hk : s.k = k)
    (hk3 : 3 < k) (hs : isScsV39 s) (hbb : BBsV39 s w) :
    Nat.card (Set.range fun i : ℕ => (w i, w (i + 1))) = k := by
  have hk0 : 0 < s.k := by have := hs.2.1; omega
  have hper : Periodic w s.k := hbb.2.1
  set g : ℕ → V3 × V3 := fun i => (w i, w (i + 1)) with hg
  have hmods : ∀ i : ℕ, g (i % s.k) = g i := by
    intro i
    have h1 : w (i % s.k) = w i :=
      (modPeriodic_p28 hk0 hper (j := i) (j1 := i % s.k) (by rw [Nat.mod_mod])).symm
    have h2 : w (i % s.k + 1) = w (i + 1) := by
      refine (modPeriodic_p28 hk0 hper (j := i + 1) (j1 := i % s.k + 1) ?_).symm
      rw [Nat.add_mod i 1 (s.k), Nat.mod_eq_of_lt (by have := hs.2.1; omega : 1 < s.k)]
    simp only [hg, h1, h2]
  have hrange : Set.range g = g '' {i : ℕ | i < k} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i % s.k, ?_, hmods i⟩
      have hlt := Nat.mod_lt i hk0
      simpa [hk] using hlt
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  have hinj : Set.InjOn g {i : ℕ | i < k} := by
    intro i hi j hj he
    simp only [hg, Prod.mk.injEq] at he
    have h := W_IN_BB_FUN_EQ_p28 s w i j hs hbb he.1
    rw [hk] at h
    have hi' : i % k = i := Nat.mod_eq_of_lt hi
    have hj' : j % k = j := Nat.mod_eq_of_lt hj
    simpa [hi', hj'] using h
  rw [hrange, Nat.card_image_of_injOn hinj]
  simpa using Nat.card_Iio k


/-! ### W8 private bridge: LA1 `ConvexLocalFan` → LA2 `convexLocalFan_p2`
(verbatim `la37g5_*` kit of LocalAuto37, needed for the lunar-plane lemma). -/

private theorem w5cD6_hedge_p28 {V : Set V3} {E : Set (Set V3)}
    (h2reg : ∀ u ∈ V, (ee u E).ncard = 2) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  have h2 : (ee v E).ncard = 2 := h2reg v hv
  have hne : (ee v E) ≠ ∅ := by
    intro hE
    rw [hE, Set.ncard_empty] at h2
    omega
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact ⟨w, hw⟩

private theorem w5cD6_ffSubDart_p28 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : LocalFan V E FF) : FF ⊆ Fan.dart1OfFan V E := by
  obtain ⟨-, -, -, -, -, hsub, -⟩ := localFan_data hlf
  exact hsub

private theorem w5cD6_clf2_p28 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : ConvexLocalFan V E FF) : convexLocalFan_p2 V E FF := by
  obtain ⟨hlf, hcvx⟩ := h
  have hcopy := hlf
  obtain ⟨hfan, -, -, -, -, h2reg⟩ := hcopy
  have hlf2 := localFan_p2.of_LocalFan_noIso hlf (w5cD6_hedge_p28 h2reg)
  have hsub := w5cD6_ffSubDart_p28 hlf
  refine ⟨hlf2, ?_⟩
  intro d hd
  refine ⟨?_, ?_⟩
  · have hb : azimInFan d E = azimInFan_p3 d E :=
      azimInFan_eq_azimInFan_p3 hfan (hsub hd)
    show azimInFan_p2 d E ≤ Real.pi
    rw [show azimInFan_p2 d E = azimInFan_p3 d E from rfl, ← hb]
    exact (hcvx d hd).1
  · show V ⊆ wedgeInFanGe_p2 d E
    rw [show wedgeInFanGe_p2 d E = wedgeInFanGe_p3 d E from rfl,
      ← wedgeInFanGe_eq_wedgeInFanGe_p3 hfan (hsub hd)]
    exact (hcvx d hd).2


private theorem w5cD6_rho_succ8_p28 (s : ScsV39) (w : ℕ → V3) (k j : ℕ) (hk : s.k = k)
    (hk3 : 3 < k) (hs : isScsV39 s) (hbb : BBsV39 s w) (y : V3)
    (hy : (w j, y) ∈ Set.range fun i : ℕ => (w i, w (i + 1))) : y = w (j + 1) := by
  obtain ⟨i, hi⟩ := hy
  rw [Prod.mk.injEq] at hi
  obtain ⟨hi1, hi2⟩ := hi
  have hres : i % k = j % k := by
    have h := W_IN_BB_FUN_EQ_p28 s w i j hs hbb hi1
    rwa [hk] at h
  have hres2 : (i + 1) % k = (j + 1) % k := by
    have h1 : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    have h2 : (j + 1) % k = (j % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [h1, h2, hres]
  have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
    (j := i + 1) (j1 := j + 1) (by rw [hk]; exact hres2)
  rw [← hi2, h]

private theorem w5cD6_pred8_p28 (s : ScsV39) (w : ℕ → V3) (k j : ℕ) (hk : s.k = k)
    (hk3 : 3 < k) (hs : isScsV39 s) (hbb : BBsV39 s w) (x : V3)
    (hx : (x, w j) ∈ Set.range fun i : ℕ => (w i, w (i + 1))) : x = w (j + k - 1) := by
  obtain ⟨i, hi⟩ := hx
  rw [Prod.mk.injEq] at hi
  obtain ⟨hi1, hi2⟩ := hi
  have hres : (i + 1) % k = j % k := by
    have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) j hs hbb hi2
    rwa [hk] at h
  have hres2 : (j + k - 1) % k = i % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
  have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
    (j := j + k - 1) (j1 := i) (by rw [hk]; exact hres2)
  rw [← hi1, h]

/-- HOL `DEFORMATION_LUNAR_AFFINE_HULL_MK` (NUXCOEA.hl:2929). -/
theorem DEFORMATION_LUNAR_AFFINE_HULL_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (v w1 : V3) (x1 x2 x5 a : ℝ) (E : Set (Set V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) (hv : v ≠ v2) (hw1 : w1 ≠ v2)
    (hE : (Set.range fun i : ℕ => {w i, w (i + 1)}) = E) (hlun : Lunar v w1 V E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, t ∈ Set.Ioo (-ε) ε →
      v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ∈ affineSpan ℝ ({0, v, w1, v2} : Set V3) := by

  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5 hk
    hs hm hk3 hl hl1 hx1 hx2 hx5
  have hclf0 : ConvexLocalFan V E FF := by
    have h := BBS_IMP_CONVEX_LOCAL_FAN_p34 s k w hk3 hk hbb
    rwa [hV, hE, hFF] at h
  have hlun2 : lunar_p2 v w1 V E := hlun
  obtain ⟨-, hsec⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI (w5cD6_clf2_p28 hclf0) hlun2
  have hv2V : v2 ∈ V := by rw [← hV]; exact ⟨l, hl⟩
  have hv2not : v2 ∉ ({v, w1} : Set V3) := by
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · exact hv h.symm
    · exact hw1 h.symm
  obtain ⟨-, hrho, hivs⟩ := hsec v2 ⟨hv2V, hv2not⟩
  have hrhoeq : rhoNode1_p2 FF v2 = w (l + 1) := by
    refine w5cD6_epsilon_eq_of_unique_p28 (a := w (l + 1)) ?_ ?_
    · rw [← hFF]
      exact ⟨l, by show (w l, w (l + 1)) = (v2, w (l + 1)); rw [hl]⟩
    · intro y hy
      rw [← hFF, ← hl] at hy
      exact w5cD6_rho_succ8_p28 s w k l hk hk3 hs hbb y hy
  have hiveq : ivsRhoNode1_p2 FF v2 = v1 := by
    rw [← hl1]
    refine w5cD6_epsilon_eq_of_unique_p28 (a := w (l + k - 1)) ?_ ?_
    · rw [← hFF]
      refine ⟨l + k - 1, ?_⟩
      show (w (l + k - 1), w (l + k - 1 + 1)) = (w (l + k - 1), v2)
      rw [show l + k - 1 + 1 = l + k by omega, ← hk, hbb.2.1 l, hl]
    · intro x hx
      rw [← hFF, ← hl] at hx
      exact w5cD6_pred8_p28 s w k l hk hk3 hs hbb x hx
  have hsubmem : ({v2, v, w1} : Set V3) ⊆ ({0, v, w1, v2} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  have hmem_v1 : v1 ∈ (affineSpan ℝ ({0, v, w1, v2} : Set V3) : Set V3) := by
    have h := hivs
    rw [hiveq] at h
    exact affineSpan_mono ℝ hsubmem h
  have hmem_w : w (l + 1) ∈ (affineSpan ℝ ({0, v, w1, v2} : Set V3) : Set V3) := by
    have h := hrho
    rw [hrhoeq] at h
    exact affineSpan_mono ℝ hsubmem h
  have hmem_v1' : v1 ∈ Submodule.span ℝ ({v, w1, v2} : Set V3) := by
    have h := hmem_v1
    rwa [affineSpan_insert_zero] at h
  have hmem_w' : w (l + 1) ∈ Submodule.span ℝ ({v, w1, v2} : Set V3) := by
    have h := hmem_w
    rwa [affineSpan_insert_zero] at h
  have hlk : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  have hncw : ¬ Collinear ℝ ({0, v1, w (l + 1)} : Set V3) := by
    intro hc
    apply hnc
    have e : ({0, v1, w (l + 1)} : Set V3) = ({0, w (l + 1), w (l + k - 1)} : Set V3) := by
      rw [← hl1]
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e] at hc
    simpa [hlk] using hc
  have haff' : v2 ∈ affGt {0} {v1, w (l + 1)} := by
    have h := haff
    rw [hl] at h
    rw [show w (l + (s.k - 1)) = w (l + k - 1) by rw [hlk]] at h
    rw [show ({w (l + 1), w (l + k - 1)} : Set V3) = ({v1, w (l + 1)} : Set V3) by
      rw [← hl1]
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto] at h
    exact h
  obtain ⟨e2, he2, hprop2⟩ := V3_DEFOR_IN_AFF_GT_V1_MK_p28 v1 v2 (w (l + 1)) x1 x2 x5 (-1)
    h1 h2 h5 hnch hx1 hx2 hx5 rfl hncw haff'
  refine ⟨e2, he2, fun t ht => ?_⟩
  rw [v5apply_p28 x1 x5 x2 v1 v2 v2 t, if_pos rfl]
  have hd : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      ∈ affGt {0} {v1, w (l + 1)} := hprop2 t ⟨ht.1, ht.2⟩
  have hspan : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      ∈ Submodule.span ℝ ({v1, w (l + 1)} : Set V3) := by
    obtain ⟨f, hfin, hvsum, -, -⟩ := hd
    rw [hvsum]
    refine Submodule.sum_mem _ ?_
    intro u hu
    have humem : u ∈ (({0} : Set V3) ∪ {v1, w (l + 1)}) := hfin.mem_toFinset.mp hu
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff] at humem
    rcases humem with h0 | h1u | hwu
    · rw [h0]; simp
    · rw [h1u]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hwu]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hspan' : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      ∈ Submodule.span ℝ ({v, w1, v2} : Set V3) := by
    refine Submodule.span_le.mpr ?_ hspan
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hmem_v1'
    · exact hmem_w'
  have hgoal : (Submodule.span ℝ ({v, w1, v2} : Set V3) : Set V3)
      = (affineSpan ℝ ({0, v, w1, v2} : Set V3) : Set V3) := by
    simpa using (affineSpan_insert_zero (k := ℝ) (V := V3) ({v, w1, v2} : Set V3))
  rw [← SetLike.mem_coe, ← hgoal]
  exact SetLike.mem_coe.mpr hspan'

/-- A vertex set whose every vertex has exactly two incident edges has no
isolated vertex (local copy of LA34's private `w10_hedge`; needed to build the
`localFan_p3` encoding consumed by `CIZMRRH`). -/
private theorem w2_hedge {V : Set V3} {E : Set (Set V3)}
    (h2reg : ∀ u ∈ V, (ee u E).ncard = 2) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  have h2 : (ee v E).ncard = 2 := h2reg v hv
  have hne : (ee v E) ≠ ∅ := by
    intro hE
    rw [hE, Set.ncard_empty] at h2
    omega
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact ⟨w, hw⟩

/-- HOL `V3_DEFOR_CONVEX_LOCAL_FAN_MK` (NUXCOEA.hl:3091, via
`V3_DEFOR_CONVEX_LOCAL_FAN_MK_concl` composed with `ZLZTHIC_concl` and
`MHAEYJN_concl`). -/
theorem V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hnorm2 : ‖v2‖ = 2)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      ConvexLocalFan
        (Set.range fun i : ℕ =>
          v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1)
        (Set.range fun i : ℕ =>
          {v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
           v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1})
        (Set.range fun i : ℕ =>
          (v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
           v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1)) := by
  subst ha
  set V : Set V3 := Set.range w with hV
  set E : Set (Set V3) := Set.range (fun i => {w i, w (i + 1)}) with hE
  set FF : Set (V3 × V3) := Set.range (fun i => (w i, w (i + 1))) with hFF
  have hBB : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hta : taustarV39 s w < 0 := by
    have h1 := hm
    simp only [MMsV39, Set.mem_setOf_eq] at h1
    have h2 := h1.1
    simp only [BBprime2V39, Set.mem_setOf_eq] at h2
    have h3 := h2.1
    simp only [BBprimeV39, Set.mem_setOf_eq] at h3
    exact h3.2.2
  have hcirc : ¬ Circular V E := by
    have h := JKQEWGV2_p23 s w hs (by omega) hBB hta
    simpa [V, E, Set.image_univ] using h
  have hclf : ConvexLocalFan V E FF := by
    have h := BBS_IMP_CONVEX_LOCAL_FAN_p34 s k w hk3 hk hBB
    simpa [V, E, FF] using h
  obtain ⟨hx1p, hx2p, hx5p, hnch⟩ :=
    w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5 hk hs hm hk3 hl hl1 hx1 hx2 hx5
  -- the generic/circular/lunar trichotomy of a local fan
  obtain ⟨hfan, x, hxD, hFFeq, hDih, hreg⟩ := hclf.1
  have hlf3 : localFan_p3 V E FF :=
    localFan_p3.of_LocalFan_noIso ⟨hfan, x, hxD, hFFeq, hDih, hreg⟩ (w2_hedge hreg)
  have htri := CIZMRRH hlf3
  -- deformation and interior-angle witnesses
  obtain ⟨e3, he3, hdef3⟩ :=
    V3_DEFOR_DEFORMATION_V5_p28 v1 v2 x1 x2 x5 V hx1p hx2p hx5p hnch hx1 hx2 hx5
  obtain ⟨e4, he4, hang4⟩ :=
    DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1)
      FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl
      hFF.symm hV.symm
  rcases htri with hgen | hcirc3 | hlun3
  · -- (1) generic: the ZLZTHIC arrow applies
    have hgen0 : Generic V E := by
      simpa only [generic_p3, Generic] using hgen.1
    set e1 : ℝ := min e3 e4 / 2 with he1def
    have he1pos : 0 < e1 := by
      have h : 0 < min e3 e4 := lt_min he3 he4
      rw [he1def]; linarith
    have he1lt3 : e1 < e3 := by
      have h2 : min e3 e4 ≤ e3 := min_le_left _ _
      rw [he1def]; nlinarith
    have he1lt4 : e1 < e4 := by
      have h2 : min e3 e4 ≤ e4 := min_le_right _ _
      rw [he1def]; nlinarith
    have hdef1 : Deformation (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) V (-e1) e1 :=
      DEFORMATION_SMALL_INTERVAL_p34 hdef3 (by linarith) (by linarith) he1pos
        (le_of_lt he1lt3)
    have hang1 : ∀ v ∈ V, ∀ t ∈ Icc (-e1) e1,
        interiorAngle1 0 FF v = Real.pi →
        interiorAngle1 0 ((fun d : V3 × V3 =>
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 d.1 t,
           v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 d.2 t)) '' FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ≤ Real.pi := by
      intro v hv t ht hpi
      exact hang4 t v ⟨by linarith [ht.1], by linarith [ht.2], hv, hpi⟩
    obtain ⟨eps, heps, hconcl⟩ := ZLZTHIC_p14 (-e1) e1 V E FF
      (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) hclf hgen0 hdef1 hang1
    refine ⟨eps, heps, fun t ht => ?_⟩
    have h := (hconcl t ht).1
    rw [V_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        E_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2, ← hV, ← hE, ← hFF]
    exact h
  · -- (2) circular: excluded by JKQEWGV2
    exact absurd (by simpa only [circular_p3, Circular] using hcirc3.1) hcirc
  · -- (3) lunar: the MHAEYJN arrow applies
    obtain ⟨vv, w1, hlun3'⟩ := hlun3.1
    have hlun : Lunar vv w1 V E := by
      simpa only [lunar_p3, Lunar, circular_p3, Circular, Collinear3] using hlun3'
    have hang_lt : interiorAngle1 0 FF vv < Real.pi / 2 := by
      have h := JKQEWGV3_p23 s w vv w1 hs hBB (by omega) hta (by
        simpa [V, E, Set.image_univ] using hlun)
      simpa [FF, Set.image_univ] using h
    have hv2V : v2 ∈ V := by
      rw [hV]; exact ⟨l, hl⟩
    have hv2ne_v : v2 ≠ vv := by
      intro h
      have hwl : w l = vv := hl.trans h
      have hneg : ¬ Lunar w1 vv V E := by
        have h' := hlunar V E w1 rfl rfl
        rwa [hwl] at h'
      exact hneg ((LUNAR_COMM vv w1 V E).mp hlun)
    have hv2ne_w1 : v2 ≠ w1 := by
      intro h
      have hneg : ¬ Lunar vv v2 V E := by
        have h' := hlunar V E vv rfl rfl
        rwa [hl] at h'
      exact hneg (h.symm ▸ hlun)
    obtain ⟨e5, he5, haff5⟩ :=
      DEFORMATION_LUNAR_AFFINE_HULL_MK_p28 s k w l j v1 v2 vv w1 x1 x2 x5 (-1) E V
        hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl
        hFF.symm hV.symm (Ne.symm hv2ne_v) (Ne.symm hv2ne_w1) hE.symm hlun
    set e1 : ℝ := min (min e3 e4) e5 / 2 with he1def
    have he1pos : 0 < e1 := by
      have h : 0 < min (min e3 e4) e5 := lt_min (lt_min he3 he4) he5
      rw [he1def]; linarith
    have he1lt3 : e1 < e3 := by
      have h2 : min (min e3 e4) e5 ≤ e3 := (min_le_left _ _).trans (min_le_left _ _)
      rw [he1def]; nlinarith
    have he1lt4 : e1 < e4 := by
      have h2 : min (min e3 e4) e5 ≤ e4 := (min_le_left _ _).trans (min_le_right _ _)
      rw [he1def]; nlinarith
    have he1lt5 : e1 < e5 := by
      have h2 : min (min e3 e4) e5 ≤ e5 := min_le_right _ _
      rw [he1def]; nlinarith
    have hdef1 : Deformation (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) V (-e1) e1 :=
      DEFORMATION_SMALL_INTERVAL_p34 hdef3 (by linarith) (by linarith) he1pos
        (le_of_lt he1lt3)
    have hfix : ∀ u' ∈ V, v2 ≠ u' → ∀ t ∈ Icc (-e1) e1,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u' t = u' := by
      intro u' _ hu' t _ht
      show v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (u' - v1) t + v1 = u'
      have hne : ¬ (u' - v1 = v2 - v1) := by
        intro hcon
        exact hu' (by
          have h2 := congrArg (fun z : V3 => z + v1) hcon
          simpa using h2.symm)
      rw [v3DeforV4_p28, if_neg hne, sub_add_cancel]
    have haffine : ∀ t ∈ Icc (-e1) e1,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ∈
          affineSpan ℝ ({0, vv, w1, v2} : Set V3) := by
      intro t ht
      exact haff5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨eps, heps, hconcl⟩ := MHAEYJN_p37 (-e1) e1 V E FF
      (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) vv w1 v2
      hclf hlun hdef1 (by linarith [Real.pi_pos]) hv2V hv2ne_v hv2ne_w1 hfix haffine
    refine ⟨eps, heps, fun t ht => ?_⟩
    have h := (hconcl t ht).1
    rw [V_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        E_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2, ← hV, ← hE, ← hFF]
    exact h

/-- HOL `CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK` (NUXCOEA.hl:3271). -/
theorem CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28 (s : ScsV39) (w : ℕ → V3) (k : ℕ)
    (v1 v2 : V3) (a x1 x5 x2 e1 : ℝ) (V : Set V3)
    (hk : s.k = k) (hV : Set.range w = V) (hs : isScsV39 s) (hk3 : 3 < k)
    (hbb : BBsV39 s w)
    (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
      BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) :
    ∀ t : ℝ, 0 < t ∧ t < e1 →
      Nat.card (Set.range fun i : ℕ =>
          (v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t,
           v3DeforV5_p28 a x1 x5 x2 v1 v2 (w (i + 1)) t)) =
      Nat.card (Set.range fun i : ℕ => (w i, w (i + 1))) := by

  intro t ht
  have h1 := w5cD6_card_ff_p28 s w k hk hk3 hs hbb
  have h2 := w5cD6_card_ff_p28 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t) k hk hk3 hs
    (hBB t ht)
  rw [h1, h2]

/-- HOL `DSV_V3_DEFOR_EQ_MK` (NUXCOEA.hl:3306). -/
theorem DSV_V3_DEFOR_EQ_MK_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 : V3)
    (a x1 x5 x2 t : ℝ) (hk : s.k = k) (hs : isScsV39 s) (hbb : BBsV39 s w)
    (hJ : ∀ i, ¬ s.J l i) :
    dsvV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 (w l) (w i) t) = dsvV39 s w := by

  have hk0 : 0 < s.k := by have := hs.2.1; omega
  have hJper : Periodic2 s.J s.k := hs.2.2.2.2.2.2.2.2.2.2.2.1
  have hJsym : ∀ i j, s.J i j = s.J j i :=
    fun i j => (hs.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).2.2.2.2
  have hjmod : ∀ i j : ℕ, s.J (i % s.k) (j % s.k) = s.J i j := by
    intro i j
    calc s.J (i % s.k) (j % s.k) = s.J (j % s.k) (i % s.k) := hJsym _ _
      _ = s.J (j % s.k) i := (periodic2_mod_r_p23 hJper (j % s.k) i).symm
      _ = s.J i (j % s.k) := hJsym _ _
      _ = s.J i j := (periodic2_mod_r_p23 hJper i j).symm
  have hne_l : ∀ i : ℕ, s.J i (i + 1) → w i ≠ w l := by
    intro i hi heq
    have hres : i % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w i l hs hbb heq
      rwa [hk] at h
    have hres' : i % s.k = l % s.k := by rw [hk]; exact hres
    have hres1' : (i + 1) % s.k = (l + 1) % s.k := by
      rw [hk]; exact Nat.ModEq.add_right 1 hres
    have hJli : s.J l (l + 1) := by
      have h1 : s.J l (l + 1) = s.J (l % s.k) ((l + 1) % s.k) := (hjmod l (l + 1)).symm
      have h2 : s.J (l % s.k) ((l + 1) % s.k) = s.J (i % s.k) ((i + 1) % s.k) := by
        rw [← hres', ← hres1']
      have h3 : s.J (i % s.k) ((i + 1) % s.k) = s.J i (i + 1) := hjmod i (i + 1)
      rw [h1, h2, h3]
      exact hi
    exact hJ (l + 1) hJli
  have hne_succ : ∀ i : ℕ, s.J i (i + 1) → w (i + 1) ≠ w l := by
    intro i hi heq
    have hres : (i + 1) % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) l hs hbb heq
      rwa [hk] at h
    have hpred : (l + k - 1) % k = i % k :=
      EQ_SUC_K_SUB_p28 hres.symm (by have := hs.2.1; omega)
    have hpred' : (l + k - 1) % s.k = i % s.k := by rw [hk]; exact hpred
    have hres' : (i + 1) % s.k = l % s.k := by rw [hk]; exact hres
    have hJli : s.J l (l + k - 1) := by
      have h1 : s.J l (l + k - 1) = s.J (l % s.k) ((l + k - 1) % s.k) :=
        (hjmod l (l + k - 1)).symm
      have h2 : s.J (l % s.k) ((l + k - 1) % s.k) = s.J (i % s.k) ((i + 1) % s.k) := by
        rw [hpred', hres', hJsym (l % s.k) (i % s.k)]
      have h3 : s.J (i % s.k) ((i + 1) % s.k) = s.J i (i + 1) := hjmod i (i + 1)
      rw [h1, h2, h3]
      exact hi
    exact hJ (l + k - 1) hJli
  have hfin : {i : ℕ | i < s.k ∧ s.J i (i + 1)}.Finite :=
    (Set.finite_Iio s.k).subset (fun i hi => hi.1)
  have hsum : setSum {i : ℕ | i < s.k ∧ s.J i (i + 1)}
      (fun i => cstab - dist (v3DeforV5_p28 a x1 x5 x2 v1 (w l) (w i) t)
        (v3DeforV5_p28 a x1 x5 x2 v1 (w l) (w (i + 1)) t))
      = setSum {i : ℕ | i < s.k ∧ s.J i (i + 1)}
          (fun i => cstab - dist (w i) (w (i + 1))) := by
    refine w5cD6_setSum_congr_p28 hfin ?_
    intro i hi
    have hwi : w i ≠ w l := hne_l i hi.2
    have hwi1 : w (i + 1) ≠ w l := hne_succ i hi.2
    rw [w5cD6_v5apply_gen_p28 a x1 x5 x2 v1 (w l) (w i) t, if_neg hwi,
      w5cD6_v5apply_gen_p28 a x1 x5 x2 v1 (w l) (w (i + 1)) t, if_neg hwi1]
  simp only [dsvV39]
  rw [hsum]

/-- HOL `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK` (NUXCOEA.hl:3440). -/
theorem INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V)
    (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
      BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε →
      interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF))^[i]
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t)) =
      interiorAngle1 0 FF ((rhoNode1 FF)^[i] (w (l % k))) := by

  obtain ⟨e, he, hat⟩ := DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28 s k w l j v1 v2
    x1 x2 x5 a FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2
    hx5 ha hFF hV
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  rw [ha] at hBB
  have hkle : ¬(k ≤ 3) := by omega
  refine ⟨min e e1, lt_min he he1, ?_⟩
  intro t i ht
  have hte : t < e := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht1 : t < e1 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hFFd : (Set.range fun i : ℕ =>
      (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t,
       v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t)) =
      deformedFF_p28 x1 x5 x2 v1 v2 t FF := by
    rw [deformedFF_p28, ← hFF]
    simpa only [v3DeforV5_p28] using F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2
  have hiter_d := VV_SUC_EQ_RHO_NODE_PRIME_p35 s k (l % s.k) l (i + l % s.k)
    (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t)
    (Set.range fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    (Set.range fun j => {v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t,
      v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (j + 1)) t})
    (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
    (fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    hk rfl rfl rfl hFFd hs hkle (hBB t ⟨ht.1, ht1⟩) i
  have hiter_o := VV_SUC_EQ_RHO_NODE_PRIME_p35 s k (l % s.k) l (i + l % s.k)
    (w (l % s.k)) V (Set.range fun j => {w j, w (j + 1)}) FF w
    hk rfl hV rfl hFF hs hkle hbb i
  rw [show (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF))^[i]
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t)
      = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + l % s.k)) t from by
    rw [show l % k = l % s.k by rw [hk]]
    exact hiter_d,
    show (rhoNode1 FF)^[i] (w (l % k)) = w (i + l % s.k) from by
    rw [show l % k = l % s.k by rw [hk]]
    exact hiter_o]
  exact hat t (w (i + l % s.k))
    ⟨by linarith, hte, by rw [← hV]; exact ⟨i + l % s.k, rfl⟩⟩

/-- HOL `TAUSTAR_V3_DEFOR_MK` (NUXCOEA.hl:3551, via `TAUSTAR_V3_DEFOR_MK_concl`). -/
theorem TAUSTAR_V3_DEFOR_MK_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
      BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      taustarV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t) = taustarV39 s w := by

  rw [ha] at hBB
  rw [ha]
  obtain ⟨h1, h2, h5, hnch⟩ := w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5 hk hs
    hm hk3 hl hl1 hx1 hx2 hx5
  have hbc : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨εs, hεs, hseg⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨eias, heias, hias⟩ := INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28 s k w l j v1 v2 x1 x2 x5
    (-1) e1 (Set.range fun i => (w i, w (i + 1))) (Set.range w)
    hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl rfl rfl hBB he1
  have hcard := CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28 s w k v1 v2 (-1) x1 x5 x2 e1
    (Set.range w) hk rfl hs hk3 hbc hBB
  refine ⟨min (min eias εs) e1, lt_min (lt_min heias hεs) he1, ?_⟩
  intro t ht
  have ht_eias : t < eias := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_s : t < εs := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_e1 : t < e1 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hup3 : 0 ≤ upsX x1 (x5 - t) x2 := le_of_lt (hseg t ⟨by linarith, ht_s⟩)
  have hFFd : (Set.range fun i : ℕ =>
      (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t,
       v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t)) =
      deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))) := by
    rw [deformedFF_p28]
    simpa only [v3DeforV5_p28] using F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2
  have hnorm : ∀ j : ℕ,
      ‖v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t‖ = ‖w j‖ := by
    intro j
    rw [w5cD6_v5apply_gen_p28 (-1) x1 x5 x2 v1 v2 (w j) t]
    by_cases hj : w j = v2
    · rw [if_pos hj, hj]
      have hsq := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup hup3 hx1 hx2 hx5).2.2
      have h2' : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1‖ ^ 2
          = ‖v2‖ ^ 2 := by
        rw [hsq, hx2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2'
    · rw [if_neg hj]
  have hkle : ¬(s.k ≤ 3) := by omega
  have hbcd : BBsV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t) :=
    hBB t ⟨ht.1, ht_e1⟩
  have hS1 := SUM_AZIM_EQ_ANGLE_LE4_p35 s l 0 (w (l % s.k)) (Set.range w)
    (Set.range fun j => {w j, w (j + 1)}) (Set.range fun j => (w j, w (j + 1))) w
    hkle hbc hs rfl rfl rfl rfl
  have hS2 := SUM_AZIM_EQ_ANGLE_LE4_p35 s l 0
    (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t)
    (Set.range fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    (Set.range fun j => {v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t,
      v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (j + 1)) t})
    (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))))
    (fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    hkle hbcd hs rfl rfl rfl hFFd
  have hterm : ∀ i ∈ {i : ℕ | i < s.k},
      rhoFun ‖v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + l % s.k)) t‖ *
        interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))))
          ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))))^[i]
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t))
      = rhoFun ‖w (i + l % s.k)‖ *
        interiorAngle1 0 (Set.range fun i => (w i, w (i + 1)))
          ((rhoNode1 (Set.range fun i => (w i, w (i + 1))))^[i] (w (l % s.k))) := by
    intro i hi
    have hiang := hias t i ⟨ht.1, ht_eias⟩
    rw [show l % k = l % s.k by rw [hk]] at hiang
    rw [hiang, hnorm (i + l % s.k)]
  have hsum_eq : setSum {i : ℕ | i < s.k}
      (fun i => rhoFun ‖v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + l % s.k)) t‖ *
        interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))))
          ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))))^[i]
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t)))
      = setSum {i : ℕ | i < s.k}
        (fun i => rhoFun ‖w (i + l % s.k)‖ *
          interiorAngle1 0 (Set.range fun i => (w i, w (i + 1)))
            ((rhoNode1 (Set.range fun i => (w i, w (i + 1))))^[i] (w (l % s.k)))) :=
    w5cD6_setSum_congr_p28 (Set.finite_Iio s.k) hterm
  have hcardn : (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))).ncard
      = (Set.range fun i => (w i, w (i + 1))).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← hFFd]
    exact hcard t ⟨ht.1, ht_e1⟩
  have htau : (tauFun (Set.range fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
      (Set.range fun i => {v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t})
      (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))))
      = tauFun (Set.range w) (Set.range fun i => {w i, w (i + 1)})
          (Set.range fun i => (w i, w (i + 1))) := by
    simp only [tauFun]
    rw [← hS2, ← hS1, hsum_eq, hcardn]
  have hdsv2 : dsvV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
      = dsvV39 s w := by
    rw [← hl]
    exact DSV_V3_DEFOR_EQ_MK_p28 s w k l v1 (-1) x1 x5 x2 t hk hs hbc hJ
  simp only [taustarV39, if_neg hkle]
  rw [hFFd, htau, hdsv2]

/-! ## Section 3: the TWO_CASES family (companion `w (SUC l)`) -/

/-- HOL `DEFORMATION_DIST_LE_MK_A_TWO_CASES` (NUXCOEA.hl:3677). -/
theorem DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
    (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) → s.a l i < dist v2 (w i)) :
    ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  intro i hcond
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  exact EXISTS_SMALL_LE_CONST_ADD_p28 v1 v2 (w i) x1 x2 x5 (s.a l i) a h1 h2 h5 hnc
    hx1 hx2 hx5 ha (hi i hcond)

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES` (NUXCOEA.hl:3703). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hk : s.k = k) (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) → s.a l i < dist v2 (w i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧
        ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) →
        s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set S : Finset ℕ := Finset.range k with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧
      (¬(l % k = r % k) ∧ ¬(l % k = (r + 1) % k) → ∀ t : ℝ, -e < t ∧ t < e →
        s.a l r < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r)) := by
    intro r hr
    by_cases hcond : ¬(l % k = r % k) ∧ ¬(l % k = (r + 1) % k)
    · obtain ⟨e0, he0, hprop0⟩ := DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28 s w k l v1 v2
        x1 x2 x5 a hs hm hk hk3 hl hl1 hx1 hx2 hx5 ha hi r hcond
      exact ⟨e0, he0, fun _ => hprop0⟩
    · exact ⟨1, one_pos, fun hc => absurd hc hcond⟩
  choose e he hprop using hstep
  have hSne : S.Nonempty := ⟨0, by rw [hS]; exact Finset.mem_range.mpr (by omega)⟩
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨f r0, by rw [hf0]; exact he r0 hr0, fun t i ht => ?_⟩
  have hmem : i % k ∈ S := by
    rw [hS]; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hf1 : f (i % k) = e (i % k) hmem := by simp only [f, dif_pos hmem]
  have hle : e r0 hr0 ≤ e (i % k) hmem := by
    have h' := hmin (i % k) hmem
    rwa [hf0, hf1] at h'
  have ht1 : t < e (i % k) hmem := by
    calc t < f r0 := ht.2.1
      _ = e r0 hr0 := hf0
      _ ≤ e (i % k) hmem := hle
  have ht2 : -e (i % k) hmem < t := by
    have h2 : -e (i % k) hmem ≤ -e r0 hr0 := neg_le_neg hle
    have h3 : -e r0 hr0 < t := by rw [← hf0]; exact ht.1
    linarith
  have hsucc : (i % k + 1) % k = (i + 1) % k := by
    conv_rhs => rw [Nat.add_mod]
    rw [show (1 : ℕ) % k = 1 from Nat.mod_eq_of_lt (by omega)]
  have hcondr : ¬(l % k = (i % k) % k) ∧ ¬(l % k = ((i % k) + 1) % k) := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_mod]; exact ht.2.2.1
    · rw [hsucc]; exact ht.2.2.2
  have hp := hprop (i % k) hmem hcondr t ⟨ht2, ht1⟩
  have hwi : w (i % k) = w i := by
    apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
    rw [hk, Nat.mod_mod]
  have hai : s.a l (i % k) = s.a l i := by
    apply CHANGE_A_SCS_MODR_p28 s hs (i % k) i l
    rw [hk, Nat.mod_mod]
  rwa [hwi, hai] at hp

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES` (NUXCOEA.hl:3829). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∀ i, scsDiag k l i → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  intro i hd
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hz2 : ‖v2‖ ≤ 2 * h0 := by
    have h := WL_IN_BALL_ANNULUS_p28 s w l hbb
    rw [hl] at h
    have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
    rw [h2, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h.1
  have hzi : ‖w i‖ ≤ 2 * h0 := by
    have h := WL_IN_BALL_ANNULUS_p28 s w i hbb
    have h2 : ballAnnulus = Metric.closedBall (0:V3) (2 * h0) \ Metric.ball (0:V3) 2 := rfl
    rw [h2, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h.1
  have hle : dist v2 (w i) ≤ 4 * h0 := by
    have ht := dist_triangle v2 (0:V3) (w i)
    rw [dist_zero_right, dist_zero_left] at ht
    linarith
  exact EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 (w i) x1 x2 x5 (s.b l i) a h1 h2 h5 hnc
    hx1 hx2 hx5 ha (lt_of_le_of_lt hle (hdiag i hd))

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES` (NUXCOEA.hl:3889). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hk : s.k = k) (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : l % k = (j + 1) % k) (haj : s.a l j = dist v2 (w j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      s.a l j < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hik : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  obtain ⟨h1, h2, h5, hnc0⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5 hk hs hm hk3
    hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  -- shift the successor index `l+1` to `l+k-1` for the target point `w j`
  have hmod : (l + k - 1) % s.k = j % s.k := by
    rw [hk]
    exact EQ_SUC_K_SUB3_p28 hj hk3
  have hwj : w (l + (s.k - 1)) = w j := by
    rw [hik]
    exact CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (l + k - 1) j hs hbb hmod
  have hsetnc : ({0, v1, w j} : Set V3) = ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) := by
    rw [← hl1, ← hwj]
  have hsetaff : ({v1, w j} : Set V3) = ({w (l + 1), w (l + (s.k - 1))} : Set V3) := by
    rw [← hl1, ← hwj]
  have hncw : ¬ Collinear ℝ ({0, v1, w j} : Set V3) := by
    rw [hsetnc]; exact hnc
  have haffv2 : v2 ∈ affGt {0} {v1, w j} := by
    rw [hsetaff, ← hl]
    exact haff
  obtain ⟨ε, hε, hlt⟩ := V3_DEFOR_INCREASING_IN_ANGLE_p28 v1 v2 (w j) x1 x2 x5 (-1)
    h1 h2 h5 hncw hnc0 hx1 hx2 hx5 rfl haffv2
  exact ⟨ε, hε, fun t ht => by rw [haj]; exact hlt t ht⟩

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES` (NUXCOEA.hl:3927). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (hk : s.k = k) (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : l % k = (j + 1) % k) (haj : s.a l j = dist v2 (w j))
    (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) → s.a l i < dist v2 (w i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
      s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnc0⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5 hk hs hm hk3
    hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  -- the neighbour bound (`(i+1) ≡ l`) from the closed predecessor-index fold
  obtain ⟨e1, he1, hlt1⟩ := DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28 s w k l j
    v1 v2 x1 x2 x5 (-1) hs hm hk hk3 hl hl1 hx1 hx2 hx5 rfl hnc haff hj haj
  set S : Finset ℕ := (Finset.range k).filter (fun r => r ≠ l % k) with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧ (∀ t : ℝ, 0 < t ∧ t < e →
      s.a l r < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r)) := by
    intro r hr
    have hrng : r < k := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrne : r ≠ l % k := (Finset.mem_filter.mp hr).2
    by_cases hcase : l % k = (r + 1) % k
    · refine ⟨e1, he1, fun t ht => ?_⟩
      have hmod : r % s.k = j % s.k := by
        rw [hk]
        have h1' : (r + 1) % k = (j + 1) % k := hcase.symm.trans hj
        exact Nat.ModEq.add_right_cancel' 1 h1'
      have hwr : w r = w j := CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w r j hs hbb hmod
      have har : s.a l r = s.a l j := CHANGE_A_SCS_MODR_p28 s hs r j l hmod
      rw [hwr, har]
      exact hlt1 t ht
    · have hne : ¬(l % k = r % k) := by
        rw [Nat.mod_eq_of_lt hrng]
        exact fun h => hrne h.symm
      have hlt : s.a l r < dist v2 (w r) := hi r ⟨hne, hcase⟩
      exact w5cD_dist_gt_small_p28 v1 v2 (w r) x1 x2 x5 (s.a l r)
        h1 h2 h5 hnc0 hx1 hx2 hx5 hlt
  choose e he hprop using hstep
  have hSne : S.Nonempty := by
    rcases eq_or_ne (l % k) 0 with h0 | h0
    · refine ⟨1, ?_⟩
      rw [hS]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [h0]; omega⟩
    · refine ⟨0, ?_⟩
      rw [hS]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), fun h => h0 h.symm⟩
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨f r0, by rw [hf0]; exact he r0 hr0, fun t i ht => ?_⟩
  have hmem : i % k ∈ S := by
    rw [hS]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), fun h => ht.2.2 h.symm⟩
  have hf1 : f (i % k) = e (i % k) hmem := by simp only [f, dif_pos hmem]
  have hle : e r0 hr0 ≤ e (i % k) hmem := by
    have h' := hmin (i % k) hmem
    rwa [hf0, hf1] at h'
  have ht' : t < e r0 hr0 := by
    have h2' := ht.2.1
    rwa [hf0] at h2'
  have hp := hprop (i % k) hmem t ⟨ht.1, lt_of_lt_of_le ht' hle⟩
  have hwi : w (i % k) = w i := by
    apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
    rw [hk, Nat.mod_mod]
  have hai : s.a l (i % k) = s.a l i := by
    apply CHANGE_A_SCS_MODR_p28 s hs (i % k) i l
    rw [hk, Nat.mod_mod]
  rw [hwi, hai] at hp
  exact hp

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES` (NUXCOEA.hl:3975). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))}) :
    ∀ j : ℕ, (l + 1) % k = j % k → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j := by
  intro j hj
  rw [ha]
  obtain ⟨h1, h2, h5, hnc0⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hncw : ¬ Collinear ℝ ({0, v1, w (l + (s.k - 1))} : Set V3) := by
    simpa only [hl1] using hnc
  have haff' : v2 ∈ affGt {0} {v1, w (l + (s.k - 1))} := by
    simpa only [hl, hl1] using haff
  obtain ⟨ε, hε, hlt⟩ := EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28 v1 v2 (w (l + (s.k - 1)))
    x1 x2 x5 (-1) h1 h2 h5 hncw hnc0 hx1 hx2 hx5 rfl haff'
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hj' : j % s.k = (l + 1) % s.k := by
    rw [hk]
    exact hj.symm
  have hwj : w j = v1 := by
    rw [CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w j (l + 1) hs hbb hj', hl1]
  have hb : dist v2 v1 ≤ s.b l j := by
    rw [← hl, ← hl1]
    calc dist (w l) (w (l + 1)) ≤ s.b l (l + 1) := (hbb.2.2.1 l (l + 1)).2
      _ = s.b l j := by
          rw [← CHANGE_B_SCS_MODR_p28 s hs j (l + 1) l hj']
  rw [hwj]
  exact lt_of_lt_of_le (hlt t ht) hb

/-- HOL `DIST_V3_DEFOR_EDGE_SUC_TWO_CASES` (NUXCOEA.hl:4018). -/
theorem DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
    (hj : l % k = (j + 1) % k) (hlt : dist v2 (w j) < s.b l j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j := by
  obtain ⟨h1, h2, h5, hnc⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  exact EXISTS_SMALL_LT_CONST_ADD_p28 v1 v2 (w j) x1 x2 x5 (s.b l j) a h1 h2 h5 hnc
    hx1 hx2 hx5 ha hlt

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES` (NUXCOEA.hl:4042). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : l % k = (j + 1) % k) (hlt : dist v2 (w j) < s.b l j)
    (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∀ i : ℕ, ¬(l % k = i % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  intro i hne
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  by_cases hpred : l % k = (i + 1) % k
  · have hmod : (i + 1) % k = (j + 1) % k := hpred.symm.trans hj
    have hji : i % k = j % k := Nat.ModEq.add_right_cancel' 1 hmod
    have hji' : i % s.k = j % s.k := by rw [hk]; exact hji
    have hwi : w i = w j := CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w i j hs hbb hji'
    have hbi : s.b l i = s.b l j := CHANGE_B_SCS_MODR_p28 s hs i j l hji'
    have hlt' : dist v2 (w i) < s.b l i := by rw [hwi, hbi]; exact hlt
    obtain ⟨ε, hε, h⟩ := DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28 s w k l i v1 v2 x1 x2 x5 a
      hk hk3 hs hm hl hl1 hx1 hx2 hx5 ha hpred hlt'
    exact ⟨ε, hε, fun t ht => h t ⟨by linarith [ht.1], ht.2⟩⟩
  · by_cases hsucc : (l + 1) % k = i % k
    · exact DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28 s w k l v1 v2 x1 x2 x5 a
        hk3 hs hm hk hl hl1 hx1 hx2 hx5 ha hnc haff i hsucc
    · have hd : scsDiag k l i := ⟨hne, hsucc, hpred⟩
      obtain ⟨ε, hε, h⟩ := DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28 s w k l v1 v2
        x1 x2 x5 a hk hk3 hs hm hl hl1 hx1 hx2 hx5 ha hdiag i hd
      exact ⟨ε, hε, fun t ht => h t ⟨by linarith [ht.1], ht.2⟩⟩

/-- HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES` (NUXCOEA.hl:4109). -/
theorem DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : l % k = (j + 1) % k) (hlt : dist v2 (w j) < s.b l j)
    (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
      dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i := by
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set S : Finset ℕ := Finset.range k with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧
      (¬(l % k = r % k) → ∀ t : ℝ, 0 < t ∧ t < e →
        dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r) < s.b l r) := by
    intro r hr
    by_cases hne : ¬(l % k = r % k)
    · obtain ⟨e0, he0, hprop0⟩ := DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28
        s w k l j v1 v2 x1 x2 x5 a hk3 hs hm hk hl hl1 hx1 hx2 hx5 ha hnc haff hj hlt hdiag r hne
      exact ⟨e0, he0, fun _ => hprop0⟩
    · exact ⟨1, one_pos, fun hc => absurd hc hne⟩
  choose e he hprop using hstep
  have hSne : S.Nonempty := ⟨0, by rw [hS]; exact Finset.mem_range.mpr (by omega)⟩
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨f r0, by rw [hf0]; exact he r0 hr0, fun t i ht => ?_⟩
  have hmem : i % k ∈ S := by
    rw [hS]; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hf1 : f (i % k) = e (i % k) hmem := by simp only [f, dif_pos hmem]
  have hle : e r0 hr0 ≤ e (i % k) hmem := by
    have h' := hmin (i % k) hmem
    rwa [hf0, hf1] at h'
  have ht1 : t < e (i % k) hmem := by
    calc t < f r0 := ht.2.1
      _ = e r0 hr0 := hf0
      _ ≤ e (i % k) hmem := hle
  have hcondr : ¬(l % k = (i % k) % k) := by
    rw [Nat.mod_mod]; exact ht.2.2
  have hp := hprop (i % k) hmem hcondr t ⟨ht.1, ht1⟩
  have hwi : w (i % k) = w i := by
    apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
    rw [hk, Nat.mod_mod]
  have hbi : s.b l (i % k) = s.b l i := by
    apply CHANGE_B_SCS_MODR_p28 s hs (i % k) i l
    rw [hk, Nat.mod_mod]
  rwa [hwi, hbi] at hp

/-- HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES` (NUXCOEA.hl:4224). -/
theorem DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) :
    ∀ i : ℕ, ¬(i % k = l % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      0 < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  rw [ha]
  intro i hi
  exact notInVAuxTC_p28 s k l w v1 v2 x1 x2 x5 a hk3 hk hs hm hl hl1 hx1 hx2 hx5 ha i hi

/-- HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES` (NUXCOEA.hl:4265). -/
theorem DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
      0 < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
  rw [ha]
  have hk0 : 0 < k := by omega
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set T : Finset ℕ := (Finset.range k).filter (fun j => ¬(j % k = l % k)) with hT
  have hmem : ∀ i : ℕ, ¬(i % k = l % k) → i % k ∈ T := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk0),
      by rw [Nat.mod_mod i k]; exact hi⟩
  have hper : ∀ i : ℕ, w (i + k) = w i := fun i => by rw [← hk]; exact hbb.2.1 i
  have hmono' : ∀ (j : ℕ) (e : ℝ), (∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) →
      ∀ e' : ℝ, 0 < e' → e' ≤ e →
      (∀ t : ℝ, -e' < t ∧ t < e' →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) := by
    rintro j e hall e' he' hle t ht
    exact hall t ⟨lt_of_le_of_lt (neg_le_neg hle) ht.1, ht.2.trans_le hle⟩
  have hnon : T.Nonempty :=
    ⟨(l + 1) % k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (l + 1) (by omega)),
      fun hc => succModNe_p28 (k := k) (by omega)
        (by rw [Nat.mod_mod] at hc; exact hc)⟩⟩
  have hpar : ∀ j ∈ T, ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) :=
    fun j hj => notInVAuxTC_p28 s k l w v1 v2 x1 x2 x5 a hk3 hk hs hm hl hl1 hx1 hx2 hx5 ha j
      (Finset.mem_filter.mp hj).2
  obtain ⟨e0, he0, hall⟩ :=
    minWitness_p34 (R := fun j e => ∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j))
      (T := T) hmono' hnon hpar
  refine ⟨e0, he0, fun t i ht => ?_⟩
  rw [← modPeriodic_p28 (f := w) hk0 hper (Nat.mod_mod i k)]
  exact hall (i % k) (hmem i ht.2.2) t ⟨ht.1, ht.2.1⟩

/-- HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES` (NUXCOEA.hl:4366). -/
theorem DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3)
    (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
    (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ w i := by
  rw [ha]
  have hk0 : 0 < k := by omega
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  set T : Finset ℕ := (Finset.range k).filter (fun j => ¬(j % k = l % k)) with hT
  have hmem : ∀ i : ℕ, ¬(i % k = l % k) → i % k ∈ T := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk0),
      by rw [Nat.mod_mod i k]; exact hi⟩
  have hper : ∀ i : ℕ, w (i + k) = w i := fun i => by rw [← hk]; exact hbb.2.1 i
  have hmono' : ∀ (j : ℕ) (e : ℝ), (∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) →
      ∀ e' : ℝ, 0 < e' → e' ≤ e →
      (∀ t : ℝ, -e' < t ∧ t < e' →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)) := by
    rintro j e hall e' he' hle t ht
    exact hall t ⟨lt_of_le_of_lt (neg_le_neg hle) ht.1, ht.2.trans_le hle⟩
  have hnon : T.Nonempty :=
    ⟨(l + 1) % k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (l + 1) (by omega)),
      fun hc => succModNe_p28 (k := k) (by omega)
        (by rw [Nat.mod_mod] at hc; exact hc)⟩⟩
  have hpar : ∀ j ∈ T, ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
      0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) :=
    fun j hj => notInVAuxTC_p28 s k l w v1 v2 x1 x2 x5 a hk3 hk hs hm hl hl1 hx1 hx2 hx5 ha j
      (Finset.mem_filter.mp hj).2
  obtain ⟨e0, he0, hall⟩ :=
    minWitness_p34 (R := fun j e => ∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j))
      (T := T) hmono' hnon hpar
  refine ⟨e0, he0, fun t i hi => ?_⟩
  rw [← modPeriodic_p28 (f := w) hk0 hper (Nat.mod_mod i k)]
  have hd := hall (i % k) (hmem i hi.2.2) t ⟨hi.1, hi.2.1⟩
  intro con
  rw [con, dist_self] at hd
  exact lt_irrefl (0:ℝ) hd

/-- HOL `V3_DEFOR_EQ_IN_FF_MK_TWO_CASES` (NUXCOEA.hl:4388). -/
theorem V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
    (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
    (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (v2, a') ∈ FF := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hk0 : 0 < s.k := by have := hs.2.1; omega
  have h15mod : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hD : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 :=
    (v5apply_p28 x1 x5 x2 v1 v2 v2 t).trans (if_pos rfl)
  have hqinj : ∀ j : ℕ, w j = v2 → j % k = l % k := by
    intro j hj
    have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj, hl])
    rwa [hk] at h
  have hres : ∀ j : ℕ, j % k = l % k → w j = v2 := by
    intro j hj
    have hj' : j % s.k = l % s.k := by rw [hk]; exact hj
    rw [modPeriodic_p28 (f := w) hk0 hbb.2.1 hj', hl]
  intro a'
  rw [deFFmem_p28 hFF]
  constructor
  · rintro ⟨i, hu, ha'⟩
    rw [hD] at hu
    by_cases hwl : w i = v2
    · have hil : i % k = l % k := hqinj i hwl
      have hn2 : w (i + 1) ≠ v2 := fun hcon => by
        have him : i % k < k := Nat.mod_lt _ (by omega)
        have h1c : (i + 1) % k = l % k := hqinj (i + 1) hcon
        have h2c : (i + 1) % k = (i % k + 1) % k := by rw [Nat.add_mod, h15mod]
        rw [h1c, ← hil] at h2c
        rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h2c
          omega
        · have h4 : i % k + 1 - k < k := by omega
          have h5 : i % k + 1 = (i % k + 1 - k) + k := by omega
          rw [h5, Nat.add_mod_right] at h2c
          rw [Nat.mod_eq_of_lt h4] at h2c
          omega
      rw [ha', v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hn2, ← hwl]
      rw [← hFF, Set.mem_range]
      exact ⟨i, rfl⟩
    · have hil : ¬(i % k = l % k) := fun hc => hwl (hres i hc)
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t, if_neg hwl] at hu
      exact absurd hu (hni t i ⟨het, hte, hil⟩)
  · intro hpair
    rw [← hFF, Set.mem_range] at hpair
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨i, hwi, hai⟩ := hpair
    have hw2 : w (i + 1) ≠ v2 := fun hcon => by
      have him : i % k < k := Nat.mod_lt _ (by omega)
      have h1c : (i + 1) % k = l % k := hqinj (i + 1) hcon
      have h2c : (i + 1) % k = (i % k + 1) % k := by rw [Nat.add_mod, h15mod]
      have hil : i % k = l % k := hqinj i hwi
      rw [h1c, ← hil] at h2c
      rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h2c
        omega
      · have h4 : i % k + 1 - k < k := by omega
        have h5 : i % k + 1 = (i % k + 1 - k) + k := by omega
        rw [h5, Nat.add_mod_right] at h2c
        rw [Nat.mod_eq_of_lt h4] at h2c
        omega
    exact ⟨i, by rw [← hwi], by rw [← hai, v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hw2]⟩

/-- HOL `V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES` (NUXCOEA.hl:4478). -/
theorem V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (a', v2) ∈ FF := by
  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hk0 : 0 < s.k := by have := hs.2.1; omega
  have h15mod : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hD : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 :=
    (v5apply_p28 x1 x5 x2 v1 v2 v2 t).trans (if_pos rfl)
  have hqinj : ∀ j : ℕ, w j = v2 → j % k = l % k := by
    intro j hj
    have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj, hl])
    rwa [hk] at h
  have hres : ∀ j : ℕ, j % k = l % k → w j = v2 := by
    intro j hj
    have hj' : j % s.k = l % s.k := by rw [hk]; exact hj
    rw [modPeriodic_p28 (f := w) hk0 hbb.2.1 hj', hl]
  have hfix : ∀ j : ℕ, w j ≠ v2 → v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t = w j := by
    intro j hj
    rw [v5apply_p28 x1 x5 x2 v1 v2 (w j) t, if_neg hj]
  intro a'
  rw [deFFmem_p28 hFF]
  constructor
  · rintro ⟨i, hu, hd_eq⟩
    rw [hD] at hd_eq
    by_cases hw2 : w (i + 1) = v2
    · have hil : (i + 1) % k = l % k := hqinj (i + 1) hw2
      have hwi2 : w i ≠ v2 := fun hcon => by
        have hq := hqinj i hcon
        rw [← hq] at hil
        exact succModNe_p28 (k := k) (by omega) hil
      rw [hu, hfix i hwi2, ← hFF, Set.mem_range]
      exact ⟨i, by rw [hres (i + 1) hil]⟩
    · have hd2 : w (i + 1) ≠ v2 := hw2
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hd2] at hd_eq
      have hnlne : ¬((i + 1) % k = l % k) := fun hc =>
        absurd (hres (i + 1) hc) hd2
      exact absurd hd_eq.symm (Ne.symm (hni t (i + 1) ⟨het, hte, hnlne⟩))
  · intro hpair
    rw [← hFF, Set.mem_range] at hpair
    obtain ⟨j, hpair⟩ := hpair
    have hpair' : (w j, w (j + 1)) = (a', v2) := hpair
    rw [Prod.mk.injEq] at hpair'
    obtain ⟨hwi, hai⟩ := hpair'
    have hw2 : w j ≠ v2 := fun hcon => by
      have hq := hqinj j hcon
      have hq2 := hqinj (j + 1) hai
      rw [← hq] at hq2
      exact succModNe_p28 (k := k) (by omega) hq2
    exact ⟨j, by rw [hfix j hw2]; exact hwi.symm, by rw [hai]⟩

/-! ### W6 generic residual helpers -/

/-- `(l + d) % k ≠ l % k` for `0 < d < k`. -/
private theorem w5cD6_mod_add_ne_p28 {l d k : ℕ} (hd : 0 < d) (hdk : d < k) :
    (l + d) % k ≠ l % k := by
  intro h
  have hk0 : 0 < k := lt_trans hd hdk
  have hm : l % k < k := Nat.mod_lt _ hk0
  have h1 : (l + d) % k = (l % k + d) % k := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdk]
  rw [h1] at h
  rcases Nat.lt_or_ge (l % k + d) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have h3 : (l % k + d) % k = l % k + d - k := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [h3] at h
    omega

/-- Successor uniqueness inside `FF = range (w ·, w (·+1))`. -/
private theorem w5cD6_rho_succ_p28 (s : ScsV39) (w : ℕ → V3) (k j : ℕ) (hk : s.k = k)
    (hk3 : 3 < k) (hs : isScsV39 s) (hbb : BBsV39 s w) (y : V3)
    (hy : (w j, y) ∈ Set.range fun i : ℕ => (w i, w (i + 1))) : y = w (j + 1) := by
  obtain ⟨i, hi⟩ := hy
  rw [Prod.mk.injEq] at hi
  obtain ⟨hi1, hi2⟩ := hi
  have hres : i % k = j % k := by
    have h := W_IN_BB_FUN_EQ_p28 s w i j hs hbb hi1
    rwa [hk] at h
  have hres2 : (i + 1) % k = (j + 1) % k := by
    have h1 : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    have h2 : (j + 1) % k = (j % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [h1, h2, hres]
  have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
    (j := i + 1) (j1 := j + 1) (by rw [hk]; exact hres2)
  rw [← hi2, h]

/-- Predecessor uniqueness inside `FF = range (w ·, w (·+1))`. -/
private theorem w5cD6_pred_p28 (s : ScsV39) (w : ℕ → V3) (k j : ℕ) (hk : s.k = k)
    (hk3 : 3 < k) (hs : isScsV39 s) (hbb : BBsV39 s w) (x : V3)
    (hx : (x, w j) ∈ Set.range fun i : ℕ => (w i, w (i + 1))) : x = w (j + k - 1) := by
  obtain ⟨i, hi⟩ := hx
  rw [Prod.mk.injEq] at hi
  obtain ⟨hi1, hi2⟩ := hi
  have hres : (i + 1) % k = j % k := by
    have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) j hs hbb hi2
    rwa [hk] at h
  have hres2 : (j + k - 1) % k = i % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
  have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
    (j := j + k - 1) (j1 := i) (by rw [hk]; exact hres2)
  rw [← hi1, h]

/-- Coefficient comparison against a pure ray: `a • u + b • v = v ⇒ a = 0 ∧ b = 1`. -/
private theorem w5cD6_smul_coeff_eq_p28 {u v : V3} (hnc : ¬ Collinear3 0 u v) {a b : ℝ}
    (h : a • u + b • v = v) : a = 0 ∧ b = 1 := by
  have h2 : a • u + (b - 1) • v = a • u + b • v - v := by module
  have hsum : a • u + (b - 1) • v = 0 := by
    rw [h2, h]
    module
  have hind := w5cD6_indep_of_not_collinear3_p28 hnc hsum
  exact ⟨hind.1, by linarith [hind.2]⟩

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES` (NUXCOEA.hl:4565). -/
theorem DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)) =
      azim 0 v2 (rhoNode1 FF v2) (epPair_p28 FF v2) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnch
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  have hidx : l + k - 1 = l + (k - 1) := by omega
  have hncep : ¬ Collinear3 0 v1 (w (l + k - 1)) := by
    rw [hk, hl1] at hnc
    rwa [← hidx] at hnc
  obtain ⟨h0v1, h0ep, hv1ep⟩ := w5cD6_ne_of_not_collinear3_p28 hncep
  have haff' : v2 ∈ affGt {0} {v1, w (l + k - 1)} := by
    rw [hk, hl, hl1] at haff
    rwa [← hidx] at haff
  obtain ⟨r0, s0, hr0, hs0, hcone⟩ : ∃ r0 s0 : ℝ, 0 < r0 ∧ 0 < s0 ∧
      v2 = r0 • v1 + s0 • w (l + k - 1) := by
    obtain ⟨f, hfin, hsum, hpos, hone⟩ := haff'
    rw [sum_insert_pair_v hfin h0v1 h0ep hv1ep] at hsum
    exact ⟨f v1, f (w (l + k - 1)), hpos v1 (by simp), hpos _ (by simp),
      by rw [hsum]; module⟩
  obtain ⟨ec, hec, hpropc⟩ := w5cD6_cone_coeff_pos_p28 x1 x2 x5 r0 h1 h2 h5 hr0 hup
  obtain ⟨ev, hev, hpropv⟩ := DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28 s w k l
    v1 v2 x1 x2 x5 (-1) hk3 hk hs hm hl hl1 hx1 hx2 hx5 rfl
  refine ⟨min (min e0 ec) ev, lt_min (lt_min he0 hec) hev, ?_⟩
  rintro t ⟨ht1, ht2⟩
  have hle0 : min (min e0 ec) ev ≤ e0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hlec : min (min e0 ec) ev ≤ ec := le_trans (min_le_left _ _) (min_le_right _ _)
  have hlev : min (min e0 ec) ev ≤ ev := min_le_right _ _
  have ht_e0 : -e0 < t ∧ t < e0 := ⟨by linarith, by linarith⟩
  have ht_ec : -ec < t ∧ t < ec := ⟨by linarith, by linarith⟩
  have ht_ev : -ev < t ∧ t < ev := ⟨by linarith, by linarith⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hvid : ∀ u : V3, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u 0 = u := by
      intro u
      rw [v5apply_p28 x1 x5 x2 v1 v2 u 0]
      by_cases hu : u = v2
      · rw [if_pos hu, hu, sub_zero]
        exact deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
      · exact if_neg hu
    have hFF0 : deformedFF_p28 x1 x5 x2 v1 v2 0 FF = FF := by
      rw [deformedFF_p28]
      have hid : (fun uv : V3 × V3 => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 0,
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 0)) = id := by
        funext uv
        simp only [id, hvid]
      rw [hid, Set.image_id]
    rw [hvid v2, hFF0]
  · set d : V3 := v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t with hddef
    have hd_eq : d = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
      rw [hddef]
      exact w5cD6_dt_split_p28 v1 v2 x1 x2 x5 t h1 hx1 hx2 hx5
    have hBpos : 0 < w5cD6_cB x1 x2 x5 t :=
      w5cD6_cB_pos x1 x2 x5 t (hprop0 t ht_e0) hup
    have hdval : d = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
      rw [hddef, v5apply_p28, if_pos rfl]
    have hdv2 : d ≠ v2 := by
      intro hcon
      rw [hdval] at hcon
      have hde : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) = v2 - v1 :=
        eq_sub_of_add_eq hcon
      have hnorm := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup
        (le_of_lt (hprop0 t ht_e0)) hx1 hx2 hx5).1
      rw [hde, hx5] at hnorm
      exact ht0 (by linarith)
    have hdall : ∀ i : ℕ, d ≠ w i := by
      intro i hcon
      have hwi : w (i % k) = w i := by
        apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
        rw [hk, Nat.mod_mod]
      rw [← hwi] at hcon
      by_cases hres : (i % k) % k = l % k
      · have hwv : w (i % k) = v2 := by
          have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := i % k) (j1 := l) (by rw [hk]; exact hres)
          rwa [hl] at h
        rw [hwv] at hcon
        exact hdv2 hcon
      · rw [hdval] at hcon
        exact hpropv t (i % k) ⟨by linarith, by linarith, hres⟩ hcon
    have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
        x = w (l + k - 1) := by
      intro x hx
      obtain ⟨j, hj⟩ := hx
      rw [Prod.mk.injEq] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hres : (j + 1) % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
        rwa [hk] at h
      have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
      rw [h, hj1]
    have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
        y = w (l + 1) := by
      intro y hy
      obtain ⟨j, hj⟩ := hy
      rw [Prod.mk.injEq] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hres : j % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
        rwa [hk] at h
      have hres2 : (j + 1) % k = (l + 1) % k := by
        rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
      rw [← hj2, h]
    have hrhoFF : rhoNode1 FF v2 = v1 := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [← hFF]
        exact ⟨l, by rw [Prod.mk.injEq]; exact ⟨hl, hl1⟩⟩
      · intro y hy
        exact (hsucc y (by rwa [← hFF] at hy)).trans hl1
    have hepFF : epPair_p28 FF v2 = w (l + k - 1) := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [← hFF]
        refine ⟨l + k - 1, ?_⟩
        rw [Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        have hmod : ((l + k - 1) + 1) % k = l % k := by
          rw [show (l + k - 1) + 1 = l + k by omega, Nat.add_mod_right]
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := (l + k - 1) + 1) (j1 := l) (by rw [hk]; exact hmod)
        rw [h, hl]
      · intro a ha
        exact hpred a (by rwa [← hFF] at ha)
    have hepne : w (l + k - 1) ≠ v2 := by
      intro hcon
      have h : (l + k - 1) % k = l % k := by
        have hh := W_IN_BB_FUN_EQ_p28 s w (l + k - 1) l hs hbb (by rw [hcon, hl])
        rwa [hk] at hh
      rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · subst hl0
        rw [Nat.zero_add, Nat.zero_mod] at h
        have hlt : k - 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have h1 : l + k - 1 = (l - 1) + k := by omega
        rw [h1, Nat.add_mod_right] at h
        have h2 : l = (l - 1) + 1 := by omega
        rw [h2] at h
        exact succModNe_p28 (i := l - 1) (by omega) h.symm
    have hout : ∀ y : V3, (d, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → y = v1 := by
      intro y hy
      rw [deFFmem_p28 hFF] at hy
      obtain ⟨i, hdi, hyi⟩ := hy
      have hwi2 : w i = v2 := by
        by_contra hne
        rw [v5apply_p28, if_neg hne] at hdi
        exact hdall i hdi
      have hres : i % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w i l hs hbb (by rw [hwi2, hl])
        rwa [hk] at h
      have hw1 : w (i + 1) = v1 := by
        have hres2 : (i + 1) % k = (l + 1) % k := by
          rw [Nat.add_mod i 1 k, Nat.add_mod l 1 k, hres]
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := i + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
        rw [h, hl1]
      rw [hyi, hw1, v5apply_p28, if_neg hv12]
    have hin : ∀ a : V3, (a, d) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → a = w (l + k - 1) := by
      intro a ha
      rw [deFFmem_p28 hFF] at ha
      obtain ⟨i, hai, hdi⟩ := ha
      have hwi2 : w (i + 1) = v2 := by
        by_contra hne
        rw [v5apply_p28, if_neg hne] at hdi
        exact hdall (i + 1) hdi
      have hres : (i + 1) % k = l % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) l hs hbb (by rw [hwi2, hl])
        rwa [hk] at h
      have hres2 : (l + k - 1) % k = i % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
      have hwi : w i = w (l + k - 1) := by
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := l + k - 1) (j1 := i) (by rw [hk]; exact hres2)
        exact h.symm
      have hwit : w i ≠ v2 := by
        intro hcon
        have h : i % k = (i + 1) % k := by
          have hh := W_IN_BB_FUN_EQ_p28 s w i (i + 1) hs hbb (by rw [hcon, hwi2])
          rwa [hk] at hh
        exact succModNe_p28 (i := i) (by omega) h.symm
      have hepne' : w (l + k - 1) ≠ v2 := by rw [← hwi]; exact hwit
      rw [hai, hwi, v5apply_p28, if_neg hepne']
    have hrhoL : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) d = v1 := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [deFFmem_p28 hFF]
        refine ⟨l, ?_, ?_⟩
        · rw [hl]
        · rw [hl1, v5apply_p28, if_neg hv12]
      · intro y hy
        exact hout y hy
    have hepL : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) d = w (l + k - 1) := by
      refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
      · rw [deFFmem_p28 hFF]
        refine ⟨l + k - 1, ?_, ?_⟩
        · rw [v5apply_p28, if_neg hepne]
        · have hmod : ((l + k - 1) + 1) % k = l % k := by
            rw [show (l + k - 1) + 1 = l + k by omega, Nat.add_mod_right]
          have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := (l + k - 1) + 1) (j1 := l) (by rw [hk]; exact hmod)
          rw [h, hl, ← hddef]
      · intro a ha
        exact hin a ha
    rw [hrhoL, hepL, hrhoFF, hepFF]
    have hdcone : d = (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0) • v1
        + (w5cD6_cB x1 x2 x5 t * s0) • w (l + k - 1) := by
      rw [hd_eq, hcone]
      module
    have hpi : azim 0 d v1 (w (l + k - 1)) = Real.pi :=
      w5cD6_azim_pi_of_pos_combo_p28
        (u := v1) (v := w (l + k - 1)) (x := d)
        (r := w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0)
        (s := w5cD6_cB x1 x2 x5 t * s0)
        (hpropc t ht_ec) (mul_pos hBpos hs0) hncep hdcone
    have hRHS : azim 0 v2 v1 (w (l + k - 1)) = Real.pi := by
      rw [hk, hl, hl1] at haz
      rwa [← hidx] at haz
    rw [hpi, hRHS]


/-- HOL `V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES` (NUXCOEA.hl:4698). -/
theorem V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t) =
      v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by

  rw [ha] at hni
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnc
  have hd_ne_v1 : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ v1 := by
    have h := hni t (l + 1) ⟨het, hte, succModNe_p28 (k := k) (i := l) (by omega)⟩
    rwa [hl1] at h
  rw [v5apply_p28 x1 x5 x2 v1 v2 v1 t, if_neg hv12]
  refine w5cD6_epsilon_eq_of_unique_p28
    (a := v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) ?_ ?_
  · rw [deFFmem_p28 hFF]
    refine ⟨l, ?_, ?_⟩
    · rw [hl, v5apply_p28 x1 x5 x2 v1 v2 v2 t, if_pos rfl]
    · rw [hl1, v5apply_p28 x1 x5 x2 v1 v2 v1 t, if_neg hv12]
  · intro y hy
    rw [deFFmem_p28 hFF] at hy
    obtain ⟨i, hy1, hy2⟩ := hy
    rw [hy1]
    by_cases hw2 : w (i + 1) = v2
    · exfalso
      rw [hw2, v5apply_p28 x1 x5 x2 v1 v2 v2 t, if_pos rfl] at hy2
      exact hd_ne_v1 hy2.symm
    · have hwi : w (i + 1) = v1 := by
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg hw2] at hy2
        exact hy2.symm
      have hres : (i + 1) % k = (l + 1) % k := by
        have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) (l + 1) hs hbb (by rw [hwi, hl1])
        rwa [hk] at h
      have hres' : i % k = l % k := by
        have h1 : (1 + i) % k = (1 + l) % k := by
          rw [Nat.add_comm 1 i, Nat.add_comm 1 l]
          exact hres
        exact Nat.ModEq.add_left_cancel' 1 h1
      have hwi2 : w i = v2 := by
        have hper := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := i) (j1 := l) (by rw [hk]; exact hres')
        rwa [hl] at hper
      rw [hwi2, v5apply_p28 x1 x5 x2 v1 v2 v2 t, if_pos rfl]

/-- HOL `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES` (NUXCOEA.hl:4787). -/
theorem V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (v1, a') ∈ FF := by

  intro a'
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnc
  have hv1pred : v1 ≠ w (l + k - 1) := by
    intro hcon
    have h0 : (l + 1 + (k - 2)) % k = (l + 1 + 0) % k := by
      rw [Nat.add_zero, show l + 1 + (k - 2) = l + k - 1 by omega]
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 1) (l + k - 1) hs hbb (by rw [hl1, hcon])
      rw [hk] at hh
      exact hh.symm
    have h2 : (k - 2) ≡ 0 [MOD k] := Nat.ModEq.add_left_cancel' (l + 1) h0
    have h3 : (k - 2) % k = 0 := by
      have h2' : (k - 2) % k = 0 % k := h2
      simpa using h2'
    rw [Nat.mod_eq_of_lt (by omega : k - 2 < k)] at h3
    omega
  have hv1V : v1 ∈ V := by
    rw [← hV]
    exact ⟨l + 1, hl1⟩
  rw [v5apply_p28 x1 x5 x2 v1 v2 v1 t, if_neg hv12]
  exact w5cD6_eqInFF_out_p28 s w k l v1 v2 x1 x2 x5 a e t FF V hk3 hk hs hm hl
    h1 h2 h5 hnc hx1 hx2 hx5 ha he het hni hte hFF hV v1 a' hv12 hv1pred hv1V

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES` (NUXCOEA.hl:4905). -/
theorem DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)) =
      azim 0 v1 (rhoNode1 FF v1) (epPair_p28 FF v1) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  obtain ⟨-, -, hv12⟩ := w5cD6_ne_of_not_collinear3_p28 hnch
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  refine ⟨min e0 x5, lt_min he0 h5, ?_⟩
  rintro t ⟨ht1, ht2⟩
  have ht_e0 : -e0 < t ∧ t < e0 :=
    ⟨by linarith [min_le_left e0 x5], by linarith [min_le_left e0 x5]⟩
  have ht_x5 : t < x5 := by linarith [min_le_right e0 x5]
  have hBpos : 0 < w5cD6_cB x1 x2 x5 t :=
    w5cD6_cB_pos x1 x2 x5 t (hprop0 t ht_e0) hup
  set d : V3 := v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t with hddef
  have hdval : d = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [hddef, v5apply_p28, if_pos rfl]
  have hd_eq : d = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
    rw [hddef]
    exact w5cD6_dt_split_p28 v1 v2 x1 x2 x5 t h1 hx1 hx2 hx5
  have hdv1 : d ≠ v1 := by
    intro hcon
    rw [hdval] at hcon
    have hde : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) = 0 := by
      calc v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t)
          = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 - v1 := by
            module
        _ = v1 - v1 := by rw [hcon]
        _ = 0 := by module
    have hnorm := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup
      (le_of_lt (hprop0 t ht_e0)) hx1 hx2 hx5).1
    have hnorm0 : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t)‖ ^ 2 = 0 := by
      rw [hde, norm_zero]
      norm_num
    rw [hnorm0] at hnorm
    linarith
  have hw2ne : w (l + 2) ≠ v2 := by
    intro hcon
    have h : (l + 2) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + 2) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    exact w5cD6_mod_add_ne_p28 (l := l) (d := 2) (by norm_num) (by omega) h
  have hout : ∀ y : V3, (v1, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → y = w (l + 2) := by
    intro y hy
    rw [deFFmem_p28 hFF] at hy
    obtain ⟨i, hdi, hyi⟩ := hy
    have hwi2 : w i ≠ v2 := by
      intro hcon
      rw [hcon, v5apply_p28, if_pos rfl] at hdi
      exact hdv1 (hdval.trans hdi.symm)
    have hdi' : w i = v1 := by
      rw [hdi, v5apply_p28, if_neg hwi2]
    have hres : i % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w i (l + 1) hs hbb (by rw [hdi', hl1])
      rwa [hk] at h
    have hres2 : (i + 1) % k = (l + 2) % k := by
      have h : (i + 1) % k = ((l + 1) + 1) % k := by
        rw [Nat.add_mod i 1 k, Nat.add_mod (l + 1) 1 k, hres]
      rwa [show l + 1 + 1 = l + 2 by omega] at h
    have hw2 : w (i + 1) = w (l + 2) :=
      modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := i + 1) (j1 := l + 2)
        (by rw [hk]; exact hres2)
    rw [hyi, hw2, v5apply_p28, if_neg hw2ne]
  have hin : ∀ a : V3, (a, v1) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → a = d := by
    intro a ha
    rw [deFFmem_p28 hFF] at ha
    obtain ⟨i, hai, hdi⟩ := ha
    have hwi2 : w (i + 1) ≠ v2 := by
      intro hcon
      rw [hcon, v5apply_p28, if_pos rfl] at hdi
      exact hdv1 (hdval.trans hdi.symm)
    have hdi' : w (i + 1) = v1 := by
      rw [hdi, v5apply_p28, if_neg hwi2]
    have hres : (i + 1) % k = (l + 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) (l + 1) hs hbb (by rw [hdi', hl1])
      rwa [hk] at h
    have hres2 : i % k = l % k := Nat.ModEq.add_right_cancel' 1 hres
    have hwi : w i = v2 := by
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := i) (j1 := l)
        (by rw [hk]; exact hres2)
      rwa [hl] at h
    rw [hai, hwi, v5apply_p28, if_pos rfl]
    rw [hddef, v5apply_p28, if_pos rfl]
  have hrhoFF : rhoNode1 FF v1 = w (l + 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      refine ⟨l + 1, ?_⟩
      rw [Prod.mk.injEq]
      exact ⟨hl1, by rw [show l + 1 + 1 = l + 2 by omega]⟩
    · intro y hy
      exact w5cD6_rho_succ_p28 s w k (l + 1) hk hk3 hs hbb y
        (by rw [hl1]; rwa [← hFF] at hy)
  have hepFF : epPair_p28 FF v1 = v2 := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      exact ⟨l, by rw [Prod.mk.injEq]; exact ⟨hl, hl1⟩⟩
    · intro a ha
      have h := w5cD6_pred_p28 s w k (l + 1) hk hk3 hs hbb a
        (by rw [hl1]; rwa [← hFF] at ha)
      rw [h]
      rw [show l + 1 + k - 1 = l + k by omega]
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
  have hrhoL : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v1 = w (l + 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l + 1, ?_, ?_⟩
      · rw [hl1, v5apply_p28, if_neg hv12]
      · rw [show l + 1 + 1 = l + 2 by omega, v5apply_p28, if_neg hw2ne]
    · intro y hy
      exact hout y hy
  have hepL : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v1 = d := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l, ?_, ?_⟩
      · rw [hl]
      · rw [hl1, v5apply_p28, if_neg hv12]
    · intro a ha
      exact hin a ha
  rw [v5apply_p28 x1 x5 x2 v1 v2 v1 t, if_neg hv12, hrhoL, hepL, hrhoFF, hepFF]
  have hd2 : d = w5cD6_cB x1 x2 x5 t • v2 + w5cD6_cA x1 x2 x5 t • v1 := by
    rw [hd_eq]
    module
  rw [hd2]
  exact w5cD6_azim_shift_smul_snd_p28 v1 (w (l + 2)) v2 (w5cD6_cB x1 x2 x5 t)
    (w5cD6_cA x1 x2 x5 t) hBpos


/-- HOL `V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES` (NUXCOEA.hl:5052). -/
theorem V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∀ a' : V3,
      (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (a', w (l + k - 1)) ∈ FF := by

  intro a'
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hu_ne_v2 : w (l + k - 1) ≠ v2 := by
    intro hcon
    have h := W_IN_BB_FUN_EQ_p28 s w (l + k - 1) l hs hbb (by rw [hcon, hl])
    rw [hk] at h
    have h' : (l + (k - 1)) % k = l % k := by
      rwa [show l + (k - 1) = l + k - 1 by omega]
    exact w5cD6_mod_add_ne_p28 (l := l) (d := k - 1) (k := k) (by omega) (by omega) h'
  have hu_ne_v1 : w (l + k - 1) ≠ w (l + 1) := by
    intro hcon
    have h := W_IN_BB_FUN_EQ_p28 s w (l + k - 1) (l + 1) hs hbb hcon
    rw [hk] at h
    have h' : (l + 1 + (k - 2)) % k = (l + 1) % k := by
      rwa [show l + 1 + (k - 2) = l + k - 1 by omega]
    exact w5cD6_mod_add_ne_p28 (l := l + 1) (d := k - 2) (k := k) (by omega) (by omega) h'
  have huV : w (l + k - 1) ∈ V := by
    rw [← hV]
    exact ⟨l + k - 1, rfl⟩
  rw [v5apply_p28 x1 x5 x2 v1 v2 (w (l + k - 1)) t, if_neg hu_ne_v2]
  exact w5cD6_eqInFF_in_p28 s w k l v1 v2 x1 x2 x5 a e t FF V hk3 hk hs hm hl
    h1 h2 h5 hnc hx1 hx2 hx5 ha he het hni hte hFF hV a' (w (l + k - 1))
    hu_ne_v2 hu_ne_v1 huV

/-- HOL `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES` (NUXCOEA.hl:5177).
NEEDS (mis-port): as with `V3_DEFOR_EQ_IN_FF_SUB_MK` above, HOL's statement
uses the OUTGOING epsilon at `w (l + k - 1)` (singleton `{deform}` from the
edge `(w (l + k - 1), w l)`), while the ported incoming `epPair_p28` at that
point yields `w (l + k - 2)`; not provable as stated. -/
theorem V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t) =
      v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
  sorry

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES` (NUXCOEA.hl:5264). -/
theorem DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t)) =
      azim 0 (w (l + k - 1)) (rhoNode1 FF (w (l + k - 1)))
        (epPair_p28 FF (w (l + k - 1))) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  have hidx : l + k - 1 = l + (k - 1) := by omega
  have hncep : ¬ Collinear3 0 v1 (w (l + k - 1)) := by
    rw [hk, hl1] at hnc
    rwa [← hidx] at hnc
  obtain ⟨h0v1, h0ep, hv1ep⟩ := w5cD6_ne_of_not_collinear3_p28 hncep
  have haff' : v2 ∈ affGt {0} {v1, w (l + k - 1)} := by
    rw [hk, hl, hl1] at haff
    rwa [← hidx] at haff
  obtain ⟨r0, s0, hr0, hs0, hcone⟩ : ∃ r0 s0 : ℝ, 0 < r0 ∧ 0 < s0 ∧
      v2 = r0 • v1 + s0 • w (l + k - 1) := by
    obtain ⟨f, hfin, hsum, hpos, hone⟩ := haff'
    rw [sum_insert_pair_v hfin h0v1 h0ep hv1ep] at hsum
    exact ⟨f v1, f (w (l + k - 1)), hpos v1 (by simp), hpos _ (by simp),
      by rw [hsum]; module⟩
  obtain ⟨ec, hec, hpropc⟩ := w5cD6_cone_coeff_pos_p28 x1 x2 x5 r0 h1 h2 h5 hr0 hup
  refine ⟨min e0 ec, lt_min he0 hec, ?_⟩
  rintro t ⟨ht1, ht2⟩
  have ht_e0 : -e0 < t ∧ t < e0 :=
    ⟨by linarith [min_le_left e0 ec], by linarith [min_le_left e0 ec]⟩
  have ht_ec : -ec < t ∧ t < ec :=
    ⟨by linarith [min_le_right e0 ec], by linarith [min_le_right e0 ec]⟩
  have hBpos : 0 < w5cD6_cB x1 x2 x5 t :=
    w5cD6_cB_pos x1 x2 x5 t (hprop0 t ht_e0) hup
  have halpha : 0 < w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0 := hpropc t ht_ec
  set d : V3 := v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t with hddef
  have hdval : d = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [hddef, v5apply_p28, if_pos rfl]
  have hd_eq : d = w5cD6_cA x1 x2 x5 t • v1 + w5cD6_cB x1 x2 x5 t • v2 := by
    rw [hddef]
    exact w5cD6_dt_split_p28 v1 v2 x1 x2 x5 t h1 hx1 hx2 hx5
  have hdcone : d = (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0) • v1
      + (w5cD6_cB x1 x2 x5 t * s0) • w (l + k - 1) := by
    rw [hd_eq, hcone]
    module
  have hdep : d ≠ w (l + k - 1) := by
    intro hcon
    have h2' : (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0) • v1
        + (w5cD6_cB x1 x2 x5 t * s0) • w (l + k - 1) = w (l + k - 1) := by
      rw [← hdcone]
      exact hcon
    exact halpha.ne' (w5cD6_smul_coeff_eq_p28 hncep h2').1
  have hepne : w (l + k - 1) ≠ v2 := by
    intro hcon
    have h : (l + k - 1) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + k - 1) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · subst hl0
      rw [Nat.zero_add, Nat.zero_mod] at h
      have hlt : k - 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have h1' : l + k - 1 = (l - 1) + k := by omega
      rw [h1', Nat.add_mod_right] at h
      have h2' : l = (l - 1) + 1 := by omega
      rw [h2'] at h
      exact succModNe_p28 (i := l - 1) (by omega) h.symm
  have hwk2ne : w (l + k - 2) ≠ v2 := by
    intro hcon
    have h : (l + k - 2) % k = l % k := by
      have hh := W_IN_BB_FUN_EQ_p28 s w (l + k - 2) l hs hbb (by rw [hcon, hl])
      rwa [hk] at hh
    have hidx2 : l + k - 2 = l + (k - 2) := by omega
    rw [hidx2] at h
    exact w5cD6_mod_add_ne_p28 (l := l) (d := k - 2) (by omega) (by omega) h
  have hout : ∀ y : V3, (w (l + k - 1), y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF → y = d := by
    intro y hy
    rw [deFFmem_p28 hFF] at hy
    obtain ⟨i, hdi, hyi⟩ := hy
    have hwi2 : w i = w (l + k - 1) := by
      by_cases hcon : w i = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact hdep (hdval.trans hdi.symm)
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : i % k = (l + k - 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w i (l + k - 1) hs hbb hwi2
      rwa [hk] at h
    have hres2 : (i + 1) % k = ((l + k - 1) + 1) % k := by
      have h : (i + 1) % k = (i % k + 1) % k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      have h2 : ((l + k - 1) + 1) % k = ((l + k - 1) % k + 1) % k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      rw [h, h2, hres]
    have hw2 : w (i + 1) = w ((l + k - 1) + 1) :=
      modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := i + 1) (j1 := (l + k - 1) + 1) (by rw [hk]; exact hres2)
    rw [hyi, hw2]
    have hw3 : w ((l + k - 1) + 1) = v2 := by
      rw [show (l + k - 1) + 1 = l + k by omega]
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
    rw [hw3, v5apply_p28, if_pos rfl, hddef, v5apply_p28, if_pos rfl]
  have hin : ∀ a : V3, (a, w (l + k - 1)) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF →
      a = w (l + k - 2) := by
    intro a ha
    rw [deFFmem_p28 hFF] at ha
    obtain ⟨i, hai, hdi⟩ := ha
    have hwi2 : w (i + 1) = w (l + k - 1) := by
      by_cases hcon : w (i + 1) = v2
      · exfalso
        rw [hcon, v5apply_p28, if_pos rfl] at hdi
        exact hdep (hdval.trans hdi.symm)
      · rw [v5apply_p28, if_neg hcon] at hdi
        exact hdi.symm
    have hres : (i + 1) % k = (l + k - 1) % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (i + 1) (l + k - 1) hs hbb hwi2
      rwa [hk] at h
    have hres2 : i % k = (l + k - 2) % k := by
      have h' : i + 1 ≡ (l + k - 2) + 1 [MOD k] := by
        show (i + 1) % k = ((l + k - 2) + 1) % k
        rw [show (l + k - 2) + 1 = l + k - 1 by omega]
        exact hres
      exact Nat.ModEq.add_right_cancel' 1 h'
    have hwi : w i = w (l + k - 2) :=
      modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := i) (j1 := l + k - 2) (by rw [hk]; exact hres2)
    rw [hai, hwi, v5apply_p28, if_neg hwk2ne]
  have hrhoFF : rhoNode1 FF (w (l + k - 1)) = v2 := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      refine ⟨l + k - 1, ?_⟩
      rw [Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [show (l + k - 1) + 1 = l + k by omega]
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
    · intro y hy
      have h := w5cD6_rho_succ_p28 s w k (l + k - 1) hk hk3 hs hbb y (by rwa [← hFF] at hy)
      rw [h, show l + k - 1 + 1 = l + k by omega]
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
        (by rw [hk, Nat.add_mod_right])]
      exact hl
  have hepFF : epPair_p28 FF (w (l + k - 1)) = w (l + k - 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [← hFF]
      refine ⟨l + k - 2, ?_⟩
      rw [Prod.mk.injEq]
      exact ⟨rfl, by rw [show (l + k - 2) + 1 = l + k - 1 by omega]⟩
    · intro a ha
      have h := w5cD6_pred_p28 s w k (l + k - 1) hk hk3 hs hbb a (by rwa [← hFF] at ha)
      rw [h]
      rw [show (l + k - 1) + k - 1 = (l + k - 2) + k by omega]
      rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := (l + k - 2) + k) (j1 := l + k - 2) (by rw [hk, Nat.add_mod_right])]
  have hrhoL : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) (w (l + k - 1)) = d := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l + k - 1, ?_, ?_⟩
      · rw [v5apply_p28, if_neg hepne]
      · rw [show (l + k - 1) + 1 = l + k by omega]
        rw [modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1 (j := l + k) (j1 := l)
          (by rw [hk, Nat.add_mod_right])]
        rw [hl, v5apply_p28, if_pos rfl, ← hdval]
    · intro y hy
      exact hout y hy
  have hepL : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) (w (l + k - 1))
      = w (l + k - 2) := by
    refine w5cD6_epsilon_eq_of_unique_p28 ?_ ?_
    · rw [deFFmem_p28 hFF]
      refine ⟨l + k - 2, ?_, ?_⟩
      · rw [v5apply_p28, if_neg hwk2ne]
      · rw [show (l + k - 2) + 1 = l + k - 1 by omega, v5apply_p28, if_neg hepne]
    · intro a ha
      exact hin a ha
  rw [v5apply_p28 x1 x5 x2 v1 v2 (w (l + k - 1)) t, if_neg hepne,
    hrhoL, hepL, hrhoFF, hepFF]
  rw [hdcone, hcone,
    w5cD6_azim_shift_smul_fst_p28 (w (l + k - 1)) v1 (w (l + k - 2))
      (w5cD6_cA x1 x2 x5 t + w5cD6_cB x1 x2 x5 t * r0) (w5cD6_cB x1 x2 x5 t * s0) halpha,
    w5cD6_azim_shift_smul_fst_p28 (w (l + k - 1)) v1 (w (l + k - 2)) r0 s0 hr0]


/-- HOL `V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES` (NUXCOEA.hl:5404). -/
theorem V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) (hv : v ≠ w (l + k - 1)) (hv2 : v ≠ v2) (hv1 : v ≠ v1)
    (hvV : v ∈ V) :
    ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (v, a') ∈ FF := by
  rw [ha] at hni
  intro a'
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hvid0 : ∀ u : V3, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u 0 = u := by
    intro u
    rw [v5apply_p28 x1 x5 x2 v1 v2 u 0]
    by_cases hu : u = v2
    · rw [if_pos hu, hu, sub_zero]
      exact deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
    · exact if_neg hu
  have hFF0 : deformedFF_p28 x1 x5 x2 v1 v2 0 FF = FF := by
    rw [deformedFF_p28]
    have hid : (fun uv : V3 × V3 => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 0,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 0)) = id := by
      funext uv
      simp only [id, hvid0]
    rw [hid, Set.image_id]
  have hV' : ∀ u : V3, u ∈ V → ∃ j : ℕ, w j = u := by
    intro u hu
    have hmem : u ∈ Set.range w := by rw [hV]; exact hu
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = w (l + k - 1) := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
      rwa [hk] at h
    have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
    rw [h, hj1]
  have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = w (l + 1) := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + 1) % k := by
      rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
    rw [← hj2, h]
  have hdval : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [v5apply_p28, if_pos rfl]
  have hdall_of : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 →
      ∀ j : ℕ, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ w j := by
    intro hdv2 j hcon
    have hwi2 : w (j % k) = w j := by
      apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (j % k) j hs hbb
      rw [hk, Nat.mod_mod]
    rw [← hwi2] at hcon
    by_cases hres : (j % k) % k = l % k
    · have hwv : w (j % k) = v2 := by
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := j % k) (j1 := l) (by rw [hk]; exact hres)
        rwa [hl] at h
      rw [hwv] at hcon
      exact hdv2 hcon
    · exact hni t (j % k) ⟨het, hte, hres⟩ (hdval.symm.trans hcon)
  have huniq : ∀ u y : V3, u ≠ v2 → u ≠ w (l + k - 1) → u ∈ V →
      ((u, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (u, y) ∈ FF) := by
    intro u y hu2 huep huV
    constructor
    · intro hmem
      rw [deFFmem_p28 hFF] at hmem
      obtain ⟨i, hu, hy⟩ := hmem
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hu
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hy
      by_cases hwi : w i = v2
      · rw [if_pos hwi] at hu
        have hdv2 : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 := by
          intro hcon
          exact hu2 (hu.trans (hdval.symm.trans hcon))
        obtain ⟨jj, hj⟩ := hV' u huV
        have hu' : u = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t := hu.trans hdval.symm
        exact absurd (hu'.symm.trans hj.symm) (hdall_of hdv2 jj)
      · rw [if_neg hwi] at hu
        by_cases hw2 : w (i + 1) = v2
        · rw [if_pos hw2] at hy
          have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (u, v2)
            rw [Prod.mk.injEq]
            exact ⟨hu.symm, hw2⟩
          exact absurd (hpred u hpair) huep
        · rw [if_neg hw2] at hy
          rw [← hFF]
          refine ⟨i, ?_⟩
          show (w i, w (i + 1)) = (u, y)
          rw [Prod.mk.injEq]
          exact ⟨hu.symm, hy.symm⟩
    · intro hmem
      have hmem' : (u, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
        rwa [← hFF] at hmem
      obtain ⟨i, hi⟩ := hmem'
      rw [Prod.mk.injEq] at hi
      obtain ⟨hi1, hi2⟩ := hi
      rw [deFFmem_p28 hFF]
      refine ⟨i, ?_, ?_⟩
      · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t, if_neg (by rw [hi1]; exact hu2)]
        exact hi1.symm
      · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t]
        by_cases hw2 : w (i + 1) = v2
        · exfalso
          have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (u, v2)
            rw [Prod.mk.injEq]
            exact ⟨hi1, hw2⟩
          exact huep (hpred u hpair)
        · rw [if_neg hw2]
          exact hi2.symm
  have hvne : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t = v := by
    rw [v5apply_p28, if_neg hv2]
  by_cases ht0 : t = 0
  · subst ht0
    rw [hvid0 v, hFF0]
  · rw [hvne]
    exact huniq v a' hv2 hv hvV


/-- HOL `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES` (NUXCOEA.hl:5513). -/
theorem V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28 (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
    (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
    (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
    (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
    (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
    (het : -e < t)
    (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
      v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
    (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) (hv : v ≠ w (l + k - 1)) (hv2 : v ≠ v2) (hv1 : v ≠ v1)
    (hvV : v ∈ V) :
    ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
      (a', v) ∈ FF := by
  rw [ha] at hni
  intro a'
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnc ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  have hvid0 : ∀ u : V3, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u 0 = u := by
    intro u
    rw [v5apply_p28 x1 x5 x2 v1 v2 u 0]
    by_cases hu : u = v2
    · rw [if_pos hu, hu, sub_zero]
      exact deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
    · exact if_neg hu
  have hFF0 : deformedFF_p28 x1 x5 x2 v1 v2 0 FF = FF := by
    rw [deformedFF_p28]
    have hid : (fun uv : V3 × V3 => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 0,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 0)) = id := by
      funext uv
      simp only [id, hvid0]
    rw [hid, Set.image_id]
  have hV' : ∀ u : V3, u ∈ V → ∃ j : ℕ, w j = u := by
    intro u hu
    have hmem : u ∈ Set.range w := by rw [hV]; exact hu
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = w (l + k - 1) := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
      rwa [hk] at h
    have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
    rw [h, hj1]
  have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = w (l + 1) := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + 1) % k := by
      rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
    rw [← hj2, h]
  have hdval : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t
      = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
    rw [v5apply_p28, if_pos rfl]
  have hdall_of : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 →
      ∀ j : ℕ, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ w j := by
    intro hdv2 j hcon
    have hwi2 : w (j % k) = w j := by
      apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (j % k) j hs hbb
      rw [hk, Nat.mod_mod]
    rw [← hwi2] at hcon
    by_cases hres : (j % k) % k = l % k
    · have hwv : w (j % k) = v2 := by
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := j % k) (j1 := l) (by rw [hk]; exact hres)
        rwa [hl] at h
      rw [hwv] at hcon
      exact hdv2 hcon
    · exact hni t (j % k) ⟨het, hte, hres⟩ (hdval.symm.trans hcon)
  have huniq : ∀ y u : V3, u ≠ v2 → u ≠ v1 → u ∈ V →
      ((y, u) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (y, u) ∈ FF) := by
    intro y u hu2 hu1 huV
    obtain ⟨jj, hj⟩ := hV' u huV
    constructor
    · intro hmem
      rw [deFFmem_p28 hFF] at hmem
      obtain ⟨i, hy, hu⟩ := hmem
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hy
      rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hu
      by_cases hw2 : w (i + 1) = v2
      · rw [if_pos hw2] at hu
        have hdv2 : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ≠ v2 := by
          intro hcon
          exact hu2 (hu.trans (hdval.symm.trans hcon))
        have hu' : u = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t := hu.trans hdval.symm
        exact absurd (hu'.symm.trans hj.symm) (hdall_of hdv2 jj)
      · rw [if_neg hw2] at hu
        by_cases hwi : w i = v2
        · rw [if_pos hwi] at hy
          have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (v2, u)
            rw [Prod.mk.injEq]
            exact ⟨hwi, hu.symm⟩
          exact absurd ((hsucc u hpair).trans hl1) hu1
        · rw [if_neg hwi] at hy
          rw [← hFF]
          refine ⟨i, ?_⟩
          show (w i, w (i + 1)) = (y, u)
          rw [Prod.mk.injEq]
          exact ⟨hy.symm, hu.symm⟩
    · intro hmem
      have hmem' : (y, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
        rwa [← hFF] at hmem
      obtain ⟨i, hi⟩ := hmem'
      rw [Prod.mk.injEq] at hi
      obtain ⟨hi1, hi2⟩ := hi
      rw [deFFmem_p28 hFF]
      refine ⟨i, ?_, ?_⟩
      · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t]
        by_cases hwi : w i = v2
        · exfalso
          have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (v2, u)
            rw [Prod.mk.injEq]
            exact ⟨hwi, hi2⟩
          exact hu1 ((hsucc u hpair).trans hl1)
        · rw [if_neg hwi]
          exact hi1.symm
      · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t, if_neg (by rw [hi2]; exact hu2)]
        exact hi2.symm
  have hvne : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t = v := by
    rw [v5apply_p28, if_neg hv2]
  by_cases ht0 : t = 0
  · subst ht0
    rw [hvid0 v, hFF0]
  · rw [hvne]
    exact huniq a' v hv2 hv1 hvV


/-- HOL `DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES` (NUXCOEA.hl:5620). -/
theorem DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ≠ w (l + k - 1) ∧ v ≠ v2 ∧
        v ≠ v1 ∧ v ∈ V →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
      azim 0 v (rhoNode1 FF v) (epPair_p28 FF v) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5
    hk hs hm hk3 hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨e0, he0, hprop0⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  set S : Finset ℕ := Finset.range k with hS
  have hstep : ∀ r : ℕ, r ∈ S → ∃ e : ℝ, 0 < e ∧
      (r % k ≠ l % k → ∀ t : ℝ, -e < t ∧ t < e →
        0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r)) := by
    intro r hr
    by_cases hne : r % k ≠ l % k
    · obtain ⟨e1, he1, hp1⟩ := notInVAuxTC_p28 s k l w v1 v2 x1 x2 x5 (-1)
        hk3 hk hs hm hl hl1 hx1 hx2 hx5 rfl r hne
      exact ⟨e1, he1, fun _ => hp1⟩
    · exact ⟨1, one_pos, fun hc => absurd hc hne⟩
  choose e he hprop using hstep
  let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
  have hSne : S.Nonempty := ⟨0, by rw [hS]; exact Finset.mem_range.mpr (by omega)⟩
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
  have hf0 : f r0 = e r0 hr0 := by simp only [f, dif_pos hr0]
  refine ⟨min (f r0) e0, lt_min (by rw [hf0]; exact he r0 hr0) he0, ?_⟩
  rintro t v ⟨ht1, ht2, hvne_ep, hvne_v2, hvne_v1, hvV⟩
  have ht_lo : -f r0 < t := by
    have h := min_le_left (f r0) e0; linarith
  have ht_hi : t < f r0 := by
    have h := min_le_left (f r0) e0; linarith
  have ht_e0 : 0 < upsX x1 (x5 - t) x2 :=
    hprop0 t ⟨by linarith [min_le_right (f r0) e0], by linarith [min_le_right (f r0) e0]⟩
  have hV' : ∀ u : V3, u ∈ V → ∃ j : ℕ, w j = u := by
    intro u hu
    have hmem : u ∈ Set.range w := by rw [hV]; exact hu
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  have hpred : ∀ x : V3, (x, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      x = w (l + k - 1) := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : (j + 1) % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w (j + 1) l hs hbb (by rw [hj2, hl])
      rwa [hk] at h
    have hres2 : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hres.symm hk3
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := l + k - 1) (j1 := j) (by rw [hk]; exact hres2)
    rw [h, hj1]
  have hsucc : ∀ y : V3, (v2, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) →
      y = w (l + 1) := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    rw [Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hres : j % k = l % k := by
      have h := W_IN_BB_FUN_EQ_p28 s w j l hs hbb (by rw [hj1, hl])
      rwa [hk] at h
    have hres2 : (j + 1) % k = (l + 1) % k := by
      rw [Nat.add_mod j 1 k, Nat.add_mod l 1 k, hres]
    have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
      (j := j + 1) (j1 := l + 1) (by rw [hk]; exact hres2)
    rw [← hj2, h]
  by_cases ht0 : t = 0
  · subst ht0
    have hvid : ∀ u : V3, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u 0 = u := by
      intro u
      rw [v5apply_p28 x1 x5 x2 v1 v2 u 0]
      by_cases hu : u = v2
      · rw [if_pos hu, hu, sub_zero]
        exact deforId_p28 v1 v2 x1 x2 x5 h1 hup hx1 hx2 hx5
      · exact if_neg hu
    have hFF0 : deformedFF_p28 x1 x5 x2 v1 v2 0 FF = FF := by
      rw [deformedFF_p28]
      have hid : (fun uv : V3 × V3 => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 0,
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 0)) = id := by
        funext uv
        simp only [id, hvid]
      rw [hid, Set.image_id]
    rw [hvid v, hFF0]
  · have hdv2 : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ v2 := by
      intro hcon
      have hde : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) = v2 - v1 :=
        eq_sub_of_add_eq hcon
      have hnorm := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup (le_of_lt ht_e0)
        hx1 hx2 hx5).1
      rw [hde, hx5] at hnorm
      exact ht0 (by linarith)
    have hdall : ∀ i : ℕ, v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ w i := by
      intro i hcon
      have hmem : i % k ∈ S := by rw [hS]; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      have hwi : w (i % k) = w i := by
        apply CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i % k) i hs hbb
        rw [hk, Nat.mod_mod]
      rw [← hwi] at hcon
      by_cases hres : (i % k) % k = l % k
      · have hwv : w (i % k) = v2 := by
          have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := i % k) (j1 := l) (by rw [hk]; exact hres)
          rwa [hl] at h
        rw [hwv] at hcon
        exact hdv2 hcon
      · have hle : e r0 hr0 ≤ e (i % k) hmem := by
          have h' := hmin (i % k) hmem
          rw [hf0, show f (i % k) = e (i % k) hmem from by simp only [f, dif_pos hmem]] at h'
          exact h'
        have hlo : -e (i % k) hmem < t := by linarith
        have hhi : t < e (i % k) hmem := by linarith
        have hpos := hprop (i % k) hmem hres t ⟨hlo, hhi⟩
        rw [hcon, dist_self] at hpos
        exact lt_irrefl (0:ℝ) hpos
    have hmem1 : ∀ u y : V3, u ≠ v2 → u ≠ w (l + k - 1) → u ∈ V →
        ((u, y) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (u, y) ∈ FF) := by
      intro u y hu2 huep huV
      constructor
      · intro hmem
        rw [deFFmem_p28 hFF] at hmem
        obtain ⟨i, hu, hy⟩ := hmem
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hu
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hy
        by_cases hwi : w i = v2
        · rw [if_pos hwi] at hu
          obtain ⟨jj, hj⟩ := hV' u huV
          exact absurd (hu.symm.trans hj.symm) (hdall jj)
        · rw [if_neg hwi] at hu
          by_cases hw2 : w (i + 1) = v2
          · rw [if_pos hw2] at hy
            have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (u, v2)
              rw [Prod.mk.injEq]
              exact ⟨hu.symm, hw2⟩
            exact absurd (hpred u hpair) huep
          · rw [if_neg hw2] at hy
            rw [← hFF]
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (u, y)
            rw [Prod.mk.injEq]
            exact ⟨hu.symm, hy.symm⟩
      · intro hmem
        have hmem' : (u, y) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          rw [hFF]; exact hmem
        obtain ⟨i, hi⟩ := hmem'
        rw [Prod.mk.injEq] at hi
        obtain ⟨hi1, hi2⟩ := hi
        rw [deFFmem_p28 hFF]
        refine ⟨i, ?_, ?_⟩
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t, if_neg (by rw [hi1]; exact hu2)]
          exact hi1.symm
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t]
          by_cases hw2 : w (i + 1) = v2
          · exfalso
            have hpair : (u, v2) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (u, v2)
              rw [Prod.mk.injEq]
              exact ⟨hi1, hw2⟩
            exact huep (hpred u hpair)
          · rw [if_neg hw2]
            exact hi2.symm
    have hmem2 : ∀ y u : V3, u ≠ v2 → u ≠ v1 → u ∈ V →
        ((y, u) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔ (y, u) ∈ FF) := by
      intro y u hu2 hu1 huV
      obtain ⟨jj, hj⟩ := hV' u huV
      constructor
      · intro hmem
        rw [deFFmem_p28 hFF] at hmem
        obtain ⟨i, hy, hu⟩ := hmem
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t] at hy
        rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t] at hu
        by_cases hw2 : w (i + 1) = v2
        · rw [if_pos hw2] at hu
          exact absurd (hu.symm.trans hj.symm) (hdall jj)
        · rw [if_neg hw2] at hu
          by_cases hwi : w i = v2
          · rw [if_pos hwi] at hy
            have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (v2, u)
              rw [Prod.mk.injEq]
              exact ⟨hwi, hu.symm⟩
            exact absurd ((hsucc u hpair).trans hl1) hu1
          · rw [if_neg hwi] at hy
            rw [← hFF]
            refine ⟨i, ?_⟩
            show (w i, w (i + 1)) = (y, u)
            rw [Prod.mk.injEq]
            exact ⟨hy.symm, hu.symm⟩
      · intro hmem
        have hmem' : (y, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
          rw [hFF]; exact hmem
        obtain ⟨i, hi⟩ := hmem'
        rw [Prod.mk.injEq] at hi
        obtain ⟨hi1, hi2⟩ := hi
        rw [deFFmem_p28 hFF]
        refine ⟨i, ?_, ?_⟩
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w i) t]
          by_cases hwi : w i = v2
          · exfalso
            have hpair : (v2, u) ∈ Set.range (fun j : ℕ => (w j, w (j + 1))) := by
              refine ⟨i, ?_⟩
              show (w i, w (i + 1)) = (v2, u)
              rw [Prod.mk.injEq]
              exact ⟨hwi, hi2⟩
            exact absurd ((hsucc u hpair).trans hl1) hu1
          · rw [if_neg hwi]
            exact hi1.symm
        · rw [v5apply_p28 x1 x5 x2 v1 v2 (w (i + 1)) t]
          rw [if_neg (by rw [hi2]; exact hu2)]
          exact hi2.symm
    have hrho : rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v = rhoNode1 FF v := by
      simp only [rhoNode1]
      rw [funext fun y => propext (hmem1 v y hvne_v2 hvne_ep hvV)]
    have hep : epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF) v = epPair_p28 FF v := by
      simp only [epPair_p28]
      rw [funext fun y => propext (hmem2 y v hvne_v2 hvne_v1 hvV)]
    rw [v5apply_p28 x1 x5 x2 v1 v2 v t, if_neg hvne_v2, hrho, hep]

/-- HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES` (NUXCOEA.hl:5726). -/
theorem DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ)
    (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
    (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
      azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
        (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
        (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
      azim 0 v (rhoNode1 FF v) (epPair_p28 FF v) := by
  subst ha
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨eA, heA, hA⟩ := DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28 s k w l j v1 v2
    x1 x2 x5 (-1) FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1
    hx1 hx2 hx5 rfl hFF hV
  obtain ⟨eB, heB, hB⟩ := DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28 s k w l j v1 v2
    x1 x2 x5 (-1) FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1
    hx1 hx2 hx5 rfl hFF hV
  obtain ⟨eC, heC, hC⟩ := DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28 s k w l j v1 v2
    x1 x2 x5 (-1) FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1
    hx1 hx2 hx5 rfl hFF hV
  obtain ⟨eD, heD, hD⟩ := DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28 s k w l j v1 v2
    x1 x2 x5 (-1) FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1
    hx1 hx2 hx5 rfl hFF hV
  refine ⟨min (min (min eA eB) eC) eD, lt_min (lt_min (lt_min heA heB) heC) heD, ?_⟩
  rintro t v ⟨ht1, ht2, hvV⟩
  have hleA : min (min (min eA eB) eC) eD ≤ eA :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hleB : min (min (min eA eB) eC) eD ≤ eB :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hleC : min (min (min eA eB) eC) eD ≤ eC :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hleD : min (min (min eA eB) eC) eD ≤ eD := min_le_right _ _
  have hvr : v ∈ Set.range w := by rw [hV]; exact hvV
  obtain ⟨j0, hj0⟩ := hvr
  by_cases h2 : j0 % k = l % k
  · have hv2 : v = v2 := by
      rw [← hj0]
      have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
        (j := j0) (j1 := l) (by rw [hk]; exact h2)
      rw [h, hl]
    rw [hv2]
    exact hA t ⟨by linarith, by linarith⟩
  · by_cases h1c : j0 % k = (l + 1) % k
    · have hv1 : v = v1 := by
        rw [← hj0]
        have h := modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
          (j := j0) (j1 := l + 1) (by rw [hk]; exact h1c)
        rw [h, hl1]
      rw [hv1]
      exact hB t ⟨by linarith, by linarith⟩
    · by_cases hEc : j0 % k = (l + k - 1) % k
      · have hvE : v = w (l + k - 1) := by
          rw [← hj0]
          exact modPeriodic_p28 (f := w) (by omega : 0 < s.k) hbb.2.1
            (j := j0) (j1 := l + k - 1) (by rw [hk]; exact hEc)
        rw [hvE]
        exact hC t ⟨by linarith, by linarith⟩
      · have hvne2 : v ≠ v2 := by
          intro hcon
          have h := W_IN_BB_FUN_EQ_p28 s w j0 l hs hbb (by rw [hj0, hcon, hl])
          rw [hk] at h
          exact h2 h
        have hvne1 : v ≠ v1 := by
          intro hcon
          have h := W_IN_BB_FUN_EQ_p28 s w j0 (l + 1) hs hbb (by rw [hj0, hcon, hl1])
          rw [hk] at h
          exact h1c h
        have hvneE : v ≠ w (l + k - 1) := by
          intro hcon
          have h := W_IN_BB_FUN_EQ_p28 s w j0 (l + k - 1) hs hbb (by rw [hj0, hcon])
          rw [hk] at h
          exact hEc h
        exact hD t v ⟨by linarith, by linarith, hvneE, hvne2, hvne1, hvV⟩


/-- HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES` (NUXCOEA.hl:5803). -/
theorem DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 (s : ScsV39)
    (k : ℕ) (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
    (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
      interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) = interiorAngle1 0 FF v := by
  obtain ⟨ε, hε, h⟩ := DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 s k w l j v1 v2
    x1 x2 x5 a FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2
    hx5 ha hFF hV
  exact ⟨ε, hε, fun t v ht => h t v ht⟩

/-- HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES`
(NUXCOEA.hl:5844). -/
theorem DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES_p28 (s : ScsV39)
    (k : ℕ) (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
    (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V ∧
        interiorAngle1 0 FF v = Real.pi →
      interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ≤ Real.pi := by
  obtain ⟨ε, hε, h⟩ := DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 s k w l j
    v1 v2 x1 x2 x5 a FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1
    hx2 hx5 ha hFF hV
  exact ⟨ε, hε, fun t v ht => by
    rw [h t v ⟨ht.1, ht.2.1, ht.2.2.1⟩, ht.2.2.2]⟩

/-- HOL `DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES` (NUXCOEA.hl:5887). -/
theorem DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (v w1 : V3) (x1 x2 x5 a : ℝ) (E : Set (Set V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V) (hv : v ≠ v2) (hw1 : w1 ≠ v2)
    (hE : (Set.range fun i : ℕ => {w i, w (i + 1)}) = E) (hlun : Lunar v w1 V E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, t ∈ Set.Ioo (-ε) ε →
      v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ∈ affineSpan ℝ ({0, v, w1, v2} : Set V3) := by
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨h1, h2, h5, hnch⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5 hk hs hm hk3
    hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hclf0 : ConvexLocalFan V E FF := by
    have h := BBS_IMP_CONVEX_LOCAL_FAN_p34 s k w hk3 hk hbb
    rwa [hV, hE, hFF] at h
  have hlun2 : lunar_p2 v w1 V E := hlun
  obtain ⟨-, hsec⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI (w5cD6_clf2_p28 hclf0) hlun2
  have hv2V : v2 ∈ V := by rw [← hV]; exact ⟨l, hl⟩
  have hv2not : v2 ∉ ({v, w1} : Set V3) := by
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · exact hv h.symm
    · exact hw1 h.symm
  obtain ⟨-, hrho, hivs⟩ := hsec v2 ⟨hv2V, hv2not⟩
  have hrhoeq : rhoNode1_p2 FF v2 = v1 := by
    rw [← hl1]
    refine w5cD6_epsilon_eq_of_unique_p28 (a := w (l + 1)) ?_ ?_
    · rw [← hFF]
      exact ⟨l, by show (w l, w (l + 1)) = (v2, w (l + 1)); rw [hl]⟩
    · intro y hy
      rw [← hFF, ← hl] at hy
      exact w5cD6_rho_succ8_p28 s w k l hk hk3 hs hbb y hy
  have hiveq : ivsRhoNode1_p2 FF v2 = w (l + k - 1) := by
    refine w5cD6_epsilon_eq_of_unique_p28 (a := w (l + k - 1)) ?_ ?_
    · rw [← hFF]
      refine ⟨l + k - 1, ?_⟩
      show (w (l + k - 1), w (l + k - 1 + 1)) = (w (l + k - 1), v2)
      rw [show l + k - 1 + 1 = l + k by omega, ← hk, hbb.2.1 l, hl]
    · intro x hx
      rw [← hFF, ← hl] at hx
      exact w5cD6_pred8_p28 s w k l hk hk3 hs hbb x hx
  have hsubmem : ({v2, v, w1} : Set V3) ⊆ ({0, v, w1, v2} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  have hmem_v1 : v1 ∈ (affineSpan ℝ ({0, v, w1, v2} : Set V3) : Set V3) := by
    have h := hrho
    rw [hrhoeq] at h
    exact affineSpan_mono ℝ hsubmem h
  have hmem_w : w (l + k - 1) ∈ (affineSpan ℝ ({0, v, w1, v2} : Set V3) : Set V3) := by
    have h := hivs
    rw [hiveq] at h
    exact affineSpan_mono ℝ hsubmem h
  have hmem_v1' : v1 ∈ Submodule.span ℝ ({v, w1, v2} : Set V3) := by
    have h := hmem_v1
    rwa [affineSpan_insert_zero] at h
  have hmem_w' : w (l + k - 1) ∈ Submodule.span ℝ ({v, w1, v2} : Set V3) := by
    have h := hmem_w
    rwa [affineSpan_insert_zero] at h
  have hlk : l + (s.k - 1) = l + k - 1 := by rw [hk]; omega
  have hncw : ¬ Collinear ℝ ({0, v1, w (l + k - 1)} : Set V3) :=
    by simpa [hl1, hlk] using hnc
  have haff' : v2 ∈ affGt {0} {v1, w (l + k - 1)} := by
    have h := haff
    rw [hl] at h
    simpa [hl1, hlk] using h
  obtain ⟨e2, he2, hprop2⟩ := V3_DEFOR_IN_AFF_GT_V1_MK_p28 v1 v2 (w (l + k - 1)) x1 x2 x5 (-1)
    h1 h2 h5 hnch hx1 hx2 hx5 rfl hncw haff'
  refine ⟨e2, he2, fun t ht => ?_⟩
  rw [v5apply_p28 x1 x5 x2 v1 v2 v2 t, if_pos rfl]
  have hd : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      ∈ affGt {0} {v1, w (l + k - 1)} := hprop2 t ⟨ht.1, ht.2⟩
  have hspan : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      ∈ Submodule.span ℝ ({v1, w (l + k - 1)} : Set V3) := by
    obtain ⟨f, hfin, hvsum, -, -⟩ := hd
    rw [hvsum]
    refine Submodule.sum_mem _ ?_
    intro u hu
    have humem : u ∈ (({0} : Set V3) ∪ {v1, w (l + k - 1)}) := hfin.mem_toFinset.mp hu
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff] at humem
    rcases humem with h0 | h1u | hwu
    · rw [h0]; simp
    · rw [h1u]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hwu]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hspan' : v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
      ∈ Submodule.span ℝ ({v, w1, v2} : Set V3) := by
    refine Submodule.span_le.mpr ?_ hspan
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hmem_v1'
    · exact hmem_w'
  have hgoal : (Submodule.span ℝ ({v, w1, v2} : Set V3) : Set V3)
      = (affineSpan ℝ ({0, v, w1, v2} : Set V3) : Set V3) := by
    simpa using (affineSpan_insert_zero (k := ℝ) (V := V3) ({v, w1, v2} : Set V3))
  rw [← SetLike.mem_coe, ← hgoal]
  exact SetLike.mem_coe.mpr hspan'

/-- HOL `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES` (NUXCOEA.hl:6046, via
`V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_concl`). -/
theorem V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hnorm2 : ‖v2‖ = 2)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      ConvexLocalFan
        (Set.range fun i : ℕ =>
          v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1)
        (Set.range fun i : ℕ =>
          {v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
           v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1})
        (Set.range fun i : ℕ =>
          (v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
           v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1)) := by
  subst ha
  set V : Set V3 := Set.range w with hV
  set E : Set (Set V3) := Set.range (fun i => {w i, w (i + 1)}) with hE
  set FF : Set (V3 × V3) := Set.range (fun i => (w i, w (i + 1))) with hFF
  have hBB : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  have hta : taustarV39 s w < 0 := by
    have h1 := hm
    simp only [MMsV39, Set.mem_setOf_eq] at h1
    have h2 := h1.1
    simp only [BBprime2V39, Set.mem_setOf_eq] at h2
    have h3 := h2.1
    simp only [BBprimeV39, Set.mem_setOf_eq] at h3
    exact h3.2.2
  have hcirc : ¬ Circular V E := by
    have h := JKQEWGV2_p23 s w hs (by omega) hBB hta
    simpa [V, E, Set.image_univ] using h
  have hclf : ConvexLocalFan V E FF := by
    have h := BBS_IMP_CONVEX_LOCAL_FAN_p34 s k w hk3 hk hBB
    simpa [V, E, FF] using h
  obtain ⟨hx1p, hx2p, hx5p, hnch⟩ :=
    HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5 hk hs hm hk3 hl hl1 hx1 hx2
      (by rw [norm_sub_rev v1 v2]; exact hx5)
  -- the generic/circular/lunar trichotomy of a local fan
  obtain ⟨hfan, x, hxD, hFFeq, hDih, hreg⟩ := hclf.1
  have hlf3 : localFan_p3 V E FF :=
    localFan_p3.of_LocalFan_noIso ⟨hfan, x, hxD, hFFeq, hDih, hreg⟩ (w2_hedge hreg)
  have htri := CIZMRRH hlf3
  -- deformation and interior-angle witnesses
  obtain ⟨e3, he3, hdef3⟩ :=
    V3_DEFOR_DEFORMATION_V5_p28 v1 v2 x1 x2 x5 V hx1p hx2p hx5p hnch hx1 hx2 hx5
  obtain ⟨e4, he4, hang4⟩ :=
    DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES_p28 s k w l j v1 v2 x1 x2 x5 (-1)
      FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl
      hFF.symm hV.symm
  rcases htri with hgen | hcirc3 | hlun3
  · -- (1) generic: the ZLZTHIC arrow applies
    have hgen0 : Generic V E := by
      simpa only [generic_p3, Generic] using hgen.1
    set e1 : ℝ := min e3 e4 / 2 with he1def
    have he1pos : 0 < e1 := by
      have h : 0 < min e3 e4 := lt_min he3 he4
      rw [he1def]; linarith
    have he1lt3 : e1 < e3 := by
      have h2 : min e3 e4 ≤ e3 := min_le_left _ _
      rw [he1def]; nlinarith
    have he1lt4 : e1 < e4 := by
      have h2 : min e3 e4 ≤ e4 := min_le_right _ _
      rw [he1def]; nlinarith
    have hdef1 : Deformation (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) V (-e1) e1 :=
      DEFORMATION_SMALL_INTERVAL_p34 hdef3 (by linarith) (by linarith) he1pos
        (le_of_lt he1lt3)
    have hang1 : ∀ v ∈ V, ∀ t ∈ Icc (-e1) e1,
        interiorAngle1 0 FF v = Real.pi →
        interiorAngle1 0 ((fun d : V3 × V3 =>
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 d.1 t,
           v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 d.2 t)) '' FF)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ≤ Real.pi := by
      intro v hv t ht hpi
      exact hang4 t v ⟨by linarith [ht.1], by linarith [ht.2], hv, hpi⟩
    obtain ⟨eps, heps, hconcl⟩ := ZLZTHIC_p14 (-e1) e1 V E FF
      (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) hclf hgen0 hdef1 hang1
    refine ⟨eps, heps, fun t ht => ?_⟩
    have h := (hconcl t ht).1
    rw [V_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        E_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2, ← hV, ← hE, ← hFF]
    exact h
  · -- (2) circular: excluded by JKQEWGV2
    exact absurd (by simpa only [circular_p3, Circular] using hcirc3.1) hcirc
  · -- (3) lunar: the MHAEYJN arrow applies
    obtain ⟨vv, w1, hlun3'⟩ := hlun3.1
    have hlun : Lunar vv w1 V E := by
      simpa only [lunar_p3, Lunar, circular_p3, Circular, Collinear3] using hlun3'
    have hang_lt : interiorAngle1 0 FF vv < Real.pi / 2 := by
      have h := JKQEWGV3_p23 s w vv w1 hs hBB (by omega) hta (by
        simpa [V, E, Set.image_univ] using hlun)
      simpa [FF, Set.image_univ] using h
    have hv2V : v2 ∈ V := by
      rw [hV]; exact ⟨l, hl⟩
    have hv2ne_v : v2 ≠ vv := by
      intro h
      have hwl : w l = vv := hl.trans h
      have hneg : ¬ Lunar w1 vv V E := by
        have h' := hlunar V E w1 rfl rfl
        rwa [hwl] at h'
      exact hneg ((LUNAR_COMM vv w1 V E).mp hlun)
    have hv2ne_w1 : v2 ≠ w1 := by
      intro h
      have hneg : ¬ Lunar vv v2 V E := by
        have h' := hlunar V E vv rfl rfl
        rwa [hl] at h'
      exact hneg (h.symm ▸ hlun)
    obtain ⟨e5, he5, haff5⟩ :=
      DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28 s k w l j v1 v2 vv w1 x1 x2 x5 (-1) E V
        hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl
        hFF.symm hV.symm (Ne.symm hv2ne_v) (Ne.symm hv2ne_w1) hE.symm hlun
    set e1 : ℝ := min (min e3 e4) e5 / 2 with he1def
    have he1pos : 0 < e1 := by
      have h : 0 < min (min e3 e4) e5 := lt_min (lt_min he3 he4) he5
      rw [he1def]; linarith
    have he1lt3 : e1 < e3 := by
      have h2 : min (min e3 e4) e5 ≤ e3 := (min_le_left _ _).trans (min_le_left _ _)
      rw [he1def]; nlinarith
    have he1lt4 : e1 < e4 := by
      have h2 : min (min e3 e4) e5 ≤ e4 := (min_le_left _ _).trans (min_le_right _ _)
      rw [he1def]; nlinarith
    have he1lt5 : e1 < e5 := by
      have h2 : min (min e3 e4) e5 ≤ e5 := min_le_right _ _
      rw [he1def]; nlinarith
    have hdef1 : Deformation (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) V (-e1) e1 :=
      DEFORMATION_SMALL_INTERVAL_p34 hdef3 (by linarith) (by linarith) he1pos
        (le_of_lt he1lt3)
    have hfix : ∀ u' ∈ V, v2 ≠ u' → ∀ t ∈ Icc (-e1) e1,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 u' t = u' := by
      intro u' _ hu' t _ht
      show v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (u' - v1) t + v1 = u'
      have hne : ¬ (u' - v1 = v2 - v1) := by
        intro hcon
        exact hu' (by
          have h2 := congrArg (fun z : V3 => z + v1) hcon
          simpa using h2.symm)
      rw [v3DeforV4_p28, if_neg hne, sub_add_cancel]
    have haffine : ∀ t ∈ Icc (-e1) e1,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ∈
          affineSpan ℝ ({0, vv, w1, v2} : Set V3) := by
      intro t ht
      exact haff5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨eps, heps, hconcl⟩ := MHAEYJN_p37 (-e1) e1 V E FF
      (fun v t => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) vv w1 v2
      hclf hlun hdef1 (by linarith [Real.pi_pos]) hv2V hv2ne_v hv2ne_w1 hfix haffine
    refine ⟨eps, heps, fun t ht => ?_⟩
    have h := (hconcl t ht).1
    rw [V_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        E_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2,
        F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2, ← hV, ← hE, ← hFF]
    exact h

/-- HOL `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES` (NUXCOEA.hl:6228). -/
theorem INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3)
    (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
    (hV : Set.range w = V)
    (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
      BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε →
      interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
          ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF))^[i]
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t)) =
      interiorAngle1 0 FF ((rhoNode1 FF)^[i] (w (l % k))) := by

  obtain ⟨e, he, hat⟩ := DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 s k w l j
    v1 v2 x1 x2 x5 a FF V hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1
    hx2 hx5 ha hFF hV
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  rw [ha] at hBB
  have hkle : ¬(k ≤ 3) := by omega
  refine ⟨min e e1, lt_min he he1, ?_⟩
  intro t i ht
  have hte : t < e := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht1 : t < e1 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hFFd : (Set.range fun i : ℕ =>
      (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t,
       v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t)) =
      deformedFF_p28 x1 x5 x2 v1 v2 t FF := by
    rw [deformedFF_p28, ← hFF]
    simpa only [v3DeforV5_p28] using F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2
  have hiter_d := VV_SUC_EQ_RHO_NODE_PRIME_p35 s k (l % s.k) l (i + l % s.k)
    (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t)
    (Set.range fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    (Set.range fun j => {v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t,
      v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (j + 1)) t})
    (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
    (fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    hk rfl rfl rfl hFFd hs hkle (hBB t ⟨ht.1, ht1⟩) i
  have hiter_o := VV_SUC_EQ_RHO_NODE_PRIME_p35 s k (l % s.k) l (i + l % s.k)
    (w (l % s.k)) V (Set.range fun j => {w j, w (j + 1)}) FF w
    hk rfl hV rfl hFF hs hkle hbb i
  rw [show (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF))^[i]
        (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t)
      = v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + l % s.k)) t from by
    rw [show l % k = l % s.k by rw [hk]]
    exact hiter_d,
    show (rhoNode1 FF)^[i] (w (l % k)) = w (i + l % s.k) from by
    rw [show l % k = l % s.k by rw [hk]]
    exact hiter_o]
  exact hat t (w (i + l % s.k))
    ⟨by linarith, hte, by rw [← hV]; exact ⟨i + l % s.k, rfl⟩⟩

/-- HOL `TAUSTAR_V3_DEFOR_MK_TWO_CASES` (NUXCOEA.hl:6343, via
`TAUSTAR_V3_DEFOR_MK_TWO_CASES_concl`). -/
theorem TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
    (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
    (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
    (ha : a = -1)
    (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
      BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
      taustarV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t) = taustarV39 s w := by
  rw [ha] at hBB
  rw [ha]
  obtain ⟨h1, h2, h5, hnch⟩ := HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5 hk hs hm hk3
    hl hl1 hx1 hx2 (by rw [norm_sub_rev v1 v2]; exact hx5)
  have hbc : BBsV39 s w := MMS_IMP_BBS_p28 s w hm
  obtain ⟨εs, hεs, hseg⟩ := upsX_pos_seg_p28 v1 v2 x1 x2 x5 h1 h2 h5 hnch hx1 hx2 hx5
  have hup : 0 < upsX x1 x5 x2 :=
    upsX_pos_p28 (-v1) (v2 - v1) x1 x5 x2
      (fun hc => hnch ((COLLINEAR_EQ_SUB_NEG_p28 v1 v2).1 hc))
      (by rw [norm_neg]; exact hx1) hx5
      (by rw [show (-v1) - (v2 - v1) = -v2 by abel, norm_neg]; exact hx2)
  obtain ⟨eias, heias, hias⟩ := INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28 s k w l j v1 v2 x1 x2 x5
    (-1) e1 (Set.range fun i => (w i, w (i + 1))) (Set.range w)
    hk hk3 hs hm haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hl hl1 hx1 hx2 hx5 rfl rfl rfl hBB he1
  have hcard := CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28 s w k v1 v2 (-1) x1 x5 x2 e1
    (Set.range w) hk rfl hs hk3 hbc hBB
  refine ⟨min (min eias εs) e1, lt_min (lt_min heias hεs) he1, ?_⟩
  intro t ht
  have ht_eias : t < eias := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_s : t < εs := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_e1 : t < e1 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hup3 : 0 ≤ upsX x1 (x5 - t) x2 := le_of_lt (hseg t ⟨by linarith, ht_s⟩)
  have hFFd : (Set.range fun i : ℕ =>
      (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t,
       v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t)) =
      deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))) := by
    rw [deformedFF_p28]
    simpa only [v3DeforV5_p28] using F_DEFORMATION_V3_DEFOR_V5_p28 w x1 x5 x2 t v1 v2
  have hnorm : ∀ j : ℕ,
      ‖v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t‖ = ‖w j‖ := by
    intro j
    rw [w5cD6_v5apply_gen_p28 (-1) x1 x5 x2 v1 v2 (w j) t]
    by_cases hj : w j = v2
    · rw [if_pos hj, hj]
      have hsq := (deforEval_p28 v1 v2 x1 x2 x5 (x5 - t) h1 hup hup3 hx1 hx2 hx5).2.2
      have h2' : ‖v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1‖ ^ 2
          = ‖v2‖ ^ 2 := by
        rw [hsq, hx2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2'
    · rw [if_neg hj]
  have hkle : ¬(s.k ≤ 3) := by omega
  have hbcd : BBsV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t) :=
    hBB t ⟨ht.1, ht_e1⟩
  have hS1 := SUM_AZIM_EQ_ANGLE_LE4_p35 s l 0 (w (l % s.k)) (Set.range w)
    (Set.range fun j => {w j, w (j + 1)}) (Set.range fun j => (w j, w (j + 1))) w
    hkle hbc hs rfl rfl rfl rfl
  have hS2 := SUM_AZIM_EQ_ANGLE_LE4_p35 s l 0
    (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t)
    (Set.range fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    (Set.range fun j => {v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t,
      v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (j + 1)) t})
    (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))))
    (fun j => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
    hkle hbcd hs rfl rfl rfl hFFd
  have hterm : ∀ i ∈ {i : ℕ | i < s.k},
      rhoFun ‖v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + l % s.k)) t‖ *
        interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))))
          ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))))^[i]
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t))
      = rhoFun ‖w (i + l % s.k)‖ *
        interiorAngle1 0 (Set.range fun i => (w i, w (i + 1)))
          ((rhoNode1 (Set.range fun i => (w i, w (i + 1))))^[i] (w (l % s.k))) := by
    intro i hi
    have hiang := hias t i ⟨ht.1, ht_eias⟩
    rw [show l % k = l % s.k by rw [hk]] at hiang
    rw [hiang, hnorm (i + l % s.k)]
  have hsum_eq : setSum {i : ℕ | i < s.k}
      (fun i => rhoFun ‖v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + l % s.k)) t‖ *
        interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1))))
          ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))))^[i]
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % s.k)) t)))
      = setSum {i : ℕ | i < s.k}
        (fun i => rhoFun ‖w (i + l % s.k)‖ *
          interiorAngle1 0 (Set.range fun i => (w i, w (i + 1)))
            ((rhoNode1 (Set.range fun i => (w i, w (i + 1))))^[i] (w (l % s.k)))) :=
    w5cD6_setSum_congr_p28 (Set.finite_Iio s.k) hterm
  have hcardn : (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))).ncard
      = (Set.range fun i => (w i, w (i + 1))).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← hFFd]
    exact hcard t ⟨ht.1, ht_e1⟩
  have htau : (tauFun (Set.range fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
      (Set.range fun i => {v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t,
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t})
      (deformedFF_p28 x1 x5 x2 v1 v2 t (Set.range fun i => (w i, w (i + 1)))))
      = tauFun (Set.range w) (Set.range fun i => {w i, w (i + 1)})
          (Set.range fun i => (w i, w (i + 1))) := by
    simp only [tauFun]
    rw [← hS2, ← hS1, hsum_eq, hcardn]
  have hdsv2 : dsvV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
      = dsvV39 s w := by
    rw [← hl]
    exact DSV_V3_DEFOR_EQ_MK_p28 s w k l v1 (-1) x1 x5 x2 t hk hs hbc hJ
  simp only [taustarV39, if_neg hkle]
  rw [hFFd, htau, hdsv2]

/-! ## Section 4: the terminal registry twins -/

/-- HOL `MHAEYJN_concl` as a proposition (appendix.hl:25; theorem statement
in LocalAuto1).  NEEDS: the Lunar_deform lane. -/
def MHAEYJN_prop_p28 : Prop :=
  ∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (f : V3 → ℝ → V3) (v w u : V3),
    ConvexLocalFan V E FF →
    Lunar v w V E →
    Deformation f V a b →
    interiorAngle1 0 FF v < Real.pi →
    u ∈ V → u ≠ v → u ≠ w →
    (∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u') →
    (∀ t ∈ Icc a b, f u t ∈ affineSpan ℝ ({0, v, w, u} : Set V3)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      ConvexLocalFan ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)
        ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
      Lunar v w ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)

/-- HOL `ZLZTHIC_concl` as a proposition (appendix.hl:45; theorem statement
in LocalAuto1).  NEEDS: the ZLZTHIC lane (LocalAuto14). -/
def ZLZTHIC_prop_p28 : Prop :=
  ∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (f : V3 → ℝ → V3),
    ConvexLocalFan V E FF →
    Generic V E →
    Deformation f V a b →
    (∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
      interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      ConvexLocalFan ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)
        ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
      Generic ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)

private theorem w1minNum_spec (S : Set ℕ) (hne : S.Nonempty) :
    minNum S ∈ S ∧ ∀ m ∈ S, minNum S ≤ m := by
  have hex : ∃ n : ℕ, n ∈ S ∧ ∀ m ∈ S, n ≤ m :=
    ⟨sInf S, Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩
  exact Classical.epsilon_spec hex

private theorem w1bbindexMin_le (s : ScsV39) {v : ℕ → V3} (hv : v ∈ BBprimeV39 s) :
    BBindexMinV39 s ≤ BBindexV39 s v := by
  have himg : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s v, v, hv, rfl⟩
  exact (w1minNum_spec _ himg).2 _ ⟨v, hv, rfl⟩

/-- Successor preserves residue equality. -/
private theorem w1_mod_succ {k a b : ℕ} (h : a % k = b % k) : (a + 1) % k = (b + 1) % k := by
  rw [Nat.add_mod a 1 k, Nat.add_mod b 1 k, h]

/-- Reduction of a shifted residue. -/
private theorem w1_mod_succ' (x k : ℕ) : (x % k + 1) % k = (x + 1) % k := by
  rw [Nat.add_mod x 1 k, Nat.add_mod (x % k) 1 k, Nat.mod_mod]

/-- `j ≡ l+1` case of `NUXCOEA`: the `l+1` edge is tight by `haj`, the `l+k-1`
edge is forced by the `MK` deformation (BBindex minimality). -/
private theorem w1_nuxcoea_case1 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k)
    (haj : s.a j l = dist (w j) (w l)) (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (h2norm : ‖w l‖ = 2)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
    s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  have hkpos : 0 < k := by omega
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hmw
  have hmin : ∀ ww, BBsV39 s ww → taustarV39 s w ≤ taustarV39 s ww := by
    have h1 := hmw
    simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at h1
    exact h1.1.1.2.1
  have hneg : taustarV39 s w < 0 := by
    have h1 := hmw
    simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at h1
    exact h1.1.1.2.2
  have hidxmin : BBindexV39 s w = BBindexMinV39 s := by
    have h1 := hmw
    simp only [MMsV39, BBprime2V39, Set.mem_setOf_eq] at h1
    exact h1.1.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsym, hchain, hdiag0, _, _, _, _, _, _⟩ := id hs
  have hpa : Periodic2 s.a s.k := hs.2.2.2.2.2.2.2.1
  have hpb : Periodic2 s.b s.k := hs.2.2.2.2.2.2.2.2.2.2.1
  have hpa' : Periodic2 s.a k := by rw [← hk]; exact hpa
  have hpb' : Periodic2 s.b k := by rw [← hk]; exact hpb
  have hfolda : ∀ q, s.a l q = s.a l (q % k) := fun q =>
    modPeriodic2_second_p28 hkpos hpa' (Nat.mod_mod q k).symm
  have hfoldb : ∀ q, s.b l q = s.b l (q % k) := fun q =>
    modPeriodic2_second_p28 hkpos hpb' (Nat.mod_mod q k).symm
  have hperw : Periodic w k := by rw [← hk]; exact hbb.2.1
  have hfoldw : ∀ q, w q = w (q % k) := fun q =>
    modPeriodic_p28 hkpos hperw (Nat.mod_mod q k).symm
  have hA : s.a l (l + 1) = dist (w l) (w (l + 1)) := by
    have h1 : s.a l (l + 1) = s.a l j := by rw [hfolda (l + 1), ← hj, ← hfolda j]
    have h2 : w (l + 1) = w j := by rw [hfoldw (l + 1), ← hj, ← hfoldw j]
    rw [h1, h2, (hsym l j).1]
    exact haj.trans (dist_comm (w j) (w l))
  refine ⟨hA, ?_⟩
  have hsub : l + (k - 1) = l + k - 1 := by omega
  rw [hsub]
  by_contra hne
  have hltB : s.a l (l + k - 1) < dist (w l) (w (l + k - 1)) :=
    lt_of_le_of_ne (hbb.2.2.1 l (l + k - 1)).1 hne
  set v2 : V3 := w l with hv2
  set v1 : V3 := w (l + k - 1) with hv1
  set x1 : ℝ := ‖v1‖ ^ 2 with hx1def
  set x2 : ℝ := ‖v2‖ ^ 2 with hx2def
  set x5 : ℝ := ‖v2 - v1‖ ^ 2 with hx5def
  have hnorm2 : ‖v2‖ = 2 := by simpa [hv2] using h2norm
  have hwlann : v2 ∈ ballAnnulus := by
    simpa [hv2] using WL_IN_BALL_ANNULUS_p28 s w l hbb
  have hwliff : ∀ i : ℕ, w i = v2 ↔ i % k = l % k := by
    intro i
    constructor
    · intro h
      have h1 : w (i % k) = w (l % k) := by rw [← hfoldw i, ← hfoldw l, h, hv2]
      have h' := W_IN_BB_FUN_EQ_p28 s w (i % k) (l % k) hs hbb h1
      rw [hk, Nat.mod_mod, Nat.mod_mod] at h'
      exact h'
    · intro h
      rw [hfoldw i, hv2, hfoldw l, h]
  obtain ⟨hx1p, hx2p, hx5p, hncv⟩ :=
    w5cD_hyperMM_collinear_TWO_CASES_p28 s k l w v1 v2 x1 x2 x5 hk hs hmw hk3
      hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm
  obtain ⟨eA, heA, hannA⟩ :=
    DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28 v1 v2 x1 x2 x5 (-1) hx1p hx2p hx5p hnorm2 hncv
      hx1def.symm hx2def.symm hx5def.symm rfl
  have hajj : s.a l j = dist v2 (w j) := by
    rw [(hsym l j).1, hv2, dist_comm]
    exact haj
  have hltj : dist v2 (w j) < s.b l j := by
    rw [hv2, dist_comm, (hsym l j).2.2.2.1]
    exact hbj
  obtain ⟨eAc, heAc, hAw⟩ :=
    DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28 s w k l j v1 v2 x1 x2 x5 (-1) hs hmw hk hk3
      hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl hnc haff hj.symm hajj
  have hbound : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) →
      s.a l i < dist v2 (w i) := by
    intro i hcond
    obtain ⟨h1, h2⟩ := hcond
    by_cases hiq : i % k = (l + k - 1) % k
    · have ea : s.a l i = s.a l (l + k - 1) := by rw [hfolda i, hiq, ← hfolda (l + k - 1)]
      have ew : w i = w (l + k - 1) := by rw [hfoldw i, hiq, ← hfoldw (l + k - 1)]
      rw [ea, ew, hv2]
      exact hltB
    · have hd : scsDiag k l i := ⟨h1, h2, fun h3 => hiq (EQ_SUC_K_SUB3_p28 h3 hk3).symm⟩
      exact hdiag2 i hd
  obtain ⟨eAA, heAA, hAAw⟩ :=
    DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28 s w k l j v1 v2 x1 x2 x5 (-1) hs hmw hk hk3
      hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl hnc haff hj.symm hajj hbound
  obtain ⟨eB, heB, hBw⟩ :=
    DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28 s w k l j v1 v2 x1 x2 x5 (-1) hk3 hs hmw hk
      hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl hnc haff hj.symm hltj hdiag1
  obtain ⟨eD, heD, hDw⟩ :=
    V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1) hk hk3 hs hmw haz hnc haff
      hj haj hbj hdiag1 hdiag2 hJ hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl
      hnorm2 hlunar
  obtain ⟨eF, heF, hFw⟩ :=
    EXISTS_SMALL_LE_CONST_ADD_p28 v1 v2 (w (l + k - 1)) x1 x2 x5 (s.a l (l + k - 1)) (-1)
      hx1p hx2p hx5p hncv hx1def.symm hx2def.symm hx5def.symm rfl hltB
  set e1 : ℝ := min (min (min (min eAc eAA) eB) eD) eA / 2 with he1def
  have he1pos : 0 < e1 := by
    have h2 : 0 < min (min (min (min eAc eAA) eB) eD) eA :=
      lt_min (lt_min (lt_min (lt_min heAc heAA) heB) heD) heA
    rw [he1def]; linarith
  have he1Ac : e1 < eAc := by
    have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eAc :=
      (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [he1def]; nlinarith
  have he1AA : e1 < eAA := by
    have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eAA :=
      (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [he1def]; nlinarith
  have he1B : e1 < eB := by
    have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eB :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [he1def]; nlinarith
  have he1D : e1 < eD := by
    have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eD :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [he1def]; nlinarith
  have he1Ann : e1 < eA := by
    have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eA := min_le_right _ _
    rw [he1def]; nlinarith
  have hbbs : ∀ t : ℝ, 0 < t → t < e1 →
      BBsV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t) := by
    intro t ht0 ht1
    have htAnn : t < eA := lt_trans ht1 he1Ann
    have htAc : t < eAc := lt_trans ht1 he1Ac
    have htAA : t < eAA := lt_trans ht1 he1AA
    have htB : t < eB := lt_trans ht1 he1B
    have htD : t < eD := lt_trans ht1 he1D
    have hmove : ∀ i, w i = v2 →
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t =
          v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
      intro i hi
      rw [v3DeforV5_p28, hi, v3DeforV4_p28, if_pos rfl]
    have hkeep : ∀ i, w i ≠ v2 → v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t = w i := by
      intro i hi
      rw [v3DeforV5_p28, v3DeforV4_p28]
      have hne' : w i - v1 ≠ v2 - v1 := by
        intro h
        exact hi (by
          have h2 := congrArg (fun z : V3 => z + v1) h
          simpa using h2)
      rw [if_neg hne', sub_add_cancel]
    have hAA_at : ∀ r : ℕ, ¬(l % k = r % k) →
        s.a l r < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r) := by
      intro r hr
      have h := hAAw t (r % k) ⟨ht0, htAA, by rw [Nat.mod_mod]; exact hr⟩
      rwa [← hfolda r, ← hfoldw r] at h
    have hB_at : ∀ r : ℕ, ¬(l % k = r % k) →
        dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r) < s.b l r := by
      intro r hr
      have h := hBw t (r % k) ⟨ht0, htB, by rw [Nat.mod_mod]; exact hr⟩
      rwa [← hfoldb r, ← hfoldw r] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := hx
      change v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t ∈ ballAnnulus
      by_cases hi : w i = v2
      · rw [hmove i hi]
        have h := hannA t ⟨by linarith only [heA, ht0], htAnn⟩
        rwa [v3DeforV4_p28, if_pos rfl] at h
      · rw [hkeep i hi]
        exact hbb.1 (Set.mem_range_self i)
    · intro i
      show v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + s.k)) t =
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t
      rw [hbb.2.1 i]
    · intro i j
      by_cases hi : i % k = l % k
      · by_cases hj' : j % k = l % k
        · have hwi : w i = v2 := (hwliff i).mpr hi
          have hwj : w j = v2 := (hwliff j).mpr hj'
          have hdist0 : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t) = 0 := by
            rw [hmove i hwi, hmove j hwj, dist_self]
          have haij : s.a i j = 0 := by
            rw [CHANGE_A_SCS_MODL_p28 s hs i l j (by rw [hk]; exact hi),
              CHANGE_A_SCS_MODR_p28 s hs j l l (by rw [hk]; exact hj'),
              hdiag0 l]
          have hab : s.a i j ≤ s.b i j :=
            le_trans (hchain i j).1 (le_trans (hchain i j).2.1 (hchain i j).2.2)
          constructor
          · rw [hdist0, haij]
          · rw [hdist0]; exact le_trans (le_of_eq haij.symm) hab
        · have hwi : w i = v2 := (hwliff i).mpr hi
          have hwj : w j ≠ v2 := fun h => hj' ((hwliff j).mp h)
          have haij : s.a i j = s.a l j :=
            CHANGE_A_SCS_MODL_p28 s hs i l j (by rw [hk]; exact hi)
          have hbij : s.b i j = s.b l j :=
            CHANGE_B_SCS_MODL_p28 s hs i l j (by rw [hk]; exact hi)
          have hdist : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
              = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) := by
            rw [hmove i hwi, hkeep j hwj]
          have hne1 : ¬(l % k = (j % k) % k) := by
            rw [Nat.mod_mod]; exact fun h => hj' h.symm
          constructor
          · rw [haij, hdist]
            exact le_of_lt (hAA_at j (fun h => hj' h.symm))
          · rw [hbij, hdist]
            exact le_of_lt (hB_at j (fun h => hj' h.symm))
      · by_cases hj' : j % k = l % k
        · have hwj : w j = v2 := (hwliff j).mpr hj'
          have hwi : w i ≠ v2 := fun h => hi ((hwliff i).mp h)
          have haij : s.a i j = s.a l i := by
            rw [CHANGE_A_SCS_MODR_p28 s hs j l i (by rw [hk]; exact hj')]
            exact (hsym i l).1
          have hbij : s.b i j = s.b l i := by
            rw [CHANGE_B_SCS_MODR_p28 s hs j l i (by rw [hk]; exact hj')]
            exact (hsym i l).2.2.2.1
          have hdist : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
              = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
            rw [hkeep i hwi, hmove j hwj, dist_comm]
          have hne1 : ¬(l % k = (i % k) % k) := by
            rw [Nat.mod_mod]; exact fun h => hi h.symm
          constructor
          · rw [haij, hdist]
            exact le_of_lt (hAA_at i (fun h => hi h.symm))
          · rw [hbij, hdist]
            exact le_of_lt (hB_at i (fun h => hi h.symm))
        · have hwi : w i ≠ v2 := fun h => hi ((hwliff i).mp h)
          have hwj : w j ≠ v2 := fun h => hj' ((hwliff j).mp h)
          have hdist : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t) = dist (w i) (w j) := by
            rw [hkeep i hwi, hkeep j hwj]
          rw [hdist]
          exact hbb.2.2.1 i j
    · refine Or.inr ?_
      simpa only [v3DeforV5_p28] using hDw t ⟨by linarith, htD⟩
  obtain ⟨eT, heT, htau⟩ :=
    TAUSTAR_V3_DEFOR_MK_p28 s k w l j v1 v2 x1 x2 x5 (-1) e1 hk hk3 hs hmw haz hnc haff hj haj
      hbj hdiag1 hdiag2 hJ hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl
      (fun t ht => hbbs t ht.1 ht.2) he1pos
  set t0 : ℝ := min (min e1 eT) eF / 2 with ht0def
  have ht0pos : 0 < t0 := by
    have h2 : 0 < min (min e1 eT) eF := lt_min (lt_min he1pos heT) heF
    rw [ht0def]; linarith
  have ht0e1 : t0 < e1 := by
    have h2 : min (min e1 eT) eF ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
    rw [ht0def]; nlinarith
  have ht0eT : t0 < eT := by
    have h2 : min (min e1 eT) eF ≤ eT := (min_le_left _ _).trans (min_le_right _ _)
    rw [ht0def]; nlinarith
  have ht0eF : t0 < eF := by
    have h2 : min (min e1 eT) eF ≤ eF := min_le_right _ _
    rw [ht0def]; nlinarith
  have hbbs0 : BBsV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0) :=
    hbbs t0 ht0pos ht0e1
  have htaut : taustarV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
      = taustarV39 s w := htau t0 ⟨ht0pos, ht0eT⟩
  have hbbprime : (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0) ∈ BBprimeV39 s := by
    refine ⟨hbbs0, ?_, ?_⟩
    · intro ww hww
      rw [htaut]
      exact hmin ww hww
    · rw [htaut]
      exact hneg
  have hleidx : BBindexMinV39 s ≤
      BBindexV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0) :=
    w1bbindexMin_le s hbbprime
  have hltidx : BBindexV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
      < BBindexV39 s w := by
    have hmove0 : ∀ i, w i = v2 →
        v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0 =
          v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1 := by
      intro i hi
      rw [v3DeforV5_p28, hi, v3DeforV4_p28, if_pos rfl]
    have hkeep0 : ∀ i, w i ≠ v2 → v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0 = w i := by
      intro i hi
      rw [v3DeforV5_p28, v3DeforV4_p28]
      have hne' : w i - v1 ≠ v2 - v1 := by
        intro h
        exact hi (by
          have h2 := congrArg (fun z : V3 => z + v1) h
          simpa using h2)
      rw [if_neg hne', sub_add_cancel]
    have hltl1 : s.a l (l + 1) <
        dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1) (w (l + 1)) := by
      have h := hAw t0 ⟨ht0pos, lt_trans ht0e1 he1Ac⟩
      rwa [show s.a l j = s.a l (l + 1) from by rw [hfolda j, hj, ← hfolda (l + 1)],
        show w j = w (l + 1) from by rw [hfoldw j, hj, ← hfoldw (l + 1)]] at h
    have hltlk1 : s.a l (l + k - 1) <
        dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1) (w (l + k - 1)) :=
      hFw t0 ⟨by linarith, ht0eF⟩
    have hne11 : ¬(l % k = (l + 1) % k) :=
      fun h => succModNe_p28 (k := k) (i := l) (by omega) h.symm
    have hsub2 : {i : ℕ | i < s.k ∧ s.a i (i + 1) =
        dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)} ⊂
        {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (w i) (w (i + 1))} := by
      constructor
      · intro i hi'
        obtain ⟨hik, hieq⟩ := hi'
        refine ⟨hik, ?_⟩
        by_contra hne'
        by_cases hcase : w i = v2
        · have hcase2 : w (i + 1) ≠ v2 := by
            intro h
            have h1 := (hwliff i).mp hcase
            have h2 := (hwliff (i + 1)).mp h
            exact succModNe_p28 (k := k) (i := i) (by omega) (by rw [h2, h1])
          have h1 : s.a i (i + 1) = s.a l (l + 1) := by
            rw [CHANGE_A_SCS_MODL_p28 s hs i l (i + 1) (by rw [hk]; exact (hwliff i).mp hcase)]
            exact CHANGE_A_SCS_MODR_p28 s hs (i + 1) (l + 1) l
              (by rw [hk]; exact w1_mod_succ (a := i) (b := l) ((hwliff i).mp hcase))
          have h2 : w (i + 1) = w (l + 1) :=
            CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i + 1) (l + 1) hs hbb
              (by rw [hk]; exact w1_mod_succ (a := i) (b := l) ((hwliff i).mp hcase))
          have h3 : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)
              = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1)
                (w (l + 1)) := by
            rw [hmove0 i hcase, hkeep0 (i + 1) hcase2, h2]
          rw [h1, h3] at hieq
          exact absurd hieq (ne_of_lt hltl1)
        · by_cases hcase2 : w (i + 1) = v2
          · have h1 : s.a i (i + 1) = s.a l (l + k - 1) := by
              have hmod : (i + 1) % k = l % k := (hwliff (i + 1)).mp hcase2
              have hmodi : i % k = (l + k - 1) % k := (EQ_SUC_K_SUB3_p28 hmod.symm hk3).symm
              rw [CHANGE_A_SCS_MODL_p28 s hs i (l + k - 1) (i + 1) (by rw [hk]; exact hmodi)]
              rw [CHANGE_A_SCS_MODR_p28 s hs (i + 1) l (l + k - 1) (by rw [hk]; exact hmod)]
              exact (hsym (l + k - 1) l).1
            have h2 : w i = w (l + k - 1) := by
              have hmodi : i % k = (l + k - 1) % k :=
                (EQ_SUC_K_SUB3_p28 ((hwliff (i + 1)).mp hcase2).symm hk3).symm
              rw [hfoldw i, hmodi, ← hfoldw (l + k - 1)]
            have h3 : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)
                = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1)
                  (w (l + k - 1)) := by
              rw [hkeep0 i hcase, hmove0 (i + 1) hcase2, h2, dist_comm]
            rw [h1, h3] at hieq
            exact absurd hieq (ne_of_lt hltlk1)
          · rw [hkeep0 i hcase, hkeep0 (i + 1) hcase2] at hieq
            exact hne' hieq
      · intro hsubm
        have hmemT : l % k ∈ {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (w i) (w (i + 1))} := by
          refine ⟨by rw [hk]; exact Nat.mod_lt _ hkpos, ?_⟩
          have e1' : s.a (l % k) ((l % k) + 1) = s.a l (l + 1) := by
            rw [CHANGE_A_SCS_MODL_p28 s hs (l % k) l ((l % k) + 1) (by rw [hk, Nat.mod_mod])]
            exact CHANGE_A_SCS_MODR_p28 s hs ((l % k) + 1) (l + 1) l
              (by rw [hk]; exact w1_mod_succ (Nat.mod_mod l k))
          have e2' : dist (w (l % k)) (w ((l % k) + 1)) = dist (w l) (w (l + 1)) := by
            have hwl' : w (l % k) = w l :=
              CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (l % k) l hs hbb (by rw [hk, Nat.mod_mod])
            have hwl2' : w ((l % k) + 1) = w (l + 1) :=
              CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w ((l % k) + 1) (l + 1) hs hbb
                (by rw [hk]; exact w1_mod_succ (Nat.mod_mod l k))
            rw [hwl', hwl2']
          rw [e1', e2']
          exact hA
        have hnotmem : l % k ∉ {i : ℕ | i < s.k ∧ s.a i (i + 1) =
            dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)} := by
          intro hmem
          obtain ⟨-, htight⟩ := hmem
          have e1' : s.a (l % k) ((l % k) + 1) = s.a l (l + 1) := by
            rw [CHANGE_A_SCS_MODL_p28 s hs (l % k) l ((l % k) + 1) (by rw [hk, Nat.mod_mod])]
            exact CHANGE_A_SCS_MODR_p28 s hs ((l % k) + 1) (l + 1) l
              (by rw [hk]; exact w1_mod_succ (Nat.mod_mod l k))
          have hmv : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t0 =
              v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1 :=
            hmove0 (l % k) ((hwliff (l % k)).mpr (by rw [Nat.mod_mod]))
          have hkp : w ((l % k) + 1) ≠ v2 := by
            intro h
            have h2 := (hwliff ((l % k) + 1)).mp h
            exact succModNe_p28 (k := k) (i := l % k) (by omega) (by rw [h2, Nat.mod_mod])
          have hkp2 : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w ((l % k) + 1)) t0 = w (l + 1) := by
            rw [hkeep0 ((l % k) + 1) hkp]
            exact CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w ((l % k) + 1) (l + 1) hs hbb
              (by rw [hk]; exact w1_mod_succ (Nat.mod_mod l k))
          rw [e1', hmv, hkp2] at htight
          exact absurd htight (ne_of_lt hltl1)
        exact hnotmem (hsubm hmemT)
    have hfin : {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (w i) (w (i + 1))}.Finite :=
      (Set.finite_Iio s.k).subset (fun i hi => hi.1)
    have := Set.ncard_lt_ncard hsub2 hfin
    simpa only [BBindexV39] using this
  rw [hidxmin] at hltidx
  linarith

/-- `(j+1) ≡ l` case of `NUXCOEA`: the `l+k-1` edge is tight by `haj`, the
`l+1` edge is forced by the `TWO_CASES` deformation (BBindex minimality). -/
private theorem w1_nuxcoea_case2 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : (j + 1) % k = l % k)
    (haj : s.a j l = dist (w j) (w l)) (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (h2norm : ‖w l‖ = 2)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
    s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  have hkpos : 0 < k := by omega
  have hbb : BBsV39 s w := MMS_IMP_BBS_p28 s w hmw
  have hmin : ∀ ww, BBsV39 s ww → taustarV39 s w ≤ taustarV39 s ww := by
    have h1 := hmw
    simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at h1
    exact h1.1.1.2.1
  have hneg : taustarV39 s w < 0 := by
    have h1 := hmw
    simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at h1
    exact h1.1.1.2.2
  have hidxmin : BBindexV39 s w = BBindexMinV39 s := by
    have h1 := hmw
    simp only [MMsV39, BBprime2V39, Set.mem_setOf_eq] at h1
    exact h1.1.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsym, hchain, hdiag0, _, _, _, _, _, _⟩ := id hs
  have hpa : Periodic2 s.a s.k := hs.2.2.2.2.2.2.2.1
  have hpb : Periodic2 s.b s.k := hs.2.2.2.2.2.2.2.2.2.2.1
  have hpa' : Periodic2 s.a k := by rw [← hk]; exact hpa
  have hpb' : Periodic2 s.b k := by rw [← hk]; exact hpb
  have hfolda : ∀ q, s.a l q = s.a l (q % k) := fun q =>
    modPeriodic2_second_p28 hkpos hpa' (Nat.mod_mod q k).symm
  have hfoldb : ∀ q, s.b l q = s.b l (q % k) := fun q =>
    modPeriodic2_second_p28 hkpos hpb' (Nat.mod_mod q k).symm
  have hperw : Periodic w k := by rw [← hk]; exact hbb.2.1
  have hfoldw : ∀ q, w q = w (q % k) := fun q =>
    modPeriodic_p28 hkpos hperw (Nat.mod_mod q k).symm
  have hmodi : (l + k - 1) % k = j % k := EQ_SUC_K_SUB3_p28 hj.symm hk3
  have hB : s.a l (l + k - 1) = dist (w l) (w (l + k - 1)) := by
    have h1 : s.a l (l + k - 1) = s.a l j := by rw [hfolda (l + k - 1), hmodi, ← hfolda j]
    have h2 : w (l + k - 1) = w j := by rw [hfoldw (l + k - 1), hmodi, ← hfoldw j]
    rw [h1, h2, (hsym l j).1]
    exact haj.trans (dist_comm (w j) (w l))
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hltA : s.a l (l + 1) < dist (w l) (w (l + 1)) :=
      lt_of_le_of_ne (hbb.2.2.1 l (l + 1)).1 hne
    set v2 : V3 := w l with hv2
    set v1 : V3 := w (l + 1) with hv1
    set x1 : ℝ := ‖v1‖ ^ 2 with hx1def
    set x2 : ℝ := ‖v2‖ ^ 2 with hx2def
    set x5 : ℝ := ‖v2 - v1‖ ^ 2 with hx5def
    have hnorm2 : ‖v2‖ = 2 := by simpa [hv2] using h2norm
    have hwlann : v2 ∈ ballAnnulus := by
      simpa [hv2] using WL_IN_BALL_ANNULUS_p28 s w l hbb
    have hwliff : ∀ i : ℕ, w i = v2 ↔ i % k = l % k := by
      intro i
      constructor
      · intro h
        have h1 : w (i % k) = w (l % k) := by rw [← hfoldw i, ← hfoldw l, h, hv2]
        have h' := W_IN_BB_FUN_EQ_p28 s w (i % k) (l % k) hs hbb h1
        rw [hk, Nat.mod_mod, Nat.mod_mod] at h'
        exact h'
      · intro h
        rw [hfoldw i, hv2, hfoldw l, h]
    obtain ⟨hx1p, hx2p, hx5p, hncv⟩ :=
      HYPER_MM_COLLINEAR_p34 s k l w v1 v2 x1 x2 x5 hk hs hmw hk3
        hv2.symm hv1.symm hx1def.symm hx2def.symm
        (by simpa only [norm_sub_rev] using hx5def.symm)
    obtain ⟨eA, heA, hannA⟩ :=
      DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28 v1 v2 x1 x2 x5 (-1) hx1p hx2p hx5p hnorm2 hncv
        hx1def.symm hx2def.symm hx5def.symm rfl
    have hajj : s.a l j = dist v2 (w j) := by
      rw [(hsym l j).1, hv2, dist_comm]
      exact haj
    have hltj : dist v2 (w j) < s.b l j := by
      rw [hv2, dist_comm, (hsym l j).2.2.2.1]
      exact hbj
    obtain ⟨eAc, heAc, hAw⟩ :=
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28 s w k l j v1 v2 x1 x2 x5 (-1)
        hs hmw hk hk3 hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl hnc haff
        hj.symm hajj
    have hbound : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) →
        s.a l i < dist v2 (w i) := by
      intro i hcond
      obtain ⟨h1, h2⟩ := hcond
      by_cases hiq : i % k = (l + 1) % k
      · have ea : s.a l i = s.a l (l + 1) := by rw [hfolda i, hiq, ← hfolda (l + 1)]
        have ew : w i = w (l + 1) := by rw [hfoldw i, hiq, ← hfoldw (l + 1)]
        rw [ea, ew, hv2]
        exact hltA
      · have hd : scsDiag k l i := ⟨h1, fun h => hiq h.symm, h2⟩
        exact hdiag2 i hd
    obtain ⟨eAA, heAA, hAAw⟩ :=
      DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28 s w k l j v1 v2 x1 x2 x5 (-1)
        hs hmw hk hk3 hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl hnc haff
        hj.symm hajj hbound
    obtain ⟨eB, heB, hBw⟩ :=
      DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28 s w k l j v1 v2 x1 x2 x5 (-1)
        hk3 hs hmw hk hv2.symm hv1.symm hx1def.symm hx2def.symm hx5def.symm rfl hnc haff
        hj.symm hltj hdiag1
    obtain ⟨eD, heD, hDw⟩ :=
      V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28 s k w l j v1 v2 x1 x2 x5 (-1) hk hk3 hs hmw
        haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hv2.symm hv1.symm hx1def.symm hx2def.symm
        hx5def.symm rfl hnorm2 hlunar
    obtain ⟨eF, heF, hFw⟩ :=
      EXISTS_SMALL_LE_CONST_ADD_p28 v1 v2 (w (l + 1)) x1 x2 x5 (s.a l (l + 1)) (-1)
        hx1p hx2p hx5p hncv hx1def.symm hx2def.symm hx5def.symm rfl (by rw [hv2]; exact hltA)
    set e1 : ℝ := min (min (min (min eAc eAA) eB) eD) eA / 2 with he1def
    have he1pos : 0 < e1 := by
      have h2 : 0 < min (min (min (min eAc eAA) eB) eD) eA :=
        lt_min (lt_min (lt_min (lt_min heAc heAA) heB) heD) heA
      rw [he1def]; linarith
    have he1Ac : e1 < eAc := by
      have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eAc :=
        (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      rw [he1def]; nlinarith
    have he1AA : e1 < eAA := by
      have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eAA :=
        (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      rw [he1def]; nlinarith
    have he1B : e1 < eB := by
      have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eB :=
        (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      rw [he1def]; nlinarith
    have he1D : e1 < eD := by
      have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eD :=
        (min_le_left _ _).trans (min_le_right _ _)
      rw [he1def]; nlinarith
    have he1Ann : e1 < eA := by
      have h2 : min (min (min (min eAc eAA) eB) eD) eA ≤ eA := min_le_right _ _
      rw [he1def]; nlinarith
    have hbbs : ∀ t : ℝ, 0 < t → t < e1 →
        BBsV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t) := by
      intro t ht0 ht1
      have htAnn : t < eA := lt_trans ht1 he1Ann
      have htAA : t < eAA := lt_trans ht1 he1AA
      have htB : t < eB := lt_trans ht1 he1B
      have htD : t < eD := lt_trans ht1 he1D
      have hmove : ∀ i, w i = v2 →
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t =
            v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 := by
        intro i hi
        rw [v3DeforV5_p28, hi, v3DeforV4_p28, if_pos rfl]
      have hkeep : ∀ i, w i ≠ v2 → v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t = w i := by
        intro i hi
        rw [v3DeforV5_p28, v3DeforV4_p28]
        have hne' : w i - v1 ≠ v2 - v1 := by
          intro h
          exact hi (by
            have h2 := congrArg (fun z : V3 => z + v1) h
            simpa using h2)
        rw [if_neg hne', sub_add_cancel]
      have hAA_at : ∀ r : ℕ, ¬(l % k = r % k) →
          s.a l r < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r) := by
        intro r hr
        have h := hAAw t (r % k) ⟨ht0, htAA, by rw [Nat.mod_mod]; exact hr⟩
        rwa [← hfolda r, ← hfoldw r] at h
      have hB_at : ∀ r : ℕ, ¬(l % k = r % k) →
          dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w r) < s.b l r := by
        intro r hr
        have h := hBw t (r % k) ⟨ht0, htB, by rw [Nat.mod_mod]; exact hr⟩
        rwa [← hfoldb r, ← hfoldw r] at h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, rfl⟩ := hx
        change v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t ∈ ballAnnulus
        by_cases hi : w i = v2
        · rw [hmove i hi]
          have h := hannA t ⟨by linarith only [heA, ht0], htAnn⟩
          rwa [v3DeforV4_p28, if_pos rfl] at h
        · rw [hkeep i hi]
          exact hbb.1 (Set.mem_range_self i)
      · intro i
        show v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + s.k)) t =
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t
        rw [hbb.2.1 i]
      · intro i j
        by_cases hi : i % k = l % k
        · by_cases hj' : j % k = l % k
          · have hwi : w i = v2 := (hwliff i).mpr hi
            have hwj : w j = v2 := (hwliff j).mpr hj'
            have hdist0 : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t) = 0 := by
              rw [hmove i hwi, hmove j hwj, dist_self]
            have haij : s.a i j = 0 := by
              rw [CHANGE_A_SCS_MODL_p28 s hs i l j (by rw [hk]; exact hi),
                CHANGE_A_SCS_MODR_p28 s hs j l l (by rw [hk]; exact hj'),
                hdiag0 l]
            have hab : s.a i j ≤ s.b i j :=
              le_trans (hchain i j).1 (le_trans (hchain i j).2.1 (hchain i j).2.2)
            constructor
            · rw [hdist0, haij]
            · rw [hdist0]; exact le_trans (le_of_eq haij.symm) hab
          · have hwi : w i = v2 := (hwliff i).mpr hi
            have hwj : w j ≠ v2 := fun h => hj' ((hwliff j).mp h)
            have haij : s.a i j = s.a l j :=
              CHANGE_A_SCS_MODL_p28 s hs i l j (by rw [hk]; exact hi)
            have hbij : s.b i j = s.b l j :=
              CHANGE_B_SCS_MODL_p28 s hs i l j (by rw [hk]; exact hi)
            have hdist : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
                = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) := by
              rw [hmove i hwi, hkeep j hwj]
            constructor
            · rw [haij, hdist]
              exact le_of_lt (hAA_at j (fun h => hj' h.symm))
            · rw [hbij, hdist]
              exact le_of_lt (hB_at j (fun h => hj' h.symm))
        · by_cases hj' : j % k = l % k
          · have hwj : w j = v2 := (hwliff j).mpr hj'
            have hwi : w i ≠ v2 := fun h => hi ((hwliff i).mp h)
            have haij : s.a i j = s.a l i := by
              rw [CHANGE_A_SCS_MODR_p28 s hs j l i (by rw [hk]; exact hj')]
              exact (hsym i l).1
            have hbij : s.b i j = s.b l i := by
              rw [CHANGE_B_SCS_MODR_p28 s hs j l i (by rw [hk]; exact hj')]
              exact (hsym i l).2.2.2.1
            have hdist : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t)
                = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) := by
              rw [hkeep i hwi, hmove j hwj, dist_comm]
            constructor
            · rw [haij, hdist]
              exact le_of_lt (hAA_at i (fun h => hi h.symm))
            · rw [hbij, hdist]
              exact le_of_lt (hB_at i (fun h => hi h.symm))
          · have hwi : w i ≠ v2 := fun h => hi ((hwliff i).mp h)
            have hwj : w j ≠ v2 := fun h => hj' ((hwliff j).mp h)
            have hdist : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w j) t) = dist (w i) (w j) := by
              rw [hkeep i hwi, hkeep j hwj]
            rw [hdist]
            exact hbb.2.2.1 i j
      · refine Or.inr ?_
        simpa only [v3DeforV5_p28] using hDw t ⟨by linarith, htD⟩
    obtain ⟨eT, heT, htau⟩ :=
      TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28 s k w l j v1 v2 x1 x2 x5 (-1) e1 hk hk3 hs hmw haz
        hnc haff hj haj hbj hdiag1 hdiag2 hJ hv2.symm hv1.symm hx1def.symm hx2def.symm
        hx5def.symm rfl (fun t ht => hbbs t ht.1 ht.2) he1pos
    set t0 : ℝ := min (min e1 eT) eF / 2 with ht0def
    have ht0pos : 0 < t0 := by
      have h2 : 0 < min (min e1 eT) eF := lt_min (lt_min he1pos heT) heF
      rw [ht0def]; linarith
    have ht0e1 : t0 < e1 := by
      have h2 : min (min e1 eT) eF ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
      rw [ht0def]; nlinarith
    have ht0eT : t0 < eT := by
      have h2 : min (min e1 eT) eF ≤ eT := (min_le_left _ _).trans (min_le_right _ _)
      rw [ht0def]; nlinarith
    have ht0eF : t0 < eF := by
      have h2 : min (min e1 eT) eF ≤ eF := min_le_right _ _
      rw [ht0def]; nlinarith
    have hbbs0 : BBsV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0) :=
      hbbs t0 ht0pos ht0e1
    have htaut : taustarV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
        = taustarV39 s w := htau t0 ⟨ht0pos, ht0eT⟩
    have hbbprime : (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0) ∈ BBprimeV39 s := by
      refine ⟨hbbs0, ?_, ?_⟩
      · intro ww hww
        rw [htaut]
        exact hmin ww hww
      · rw [htaut]
        exact hneg
    have hleidx : BBindexMinV39 s ≤
        BBindexV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0) :=
      w1bbindexMin_le s hbbprime
    have hltidx : BBindexV39 s (fun i => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
        < BBindexV39 s w := by
      have hmove0 : ∀ i, w i = v2 →
          v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0 =
            v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1 := by
        intro i hi
        rw [v3DeforV5_p28, hi, v3DeforV4_p28, if_pos rfl]
      have hkeep0 : ∀ i, w i ≠ v2 → v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0 = w i := by
        intro i hi
        rw [v3DeforV5_p28, v3DeforV4_p28]
        have hne' : w i - v1 ≠ v2 - v1 := by
          intro h
          exact hi (by
            have h2 := congrArg (fun z : V3 => z + v1) h
            simpa using h2)
        rw [if_neg hne', sub_add_cancel]
      have hltl1 : s.a l (l + 1) <
          dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1) (w (l + 1)) :=
        hFw t0 ⟨by linarith, ht0eF⟩
      have hltlk1 : s.a l (l + k - 1) <
          dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1) (w (l + k - 1)) := by
        have h := hAw t0 ⟨ht0pos, lt_trans ht0e1 he1Ac⟩
        rwa [show s.a l j = s.a l (l + k - 1) from by rw [hfolda j, ← hmodi, ← hfolda (l + k - 1)],
          show w j = w (l + k - 1) from by rw [hfoldw j, ← hmodi, ← hfoldw (l + k - 1)]] at h
      have hmod2 : (((l + k - 1) % k) + 1) % k = l % k := by
        rw [w1_mod_succ' (l + k - 1) k, show (l + k - 1) + 1 = l + k by omega,
          Nat.add_mod_right]
      have hsub2 : {i : ℕ | i < s.k ∧ s.a i (i + 1) =
          dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)} ⊂
          {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (w i) (w (i + 1))} := by
        constructor
        · intro i hi'
          obtain ⟨hik, hieq⟩ := hi'
          refine ⟨hik, ?_⟩
          by_contra hne'
          by_cases hcase : w i = v2
          · have hcase2 : w (i + 1) ≠ v2 := by
              intro h
              have h1 := (hwliff i).mp hcase
              have h2 := (hwliff (i + 1)).mp h
              exact succModNe_p28 (k := k) (i := i) (by omega) (by rw [h2, h1])
            have h1 : s.a i (i + 1) = s.a l (l + 1) := by
              rw [CHANGE_A_SCS_MODL_p28 s hs i l (i + 1) (by rw [hk]; exact (hwliff i).mp hcase)]
              exact CHANGE_A_SCS_MODR_p28 s hs (i + 1) (l + 1) l
                (by rw [hk]; exact w1_mod_succ (a := i) (b := l) ((hwliff i).mp hcase))
            have h2 : w (i + 1) = w (l + 1) :=
              CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (i + 1) (l + 1) hs hbb
                (by rw [hk]; exact w1_mod_succ (a := i) (b := l) ((hwliff i).mp hcase))
            have h3 : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)
                = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1)
                  (w (l + 1)) := by
              rw [hmove0 i hcase, hkeep0 (i + 1) hcase2, h2]
            rw [h1, h3] at hieq
            exact absurd hieq (ne_of_lt hltl1)
          · by_cases hcase2 : w (i + 1) = v2
            · have h1 : s.a i (i + 1) = s.a l (l + k - 1) := by
                have hmod : (i + 1) % k = l % k := (hwliff (i + 1)).mp hcase2
                have hmodi' : i % k = (l + k - 1) % k := (EQ_SUC_K_SUB3_p28 hmod.symm hk3).symm
                rw [CHANGE_A_SCS_MODL_p28 s hs i (l + k - 1) (i + 1) (by rw [hk]; exact hmodi')]
                rw [CHANGE_A_SCS_MODR_p28 s hs (i + 1) l (l + k - 1) (by rw [hk]; exact hmod)]
                exact (hsym (l + k - 1) l).1
              have h2 : w i = w (l + k - 1) := by
                have hmodi' : i % k = (l + k - 1) % k :=
                  (EQ_SUC_K_SUB3_p28 ((hwliff (i + 1)).mp hcase2).symm hk3).symm
                rw [hfoldw i, hmodi', ← hfoldw (l + k - 1)]
              have h3 : dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
                  (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)
                  = dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1)
                    (w (l + k - 1)) := by
                rw [hkeep0 i hcase, hmove0 (i + 1) hcase2, h2, dist_comm]
              rw [h1, h3] at hieq
              exact absurd hieq (ne_of_lt hltlk1)
            · rw [hkeep0 i hcase, hkeep0 (i + 1) hcase2] at hieq
              exact hne' hieq
        · intro hsubm
          have hmemT : (l + k - 1) % k ∈
              {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (w i) (w (i + 1))} := by
            refine ⟨by rw [hk]; exact Nat.mod_lt _ hkpos, ?_⟩
            have e1' : s.a ((l + k - 1) % k) (((l + k - 1) % k) + 1) = s.a l (l + k - 1) := by
              rw [CHANGE_A_SCS_MODL_p28 s hs ((l + k - 1) % k) (l + k - 1) (((l + k - 1) % k) + 1)
                (by rw [hk, Nat.mod_mod])]
              rw [CHANGE_A_SCS_MODR_p28 s hs (((l + k - 1) % k) + 1) l (l + k - 1)
                (by rw [hk]; exact hmod2)]
              exact (hsym (l + k - 1) l).1
            have e2' : dist (w ((l + k - 1) % k)) (w (((l + k - 1) % k) + 1))
                = dist (w (l + k - 1)) (w l) := by
              have h1 : w ((l + k - 1) % k) = w (l + k - 1) :=
                CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w ((l + k - 1) % k) (l + k - 1) hs hbb
                  (by rw [hk, Nat.mod_mod])
              have h2 : w (((l + k - 1) % k) + 1) = w l :=
                CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (((l + k - 1) % k) + 1) l hs hbb
                  (by rw [hk]; exact hmod2)
              rw [h1, h2]
            rw [e1', e2', dist_comm]
            exact hB
          have hnotmem : (l + k - 1) % k ∉ {i : ℕ | i < s.k ∧ s.a i (i + 1) =
              dist (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w i) t0)
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (i + 1)) t0)} := by
            intro hmem
            obtain ⟨-, htight⟩ := hmem
            have e1' : s.a ((l + k - 1) % k) (((l + k - 1) % k) + 1) = s.a l (l + k - 1) := by
              rw [CHANGE_A_SCS_MODL_p28 s hs ((l + k - 1) % k) (l + k - 1) (((l + k - 1) % k) + 1)
                (by rw [hk, Nat.mod_mod])]
              rw [CHANGE_A_SCS_MODR_p28 s hs (((l + k - 1) % k) + 1) l (l + k - 1)
                (by rw [hk]; exact hmod2)]
              exact (hsym (l + k - 1) l).1
            have hne_v2 : w ((l + k - 1) % k) ≠ v2 := by
              intro h
              have h2 := (hwliff ((l + k - 1) % k)).mp h
              rw [Nat.mod_mod] at h2
              have h3 : (l + (k - 1)) % k = l % k := by
                rw [show l + (k - 1) = l + k - 1 by omega]
                exact h2
              exact w5cD6_mod_add_ne_p28 (l := l) (by omega) (by omega) h3
            have hmv : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w ((l + k - 1) % k)) t0
                = w (l + k - 1) := by
              rw [hkeep0 ((l + k - 1) % k) hne_v2]
              exact CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w ((l + k - 1) % k) (l + k - 1) hs hbb
                (by rw [hk, Nat.mod_mod])
            have hmv2 : v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (((l + k - 1) % k) + 1)) t0
                = v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t0) + v1 := by
              have hthis : w (((l + k - 1) % k) + 1) = v2 := by
                rw [CHANGE_W_IN_BBS_MOD_IS_SCS_p28 s w (((l + k - 1) % k) + 1) l hs hbb
                  (by rw [hk]; exact hmod2)]
              exact hmove0 _ hthis
            rw [e1', hmv, hmv2, dist_comm] at htight
            exact absurd htight (ne_of_lt hltlk1)
          exact hnotmem (hsubm hmemT)
      have hfin : {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (w i) (w (i + 1))}.Finite :=
        (Set.finite_Iio s.k).subset (fun i hi => hi.1)
      have := Set.ncard_lt_ncard hsub2 hfin
      simpa only [BBindexV39] using this
    rw [hidxmin] at hltidx
    linarith
  · have hsub : l + (k - 1) = l + k - 1 := by omega
    rw [hsub, hB]

/-- HOL `NUXCOEA` (NUXCOEA.hl:6469; `mk_imp (ZLZTHIC_concl, mk_imp
(MHAEYJN_concl, NUXCOEA_concl))`).  DISCHARGES: proving this discharges the
`ZLZTHIC_p14`/`MHAEYJN` registry antecedents for the a-edge pin. -/
theorem NUXCOEA_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (hz : ZLZTHIC_prop_p28) (hm : MHAEYJN_prop_p28)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k ∨ (j + 1) % k = l % k)
    (haj : s.a j l = dist (w j) (w l)) (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
    s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  by_cases h2 : ‖w l‖ = 2
  · rcases hj with hj | hj
    · exact w1_nuxcoea_case1 s k w l j hk hk3 hs hmw haz hnc haff hj haj hbj hdiag1 hdiag2
        hJ h2 hlunar
    · exact w1_nuxcoea_case2 s k w l j hk hk3 hs hmw haz hnc haff hj haj hbj hdiag1 hdiag2
        hJ h2 hlunar
  · exact IMJXPHR_p34 hz hm s k w l hk hs hmw haz hk3 hnc haff hdiag1
      (Ne.symm h2) hdiag2 hJ hlunar

/-- HOL `NUXCOEAv2` (NUXCOEA.hl:7711; `NUXCOEA_concl` without the
`ZLZTHIC`/`MHAEYJN` antecedents, via `NUXCOEA` + the registry theorems). -/
theorem NUXCOEAv2_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
    (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hj : j % k = (l + 1) % k ∨ (j + 1) % k = l % k)
    (haj : s.a j l = dist (w j) (w l)) (hbj : dist (w j) (w l) < s.b j l)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
    s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  exact NUXCOEA_p28 s k w l j ZLZTHIC_p14 MHAEYJN_p37 hk hk3 hs hmw haz hnc haff hj haj
    hbj hdiag1 hdiag2 hJ hlunar

/-- HOL `IMJXPHRv2` (NUXCOEA.hl:7717; statement `IMJXPHR_concl`,
IMJXPHR.hl:9682). -/
theorem IMJXPHRv2_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ)
    (hk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
    (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
    (hk3 : 3 < k)
    (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
    (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hnorm : ‖w l‖ ≠ 2)
    (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
    s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  exact IMJXPHR_p34 ZLZTHIC_p14 MHAEYJN_p37 s k w l hk hs hmw haz hk3 hnc haff hdiag1
    (Ne.symm hnorm) hdiag2 hJ hlunar

/-- HOL `ODXLSTCv2` (NUXCOEA.hl:7723; statement `ODXLSTCv2_concl`,
ODXLSTC.hl:1695; a `False`-shaped no-go lemma). -/
theorem ODXLSTCv2_p28 (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ)
    (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hk : s.k = k) (hk3 : 3 < k)
    (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
    (hnorm : ‖w l‖ ≠ 2)
    (hlt : ∀ i : ℕ, ¬(i % k = l % k) → s.a l i < dist (w l) (w i))
    (hJ : ∀ i, ¬ s.J l i)
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3),
      V = Set.range w → E = (Set.range fun i : ℕ => {w i, w (i + 1)}) →
        ¬ Lunar v (w l) V E) :
    False := by
  exact w13_ODXLSTCv2_parametric_from_p31 ODXLSTCv2_p31 ZLZTHIC_p14 MHAEYJN_p37
    s k w l hs hmw hk hk3 hdiag1 hnorm hlt hJ hlunar

end Kepler.Text
