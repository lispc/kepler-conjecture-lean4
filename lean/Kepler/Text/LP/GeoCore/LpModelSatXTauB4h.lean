/-
  Kepler.Text.LP.GeoCore.LpModelSatXTauB4h — TRUE supply for the `tauB4h`
  split family (lane `hlp-modelsatx-m2-gap4`, 2026-12-10; pure addition).

  Consumes the new public `TameLp.ineq_tau4_pro_tauVEF` (upstream Part02
  patch, same lane; HOL `lp_main_estimate-compiled.hl:1184`, aux `:1134`)
  with the numeric core `hmain.2.2.2.2.1` (`JEJTVGB_quad_pro_concl`,
  `appendix.hl:166`).

  The supply's explicit premises are the HOL `ineq_tau4_pro` guard:
  `y5, y6, y8 ≤ 2.52`, `2.52 ≤ y9 ≤ sqrt 8` at the 4-dart, plus the two
  diagonal bounds `y4'(d) ≥ sqrt 8`, `y4'(f d) ≥ sqrt 8`.  The non-edge
  hypothesis of the fan lemma is derived from the diagonal bounds via
  `Quad.quad_diags_imp` (QuadSupply pattern, `3` -> `sqrt 8`); the
  exceptional edge at the rotated dart `(d.2, u) = f d` is `y6(f d) = y9(d)`.

  Trust: no axiom / sorry / admit / native_decide.
-/
import Kepler.Text.LP.GeoCore.LpModelSatX
import Kepler.Text.LP.GeoCore.LpGeoQuadDict
import Kepler.Text.TameLp.Part02

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.TauB4h

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.Quad

/-- **`tauB4h` true supply**: the HOL `ineq_tau4_pro` guard (edge/`y9`
bounds + the two diagonal `sqrt 8` bounds) plus `hmain` implies the model
row at the geometric point. -/
theorem mSatRX_tauB4h_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tauB4h)
    (h5 : y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ 2.52)
    (h6 : y6Fan (ctx.g (dk ctx.gdata 4 i)) ≤ 2.52)
    (h8 : y8Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ 2.52)
    (h9 : 2.52 ≤ y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧
      y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ Real.sqrt 8)
    (hy4 : Real.sqrt 8 ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    (hy4f : Real.sqrt 8 ≤ y4pFan ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tauB4h i) := by
  -- the numeric core, at the exact raw atom the row uses
  have hτ_raw : (0.477 : ℝ) ≤ tauVEF_p2 ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))) := by
    have hdK := ctx.g_dk_mem_dartsK hi
    rcases ctx with
      ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hdK h5 h6 h8 h9 hy4 hy4f ⊢
    subst hE
    obtain ⟨hdarts, hcard⟩ := hdK
    set d : V3 × V3 := g (dk ⟨L⟩ 4 i) with hd
    have hd1 : d ∈ dart1OfFan V (ESTD V) := by
      rw [hd]; exact dartsTl_mem hdarts
    have h4d : ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard = 4 := by
      rw [hd]; exact hcard
    -- the quad face cycle
    obtain ⟨hFace, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ :=
      fan4_cycle (v := d.1) (w := d.2) hfan hd1 h4d
    set u : V3 := inverse1SigmaFan 0 V (ESTD V) d.2 d.1 with hu
    set w' : V3 := inverse1SigmaFan 0 V (ESTD V) u d.2 with hw'
    -- non-edge bounds at the face of d (the two diagonal guards)
    have hne_d : ∀ a b : V3, a ≠ b →
        a ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hfan).face d) →
        b ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hfan).face d) →
        {a, b} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) →
        Real.sqrt 8 ≤ dist a b := by
      intro a b hab ha hb hne
      have hq := quad_diags_imp (v := d.1) (w := d.2) hfan hd1 h4d hab ha hb hne
      rw [← hu, ← hw'] at hq
      have hσwu : sigmaFan 0 V (ESTD V) d.2 u = d.1 := by
        have h := (INVERSE1_SIGMA_FAN hfan).2.1 d.1 (by
          rw [Set.pair_comm]; exact hd1)
        rwa [← hu] at h
      have hy4d : Real.sqrt 8 ≤ y4pFan V (ESTD V) (d.1, d.2) := hy4
      have hy4dist : Real.sqrt 8 ≤ dist d.2 w' := by
        have h := (ys_eq (v := d.1) (w := d.2) hfan hd1).2.2.2.1
        rw [hσvw] at h
        linarith
      have hy4f' : Real.sqrt 8 ≤ y4pFan V (ESTD V) (d.2, u) := by
        have hx0' : fFanPairExt 0 V (ESTD V) (d.1, d.2) = (d.2, u) := hx0
        rw [← hx0']
        exact hy4f
      have hy4fdist : Real.sqrt 8 ≤ dist u d.1 := by
        have h := (ys_eq (v := d.2) (w := u) hfan hwu1).2.2.2.1
        rw [hσwu] at h
        linarith
      rcases hq with (hq1 | hq1) | (hq1 | hq1)
      · have h1 : a = d.2 := congrArg Prod.fst hq1
        have h2 : b = w' := congrArg Prod.snd hq1
        rw [h1, h2]; exact hy4dist
      · have h1 : a = w' := congrArg Prod.fst hq1
        have h2 : b = d.2 := congrArg Prod.snd hq1
        rw [h1, h2, dist_comm]; exact hy4dist
      · have h1 : a = d.1 := congrArg Prod.fst hq1
        have h2 : b = u := congrArg Prod.snd hq1
        rw [h1, h2, dist_comm]; exact hy4fdist
      · have h1 : a = u := congrArg Prod.fst hq1
        have h2 : b = d.1 := congrArg Prod.snd hq1
        rw [h1, h2]; exact hy4fdist
    -- the rotated dart (d.2, u) = f d lies in the same 4-face
    have hmem : (d.2, u) ∈ (hypermapOfFanTl V (ESTD V) hfan).face (d.1, d.2) := by
      rw [hFace]; simp
    have hfare : (hypermapOfFanTl V (ESTD V) hfan).face (d.2, u)
        = (hypermapOfFanTl V (ESTD V) hfan).face d :=
      (Hypermap.face_eq_of_mem
        (hypermapOfFanTl V (ESTD V) hfan) hmem).symm
    have h4e : ((hypermapOfFanTl V (ESTD V) hfan).face (d.2, u)).ncard = 4 := by
      rw [hfare]; exact h4d
    -- exceptional edge at the rotated dart: y6 (f d) = y9 d
    have hk6 : y6Fan (d.2, u) = y9Fan V (ESTD V) d := by
      have h := (dart4_yf_eq hfan hd1 h4d).2.2.2.2.1
      rw [← hx0]
      exact h
    have h9d : 2.52 ≤ y9Fan V (ESTD V) d := h9.1
    have h9u : y9Fan V (ESTD V) d ≤ Real.sqrt 8 := h9.2
    have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
    have hex : 2 * h0 ≤ y6Fan (d.2, u) ∧ y6Fan (d.2, u) ≤ Real.sqrt 8 := by
      constructor
      · rw [hk6]; linarith [hh0, h9d]
      · rw [hk6]; exact h9u
    have hne : ∀ a b : V3, a ≠ b →
        a ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hfan).face (d.2, u)) →
        b ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hfan).face (d.2, u)) →
        {a, b} ∉ ePrime_p2 (ESTD V)
          ((hypermapOfFanTl V (ESTD V) hfan).face (d.2, u)) →
        Real.sqrt 8 ≤ dist a b := by
      intro a b hab ha hb hne'
      rw [hfare] at ha hb hne'
      exact hne_d a b hab ha hb hne'
    -- the upstream fan lemma at the rotated dart
    have hτe := ineq_tau4_pro_tauVEF V hlpfan hmain.2.2.2.2.1 (d.2, u)
      ⟨mem_dartsTl hwu1, h4e⟩ hex hne
    have hτd : (0.477 : ℝ) ≤ tauVEF_p2 V (ESTD V)
        ((hypermapOfFanTl V (ESTD V) hfan).face d) := by
      rw [← hfare]; exact hτe
    exact hτd
  -- the model row
  have hdL := ctx.dk_mem_darts hi
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL]
  unfold lptauFan
  rw [abs_of_nonneg (by linarith)]
  norm_num
  linarith

#print axioms mSatRX_tauB4h_guarded

end Kepler.Text.LP.GeoCore.ModelX.TauB4h
