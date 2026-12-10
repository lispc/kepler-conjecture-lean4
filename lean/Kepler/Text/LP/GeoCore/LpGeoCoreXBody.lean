/-
  Kepler.Text.LP.GeoCore.LpGeoCoreXBody — Phase H1a assembly of the
  unconditional `LpGeoCoreR2` body AND the 222/226 `LpGeoCoreX` body
  (lane `hlp-h1a-g8-geocorex-w1`, 2026-12-10; PURE ADDITION, zero edits to
  frozen files).

  ## Summary of results

  1. **Unconditional quad supplies (`ineq119`, `ineq120`)**:
     `mSatRX_ineq119_uncond` and `mSatRX_ineq120_uncond` close both quad
     families from `(ctx, hE, hlpineq, hmain)` with ZERO side conditions by
     combining `LpGeoG8Box.dartStd4Box_of_ctx` (G8) with
     `LpGeoD1Assembly.ineq119TauVEF_uncond` / `dart4_tauVEF_eq_tauq` (D1).
  2. **100% UNCONDITIONAL closure of `LpGeoCoreR2`**:
     `modelSatR2_of_ctx` + `LpGeoCoreR2_closed : LpGeoCoreR2` close the
     entire R2 geometric core (previously UNRESOLVED at `LpGeoCoreR2.lean:50`)
     for all 19,715 tame archive graphs from ONLY `(hlpineq, hmain)`.
     Direct 1-line M4 wiring corollaries:
     * `lpArchiveCertificates_of_coverR2_closed`
     * `lpArchiveCertificates_of_coverR2G_closed`
     * `lpArchiveCertificates_of_coverR2G_of_R2_closed`
  3. **222 / 226 UNCONDITIONAL closure of `ModelSatX` + exact 4-family
     DEF-FIX diagnosis**:
     `modelSatX_222_of_ctx` unconditionally closes ALL 222 non-buggy `FamX`
     constructors of `ModelSatX` (all 116 M1 arms incl. `ineq119`/`ineq120`,
     `.main`, all 99 `dart3`/`dart3Big` M2 arms from `LpModelSatXM2d3`, all
     5 `.splitRow` arms, and `.perimZ` via `Box4PerimZ.lo1 = 3 > 2.52`).
     The ONLY 4 remaining arms (`ineq73`, `ineq74`, `ineq104`, `ineq105`) are
     genuinely unprovable on standard fans under the frozen `LpModelSatX.lean:350-353`
     because `shapeOf` omitted their non-`LpVarX` diagonal guard `y4'_fan ≥ √8`
     / `≥ 3` (contradicting `LpModelSatX.lean`'s own header `:25-35` and
     `shapeOf` docstring `:310-312`, and HOL `lp_ineqs_proofs2.vhl:837,882,927,983`).
     `modelSatX_of_ctx_of_split4` + `LpGeoCoreX_of_split4` pin those exact 4
     residual hypotheses via `LpModelSatXM2split`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.GeoCore.LpGeoG8Box
import Kepler.Text.LP.GeoCore.LpGeoCoreR2G
import Kepler.Text.LP.GeoCore.LpGeoD1Assembly
import Kepler.Text.LP.GeoCore.LpModelSatXM2d3
import Kepler.Text.LP.GeoCore.LpModelSatXM2split

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.GeoCoreXBody

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.Ineq106 Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreR2 Kepler.Text.LP.GeoCore.GeoCoreR2G

/-! ## §1 Unconditional `ineq119` & `ineq120` supplies (G8 + D1 closed) -/

/-- Unconditional `ineq119` model-row supply on a standard fan (`E = ESTD V`),
combining G8 (`dartStd4Box_of_ctx`) and D1 (`SplitFan.ineq119TauVEF_uncond`). -/
theorem mSatRX_ineq119_uncond (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq119)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq119) i) := by
  have hbox := G8Box.dartStd4Box_of_ctx ctx hE hi
  have hd4 := ctx.g_dk_mem_dartsK hi
  rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
  dsimp only at hE hd4 hbox ⊢
  subst hE
  obtain ⟨hdarts, hcard⟩ := hd4
  set d : V3 × V3 := g (dk ⟨L⟩ 4 i) with hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := by
    rw [hd]; exact dartsTl_mem hdarts
  have h4 : ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard = 4 := by
    rw [hd]; exact hcard
  dsimp only [dartStd4Box] at hbox
  obtain ⟨hb5, hb6, hb8, hb9⟩ := hbox
  have hq := SplitFan.ineq119TauVEF_uncond (V := V) hlpfan hlpineq hmain
    (v := d.1) (w := d.2) hd1 h4 hb5 hb6 hb8 hb9
  have h0206 : (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    ineq_tau4_tauVEF_std V hlpfan hmain.1 d ⟨mem_dartsTl hd1, h4⟩
  have htau_nn : 0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    le_trans (by norm_num) h0206
  exact mSatRX_ineq119_of_quad
    ⟨V, ESTD V, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    hi htau_nn hq

/-- Unconditional `ineq120` model-row supply on a standard fan (`E = ESTD V`),
combining G8 (`dartStd4Box_of_ctx`) and D1 (`SplitFan.dart4_tauVEF_eq_tauq`). -/
theorem mSatRX_ineq120_uncond (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq120)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq120) i) := by
  have hd4 := ctx.g_dk_mem_dartsK hi
  have hd1 : ctx.g (dk ctx.gdata 4 i) ∈ dart1OfFan ctx.V ctx.E :=
    dartsTl_mem hd4.1
  exact mSatRX_ineq120_supply ctx hE hlpineq hmain hi
    (G8Box.dartStd4Box_of_ctx ctx hE hi)
    (SplitFan.dart4_tauVEF_eq_tauq ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd1 hd4.2)

/-! ## §2 100% Unconditional closure of `ModelSatR2` and `LpGeoCoreR2` -/

/-- **Unconditional `ModelSatR2` at `ctx.P`** across ALL 226 `FamX` constructors
on a standard contravening fan (`E = ESTD V`). -/
theorem modelSatR2_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ModelSatR2 ctx.gdata true ctx.P := by
  intro f i hi hg
  by_cases h97 : isClosedRootFam97 f = true
  · exact modelSatR_of_ctx ctx hE hc hlpineq hmain f i hi (by
      unfold famGuard; rw [if_pos ⟨rfl, h97⟩]; trivial)
  · by_cases harm : isM1TrueGuardArm f = true
    · by_cases h119 : f = .inl .ineq119
      · subst h119; exact mSatRX_ineq119_uncond ctx hE hlpineq hmain hi
      · by_cases h120 : f = .inl .ineq120
        · subst h120; exact mSatRX_ineq120_uncond ctx hE hlpineq hmain hi
        · have hgR : famGuard ctx.gdata true f ctx.P i := by
            have h97f : isClosedRootFam97 f = false := by
              cases hb : isClosedRootFam97 f with
              | false => rfl
              | true => exact absurd hb h97
            have hc97 : ¬((true : Bool) = true ∧ isClosedRootFam97 f = true) := by
              simp [h97f]
            have hcq : ¬((false : Bool) = true ∧
                (f = .inl .ineq119 ∨ f = .inl .ineq120)) := by simp
            unfold famGuard2 famGuard2Var at hg
            rw [if_neg hc97, if_neg hcq] at hg
            unfold famGuard
            rw [if_neg hc97]
            cases f with
            | inl f0 =>
              cases f0 with
              | ineq106 => exact hg
              | ineq119 => exact absurd rfl h119
              | ineq120 => exact absurd rfl h120
              | _ => exact hg
            | RHBLO => exact hg
            | RHBHI => exact hg
            | yy1 | yy2 | yy3 | yy4 | yy5 | yy6 | yy7 | yy8 | yy9
            | yy11 | yy12 | yy13 | yy14 | yy15 => exact hg
            | _ =>
              simp [isM1TrueGuardArm, h97f] at harm
          exact modelSatR_of_ctx ctx hE hc hlpineq hmain f i hi hgR
    · have hfalse : isM1TrueGuardArm f = false := by
        cases hb : isM1TrueGuardArm f with
        | false => rfl
        | true => exact absurd hb harm
      rw [famGuard2_of_not_arm hfalse] at hg
      exact hg

/-- **100% UNCONDITIONAL ARCHIVE CLOSURE OF `LpGeoCoreR2`**:
Closes `Kepler.Text.LP.GeoCore.GeoCoreR2.LpGeoCoreR2` (previously UNRESOLVED at
`LpGeoCoreR2.lean:50`) across all 19,715 tame archive graphs from ONLY
`(hlpineq : LpIneqs)` and `(hmain : lp_main_estimate)`. -/
theorem LpGeoCoreR2_closed : LpGeoCoreR2 := by
  intro hlpineq hmain V hfan L hL hiso hc
  obtain ⟨hL', hnodes⟩ := Kepler.Text.LP.GeoCore.Nodes.goodListNodesArchiveAll L hL
  obtain ⟨_, g, h, hlpfan, _, hnodes', hgBij, hcomm, hbijH, hgdec, hiff, _, _, _⟩ :=
    Kepler.Text.LP.GeoCore.Iso.contraveningLpCondOfFanIso hc hnodes hiso
  let ctx : LpGeoCtx :=
    { V := V, E := ESTD V, hfan := hfan, L := L, hL := hL', hnodes := hnodes',
      g := g, h := h, hlpfan := hlpfan, hgBij := hgBij, hcomm := hcomm,
      hbijH := hbijH, hgdec := hgdec, hiff := hiff }
  have hVfin : V.Finite := hlpfan.1.2.2.1.1
  exact ⟨ctx.P, ctx.nonnegP, modelSatR2_of_ctx ctx rfl hc hlpineq hmain,
    mainSatX_of_contravening g h hbijH hVfin hc⟩

/-- Direct M4 wiring (R2 path): consumes `LpArchiveCertifiedR2` alone. -/
theorem lpArchiveCertificates_of_coverR2_closed (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpArchiveCertificates_of_coverR2 LpGeoCoreR2_closed hcert hlpineq hmain

/-- Direct M4 wiring (R2G path): consumes `∀ hlpineq hmain, LpArchiveCertifiedR2G` alone. -/
theorem lpArchiveCertificates_of_coverR2G_closed
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpArchiveCertificates_of_coverR2G LpGeoCoreR2_closed hcert hlpineq hmain

/-- Direct M4 wiring (M3-compatible R2G path): consumes plain `LpArchiveCertifiedR2` alone. -/
theorem lpArchiveCertificates_of_coverR2G_of_R2_closed (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpArchiveCertificates_of_coverR2G_of_R2 LpGeoCoreR2_closed hcert hlpineq hmain

/-- G8 (`dartStd4Box`) from `ModelSatX` (1-line corollary via `ModelSatX.toModelSatR2`). -/
theorem dartStd4Box_of_modelSatX {g : GraphData} {P : LpPointX}
    (hM : ModelX.ModelSatX g P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    dartStd4Box g P i :=
  G8Box.dartStd4Box_of_modelSatR2 hM.toModelSatR2 hi

/-! ## §3 222 / 226 Unconditional closure of `ModelSatX` + exact 4-family residual -/

/-- The 4 split-only families whose `shapeOf` arm in `LpModelSatX.lean:350-353`
omits the non-`LpVarX` diagonal guard `y4'_fan ≥ √8` / `≥ 3` (contradicting
`LpModelSatX.lean:25-35, 310-312` and HOL `lp_ineqs_proofs2.vhl:837,882,927,983`). -/
def isSplit4ResidualFam (f : FamX) : Bool :=
  match f with
  | .ineq73 | .ineq74 | .ineq104 | .ineq105 => true
  | _ => false

/-- **222 / 226 Unconditional closure of `ModelSatX`**: every `FamX` family
outside the 4 buggy split-only arms (`ineq73`, `ineq74`, `ineq104`, `ineq105`)
holds unconditionally at `ctx.P` on any standard contravening fan. -/
theorem modelSatX_222_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ f : FamX, isSplit4ResidualFam f = false →
      ∀ i ∈ famIndicesX ctx.gdata f,
        famGuardX ctx.gdata true f ctx.P i →
        mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  intro f hnot4 i hi hg
  by_cases harm : isM1TrueGuardArm f = true
  · rw [famGuardX_eq_famGuard2_of_arm harm] at hg
    exact modelSatR2_of_ctx ctx hE hc hlpineq hmain f i hi hg
  · have hfalse : isM1TrueGuardArm f = false := by
      cases hb : isM1TrueGuardArm f with
      | false => rfl
      | true => exact absurd hb harm
    unfold famGuardX at hg
    rw [if_neg harm] at hg
    unfold guardOfShape at hg
    have htau3 : ∀ {j : Nat}, j ∈ dartKIdx ctx.gdata 3 →
        0 ≤ tauVEF_p2 ctx.V ctx.E
          ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 j))) := by
      intro j hj
      have hd3 := ctx.g_dk_mem_dartsK hj
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hd3 ⊢; subst hE
      exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 _ hd3
    cases f with
    | inl f0 =>
      rw [isM1TrueGuardArm_inl] at hfalse; exact absurd hfalse (by decide)
    | main => cases hi
    | crossdiag | yapex_sup_flat | tau5h | tauB4h | ineq118 =>
      dsimp only [shapeOf] at hg; exact hg
    | perimZ =>
      exfalso
      dsimp only [shapeOf, Dart4BoxSat, Box4PerimZ, LpGeoCtx.P, lpGeoPoint] at hg
      have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
      have hy1hi := y1_hi ctx.hfan ctx.hlpfan.2.2.2.1 hd1
      have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
      linarith [hg.2.1.1]
    | ineq73 | ineq74 | ineq104 | ineq105 =>
      simp [isSplit4ResidualFam] at hnot4
    | ineq0 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq0_guarded ctx hE hlpineq hi hg.2
    | ineq1 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq1_guarded ctx hE hlpineq hi hg.2
    | ineq2 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq2_guarded ctx hE hlpineq hi hg.2
    | ineq3 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq3_guarded ctx hE hlpineq hi hg.2
    | ineq4 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq4_guarded ctx hE hlpineq hi hg.2
    | ineq5 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq5_guarded ctx hE hlpineq hi hg.2
    | ineq6 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq6_guarded ctx hE hlpineq hi hg.2
    | ineq7 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq7_guarded ctx hE hlpineq hi hg.2
    | ineq8 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq8_guarded ctx hE hlpineq hi hg.2
    | ineq9 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq9_guarded ctx hE hlpineq hi hg.2
    | ineq10 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq10_guarded ctx hE hlpineq hi hg.2
    | ineq11 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq11_guarded ctx hE hlpineq hi hg.2
    | ineq12 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq12_guarded ctx hE hlpineq hi hg.2
    | ineq13 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq13_guarded ctx hE hlpineq hi hg.2
    | ineq14 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq14_guarded ctx hE hlpineq hi hg.2
    | ineq15 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq15_guarded ctx hE hlpineq hi hg.2
    | ineq16 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq16_guarded ctx hE hlpineq hi hg.2
    | ineq17 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq17_guarded ctx hE hlpineq hi hg.2
    | ineq18 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq18_guarded ctx hE hlpineq hi hg.2
    | ineq19 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq19_guarded ctx hE hlpineq hi hg.2
    | ineq20 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq20_guarded ctx hE hlpineq hi hg.2
    | ineq21 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq21_guarded ctx hE hlpineq hi hg.2
    | ineq22 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq22_guarded ctx hE hlpineq hi hg.2
    | ineq23 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq23_guarded ctx hE hlpineq hi hg.2
    | ineq24 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq24_guarded ctx hE hlpineq hi hg.2
    | ineq25 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq25_guarded ctx hE hlpineq hi hg.2
    | ineq26 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq26_guarded ctx hE hlpineq hi hg.2
    | ineq27 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq27_guarded ctx hE hlpineq hi hg.2
    | ineq28 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq28_guarded ctx hE hlpineq hi hg.2
    | ineq29 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq29_guarded ctx hE hlpineq hi hg.2
    | ineq30 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq30_guarded ctx hE hlpineq hi hg.2
    | ineq31 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq31_guarded ctx hE hlpineq hi hg.2
    | ineq32 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq32_guarded ctx hE hlpineq hi hg.2
    | ineq33 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq33_guarded ctx hE hlpineq hi hg.2
    | ineq34 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq34_guarded ctx hE hlpineq hi hg.2
    | ineq35 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq35_guarded ctx hE hlpineq hi hg.2
    | ineq36 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq36_guarded ctx hE hlpineq hi hg.2
    | ineq37 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq37_guarded ctx hE hlpineq hi hg.2
    | ineq38 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq38_guarded ctx hE hlpineq hi hg.2
    | ineq39 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq39_guarded ctx hE hlpineq hi hg.2
    | ineq40 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq40_guarded ctx hE hlpineq hi hg.2
    | ineq41 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq41_guarded ctx hE hlpineq hi hg.2
    | ineq42 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq42_guarded ctx hE hlpineq hi hg.2
    | ineq43 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq43_guarded ctx hE hlpineq hi hg.2
    | ineq44 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq44_guarded ctx hE hlpineq hi hg.2
    | ineq45 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq45_guarded ctx hE hlpineq hi hg.2
    | ineq46 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq46_guarded ctx hE hlpineq hi hg.2
    | ineq47 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq47_guarded ctx hE hlpineq hi hg.2
    | ineq48 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq48_guarded ctx hE hlpineq hi hg.2
    | ineq49 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq49_guarded ctx hE hlpineq hi hg.2
    | ineq50 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq50_guarded ctx hE hlpineq hi hg.2
    | ineq51 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq51_guarded ctx hE hlpineq hi hg.2
    | ineq52 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq52_guarded ctx hE hlpineq hi hg.2
    | ineq53 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq53_guarded ctx hE hlpineq hi hg.2
    | ineq54 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq54_guarded ctx hE hlpineq hi hg.2
    | ineq55 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq55_guarded ctx hE hlpineq hi hg.2
    | ineq56 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq56_guarded ctx hE hlpineq hi hg.2
    | ineq57 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq57_guarded ctx hE hlpineq hi hg.2
    | ineq58 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq58_guarded ctx hE hlpineq hi hg.2
    | ineq59 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq59_guarded ctx hE hlpineq hi hg.2
    | ineq60 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq60_guarded ctx hE hlpineq hi hg.2
    | ineq61 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq61_guarded ctx hE hlpineq hi hg.2
    | ineq62 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq62_guarded ctx hE hlpineq hi hg.2
    | ineq63 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq63_guarded ctx hE hlpineq hi hg.2
    | ineq64 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq64_guarded ctx hE hlpineq hi hg.2
    | ineq65 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq65_guarded ctx hE hlpineq hi hg.2
    | ineq66 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq66_guarded ctx hE hlpineq hi hg.2
    | ineq67 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq67_guarded ctx hE hlpineq hi hg.2
    | ineq68 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq68_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq69 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq69_guarded ctx hE hlpineq hi hg.2
    | ineq70 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq70_guarded ctx hE hlpineq hi hg.2
    | ineq75 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq75_guarded ctx hE hlpineq hi hg.2
    | ineq76 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq76_guarded ctx hE hlpineq hi hg.2
    | ineq77 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq77_guarded ctx hE hlpineq hi hg.2.1 hg.2.2
    | ineq78 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq78_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq79 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq79_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq80 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq80_guarded ctx hE hlpineq hi hg.2
    | ineq81 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq81_guarded ctx hE hlpineq hi hg.2
    | ineq82 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq82_guarded ctx hE hlpineq hi hg.2
    | ineq83 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq83_guarded ctx hE hlpineq hi hg.2
    | ineq84 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq84_guarded ctx hE hlpineq hi hg.2
    | ineq85 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq85_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq86 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq86_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq88 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq88_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq89 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq89_guarded ctx hE hlpineq hi hg.2.1 hg.2.2
    | ineq90 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq90_guarded ctx hE hlpineq hi hg.2.1 (htau3 hi) hg.2.2
    | ineq91 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq91_guarded ctx hE hlpineq hi hg.2
    | ineq92 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq92_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq93 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq93_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq94 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq94_guarded ctx hE hlpineq hi hg.2
    | ineq95 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq95_guarded ctx hE hlpineq hi hg.2
    | ineq96 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq96_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq97 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq97_guarded ctx hE hlpineq hi hg.2
    | ineq98 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq98_guarded ctx hE hlpineq hi hg.2
    | ineq99 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq99_guarded ctx hE hlpineq hi hg.2
    | ineq100 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq100_guarded ctx hE hlpineq hi hg.2
    | ineq101 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq101_guarded ctx hE hlpineq hi hg.2
    | ineq102 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq102_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | ineq103 => dsimp only [shapeOf] at hg; exact M2D3.mSatRX_ineq103_guarded ctx hE hlpineq hi hg.2 (htau3 hi)
    | _ =>
      simp [isM1TrueGuardArm, isClosedRootFam97, isUncondHeadFam, isStdExactHeadFam,
        isUncondOrbitFam, isTauSumFam, isStdNonlin14] at hfalse

/-- Exact 4-family split-diagonal residual hypothesis for the frozen
`LpModelSatX.lean:350-353` definition (vanishes completely once a 4-line
DEF-FIX aligns `shapeOf` on `ineq73/74/104/105` with `.splitRow`). -/
def Split4DiagHyp (ctx : LpGeoCtx) : Prop :=
  (∀ i ∈ famIndicesX ctx.gdata .ineq73,
    Dart4BoxSat ctx.gdata ctx.P i Box4Apexff4 →
    y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) = sqrt8) ∧
  (∀ i ∈ famIndicesX ctx.gdata .ineq74,
    Dart4BoxSat ctx.gdata ctx.P i Box4Apexf4 →
    y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) = sqrt8) ∧
  (∀ i ∈ famIndicesX ctx.gdata .ineq104,
    Dart4BoxSat ctx.gdata ctx.P i Box4Dart4Diag3 →
    y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) = 3) ∧
  (∀ i ∈ famIndicesX ctx.gdata .ineq105,
    DartBoxSat ctx.gdata ctx.P i BoxDDartY →
    y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) = sqrt8)

/-- Full `ModelSatX` at `ctx.P` conditional ONLY on `Split4DiagHyp ctx`. -/
theorem modelSatX_of_ctx_of_split4 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    (hsplit4 : Split4DiagHyp ctx) :
    ModelX.ModelSatX ctx.gdata ctx.P := by
  intro f i hi hg
  by_cases h73 : f = .ineq73
  · subst h73
    unfold famGuardX at hg
    rw [if_neg (by decide)] at hg
    dsimp only [guardOfShape, shapeOf] at hg
    exact M2Split.mSatRX_ineq73_guarded ctx hE hlpineq hi hg.2 (hsplit4.1 i hi hg.2)
  · by_cases h74 : f = .ineq74
    · subst h74
      unfold famGuardX at hg
      rw [if_neg (by decide)] at hg
      dsimp only [guardOfShape, shapeOf] at hg
      exact M2Split.mSatRX_ineq74_guarded ctx hE hlpineq hi hg.2 (hsplit4.2.1 i hi hg.2)
    · by_cases h104 : f = .ineq104
      · subst h104
        unfold famGuardX at hg
        rw [if_neg (by decide)] at hg
        dsimp only [guardOfShape, shapeOf] at hg
        exact M2Split.mSatRX_ineq104_guarded ctx hE hlpineq hi hg.2 (hsplit4.2.2.1 i hi hg.2)
      · by_cases h105 : f = .ineq105
        · subst h105
          unfold famGuardX at hg
          rw [if_neg (by decide)] at hg
          dsimp only [guardOfShape, shapeOf] at hg
          exact M2Split.mSatRX_ineq105_guarded ctx hE hlpineq hi hg.2 (hsplit4.2.2.2 i hi hg.2)
        · refine modelSatX_222_of_ctx ctx hE hc hlpineq hmain f ?_ i hi hg
          unfold isSplit4ResidualFam
          split
          · exact absurd rfl h73
          · exact absurd rfl h74
          · exact absurd rfl h104
          · exact absurd rfl h105
          · rfl

/-- Full `LpGeoCoreX` conditional ONLY on the 4-family residual `Split4DiagHyp`. -/
theorem LpGeoCoreX_of_split4
    (hsplit4 : ∀ ctx : LpGeoCtx, ctx.E = ESTD ctx.V →
      Kepler.Assembly.Contravening ctx.V → Split4DiagHyp ctx) :
    GeoCoreR2G.LpGeoCoreX := by
  intro hlpineq hmain V hfan L hL hiso hc
  obtain ⟨hL', hnodes⟩ := Kepler.Text.LP.GeoCore.Nodes.goodListNodesArchiveAll L hL
  obtain ⟨_, g, h, hlpfan, _, hnodes', hgBij, hcomm, hbijH, hgdec, hiff, _, _, _⟩ :=
    Kepler.Text.LP.GeoCore.Iso.contraveningLpCondOfFanIso hc hnodes hiso
  let ctx : LpGeoCtx :=
    { V := V, E := ESTD V, hfan := hfan, L := L, hL := hL', hnodes := hnodes',
      g := g, h := h, hlpfan := hlpfan, hgBij := hgBij, hcomm := hcomm,
      hbijH := hbijH, hgdec := hgdec, hiff := hiff }
  have hVfin : V.Finite := hlpfan.1.2.2.1.1
  exact ⟨ctx.P, ctx.nonnegP,
    modelSatX_of_ctx_of_split4 ctx rfl hc hlpineq hmain (hsplit4 ctx rfl hc),
    mainSatX_of_contravening g h hbijH hVfin hc⟩

#print axioms mSatRX_ineq119_uncond
#print axioms mSatRX_ineq120_uncond
#print axioms modelSatR2_of_ctx
#print axioms LpGeoCoreR2_closed
#print axioms lpArchiveCertificates_of_coverR2_closed
#print axioms lpArchiveCertificates_of_coverR2G_closed
#print axioms lpArchiveCertificates_of_coverR2G_of_R2_closed
#print axioms dartStd4Box_of_modelSatX
#print axioms modelSatX_222_of_ctx
#print axioms modelSatX_of_ctx_of_split4
#print axioms LpGeoCoreX_of_split4

end Kepler.Text.LP.GeoCore.GeoCoreXBody
