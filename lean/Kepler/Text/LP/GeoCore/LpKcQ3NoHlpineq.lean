/-
  Kepler.Text.LP.GeoCore.LpKcQ3NoHlpineq — lane `kc-16-q3-wiring-w1` (2026-12-10).

  No-`hlpineq` Q3 supply: the two numeric ports that `Quad.ineq120TauVEF`
  (HOL `ineq120_tauVEF`, `lp_ineqs_quads.vhl:169`) consumes are re-derived
  from the **proved statements** of the 9 LP rows they need, instead of the
  global `LpIneqs` registry (`Kepler.Assembly.LpIneqs`, 127 rows, still has
  open entries).  `LpIneqs` is never named in this module.

  Fact bindings (`Kepler.Assembly.lpIneqStatement_*` <- proved module):

  * #122 `3287695934` : `LP829Res.lpGate_proved` (`RootGateres.lean:56`)
  * C1 rows:
      000 `6184614449` : `mainEstimate_6184614449` replay, Interval case
                         `Kepler.Interval.Cases.C6184614449_pos` (same
                         45-line wrapper as `Nli.lean:3877`, copied here so
                         that no import of `Kepler.Nli.Assembly.Nli` is
                         needed; the module imports only
                         `Kepler.Interval.Cases.C6184614449`)
      115 `6078657299` : `LP829Res.lp607_proved`  (`Root607res.lean:118`)
      114 `8384429938` : `LP829Res.lp838_proved`  (`Root838res.lean:235`)
      113 `9893763499` : `LP829Res.lp989_proved`  (`Root989res.lean:1019`)
      112 `5429228381` : `LP542Res.lp542_proved`  (`StmtBridge.lean:289`)
      111 `3508342905` : `Taum350B.lpIneqStatement_111_proved`
                         (`Taum350B/StmtBridge.lean:179`)
      109 `1611600345x`: `Taum161.lp161_proved`   (`Taum161/StmtBridge.lean:98`)
      108 `2608321088x`: `Taum260.lp260_proved`   (`Taum260/StmtBridge.lean:118`)

  Port re-derivations (statement bytes identical to the `hlpineq` versions
  in `LpGeoQuadSupply`, only the `hlpineq` parameter is replaced by the
  corresponding proved facts):

  * `y4pFan_hi_noHlpineq`  = `Quad.y4pFan_hi`  with `#122` fixed;
  * `quad4240815464A_noHlpineq` = `Quad.quad4240815464A` with the C1 8 fixed;
  * `ineq120TauVEF_noHlpineq` = `Quad.ineq120TauVEF` (Q3 port) with the two
    above, i.e. no `LpIneqs` premise; the D1 geometric identity is still an
    explicit premise (`htauq`), supplied unconditionally by
    `SplitFan.dart4_tauVEF_eq_tauq`.

  Trust: zero `axiom` / `sorry` / `admit` / `native_decide`; the module is
  not imported by `Kepler.Final`.
-/
import Kepler.Text.LP.GeoCore.LpGeoQuadSupply
import Kepler.Text.LP.GeoCore.LpGeoD1Assembly
import Kepler.Text.TaylorSecond.NLI6.LP829Res.RootGateres
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root607res
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root838res
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root989res
import Kepler.Text.TaylorSecond.NLI6.LP542Res.StmtBridge
import Kepler.Text.TaylorSecond.NLI6.Taum350B.StmtBridge
import Kepler.Text.TaylorSecond.NLI6.Taum161.StmtBridge
import Kepler.Text.TaylorSecond.NLI6.Taum260.StmtBridge
import Kepler.Interval.Cases.C6184614449

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.KcQ3NoLp

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Ineq106

/-! ## §1 The 9 LP facts, bound from their proved modules -/

/-- LP #122 `3287695934` (the y4' gate), proved in `RootGateres`. -/
theorem kcFact122 : Kepler.Assembly.lpIneqStatement_122 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Res.lpGate_proved

/-- LP #115 `6078657299`, proved in `Root607res`. -/
theorem kcFact115 : Kepler.Assembly.lpIneqStatement_115 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Res.lp607_proved

/-- LP #114 `8384429938`, proved in `Root838res`. -/
theorem kcFact114 : Kepler.Assembly.lpIneqStatement_114 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Res.lp838_proved

/-- LP #113 `9893763499`, proved in `Root989res`. -/
theorem kcFact113 : Kepler.Assembly.lpIneqStatement_113 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Res.lp989_proved

/-- LP #112 `5429228381`, proved in `LP542Res`. -/
theorem kcFact112 : Kepler.Assembly.lpIneqStatement_112 :=
  Kepler.Text.TaylorSecond.NLI6.LP542Res.lp542_proved

/-- LP #111 `3508342905`, proved in `Taum350B`. -/
theorem kcFact111 : Kepler.Assembly.lpIneqStatement_111 :=
  Kepler.Text.TaylorSecond.NLI6.Taum350B.lpIneqStatement_111_proved

/-- LP #109 `1611600345x`, proved in `Taum161`. -/
theorem kcFact109 : Kepler.Assembly.lpIneqStatement_109 :=
  Kepler.Text.TaylorSecond.NLI6.Taum161.lp161_proved

/-- LP #108 `2608321088x`, proved in `Taum260`. -/
theorem kcFact108 : Kepler.Assembly.lpIneqStatement_108 :=
  Kepler.Text.TaylorSecond.NLI6.Taum260.lp260_proved

/-- `main_estimate_ineq.hl:1067` (`6184614449`) in curried form (same body as
`Kepler.Assembly.nliT11_6184614449`, `Nli.lean:3877`, which cannot be
imported here because `Nli.lean` imports `NliKcblrqcSplit`). -/
private theorem kcMainEst000 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 →
      (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 →
      (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 →
      (3.3 : ℝ) ≤ y4 → y4 ≤ (4 : ℝ) * h0 →
      (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) * h0 →
      (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 →
      (delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ)) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C6184614449Expr).evalReal ρ
        = -(Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C6184614449Expr, Kepler.Interval.IExpr.evalReal,
      Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h1l h1h h2l h2h h3l h3h h5l h5h h6l h6h
  simp only [h0w] at h4l h4h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C6184614449Box
      ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨11693048463, -30⟩, ⟨27274760317, -30⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C6184614449_pos
    ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- LP #0 `6184614449`, proved via the interval case `C6184614449_pos`. -/
theorem kcFact000 : Kepler.Assembly.lpIneqStatement_000 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact kcMainEst000 y1 y2 y3 y4 y5 y6
    h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-! ## §2 `y4pFan_hi` without `hlpineq` -/

/-- `Quad.y4pFan_hi` (`LpGeoQuadSupply.lean:69`) with the `LpIneqs` lookup of
`3287695934` replaced by the proved statement `kcFact122`.  Statement bytes
identical to the original apart from the dropped `hlpineq` parameter. -/
theorem y4pFan_hi_noHlpineq {V : Set V3} (hlpfan : LpFan V (ESTD V))
    {d : V3 × V3}
    (hd : d ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 4)
    (hb5 : y5Fan V (ESTD V) d ≤ 2.52) (hb6 : y6Fan d ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) d ≤ 2.52) (hb9 : y9Fan V (ESTD V) d ≤ 2.52)
    (hge : 2.52 ≤ y4pFan V (ESTD V) d) :
    y4pFan V (ESTD V) d ≤ 4.37 := by
  by_contra hlt
  push_neg at hlt
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  have hst : Kepler.Assembly.lpIneqStatement_122 := kcFact122
  have hle4 : y4pFan V (ESTD V) d ≤ 4 * h0 := y4pFan_le_4h0 hfan hsub hd
  have h9lo : (2 : ℝ) ≤ y9Fan V (ESTD V) d := y9_lo hfan hpack hd
  have h6lo : (2 : ℝ) ≤ y6Fan d := y6_lo hfan hpack hd
  have h5lo : (2 : ℝ) ≤ y5Fan V (ESTD V) d := y5_lo hfan hpack hd
  have h8lo : (2 : ℝ) ≤ y8Fan V (ESTD V) d := y8_lo hfan hpack hd
  have hfd : fFanPairExt 0 V (ESTD V) d ∈ dart1OfFan V (ESTD V) :=
    yk_fd_in hfan hd
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face
      (fFanPairExt 0 V (ESTD V) d)).ncard = 4 := by
    have hmem1 : fFanPairExt 0 V (ESTD V) d ∈
        orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap d := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      simp only [fFanPairExt, if_pos hd]
    have hEq := orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
    show (orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap
      (fFanPairExt 0 V (ESTD V) d)).ncard = 4
    rw [hEq]
    exact h4
  have hge4f : (2.52 : ℝ) ≤ y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) d) :=
    y4pFan_ge_252_of_card_gt_3 hlpfan hfd (by omega)
  have hle4f : y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) d) ≤ 4 * h0 :=
    y4pFan_le_4h0 hfan hsub hfd
  have hgate := hst (y4pFan V (ESTD V) d) (y9Fan V (ESTD V) d) (y6Fan d)
    (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) d)) (y5Fan V (ESTD V) d)
    (y8Fan V (ESTD V) d)
    ⟨by linarith, hle4⟩
    ⟨by linarith [h9lo], by linarith [hb9, hh0]⟩
    ⟨by linarith [h6lo], by linarith [hb6, hh0]⟩
    ⟨by linarith [hge4f, hh0], by linarith [hle4f]⟩
    ⟨by linarith [h5lo], by linarith [hb5, hh0]⟩
    ⟨by linarith [h8lo], by linarith [hb8, hh0]⟩
  obtain ⟨v, w⟩ := d
  have hwvE : {w, v} ∈ ESTD V := by rw [Set.pair_comm]; exact hd
  set w' : V3 := sigmaFan 0 V (ESTD V) v w with hw'_def
  set u : V3 := inverse1SigmaFan 0 V (ESTD V) w v with hu_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := hcyc
  have hw'eq : inverse1SigmaFan 0 V (ESTD V) u w = w' := by
    rw [← hσvw]
  have hσwu : sigmaFan 0 V (ESTD V) w u = v := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v hwvE
    rwa [← hu_def] at h
  have hinvwu : Function.invFun (fFanPairExt 0 V (ESTD V)) (w, u) = (v, w) := by
    rw [yk_invFunFFanPairExt_apply hfan (w, u), if_pos hwu1, hσwu]
  have hinvvw : Function.invFun (fFanPairExt 0 V (ESTD V)) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd]
  have hy4p : y4pFan V (ESTD V) (v, w) = dist w w' := by
    rw [(ys_eq_alt hfan hd).2.2.2.1]
  have hy9 : y9Fan V (ESTD V) (v, w) = dist w u := by
    have h := y9_eq hfan hd (by simpa using h4)
    rw [← hu_def] at h
    exact h
  have hy6 : y6Fan (v, w) = dist w v := by
    show dist (v, w).1 (v, w).2 = dist w v
    exact dist_comm v w
  have hy4pf : y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)) = dist u v := by
    rw [(ys_eq_alt hfan hfd).2.2.2.1, hx0]
    show dist u (sigmaFan 0 V (ESTD V) w u) = dist u v
    rw [hσwu]
  have hy5 : y5Fan V (ESTD V) (v, w) = dist v w' := by
    show dist (Function.invFun (fFanPairExt 0 V (ESTD V)) (v, w)).1
      (Function.invFun (fFanPairExt 0 V (ESTD V)) (v, w)).2 = dist v w'
    rw [hinvvw]
    exact dist_comm w' v
  have hy8 : y8Fan V (ESTD V) (v, w) = dist w' u := by
    have h := (y78_eq hfan hd (by simpa using h4)).1
    rw [← hu_def, hw'eq] at h
    exact h
  have hpos : 0 ≤ deltaY (y4pFan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w))
      (y6Fan (v, w)) (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
      (y5Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) := by
    have h := DELTA_Y_POS_4POINTS w w' u v
    rw [hy4p, hy9, hy6, hy4pf, hy5, hy8]
    rw [dist_comm v w']
    exact h
  exact absurd hgate (not_lt.mpr hpos)

/-! ## §3 `quad_4240815464_a` without `hlpineq` -/

/-- `Quad.quad4240815464A` (`LpGeoQuadAtoms.lean:764`) with the eight
`LpIneqs` lookups (`6184614449`, `6078657299`, `2608321088x`,
`1611600345x`, `5429228381`, `3508342905`, `8384429938`, `9893763499`)
replaced by the proved statements `kcFact000`/`kcFact115`/`kcFact108`/
`kcFact109`/`kcFact112`/`kcFact111`/`kcFact114`/`kcFact113`. -/
theorem quad4240815464A_noHlpineq :
    ∀ y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ,
      (2 ≤ y1 ∧ y1 ≤ 2 * h0) → (2 ≤ y2 ∧ y2 ≤ 2 * h0) →
      (2 ≤ y3 ∧ y3 ≤ 2 * h0) → (2 * h0 ≤ y4 ∧ y4 ≤ 4.37) →
      (2 ≤ y5 ∧ y5 ≤ 2 * h0) → (2 ≤ y6 ∧ y6 ≤ 2 * h0) →
      (2 ≤ y7 ∧ y7 ≤ 2 * h0) → (2 ≤ y8 ∧ y8 ≤ 2 * h0) →
      (2 ≤ y9 ∧ y9 ≤ 2 * h0) →
      (tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 < 0.206 ∨
       y2 + y3 < y4 ∨
       tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 + 0.7573 * dihY y1 y2 y3 y4 y5 y6
         - 1.433 > 0 ∨
       deltaY y1 y2 y3 y4 y5 y6 < 0) := by
  intro y1 y2 y3 y4 y5 y6 y7 y8 y9 h1b h2b h3b h4b h5b h6b h7b h8b h9b
  set tq : ℝ := tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 with htq
  set t1 : ℝ := taum y1 y2 y3 y4 y5 y6 with ht1
  set t2 : ℝ := taum y7 y2 y3 y4 y8 y9 with ht2
  set dh : ℝ := dihY y1 y2 y3 y4 y5 y6 with hdh_def
  set dl : ℝ := deltaY y1 y2 y3 y4 y5 y6 with hdl
  have htq12 : tq = t1 + t2 := by
    show tauq y1 y2 y3 y4 y5 y6 y7 y8 y9
      = taum y1 y2 y3 y4 y5 y6 + taum y7 y2 y3 y4 y8 y9
    rfl
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  have h4h0 : (4 : ℝ) * h0 = 5.04 := by show (4 : ℝ) * 1.26 = 5.04; norm_num
  have hy1 : 0 < y1 := by linarith [h1b.1]
  by_cases ha : tq < 0.206
  · exact Or.inl ha
  by_cases hb : y2 + y3 < y4
  · exact Or.inr (Or.inl hb)
  by_cases hc : tq + 0.7573 * dh - 1.433 > 0
  · exact Or.inr (Or.inr (Or.inl hc))
  by_cases hd : dl < 0
  · exact Or.inr (Or.inr (Or.inr hd))
  push_neg at ha hb hc hd
  by_cases hdh161 : 1.621 ≤ dh
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  push_neg at hdh161
  have hkey : delta4Y y1 y2 y3 y4 y5 y6 < 0 →
      ¬(4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
        < 396.09 * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6) := by
    intro h4 hlt
    have hne : deltaY y1 y2 y3 y4 y5 y6 ≠ 0 :=
      dihY_imp_deltaY_ne hy1 (by linarith [hdh161, Real.pi_gt_three]) h4
    have hpos : 0 < deltaY y1 y2 y3 y4 y5 y6 := lt_of_le_of_ne hd (Ne.symm hne)
    have hsq : (Real.sqrt 396.09) ^ 2 = 396.09 := Real.sq_sqrt (by norm_num)
    have hlt' : 4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
        < (Real.sqrt 396.09) ^ 2
          * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6 := by
      rw [hsq]; exact hlt
    have harc : Real.pi - Real.arctan (Real.sqrt 396.09) < dh := by
      have hmi := (mi_lindihpi_gt_y (a := Real.sqrt 396.09) hy1
        (Real.sqrt_pos.mpr (by norm_num)) hpos h4).mpr ?_
      · simpa [← hdh_def] using hmi
      · simpa only [Kepler.Assembly.x1DeltaY, Kepler.Assembly.delta4SquaredY] using hlt'
    linarith [atn_sqrt_39609]
  by_cases hy436 : 3.36 ≤ y4
  · have h000 := kcFact000
    have hδ4 : delta4Y y1 y2 y3 y4 y5 y6 < 0 :=
      h000 y1 y2 y3 y4 y5 y6 h1b h2b h3b
        ⟨by linarith, by linarith [h4b.2, h4h0]⟩ h5b h6b
    have h115 := kcFact115
    rcases h115 y1 y2 y3 y4 y5 y6 h1b h2b h3b
      ⟨hy436, by linarith [h4b.2, h4h0]⟩ h5b h6b with hlt | hδ
    · exact absurd hlt (hkey hδ4)
    · exact absurd hδ (not_lt.mpr hd)
  push_neg at hy436
  by_cases hy4301 : y4 ≤ 3.01
  · have h4box : (2.52 : ℝ) ≤ y4 ∧ y4 ≤ 3.01 :=
      ⟨by linarith [h4b.1, hh0], hy4301⟩
    by_cases h23 : y2 < y3
    · have hA : t1 + 0.7573 * dh - 1.433
          > -(0.10 - 0.0011 + 0.115 * (y2 - 2) + 0.135 * (y3 - 2)) := by
        have h108 := kcFact108
        rcases h108 y1 y3 y2 y4 y6 y5 h1b h3b h2b h4box h6b h5b with h | h | h
        · have ht := (taum_sym2 y1 y3 y2 y4 y6 y5).2
          have hd23 := dihY_sym23_local y1 y2 y3 y4 y5 y6
          rw [ht, ← hd23, ← ht1, ← hdh_def] at h
          linarith
        · have hd23 : dihY y1 y3 y2 y4 y6 y5
              = dihY y1 y2 y3 y4 y5 y6 := (dihY_sym23_local y1 y2 y3 y4 y5 y6).symm
          rw [hd23, ← hdh_def] at h
          linarith
        · linarith
      have hB : t2 > 0.10 - 0.0011 + 0.115 * (y2 - 2) + 0.135 * (y3 - 2) := by
        have h109 := kcFact109
        rcases h109 y7 y3 y2 y4 y9 y8 h7b h3b h2b h4box h9b h8b with h | h
        · have ht := (taum_sym2 y7 y2 y3 y4 y8 y9).2
          rw [← ht, ← ht2] at h
          exact h
        · linarith
      exact Or.inr (Or.inr (Or.inl (by rw [htq12]; linarith)))
    · push_neg at h23
      have hA : t1 + 0.7573 * dh - 1.433
          > -(0.10 - 0.0011 + 0.115 * (y3 - 2) + 0.135 * (y2 - 2)) := by
        have h108 := kcFact108
        rcases h108 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h | h
        · rw [← ht1, ← hdh_def] at h; linarith
        · rw [← hdh_def] at h; linarith
        · linarith
      have hB : t2 > 0.10 - 0.0011 + 0.115 * (y3 - 2) + 0.135 * (y2 - 2) := by
        have h109 := kcFact109
        rcases h109 y7 y2 y3 y4 y8 y9 h7b h2b h3b h4box h8b h9b with h | h
        · rw [← ht2] at h; exact h
        · linarith
      exact Or.inr (Or.inr (Or.inl (by rw [htq12]; linarith)))
  · push_neg at hy4301
    have h4box : (3.01 : ℝ) ≤ y4 ∧ y4 ≤ 3.36 := ⟨le_of_lt hy4301, le_of_lt hy436⟩
    have hyx : Kepler.Text.yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ 2) 4 4)
        y1 y2 y3 y4 y5 y6
        = Kepler.Text.yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ 2) 4 4)
          y7 y2 y3 y4 y8 y9 := rfl
    by_cases h98 : 98 < Kepler.Text.yOfX
        (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ 2) 4 4) y1 y2 y3 y4 y5 y6
    · have h112 := kcFact112
      have ht2b : t2 > -0.07 := by
        rcases h112 y7 y2 y3 y4 y8 y9 h7b h2b h3b h4box h8b h9b with h | h
        · rw [← ht2] at h; exact h
        · rw [← hyx] at h; linarith
      have h111 := kcFact111
      have ht1b : t1 > 1.433 - 0.7573 * dh + 0.07 := by
        rcases h111 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h
        · rw [← ht1, ← hdh_def] at h; linarith
        · exact absurd h (not_lt.mpr (le_of_lt h98))
      exact Or.inr (Or.inr (Or.inl (by rw [htq12]; linarith)))
    · push_neg at h98
      have h114 := kcFact114
      have hδ4 : delta4Y y1 y2 y3 y4 y5 y6 < 0 := by
        rcases h114 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h
        · exact absurd h (not_lt.mpr h98)
        · exact h
      have h113 := kcFact113
      have hlt : 4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
          < 396.09 * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6 := by
        rcases h113 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h
        · exact h
        · exact absurd h (not_lt.mpr h98)
      exact absurd hlt (hkey hδ4)

/-! ## §4 `ineq120TauVEF` (Q3 port) without `hlpineq` -/

/-- `Quad.ineq120TauVEF` (`LpGeoQuadSupply.lean:396`, HOL `ineq120_tauVEF`,
`lp_ineqs_quads.vhl:169`) with the `LpIneqs` premise dropped: the two uses
(`y4pFan_hi` and `quad4240815464A`) are replaced by their no-`hlpineq`
versions above.  The D1 geometric identity `htauq` stays an explicit
premise (discharged unconditionally by `SplitFan.dart4_tauVEF_eq_tauq`). -/
theorem ineq120TauVEF_noHlpineq {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hmain : Kepler.Text.lp_main_estimate)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)).ncard = 4)
    (hb5 : y5Fan V (ESTD V) (v, w) ≤ 2.52) (hb6 : y6Fan (v, w) ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) (v, w) ≤ 2.52) (hb9 : y9Fan V (ESTD V) (v, w) ≤ 2.52)
    (htauq : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V (ESTD V) (v, w))
        (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w))
        (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w))) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w))
      + 0.7573 * azimDart V (ESTD V) (v, w) - 1.433 ≥ 0 := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  have hcge : (2.52 : ℝ) ≤ y4pFan V (ESTD V) (v, w) :=
    y4pFan_ge_252_of_card_gt_3 hlpfan hd (by omega)
  have hchi : y4pFan V (ESTD V) (v, w) ≤ 4.37 :=
    y4pFan_hi_noHlpineq hlpfan hd h4 hb5 hb6 hb8 hb9 hcge
  have b1 : (2 : ℝ) ≤ y1Fan (v, w) ∧ y1Fan (v, w) ≤ 2 * h0 :=
    ⟨y1_lo hfan hsub hd, y1_hi hfan hsub hd⟩
  have b2 : (2 : ℝ) ≤ y2Fan (v, w) ∧ y2Fan (v, w) ≤ 2 * h0 :=
    ⟨y2_lo hfan hsub hd, y2_hi hfan hsub hd⟩
  have b3 : (2 : ℝ) ≤ y3Fan V (ESTD V) (v, w) ∧ y3Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y3_lo hfan hsub hd, y3_hi hfan hsub hd⟩
  have b5 : (2 : ℝ) ≤ y5Fan V (ESTD V) (v, w) ∧ y5Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y5_lo hfan hpack hd, y5_hi_std2 hfan rfl hd⟩
  have b6 : (2 : ℝ) ≤ y6Fan (v, w) ∧ y6Fan (v, w) ≤ 2 * h0 :=
    ⟨y6_lo hfan hpack hd, y6_hi_std2 rfl hd⟩
  have b7 : (2 : ℝ) ≤ y7Fan V (ESTD V) (v, w) ∧ y7Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y7_lo hfan hsub hd, y7_hi hfan hsub hd⟩
  have b8 : (2 : ℝ) ≤ y8Fan V (ESTD V) (v, w) ∧ y8Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y8_lo hfan hpack hd, by linarith [hb8, hh0]⟩
  have b9 : (2 : ℝ) ≤ y9Fan V (ESTD V) (v, w) ∧ y9Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y9_lo hfan hpack hd, by linarith [hb9, hh0]⟩
  have b4 : (2 * h0 : ℝ) ≤ y4pFan V (ESTD V) (v, w) ∧ y4pFan V (ESTD V) (v, w) ≤ 4.37 :=
    ⟨by linarith [hcge, hh0], hchi⟩
  have hC1 := quad4240815464A_noHlpineq (y1Fan (v, w)) (y2Fan (v, w))
    (y3Fan V (ESTD V) (v, w)) (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w))
    (y6Fan (v, w)) (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w))
    (y9Fan V (ESTD V) (v, w)) b1 b2 b3 b4 b5 b6 b7 b8 b9
  rcases hC1 with hq | htri | hcomb | hδ
  · have hge := ineq_tau4_tauVEF_std V hlpfan hmain.1 (v, w) ⟨mem_dartsTl hd, h4⟩
    rw [htauq] at hge
    linarith
  · exfalso
    have hy2 : y2Fan (v, w) = ‖w‖ := rfl
    have hy3 : y3Fan V (ESTD V) (v, w) = ‖sigmaFan 0 V (ESTD V) v w‖ :=
      (ys_eq hfan hd).2.2.1
    have hy4 : y4pFan V (ESTD V) (v, w) = dist w (sigmaFan 0 V (ESTD V) v w) :=
      (ys_eq hfan hd).2.2.2.1
    rw [hy2, hy3, hy4] at htri
    have htri' : dist w (sigmaFan 0 V (ESTD V) v w)
        ≤ ‖w‖ + ‖sigmaFan 0 V (ESTD V) v w‖ := dist_le_norm_add_norm _ _
    linarith
  · rw [htauq, azimDart_eq_dihY_clean hfan hfs hd]
    linarith
  · exfalso
    have hpos : 0 ≤ deltaY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V (ESTD V) (v, w))
        (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w)) := by
      obtain ⟨y1e, y2e, y3e, y4pe, y5e, y6e⟩ := ys_eq hfan hd
      have h := DELTA_Y_POS_4POINTS (0 : V3) v w (sigmaFan 0 V (ESTD V) v w)
      rw [dist_zero_left, dist_zero_left, dist_zero_left] at h
      rw [show ‖v‖ = y1Fan (v, w) from y1e.symm,
          show ‖w‖ = y2Fan (v, w) from y2e.symm,
          show ‖sigmaFan 0 V (ESTD V) v w‖ = y3Fan V (ESTD V) (v, w) from y3e.symm,
          show dist w (sigmaFan 0 V (ESTD V) v w) = y4pFan V (ESTD V) (v, w) from y4pe.symm,
          show dist v (sigmaFan 0 V (ESTD V) v w) = y5Fan V (ESTD V) (v, w) from y5e.symm,
          show dist v w = y6Fan (v, w) from y6e.symm] at h
      exact h
    linarith

#print axioms kcFact122
#print axioms kcFact115
#print axioms kcFact114
#print axioms kcFact113
#print axioms kcFact112
#print axioms kcFact111
#print axioms kcFact109
#print axioms kcFact108
#print axioms kcFact000
#print axioms y4pFan_hi_noHlpineq
#print axioms quad4240815464A_noHlpineq
#print axioms ineq120TauVEF_noHlpineq

end Kepler.Text.LP.GeoCore.KcQ3NoLp
