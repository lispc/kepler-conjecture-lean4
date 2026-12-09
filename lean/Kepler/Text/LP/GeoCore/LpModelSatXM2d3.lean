/-
  Kepler.Text.LP.GeoCore.LpModelSatXM2d3 — M2 batch 1: the 99 `dart3`
  conditional `ineq*` family supply lemmas (lane `hlp-modelsatx-m2-w1`,
  2026-12-10; pure addition).

  Each theorem: the registered HOL body inequality (`lpIneqStatement_NNN`,
  instantiated with the family's `y`-permutation — the sym families' exactly
  HOL `inst_sym_list` `(1,3,2,4,6,5)`) plus the `dart3` shape box implies the
  family's `modelOfReal` row at the geometric point `ctx.P`.  The head
  quantity is identified with `dihY`/`dih2Y`/`dih3Y`/`rhazim`/`rhazim2`/
  `solY`/`taum` of the `y`-vector by the `LpModelSatXd3` identities (or the
  landed `azim`/`rhazim`/`sol`/`tau` clean lemmas).

  `ineq77`/`ineq89`/`ineq90` carry the extra P-visible branch hypothesis
  `6.25 ≤ y4+y5+y6` (the HOL `_std` variants of their disjunction statements).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.GeoCore.LpModelSatXd3

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.M2D3

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX Kepler.Text.LP.GeoCore.ModelX.D3

private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

theorem mSatRX_ineq0_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq0))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlatH) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq0) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_005 := lpIneq_of_id hlpineq "3137600529" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq1_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq1))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq1) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_006 := lpIneq_of_id hlpineq "6284721194" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq2_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq2))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq2) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_007 := lpIneq_of_id hlpineq "9185711902" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq3_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq3))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq3) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_008 := lpIneq_of_id hlpineq "6725783616" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq4_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq4))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Lhh) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq4) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_009 := lpIneq_of_id hlpineq "1248932983" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.18 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.18 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq5_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq5))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Lhh) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq5) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_010 := lpIneq_of_id hlpineq "1836408787" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.18 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.18 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by rw [dihY_swap23_p19]
  rw [hal] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq6_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq6))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq6) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_011 := lpIneq_of_id hlpineq "5943578801" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq7_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq7))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq7) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_012 := lpIneq_of_id hlpineq "2763799127" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq8_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq8))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq8) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_013 := lpIneq_of_id hlpineq "4306175952" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq9_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq9))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq9) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_014 := lpIneq_of_id hlpineq "2923748598" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by rw [dihY_swap23_p19]
  rw [hal] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq10_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq10))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllWxx) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq10) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_015 := lpIneq_of_id hlpineq "6410081357" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq11_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq11))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllWxx) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq11) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_016 := lpIneq_of_id hlpineq "7316455966" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq12_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq12))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq12) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_017 := lpIneq_of_id hlpineq "3425739813" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by rw [dihY_swap23_p19]
  rw [hal] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq13_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq13))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllWxx) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq13) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_018 := lpIneq_of_id hlpineq "5756588587" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq14_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq14))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllXww) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq14) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_019 := lpIneq_of_id hlpineq "4222324842" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.25 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.25 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by rw [dihY_swap23_p19]
  rw [hal] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq15_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq15))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlatL) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq15) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_020 := lpIneq_of_id hlpineq "9641946727" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq16_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq16))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Mini) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq16) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_021 := lpIneq_of_id hlpineq "2390583444" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dihY (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by rw [dihY_swap23_p19]
  rw [hal] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq17_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq17))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq17) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_022 := lpIneq_of_id hlpineq "7291663656" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq18_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq18))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq18) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_023 := lpIneq_of_id hlpineq "6987934000" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq19_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq19))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Lw) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq19) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_024 := lpIneq_of_id hlpineq "7819193535" (by decide)
  have hb1 : (2.00 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq20_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq20))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq20) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_025 := lpIneq_of_id hlpineq "8384511215" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq21_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq21))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq21) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_026 := lpIneq_of_id hlpineq "4750199435" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq22_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq22))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartHllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq22) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_027 := lpIneq_of_id hlpineq "1894886027" (by decide)
  have hb1 : (2.36 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq23_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq23))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartHllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq23) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_028 := lpIneq_of_id hlpineq "5835568093" (by decide)
  have hb1 : (2.36 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq24_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq24))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq24) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_029 := lpIneq_of_id hlpineq "4002562507" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq25_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq25))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq25) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_030 := lpIneq_of_id hlpineq "7409690040" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq26_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq26))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3SmallHll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq26) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_035 := lpIneq_of_id hlpineq "4041673283" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq27_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq27))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3SmallHll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq27) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_036 := lpIneq_of_id hlpineq "1284543870" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq28_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq28))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq28) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_039 := lpIneq_of_id hlpineq "7743522046" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq29_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq29))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq29) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_040 := lpIneq_of_id hlpineq "5298513205" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq30_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq30))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq30) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_070 := lpIneq_of_id hlpineq "9756015945" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_rhazim3_eq_rhazim2_perm_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq31_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq31))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq31) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_072 := lpIneq_of_id hlpineq "5000076558" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hal : dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) = dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i))) (y2Fan (ctx.g (dk ctx.gdata 3 i))) (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) (y6Fan (ctx.g (dk ctx.gdata 3 i))) := rfl
  rw [hal] at h
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq32_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq32))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlatH) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq32) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_005 := lpIneq_of_id hlpineq "3137600529" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlatH] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq33_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq33))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq33) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_006 := lpIneq_of_id hlpineq "6284721194" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq34_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq34))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq34) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_007 := lpIneq_of_id hlpineq "9185711902" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq35_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq35))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq35) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_008 := lpIneq_of_id hlpineq "6725783616" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq36_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq36))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Lhh) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq36) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_009 := lpIneq_of_id hlpineq "1248932983" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.18 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.18 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq37_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq37))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Lhh) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq37) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_010 := lpIneq_of_id hlpineq "1836408787" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.18 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.18 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Lhh] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq38_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq38))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq38) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_011 := lpIneq_of_id hlpineq "5943578801" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq39_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq39))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq39) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_012 := lpIneq_of_id hlpineq "2763799127" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq40_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq40))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq40) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_013 := lpIneq_of_id hlpineq "4306175952" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq41_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq41))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq41) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_014 := lpIneq_of_id hlpineq "2923748598" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq42_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq42))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllWxx) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq42) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_015 := lpIneq_of_id hlpineq "6410081357" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim3_eq_dih3Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq43_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq43))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllWxx) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq43) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_016 := lpIneq_of_id hlpineq "7316455966" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq44_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq44))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq44) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_017 := lpIneq_of_id hlpineq "3425739813" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq45_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq45))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllWxx) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq45) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_018 := lpIneq_of_id hlpineq "5756588587" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllWxx] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq46_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq46))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3LllXww) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq46) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_019 := lpIneq_of_id hlpineq "4222324842" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.25 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.25 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3LllXww] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq47_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq47))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlatL) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq47) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_020 := lpIneq_of_id hlpineq "9641946727" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlatL] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq48_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq48))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Mini) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq48) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_021 := lpIneq_of_id hlpineq "2390583444" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq49_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq49))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq49) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_022 := lpIneq_of_id hlpineq "7291663656" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq50_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq50))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq50) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_023 := lpIneq_of_id hlpineq "6987934000" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq51_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq51))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Lw) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq51) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_024 := lpIneq_of_id hlpineq "7819193535" (by decide)
  have hb1 : (2.00 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Lw] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq52_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq52))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq52) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_025 := lpIneq_of_id hlpineq "8384511215" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq53_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq53))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq53) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_026 := lpIneq_of_id hlpineq "4750199435" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq54_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq54))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartHllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq54) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_027 := lpIneq_of_id hlpineq "1894886027" (by decide)
  have hb1 : (2.36 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq55_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq55))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartHllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq55) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_028 := lpIneq_of_id hlpineq "5835568093" (by decide)
  have hb1 : (2.36 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq56_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq56))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq56) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_029 := lpIneq_of_id hlpineq "4002562507" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq57_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq57))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq57) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_030 := lpIneq_of_id hlpineq "7409690040" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq58_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq58))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartHllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq58) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_031 := lpIneq_of_id hlpineq "9925287433" (by decide)
  have hb1 : (2.36 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartHllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq59_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq59))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartHllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq59) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_032 := lpIneq_of_id hlpineq "4841020453" (by decide)
  have hb1 : (2.36 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartHllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq60_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq60))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllN) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq60) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_033 := lpIneq_of_id hlpineq "3139693500" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllN] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq61_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq61))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartMllW) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq61) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_034 := lpIneq_of_id hlpineq "3872614111" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.36 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.25 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartMllW] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq62_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq62))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3SmallHll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq62) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_035 := lpIneq_of_id hlpineq "4041673283" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq63_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq63))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3SmallHll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq63) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_036 := lpIneq_of_id hlpineq "1284543870" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq64_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq64))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3SmallHll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq64) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_037 := lpIneq_of_id hlpineq "6619134733" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq65_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq65))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3SmallHll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq65) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_038 := lpIneq_of_id hlpineq "8657368829" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3SmallHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq66_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq66))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq66) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_039 := lpIneq_of_id hlpineq "7743522046" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq67_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq67))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq67) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_040 := lpIneq_of_id hlpineq "5298513205" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq68_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq68))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq68) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_041 := lpIneq_of_id hlpineq "3636849632" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq69_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq69))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq69) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_042 := lpIneq_of_id hlpineq "6836427086" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq70_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq70))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexStd3Hll) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq70) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_043 := lpIneq_of_id hlpineq "2151506422" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexStd3Hll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq75_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq75))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexfA) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq75) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_048 := lpIneq_of_id hlpineq "181212899 1" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexfA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexfA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexfA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexfA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.52 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexfA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexfA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq76_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq76))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexffA) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq76) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_049 := lpIneq_of_id hlpineq "181212899 0" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexffA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexffA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexffA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexffA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexffA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.52 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexffA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq77_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq77))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Big200218)
    (hsum : (6.25 : ℝ) ≤ ctx.P (.inl (.y4 (dk ctx.gdata 3 i))) + ctx.P (.inl (.y5 (dk ctx.gdata 3 i))) + ctx.P (.inl (.y6 (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq77) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_050 := lpIneq_of_id hlpineq "8611785756" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Big200218] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Big200218] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Big200218] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Big200218] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Big200218] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Big200218] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  rcases h with hb | hlt
  ·
    have hsum' : (6.25 : ℝ) ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i)) := hsum
    have hdL := ctx.dk_mem_darts hi
    have hsol := dart3_solFan_eq_solY ctx.hfan ctx.hlpfan.2.1 (ctx.g_dk_mem_dartsK hi)
    unpack_row
    unfold lpsolList
    rw [ctx.lpFanFace_faceOf_eq hdL, hsol]
    norm_num
    linarith [hb, hsum']
  ·
    have hsum' : (6.25 : ℝ) ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i)) := hsum
    linarith [hlt, hsum']

theorem mSatRX_ineq78_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq78))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlatHll)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq78) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_051 := lpIneq_of_id hlpineq "8282573160" (by decide)
  have hb1 : (2.18 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlatHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlatHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlatHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlatHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlatHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlatHll] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq79_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq79))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Mini)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq79) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_052 := lpIneq_of_id hlpineq "4491491732" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq80_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq80))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Mini) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq80) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_053 := lpIneq_of_id hlpineq "1550635295" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq81_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq81))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Mini) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq81) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_054 := lpIneq_of_id hlpineq "9229542852" (by decide)
  have hb1 : (2 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.18 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Mini] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq82_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq82))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq82) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_055 := lpIneq_of_id hlpineq "1085358243" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq83_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq83))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq83) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_056 := lpIneq_of_id hlpineq "3566713650" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq84_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq84))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq84) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_057 := lpIneq_of_id hlpineq "7718591733" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq85_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq85))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq85) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_058 := lpIneq_of_id hlpineq "7863247282" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq86_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq86))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq86) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_059 := lpIneq_of_id hlpineq "1642527039" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq88_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq88))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexSupFlat)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq88) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_061 := lpIneq_of_id hlpineq "5451229371" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (sqrt8 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (3.0 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexSupFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq89_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq89))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Big)
    (hsum : (6.25 : ℝ) ≤ ctx.P (.inl (.y4 (dk ctx.gdata 3 i))) + ctx.P (.inl (.y5 (dk ctx.gdata 3 i))) + ctx.P (.inl (.y6 (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq89) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_062 := lpIneq_of_id hlpineq "6224332984" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  rcases h with hb | hlt
  ·
    have hsum' : (6.25 : ℝ) ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i)) := hsum
    have hdL := ctx.dk_mem_darts hi
    have hsol := dart3_solFan_eq_solY ctx.hfan ctx.hlpfan.2.1 (ctx.g_dk_mem_dartsK hi)
    unpack_row
    unfold lpsolList
    rw [ctx.lpFanFace_faceOf_eq hdL, hsol]
    norm_num
    linarith [hb, hsum']
  ·
    have hsum' : (6.25 : ℝ) ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i)) := hsum
    linarith [hlt, hsum']

theorem mSatRX_ineq90_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq90))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Big)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i))))
    (hsum : (6.25 : ℝ) ≤ ctx.P (.inl (.y4 (dk ctx.gdata 3 i))) + ctx.P (.inl (.y5 (dk ctx.gdata 3 i))) + ctx.P (.inl (.y6 (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq90) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_063 := lpIneq_of_id hlpineq "7761782916" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Big] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  rcases h with hb | hlt
  ·
    have hsum' : (6.25 : ℝ) ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i)) := hsum
    have hdL := ctx.dk_mem_darts hi
    have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
    unpack_row
    unfold lptauList
    rw [ctx.lpFanFace_faceOf_eq hdL, htau']
    norm_num
    linarith [hb, hsum']
  ·
    have hsum' : (6.25 : ℝ) ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i)) := hsum
    linarith [hlt, hsum']

theorem mSatRX_ineq91_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq91))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Small) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq91) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_064 := lpIneq_of_id hlpineq "9291937879" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq92_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq92))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxDartStd3Small)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq92) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_065 := lpIneq_of_id hlpineq "9225295803" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.25 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxDartStd3Small] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq93_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq93))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexA)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq93) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_066 := lpIneq_of_id hlpineq "7931207804" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.52 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.52 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq94_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq94))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexA) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq94) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_067 := lpIneq_of_id hlpineq "2563100177" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.52 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.52 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hrh := rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at hrh
  unpack_row
  rw [hrh]
  norm_num
  linarith

theorem mSatRX_ineq95_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq95))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexA) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq95) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_068 := lpIneq_of_id hlpineq "5760733457" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.52 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.52 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq96_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq96))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexA)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq96) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_069 := lpIneq_of_id hlpineq "8082208587" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.0 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.52 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.52 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexA] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq97_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq97))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq97) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_070 := lpIneq_of_id hlpineq "9756015945" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_rhazim2_eq_rhazim2_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq98_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq98))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq98) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_071 := lpIneq_of_id hlpineq "9251360200" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hrh := rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at hrh
  unpack_row
  rw [hrh]
  norm_num
  linarith

theorem mSatRX_ineq99_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq99))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq99) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_072 := lpIneq_of_id hlpineq "5000076558" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hgeo := dart3_azim2_eq_dih2Y_at_P ctx (i := i) hi (d := ctx.g (dk ctx.gdata 3 i)) rfl
  unpack_row
  rw [hgeo]
  norm_num
  linarith

theorem mSatRX_ineq100_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq100))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq100) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_073 := lpIneq_of_id hlpineq "9922699028" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq101_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq101))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq101) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_074 := lpIneq_of_id hlpineq "3318775219" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
  unpack_row
  rw [haz]
  norm_num
  linarith

theorem mSatRX_ineq102_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq102))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq102) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_075 := lpIneq_of_id hlpineq "8248508703" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

theorem mSatRX_ineq103_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq103))
    (hbox : Dart3BoxSat ctx.gdata ctx.P i BoxApexFlat)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq103) i) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart3_box_to_fan ctx hbox
  have hst : Kepler.Assembly.lpIneqStatement_076 := lpIneq_of_id hlpineq "6988401556" (by decide)
  have hb1 : (2.0 : ℝ) ≤ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y1Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b1.1
    have hhi := b1.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb2 : (2.0 : ℝ) ≤ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y2Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b2.1
    have hhi := b2.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb3 : (2.0 : ℝ) ≤ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b3.1
    have hhi := b3.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb4 : (2.52 : ℝ) ≤ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1
    have hhi := b4.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb5 : (2.0 : ℝ) ≤ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ∧ (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b5.1
    have hhi := b5.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have hb6 : (2.0 : ℝ) ≤ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ∧ (y6Fan (ctx.g (dk ctx.gdata 3 i))) ≤ (2.52 : ℝ) := by
    have hlo := b6.1
    have hhi := b6.2
    norm_num [BoxApexFlat] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5 hb6
  have hdL := ctx.dk_mem_darts hi
  have htau' := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 (ctx.g_dk_mem_dartsK hi) htau
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL, htau']
  norm_num
  linarith

#print axioms mSatRX_ineq0_guarded
#print axioms mSatRX_ineq32_guarded
#print axioms mSatRX_ineq68_guarded
#print axioms mSatRX_ineq77_guarded
#print axioms mSatRX_ineq90_guarded
#print axioms mSatRX_ineq97_guarded

end Kepler.Text.LP.GeoCore.ModelX.M2D3