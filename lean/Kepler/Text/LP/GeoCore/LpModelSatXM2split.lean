/-
  Kepler.Text.LP.GeoCore.LpModelSatXM2split — M2 batch 2: the split-only
  `dart4`/`dart` family templates (lane `hlp-modelsatx-m2-w1`, 2026-12-10;
  pure addition).

  ## Scope (measured boundary)

  The 10 split-only M2 families (`crossdiag`, `yapex_sup_flat`, `ineq73`,
  `ineq74`, `ineq104`, `ineq118`, `perimZ`, `tauB4h`, `tau5h`, `ineq105`)
  have a `y4` slot that HOL instantiates with `y4'_fan` — the quad *other
  diagonal* — which is NOT a component of `LpVarX`.  Their true guard is a
  split-path condition (`acc`).  This module supplies the four families whose
  registered statement is a plain 6-variable box with the diagonal pinned:

  * `ineq104` (`9995621667`, shape `dart4_diag3`, `y4' = 3`, `std = true`);
  * `ineq73` (`181212899 3`, shape `apexff4`, `y4' = sqrt8`, `std = false`);
  * `ineq74` (`181212899 2`, shape `apexf4`, `y4' = sqrt8`, `std = false`);
  * `ineq105` (`9414951439`, shape `dartY`, `y4' = sqrt8`, `std = false`).

  Each theorem takes the five P-visible box bounds plus the diagonal equality
  `y4pFan = <pinned value>` as explicit hypotheses (M3's split path supplies
  the latter).  `ineq118`/`tau5h`/`tauB4h` need statements from
  `lp_main_estimate` (not in the 127-entry registry) and `perimZ`'s statement
  is a disjunction over `deltaY`; `crossdiag`/`yapex_sup_flat` are list-level
  statements.  Those six are reported as M2 debt (`NEEDS-MAIN-ESTIMATE-
  STATEMENT` / `LIST-LEVEL-STATEMENT`) — no fake supply.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.GeoCore.LpModelSatXd3

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.M2Split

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

/-- **`ineq104`** (`9995621667`, `dart4_diag3`, diagonal 3): the five
P-visible box bounds plus `y4' = 3` imply the row at `ctx.P`. -/
theorem mSatRX_ineq104_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq104))
    (hbox : Dart4BoxSat ctx.gdata ctx.P i Box4Dart4Diag3)
    (hdiag : y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) = (3 : ℝ)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq104) i) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
  have hst : Kepler.Assembly.lpIneqStatement_077 :=
    lpIneq_of_id hlpineq "9995621667" (by decide)
  have hd1 : ctx.g (dk ctx.gdata 4 i) ∈ dart1OfFan ctx.V ctx.E :=
    dartsTl_mem (ctx.g_dk_mem_dartsK hi).1
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  have hb4 : (3.0 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧
      y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (3.0 : ℝ) := by
    rw [hdiag]; norm_num
  have h1 : (2.0 : ℝ) ≤ y1Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y1Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b1.1; have hhi := b1.2
    norm_num [Box4Dart4Diag3] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h2 : (2.0 : ℝ) ≤ y2Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y2Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b2.1; have hhi := b2.2
    norm_num [Box4Dart4Diag3] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h3 : (2.0 : ℝ) ≤ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b3.1; have hhi := b3.2
    norm_num [Box4Dart4Diag3] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h5 : (2.0 : ℝ) ≤ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b4.1; have hhi := b4.2
    norm_num [Box4Dart4Diag3] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h6 : (2.0 : ℝ) ≤ y6Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y6Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b5.1; have hhi := b5.2
    norm_num [Box4Dart4Diag3] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ h1 h2 h3 hb4 h5 h6
  unpack_row
  rw [haz]
  norm_num
  linarith

/-- **`ineq73`** (`181212899 3`, `apexff4`, diagonal sqrt8). -/
theorem mSatRX_ineq73_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq73))
    (hbox : Dart4BoxSat ctx.gdata ctx.P i Box4Apexff4)
    (hdiag : y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) = sqrt8) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq73) i) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
  have hst : Kepler.Assembly.lpIneqStatement_046 :=
    lpIneq_of_id hlpineq "181212899 3" (by decide)
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  have hb4 : (sqrt8 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧
      y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (sqrt8 : ℝ) := by
    rw [hdiag]; exact ⟨le_refl _, le_refl _⟩
  have h1 : (2.0 : ℝ) ≤ y1Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y1Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b1.1; have hhi := b1.2
    norm_num [Box4Apexff4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h2 : (2.0 : ℝ) ≤ y2Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y2Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b2.1; have hhi := b2.2
    norm_num [Box4Apexff4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h3 : (2.0 : ℝ) ≤ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b3.1; have hhi := b3.2
    norm_num [Box4Apexff4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h5 : (2.52 : ℝ) ≤ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (sqrt8 : ℝ) := by
    have hlo := b4.1; have hhi := b4.2
    norm_num [Box4Apexff4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h6 : (2.0 : ℝ) ≤ y6Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y6Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b5.1; have hhi := b5.2
    norm_num [Box4Apexff4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ h1 h2 h3 hb4 h5 h6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  unpack_row
  rw [haz]
  norm_num
  linarith

/-- **`ineq74`** (`181212899 2`, `apexf4`, diagonal sqrt8). -/
theorem mSatRX_ineq74_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq74))
    (hbox : Dart4BoxSat ctx.gdata ctx.P i Box4Apexf4)
    (hdiag : y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) = sqrt8) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq74) i) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
  have hst : Kepler.Assembly.lpIneqStatement_047 :=
    lpIneq_of_id hlpineq "181212899 2" (by decide)
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
  have hb4 : (sqrt8 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧
      y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (sqrt8 : ℝ) := by
    rw [hdiag]; exact ⟨le_refl _, le_refl _⟩
  have h1 : (2.0 : ℝ) ≤ y1Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y1Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b1.1; have hhi := b1.2
    norm_num [Box4Apexf4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h2 : (2.0 : ℝ) ≤ y2Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y2Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b2.1; have hhi := b2.2
    norm_num [Box4Apexf4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h3 : (2.0 : ℝ) ≤ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b3.1; have hhi := b3.2
    norm_num [Box4Apexf4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h5 : (2.0 : ℝ) ≤ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have hlo := b4.1; have hhi := b4.2
    norm_num [Box4Apexf4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h6 : (2.52 : ℝ) ≤ y6Fan (ctx.g (dk ctx.gdata 4 i)) ∧ y6Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (sqrt8 : ℝ) := by
    have hlo := b5.1; have hhi := b5.2
    norm_num [Box4Apexf4] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ h1 h2 h3 hb4 h5 h6
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at h
  unpack_row
  rw [haz]
  norm_num
  linarith

/-- **`ineq105`** (`9414951439`, `dartY`, diagonal sqrt8, any dart class). -/
theorem mSatRX_ineq105_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.ineq105))
    (hbox : DartBoxSat ctx.gdata ctx.P i BoxDDartY)
    (hdiag : y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) = sqrt8) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.ineq105) i) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
  have hst : Kepler.Assembly.lpIneqStatement_078 :=
    lpIneq_of_id hlpineq "9414951439" (by decide)
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
  have hb4 : (sqrt8 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧
      y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ (sqrt8 : ℝ) := by
    rw [hdiag]; exact ⟨le_refl _, le_refl _⟩
  have h1 : (2.0 : ℝ) ≤ y1Fan (ctx.g (dr ctx.gdata i)) ∧ y1Fan (ctx.g (dr ctx.gdata i)) ≤ (2.52 : ℝ) := by
    have hlo := b1.1; have hhi := b1.2
    norm_num [BoxDDartY] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h2 : (2.0 : ℝ) ≤ y2Fan (ctx.g (dr ctx.gdata i)) ∧ y2Fan (ctx.g (dr ctx.gdata i)) ≤ (2.52 : ℝ) := by
    have hlo := b2.1; have hhi := b2.2
    norm_num [BoxDDartY] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h3 : (2.0 : ℝ) ≤ y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧ y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ (2.52 : ℝ) := by
    have hlo := b3.1; have hhi := b3.2
    norm_num [BoxDDartY] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h5 : (2.0 : ℝ) ≤ y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧ y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ (2.52 : ℝ) := by
    have hlo := b4.1; have hhi := b4.2
    norm_num [BoxDDartY] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h6 : (2.0 : ℝ) ≤ y6Fan (ctx.g (dr ctx.gdata i)) ∧ y6Fan (ctx.g (dr ctx.gdata i)) ≤ (2.52 : ℝ) := by
    have hlo := b5.1; have hhi := b5.2
    norm_num [BoxDDartY] at hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  have h := hst _ _ _ _ _ _ h1 h2 h3 hb4 h5 h6
  unpack_row
  rw [haz]
  norm_num
  linarith

#print axioms mSatRX_ineq104_guarded
#print axioms mSatRX_ineq73_guarded
#print axioms mSatRX_ineq74_guarded
#print axioms mSatRX_ineq105_guarded

end Kepler.Text.LP.GeoCore.ModelX.M2Split
