/-
  Kepler.Text.LP.M25.Fleet.M25CheckSoundM2Disp — Top-level `m2Row_sound_geo`
  dispatcher for ALL 50 `M2Fam` families, lane `hlp-h2b-m25-close-w1`, 2026-12-10.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2Geo
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2d3
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2AlignA
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2AlignB

set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Assembly (LpIneqs)
open Kepler.Text (lp_main_estimate)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core
open Kepler.Text.LP.M25.Fleet.M2D3Gen

private theorem faceOf_dk_lt (g : GraphData) (k i : Nat) (hi : i < (g.dartsK k).length) :
    g.faceOf (dk g k i) < g.faces.length := by
  have hd_m := dk_mem_darts g k i hi
  have ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd_m
  have hex : ∃ ps ∈ g.pairLists, (fun f => f.contains (dk g k i)) ps = true :=
    ⟨ps', hps', List.elem_eq_true_of_mem hdm⟩
  have hs0 : (g.pairLists.findIdx? (fun f => f.contains (dk g k i))).isSome = true := by
    rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr hex
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs0
  unfold GraphData.faceOf; rw [hj, Option.getD_some]
  simpa [GraphData.pairLists] using (List.findIdx?_eq_some_iff_getElem.mp hj).1

theorem m2Row_sound_geo (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} {gc2 : GraphCache2} (hcv2 : Cache2Valid st.ctx.gdata gc gc2)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (hpos : NonnegX st.ctx.P)
    (f : M2Fam) (i : Nat)
    (terms : List SNTerm) (rhsNeg : Bool) (rhsMag : Nat)
    (hrow : m2Row gc gc2 ps p f i = some (terms, rhsNeg, rhsMag)) :
    (∀ t ∈ terms, t.1 < 32768) ∧ rowEvalSN (valOf st.ctx.P) terms ≤ snVal rhsNeg rhsMag := by
  have hcv := hcv2.hcv
  cases f with
  | ineq3 =>
    refine m2Row_align_ineq3 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq3_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq12 =>
    refine m2Row_align_ineq12 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq12_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq17 =>
    refine m2Row_align_ineq17 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq17_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq20 =>
    refine m2Row_align_ineq20 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq20_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq21 =>
    refine m2Row_align_ineq21 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq21_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq30 =>
    refine m2Row_align_ineq30 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq30_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq31 =>
    refine m2Row_align_ineq31 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq31_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq35 =>
    refine m2Row_align_ineq35 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq35_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq44 =>
    refine m2Row_align_ineq44 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq44_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq49 =>
    refine m2Row_align_ineq49 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq49_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq52 =>
    refine m2Row_align_ineq52 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq52_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq53 =>
    refine m2Row_align_ineq53 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq53_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq97 =>
    refine m2Row_align_ineq97 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq97_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq98 =>
    refine m2Row_align_ineq98 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq98_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq99 =>
    refine m2Row_align_ineq99 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq99_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq100 =>
    refine m2Row_align_ineq100 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq100_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq101 =>
    refine m2Row_align_ineq101 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq101_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq102 =>
    refine m2Row_align_ineq102 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq102_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq103 =>
    refine m2Row_align_ineq103 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq103_gen st.ctx hlpineq him (dart3BoxSat_apexFlat hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq6 =>
    refine m2Row_align_ineq6 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq6_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq7 =>
    refine m2Row_align_ineq7 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq7_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq38 =>
    refine m2Row_align_ineq38 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq38_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq39 =>
    refine m2Row_align_ineq39 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq39_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq82 =>
    refine m2Row_align_ineq82 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq82_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq83 =>
    refine m2Row_align_ineq83 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq83_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq84 =>
    refine m2Row_align_ineq84 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq84_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
  | ineq85 =>
    refine m2Row_align_ineq85 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq85_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq86 =>
    refine m2Row_align_ineq86 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq86_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq88 =>
    refine m2Row_align_ineq88 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq88_gen st.ctx hlpineq him (dart3BoxSat_apexSupFlat hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq93 =>
    refine m2Row_align_ineq93 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq93_gen st.ctx hlpineq him (dart3BoxSat_apexA hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq94 =>
    refine m2Row_align_ineq94 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq94_gen st.ctx hlpineq him (dart3BoxSat_apexA hpv him hc.1.1 hc.1.2 hc.2)
  | ineq95 =>
    refine m2Row_align_ineq95 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq95_gen st.ctx hlpineq him (dart3BoxSat_apexA hpv him hc.1.1 hc.1.2 hc.2)
  | ineq96 =>
    refine m2Row_align_ineq96 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq96_gen st.ctx hlpineq him (dart3BoxSat_apexA hpv him hc.1.1 hc.1.2 hc.2)
      (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)
  | ineq75 =>
    refine m2Row_align_ineq75 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq75_gen st.ctx hlpineq him (dart3BoxSat_apexfA hpv him hc.1.1 hc.1.2 hc.2)
  | ineq76 =>
    refine m2Row_align_ineq76 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1, hdi.2.2.2.2.1] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)
    exact mSatRX_ineq76_gen st.ctx hlpineq him (dart3BoxSat_apexffA hpv him hc.1.1 hc.1.2 hc.2)
  | yy11 =>
    refine m2Row_align_yy11 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.or_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1] at hc
    exact mSatRX_yy11_gen hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc
  | yy12 =>
    refine m2Row_align_yy12 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    rw [Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1] at hc
    exact mSatRX_yy12_gen hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc
  | yy13 =>
    refine m2Row_align_yy13 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    rw [Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.2.1] at hc
    exact mSatRX_yy13_gen hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc
  | yy14 =>
    refine m2Row_align_yy14 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    rw [Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi; rw [hsp.1] at hc
    exact mSatRX_yy14_gen hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc
  | yy15 =>
    refine m2Row_align_yy15 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    rw [Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1] at hc
    exact mSatRX_yy15_gen hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc
  | ineq104 =>
    refine m2Row_align_ineq104 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk4_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 4 i) (dk_mem_darts _ 4 i (hcv.nDarts4_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.2.1] at hc
    exact mSatRX_ineq104_gen hlpineq hpv (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)) hc.1.1 hc.1.2 hc.2
  | ineq73 =>
    refine m2Row_align_ineq73 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk4_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 4 i) (dk_mem_darts _ 4 i (hcv.nDarts4_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.2.1] at hc
    exact mSatRX_ineq73_gen hlpineq hpv (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)) hc.1.1 hc.1.2 hc.2
  | ineq74 =>
    refine m2Row_align_ineq74 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk4_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 4 i) (dk_mem_darts _ 4 i (hcv.nDarts4_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.2.1] at hc
    exact mSatRX_ineq74_gen hlpineq hpv (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)) hc.1.1 hc.1.2 hc.2
  | ineq105 =>
    refine m2Row_align_ineq105 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dart_spec i hi
    rw [hsp.1, hsp.2.2.2.2.1] at hc
    exact mSatRX_ineq105_gen hlpineq hpv (List.mem_range.mpr (hcv.nDarts_eq ▸ hi)) hc.1.1 hc.1.2 hc.2
  | ineq118 =>
    refine m2Row_align_ineq118 st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    have hsp := hcv.dk4_spec i hi
    have hfeq := hcv2.faceTree_spec _ (hcv.nFaces_eq.symm ▸ faceOf_dk_lt st.ctx.gdata 4 i (hcv.nDarts4_eq ▸ hi))
    rw [hsp.2.1, hfeq] at hc
    exact mSatRX_ineq118_gen hmain hpv (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)) hc
  | perimZ =>
    refine m2Row_align_perimZ st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    have hsp := hcv.dk4_spec i hi
    have hfeq := hcv2.faceTree_spec _ (hcv.nFaces_eq.symm ▸ faceOf_dk_lt st.ctx.gdata 4 i (hcv.nDarts4_eq ▸ hi))
    rw [hsp.2.1, hfeq] at hc
    exact mSatRX_perimZ_gen hpv (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)) hc
  | tau5h =>
    refine m2Row_align_tau5h st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    have hsp := hcv.dk5_spec i hi
    have hfeq := hcv2.faceTree_spec _ (hcv.nFaces_eq.symm ▸ faceOf_dk_lt st.ctx.gdata 5 i (hcv.nDarts5_eq ▸ hi))
    rw [hsp.2.1, hfeq] at hc
    exact mSatRX_tau5h_gen hmain hpv (List.mem_range.mpr (hcv.nDarts5_eq ▸ hi)) hc
  | tauB4h =>
    refine m2Row_align_tauB4h st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    have hsp := hcv.dk4_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 4 i) (dk_mem_darts _ 4 i (hcv.nDarts4_eq ▸ hi))
    have hfeq := hcv2.faceTree_spec _ (hcv.nFaces_eq.symm ▸ faceOf_dk_lt st.ctx.gdata 4 i (hcv.nDarts4_eq ▸ hi))
    have hdi_eq : gc2.dartByPair.getD 10 (pairKey (gc.dk4Tree.getD 7 i ((0, 0), 0)).1) defaultDartInfo =
        { d := dk st.ctx.gdata 4 i, fi := st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i),
          flen := (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i)) []).length,
          nextD := st.ctx.gdata.nextDart (dk st.ctx.gdata 4 i),
          prevD := st.ctx.gdata.prevDart (dk st.ctx.gdata 4 i) } := by
      rw [hsp.1]
      cases hcur : gc2.dartByPair.getD 10 (pairKey (dk st.ctx.gdata 4 i)) defaultDartInfo
      rw [hcur] at hdi; obtain ⟨h1, h2, h3, h4, h5, _⟩ := hdi; subst h1 h2 h3 h4 h5; rfl
    rw [hdi_eq, hsp.1, hsp.2.1, hfeq] at hc
    exact mSatRX_tauB4h_gen hmain hpv (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)) hc
  | crossdiag =>
    refine m2Row_align_crossdiag st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    have hsp := hcv.dk3_spec i hi; rw [hsp.1] at hc
    exact mSatRX_crossdiag_gen hlpineq hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc
  | yapex_sup_flat =>
    refine m2Row_align_yapex_sup_flat st.ctx.gdata gc gc2 ps hcv2 p hp st.ctx.P hpos i terms rhsNeg rhsMag hrow (fun hi hc => ?_)
    have hsp := hcv.dk3_spec i hi
    have hdi := hcv2.dartByPair_spec (dk st.ctx.gdata 3 i) (dk_mem_darts _ 3 i (hcv.nDarts3_eq ▸ hi))
    rw [hsp.1, hdi.2.2.2.1] at hc
    exact mSatRX_yapex_gen hlpineq hpv (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)) hc

end Kepler.Text.LP.M25.Fleet.Sound
