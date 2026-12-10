/-
  Kepler.Text.LP.M25.Fleet.M25CheckSound — Top-level general-`E` soundness
  theorem connecting zero-Mathlib `checkM25Tree L cert = true` directly to
  UNCONDITIONAL `TreeOKGeo faceSplitStep cgU2 ⟨L⟩ (fun st => st.std = true) t`
  and `LpGraphCertifiedGeo` (pure Standard Three, zero `sorry`),
  lane `hlp-h2b-m25-close-w1`, 2026-12-10.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM3Geo
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2Disp

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core

/-! ## §1 Chunk Runners Soundness (`runM3ChunksGuarded` & `runM2Chunks`) -/

theorem runM3ChunkGuarded_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} (hcv : CacheValid st.ctx.gdata gc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (Wm : Nat) (hpos : NonnegX st.ctx.P) :
    ∀ (cnt word : Nat) (t t' : PNTree) (gp0 gn0 gp1 gn1 : Nat),
      PNTree.Wf varDepth4 t → PNTree.eval (valOf st.ctx.P) varDepth4 t ≤ (gp0 : ℝ) - (gn0 : ℝ) →
      runM3ChunkGuarded gc ps p Wm cnt word t gp0 gn0 = some (t', gp1, gn1) →
      PNTree.Wf varDepth4 t' ∧ PNTree.eval (valOf st.ctx.P) varDepth4 t' ≤ (gp1 : ℝ) - (gn1 : ℝ) := by
  intro cnt
  induction cnt with
  | zero =>
      intro word t t' gp0 gn0 gp1 gn1 hwf hle hrun
      simp only [runM3ChunkGuarded, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun; exact ⟨hwf, hle⟩
  | succ cnt ih =>
      intro word t t' gp0 gn0 gp1 gn1 hwf hle hrun
      unfold runM3ChunkGuarded at hrun; dsimp only at hrun
      cases hfam : decodeFam (Nat.mod word 128) with
      | none => rw [hfam] at hrun; cases hrun
      | some fam =>
          rw [hfam] at hrun; dsimp only at hrun
          cases hok : m3FaceIdxOk gc ps fam (Nat.mod (Nat.div word 128) 256) with
          | false => rw [hok] at hrun; simp at hrun
          | true =>
              rw [hok] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
              cases hr : m3Row gc p fam (Nat.mod (Nat.div word 128) 256) with
              | none => rw [hr] at hrun; cases hrun
              | some pr =>
                  rcases pr with ⟨terms, rhsNeg, rhsMag⟩
                  rw [hr] at hrun; dsimp only at hrun
                  obtain ⟨hlt, hsat⟩ := m3Row_sound_geo hlpineq hmain hpv hcv p hp hpos fam _ hok terms rhsNeg rhsMag hr
                  set mult := Nat.mod (Nat.div (Nat.div word 128) 256) Wm
                  have hwf1 := wf_addScaledTerms mult terms hwf
                  have hev1 := eval_addScaledTerms (valOf st.ctx.P) mult terms hwf hlt
                  have hmul := mul_le_mul_of_nonneg_left hsat (Nat.cast_nonneg mult)
                  cases rhsNeg
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                    simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hmul
                    have hle1 : PNTree.eval (valOf st.ctx.P) varDepth4 (addScaledTerms mult terms t) ≤
                        ((Nat.add gp0 (Nat.mul mult rhsMag) : Nat) : ℝ) - (gn0 : ℝ) := by
                      rw [hev1]; simp only [nat_add_eq, nat_mul_eq]; push_cast; linarith
                    exact ih _ _ t' _ _ gp1 gn1 hwf1 hle1 hrun
                  · simp only [↓reduceIte] at hrun
                    simp only [snVal, ↓reduceIte] at hmul
                    have hle1 : PNTree.eval (valOf st.ctx.P) varDepth4 (addScaledTerms mult terms t) ≤
                        (gp0 : ℝ) - ((Nat.add gn0 (Nat.mul mult rhsMag) : Nat) : ℝ) := by
                      rw [hev1]; simp only [nat_add_eq, nat_mul_eq]; push_cast; linarith
                    exact ih _ _ t' _ _ gp1 gn1 hwf1 hle1 hrun

theorem runM3ChunksGuarded_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} (hcv : CacheValid st.ctx.gdata gc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (Wm : Nat) (hpos : NonnegX st.ctx.P) :
    ∀ (chunks : List (Nat × Nat)) (t t' : PNTree) (gp0 gn0 gp1 gn1 : Nat),
      PNTree.Wf varDepth4 t → PNTree.eval (valOf st.ctx.P) varDepth4 t ≤ (gp0 : ℝ) - (gn0 : ℝ) →
      runM3ChunksGuarded gc ps p Wm chunks t gp0 gn0 = some (t', gp1, gn1) →
      PNTree.Wf varDepth4 t' ∧ PNTree.eval (valOf st.ctx.P) varDepth4 t' ≤ (gp1 : ℝ) - (gn1 : ℝ) := by
  intro chunks; induction chunks with
  | nil =>
      intro t t' gp0 gn0 gp1 gn1 hwf hle hrun
      simp only [runM3ChunksGuarded, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun; exact ⟨hwf, hle⟩
  | cons ch rest ih =>
      intro t t' gp0 gn0 gp1 gn1 hwf hle hrun
      unfold runM3ChunksGuarded at hrun
      cases hc : runM3ChunkGuarded gc ps p Wm ch.1 ch.2 t gp0 gn0 with
      | none => rw [hc] at hrun; cases hrun
      | some pr =>
          rcases pr with ⟨t1, gpm, gnm⟩; rw [hc] at hrun
          obtain ⟨hwf1, hle1⟩ := runM3ChunkGuarded_sound hlpineq hmain hpv hcv p hp Wm hpos ch.1 ch.2 t t1 gp0 gn0 gpm gnm hwf hle hc
          exact ih t1 t' gpm gnm gp1 gn1 hwf1 hle1 hrun

theorem runM2Chunk_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} {gc2 : GraphCache2} (hcv2 : Cache2Valid st.ctx.gdata gc gc2)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (Wm : Nat) (hpos : NonnegX st.ctx.P) :
    ∀ (cnt word : Nat) (t t' : PNTree) (gp0 gn0 gp1 gn1 : Nat),
      PNTree.Wf varDepth4 t → PNTree.eval (valOf st.ctx.P) varDepth4 t ≤ (gp0 : ℝ) - (gn0 : ℝ) →
      runM2Chunk gc gc2 ps p Wm cnt word t gp0 gn0 = some (t', gp1, gn1) →
      PNTree.Wf varDepth4 t' ∧ PNTree.eval (valOf st.ctx.P) varDepth4 t' ≤ (gp1 : ℝ) - (gn1 : ℝ) := by
  intro cnt
  induction cnt with
  | zero =>
      intro word t t' gp0 gn0 gp1 gn1 hwf hle hrun
      simp only [runM2Chunk, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun; exact ⟨hwf, hle⟩
  | succ cnt ih =>
      intro word t t' gp0 gn0 gp1 gn1 hwf hle hrun
      unfold runM2Chunk at hrun; dsimp only at hrun
      cases hfam : decodeM2Fam (Nat.mod word 64) with
      | none => rw [hfam] at hrun; cases hrun
      | some fam =>
          rw [hfam] at hrun; dsimp only at hrun
          cases hr : m2Row gc gc2 ps p fam (Nat.mod (Nat.div word 64) 256) with
          | none => rw [hr] at hrun; cases hrun
          | some pr =>
              rcases pr with ⟨terms, rhsNeg, rhsMag⟩
              rw [hr] at hrun; dsimp only at hrun
              obtain ⟨hlt, hsat⟩ := m2Row_sound_geo hlpineq hmain hpv hcv2 p hp hpos fam _ terms rhsNeg rhsMag hr
              set mult := Nat.mod (Nat.div (Nat.div word 64) 256) Wm
              have hwf1 := wf_addScaledTerms mult terms hwf
              have hev1 := eval_addScaledTerms (valOf st.ctx.P) mult terms hwf hlt
              have hmul := mul_le_mul_of_nonneg_left hsat (Nat.cast_nonneg mult)
              cases rhsNeg
              · simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hmul
                have hle1 : PNTree.eval (valOf st.ctx.P) varDepth4 (addScaledTerms mult terms t) ≤
                    ((Nat.add gp0 (Nat.mul mult rhsMag) : Nat) : ℝ) - (gn0 : ℝ) := by
                  rw [hev1]; simp only [nat_add_eq, nat_mul_eq]; push_cast; linarith
                exact ih _ _ t' _ _ gp1 gn1 hwf1 hle1 hrun
              · simp only [↓reduceIte] at hrun
                simp only [snVal, ↓reduceIte] at hmul
                have hle1 : PNTree.eval (valOf st.ctx.P) varDepth4 (addScaledTerms mult terms t) ≤
                    (gp0 : ℝ) - ((Nat.add gn0 (Nat.mul mult rhsMag) : Nat) : ℝ) := by
                  rw [hev1]; simp only [nat_add_eq, nat_mul_eq]; push_cast; linarith
                exact ih _ _ t' _ _ gp1 gn1 hwf1 hle1 hrun

theorem runM2Chunks_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} {gc2 : GraphCache2} (hcv2 : Cache2Valid st.ctx.gdata gc gc2)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (Wm : Nat) (hpos : NonnegX st.ctx.P) :
    ∀ (chunks : List (Nat × Nat)) (t t' : PNTree) (gp0 gn0 gp1 gn1 : Nat),
      PNTree.Wf varDepth4 t → PNTree.eval (valOf st.ctx.P) varDepth4 t ≤ (gp0 : ℝ) - (gn0 : ℝ) →
      runM2Chunks gc gc2 ps p Wm chunks t gp0 gn0 = some (t', gp1, gn1) →
      PNTree.Wf varDepth4 t' ∧ PNTree.eval (valOf st.ctx.P) varDepth4 t' ≤ (gp1 : ℝ) - (gn1 : ℝ) := by
  intro chunks; induction chunks with
  | nil =>
      intro t t' gp0 gn0 gp1 gn1 hwf hle hrun
      simp only [runM2Chunks, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun; exact ⟨hwf, hle⟩
  | cons ch rest ih =>
      intro t t' gp0 gn0 gp1 gn1 hwf hle hrun
      unfold runM2Chunks at hrun
      cases hc : runM2Chunk gc gc2 ps p Wm ch.1 ch.2 t gp0 gn0 with
      | none => rw [hc] at hrun; cases hrun
      | some pr =>
          rcases pr with ⟨t1, gpm, gnm⟩; rw [hc] at hrun
          obtain ⟨hwf1, hle1⟩ := runM2Chunk_sound hlpineq hmain hpv hcv2 p hp Wm hpos ch.1 ch.2 t t1 gp0 gn0 gpm gnm hwf hle hc
          exact ih t1 t' gpm gnm gp1 gn1 hwf1 hle1 hrun

/-! ## §2 Leaf Soundness (`checkM25GeoLeaf_sound` — Bound AND Infeasible!) -/

theorem checkM25GeoLeaf_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    (infeas : Bool) (p mw : Nat) (m3Chunks m2Chunks : List (Nat × Nat))
    (hchk : checkM25GeoLeaf ps infeas p mw m3Chunks m2Chunks = true) :
    False := by
  unfold checkM25GeoLeaf at hchk
  by_cases hpbad : (Nat.blt p 3 || Nat.blt 7 p) = true
  · rw [if_pos hpbad] at hchk; cases hchk
  · rw [if_neg hpbad] at hchk
    have hp : 3 ≤ p ∧ p ≤ 7 := by
      simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hpbad; exact hpbad
    cases hgc : buildGraphCache ps.faces with
    | none => rw [hgc] at hchk; cases hchk
    | some gc =>
        rw [hgc] at hchk; dsimp only at hchk
        by_cases hwm : Nat.beq (Nat.pow 2 mw) 0 = true
        · rw [if_pos hwm] at hchk; cases hchk
        · rw [if_neg hwm] at hchk
          cases hr3 : runM3ChunksGuarded gc ps p (Nat.pow 2 mw) m3Chunks .empty 0 0 with
          | none => rw [hr3] at hchk; cases hchk
          | some pr1 =>
              rcases pr1 with ⟨t1, gp1, gn1⟩; rw [hr3] at hchk; dsimp only at hchk
              cases hr2 : runM2Chunks gc (buildGraphCache2 ps.faces) ps p (Nat.pow 2 mw) m2Chunks t1 gp1 gn1 with
              | none => rw [hr2] at hchk; cases hchk
              | some pr2 =>
                  rcases pr2 with ⟨t2, gp2, gn2⟩; rw [hr2] at hchk; dsimp only at hchk
                  have hgdata : st.ctx.gdata = ⟨ps.faces⟩ := by
                    show ({ faces := st.ctx.L } : GraphData) = ⟨ps.faces⟩; rw [hpv.faces_eq]
                  have hcv : CacheValid st.ctx.gdata gc :=
                    hgdata.symm ▸ buildGraphCache_sound ⟨ps.faces⟩ gc hgc
                  have hcv2 : Cache2Valid st.ctx.gdata gc (buildGraphCache2 ps.faces) := by
                    have h := buildGraphCache2_sound st.ctx gc (by show buildGraphCache st.ctx.L = some gc; rwa [hpv.faces_eq])
                    change Cache2Valid st.ctx.gdata gc (buildGraphCache2 st.ctx.L) at h
                    rwa [hpv.faces_eq] at h
                  have hpos : NonnegX st.ctx.P := st.ctx.nonnegP
                  obtain ⟨hwf1, hle1⟩ := runM3ChunksGuarded_sound hlpineq hmain hpv hcv p hp (Nat.pow 2 mw) hpos
                    m3Chunks .empty t1 0 0 gp1 gn1 (PNTree.Wf.empty varDepth4) (by simp [PNTree.eval]) hr3
                  obtain ⟨hwf2, hle2⟩ := runM2Chunks_sound hlpineq hmain hpv hcv2 p hp (Nat.pow 2 mw) hpos
                    m2Chunks t1 t2 gp1 gn1 gp2 gn2 hwf1 hle1 hr2
                  cases infeas with
                  | true =>
                      simp only [↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hchk
                      obtain ⟨hnn, hglt⟩ := hchk
                      have hev2_nn : 0 ≤ PNTree.eval (valOf st.ctx.P) varDepth4 t2 :=
                        PNTree.allNonneg_sound (valOf st.ctx.P) (valOf_nonneg hpos) hwf2 hnn
                      have hgltR : (gp2 : ℝ) < (gn2 : ℝ) := by exact_mod_cast hglt
                      linarith
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hchk
                      obtain ⟨hnn, hglt⟩ := hchk
                      set D : Nat := Nat.pow 10 (Nat.mul 3 p)
                      have hDpos : (0 : ℝ) < (D : ℝ) := by
                        have : 0 < D := by unfold D; rw [nat_pow_eq]; exact Nat.pow_pos (by omega)
                        exact_mod_cast this
                      have hwf3 := wf_subLnElems D gc.elems hwf2
                      have hev3_nn : 0 ≤ PNTree.eval (valOf st.ctx.P) varDepth4 (subLnElems D gc.elems t2) :=
                        PNTree.allNonneg_sound (valOf st.ctx.P) (valOf_nonneg hpos) hwf3 hnn
                      have hev3_eq := eval_subLnElems st.ctx.P D gc.elems hwf2 (hcv.elems_eq ▸ hcv.elems_lt)
                      rw [hcv.elems_eq] at hev3_nn hev3_eq
                      have hmain' : (12 : ℝ) ≤ lsumR (st.ctx.gdata.elements.map (fun x => st.ctx.P (.inl (.ln x)))) :=
                        st.hmain_sat
                      have hgltR : (gp2 : ℝ) < (gn2 : ℝ) + 12 * (D : ℝ) := by
                        have h : (gp2 : ℝ) < ((Nat.add gn2 (Nat.mul 12 D) : Nat) : ℝ) := by exact_mod_cast hglt
                        simp only [nat_add_eq, nat_mul_eq] at h; push_cast at h; exact h
                      have hmul12 : 12 * (D : ℝ) ≤ (D : ℝ) * lsumR (st.ctx.gdata.elements.map (fun x => st.ctx.P (.inl (.ln x)))) := by
                        nlinarith
                      linarith

/-! ## §3 Full Tree Soundness (`certMatchesTree` + `treeOKGeo_of_checkM25Tree`) -/

/-- Pure structural match between an `M25TreeCert` and an `LpCaseTree` (`by decide`!). -/
def certMatchesTree : M25TreeCert → LpCaseTree → Bool
  | .leaf _ _ _ _ _, .terminal _ => true
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4, .split ⟨.quad, [a0, a1, a2, a3]⟩ [c0, c1, c2, c3, c4] =>
      (a0 == (v0 : Int)) && (a1 == (v1 : Int)) && (a2 == (v2 : Int)) && (a3 == (v3 : Int)) &&
      certMatchesTree k0 c0 && certMatchesTree k1 c1 &&
      certMatchesTree k2 c2 && certMatchesTree k3 c3 && certMatchesTree k4 c4
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10,
    .split ⟨.pent, [a0, a1, a2, a3, a4]⟩ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] =>
      (a0 == (v0 : Int)) && (a1 == (v1 : Int)) && (a2 == (v2 : Int)) &&
      (a3 == (v3 : Int)) && (a4 == (v4 : Int)) &&
      certMatchesTree k0 c0 && certMatchesTree k1 c1 && certMatchesTree k2 c2 &&
      certMatchesTree k3 c3 && certMatchesTree k4 c4 && certMatchesTree k5 c5 &&
      certMatchesTree k6 c6 && certMatchesTree k7 c7 && certMatchesTree k8 c8 &&
      certMatchesTree k9 c9 && certMatchesTree k10 c10
  | _, _ => false

theorem TreeOKGeo.weaken {step cg g t} {acc1 acc2 : LpGeoState → Prop}
    (himp : ∀ st : LpGeoState, st.ctx.gdata = g → acc1 st → acc2 st)
    (ht : TreeOKGeo step cg g acc2 t) :
    TreeOKGeo step cg g acc1 t := by
  induction ht generalizing acc1 with
  | terminal hleaf =>
      exact TreeOKGeo.terminal (fun st hgd h1 => hleaf st hgd (himp st hgd h1))
  | split hcover _ ih =>
      refine TreeOKGeo.split (fun st hgd h1 => hcover st hgd (himp st hgd h1)) ?_
      intro i hi
      refine ih i hi (fun st' _ h => ?_)
      rcases h with ⟨st, hgd, h1, hst⟩
      exact ⟨st, hgd, himp st hgd h1, hst⟩

/-- Helper: extract the 4 `y5, y6, y8, y9 ≤ 2.52` bounds at a quad dart from 4 `isOldFaceAtDart` checks. -/
private theorem quad_y5689_le252 {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {v0 v1 v2 v3 : Nat}
    (h01 : (v0, v1) ∈ listOfDarts ps.faces) (h12 : (v1, v2) ∈ listOfDarts ps.faces)
    (h23 : (v2, v3) ∈ listOfDarts ps.faces) (h30 : (v3, v0) ∈ listOfDarts ps.faces)
    (hp12 : prevEl (findFaceDarts ps.faces (v1, v2)) (v1, v2) = (v0, v1))
    (hp01 : prevEl (findFaceDarts ps.faces (v0, v1)) (v0, v1) = (v3, v0))
    (hf12 : fList ps.faces (v1, v2) = (v2, v3))
    (ho01 : isOldFaceAtDart ps (v0, v1) = true) (ho12 : isOldFaceAtDart ps (v1, v2) = true)
    (ho23 : isOldFaceAtDart ps (v2, v3) = true) (ho30 : isOldFaceAtDart ps (v3, v0) = true) :
    y5Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
    y6Fan (st.ctx.g (v1, v2)) ≤ 2.52 ∧
    y8Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
    y9Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 := by
  have he01 := hpv.oldFace_at_dart ho01
  have he12 := hpv.oldFace_at_dart ho12
  have he23 := hpv.oldFace_at_dart ho23
  have he30 := hpv.oldFace_at_dart ho30
  have h12L : (v1, v2) ∈ listOfDarts st.ctx.L := hpv.faces_eq ▸ h12
  have h01L : (v0, v1) ∈ listOfDarts st.ctx.L := hpv.faces_eq ▸ h01
  have hpr12 : st.ctx.gdata.prevDart (v1, v2) = (v0, v1) := by
    change ({ faces := st.ctx.L } : GraphData).prevDart (v1, v2) = (v0, v1)
    rw [graphData_prevDart_eq_prevEl h12L, hpv.faces_eq, hp12]
  have hpr01 : st.ctx.gdata.prevDart (v0, v1) = (v3, v0) := by
    change ({ faces := st.ctx.L } : GraphData).prevDart (v0, v1) = (v3, v0)
    rw [graphData_prevDart_eq_prevEl h01L, hpv.faces_eq, hp01]
  have hnx12 : st.ctx.gdata.nextDart (v1, v2) = (v2, v3) := by
    change ({ faces := st.ctx.L } : GraphData).nextDart (v1, v2) = (v2, v3)
    rw [graphData_nextDart_eq_fList h12L, hpv.faces_eq, hf12]
  have hinv12 : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (v1, v2)) = st.ctx.g (v0, v1) := by
    rw [← st.ctx.g_prevDart h12L, hpr12]
  have hinv01 : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (v0, v1)) = st.ctx.g (v3, v0) := by
    rw [← st.ctx.g_prevDart h01L, hpr01]
  have hf12' : fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) = st.ctx.g (v2, v3) := by
    rw [← st.ctx.g_nextDart h12L, hnx12]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold y5Fan; rw [hinv12]; exact st.stdEdge_le_252 he01
  · unfold y6Fan; exact st.stdEdge_le_252 he12
  · unfold y8Fan y5Fan; rw [hinv12, hinv01]; exact st.stdEdge_le_252 he30
  · unfold y9Fan; rw [hf12']; exact st.stdEdge_le_252 he23

private theorem checkPentCut2_unpack {L : List (List Nat)} {d1 d2 p1 p2 p3 : Nat × Nat}
    (h : checkPentCut2 L d1 d2 p1 p2 p3 = true) :
    d2 ∈ listOfDarts (u2splitFacesAt L d1) ∧
    (findFaceDarts (u2splitFacesAt L d1) d2).length = 4 ∧
    prevEl (findFaceDarts (u2splitFacesAt L d1) d2) d2 = p1 ∧
    prevEl (findFaceDarts (u2splitFacesAt L d1) p1) p1 = p2 ∧
    prevEl (findFaceDarts (u2splitFacesAt L d1) p2) p2 = p3 := by
  unfold checkPentCut2 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, pairEq_iff, inDarts_iff,
    u2splitFacesAtCore_eq, listOfDartsCore_eq, findFaceDartsCore_eq, prevElCore_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Inductive tree soundness: `checkM25TreeAux ps cert = true` + `certMatchesTree cert t = true`
⇒ `TreeOKGeo faceSplitStep cgU2 ⟨ps.faces⟩ (fun st => ∃ st0, PathStateValid st0 ps st) t`! -/
theorem treeOKGeo_of_checkM25TreeAux (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (cert : M25TreeCert) (ps : PathState) (t : LpCaseTree),
      checkM25TreeAux ps cert = true →
      certMatchesTree cert t = true →
      TreeOKGeo faceSplitStep cgU2 ⟨ps.faces⟩ (fun st => ∃ st0, PathStateValid st0 ps st) t := by
  intro cert
  induction cert with
  | leaf infeas p mw m3c m2c =>
      intro ps t hchk hmatch
      cases t with
      | split _ _ => simp [certMatchesTree] at hmatch
      | terminal term =>
          refine TreeOKGeo.terminal ?_
          intro st _ ⟨st0, hpv⟩
          exact checkM25GeoLeaf_sound hlpineq hmain hpv infeas p mw m3c m2c hchk
  | quad v0 v1 v2 v3 k0 k1 k2 k3 k4 ih0 ih1 ih2 ih3 ih4 =>
      intro ps t hchk hmatch
      cases t with
      | terminal _ => simp [certMatchesTree] at hmatch
      | split n cs =>
          rcases n with ⟨kind, sface⟩
          cases kind <;> try (simp [certMatchesTree] at hmatch)
          rcases sface with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
            try (simp [certMatchesTree] at hmatch)
          rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩⟩ <;>
            try (simp [certMatchesTree] at hmatch)
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hmatch
          simp only [checkM25TreeAux, Bool.and_eq_true] at hchk
          obtain ⟨⟨⟨⟨⟨hnode, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hchk
          -- Unpack `checkQuadNode`
          have hqn := hnode
          unfold checkQuadNode at hqn
          simp only [Bool.and_eq_true, Nat.beq_eq, pairEq_iff, inDarts_iff,
            listOfDartsCore_eq, findFaceDartsCore_eq, prevElCore_eq, fListCore_eq] at hqn
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h30⟩, h4_12⟩, h4_01⟩, hp12⟩, hp01⟩, hp30⟩, hf12⟩, hf01⟩, ho12⟩, ho01⟩, ho23⟩, ho30⟩ := hqn
          have hstep_faces : ∀ kid : Nat, kid < 5 →
              cgU2 (quadSplitNode v0 v1 v2 v3) kid ⟨ps.faces⟩ = ⟨(ps.stepQuad v0 v1 v2 v3 kid).faces⟩ := by
            intro kid hkid
            rcases kid with _ | _ | _ | _ | _ | k
            · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, PathState.stepQuad, u2splitFacesAtCore_eq]
            · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, PathState.stepQuad, u2splitFacesAtCore_eq]
            · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, PathState.stepQuad, u2splitFacesAtCore_eq]
            · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, PathState.stepQuad, u2splitFacesAtCore_eq]
            · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, PathState.stepQuad]
            · omega
          refine TreeOKGeo.splitQuad hlpineq h12 h01 h4_12 h4_01 hp12 hp01
            (fun st _ ⟨st0, hpv⟩ => quad_y5689_le252 hpv h01 h12 h23 h30 hp12 hp01 hf12 ho01 ho12 ho23 ho30)
            (fun st _ ⟨st0, hpv⟩ => quad_y5689_le252 hpv h30 h01 h12 h23 hp01 hp30 hf01 ho30 ho01 ho12 ho23)
            ?_ ?_ ?_ ?_ ?_
          · rw [hstep_faces 0 (by omega)]
            exact TreeOKGeo.weaken
              (fun st' hgd' ⟨st, _, ⟨st0, hpv⟩, hst⟩ => ⟨st0, pathStateValid_stepQuad hpv hnode 0 (by omega) (by rw [hstep_faces 0 (by omega)]; exact hgd') hst⟩)
              (ih0 (ps.stepQuad v0 v1 v2 v3 0) c0 hc0 hm0)
          · rw [hstep_faces 1 (by omega)]
            exact TreeOKGeo.weaken
              (fun st' hgd' ⟨st, _, ⟨st0, hpv⟩, hst⟩ => ⟨st0, pathStateValid_stepQuad hpv hnode 1 (by omega) (by rw [hstep_faces 1 (by omega)]; exact hgd') hst⟩)
              (ih1 (ps.stepQuad v0 v1 v2 v3 1) c1 hc1 hm1)
          · rw [hstep_faces 2 (by omega)]
            exact TreeOKGeo.weaken
              (fun st' hgd' ⟨st, _, ⟨st0, hpv⟩, hst⟩ => ⟨st0, pathStateValid_stepQuad hpv hnode 2 (by omega) (by rw [hstep_faces 2 (by omega)]; exact hgd') hst⟩)
              (ih2 (ps.stepQuad v0 v1 v2 v3 2) c2 hc2 hm2)
          · rw [hstep_faces 3 (by omega)]
            exact TreeOKGeo.weaken
              (fun st' hgd' ⟨st, _, ⟨st0, hpv⟩, hst⟩ => ⟨st0, pathStateValid_stepQuad hpv hnode 3 (by omega) (by rw [hstep_faces 3 (by omega)]; exact hgd') hst⟩)
              (ih3 (ps.stepQuad v0 v1 v2 v3 3) c3 hc3 hm3)
          · rw [hstep_faces 4 (by omega)]
            exact TreeOKGeo.weaken
              (fun st' hgd' ⟨st, _, ⟨st0, hpv⟩, hst⟩ => ⟨st0, pathStateValid_stepQuad hpv hnode 4 (by omega) (by rw [hstep_faces 4 (by omega)]; exact hgd') hst⟩)
              (ih4 (ps.stepQuad v0 v1 v2 v3 4) c4 hc4 hm4)
  | pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 =>
      intro ps t hchk hmatch
      cases t with
      | terminal _ => simp [certMatchesTree] at hmatch
      | split n cs =>
          rcases n with ⟨kind, sface⟩
          cases kind <;> try (simp [certMatchesTree] at hmatch)
          rcases sface with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
            try (simp [certMatchesTree] at hmatch)
          rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
            try (simp [certMatchesTree] at hmatch)
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩, hm6⟩, hm7⟩, hm8⟩, hm9⟩, hm10⟩ := hmatch
          simp only [checkM25TreeAux, Bool.and_eq_true] at hchk
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnode, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩, hc10⟩ := hchk
          -- Unpack `checkPentNode`
          have hpn := hnode
          unfold checkPentNode at hpn
          simp only [Bool.and_eq_true, Nat.beq_eq, pairEq_iff, inDarts_iff,
            listOfDartsCore_eq, findFaceDartsCore_eq, prevElCore_eq] at hpn
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩,
            h5_0⟩, h5_1⟩, h5_2⟩, h5_3⟩, h5_4⟩,
            hp12⟩, hp01⟩, hp40⟩, hp34⟩, hp23⟩,
            hcut0⟩, hcut1⟩, hcut2⟩, hcut3⟩, hcut4⟩,
            ho01⟩, ho12⟩, ho23⟩, ho34⟩, ho40⟩ := hpn
          obtain ⟨hd02, h4_02, hp02_a, hp02_b, hp02_c⟩ := checkPentCut2_unpack hcut0
          obtain ⟨hd13, h4_13, hp13_a, hp13_b, hp13_c⟩ := checkPentCut2_unpack hcut1
          obtain ⟨hd24, h4_24, hp24_a, hp24_b, hp24_c⟩ := checkPentCut2_unpack hcut2
          obtain ⟨hd30, h4_30, hp30_a, hp30_b, hp30_c⟩ := checkPentCut2_unpack hcut3
          obtain ⟨hd41, h4_41, hp41_a, hp41_b, hp41_c⟩ := checkPentCut2_unpack hcut4
          have hstep_faces : ∀ kid : Nat, kid < 11 →
              cgU2 (pentSplitNode v0 v1 v2 v3 v4) kid ⟨ps.faces⟩ = ⟨(ps.stepPent v0 v1 v2 v3 v4 kid).faces⟩ := by
            intro kid hkid
            rcases kid with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, PathState.stepPent, u2splitFacesAtCore_eq]
            · omega
          refine TreeOKGeo.splitPentUncond hlpineq hmain (by rfl)
            h01 h12 h23 h34 h40 h5_0 h5_1 h5_2 h5_3 h5_4 hp12 hp01 hp40 hp34 hp23
            hd02 h4_02 hp02_a hp02_b hp02_c
            hd13 h4_13 hp13_a hp13_b hp13_c
            hd24 h4_24 hp24_a hp24_b hp24_c
            hd30 h4_30 hp30_a hp30_b hp30_c
            hd41 h4_41 hp41_a hp41_b hp41_c
            (fun st _ ⟨st0, hpv⟩ => ⟨hpv.oldFace_at_dart ho01, hpv.oldFace_at_dart ho12,
              hpv.oldFace_at_dart ho23, hpv.oldFace_at_dart ho34, hpv.oldFace_at_dart ho40⟩)
            ?_
          intro kid hkid
          have hsub : ∀ (i : Nat) (hi : i < 11) (t' : LpCaseTree),
              TreeOKGeo faceSplitStep cgU2 ⟨(ps.stepPent v0 v1 v2 v3 v4 i).faces⟩
                (fun st => ∃ st0, PathStateValid st0 (ps.stepPent v0 v1 v2 v3 v4 i) st) t' →
              TreeOKGeo faceSplitStep cgU2 (cgU2 (pentSplitNode v0 v1 v2 v3 v4) i ⟨ps.faces⟩)
                (fun st' => ∃ st, st.ctx.gdata = ⟨ps.faces⟩ ∧ (∃ st0, PathStateValid st0 ps st) ∧
                  faceSplitStep (pentSplitNode v0 v1 v2 v3 v4) i st st') t' := by
            intro i hi t' hct
            rw [hstep_faces i hi]
            exact TreeOKGeo.weaken
              (fun st' hgd' ⟨st, _, ⟨st0, hpv⟩, hst⟩ =>
                ⟨st0, pathStateValid_stepPent hpv hnode i hi (by rw [hstep_faces i hi]; exact hgd') hst⟩)
              hct
          rcases kid with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
          · exact hsub 0 (by omega) c0 (ih0 _ c0 hc0 hm0)
          · exact hsub 1 (by omega) c1 (ih1 _ c1 hc1 hm1)
          · exact hsub 2 (by omega) c2 (ih2 _ c2 hc2 hm2)
          · exact hsub 3 (by omega) c3 (ih3 _ c3 hc3 hm3)
          · exact hsub 4 (by omega) c4 (ih4 _ c4 hc4 hm4)
          · exact hsub 5 (by omega) c5 (ih5 _ c5 hc5 hm5)
          · exact hsub 6 (by omega) c6 (ih6 _ c6 hc6 hm6)
          · exact hsub 7 (by omega) c7 (ih7 _ c7 hc7 hm7)
          · exact hsub 8 (by omega) c8 (ih8 _ c8 hc8 hm8)
          · exact hsub 9 (by omega) c9 (ih9 _ c9 hc9 hm9)
          · exact hsub 10 (by omega) c10 (ih10 _ c10 hc10 hm10)
          · exfalso; simp at hkid; omega

/-- **MASTER UNCONDITIONAL THEOREM (`treeOKGeo_of_checkM25Tree`)**:
Given ANY M2.5 face-only graph `L`, its zero-Mathlib verified certificate
`hchk : checkM25Tree L cert = true` (proved by `decide +kernel`), and the 1-line
structural match `hmatch : certMatchesTree cert t = true` (proved by `decide`),
produces the **UNCONDITIONAL** `TreeOKGeo faceSplitStep cgU2 ⟨L⟩ (fun st => st.std = true) t`
certificate (zero extra hypotheses, pure Standard Three)! -/
theorem treeOKGeo_of_checkM25Tree (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (L : List (List Nat)) (cert : M25TreeCert) (t : LpCaseTree)
    (hchk : checkM25Tree L cert = true)
    (hmatch : certMatchesTree cert t = true) :
    TreeOKGeo faceSplitStep cgU2 ⟨L⟩ (fun st => st.std = true) t :=
  TreeOKGeo.weaken
    (fun st hgd hstd => by
      have hL : st.ctx.L = L := congrArg GraphData.faces hgd
      exact ⟨st, hL ▸ pathStateValid_root st hstd⟩)
    (treeOKGeo_of_checkM25TreeAux hlpineq hmain cert (PathState.root L) t hchk hmatch)

end Kepler.Text.LP.M25.Fleet.Sound
