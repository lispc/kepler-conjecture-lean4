/-
Kepler.Text.OxRibcyxu.OxRibcyxuAlign — lane `ox-wave0-align-w1` (2026-12-03).

**Leaf-level alignment** of the 413-node Ox value DAG (`tag-11` wide `atan`) to
`gamma4fgcy … lmfun` on the RIBCYXU leaf `L0`:

* `ribPshapes` — the landed QITNPEA `pshapes` template with the 14 `tag 10`
  `atan` entries widened to `tag 11` (`widenAtan`); `fStepPS` is invariant
  (`fStepPS_widen`) and the fold still computes `f412 :: fTail` (`ribFold`);
* `ribAlign` — `sRoot.f = gamma4Lin` on the leaf box (the box-free
  `Fcert_eq_target_rib` from `OxRibcyxuBridge`, with `Δ > 0` supplied by the
  `Δ ≥ 50` region of `OxAtanBridge.deltaX_ge_50_of_ybox`);
* `ribLeafGamma4Pos` — `0 < gamma4fgcy … lmfun` on the leaf box
  (`checkNLI6M` margin `1/10`, then the `lmfunLin ≤ lmfun` kink bridge).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.OxRibcyxuData
import Kepler.Text.TaylorCert.OxRibcyxuBridge

namespace Kepler.Text.OxRibcyxu

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.QitnpeaAlign

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## 1. Tag-10 → tag-11 pshapes widening -/

/-- Replace the `tag 10` `atan` op by the `tag 11` wide `atan` (same `pa`/`pb`). -/
def widenAtan (ps : PShape6) : PShape6 :=
  if ps.src.op = 10 then ⟨⟨11, ps.src.a, ps.src.b, ps.src.p0⟩, ps.pa, ps.pb⟩ else ps

/-- `fStepPS` is invariant under the widening (`10` and `11` are both `arctan`). -/
theorem fStepPS_widen (prev : List ((Fin 6 → ℝ) → ℝ)) (ps : PShape6) :
    fStepPS prev (widenAtan ps) = fStepPS prev ps := by
  obtain ⟨⟨op, a, b, p0⟩, pa, pb⟩ := ps
  unfold widenAtan
  split
  · rename_i h
    have h' : op = 10 := h
    subst h'
    rfl
  · rfl

/-- The whole fold is invariant under the widening. -/
theorem FoldPS_widen (l : List PShape6) (acc : List ((Fin 6 → ℝ) → ℝ)) :
    FoldPS fStepPS (l.map widenAtan) acc = FoldPS fStepPS l acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons ps rest ih =>
    simp only [List.map_cons, FoldPS]
    rw [fStepPS_widen]
    cases h : fStepPS acc ps with
    | none => rfl
    | some x =>
      simp only [h]
      exact ih (x :: acc)

/-- The widened shape template for the Ox tag-11 certificate. -/
def ribPshapes : List PShape6 := pshapes.map widenAtan

/-- The node shapes of the emitted certificate are exactly `ribPshapes`. -/
theorem ribShape : ribCert.nodes.map nodeShape = ribPshapes.map PShape6.src := by
  decide +kernel

/-- Positional consistency of the widened template. -/
theorem ribPosB : posOkSB 0 ribPshapes = true := by
  decide +kernel

theorem ribPos : posOkS 0 ribPshapes := posOkS_of_posOkSB 0 ribPshapes ribPosB

/-- The widened template folds to the same `f412 :: fTail` (one `rfl`-level
fold via the landed `hfoldPS`). -/
theorem ribFold : FoldPS fStepPS ribPshapes [] = some (f412 :: fTail) := by
  unfold ribPshapes
  rw [FoldPS_widen, hfoldPS]

/-- **Boundary control**: the leaf box lies in the `Δ ≥ 50` region. -/
theorem ribDelta50 {x : Fin 6 → ℝ} (hx : x ∈ ribCtx.D) :
    (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
  apply Kepler.Text.OxAtanBridge.deltaX_ge_50_of_ybox
  · have := (hx 0).1; rw [ribLo_0] at this; linarith
  · have := (hx 0).2; rw [ribHi_all 0] at this; linarith
  · have := (hx 1).1; rw [ribLo_1] at this; linarith
  · have := (hx 1).2; rw [ribHi_all 1] at this; linarith
  · have := (hx 2).1; rw [ribLo_2] at this; linarith
  · have := (hx 2).2; rw [ribHi_all 2] at this; linarith
  · have := (hx 3).1; rw [ribLo_3] at this; linarith
  · have := (hx 3).2; rw [ribHi_all 3] at this; linarith
  · have := (hx 4).1; rw [ribLo_4] at this; linarith
  · have := (hx 4).2; rw [ribHi_all 4] at this; linarith
  · have := (hx 5).1; rw [ribLo_5] at this; linarith
  · have := (hx 5).2; rw [ribHi_all 5] at this; linarith

/-! ## 3. `sRoot.f = gamma4Lin` on the leaf box -/

theorem ribAlign {x : Fin 6 → ℝ} (hx : x ∈ ribCtx.D) :
    (sRoot ribCert ribCtx (sStepOf ribCtx)).f x =
      gamma4Lin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [sRoot_f_eq_shape ribCert ribCtx ribCheck ribPshapes ribShape ribPos f412 fTail ribFold]
  have hx0 : (0 : ℝ) < x 0 := by
    have := (hx 0).1; rw [ribLo_0] at this; linarith
  have hx1 : (0 : ℝ) < x 1 := by
    have := (hx 1).1; rw [ribLo_1] at this; linarith
  have hx2 : (0 : ℝ) < x 2 := by
    have := (hx 2).1; rw [ribLo_2] at this; linarith
  have hx3 : (0 : ℝ) < x 3 := by
    have := (hx 3).1; rw [ribLo_3] at this; linarith
  have hx4 : (0 : ℝ) < x 4 := by
    have := (hx 4).1; rw [ribLo_4] at this; linarith
  have hx5 : (0 : ℝ) < x 5 := by
    have := (hx 5).1; rw [ribLo_5] at this; linarith
  have hΔ : (0 : ℝ) < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    have h50 := ribDelta50 hx
    linarith
  exact Fcert_eq_target_rib x hx0 hx1 hx2 hx3 hx4 hx5 hΔ

/-! ## 4. The leaf's `gamma4fgcy` positivity (the bank's first disjunct) -/

theorem ribLeafGamma4Pos {x : Fin 6 → ℝ} (hx : x ∈ ribCtx.D) :
    0 < gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  have hleaf := ribLeafPos x hx
  rw [ribAlign hx] at hleaf
  have hx0 : (0 : ℝ) < x 0 := by
    have := (hx 0).1; rw [ribLo_0] at this; linarith
  have hx1 : (0 : ℝ) < x 1 := by
    have := (hx 1).1; rw [ribLo_1] at this; linarith
  have hx2 : (0 : ℝ) < x 2 := by
    have := (hx 2).1; rw [ribLo_2] at this; linarith
  have hx3 : (0 : ℝ) < x 3 := by
    have := (hx 3).1; rw [ribLo_3] at this; linarith
  have hx4 : (0 : ℝ) < x 4 := by
    have := (hx 4).1; rw [ribLo_4] at this; linarith
  have hx5 : (0 : ℝ) < x 5 := by
    have := (hx 5).1; rw [ribLo_5] at this; linarith
  have hle := gamma4Lin_le_gamma4 hx0 hx1 hx2 hx3 hx4 hx5
  linarith


end Kepler.Text.OxRibcyxu
