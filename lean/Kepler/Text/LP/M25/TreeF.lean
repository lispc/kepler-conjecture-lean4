/-
  Kepler.Text.LP.M25.TreeF — fan-guard dual track of `TreeOKR2`
  (lane `hlp-m25-faceonly-w1`, PLAN B, `PLAN-3FAM.md` §3).

  `TreeOKR2`'s `bc : LpSplitNode → Nat → LpPointX → Prop` cannot see
  `LpGeoCtx`, so fan-level guards (`3 ≤ y4pFan …`, `sqrt8 ≤ y4pFan …`) are
  carried by this PARALLEL predicate: `fg` supplies the per-split fan guard
  and `fac : LpGeoCtx → Prop` is the accumulated fan-path condition.  The
  existing `TreeOKR2` / `treeWalkR2` / `hcert2_implies_refutation` are NOT
  modified (DEBT-3FAM D2 stays open).

  Trust: no axiom / sorry / admit / native_decide.
-/
import Kepler.Text.LP.GeoCore.LpModelSatR2

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.M25.TreeF

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.ModelR2

/-- **R2 fan-guarded tree certificate predicate**: `TreeOKR2` plus a fan-guard
supplier `fg` and a fan-path accumulator `fac`. -/
inductive TreeOKR2F (bc : LpSplitNode → Nat → LpPointX → Prop)
    (fg : LpSplitNode → Nat → LpGeoCtx → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) (ctx : LpGeoCtx) :
    GraphData → (LpPointX → Prop) → (LpGeoCtx → Prop) → LpCaseTree → Prop where
  | terminal {g acc fac term} :
      (∀ P, NonnegX P → ModelSatR2 g true P → acc P → fac ctx → False) →
      TreeOKR2F bc fg cg ctx g acc fac (.terminal term)
  | split {g acc fac n cs} :
      (∀ P, NonnegX P → ModelSatR2 g true P → acc P → fac ctx →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ fg n i ctx ∧ ModelSatR2 (cg n i g) true P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKR2F bc fg cg ctx (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatR2 (cg n i g) true P)
          (fun c => fac c ∧ fg n i c) (cs.get ⟨i, h⟩)) →
      TreeOKR2F bc fg cg ctx g acc fac (.split n cs)

/-- **Fan-guarded tree walk**: a supplied `TreeOKR2F` refutes every
nonnegative point satisfying the guarded model, the path condition and the
fan-path condition. -/
theorem treeWalkR2F (bc fg cg ctx) {g acc fac t}
    (h : TreeOKR2F bc fg cg ctx g acc fac t) :
    ∀ P, NonnegX P → ModelSatR2 g true P → acc P → fac ctx → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA hF
      obtain ⟨i, hi, hb, hf, hMc⟩ := hcover P hP hM hA hF
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩ ⟨hF, hf⟩

#print axioms treeWalkR2F

end Kepler.Text.LP.M25.TreeF
