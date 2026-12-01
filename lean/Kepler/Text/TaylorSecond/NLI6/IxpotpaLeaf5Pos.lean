/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaLeaf5Pos — lane `ixpotpa-collapse-pilot-w1` (2026-12-01).

**End-to-end collapse theorem on the real IXPOTPA leaf 5.**

Chain:
1. the parent 6D data certificate `cert` (51-node `deltaY` DAG) **fails**
   `checkNLI6` (`parentCheckFalse`), so no direct Taylor pas;
2. `checkCollapse cert.wq (dataRoot cert) ⟨4, lo⟩ = true` (`collapseCheck`:
   the box derivative enclosure on axis `4` is `[153.87, 597.31]`, so
   `0 ≤ dPB.lo`; the derivative is genuinely sign-definite);
3. the child certificate `childCert` is the **same DAG re-centred on the face
   `y5 = lo`** (`childCq_eq`/`childWq_eq`: `c' = lo`, `w' = 0`), and its 5D
   `checkNLI6` **passes** (`childCheck`);
4. `sRoot_f_eq_of_shapes` identifies the parent and child semantic functions
   (the DAG function is re-centring invariant), so child positivity gives
   `hface`;
5. `pos_of_collapse_check_lo` (kit `MVTCollapse`) concludes `0 < deltaY` on
   the whole parent leaf box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`
beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaLeaf5

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaPilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)

set_option autoImplicit false

/-- The child (face) box is contained in the parent box: it pins axis `4` to
`lo 4` and keeps the other coordinates. -/
theorem childBox_subset :
    ∀ y ∈ certBox cert, y 4 = (cert.lo 4).toQ → y ∈ certBox childCert := by
  intro y hy hy4 i
  have h := hy i
  show ((childCert.lo i).toQ : ℝ) ≤ y i ∧ y i ≤ ((childCert.hi i).toQ : ℝ)
  rw [show childCert.lo = Function.update leafLo 4 (leafLo 4) from childLo_eq,
    show childCert.hi = Function.update leafHi 4 (leafLo 4) from childHi_eq,
    Function.update_apply, Function.update_apply]
  by_cases hi : i = 4
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    have hy4' : y 4 = ((leafLo 4).toQ : ℝ) := by simpa [cert] using hy4
    exact ⟨by linarith [hy4'], by linarith [hy4']⟩
  · rw [if_neg hi, if_neg hi]
    simpa [cert, childCert] using h

/-- **The collapse terminal**: positivity on the re-centred face `y5 = lo`
implies positivity on the whole parent leaf box. -/
theorem leaf5_deltaY_pos :
    ∀ x ∈ certBox cert, 0 < (sRoot cert ctxC (stdStep cert ctxC)).f x := by
  obtain ⟨rootP, restP, hfoldP⟩ := fold_exists_of_length cert parentFoldLen
  obtain ⟨rootC, restC, hfoldC⟩ := fold_exists_of_length childCert childFoldLen
  obtain ⟨hX, hok⟩ := sRoot_spec_of_length preT cert ctxC (stdStep cert ctxC)
    (hstepT cert ctxC) parentPre parentFoldLen
  have hface : ∀ y ∈ certBox cert, y 4 = (cert.lo 4).toQ →
      0 < (sRoot cert ctxC (stdStep cert ctxC)).f y := by
    intro y hy hy4
    have hyc : y ∈ childCtx.D := childBox_subset y hy hy4
    have hpos := leaf_pos_T childCert childCtx childCheck y hyc
    have hfeq := sRoot_f_eq_of_shapes cert ctxC childCert childCtx rfl
      parentPre childPre hfoldP hfoldC
    rw [hfeq] at hpos
    exact hpos
  exact pos_of_collapse_check_lo (J := (sRoot cert ctxC (stdStep cert ctxC)).J)
    ctxC.hw hok ctxC.hW collapseCheck hface

#print axioms childBox_subset
#print axioms leaf5_deltaY_pos

end IxpotpaPilot
end NLI6
end Kepler.Text.TaylorSecond
