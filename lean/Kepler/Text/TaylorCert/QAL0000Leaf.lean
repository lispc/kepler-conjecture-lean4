/-
Kepler.Text.TaylorCert.QAL0000Leaf — lane `qitnpea-align-assembly-w1` (2026-12-03).

**One-leaf end-to-end** for `bank_QITNPEA1_1_2` (γ4 disjunct) on top of
`QAL0000Cert` (the leaf certificate + exact margin check):

* `L0000Align` — `sRoot.f = γ4_lin` on the statement box (the 413-node
  `sRoot_f_eq_shape` alignment + `QAL0000Bridge.Fcert_eq_target`);
* `L0000LocalBank` — `γ4/2 > 0.0057` on leaf box ∩ statement box, i.e. one
  disjunct of `bank_QITNPEA1_1_2` on the leaf's part of the cover.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QAL0000Cert

namespace Kepler.Text.QitnpeaAlign

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## 1. `sRoot.f = γ4_lin` on the statement box -/

theorem L0000Align {x : Fin 6 → ℝ} (hx : x ∈ L0000Ctx.D) (hs : stmtBox x) :
    (sRoot L0000Cert L0000Ctx (sStepOf L0000Ctx)).f x =
      gamma4Lin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [sRoot_f_eq_shape L0000Cert L0000Ctx (checkNLI6_of_checkNLI6M L0000CheckM)
    pshapes L0000Shape hpos f412 fTail hfoldPS]
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hs
  exact Fcert_eq_target x h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-! ## 2. Local bank form: `γ4 / 2 > 0.0057` on the leaf box ∩ statement box -/

theorem L0000LocalBank {x : Fin 6 → ℝ} (hx : x ∈ L0000Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 := by
  have hleaf := L0000LeafPos x hx
  rw [L0000Align hx hs] at hleaf
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hs
  have hp0 : (0 : ℝ) < (x 0) := by linarith [h1l, two_hminus_bounds.1]
  have hp1 : (0 : ℝ) < (x 1) := by linarith
  have hp2 : (0 : ℝ) < (x 2) := by linarith [h3l, two_hminus_bounds.1]
  have hp3 : (0 : ℝ) < (x 3) := by linarith [h4l, hplus_eq]
  have hp4 : (0 : ℝ) < (x 4) := by linarith
  have hp5 : (0 : ℝ) < (x 5) := by linarith
  have hle := gamma4Lin_le_gamma4 hp0 hp1 hp2 hp3 hp4 hp5
  have h57 : (((57 : ℚ) / 5000 : ℚ) : ℝ) = 0.0114 := by norm_num
  rw [h57] at hleaf
  linarith

#print axioms L0000Align
#print axioms L0000LocalBank

end Kepler.Text.QitnpeaAlign
