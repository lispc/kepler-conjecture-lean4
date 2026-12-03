/-
Kepler.Text.TaylorCert.QitnpeaTermBank — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**The packed terminal's local bank form**, generic over the leaf: a passing
`pCheckTerm` proves `γ4/2 > 0.0057` on the leaf box ∩ statement box, for the
shared aligned root `f412 = γ4_lin` (`QAL0000Bridge.Fcert_eq_target`) and the
one-sided kink bridge `γ4_lin ≤ γ4` (`QitnpeaAlignKit.gamma4Lin_le_gamma4`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaTermSound
import Kepler.Text.TaylorCert.QAL0000Bridge

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- **The packed terminal's local bank form**: `γ4 / 2 > 0.0057` on the leaf
box ∩ statement box. -/
theorem pCheckTerm_bank {cert : NLICert 6} {ctx : NLCtx cert} {wp : Fin 6 → PInt}
    {pshapes : List PShape6}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hnpos : 0 < cert.nodes.length)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (hfoldF : FoldPS fStepPS pshapes [] = some (f412 :: fTail))
    (hcheck : pCheckTerm wp cert (((57 : ℚ) / 5000)) = true)
    {x : Fin 6 → ℝ} (hx : x ∈ ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 := by
  have hleaf := pCheckTerm_sound hW hw hvocab hnpos hshape hpos hfoldF hcheck x hx
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hs
  have heq : f412 x = gamma4Lin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
    Fcert_eq_target x h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rw [heq] at hleaf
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


end QitnpeaTerm
end Kepler.Text.TaylorCert
