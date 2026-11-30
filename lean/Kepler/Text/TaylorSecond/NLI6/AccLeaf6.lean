/-
Kepler.Text.TaylorSecond.NLI6.AccLeaf6 — lane `nli6d-repr-w1` (2026-11-30).

**Step 6, Phase 3: the end-to-end 6D leaves through the accumulator-chain
checker.**  All leaves are concrete, `sRoot`-free, and closed at the DEFAULT
limits (no `set_option`):

* `leaf264acc` — the 264-node `big264Cert` leaf: a semantic jet with
  `X = root264` positive on the whole `[1/4, 1/2]^6` box (17 links);
* `leaf229acc` — the 229-node `anchorCert` leaf, same shape (16 links);
* `cell6FirstCheck` / `cell6AccFirstCheck` — the cell-level decides
  (`CellSound.checkCell` over the one-box cell; the one-shot checker and the
  acc checker respectively);
* `cell6AccFirstLeaf` — the cell-form leaf through the unchanged
  `CellSound.checkCell_sound_exists`, fed by `checkBoxAcc_sound`.

(The Step-4 leaf shape with `sRoot` in the statement — `Cert6Leaf.leafAux`
instantiated at the concrete `sStep6` — still trips the documented elaborator
wall; that wall is exactly what the `sRoot`-free existential forms here
bypass.  See PLAN.md §4.)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.AccCheck264
import Kepler.Text.TaylorSecond.NLI6.AccCheck229
import Kepler.Text.TaylorSecond.NLI6.ChainLeaf264
import Kepler.Text.TaylorSecond.NLI6.Cert6Leaf
import Kepler.Text.TaylorSecond.NLI6.Cell6

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZeroI dOne dHalf)

set_option autoImplicit false

/-- **The 264-node leaf**: a semantic jet whose data is exactly `root264` and
whose function is positive on the whole `[1/4, 1/2]^6` box. -/
theorem leaf264acc :
    ∃ r : SJet ctx264c.D ctx264c.c ctx264c.wQ,
      r.X = root264 ∧ ∀ x ∈ ctx264c.D, 0 < r.f x :=
  checkNLI6AccRoot_sound pre6 big264Cert ctx264c sStep264c hstep264c
    segs264 outs264 root264 rfl check264AccRoot

/-- **The 229-node leaf**: the same statement for the anchor certificate. -/
theorem leaf229acc :
    ∃ r : SJet ctx6.D ctx6.c ctx6.wQ,
      r.X = root229 ∧ ∀ x ∈ ctx6.D, 0 < r.f x :=
  checkNLI6AccRoot_sound pre6 anchorCert ctx6 sStep6 hstep6
    segs229 outs229 root229 rfl check229AccRoot

/-! ## The cell bridge, instantiated (one-box cells) -/

/-- The one-box cell data for the anchor. -/
noncomputable def anchorCertOf : Unit → NLICert6 := fun _ => anchorCert

/-- The one-box semantic context. -/
noncomputable def anchorCtxOf : (b : Unit) → NLCtx (anchorCertOf b) := fun _ => ctx6

/-- The one-box semantic step. -/
noncomputable def anchorSStepOf : (b : Unit) →
    List (SJet (anchorCtxOf b).D (anchorCtxOf b).c (anchorCtxOf b).wQ) → NNode 6 →
    Option (SJet (anchorCtxOf b).D (anchorCtxOf b).c (anchorCtxOf b).wQ) :=
  fun _ => sStep6

/-- The node agreement at the wrapper. -/
theorem anchorHstepOf :
    ∀ (b : Unit)
      (prev : List (SJet (anchorCtxOf b).D (anchorCtxOf b).c (anchorCtxOf b).wQ))
      (nd : NNode 6) (X : Jet 6), pre6 nd = true →
      evalStep (anchorCertOf b) (prev.map (·.X)) nd = some X →
      ∃ S, anchorSStepOf b prev nd = some S ∧ S.X = X :=
  fun _ => hstep6

/-- The one-box segmentation/outs/root of the anchor. -/
noncomputable def anchorSegsOf : Unit → List (List (NNode 6)) := fun _ => segs229

/-- The one-box outs. -/
noncomputable def anchorOutsOf : Unit → List (List (Jet 6)) := fun _ => outs229

/-- The one-box root literal. -/
noncomputable def anchorRootOf : Unit → Jet 6 := fun _ => root229

/-- **`checkCell6` (one-shot route)**: the Step-4 cell checker over the single
anchor box — one `checkNLI6` decision (the 15.81 s anchor decide, re-measured
in this lane). -/
theorem cell6FirstCheck :
    CellSound.checkCell (checkBox6 pre6 anchorCertOf) [()] = true := by
  decide +kernel

/-- **`checkCell6` (acc route)**: the cell checker over the single anchor box,
fed by the accumulator-chain checker — one decide over the 16 links. -/
theorem cell6AccFirstCheck :
    CellSound.checkCell (checkBoxAcc pre6 anchorCertOf anchorSegsOf anchorOutsOf
      anchorRootOf) [()] = true := by
  decide +kernel

/-- **The first end-to-end 6D leaf (cell form, wall-free)**: for every point
of the anchor box there is a certified semantic root (data `root229`) whose
function is positive on the box, through the unchanged
`CellSound.checkCell_sound_exists`. -/
theorem cell6AccFirstLeaf :
    ∀ x ∈ box6, ∃ r : SJet ctx6.D ctx6.c ctx6.wQ,
      r.X = root229 ∧ ∀ y ∈ ctx6.D, 0 < r.f y := by
  intro x hx
  have h := checkCellAcc_sound_exists pre6 anchorCertOf anchorCtxOf anchorSStepOf
    anchorHstepOf anchorSegsOf anchorOutsOf anchorRootOf (fun _ => rfl)
    (fun _ hx' => ⟨(), by simp, hx'⟩) cell6AccFirstCheck x hx
  obtain ⟨b, _, _, r, hrX, hrpos⟩ := h
  cases b
  exact ⟨r, hrX, hrpos⟩

#print axioms leaf264acc
#print axioms leaf229acc
#print axioms cell6FirstCheck
#print axioms cell6AccFirstCheck
#print axioms cell6AccFirstLeaf

end NLI6
end Kepler.Text.TaylorSecond
