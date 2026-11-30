/-
Kepler.Text.TaylorSecond.NLI6.Cell6 — lane `nli-6d-step4-w1` (2026-11-29).

**Step 4b: the 6D cell bridge** — the `Fin 6` instance of the generic
`CellSound` (`nli-checkcell-generic-w1`, unchanged, dimension-free) fed by
`checkNLI6_sound`.  A cell is a finite list of boxes `β`; each box has its own
`NLICert6` and its own semantic context.  `checkCell6` is `List.all` over the
boxes, so the kernel reduces **one box at a time** (no single decision over all
boxes), exactly as the landed 3D `NliCellSound` does.

This is the `Fin 6` port of `NliCellSound.checkBoxN` /
`checkCellN_sound_exists` / `checkCellN_sound`; nothing in `CellSound` is
changed, and no 3D module is touched.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sound
import CellSound

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text

variable {β : Type}

/-- **The 6D box checker**: one `checkNLI6` decision per box. -/
noncomputable def checkBox6 (pre : NNode 6 → Bool) (certOf : β → NLICert6) (b : β) : Bool :=
  checkNLI6 pre (certOf b)

/-- **Per-box soundness**, by the unmodified `checkNLI6_sound`: a passing 6D
certificate proves its own root function positive on its own box. -/
theorem checkBox6_sound (pre : NNode 6 → Bool) (certOf : β → NLICert6)
    (ctxOf : (b : β) → NLCtx (certOf b))
    (sStepOf : (b : β) →
      List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ) → NNode 6 →
      Option (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
    (hstep : ∀ (b : β)
      (prev : List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
      (nd : NNode 6) (X : Jet 6), pre nd = true →
      evalStep (certOf b) (prev.map (·.X)) nd = some X →
      ∃ S, sStepOf b prev nd = some S ∧ S.X = X)
    (b : β) (hcheck : checkBox6 pre certOf b = true) :
    ∀ x ∈ (ctxOf b).D, 0 < (sRoot (certOf b) (ctxOf b) (sStepOf b)).f x :=
  checkNLI6_sound pre (certOf b) (ctxOf b) (sStepOf b) (hstep b) hcheck

/-- **Cell-level 6D soundness, per-box conclusion**: a passing cell gives, at
every point of `D`, a box whose cover contains the point and whose semantic
root is positive there.  This is `CellSound.checkCell_sound_exists` (unchanged)
fed by `checkBox6_sound`. -/
theorem checkCell6_sound_exists (pre : NNode 6 → Bool) (certOf : β → NLICert6)
    (ctxOf : (b : β) → NLCtx (certOf b))
    (sStepOf : (b : β) →
      List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ) → NNode 6 →
      Option (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
    (hstep : ∀ (b : β)
      (prev : List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
      (nd : NNode 6) (X : Jet 6), pre nd = true →
      evalStep (certOf b) (prev.map (·.X)) nd = some X →
      ∃ S, sStepOf b prev nd = some S ∧ S.X = X)
    {D : Set (Fin 6 → ℝ)} {bs : List β}
    (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ (ctxOf b).D)
    (hcheck : CellSound.checkCell (checkBox6 pre certOf) bs = true) :
    ∀ x ∈ D, ∃ b ∈ bs, x ∈ (ctxOf b).D ∧
      0 < (sRoot (certOf b) (ctxOf b) (sStepOf b)).f x :=
  CellSound.checkCell_sound_exists (checkBox6 pre certOf) (fun b => (ctxOf b).D)
    (fun b x => 0 < (sRoot (certOf b) (ctxOf b) (sStepOf b)).f x)
    (fun b _ hbc x hx => checkBox6_sound pre certOf ctxOf sStepOf hstep b hbc x hx)
    hcover hcheck

/-- **Cell-level 6D soundness, common function**: with the pointwise
alignment `(sRoot (certOf b) (ctxOf b) (sStepOf b)).f x = f x` on each box's
cover, a passing cell proves `0 < f x` on all of `D`. -/
theorem checkCell6_sound (pre : NNode 6 → Bool) (certOf : β → NLICert6)
    (ctxOf : (b : β) → NLCtx (certOf b))
    (sStepOf : (b : β) →
      List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ) → NNode 6 →
      Option (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
    (hstep : ∀ (b : β)
      (prev : List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
      (nd : NNode 6) (X : Jet 6), pre nd = true →
      evalStep (certOf b) (prev.map (·.X)) nd = some X →
      ∃ S, sStepOf b prev nd = some S ∧ S.X = X)
    (f : (Fin 6 → ℝ) → ℝ)
    {D : Set (Fin 6 → ℝ)} {bs : List β}
    (hf : ∀ b ∈ bs, ∀ x ∈ (ctxOf b).D,
      (sRoot (certOf b) (ctxOf b) (sStepOf b)).f x = f x)
    (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ (ctxOf b).D)
    (hcheck : CellSound.checkCell (checkBox6 pre certOf) bs = true) :
    ∀ x ∈ D, 0 < f x := by
  intro x hx
  obtain ⟨b, hb, hxb, hpos⟩ :=
    checkCell6_sound_exists pre certOf ctxOf sStepOf hstep hcover hcheck x hx
  rw [hf b hb x hxb] at hpos
  exact hpos

#print axioms checkBox6_sound
#print axioms checkCell6_sound_exists
#print axioms checkCell6_sound

end NLI6
end Kepler.Text.TaylorSecond
