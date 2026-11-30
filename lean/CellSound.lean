/-
Generic cell-level checker soundness, lane `nli-checkcell-generic-w1`.

A *cell* is a finite list of boxes.  Each box has its own Boolean checker
(`checkBox`) and its own covered region (`cover`).  The cell checker is just
`List.all`:

* `checkCell checkBox bs := bs.all checkBox` — the kernel reduces the boxes
  **one at a time**; there is no single decision over all boxes;
* `checkCell_sound`: if every box that passes `checkBox` proves positivity of
  `f` on its own cover, and the covers jointly cover `D`, then a passing cell
  proves `∀ x ∈ D, 0 < f x`;
* `checkCell_sound_exists` is the same statement with a *per-box* conclusion
  `P b x` (needed when each box has its own root function, as in NLI);
* `checkCell_sound_glue` adds a pointwise bridge `P b x → 0 < f x` (the
  function-alignment step of the NLI instance).

Nothing here is tied to dimension 3, to ten channels, or to NLI: the ambient
type `E`, the box type `β`, the checker and the cover are all parameters.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic

namespace CellSound

universe u v

variable {β : Type u} {E : Type v}

/-- The cell checker: every box passes its own checker. -/
def checkCell (checkBox : β → Bool) (bs : List β) : Bool :=
  bs.all checkBox

/-- `checkCell` succeeds iff every box passes. -/
theorem checkCell_eq_true {checkBox : β → Bool} {bs : List β} :
    checkCell checkBox bs = true ↔ ∀ b ∈ bs, checkBox b = true :=
  List.all_eq_true

/-- **Cell soundness, per-box form.**  Each passing box proves `P` on its own
cover; the covers cover `D`; then some box proves `P` at every point of `D`.
The per-box statement `P` may mention the box (`P : β → E → Prop`), which is
what the NLI instance needs (each box has its own root function). -/
theorem checkCell_sound_exists (checkBox : β → Bool) (cover : β → Set E)
    (P : β → E → Prop) {D : Set E} {bs : List β}
    (hbox : ∀ b ∈ bs, checkBox b = true → ∀ x ∈ cover b, P b x)
    (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ cover b)
    (hcheck : checkCell checkBox bs = true) :
    ∀ x ∈ D, ∃ b ∈ bs, x ∈ cover b ∧ P b x := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := hcover x hx
  exact ⟨b, hb, hxb, hbox b hb (checkCell_eq_true.mp hcheck b hb) x hxb⟩

/-- **Cell soundness, positivity form** (the shape used by the wt0/wt1 cells):
a common function `f`, every passing box proves `0 < f x` on its cover, the
covers cover `D`, hence `0 < f x` on `D`. -/
theorem checkCell_sound (checkBox : β → Bool) (cover : β → Set E) (f : E → ℝ)
    {D : Set E} {bs : List β}
    (hbox : ∀ b ∈ bs, checkBox b = true → ∀ x ∈ cover b, 0 < f x)
    (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ cover b)
    (hcheck : checkCell checkBox bs = true) :
    ∀ x ∈ D, 0 < f x := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := hcover x hx
  exact hbox b hb (checkCell_eq_true.mp hcheck b hb) x hxb

/-- **Cell soundness with a glue step**: the per-box checker proves `P b`, and
`P b` implies positivity of the common `f` on the box's cover. -/
theorem checkCell_sound_glue (checkBox : β → Bool) (cover : β → Set E)
    (P : β → E → Prop) (f : E → ℝ) {D : Set E} {bs : List β}
    (hbox : ∀ b ∈ bs, checkBox b = true → ∀ x ∈ cover b, P b x)
    (hglue : ∀ b ∈ bs, ∀ x ∈ cover b, P b x → 0 < f x)
    (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ cover b)
    (hcheck : checkCell checkBox bs = true) :
    ∀ x ∈ D, 0 < f x := by
  intro x hx
  obtain ⟨b, hb, hxb, hPb⟩ :=
    checkCell_sound_exists checkBox cover P hbox hcover hcheck x hx
  exact hglue b hb x hxb hPb

end CellSound
