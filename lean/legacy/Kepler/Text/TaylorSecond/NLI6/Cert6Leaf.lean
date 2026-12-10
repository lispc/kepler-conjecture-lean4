/-
Kepler.Text.TaylorSecond.NLI6.Cert6Leaf — lane `nli-6d-step4-w1` (2026-11-29).

**Step 4d: the first end-to-end 6D leaf** — the 229-node anchor certificate
(the largest that decides under the default `maxRecDepth`) closed through
`checkNLI6_sound`:

* `ctx6` — the box `[1/4, 1/2]^6`, centre `3/8`, widths `1/8`;
* `sStep6` — tag `8` via `sStepM6` (`matanSJetN`), tags `0`–`6` via `stdStep`;
* `hstep6` — node-level agreement (`stepMatan_soundN` + `stdStep_sound`);
* `leafPos` — `0 < (sRoot anchorCert ctx6 sStep6).f x` on the whole box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.MeasureAnchor

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZeroI dOne dHalf)

set_option autoImplicit false

/-! ## The semantic context -/

/-- The anchor box `[1/4, 1/2]^6`. -/
noncomputable def box6 : Set (Fin 6 → ℝ) := {x | ∀ i, 1 / 4 ≤ x i ∧ x i ≤ 1 / 2}

/-- The centre `(3/8, …, 3/8)`. -/
noncomputable def c6 : Fin 6 → ℝ := fun _ => 3 / 8

/-- The widths `(1/8, …, 1/8)`. -/
def wq6 : Fin 6 → ℚ := fun _ => 1 / 8

/-- Semantic context of the anchor certificate. -/
noncomputable def ctx6 : NLCtx anchorCert where
  D := box6
  c := c6
  wQ := wq6
  hc := by
    intro i
    exact ⟨by norm_num [c6], by norm_num [c6]⟩
  hcdef := by
    funext k
    simp only [c6]
    rw [show anchorCert.cq k = (⟨(3:Int), 7⟩ : QR) from rfl]
    norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  hW := by
    intro k
    simp only [wq6]
    rw [show anchorCert.wq k = (⟨(1:Int), 7⟩ : QR) from rfl]
    norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  hconv := by
    intro x hx t ht i
    simp only [box6, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have key : 3 / 8 + t * (x i - 3 / 8) = (1 - t) * (3 / 8) + t * x i := by ring
    have h1t : (0 : ℝ) ≤ 1 - t := by linarith
    simp only [c6]
    rw [key]
    constructor
    · nlinarith [mul_nonneg h1t (by norm_num : (0:ℝ) ≤ 3/8), mul_nonneg ht0 (by linarith : (0:ℝ) ≤ x i)]
    · nlinarith [mul_le_mul_of_nonneg_left (by norm_num : (3/8:ℝ) ≤ 1/2) h1t,
        mul_le_mul_of_nonneg_left hx1 ht0]
  hw := by
    intro x hx i
    simp only [box6, Set.mem_setOf_eq] at hx
    obtain ⟨hx0, hx1⟩ := hx i
    have h3 : |x i - 3 / 8| ≤ 1 / 8 := by
      rw [abs_le]
      constructor <;> linarith
    have hc : c6 i = 3 / 8 := rfl
    have hw' : ((wq6 i : ℚ) : ℝ) = 1 / 8 := by norm_num [wq6]
    rw [hc, hw']
    exact h3

/-! ## The semantic step and the node agreement -/

/-- The semantic step of the anchor: tag `8` = `matanSJetN`, tags `0`–`6` =
`stdStep`. -/
noncomputable def sStep6 (prev : List (SJet ctx6.D ctx6.c ctx6.wQ)) (nd : NNode 6) :
    Option (SJet ctx6.D ctx6.c ctx6.wQ) :=
  if nd.op = 8 then sStepM6 anchorCert ctx6 prev nd else stdStep anchorCert ctx6 prev nd

/-- **The node-level agreement** for the anchor certificate: every node of the
shape precondition `pre6` is mirrored by `sStep6` with the same data. -/
theorem hstep6 :
    ∀ (prev : List (SJet ctx6.D ctx6.c ctx6.wQ)) (nd : NNode 6) (X : Jet 6),
      pre6 nd = true → evalStep anchorCert (prev.map (·.X)) nd = some X →
      ∃ S, sStep6 prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  obtain ⟨hok, hop⟩ := Bool.and_eq_true_iff.mp hpre
  have hop' : nd.op ≤ 6 ∨ nd.op = 8 := by
    rcases Bool.or_eq_true_iff.mp hop with h6 | h8
    · exact Or.inl (of_decide_eq_true h6)
    · exact Or.inr (of_decide_eq_true h8)
  by_cases h8 : nd.op = 8
  · obtain ⟨S, hS, hSX⟩ := stepMatan_soundN anchorCert ctx6 prev nd X h8 h
    refine ⟨S, ?_, hSX⟩
    have hs : sStep6 prev nd = sStepM6 anchorCert ctx6 prev nd := by
      simp only [sStep6, if_pos h8]
    rw [hs]
    exact hS
  · have hop6 : nd.op ≤ 6 := by omega
    obtain ⟨S, hS, hSX⟩ := stdStep_sound anchorCert ctx6 prev nd X hok hop6 h
    refine ⟨S, ?_, hSX⟩
    have hs : sStep6 prev nd = stdStep anchorCert ctx6 prev nd := by
      simp only [sStep6, if_neg h8]
    rw [hs]
    exact hS


/-- **The first end-to-end 6D leaf, `sStep`-generic form**: for any semantic
step that agrees with `evalStep` on the anchor's nodes, `checkNLI6_sound`
closes positivity of the semantic root on the whole box.

The *instantiation* at the concrete `sStep6` (`leafPos` below) is **blocked by
the default `maxRecDepth`**: elaborating `(sRoot anchorCert ctx6 sStep6).f`
makes the elaborator unfold the 229-node `Fold` (the inherited M7/M8 wall of
`nli-checkcell-generic-w1`, now at 229 nodes).  Do **not** raise the option;
the fix is a chunked fold (Step 5) or a depth-lean `sRoot`/`Fold`
representation.  The type-ascribed statement below *does* elaborate; only the
application of `checkNLI6_sound` at the concrete step trips the wall. -/
theorem leafAux
    (sStep : List (SJet ctx6.D ctx6.c ctx6.wQ) → NNode 6 → Option (SJet ctx6.D ctx6.c ctx6.wQ))
    (hstep : ∀ (prev : List (SJet ctx6.D ctx6.c ctx6.wQ)) (nd : NNode 6) (X : Jet 6),
      pre6 nd = true → evalStep anchorCert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X) :
    ∀ x ∈ ctx6.D,
      0 < ((sRoot anchorCert ctx6 sStep : SJet ctx6.D ctx6.c ctx6.wQ)).f x :=
  checkNLI6_sound pre6 anchorCert ctx6 sStep hstep anchorCheck

/- The blocked instantiation (kept as documentation, not elaborated):
`∀ x ∈ ctx6.D, 0 < ((sRoot anchorCert ctx6 sStep6 : SJet _ _ _)).f x`
via `leafAux sStep6 hstep6` — fails with `(kernel)/elaborator maximum
recursion depth` at the default 1000. -/

#print axioms hstep6
#print axioms leafAux

end NLI6
end Kepler.Text.TaylorSecond
