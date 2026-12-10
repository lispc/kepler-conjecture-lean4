/-
Kepler.Text.TaylorSecond.NLI6.ChainLeaf264 — lane `6d-segmented-fold-w1` (2026-11-30).

**Step 5, soundness instance (chain): the 264-node certificate end to end.**

`ctx264` (box `[1/4,1/2]^6`, centre `3/8`, widths `1/8`), `sStep264` (tag `8` =
`matanSJetN`, tags `0`–`6` = `stdStep`), the node agreement `hstep264`, and the
`sStep`-generic soundness application through `checkNLI6Chain_sound`.

The conclusion exhibits a semantic jet `r` whose *data* is the certified root
(`lastJet h0 restHeads264`, which is kernel-equal to the emitted `h5` root) and
whose function is positive on the whole box — the chain checker does not
reconstruct the full `sRoot` fold (every link is checked against the fixed
literal base instead), so the existential form is the natural one here.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.ChainCheck264
import Kepler.Text.TaylorSecond.NLI6.MatanS

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZeroI dOne dHalf)

set_option autoImplicit false

/-- The box `[1/4, 1/2]^6`. -/
noncomputable def box264c : Set (Fin 6 → ℝ) := {x | ∀ i, 1 / 4 ≤ x i ∧ x i ≤ 1 / 2}

/-- The centre `(3/8, …, 3/8)`. -/
noncomputable def c264c : Fin 6 → ℝ := fun _ => 3 / 8

/-- The widths `(1/8, …, 1/8)`. -/
def wq264c : Fin 6 → ℚ := fun _ => 1 / 8

/-- Semantic context of `big264Cert`. -/
noncomputable def ctx264c : NLCtx big264Cert where
  D := box264c
  c := c264c
  wQ := wq264c
  hc := by
    intro i
    exact ⟨by norm_num [c264c], by norm_num [c264c]⟩
  hcdef := by
    funext k
    simp only [c264c]
    rw [show big264Cert.cq k = (⟨(3:Int), 7⟩ : QR) from rfl]
    norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  hW := by
    intro k
    simp only [wq264c]
    rw [show big264Cert.wq k = (⟨(1:Int), 7⟩ : QR) from rfl]
    norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  hconv := by
    intro x hx t ht i
    simp only [box264c, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have key : 3 / 8 + t * (x i - 3 / 8) = (1 - t) * (3 / 8) + t * x i := by ring
    have h1t : (0 : ℝ) ≤ 1 - t := by linarith
    simp only [c264c]
    rw [key]
    constructor
    · nlinarith [mul_nonneg h1t (by norm_num : (0:ℝ) ≤ 3/8), mul_nonneg ht0 (by linarith : (0:ℝ) ≤ x i)]
    · nlinarith [mul_le_mul_of_nonneg_left (by norm_num : (3/8:ℝ) ≤ 1/2) h1t,
        mul_le_mul_of_nonneg_left hx1 ht0]
  hw := by
    intro x hx i
    simp only [box264c, Set.mem_setOf_eq] at hx
    obtain ⟨hx0, hx1⟩ := hx i
    have h3 : |x i - 3 / 8| ≤ 1 / 8 := by
      rw [abs_le]
      constructor <;> linarith
    have hc : c264c i = 3 / 8 := rfl
    have hw' : ((wq264c i : ℚ) : ℝ) = 1 / 8 := by norm_num [wq264c]
    rw [hc, hw']
    exact h3

/-- The semantic step of the chain instance. -/
noncomputable def sStep264c (prev : List (SJet ctx264c.D ctx264c.c ctx264c.wQ)) (nd : NNode 6) :
    Option (SJet ctx264c.D ctx264c.c ctx264c.wQ) :=
  if nd.op = 8 then sStepM6 big264Cert ctx264c prev nd else stdStep big264Cert ctx264c prev nd

/-- The node-level agreement for `big264Cert`. -/
theorem hstep264c :
    ∀ (prev : List (SJet ctx264c.D ctx264c.c ctx264c.wQ)) (nd : NNode 6) (X : Jet 6),
      pre6 nd = true → evalStep big264Cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep264c prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  obtain ⟨hok, hop⟩ := Bool.and_eq_true_iff.mp hpre
  have hop' : nd.op ≤ 6 ∨ nd.op = 8 := by
    rcases Bool.or_eq_true_iff.mp hop with h6 | h8
    · exact Or.inl (of_decide_eq_true h6)
    · exact Or.inr (of_decide_eq_true h8)
  by_cases h8 : nd.op = 8
  · obtain ⟨S, hS, hSX⟩ := stepMatan_soundN big264Cert ctx264c prev nd X h8 h
    refine ⟨S, ?_, hSX⟩
    have hs : sStep264c prev nd = sStepM6 big264Cert ctx264c prev nd := by
      simp only [sStep264c, if_pos h8]
    rw [hs]
    exact hS
  · have hop6 : nd.op ≤ 6 := by omega
    obtain ⟨S, hS, hSX⟩ := stdStep_sound big264Cert ctx264c prev nd X hok hop6 h
    refine ⟨S, ?_, hSX⟩
    have hs : sStep264c prev nd = stdStep big264Cert ctx264c prev nd := by
      simp only [sStep264c, if_neg h8]
    rw [hs]
    exact hS

/-- The chain root equals the emitted root literal. -/
theorem chainRootEq264 : lastJet h0 restHeads264 = h13 :=
  jetEqB_eq (by decide +kernel)

/-- **The 264-node leaf, `sStep`-generic (chain form)**: given the segmented
chain data check (a single kernel Bool, whose verified part is in
`ChainCheck264` and whose `sqrt`/`inv`/sum links are the open item documented
there), the node agreement yields a certified semantic root positive on the
whole box. -/
theorem leaf264ChainAux
    (sStep : List (SJet ctx264c.D ctx264c.c ctx264c.wQ) → NNode 6 →
      Option (SJet ctx264c.D ctx264c.c ctx264c.wQ))
    (hstep : ∀ (prev : List (SJet ctx264c.D ctx264c.c ctx264c.wQ)) (nd : NNode 6) (X : Jet 6),
      pre6 nd = true → evalStep big264Cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (hchain : checkNLI6Chain pre6 big264Cert preSegs264 preOuts264 base264 firstSeg264 h0
      restSegs264 restHeads264 = true) :
    ∃ r : SJet ctx264c.D ctx264c.c ctx264c.wQ,
      r.X = h13 ∧ ∀ x ∈ ctx264c.D, 0 < r.f x := by
  obtain ⟨r, hrX, hrpos⟩ :=
    checkNLI6Chain_sound pre6 big264Cert ctx264c sStep hstep preSegs264 preOuts264 base264
      firstSeg264 h0 restSegs264 restHeads264 (by decide) (by decide) hchain
  exact ⟨r, by rw [hrX, chainRootEq264], hrpos⟩

#print axioms hstep264c
#print axioms chainRootEq264
#print axioms leaf264ChainAux

end NLI6
end Kepler.Text.TaylorSecond
