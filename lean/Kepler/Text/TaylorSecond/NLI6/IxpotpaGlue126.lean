/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaGlue126 — lane `lp-ixpotpa-w123-w1`, W1.

Glue for the eta side of `bank_IXPOTPA` (gap report §S3.3 W1, item
"3支⟹7支 glue"):

* `bank_IXPOTPA_of_three`: the 3-branch disjunction
  `eta126 ∨ eta135 ∨ gamma23` (over the bank box) implies the 7-branch bank
  statement — the extra four polynomial disjuncts are only ever added.
* `eta126_pass_of_cell`: the eta126 disjunct on a battery leaf cell
  (transport of `IxpotpaEtaBattery126.leaf126_*` from `etaY` to the bank's
  `eta_y` spelling, threshold `1.34^2`).
* `tiling126_on_bank`: the battery cover transported to the bank box
  projections (slab edges follow from `nb17_two_hminus_bounds` /
  `w1_two_hplus`); the core side is `core126` membership.

W2/W3 consume the core side: `core126_iff` gives the cell bounds, the
pointwise eta-fail hypotheses come from `by_cases` on the eta atoms.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; additive module.
-/
import Kepler.Text.PackingAuto21
import Kepler.Nli.Banks.Rest.NliBanks17
import Kepler.Text.Wt1TowerDomain
import Kepler.Text.TaylorSecond.NLI6.IxpotpaEtaBattery126

namespace Kepler.Text

set_option maxHeartbeats 4000000

/-- **3支⟹7支**: the three-branch disjunction over the bank box implies the
seven-branch `bank_IXPOTPA` (HOL `ineq.hl:1265-1289` structure; the four
polynomial branches are simply never needed). -/
theorem bank_IXPOTPA_of_three
    (h3 : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      Real.sqrt 8 ≤ y4 → y4 ≤ 4 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨
      eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2 ∨
      yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 > 3 * 0.0057) :
    bank_IXPOTPA := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3l h3' h4l h4' h5l h5' h6l h6'
  rcases h3 y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3l h3' h4l h4' h5l h5' h6l h6' with
    h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The bank box projections sit inside the eta slab (rational supersets). -/
theorem bank_proj_slab (y1 y2 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus) :
    (2.4635:ℝ) ≤ y1 ∧ y1 ≤ 2.6508 ∧
    (2:ℝ) ≤ y2 ∧ y2 ≤ 2.46352 ∧
    (2:ℝ) ≤ y6 ∧ y6 ≤ 2.46352 := by
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508:ℝ) := Kepler.Text.w1_two_hplus
  refine ⟨?_, ?_, h2, ?_, h6, ?_⟩ <;> linarith

/-- Battery cover transported to the bank box: every bank point passes the
eta126 disjunct (in the bank's `eta_y` spelling and `1.34^2` threshold) or
lies in a battery core cell. -/
theorem tiling126_on_bank (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus) :
    eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ Core126 y1 y2 y6 := by
  have hs := bank_proj_slab y1 y2 y6 h1 h1' h2 h2' h6 h6'
  have ht := tiling126 y1 y2 y6 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2
  have e : (1.34:ℝ) ^ 2 = (4489:ℝ)/2500 := by norm_num
  rcases ht with h | h
  · refine Or.inl ?_
    rw [e]
    exact h
  · exact Or.inr h

#print axioms bank_IXPOTPA_of_three
#print axioms bank_proj_slab
#print axioms tiling126_on_bank

end Kepler.Text
