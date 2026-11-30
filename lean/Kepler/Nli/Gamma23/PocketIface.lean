/-
Kepler.Nli.Gamma23.PocketIface — the **cover interface for `txqtpvcClosed`**:
which γ23 leaf suffices, stated with the pocket's own hypotheses.

## Why this module exists

`Pocket.pocketG23` (lane `gamma23-solidangle-w1`) states the γ23 disjunct on
`Gate box ∩ {1.946 ≤ dih ≤ 2.089}` **without** the `rad2`/`eta` hypotheses —
i.e. also where the bank is already carried by the `eta` disjuncts.  Lane
`gamma23-quartic-w1` measured (`gen/p0_thin2.py`, `DELIVERY.md` §4) that this
drops the leaf's margin from ≈ `0.0217` to ≈ `0.0024`: the thinner statement
gets hard exactly where one of the two 3-cells degenerates (`D6 → 0⁺`, which is
the `eta² → ∞` side — outside the pocket).  For the cover only the **pocket**
leaf is needed, so that is the statement to target:

* `pocketLeafG23` — on `Gate box ∩ window ∩ {rad2X ≥ 2} ∩ {eta126², eta135² ≤ 1.34²}`
  the γ23 disjunct holds;
* `pocket_disjunct_of_pocketLeafG23` — this alone yields the six-way
  disjunction of the bank on `Gate box ∩ window` (the other three disjuncts
  are exactly the complement of the pocket);
* `pocketLeafG23_of_pocketG23` — the previous lane's (thinner) leaf implies it.

Nothing here is a proof of the leaf; it fixes the *interface*.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Gamma23.Pocket


namespace Kepler.Nli.Gamma23

open Kepler.Text

/-- **The pocket leaf**: the γ23 disjunct on the pocket `Gate box ∩ window ∩
{rad2X ≥ 2} ∩ {eta126² ≤ 1.34²} ∩ {eta135² ≤ 1.34²}`. -/
def pocketLeafG23 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2.4635 ≤ y1 → y1 ≤ 2.6508 →
    2 ≤ y2 → y2 ≤ 2.4 → 2 ≤ y3 → y3 ≤ 2.4 →
    2.79 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2.4 →
    2 ≤ y6 → y6 ≤ 2.4 →
    1.946 ≤ dihY y1 y2 y3 y4 y5 y6 → dihY y1 y2 y3 y4 y5 y6 ≤ 2.089 →
    2 ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 →
    etaY y1 y2 y6 ^ 2 ≤ 1.34 ^ 2 → etaY y1 y3 y5 ^ 2 ≤ 1.34 ^ 2 →
    3 * 0.0057 < yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6

/-- The previous lane's leaf (no `rad2`/`eta` hypotheses) implies the pocket
leaf. -/
theorem pocketLeafG23_of_pocketG23 (h : pocketG23) : pocketLeafG23 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hw1 hw2 _ _ _
  exact h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hw1 hw2

/-- **Cover interface**: the pocket leaf alone yields the bank's six-way
disjunction on `Gate box ∩ window` (same conclusion as
`Pocket.pocket_disjunct_of_pocketG23`). -/
theorem pocket_disjunct_of_pocketLeafG23 (h : pocketLeafG23) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2.4635 ≤ y1 → y1 ≤ 2.6508 →
      2 ≤ y2 → y2 ≤ 2.4 → 2 ≤ y3 → y3 ≤ 2.4 →
      2.79 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2.4 →
      2 ≤ y6 → y6 ≤ 2.4 →
      1.946 ≤ dihY y1 y2 y3 y4 y5 y6 → dihY y1 y2 y3 y4 y5 y6 ≤ 2.089 →
      (3 * 0.0057 < yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6
        ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 < 2
        ∨ dihY y1 y2 y3 y4 y5 y6 > 2.089
        ∨ dihY y1 y2 y3 y4 y5 y6 < 1.946
        ∨ etaY y1 y2 y6 ^ 2 > 1.34 ^ 2
        ∨ etaY y1 y3 y5 ^ 2 > 1.34 ^ 2) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hw1 hw2
  by_cases hr : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2
  · exact Or.inr (Or.inl hr)
  by_cases he1 : etaY y1 y2 y6 ^ 2 > 1.34 ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he1))))
  by_cases he2 : etaY y1 y3 y5 ^ 2 > 1.34 ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he2))))
  · have hr' : 2 ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := by linarith
    have he1' : etaY y1 y2 y6 ^ 2 ≤ 1.34 ^ 2 := by linarith
    have he2' : etaY y1 y3 y5 ^ 2 ≤ 1.34 ^ 2 := by linarith
    exact Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hw1 hw2
      hr' he1' he2')

/-! ## Axiom audit -/

#print axioms Kepler.Nli.Gamma23.pocketLeafG23_of_pocketG23
#print axioms Kepler.Nli.Gamma23.pocket_disjunct_of_pocketLeafG23

end Kepler.Nli.Gamma23
