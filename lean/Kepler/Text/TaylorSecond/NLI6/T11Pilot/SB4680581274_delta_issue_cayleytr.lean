/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB4680581274_delta_issue_cayleytr — lane `t11-cayley-geom-land-w1` (2026-12-01).

Statement bridge for T11 `4680581274_delta_issue_cayleytr` (`LocalAuto1.mainEstimate_4680581274_delta_issue_cayleytr`, 10 vars): degenerate box x5=x6=x8=4, x9=x10=9.0601 (3.01^2), cert slots (x1, x2, x3, x4, x7, 4); disjunct 0 = the first disjunction of the statement.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4680581274_delta_issue_cayleytr
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB4680581274_delta_issue_cayleytr

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for the 6 cert slots `(x1, x2, x3, x4, x7, 4)`. -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(2505889 : Int), 249999⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩]

/-- The bank statement in x-space: the certificate target at the degenerate
slot vector (the first disjunction of the 10-var statement). -/
def bankP0 : (Fin 6 → ℝ) → Prop := fun x =>
  (2 : ℝ) * upsX (x 1) (x 2) (x 3) * (90601 / 10000) + cayleytr_t11 (x 2) (x 1) (x 0) (x 4) (x 3) (4 : ℝ) (4 : ℝ) (4 : ℝ) (90601 / 10000) (0 : ℝ) > (0 : ℝ)

/-- End-to-end bank bridge for the 10-var cayleytr statement. -/
theorem bank_bridge_4680581274_delta_issue_cayleytr
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP0 x) :
    mainEstimate_4680581274_delta_issue_cayleytr := by
  unfold mainEstimate_4680581274_delta_issue_cayleytr
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h7l h7h h8l h8h h9l h9h h10l h10h
  have hx5 := le_antisymm h5h h5l
  have hx6 := le_antisymm h6h h6l
  have hx8 := le_antisymm h8h h8l
  have h301sq : (3.01 : ℝ) * (3.01 : ℝ) = (90601 : ℝ) / 10000 := by norm_num
  have hx9 : x9 = (90601 : ℝ) / 10000 := by
    rw [← h301sq]; exact le_antisymm h9h h9l
  have hx10 : x10 = (90601 : ℝ) / 10000 := by
    rw [← h301sq]; exact le_antisymm h10h h10l
  have hmem : rootBox.mem ![x1, x2, x3, x4, x7, (4 : ℝ)] := by
    intro i
    fin_cases i
    · simp only [rootBox, QR.toQ]; norm_num at h1l h1h ⊢
      exact ⟨h1l, h1h⟩
    · simp only [rootBox, QR.toQ]; norm_num at h2l h2h ⊢
      exact ⟨h2l, h2h⟩
    · simp only [rootBox, QR.toQ]; norm_num at h3l h3h ⊢
      exact ⟨h3l, h3h⟩
    · simp only [rootBox, QR.toQ]; norm_num at h4l h4h ⊢
      exact ⟨h4l, h4h⟩
    · simp only [rootBox, QR.toQ]; norm_num at h7l h7h ⊢
      exact ⟨h7l, h7h⟩
    · simp only [rootBox, QR.toQ]; norm_num
  refine Or.inl ?_
  have hp := hcover ![x1, x2, x3, x4, x7, (4 : ℝ)] hmem
  unfold bankP0 at hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hx5, hx6, hx8, hx9, hx10] at hp ⊢
  linarith

#print axioms bank_bridge_4680581274_delta_issue_cayleytr

end SB4680581274_delta_issue_cayleytr
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
