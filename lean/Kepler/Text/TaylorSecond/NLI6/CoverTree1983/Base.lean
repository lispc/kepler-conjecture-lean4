/-
Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Base — lane `c549-cover-tree-1983-w1`
(C549 G5 pre-work, 2026-11-30).  Shared literals and the 12-argument `Box6`
literal constructor for the 1,983-leaf cover tree; the pattern is G3's
`NLI6.Pilot.mkBox` in `Cover6.lean`, lifted to the x-space root box.

`QR` stores `n / (d + 1)` (`Wt0JetKit`), so every endpoint comparison in
`coversB` is structural on `Int`/`Nat`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide` / `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6
namespace CoverTree1983

open Kepler.Text.TaylorSecond.Wt0Jet

/-- `4 = 2^2`, the lower endpoint of the C549 x-space box. -/
def q4 : QR := ⟨4, 0⟩

/-- `6469/1250 = 5.1752`, the exact midpoint of `4` and `3969/625`. -/
def qc : QR := ⟨6469, 1249⟩

/-- `3969/625 = 6.3504 = (63/25)^2`, the upper endpoint (x space). -/
def qH : QR := ⟨3969, 624⟩

/-- A box from its twelve `QR` endpoint literals (`lo` 0..5, then `hi` 0..5). -/
def mkBox (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Box6 :=
  ⟨![l0, l1, l2, l3, l4, l5], ![h0, h1, h2, h3, h4, h5]⟩

end Kepler.Text.TaylorSecond.NLI6.CoverTree1983
