/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4821120729 — lane `t11-fastwin-fleet-w1` (2026-12-01).

1-leaf `PosTree6` cover tree for T11 B-farm `4821120729` (chunked-array `leafB`, pilot pattern).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB4821120729

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace CT4821120729

open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false

def mkBox (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Box6 :=
  ⟨![l0, l1, l2, l3, l4, l5], ![h0, h1, h2, h3, h4, h5]⟩

def chunk0 : Fin 1 → Box6 :=
  ![mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(613089 : Int), 39999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩]

def leafB (j : Fin 1) : Box6 :=
  chunk0 ⟨j.val - 0, by omega⟩

def coverTree {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 1, ∀ x, (leafB j).mem x → P x) : PosTree6 P :=
  (.leaf (leafB ⟨0, by decide⟩) (h ⟨0, by decide⟩))

theorem coverTree_covers {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 1, ∀ x, (leafB j).mem x → P x)
    (x : Fin 6 → ℝ) (hx : SB4821120729.rootBox.mem x) : P x :=
  PosTree6.covers_point (coverTree h) (by rfl) hx

#print axioms coverTree_covers

end CT4821120729
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
