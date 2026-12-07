/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4680581274_delta_issue_cayleytr — lane `t11-cayley-geom-land-w1` (2026-12-01).

4-leaf `PosTree6` cover tree for T11 B-farm `4680581274_delta_issue_cayleytr` (chunked-array `leafB`, pilot pattern).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB4680581274_delta_issue_cayleytr

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace CT4680581274_delta_issue_cayleytr

open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false

def mkBox (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Box6 :=
  ⟨![l0, l1, l2, l3, l4, l5], ![h0, h1, h2, h3, h4, h5]⟩

def chunk0 : Fin 4 → Box6 :=
  ![mkBox ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩,
   mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩,
   mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(6469 : Int), 1249⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩,
   mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩]

def leafB (j : Fin 4) : Box6 :=
  chunk0 ⟨j.val - 0, by omega⟩

def coverTree {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 4, ∀ x, (leafB j).mem x → P x) : PosTree6 P :=
  (.node (mkBox ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩) 0 ⟨(6469 : Int), 1249⟩
    (.leaf (leafB ⟨3, by decide⟩) (h ⟨3, by decide⟩))
    (.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(3969 : Int), 624⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩) 1 ⟨(6469 : Int), 1249⟩
      (.node (mkBox ⟨(6469 : Int), 1249⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(90601 : Int), 9999⟩ ⟨(4 : Int), 0⟩ ⟨(4 : Int), 0⟩ ⟨(3969 : Int), 624⟩ ⟨(6469 : Int), 1249⟩ ⟨(3969 : Int), 624⟩ ⟨(2505889 : Int), 249999⟩ ⟨(3969 : Int), 624⟩ ⟨(4 : Int), 0⟩) 2 ⟨(6469 : Int), 1249⟩ (.leaf (leafB ⟨2, by decide⟩) (h ⟨2, by decide⟩)) (.leaf (leafB ⟨1, by decide⟩) (h ⟨1, by decide⟩)))
      (.leaf (leafB ⟨0, by decide⟩) (h ⟨0, by decide⟩))))

theorem coverTree_covers {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 4, ∀ x, (leafB j).mem x → P x)
    (x : Fin 6 → ℝ) (hx : SB4680581274_delta_issue_cayleytr.rootBox.mem x) : P x :=
  PosTree6.covers_point (coverTree h) (by rfl) hx

#print axioms coverTree_covers

end CT4680581274_delta_issue_cayleytr
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
