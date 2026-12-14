/-
  OdxlstcBridge — the parameter-version bridge from the LA31 `ODXLSTC` lane to
-/

import Kepler.Text.LocalAuto31

set_option linter.unusedVariables false

namespace Kepler.Text

open Kepler.Geom Set Classical

/-- Copy of `LocalAuto34.ZLZTHIC_prop_p34` (conjunction-shaped window).
Kept in the bridge so the bridge does not import `LocalAuto34`. -/
def ZLZTHIC_prop_p34_bridge : Prop :=
  ∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (f : V3 → ℝ → V3),
    ConvexLocalFan V E FF →
    Generic V E →
    Deformation f V a b →
    (∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
      interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      ConvexLocalFan ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)
        ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
      Generic ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)

/-- Copy of `LocalAuto34.MHAEYJN_prop_p34` (conjunction-shaped window).
Kept in the bridge so the bridge does not import `LocalAuto34`. -/
def MHAEYJN_prop_p34_bridge : Prop :=
  ∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (f : V3 → ℝ → V3) (v w u : V3),
    ConvexLocalFan V E FF →
    Lunar v w V E →
    Deformation f V a b →
    interiorAngle1 0 FF v < Real.pi →
    u ∈ V → u ≠ v → u ≠ w →
    (∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u') →
    (∀ t ∈ Icc a b, f u t ∈ affineSpan ℝ ({0, v, w, u} : Set V3)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
      ConvexLocalFan ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)
        ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
      Lunar v w ((fun v => f v t) '' V)
        ((fun e => (fun v => f v t) '' e) '' E)

/-- Converse bridge. -/
theorem w13_zlzthic_p31_of_p34 (h : ZLZTHIC_prop_p34_bridge) :
    ZLZTHIC_concl_p31 := by
  intro a b V E FF f hcf hg hd hang
  obtain ⟨e, he, hee⟩ := h a b V E FF f hcf hg hd hang
  exact ⟨e, he, fun t ht1 ht2 => hee t ⟨ht1, ht2⟩⟩

/-- Converse bridge. -/
theorem w13_mhaeyjn_p31_of_p34 (h : MHAEYJN_prop_p34_bridge) :
    MHAEYJN_concl_p31 := by
  intro a b V E FF f v w u hcf hl hd hang hu hv hw hpin haff
  obtain ⟨e, he, hee⟩ := h a b V E FF f v w u hcf hl hd hang hu hv hw hpin haff
  exact ⟨e, he, fun t ht1 ht2 => hee t ⟨ht1, ht2⟩⟩

/-- The LA31 parametric conclusion re-typed into LA34's registry props:
this is the exact shape the LA34 `IMJXPHR_p34` lane consumes. -/
theorem w13_ODXLSTCv2_parametric_from_p31
    (h : ZLZTHIC_concl_p31 → MHAEYJN_concl_p31 → ODXLSTCv2_concl_p31)
    (hz : ZLZTHIC_prop_p34_bridge) (hm : MHAEYJN_prop_p34_bridge) :
    ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
      isScsV39 s → w ∈ MMsV39 s → s.k = k → 3 < k →
      (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → ‖w l‖ ≠ 2 →
      (∀ i : ℕ, ¬(i % k = l % k) → s.a l i < dist (w l) (w i)) →
      (∀ i, ¬ s.J l i) →
      (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
        E = (Set.range fun i : ℕ => {w i, w (i + 1)}) → ¬ Lunar v (w l) V E) →
      False := by
  intro s k w l hs hmw hk hk3 hdiag1 hnorm hlt hJ hlunar
  exact h (w13_zlzthic_p31_of_p34 hz) (w13_mhaeyjn_p31_of_p34 hm)
    s k l w hs hmw hk hk3 hdiag1 hnorm hlt hJ hlunar

end Kepler.Text
