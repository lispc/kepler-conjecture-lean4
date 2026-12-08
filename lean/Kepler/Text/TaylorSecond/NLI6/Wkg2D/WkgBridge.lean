/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBridge — lane `tsk-wkguesb-2d-close-w3`
(2026-12-09).

Final assembly closing `Kepler.Text.bank_TSKAJXYWKGUESBsym` (`TSKAJXY-WKGUESB sym`):
* `globalTree6D` — stitches the 7 6D derivative-Q shards (`WkgDerivShard00..06`,
  285 certified leaves + 1 τ2-pruned tile) into a single `PosTreeS 6 WkgGoal6`;
* `globalTree2D` — stitches the 2 2D base-face shards (`WkgBase2DShard00..01`,
  45 certified leaves + 8 diagonal-pruned tiles) into a single `PosTreeS 2 WkgGoal2`;
* `bank_TSKAJXYWKGUESBsym_proved : bank_TSKAJXYWKGUESBsym` — combines `globalTree6D`,
  `WkgMono.wkg_reduce_to_face2d`, `WkgFace2DId.fDAG2F_eq_gamma4`, and `globalTree2D`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgMono
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgFace2DId
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard00
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard01
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard02
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard03
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard04
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard05
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard06
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DShard00
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DShard01
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Global 6D derivative-Q tree (7 shards stitched) -/

private abbrev qLoL : QR := ⟨(6627 : Int), 2499⟩
private abbrev qMidL : QR := ⟨(3424517 : Int), 1249999⟩
private abbrev qHiL : QR := ⟨(1767767 : Int), 624999⟩
private abbrev qLoS : QR := ⟨(2 : Int), 0⟩
private abbrev qMidS : QR := ⟨(27897 : Int), 12499⟩
private abbrev qHiS : QR := ⟨(15397 : Int), 6249⟩

def rootBox6D : BoxS 6 :=
  ⟨![qLoL, qLoS, qLoS, qLoL, qLoS, qLoS], ![qHiL, qHiS, qHiS, qHiL, qHiS, qHiS]⟩

def globalTree6D : PosTreeS 6 WkgGoal6 :=
  PosTreeS.node rootBox6D ![false, false, false, false, false, false] 0 qMidL
    (PosTreeS.node
      ⟨![qLoL, qLoS, qLoS, qLoL, qLoS, qLoS], ![qMidL, qHiS, qHiS, qHiL, qHiS, qHiS]⟩
      ![true, false, false, false, false, false] 3 qMidL
      (PosTreeS.node
        ⟨![qLoL, qLoS, qLoS, qLoL, qLoS, qLoS], ![qMidL, qHiS, qHiS, qMidL, qHiS, qHiS]⟩
        ![true, false, false, true, false, false] 1 qMidS
        (PosTreeS.leaf WkgDerivShard00.shardBox WkgDerivShard00.shardShi WkgDerivShard00.shard_pos)
        (PosTreeS.leaf WkgDerivShard01.shardBox WkgDerivShard01.shardShi WkgDerivShard01.shard_pos))
      (PosTreeS.leaf WkgDerivShard02.shardBox WkgDerivShard02.shardShi WkgDerivShard02.shard_pos))
    (PosTreeS.node
      ⟨![qMidL, qLoS, qLoS, qLoL, qLoS, qLoS], ![qHiL, qHiS, qHiS, qHiL, qHiS, qHiS]⟩
      ![false, false, false, false, false, false] 3 qMidL
      (PosTreeS.node
        ⟨![qMidL, qLoS, qLoS, qLoL, qLoS, qLoS], ![qHiL, qHiS, qHiS, qMidL, qHiS, qHiS]⟩
        ![false, false, false, true, false, false] 1 qMidS
        (PosTreeS.leaf WkgDerivShard03.shardBox WkgDerivShard03.shardShi WkgDerivShard03.shard_pos)
        (PosTreeS.leaf WkgDerivShard04.shardBox WkgDerivShard04.shardShi WkgDerivShard04.shard_pos))
      (PosTreeS.node
        ⟨![qMidL, qLoS, qLoS, qMidL, qLoS, qLoS], ![qHiL, qHiS, qHiS, qHiL, qHiS, qHiS]⟩
        ![false, false, false, false, false, false] 1 qMidS
        (PosTreeS.leaf WkgDerivShard05.shardBox WkgDerivShard05.shardShi WkgDerivShard05.shard_pos)
        (PosTreeS.leaf WkgDerivShard06.shardBox WkgDerivShard06.shardShi WkgDerivShard06.shard_pos)))

theorem globalTree6D_covers : globalTree6D.coversB = true := by decide +kernel

theorem wkg_global6d_pos (a1 a2 a3 a4 a5 a6 : ℝ)
    (h1l : 2 * hplus ≤ a1) (h1h : a1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ a2) (h2h : a2 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ a3) (h3h : a3 ≤ 2 * hminus)
    (h4l : 2 * hplus ≤ a4) (_h4h : a4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ a5) (h5h : a5 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ a6) (h6h : a6 ≤ 2 * hminus)
    (h14 : a4 ≤ a1) :
    0 < QexprF ![a1, a2, a3, a4, a5, a6] := by
  have h1l' : ((qLoL.toQ : ℚ) : ℝ) ≤ a1 := by
    rw [wkg_two_hplus_eq] at h1l
    have : ((qLoL.toQ : ℚ) : ℝ) = 6627 / 2500 := by simp only [QR.toQ]; norm_num
    linarith
  have h1h' : a1 ≤ ((qHiL.toQ : ℚ) : ℝ) := by
    have : ((qHiL.toQ : ℚ) : ℝ) = 1767767 / 625000 := by simp only [QR.toQ]; norm_num
    linarith [wkg_sqrt8_le_hi]
  have h4l' : ((qLoL.toQ : ℚ) : ℝ) ≤ a4 := by
    rw [wkg_two_hplus_eq] at h4l
    have : ((qLoL.toQ : ℚ) : ℝ) = 6627 / 2500 := by simp only [QR.toQ]; norm_num
    linarith
  have h4h' : a4 ≤ ((qHiL.toQ : ℚ) : ℝ) := by
    have : ((qHiL.toQ : ℚ) : ℝ) = 1767767 / 625000 := by simp only [QR.toQ]; norm_num
    linarith [wkg_sqrt8_le_hi]
  have hqLoS : ((qLoS.toQ : ℚ) : ℝ) = 2 := by simp only [QR.toQ]; norm_num
  have hqHiS : ((qHiS.toQ : ℚ) : ℝ) = 15397 / 6250 := by simp only [QR.toQ]; norm_num
  have hhm := wkg_two_hminus_le_hi
  have hmem : globalTree6D.box.memS globalTree6D.shi ![a1, a2, a3, a4, a5, a6] := by
    intro i
    fin_cases i
    · exact ⟨h1l', h1h'⟩
    · show ((qLoS.toQ : ℚ) : ℝ) ≤ a2 ∧ a2 ≤ ((qHiS.toQ : ℚ) : ℝ)
      exact ⟨by linarith, by linarith⟩
    · show ((qLoS.toQ : ℚ) : ℝ) ≤ a3 ∧ a3 ≤ ((qHiS.toQ : ℚ) : ℝ)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨h4l', h4h'⟩
    · show ((qLoS.toQ : ℚ) : ℝ) ≤ a5 ∧ a5 ≤ ((qHiS.toQ : ℚ) : ℝ)
      exact ⟨by linarith, by linarith⟩
    · show ((qLoS.toQ : ℚ) : ℝ) ≤ a6 ∧ a6 ≤ ((qHiS.toQ : ℚ) : ℝ)
      exact ⟨by linarith, by linarith⟩
  have hg : WkgGoal6 ![a1, a2, a3, a4, a5, a6] :=
    PosTreeS.covers_point globalTree6D globalTree6D_covers hmem
  exact hg h14

/-! ## 2. Global 2D base-face tree (2 shards stitched) -/

def rootBox2D : BoxS 2 := ⟨![qLoL, qLoL], ![qHiL, qHiL]⟩

def globalTree2D : PosTreeS 2 WkgGoal2 :=
  PosTreeS.node rootBox2D ![false, false] 0 qMidL
    (PosTreeS.leaf WkgBase2DShard00.shardBox WkgBase2DShard00.shardShi WkgBase2DShard00.shard_pos)
    (PosTreeS.leaf WkgBase2DShard01.shardBox WkgBase2DShard01.shardShi WkgBase2DShard01.shard_pos)

theorem globalTree2D_covers : globalTree2D.coversB = true := by decide +kernel

theorem wkg_global2d_pos (y1 y4 : ℝ)
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) :
    0 < fDAG2F ![y1, y4] ∨ y1 < y4 := by
  have h1l' : ((qLoL.toQ : ℚ) : ℝ) ≤ y1 := by
    rw [wkg_two_hplus_eq] at h1l
    have : ((qLoL.toQ : ℚ) : ℝ) = 6627 / 2500 := by simp only [QR.toQ]; norm_num
    linarith
  have h1h' : y1 ≤ ((qHiL.toQ : ℚ) : ℝ) := by
    have : ((qHiL.toQ : ℚ) : ℝ) = 1767767 / 625000 := by simp only [QR.toQ]; norm_num
    linarith [wkg_sqrt8_le_hi]
  have h4l' : ((qLoL.toQ : ℚ) : ℝ) ≤ y4 := by
    rw [wkg_two_hplus_eq] at h4l
    have : ((qLoL.toQ : ℚ) : ℝ) = 6627 / 2500 := by simp only [QR.toQ]; norm_num
    linarith
  have h4h' : y4 ≤ ((qHiL.toQ : ℚ) : ℝ) := by
    have : ((qHiL.toQ : ℚ) : ℝ) = 1767767 / 625000 := by simp only [QR.toQ]; norm_num
    linarith [wkg_sqrt8_le_hi]
  have hmem : globalTree2D.box.memS globalTree2D.shi ![y1, y4] := by
    intro i
    fin_cases i
    · exact ⟨h1l', h1h'⟩
    · exact ⟨h4l', h4h'⟩
  exact PosTreeS.covers_point globalTree2D globalTree2D_covers hmem

/-! ## 3. Closure of `bank_TSKAJXYWKGUESBsym` -/

/-- **Main theorem**: closes `Kepler.Text.bank_TSKAJXYWKGUESBsym` (`TSKAJXY-WKGUESB sym`,
ineq.hl:281) with standard three axioms only (stated definitionally to avoid
importing the heavy `PackingAuto21.olean` here). -/
theorem bank_TSKAJXYWKGUESBsym_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
      2.01 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨
        y2 < y3 ∨ y2 < y5 ∨ y2 < y6 ∨ y1 < y4 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases h14 : y1 < y4
  · exact Or.inr (Or.inr (Or.inr (Or.inr h14)))
  · have h41 : y4 ≤ y1 := le_of_not_gt h14
    have h2d := wkg_global2d_pos y1 y4 h1l h1h h4l h4h
    rcases h2d with hdag | hlt
    · have hface : 0 < gamma4fgcy y1 2.01 2 y4 2 2 lmfun := by
        rwa [← fDAG2F_eq_gamma4 h1l h1h h4l h4h]
      have hred := wkg_reduce_to_face2d wkg_global6d_pos
        h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h41
      exact Or.inl (lt_of_lt_of_le hface hred)
    · exact absurd hlt h14

#print axioms globalTree6D_covers
#print axioms globalTree2D_covers
#print axioms bank_TSKAJXYWKGUESBsym_proved

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
