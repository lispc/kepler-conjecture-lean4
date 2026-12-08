/-
Kepler.Text.TaylorSecond.NLI6.C5735387903.StmtBridge573 — lane `lp-5735-packed-close-w1`
(2026-12-08).

Statement bridge for LP #90 / Kc 5735387903 (`dihY > 0.852 = 213/250` on `[2.0, 2.52]^6`):
  `(∀ x, rootBox573.mem x → v4Dom x → 0 < targetFun573 x) → lpIneqStatement_090`.

Components (reusing landed `C549StmtBridge` and `LocalAuto22.dih_y_mono_p22`):
* `rootBox573`: `[4, 3969/625]^3 × {4} × [4, 3969/625]^2` (`x4 = 4`, i.e. `y4 = 2.0`);
* `v4_sym1/2/3` & `v4_lift`: Klein four-group symmetry of `targetFun573` on `(x1, x2, x4, x5)`
  (pure `ring` on `deltaX` and `deltaX4`), lifting `v4Dom` positivity to all of `rootBox573`;
* `dih_y_mono_p22` + `C549StmtBridge.deltaX_ge_128_fun`: lifts `y4 = 2.0` to any `y4 ∈ [2.0, 2.52]`;
* `C549StmtBridge.dihAtn_sq_eq_dihY` + `targetFun573_eq`: identifies `targetFun573 (y^2)` with
  `dihY y - 213/250`.

Generated whole-file by `emit_5735.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.C549StmtBridge
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Common573
import Kepler.Text.LocalAuto22

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C5735387903

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The 5D x-space root box with `x4 = 4` (`y4 = 2.0`) pinned:
`[4, 3969/625]^3 × {4} × [4, 3969/625]^2`. -/
def rootBox573 : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]

/-! ## 1. Klein four-group V4 symmetry of `targetFun573` on `(x1, x2, x4, x5)` -/

private def perm1 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 2, x 1, x 3, x 5, x 4]
private def perm2 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 4, x 5, x 3, x 1, x 2]
private def perm3 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 5, x 4, x 3, x 2, x 1]

private theorem targetFun573_perm1 (x : Fin 6 → ℝ) :
    targetFun573 (perm1 x) = targetFun573 x := by
  change Real.pi / 2 +
      Real.arctan (-(deltaX4 (x 0) (x 2) (x 1) (x 3) (x 5) (x 4)) *
        (Real.sqrt ((4 : ℝ) * x 0 * deltaX (x 0) (x 2) (x 1) (x 3) (x 5) (x 4)))⁻¹) -
      (213 : ℝ) / 250 = targetFun573 x
  unfold targetFun573
  have hd : deltaX (x 0) (x 2) (x 1) (x 3) (x 5) (x 4) =
      deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaX; ring
  have hd4 : deltaX4 (x 0) (x 2) (x 1) (x 3) (x 5) (x 4) =
      deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaX4; ring
  rw [hd, hd4]

private theorem targetFun573_perm2 (x : Fin 6 → ℝ) :
    targetFun573 (perm2 x) = targetFun573 x := by
  change Real.pi / 2 +
      Real.arctan (-(deltaX4 (x 0) (x 4) (x 5) (x 3) (x 1) (x 2)) *
        (Real.sqrt ((4 : ℝ) * x 0 * deltaX (x 0) (x 4) (x 5) (x 3) (x 1) (x 2)))⁻¹) -
      (213 : ℝ) / 250 = targetFun573 x
  unfold targetFun573
  have hd : deltaX (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) =
      deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaX; ring
  have hd4 : deltaX4 (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) =
      deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaX4; ring
  rw [hd, hd4]

private theorem targetFun573_perm3 (x : Fin 6 → ℝ) :
    targetFun573 (perm3 x) = targetFun573 x := by
  change Real.pi / 2 +
      Real.arctan (-(deltaX4 (x 0) (x 5) (x 4) (x 3) (x 2) (x 1)) *
        (Real.sqrt ((4 : ℝ) * x 0 * deltaX (x 0) (x 5) (x 4) (x 3) (x 2) (x 1)))⁻¹) -
      (213 : ℝ) / 250 = targetFun573 x
  unfold targetFun573
  have hd : deltaX (x 0) (x 5) (x 4) (x 3) (x 2) (x 1) =
      deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaX; ring
  have hd4 : deltaX4 (x 0) (x 5) (x 4) (x 3) (x 2) (x 1) =
      deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaX4; ring
  rw [hd, hd4]

private theorem rootBox573_perm1 {x : Fin 6 → ℝ} (hx : rootBox573.mem x) :
    rootBox573.mem (perm1 x) := by
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 2
  · exact hx 1
  · exact hx 3
  · exact hx 5
  · exact hx 4

private theorem rootBox573_perm2 {x : Fin 6 → ℝ} (hx : rootBox573.mem x) :
    rootBox573.mem (perm2 x) := by
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 4
  · exact hx 5
  · exact hx 3
  · exact hx 1
  · exact hx 2

private theorem rootBox573_perm3 {x : Fin 6 → ℝ} (hx : rootBox573.mem x) :
    rootBox573.mem (perm3 x) := by
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 5
  · exact hx 4
  · exact hx 3
  · exact hx 2
  · exact hx 1

/-- Lift V4 fundamental-domain positivity to all of `rootBox573`. -/
theorem v4_lift (hv4 : ∀ x, rootBox573.mem x → v4Dom x → 0 < targetFun573 x) :
    ∀ x, rootBox573.mem x → 0 < targetFun573 x := by
  intro x hx
  by_cases h12 : x 1 ≤ x 2
  · by_cases h45 : x 4 ≤ x 5
    · by_cases h14 : x 1 ≤ x 4
      · exact hv4 x hx ⟨h12, h14, le_trans h14 h45⟩
      · have h41 : x 4 ≤ x 1 := le_of_not_ge h14
        rw [← targetFun573_perm2 x]
        exact hv4 (perm2 x) (rootBox573_perm2 hx) ⟨h45, h41, le_trans h41 h12⟩
    · have h54 : x 5 ≤ x 4 := le_of_not_ge h45
      by_cases h15 : x 1 ≤ x 5
      · exact hv4 x hx ⟨h12, le_trans h15 h54, h15⟩
      · have h51 : x 5 ≤ x 1 := le_of_not_ge h15
        rw [← targetFun573_perm3 x]
        exact hv4 (perm3 x) (rootBox573_perm3 hx) ⟨h54, le_trans h51 h12, h51⟩
  · have h21 : x 2 ≤ x 1 := le_of_not_ge h12
    by_cases h45 : x 4 ≤ x 5
    · by_cases h24 : x 2 ≤ x 4
      · rw [← targetFun573_perm1 x]
        exact hv4 (perm1 x) (rootBox573_perm1 hx) ⟨h21, le_trans h24 h45, h24⟩
      · have h42 : x 4 ≤ x 2 := le_of_not_ge h24
        rw [← targetFun573_perm2 x]
        exact hv4 (perm2 x) (rootBox573_perm2 hx) ⟨h45, le_trans h42 h21, h42⟩
    · have h54 : x 5 ≤ x 4 := le_of_not_ge h45
      by_cases h25 : x 2 ≤ x 5
      · rw [← targetFun573_perm1 x]
        exact hv4 (perm1 x) (rootBox573_perm1 hx) ⟨h21, h25, le_trans h25 h54⟩
      · have h52 : x 5 ≤ x 2 := le_of_not_ge h25
        rw [← targetFun573_perm3 x]
        exact hv4 (perm3 x) (rootBox573_perm3 hx) ⟨h54, h52, le_trans h52 h21⟩

/-! ## 2. Box mapping, `dihAtn` identification, and `y4`-monotonicity lifting -/

theorem targetFun573_eq (x : Fin 6 → ℝ) :
    targetFun573 x = C549StmtBridge.dihAtn x - (213 : ℝ) / 250 := by
  unfold targetFun573 C549StmtBridge.dihAtn
  have hdiv : -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) /
      Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
      = -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
        (Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹ :=
    div_eq_mul_inv _ _
  rw [hdiv]

theorem rootBox573_mem_sq {y : Fin 6 → ℝ}
    (hy6 : C549StmtBridge.yBoxMem y) (hy3 : y 3 = 2.0) :
    rootBox573.mem (fun i => y i * y i) := by
  have hx := C549StmtBridge.xBoxMem_sq hy6
  have hlo : ∀ i : Fin 6, ((rootBox573.lo i).toQ : ℝ) = (4 : ℝ) := by
    intro i; fin_cases i <;> norm_num [rootBox573, QR.toQ]
  have hhi : ∀ i : Fin 6, ((rootBox573.hi i).toQ : ℝ) =
      (if i = 3 then (4 : ℝ) else (6.3504 : ℝ)) := by
    intro i
    fin_cases i <;> norm_num [rootBox573, QR.toQ] <;> decide
  intro i
  rw [hlo i, hhi i]
  by_cases hi3 : i = 3
  · subst hi3
    simp only [if_true, hy3]
    norm_num
  · simp only [if_neg hi3]
    exact hx i

/-- Bank bridge: V4-domain positivity on the `x4 = 4` face implies `dihY > 0.852`
on the full `[2.0, 2.52]^6` y-box (`Kepler.Assembly.LpIneqProps.lpIneqStatement_090`). -/
theorem bank_bridge_090
    (hv4 : ∀ x, rootBox573.mem x → v4Dom x → 0 < targetFun573 x) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2.0 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) →
      ((dihY y1 y2 y3 y4 y5 y6) > (0.852 : ℝ)) := by
  have hface := v4_lift hv4
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  let y0 : Fin 6 → ℝ := ![y1, y2, y3, 2.0, y5, y6]
  let yf : Fin 6 → ℝ := ![y1, y2, y3, y4, y5, y6]
  have hy0 : C549StmtBridge.yBoxMem y0 := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · norm_num [y0]
    · exact h5
    · exact h6
  have hyf : C549StmtBridge.yBoxMem yf := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hpos0 : 0 < targetFun573 (fun i => y0 i * y0 i) :=
    hface (fun i => y0 i * y0 i) (rootBox573_mem_sq hy0 rfl)
  rw [targetFun573_eq, C549StmtBridge.dihAtn_sq_eq_dihY y0 hy0] at hpos0
  have hd0 : 128 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2.0 : ℝ) * 2.0) (y5 * y5) (y6 * y6) :=
    (C549StmtBridge.deltaX_ge_128_fun (fun i => y0 i * y0 i) (C549StmtBridge.xBoxMem_sq hy0)).1
  have hdf : 128 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    (C549StmtBridge.deltaX_ge_128_fun (fun i => yf i * yf i) (C549StmtBridge.xBoxMem_sq hyf)).1
  have hmono : dihY y1 y2 y3 2.0 y5 y6 ≤ dihY y1 y2 y3 y4 y5 y6 :=
    Kepler.Text.dih_y_mono_p22 y1 y2 y3 2.0 y5 y6 y4
      h4.1 (by linarith [h1.1]) (by norm_num)
      (by unfold deltaY; linarith) (by unfold deltaY; linarith)
  have hlt0 : (213 : ℝ) / 250 < dihY y1 y2 y3 2.0 y5 y6 := by
    have h0' : (213 : ℝ) / 250 < dihY (y0 0) (y0 1) (y0 2) (y0 3) (y0 4) (y0 5) := by linarith
    exact h0'
  have h852 : (0.852 : ℝ) = (213 : ℝ) / 250 := by norm_num
  rw [gt_iff_lt, h852]
  exact lt_of_lt_of_le hlt0 hmono

#print axioms v4_lift
#print axioms bank_bridge_090

end C5735387903
end NLI6
end Kepler.Text.TaylorSecond
