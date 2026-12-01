/-
Kepler.Text.TaylorSecond.NLI6.C2570626711.StmtBridge257 — lane `kc-wave-a-w1` (2026-12-01).

Statement bridge for Kc 2570626711 (lp_ineqs #123, `dihY > 1.15 = 23/20` on the
y-box `[2, 2*h0]^3 x {2*h0} x [2, 2*h0]^2`):
  `(∀ x, rootBox257.mem x → 0 < targetFun257 x) → the #123 box statement`.

Components (reusing the landed `C549StmtBridge` assets, commit 755c61d7):
* `C549StmtBridge.deltaX_ge_128` — `delta_x ≥ 128` on `[4, 6.3504]^6`
  (HOL `delta_x_pos`), keeping `0 < sqrt (4 * x 0 * delta)` so the A2
  `atn2` right-half-plane branch resolution applies;
* `C549StmtBridge.dihAtn_sq_eq_dihY` — A1+A2+A3: `dihAtn (y i * y i) = dihY …`;
* `targetFun257_eq` — mul-inv ↔ div-form identification with
  `C549StmtBridge.dihAtn`;
* `rootBox_mem_sq` — the square image of the #123 y-box sits in `rootBox257`
  (slot 3 is pinned `y 3 = 2.52`, so `y 3 * y 3 = 3969/625 = 6.3504` exactly,
  matching the certificate root box; free slots are `[4, 6.3504]`);
* `bank_bridge_2570626711` + `bank_bridge_123` — the exact `lpIneqStatement_123`
  literal-shape discharge (bank module deliberately not imported here; the
  `Nli.lean` wiring instantiates at the table def).

Generated whole-file by `gen_2570626711.py`. Trust: no `axiom` / `sorry` /
`admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.C549StmtBridge
import Kepler.Text.TaylorSecond.NLI6.C2570626711.F2570626711
import Kepler.Text.TaylorSecond.NLI6.Cover6

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C2570626711

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for Kc 2570626711:
`[4, 3969/625]^3 x {3969/625} x [4, 3969/625]^2`. -/
def rootBox257 : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]

/-- The square image of the #123 y-box sits in `rootBox257`.  Free slots:
`2.0 ≤ y i ≤ 2.52` gives `4 ≤ y i * y i ≤ 6.3504`; the pinned slot:
`y 3 = 2.52` gives `y 3 * y 3 = 6.3504 = 3969/625` exactly. -/
theorem rootBox_mem_sq {y : Fin 6 → ℝ}
    (hy6 : ∀ i : Fin 6, 2.0 ≤ y i ∧ y i ≤ 2.52) (hy3 : y 3 = 2.52) :
    rootBox257.mem (fun i => y i * y i) := by
  have hy3sq : y 3 * y 3 = (((3969 : ℚ) / 625 : ℚ) : ℝ) := by rw [hy3]; norm_num
  have hlo : ∀ i : Fin 6, ((rootBox257.lo i).toQ : ℝ) =
      (if i = 3 then (6.3504 : ℝ) else (4 : ℝ)) := by
    intro i
    fin_cases i
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; norm_num; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
  have hhi : ∀ i : Fin 6, ((rootBox257.hi i).toQ : ℝ) = (6.3504 : ℝ) := by
    intro i
    fin_cases i <;> norm_num [rootBox257, QR.toQ]
  intro i
  fin_cases i
  · show ((rootBox257.lo (0 : Fin 6)).toQ : ℝ) ≤ y 0 * y 0 ∧
        y 0 * y 0 ≤ ((rootBox257.hi (0 : Fin 6)).toQ : ℝ)
    rw [hlo 0, hhi 0]
    show (4 : ℝ) ≤ y 0 * y 0 ∧ y 0 * y 0 ≤ (6.3504 : ℝ)
    obtain ⟨hlo, hhi⟩ := hy6 0
    refine ⟨by nlinarith [hlo], ?_⟩
    have hp : y 0 * (2.52 - y 0) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith [hp]
  · show ((rootBox257.lo (1 : Fin 6)).toQ : ℝ) ≤ y 1 * y 1 ∧
        y 1 * y 1 ≤ ((rootBox257.hi (1 : Fin 6)).toQ : ℝ)
    rw [hlo 1, hhi 1]
    show (4 : ℝ) ≤ y 1 * y 1 ∧ y 1 * y 1 ≤ (6.3504 : ℝ)
    obtain ⟨hlo, hhi⟩ := hy6 1
    refine ⟨by nlinarith [hlo], ?_⟩
    have hp : y 1 * (2.52 - y 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith [hp]
  · show ((rootBox257.lo (2 : Fin 6)).toQ : ℝ) ≤ y 2 * y 2 ∧
        y 2 * y 2 ≤ ((rootBox257.hi (2 : Fin 6)).toQ : ℝ)
    rw [hlo 2, hhi 2]
    show (4 : ℝ) ≤ y 2 * y 2 ∧ y 2 * y 2 ≤ (6.3504 : ℝ)
    obtain ⟨hlo, hhi⟩ := hy6 2
    refine ⟨by nlinarith [hlo], ?_⟩
    have hp : y 2 * (2.52 - y 2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith [hp]
  · show ((rootBox257.lo (3 : Fin 6)).toQ : ℝ) ≤ y 3 * y 3 ∧
        y 3 * y 3 ≤ ((rootBox257.hi (3 : Fin 6)).toQ : ℝ)
    rw [hlo 3, hhi 3]
    show (6.3504 : ℝ) ≤ y 3 * y 3 ∧ y 3 * y 3 ≤ (6.3504 : ℝ)
    rw [hy3sq]
    norm_num
  · show ((rootBox257.lo (4 : Fin 6)).toQ : ℝ) ≤ y 4 * y 4 ∧
        y 4 * y 4 ≤ ((rootBox257.hi (4 : Fin 6)).toQ : ℝ)
    rw [hlo 4, hhi 4]
    show (4 : ℝ) ≤ y 4 * y 4 ∧ y 4 * y 4 ≤ (6.3504 : ℝ)
    obtain ⟨hlo, hhi⟩ := hy6 4
    refine ⟨by nlinarith [hlo], ?_⟩
    have hp : y 4 * (2.52 - y 4) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith [hp]
  · show ((rootBox257.lo (5 : Fin 6)).toQ : ℝ) ≤ y 5 * y 5 ∧
        y 5 * y 5 ≤ ((rootBox257.hi (5 : Fin 6)).toQ : ℝ)
    rw [hlo 5, hhi 5]
    show (4 : ℝ) ≤ y 5 * y 5 ∧ y 5 * y 5 ≤ (6.3504 : ℝ)
    obtain ⟨hlo, hhi⟩ := hy6 5
    refine ⟨by nlinarith [hlo], ?_⟩
    have hp : y 5 * (2.52 - y 5) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith [hp]

/-- mul-inv ↔ div-form identification with `C549StmtBridge.dihAtn`. -/
theorem targetFun257_eq (x : Fin 6 → ℝ) :
    targetFun257 x = C549StmtBridge.dihAtn x - (23 : ℝ) / 20 := by
  unfold targetFun257 C549StmtBridge.dihAtn
  have hdiv : (-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) /
      Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))
      = (-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
        (Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹) := by
    rw [div_eq_mul_inv]
  rw [hdiv]

/-- Bank bridge: leaf positivity implies `dihY > 23/20` on the pinned y-box. -/
theorem bank_bridge_2570626711 (hleaf : ∀ x, rootBox257.mem x → 0 < targetFun257 x)
    {y : Fin 6 → ℝ} (hy6 : ∀ i : Fin 6, 2.0 ≤ y i ∧ y i ≤ 2.52)
    (hy3 : y 3 = 2.52) :
    (23 : ℝ) / 20 < dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := by
  have hpos := hleaf (fun i => y i * y i) (rootBox_mem_sq hy6 hy3)
  have htn : targetFun257 (fun i => y i * y i)
      = C549StmtBridge.dihAtn (fun i => y i * y i) - (23 : ℝ) / 20 :=
    targetFun257_eq _
  rw [htn] at hpos
  have hdih : C549StmtBridge.dihAtn (fun i => y i * y i)
      = dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) :=
    C549StmtBridge.dihAtn_sq_eq_dihY y hy6
  rw [hdih] at hpos
  linarith

/-- `lpIneqStatement_123`-shaped discharge (verbatim literal shape of
`Kepler.Assembly.LpIneqProps.lpIneqStatement_123`). -/
theorem bank_bridge_123 (hleaf : ∀ x, rootBox257.mem x → 0 < targetFun257 x) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2.0 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      (((2 : ℝ) * h0) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((dihY y1 y2 y3 y4 y5 y6) > (1.15 : ℝ)) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have e : (1.15 : ℝ) = (23 : ℝ) / 20 := by norm_num
  rw [e]
  have h52 : ((2 : ℝ) * h0) = 2.52 := by norm_num [h0]
  rw [h52] at h1 h2 h3 h4 h5 h6
  have hy4 : y4 = 2.52 := le_antisymm h4.2 h4.1
  have hy6v : ∀ i : Fin 6, 2.0 ≤ (![y1, y2, y3, y4, y5, y6] : Fin 6 → ℝ) i ∧
      (![y1, y2, y3, y4, y5, y6] : Fin 6 → ℝ) i ≤ 2.52 := by
    intro i
    fin_cases i
    · exact ⟨h1.1, h1.2⟩
    · exact ⟨h2.1, h2.2⟩
    · exact ⟨h3.1, h3.2⟩
    · exact ⟨(show (2.0 : ℝ) ≤ y4 by linarith [h4.1]), h4.2⟩
    · exact ⟨h5.1, h5.2⟩
    · exact ⟨h6.1, h6.2⟩
  exact bank_bridge_2570626711 (y := ![y1, y2, y3, y4, y5, y6]) hleaf hy6v hy4

#print axioms rootBox_mem_sq
#print axioms targetFun257_eq
#print axioms bank_bridge_2570626711
#print axioms bank_bridge_123

end C2570626711
end NLI6
end Kepler.Text.TaylorSecond
