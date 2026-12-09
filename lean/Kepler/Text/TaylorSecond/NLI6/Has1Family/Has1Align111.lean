/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Align111 — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).

Alignment of the three generated DAG targets with the frozen `taum` /
`eulerAX_t11` forms at the flattened Piece-A/B points:

* `targetMainA_eq` — `targetMainA` at `(y1,y2,y3)` = `taum y1 y2 y3 3.01 3.01 3.01 - 712/1000`
  (given `deltaX > 0` at the point);
* `targetMainB_eq` — 4D: `taum y1 y2 y3 3.01 y5 3.01 - 712/1000`;
* `targetEulerB_eq` — `-eulerAX_t11` at the same 4D point.

The DAG atom trees are identified with `deltaX` / `deltaX4` closed forms by the
generated `Has1ShapeA/B` ring lemmas; the `taum` side goes through
`Has1MonoKit.taumX4Atn_eq_taum`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DagA
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DagB
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DagBE
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1ShapeA
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1ShapeB
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1MonoKit

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text
open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 1. Piece-A alignment (3D) -/

theorem targetMainA_eq {y1 y2 y3 : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
            ((3.01 : ℝ) * (3.01 : ℝ)) ((3.01 : ℝ) * (3.01 : ℝ)) ((3.01 : ℝ) * (3.01 : ℝ))) :
    targetMainA ![y1, y2, y3] =
      taum y1 y2 y3 (3.01 : ℝ) (3.01 : ℝ) (3.01 : ℝ) - (712 / 1000 : ℝ) := by
  have h301 : (3.01 : ℝ) = ((301 : ℝ) / ((100 : ℕ))) := by norm_num
  simp only [h301]
  have hD' : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
      (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
      (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
      (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) := by
    simpa only [show ((301 : ℝ) / ((100 : ℕ))) = 3.01 from by norm_num] using hD
  have htaum := taumX4Atn_eq_taum (y4 := ((301 : ℝ) / ((100 : ℕ)))) h1 h2 h3 hD'
  rw [← htaum]
  unfold targetMainA taumX4Atn
  simp only [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one, val829]
  rw [shapeA_D_tree, shapeA_d4_tree, shapeA_d5_tree, shapeA_d6_tree]
  have hsp1 : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))))
      = 2 * y1 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))) := by
    have e : (4 : ℝ) * (y1 * y1) = (2 * y1) * (2 * y1) := by ring
    rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y1) * (2 * y1)),
      Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y1)]
  have hsp2 : Real.sqrt (4 * (y2 * y2) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))))
      = 2 * y2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))) := by
    have e : (4 : ℝ) * (y2 * y2) = (2 * y2) * (2 * y2) := by ring
    rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y2) * (2 * y2)),
      Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y2)]
  have hsp3 : Real.sqrt (4 * (y3 * y3) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))))
      = 2 * y3 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))) := by
    have e : (4 : ℝ) * (y3 * y3) = (2 * y3) * (2 * y3) := by ring
    rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y3) * (2 * y3)),
      Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y3)]
  rw [hsp1, hsp2, hsp3]
  ring_nf

/-! ## 2. Piece-B alignment (4D, y4 = y6 = 3.01) -/

theorem targetMainB_eq {y1 y2 y3 y5 : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
            ((3.01 : ℝ) * (3.01 : ℝ)) (y5 * y5) ((3.01 : ℝ) * (3.01 : ℝ))) :
    targetMainB ![y1, y2, y3, y5] =
      taum y1 y2 y3 (3.01 : ℝ) y5 (3.01 : ℝ) - (712 / 1000 : ℝ) := by
  have h301 : (3.01 : ℝ) = ((301 : ℝ) / ((100 : ℕ))) := by norm_num
  simp only [h301]
  have hD' : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
      (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
      (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) := by
    simpa only [show ((301 : ℝ) / ((100 : ℕ))) = 3.01 from by norm_num] using hD
  have htaum := taumX4Atn_eq_taum (y4 := ((301 : ℝ) / ((100 : ℕ)))) (y6 := ((301 : ℝ) / ((100 : ℕ))))
    h1 h2 h3 hD'
  rw [← htaum]
  unfold targetMainB taumX4Atn
  simp only [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one, val829]
  rw [shapeB_D_tree, shapeB_d4_tree, shapeB_d5_tree, shapeB_d6_tree]
  have hsp1 : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))))
      = 2 * y1 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))) := by
    have e : (4 : ℝ) * (y1 * y1) = (2 * y1) * (2 * y1) := by ring
    rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y1) * (2 * y1)),
      Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y1)]
  have hsp2 : Real.sqrt (4 * (y2 * y2) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))))
      = 2 * y2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))) := by
    have e : (4 : ℝ) * (y2 * y2) = (2 * y2) * (2 * y2) := by ring
    rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y2) * (2 * y2)),
      Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y2)]
  have hsp3 : Real.sqrt (4 * (y3 * y3) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))))
      = 2 * y3 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ)))) (y5 * y5)
        (((301 : ℝ) / ((100 : ℕ))) * ((301 : ℝ) / ((100 : ℕ))))) := by
    have e : (4 : ℝ) * (y3 * y3) = (2 * y3) * (2 * y3) := by ring
    rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y3) * (2 * y3)),
      Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y3)]
  rw [hsp1, hsp2, hsp3]
  ring_nf

/-! ## 3. Piece-B euler branch alignment -/

theorem targetEulerB_eq {y1 y2 y3 y5 : ℝ} (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) :
    targetEulerB ![y1, y2, y3, y5] =
      -eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (3.01 * 3.01) (y5 * y5) (3.01 * 3.01) := by
  unfold targetEulerB eulerAX_t11
  simp only [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one, Real.sqrt_mul_self h1, Real.sqrt_mul_self h2, Real.sqrt_mul_self h3]
  norm_num
  ring

#print axioms targetMainA_eq
#print axioms targetMainB_eq
#print axioms targetEulerB_eq

end Kepler.Text.TaylorSecond.NLI6.Has1Family
