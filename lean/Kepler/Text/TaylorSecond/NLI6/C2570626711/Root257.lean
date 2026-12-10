/-
Kepler.Text.TaylorSecond.NLI6.C2570626711.Root257 — lane `slim-c549-c257-w1`.

Drop-in replacement for the legacy 646-leaf NLI6 certificate for Kc 2570626711
(`lp_ineqs` #123, `dihY > 1.15` on `[2, 2.52]^3 × {2.52} × [2, 2.52]^2`).

Proof:
1. With `s0 = 179/400`, `arctan s0 < π/2 - 23/20` follows from
   `BernPoly.arctan_le_poly9` and `Real.pi_gt_d6`.
2. On the pinned x-box `[4, 6.3504]^3 × {6.3504} × [4, 6.3504]^2`, the scaled
   5-variable integer polynomial `32041 * X1 * deltaX(X) - 40000 * deltaX4(X)^2`
   (where `X_i = 625 * x_i = 2500 + 1469 * t_i`) has all 405 unnormalized
   Bernstein coefficients strictly positive (`by decide` via `BernPoly`).
3. Dividing by `40000 * 625^4` gives `deltaX4^2 < s0^2 * (4 * x0 * deltaX)`,
   so `-s0 < -deltaX4 / √(4 * x0 * deltaX)`, hence `0 < targetFun257 x`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Text.TaylorSecond.NLI6.C2570626711.StmtBridge257
import Kepler.Text.TaylorSecond.NLI6.BernPoly

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C2570626711

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.BernPoly

set_option autoImplicit false

/-! ## Polynomial builders in `Poly 5` -/

private def deltaXP5 (a1 a2 a3 a4 a5 a6 : Poly 5) : Poly 5 :=
  let t1 := pMul (pMul a1 a4) (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6)))))
  let t2 := pMul (pMul a2 a5) (pAdd a1 (pAdd (pNeg a2) (pAdd a3 (pAdd a4 (pAdd (pNeg a5) a6)))))
  let t3 := pMul (pMul a3 a6) (pAdd a1 (pAdd a2 (pAdd (pNeg a3) (pAdd a4 (pAdd a5 (pNeg a6))))))
  pSub (pSub (pSub (pSub (pAdd t1 (pAdd t2 t3))
    (pMul (pMul a2 a3) a4)) (pMul (pMul a1 a3) a5)) (pMul (pMul a1 a2) a6)) (pMul (pMul a4 a5) a6)

private def deltaX4P5 (a1 a2 a3 a4 a5 a6 : Poly 5) : Poly 5 :=
  pAdd (pNeg (pMul a2 a3))
    (pAdd (pNeg (pMul a1 a4))
      (pAdd (pMul a2 a5)
        (pAdd (pMul a3 a6)
          (pAdd (pNeg (pMul a5 a6))
            (pMul a1 (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6))))))))))

private theorem evalPoly_deltaXP5 (a1 a2 a3 a4 a5 a6 : Poly 5) (t : Fin 5 → ℝ) :
    evalPoly (deltaXP5 a1 a2 a3 a4 a5 a6) t =
      deltaX (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [deltaXP5, deltaX, evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_deltaX4P5 (a1 a2 a3 a4 a5 a6 : Poly 5) (t : Fin 5 → ℝ) :
    evalPoly (deltaX4P5 a1 a2 a3 a4 a5 a6) t =
      deltaX4 (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [deltaX4P5, deltaX4, evalPoly_add, evalPoly_neg, evalPoly_mul]
  ring

private def linSlot (i : Fin 5) : Poly 5 :=
  pAdd (pConst 2500) (pMul (pConst 1469) (pVar i))

/-- Scaled 5D polynomial `32041 * X1 * deltaX(X) - 40000 * deltaX4(X)^2`
on `X_i = 625 * x_i ∈ [2500, 3969]` with `X4 = 3969`. -/
private def poly257 : Poly 5 :=
  let x1 := linSlot 0
  let x2 := linSlot 1
  let x3 := linSlot 2
  let x4 := pConst 3969
  let x5 := linSlot 3
  let x6 := linSlot 4
  let d := deltaXP5 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4P5 x1 x2 x3 x4 x5 x6
  pSub (pMul (pConst 32041) (pMul x1 d)) (pMul (pConst 40000) (pMul d4 d4))

/-- Kernel-decided Bernstein positivity of `poly257` on `[0, 1]^5` (405 terms). -/
private theorem poly257_bern_pos : allPos (polyToUB (pTrim poly257)) = true := by
  decide

private theorem deltaX_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX4_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 2 * deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring

private theorem rootBox257_bounds (x : Fin 6 → ℝ) (hx : rootBox257.mem x) :
    ((4 : ℝ) ≤ x 0 ∧ x 0 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ x 1 ∧ x 1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ x 2 ∧ x 2 ≤ 6.3504) ∧
    (x 3 = 6.3504) ∧
    ((4 : ℝ) ≤ x 4 ∧ x 4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ x 5 ∧ x 5 ≤ 6.3504) := by
  have hlo : ∀ i : Fin 6, ((rootBox257.lo i).toQ : ℝ) =
      (if i = 3 then (6.3504 : ℝ) else (4 : ℝ)) := by
    intro i
    fin_cases i
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
    · norm_num [rootBox257, QR.toQ]; decide
  have hhi : ∀ i : Fin 6, ((rootBox257.hi i).toQ : ℝ) = (6.3504 : ℝ) := by
    intro i
    fin_cases i <;> norm_num [rootBox257, QR.toQ]
  have hb : ∀ i : Fin 6, (if i = 3 then (6.3504 : ℝ) else (4 : ℝ)) ≤ x i ∧ x i ≤ (6.3504 : ℝ) := by
    intro i
    obtain ⟨h1, h2⟩ := hx i
    rw [hlo i] at h1
    rw [hhi i] at h2
    exact ⟨h1, h2⟩
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  simp only [Fin.reduceEq, ↓reduceIte] at h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, le_antisymm h3.2 h3.1, h4, h5⟩

private theorem arctan_s0_lt : Real.arctan ((179 : ℝ) / 400) < Real.pi / 2 - (23 : ℝ) / 20 := by
  have h1 := arctan_le_poly9 (x := (179 : ℝ) / 400) (by norm_num)
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  linarith [show (179 : ℝ) / 400 - ((179 : ℝ) / 400) ^ 3 / 3 + ((179 : ℝ) / 400) ^ 5 / 5 -
      ((179 : ℝ) / 400) ^ 7 / 7 + ((179 : ℝ) / 400) ^ 9 / 9 < (3.141592 : ℝ) / 2 - (23 : ℝ) / 20
      by norm_num]

/-- The `StmtBridge257`-input leaf theorem for Kc 2570626711. -/
theorem hleaf257 (x : Fin 6 → ℝ) (hx : rootBox257.mem x) : 0 < targetFun257 x := by
  obtain ⟨h0, h1, h2, h3eq, h4, h5⟩ := rootBox257_bounds x hx
  have h3 : (4 : ℝ) ≤ x 3 ∧ x 3 ≤ 6.3504 := by rw [h3eq]; norm_num
  have hd128 : (128 : ℝ) ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
    C549StmtBridge.deltaX_ge_128 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
  have hdpos : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by linarith
  have h4xd_pos : 0 < 4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    have hx0 : 0 < x 0 := by linarith [h0.1]
    positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
    Real.sqrt_pos.mpr h4xd_pos
  -- Apply Bernstein positivity on t_i = (625 * x_i - 2500) / 1469 ∈ [0, 1]
  let t : Fin 5 → ℝ :=
    ![(625 * x 0 - 2500) / 1469, (625 * x 1 - 2500) / 1469, (625 * x 2 - 2500) / 1469,
      (625 * x 4 - 2500) / 1469, (625 * x 5 - 2500) / 1469]
  have htmem : ∀ i : Fin 5, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h4.1, h4.2, h5.1, h5.2]
  have hpoly_pos : 0 < evalPoly poly257 t := evalPoly_pos_of_bern poly257 t poly257_bern_pos htmem
  have hlin : ∀ (i : Fin 5) (v : ℝ), t i = (625 * v - 2500) / 1469 →
      evalPoly (linSlot i) t = 625 * v := by
    intro i v hv
    simp only [linSlot, evalPoly_add, evalPoly_const, evalPoly_mul, evalPoly_var, hv]
    push_cast
    ring
  have he0 : evalPoly (linSlot 0) t = 625 * x 0 := hlin 0 (x 0) rfl
  have he1 : evalPoly (linSlot 1) t = 625 * x 1 := hlin 1 (x 1) rfl
  have he2 : evalPoly (linSlot 2) t = 625 * x 2 := hlin 2 (x 2) rfl
  have he3 : evalPoly (linSlot 3) t = 625 * x 4 := hlin 3 (x 4) rfl
  have he4 : evalPoly (linSlot 4) t = 625 * x 5 := hlin 4 (x 5) rfl
  have hc4 : evalPoly (pConst (n := 5) 3969) t = 625 * x 3 := by
    rw [evalPoly_const, h3eq]; norm_num
  have heval : evalPoly poly257 t =
      (625 : ℝ) ^ 4 * (32041 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) -
        40000 * deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ^ 2) := by
    simp only [poly257, evalPoly_sub, evalPoly_mul, evalPoly_const,
      evalPoly_deltaXP5, evalPoly_deltaX4P5, he0, he1, he2, he3, he4, hc4,
      deltaX_scale, deltaX4_scale]
    push_cast
    ring
  rw [heval] at hpoly_pos
  have hquad : 0 < 32041 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) -
      40000 * deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ^ 2 := by
    nlinarith [show (0 : ℝ) < (625 : ℝ) ^ 4 by norm_num]
  have hd4_lt : deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) <
      ((179 : ℝ) / 400) * Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    by_cases hneg : deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ 0
    · have : 0 < ((179 : ℝ) / 400) *
          Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by positivity
      linarith
    · have hpos : 0 < deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := lt_of_not_ge hneg
      have hsq : deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ^ 2 <
          (((179 : ℝ) / 400) *
            Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h4xd_pos.le]
        linarith
      nlinarith [mul_pos (show (0 : ℝ) < 179 / 400 by norm_num) hsqrt_pos, hpos]
  have hratio : -((179 : ℝ) / 400) <
      -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) /
        Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    rw [lt_div_iff₀ hsqrt_pos]
    linarith
  have hatan : -Real.arctan ((179 : ℝ) / 400) <
      Real.arctan (-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) /
        Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    rw [← Real.arctan_neg]
    exact Real.arctan_strictMono hratio
  rw [targetFun257_eq x]
  unfold C549StmtBridge.dihAtn
  linarith [arctan_s0_lt]

#print axioms hleaf257

end C2570626711
end NLI6
end Kepler.Text.TaylorSecond
