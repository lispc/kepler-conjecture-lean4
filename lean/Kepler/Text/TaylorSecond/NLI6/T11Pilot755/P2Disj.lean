/-
P2Disj — lane `t11-222-land-w1` (2026-12-06).

**The branch disjuncts → the frozen statement's body** (`r755Body_t11 2 2 2` at
`y = sqrt x`): certificate-root positivity is rewritten to each branch's scalar
disjunct (delta / sqrt atoms) and placed in the right OR slot of
`r755Body_2_2_2_iff`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.SB755
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.SB755Sem

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- `Fmain` (P2) is the same chain as the P1 `Fcert`. -/
theorem Fmain_eq : Fmain.Fcert = Fcert := rfl

/-- `(sqrt x i)^2 = x i` for `x ≥ 0`. -/
theorem sq_sqrt {x : Fin 6 → ℝ} (hx0 : ∀ i : Fin 6, 0 ≤ x i) (i : Fin 6) :
    Real.sqrt (x i) * Real.sqrt (x i) = x i :=
  Real.mul_self_sqrt (hx0 i)

/-! ## `c234` -/

theorem h_delta_c234 (x : Fin 6 → ℝ) : Fc234.f51 x = deltaX 4 (x 1) (x 2) (x 3) 4 4 := by
  simp only [Fc234.f0, Fc234.f1, Fc234.f2, Fc234.f3, Fc234.f4, Fc234.f5, Fc234.f6, Fc234.f7, Fc234.f8, Fc234.f9, Fc234.f10, Fc234.f11, Fc234.f12, Fc234.f13, Fc234.f14, Fc234.f15, Fc234.f16, Fc234.f17, Fc234.f18, Fc234.f19, Fc234.f20, Fc234.f21, Fc234.f22, Fc234.f23, Fc234.f24, Fc234.f25, Fc234.f26, Fc234.f27, Fc234.f28, Fc234.f29, Fc234.f30, Fc234.f31, Fc234.f32, Fc234.f33, Fc234.f34, Fc234.f35, Fc234.f36, Fc234.f37, Fc234.f38, Fc234.f39, Fc234.f40, Fc234.f41, Fc234.f42, Fc234.f43, Fc234.f44, Fc234.f45, Fc234.f46, Fc234.f47, Fc234.f48, Fc234.f49, Fc234.f50, Fc234.f51]
  unfold deltaX
  ring

/-- `c234`'s root: `Fcert = 100 - delta`. -/
theorem Fcert_eq_c234 (x : Fin 6 → ℝ) : Fc234.Fcert x = 100 - deltaX 4 (x 1) (x 2) (x 3) 4 4 := by
  simp only [Fc234.Fcert, Fc234.f54, Fc234.f53, Fc234.f52, Fc234.f0]
  rw [h_delta_c234]
  ring

/-- `c234`: the delta disjunct is inside the frozen body. -/
theorem disj_c234 {x : Fin 6 → ℝ} (hx0 : ∀ i : Fin 6, 0 ≤ x i)
    (h : deltaX 4 (x 1) (x 2) (x 3) 4 4 < 100) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  rw [Kepler.Text.T11Branch755.r755Body_2_2_2_iff]
  refine Or.inr (Or.inr (Or.inl ?_))
  show yOfX (delta234x_t11 4 4 4) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) < 100
  unfold yOfX delta234x_t11
  simp only [sq_sqrt hx0]
  exact h

/-! ## `c126` -/

theorem h_delta_c126 (x : Fin 6 → ℝ) : Fc126.f51 x = deltaX (x 0) (x 1) 4 4 4 (x 5) := by
  simp only [Fc126.f0, Fc126.f1, Fc126.f2, Fc126.f3, Fc126.f4, Fc126.f5, Fc126.f6, Fc126.f7, Fc126.f8, Fc126.f9, Fc126.f10, Fc126.f11, Fc126.f12, Fc126.f13, Fc126.f14, Fc126.f15, Fc126.f16, Fc126.f17, Fc126.f18, Fc126.f19, Fc126.f20, Fc126.f21, Fc126.f22, Fc126.f23, Fc126.f24, Fc126.f25, Fc126.f26, Fc126.f27, Fc126.f28, Fc126.f29, Fc126.f30, Fc126.f31, Fc126.f32, Fc126.f33, Fc126.f34, Fc126.f35, Fc126.f36, Fc126.f37, Fc126.f38, Fc126.f39, Fc126.f40, Fc126.f41, Fc126.f42, Fc126.f43, Fc126.f44, Fc126.f45, Fc126.f46, Fc126.f47, Fc126.f48, Fc126.f49, Fc126.f50, Fc126.f51]
  unfold deltaX
  ring

/-- `c126`'s root: `Fcert = 100 - delta`. -/
theorem Fcert_eq_c126 (x : Fin 6 → ℝ) : Fc126.Fcert x = 100 - deltaX (x 0) (x 1) 4 4 4 (x 5) := by
  simp only [Fc126.Fcert, Fc126.f54, Fc126.f53, Fc126.f52, Fc126.f0]
  rw [h_delta_c126]
  ring

/-- `c126`: the delta disjunct is inside the frozen body. -/
theorem disj_c126 {x : Fin 6 → ℝ} (hx0 : ∀ i : Fin 6, 0 ≤ x i)
    (h : deltaX (x 0) (x 1) 4 4 4 (x 5) < 100) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  rw [Kepler.Text.T11Branch755.r755Body_2_2_2_iff]
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  show yOfX (delta126x_t11 4 4 4) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) < 100
  unfold yOfX delta126x_t11
  simp only [sq_sqrt hx0]
  exact h

/-! ## `c135` -/

theorem h_delta_c135 (x : Fin 6 → ℝ) : Fc135.f51 x = deltaX (x 0) 4 (x 2) 4 (x 4) 4 := by
  simp only [Fc135.f0, Fc135.f1, Fc135.f2, Fc135.f3, Fc135.f4, Fc135.f5, Fc135.f6, Fc135.f7, Fc135.f8, Fc135.f9, Fc135.f10, Fc135.f11, Fc135.f12, Fc135.f13, Fc135.f14, Fc135.f15, Fc135.f16, Fc135.f17, Fc135.f18, Fc135.f19, Fc135.f20, Fc135.f21, Fc135.f22, Fc135.f23, Fc135.f24, Fc135.f25, Fc135.f26, Fc135.f27, Fc135.f28, Fc135.f29, Fc135.f30, Fc135.f31, Fc135.f32, Fc135.f33, Fc135.f34, Fc135.f35, Fc135.f36, Fc135.f37, Fc135.f38, Fc135.f39, Fc135.f40, Fc135.f41, Fc135.f42, Fc135.f43, Fc135.f44, Fc135.f45, Fc135.f46, Fc135.f47, Fc135.f48, Fc135.f49, Fc135.f50, Fc135.f51]
  unfold deltaX
  ring

/-- `c135`'s root: `Fcert = 100 - delta`. -/
theorem Fcert_eq_c135 (x : Fin 6 → ℝ) : Fc135.Fcert x = 100 - deltaX (x 0) 4 (x 2) 4 (x 4) 4 := by
  simp only [Fc135.Fcert, Fc135.f54, Fc135.f53, Fc135.f52, Fc135.f0]
  rw [h_delta_c135]
  ring

/-- `c135`: the delta disjunct is inside the frozen body. -/
theorem disj_c135 {x : Fin 6 → ℝ} (hx0 : ∀ i : Fin 6, 0 ≤ x i)
    (h : deltaX (x 0) 4 (x 2) 4 (x 4) 4 < 100) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  rw [Kepler.Text.T11Branch755.r755Body_2_2_2_iff]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  show yOfX (delta135x_t11 4 4 4) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) < 100
  unfold yOfX delta135x_t11
  simp only [sq_sqrt hx0]
  exact h

/-! ## `s45` -/

/-- `s45`'s root: `Fcert = sqrt x3 - sqrt x5`. -/
theorem Fcert_eq_s45 (x : Fin 6 → ℝ) :
    Fs45.Fcert x = Real.sqrt (x 3) - Real.sqrt (x 5) := by
  simp only [Fs45.Fcert, Fs45.f6, Fs45.f5, Fs45.f4, Fs45.f3, Fs45.f2, Fs45.f1, Fs45.f0]
  ring

theorem disj_s45 {x : Fin 6 → ℝ} (h : Real.sqrt (x 5) < Real.sqrt (x 3)) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  rw [Kepler.Text.T11Branch755.r755Body_2_2_2_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-! ## `s56` -/

/-- `s56`'s root: `Fcert = sqrt x5 - sqrt x4`. -/
theorem Fcert_eq_s56 (x : Fin 6 → ℝ) :
    Fs56.Fcert x = Real.sqrt (x 5) - Real.sqrt (x 4) := by
  simp only [Fs56.Fcert, Fs56.f6, Fs56.f5, Fs56.f4, Fs56.f3, Fs56.f2, Fs56.f1, Fs56.f0]
  ring

theorem disj_s56 {x : Fin 6 → ℝ} (h : Real.sqrt (x 4) < Real.sqrt (x 5)) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  rw [Kepler.Text.T11Branch755.r755Body_2_2_2_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- `main`: certificate positivity is the main disjunct (needs `x > 0`, `deltaX > 0`). -/
theorem disj_main {x : Fin 6 → ℝ} (hp : ∀ i : Fin 6, 0 < x i)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (h : 0 < Fmain.Fcert x) : SB755.P x := by
  rw [Fmain_eq] at h
  exact disj_ok_main hp hd h

end

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
