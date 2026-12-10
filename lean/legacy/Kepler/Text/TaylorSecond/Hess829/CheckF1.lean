/-
Kepler.Text.TaylorSecond.Hess829.CheckF1 — lane `829-f1-checker-w1` (2026-12-04).

The f1 leaf checker of the 829 channel (x-space branch).  The numeric engine
(`829-sparse-hessian-w1/scripts/f829.py`) closes a leaf by `f1_hi < 0` for

    f1 = 4·x₁·Δ − 0.833·Δ₄²            (F1AST = sub(mul(mul(N 4) XV[0]) DELTA)
                                        (mul(N(F 833 1000)) (mul D4 D4)))

with `DELTA = deltaX_tm(XV)` (Cayley Δ, `Tables.deltaT`) and
`D4 = deltaX4_tm(XV)` (base rotation, `Tables.d4T 0`).  The table support and
coefficients of both atoms are term-by-term identical to the engine's
(`PLAN.md` §已核实事实; `scripts/f1mirror.py compare`).

Checker shape (the prescribed Taylor-1 interval form):

    D  = pevT1 bx deltaT            -- Δ enclosure
    D4 = pevT1 bx (d4T 0)           -- Δ₄ enclosure
    X1 = [lo 0, hi 0]               -- x₁
    v  = 4·X1·D − (833/1000)·(D4·D4)
    some v  iff  v.hi < 0

Soundness `checkF1_sound`: `pevT1_sound` (fuel-3 Taylor-1 ∩ monomial IA,
`PolyEnc.lean`) for the two atoms, then the four interval-op `mem` lemmas
(`Ival.lean`) and the outward-rounding `QR.lt` spec.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.HEval
import Kepler.Text.TaylorSecond.Hess829.Identities

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false

/-- The f1 branch (x-space): `4·x₁·Δ − 0.833·Δ₄²` (engine `f829.F1AST`). -/
noncomputable def f1F (x : Fin 6 → ℝ) : ℝ :=
  4 * x 0 * Df x - (833 / 1000) * (d4f 0 x) ^ 2

/-- The f1 leaf checker over a box: the two atom enclosures by `pevT1`
(Taylor-1 ∩ monomial IA), the interval expression composed with the rounded
interval ops, accept iff the upper endpoint is negative. -/
def checkF1 (bx : QBox) : Option QI :=
  let D := pevT1 bx deltaT
  let D4 := pevT1 bx (d4T 0)
  let X1 : QI := ⟨bx.lo 0, bx.hi 0⟩
  let v := qsub (qmul (qmul (qconst (⟨4, 0⟩ : QR)) X1) D)
    (qmul (qconst (qrat ((833 : ℚ) / 1000))) (qmul D4 D4))
  if v.hi.lt ⟨0, 0⟩ then some v else none

/-- **Soundness of the f1 checker**: if `checkF1` accepts a box with positive
coordinates, then `f1 < 0` on the whole box. -/
theorem checkF1_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (v : QI) (h : checkF1 bx = some v) :
    ∀ x ∈ bx.set, f1F x < 0 := by
  intro x hx
  -- atom enclosures
  have hD : (pevT1 bx deltaT).toQI.mem (Df x) :=
    pevT1_sound bx hpos hne deltaT hx
  have hD4 : (pevT1 bx (d4T 0)).toQI.mem (d4f 0 x) :=
    pevT1_sound bx hpos hne (d4T 0) hx
  have hX : (⟨bx.lo 0, bx.hi 0⟩ : QI).toQI.mem (x 0) := hx 0
  -- the constant 4
  have h4 : ((qconst (⟨4, 0⟩ : QR)).toQI).mem (4 : ℝ) := by
    have h := mem_qconst (⟨4, 0⟩ : QR)
    have h1 : (((⟨4, 0⟩ : QR).toQ : ℚ) : ℝ) = (4 : ℝ) := by norm_num [QR.toQ]
    rwa [h1] at h
  -- 4·x₁·Δ
  have hm1 : (qmul (qmul (qconst (⟨4, 0⟩ : QR)) ⟨bx.lo 0, bx.hi 0⟩)
      (pevT1 bx deltaT)).toQI.mem (4 * x 0 * Df x) :=
    mem_qmul (mem_qmul h4 hX) hD
  -- (833/1000)·Δ₄²
  have h833 : ((qconst (qrat ((833 : ℚ) / 1000))).toQI).mem ((833 : ℝ) / 1000) := by
    have h := mem_qrat ((833 : ℚ) / 1000)
    have h1 : ((((833 : ℚ) / 1000 : ℚ) : ℝ)) = ((833 : ℝ) / 1000) := by norm_num
    rwa [h1] at h
  have hm2 : (qmul (qconst (qrat ((833 : ℚ) / 1000)))
      (qmul (pevT1 bx (d4T 0)) (pevT1 bx (d4T 0)))).toQI.mem
      ((833 : ℝ) / 1000 * (d4f 0 x * d4f 0 x)) :=
    mem_qmul h833 (mem_qmul hD4 hD4)
  -- the check
  simp only [checkF1] at h
  split at h
  · rename_i hlt
    obtain rfl := Option.some_injective _ h
    have hv : (qsub (qmul (qmul (qconst (⟨4, 0⟩ : QR)) ⟨bx.lo 0, bx.hi 0⟩)
        (pevT1 bx deltaT))
        (qmul (qconst (qrat ((833 : ℚ) / 1000)))
          (qmul (pevT1 bx (d4T 0)) (pevT1 bx (d4T 0))))).toQI.mem
        (4 * x 0 * Df x - (833 : ℝ) / 1000 * (d4f 0 x * d4f 0 x)) :=
      mem_qsub hm1 hm2
    have hhi : ((((qsub (qmul (qmul (qconst (⟨4, 0⟩ : QR)) ⟨bx.lo 0, bx.hi 0⟩)
        (pevT1 bx deltaT))
        (qmul (qconst (qrat ((833 : ℚ) / 1000)))
          (qmul (pevT1 bx (d4T 0)) (pevT1 bx (d4T 0))))).hi.toQ : ℚ)) : ℝ) < 0 := by
      have h1 := (toQ_lt _ _).mp hlt
      rw [show ((⟨0, 0⟩ : QR).toQ) = (0 : ℚ) by norm_num [QR.toQ]] at h1
      exact_mod_cast h1
    have hf1 : f1F x
        = 4 * x 0 * Df x - (833 : ℝ) / 1000 * (d4f 0 x * d4f 0 x) := by
      rw [f1F, pow_two]
    have hvhi : 4 * x 0 * Df x - (833 : ℝ) / 1000 * (d4f 0 x * d4f 0 x)
        ≤ ((((qsub (qmul (qmul (qconst (⟨4, 0⟩ : QR)) ⟨bx.lo 0, bx.hi 0⟩)
            (pevT1 bx deltaT))
            (qmul (qconst (qrat ((833 : ℚ) / 1000)))
              (qmul (pevT1 bx (d4T 0)) (pevT1 bx (d4T 0))))).hi.toQ : ℚ)) : ℝ) := hv.2
    rw [hf1]
    linarith
  · exact absurd h (by simp)

#print axioms checkF1_sound

end Hess829
end Kepler.Text.TaylorSecond
