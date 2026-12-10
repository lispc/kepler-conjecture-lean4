/-
Kepler.Text.TaylorSecond.Hess829.RootBridge — lane `829-root-bridge-w1` (2026-12-04).

The x-space ↔ y-space root bridge for `lpIneqStatement_099` (`8293089898`):
the statement-side SphereKit objects (`deltaX`, `deltaX4`, `dihY`, `taum`,
`x1DeltaX`, `delta4SquaredX`) against the Hess829 semantic channel
(`Df`, `d4f`, `dihF`, `rhoF`, `f1F`, `f2F`), at the squared-length substitution
`x = sq y` (`x k = y k * y k`).

Layers (construction map: `829-root-bridge-scout-w1/ROOT-BRIDGE-MAP.md`):
* L1 `eval_deltaT` / `eval_d4T` / `deltaX_perm` / `dihF_sq` — table ↔ SphereKit
  polynomial alignment and the dihedral-angle bridge (needs only `GoodAt`:
  `Δ > 0` and the axis coordinate positive; `atn2` right-half-plane branch);
* L2 `rhoF_sq` — the `rho` rescaling identity (`y > 0`);
* L3 `const1r_eq_const1` — `HOL26.const1r = Kepler.Text.const1`;
* L5 `f1F_sq` / `f1_bridge` — the f1 polynomial bridge (pure algebra);
* L6 `f2F_sq` / `f2_bridge` — the f2 root identity `f2F (sq y) = −taum − 0.026`
  (`GoodAll` guard; `y0,y1,y2 > 0` for the `rho` square roots);
* L7 `rootBox829` / `sq_mem_rootBox829` — statement box → root box;
* L8 `Cover829` — the cover payload (`f1F < 0 ∨ (f2F < 0 ∧ GoodAll)`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.  `set_option
maxRecDepth` on the polynomial rings is an elaborator resource knob only.
-/
import Kepler.Text.TaylorSecond.Hess829.F2
import Kepler.Text.TaylorSecond.Hess829.CheckF1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.IneqClosureDefs

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (atn2_eq_arctan const1_eq_arctan)

set_option autoImplicit false

/-- The y → x squared-length substitution `x k = y k * y k`. -/
def sq (y : Fin 6 → ℝ) : Fin 6 → ℝ := fun k => y k * y k

/-! ## L1a/L1b/L1c — polynomial tables ↔ SphereKit -/

set_option maxRecDepth 8000 in
/-- **L1a**: the Cayley-Δ table `deltaT` evaluated at `x` is `deltaX x0..x5`. -/
theorem eval_deltaT (x : Fin 6 → ℝ) :
    Poly6.eval deltaT x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [Poly6.eval, deltaT, deltaX, mval, e6, qR, QR.toQ]
  ring

set_option maxRecDepth 8000 in
/-- **L1b**: `Δ₄` of rotation `i` (table `d4T i`) is `deltaX4` on the rotation's
slot order `(ax i, slotY2 i, slotY3 i, slotP i, slotQ1 i, slotQ2 i)`. -/
theorem eval_d4T (i : Fin 3) (x : Fin 6 → ℝ) :
    Poly6.eval (d4T i) x =
      deltaX4 (x (ax i)) (x (slotY2 i)) (x (slotY3 i))
        (x (slotP i)) (x (slotQ1 i)) (x (slotQ2 i)) := by
  fin_cases i <;>
    simp [Poly6.eval, d4T, d4T0, d4T1, d4T2, ax, slotY2, slotY3, slotP,
      slotQ1, slotQ2, deltaX4, mval, e6, qR, QR.toQ] <;>
    ring

set_option maxRecDepth 8000 in
/-- **L1c**: `deltaX` is invariant under the three rotation permutations
(`σ_0 = id`; `σ_1 = (2,3,1,5,6,4)`, `σ_2 = (3,1,2,6,4,5)` in 1-based slots). -/
theorem deltaX_perm (i : Fin 3) (x : Fin 6 → ℝ) :
    deltaX (x (ax i)) (x (slotY2 i)) (x (slotY3 i))
      (x (slotP i)) (x (slotQ1 i)) (x (slotQ2 i))
      = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  fin_cases i <;>
    simp [ax, slotY2, slotY3, slotP, slotQ1, slotQ2, deltaX] <;>
    ring

/-! ## L1d — dihedral alignment -/

set_option maxRecDepth 8000 in
/-- **L1d**: the semantic dihedral angle `dihF i` at squared lengths equals the
SphereKit `dihY` at the rotation's slot order.  Domain: only `GoodAt i (sq y)`
(`Δ > 0` and the axis coordinate positive) — no `d4² < P` side condition
(the `atn2` right-half-plane branch is unconditional for `0 < √P`). -/
theorem dihF_sq (i : Fin 3) (y : Fin 6 → ℝ) (h : GoodAt i (sq y)) :
    dihF i (sq y) =
      dihY (y (ax i)) (y (slotY2 i)) (y (slotY3 i))
        (y (slotP i)) (y (slotQ1 i)) (y (slotQ2 i)) := by
  have hD : Df (sq y) =
      deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
        (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    simpa only [Df, sq] using eval_deltaT (sq y)
  have hD4 : d4f i (sq y) =
      deltaX4 (y (ax i) * y (ax i)) (y (slotY2 i) * y (slotY2 i))
        (y (slotY3 i) * y (slotY3 i)) (y (slotP i) * y (slotP i))
        (y (slotQ1 i) * y (slotQ1 i)) (y (slotQ2 i) * y (slotQ2 i)) := by
    simpa only [d4f, sq] using eval_d4T i (sq y)
  have hDrot : deltaX (y (ax i) * y (ax i)) (y (slotY2 i) * y (slotY2 i))
      (y (slotY3 i) * y (slotY3 i)) (y (slotP i) * y (slotP i))
      (y (slotQ1 i) * y (slotQ1 i)) (y (slotQ2 i) * y (slotQ2 i))
      = deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
          (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    simpa only [sq] using deltaX_perm i (sq y)
  have hP : Pf i (sq y) =
      4 * (y (ax i) * y (ax i)) *
        deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
          (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    simp only [Pf, hD, sq]
  have hA : 0 < 4 * (y (ax i) * y (ax i)) *
      deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
        (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    rw [← hP]
    exact Pf_pos i (sq y) h
  rw [dihF, dihY, dihXf]
  rw [hD4, hDrot, hP]
  rw [atn2_eq_arctan (Real.sqrt_pos.mpr hA)]

/-! ## L2 — the rho rescaling identity -/

/-- **L2**: `rhoF (y²) = (1 + c1) − c1·ly y` for `y > 0`. -/
theorem rhoF_sq (y : ℝ) (hy : 0 < y) :
    rhoF (y * y) = (1 + HOL26.const1r) - HOL26.const1r * ly y := by
  have hsq : Real.sqrt (y * y) = y := Real.sqrt_mul_self (le_of_lt hy)
  unfold rhoF ly
  rw [hsq]
  norm_num
  ring

/-! ## L3 — `const1r = const1` -/

/-- **L3**: the `HOL26` constant `const1r = sol0r/π` equals the SphereKit
`const1 = solY 2 2 2 2 2 2 / π` (both reduce to `1/2 − 3·arctan(1/√8)/π`). -/
theorem const1r_eq_const1 : HOL26.const1r = const1 := by
  have hsol : HOL26.sol0r =
      Real.pi / 2 - 3 * Real.arctan ((Real.sqrt 8)⁻¹) := HOL26.sol0r_eq
  have hcon : const1 =
      1 / 2 - 3 * Real.arctan (1 / Real.sqrt 8) / Real.pi := const1_eq_arctan
  have hinv : ((Real.sqrt 8)⁻¹ : ℝ) = 1 / Real.sqrt 8 := (one_div _).symm
  unfold HOL26.const1r
  rw [hsol, hinv, hcon]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ## L5 — f1 alignment -/

set_option maxRecDepth 8000 in
/-- **L5**: `f1` at squared lengths is `4·x1DeltaX − (833/1000)·delta4SquaredX`
(pure algebra; no guard needed). -/
theorem f1F_sq (y : Fin 6 → ℝ) :
    f1F (sq y) =
      4 * ((y 0 * y 0) * deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
            (y 3 * y 3) (y 4 * y 4) (y 5 * y 5))
        - (833 / 1000) * (deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
            (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)) ^ 2 := by
  have hD : Df (sq y) =
      deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
        (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    simpa only [Df, sq] using eval_deltaT (sq y)
  have hD4 : d4f 0 (sq y) =
      deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
        (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    simpa only [d4f, sq, ax, slotY2, slotY3, slotP, slotQ1, slotQ2]
      using eval_d4T 0 (sq y)
  unfold f1F
  rw [hD, hD4]
  simp only [sq]
  ring

/-- **L5, statement form**: `4·x1DeltaY < 0.833·delta4SquaredY` (the first
disjunct of `lpIneqStatement_099`, in `yOfX` form) is `f1F (sq y) < 0`. -/
theorem f1_bridge (y : Fin 6 → ℝ) :
    (4 * yOfX x1DeltaX (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      < (0.833 : ℝ) * yOfX delta4SquaredX (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))
    ↔ f1F (sq y) < 0 := by
  rw [f1F_sq]
  unfold yOfX x1DeltaX delta4SquaredX
  have h833 : (0.833 : ℝ) = 833 / 1000 := by norm_num
  rw [h833]
  constructor <;> intro h <;> linarith

/-! ## L6 — f2 root identity -/

/-- **L6**: the semantic `f2F` at squared lengths is `−taum − 0.026`
(`GoodAll` gives the dihedral guard; `y0,y1,y2 > 0` the `rho` square roots). -/
theorem f2F_sq (y : Fin 6 → ℝ) (h : GoodAll (sq y))
    (hy0 : 0 < y 0) (hy1 : 0 < y 1) (hy2 : 0 < y 2) :
    f2F (sq y) = -(taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) - 0.026 := by
  have hr0 : rhoF ((sq y) 0) =
      (1 + HOL26.const1r) - HOL26.const1r * ly (y 0) := by
    simpa only [sq] using rhoF_sq (y 0) hy0
  have hr1 : rhoF ((sq y) 1) =
      (1 + HOL26.const1r) - HOL26.const1r * ly (y 1) := by
    simpa only [sq] using rhoF_sq (y 1) hy1
  have hr2 : rhoF ((sq y) 2) =
      (1 + HOL26.const1r) - HOL26.const1r * ly (y 2) := by
    simpa only [sq] using rhoF_sq (y 2) hy2
  have hd0 : dihF 0 (sq y) =
      dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := by
    simpa only [ax, slotY2, slotY3, slotP, slotQ1, slotQ2]
      using dihF_sq 0 y h.1.1
  have hd1 : dihF 1 (sq y) =
      dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) := by
    simpa only [ax, slotY2, slotY3, slotP, slotQ1, slotQ2]
      using dihF_sq 1 y h.2.1.1
  have hd2 : dihF 2 (sq y) =
      dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) := by
    simpa only [ax, slotY2, slotY3, slotP, slotQ1, slotQ2]
      using dihF_sq 2 y h.2.2.1
  unfold f2F
  rw [hr0, hr1, hr2, hd0, hd1, hd2, const1r_eq_const1]
  unfold taum solY lnazim
  ring

/-- **L6, statement form**: `f2F (sq y) < 0` ↔ `taum y > −0.026` (the second
disjunct of `lpIneqStatement_099`). -/
theorem f2_bridge (y : Fin 6 → ℝ) (h : GoodAll (sq y))
    (hy0 : 0 < y 0) (hy1 : 0 < y 1) (hy2 : 0 < y 2) :
    (f2F (sq y) < 0) ↔ taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > -0.026 := by
  rw [f2F_sq y h hy0 hy1 hy2]
  constructor <;> intro h' <;> linarith

/-! ## L7 — statement box → root box -/

/-- The x-space root box of `lpIneqStatement_099` (square image of the
statement y-box): `[4, 3969/625]^4 × [90601/10000, 1521/100] × [4, 3969/625]`
(coordinates 0..5; `3969/625 = 2.52²`, `90601/10000 = 3.01²`,
`1521/100 = 3.9²`). -/
def rootBox829 : QBox where
  lo := ![(⟨4, 0⟩ : QR), ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨90601, 9999⟩, ⟨4, 0⟩]
  hi := ![(⟨3969, 624⟩ : QR), ⟨3969, 624⟩, ⟨3969, 624⟩, ⟨3969, 624⟩,
    ⟨1521, 99⟩, ⟨3969, 624⟩]

/-- The common `[2, 2.52]` coordinate square bounds (`2.52² = 3969/625`). -/
private theorem sq_mem_252 {z : ℝ} (hl : 2 ≤ z) (hh : z ≤ 2.52) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 := by
  constructor
  · have hA : (0:ℝ) ≤ z - 2 := by linarith
    have hB : (0:ℝ) ≤ z + 2 := by linarith
    nlinarith [mul_nonneg hA hB]
  · have hA : (0:ℝ) ≤ 2.52 - z := by linarith
    have hB : (0:ℝ) ≤ 2.52 + z := by linarith
    nlinarith [mul_nonneg hA hB]

/-- The `[3.01, 3.9]` coordinate square bounds (`3.01² = 90601/10000`,
`3.9² = 1521/100`). -/
private theorem sq_mem_301_39 {z : ℝ} (hl : 3.01 ≤ z) (hh : z ≤ 3.9) :
    90601 / 10000 ≤ z * z ∧ z * z ≤ 1521 / 100 := by
  constructor
  · have hA : (0:ℝ) ≤ z - 3.01 := by linarith
    have hB : (0:ℝ) ≤ z + 3.01 := by linarith
    nlinarith [mul_nonneg hA hB]
  · have hA : (0:ℝ) ≤ 3.9 - z := by linarith
    have hB : (0:ℝ) ≤ 3.9 + z := by linarith
    nlinarith [mul_nonneg hA hB]

/-- **L7**: the six `lpIneqStatement_099` box hypotheses map the squared point
into `rootBox829`. -/
theorem sq_mem_rootBox829 {y : Fin 6 → ℝ}
    (h1 : (2 : ℝ) ≤ y 0 ∧ y 0 ≤ (2 : ℝ) * h0)
    (h2 : (2 : ℝ) ≤ y 1 ∧ y 1 ≤ (2 : ℝ) * h0)
    (h3 : (2 : ℝ) ≤ y 2 ∧ y 2 ≤ (2 : ℝ) * h0)
    (h4 : (2 : ℝ) ≤ y 3 ∧ y 3 ≤ (2 : ℝ) * h0)
    (h5 : (3.01 : ℝ) ≤ y 4 ∧ y 4 ≤ (3.9 : ℝ))
    (h6 : (2 : ℝ) ≤ y 5 ∧ y 5 ≤ (2 : ℝ) * h0) :
    sq y ∈ rootBox829.set := by
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hb1 : y 0 ≤ 2.52 := by linarith [h1.2, h2h0]
  have hb2 : y 1 ≤ 2.52 := by linarith [h2.2, h2h0]
  have hb3 : y 2 ≤ 2.52 := by linarith [h3.2, h2h0]
  have hb4 : y 3 ≤ 2.52 := by linarith [h4.2, h2h0]
  have hb6 : y 5 ≤ 2.52 := by linarith [h6.2, h2h0]
  intro j
  fin_cases j
  · simp only [rootBox829, QR.toQ, sq]
    norm_num
    exact sq_mem_252 h1.1 hb1
  · simp only [rootBox829, QR.toQ, sq]
    norm_num
    exact sq_mem_252 h2.1 hb2
  · simp only [rootBox829, QR.toQ, sq]
    norm_num
    exact sq_mem_252 h3.1 hb3
  · simp only [rootBox829, QR.toQ, sq]
    norm_num
    exact sq_mem_252 h4.1 hb4
  · simp only [rootBox829, QR.toQ, sq]
    norm_num
    exact sq_mem_301_39 h5.1 h5.2
  · simp only [rootBox829, QR.toQ, sq]
    norm_num
    exact sq_mem_252 h6.1 hb6

/-! ## L8 — the cover payload -/

/-- The cover payload of a leaf box for `lpIneqStatement_099`: either the f1
branch fires, or the f2 branch fires **and** the dihedral guard holds.  The
guard is not optional: the root box contains `Δ ≤ 0` points (the sub-0 guard
fails — `NegCtl.negctl_guard`), where `f2F` carries no `taum` meaning. -/
def Cover829 (x : Fin 6 → ℝ) : Prop :=
  f1F x < 0 ∨ (f2F x < 0 ∧ GoodAll x)

/-! ## Axiom audit -/

#print axioms eval_deltaT
#print axioms eval_d4T
#print axioms deltaX_perm
#print axioms dihF_sq
#print axioms rhoF_sq
#print axioms const1r_eq_const1
#print axioms f1F_sq
#print axioms f1_bridge
#print axioms f2F_sq
#print axioms f2_bridge
#print axioms sq_mem_rootBox829

end Hess829
end Kepler.Text.TaylorSecond
