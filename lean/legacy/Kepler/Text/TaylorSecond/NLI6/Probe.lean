/-
Kepler.Text.TaylorSecond.NLI6.Probe — lane `nli-6d-lift-w1` (2026-11-29).

**Step 3c: a small end-to-end 6D certificate** (28 channels, `Fin 6`), decided
by the kernel, then closed through `checkNLI6_sound`:

    f(x) = sqrt(x₀ + x₁ + 1)   on the box `[0, 1/2]^6`

DAG (6 nodes, absolute operand indices):

| # | tag | node |
|---|---|---|
| 0 | 0 | `cst 1` |
| 1 | 1 | `coord 0` |
| 2 | 1 | `coord 1` |
| 3 | 2 | `add 0 1`  (= x₀ + 1) |
| 4 | 2 | `add 3 2`  (= x₀ + x₁ + 1) |
| 5 | 6 | `sqrt 4` with V1 = V2 = `[1,2]` |

The box is `[0,1/2]^6` with centre `1/4` and widths `1/4`, so the child's
inflation box is `[1,2]` (positive, as `dSqrtOK` on the `dVB` channel requires)
and the root's slack is `1 - 9/32 > 0`.  `badCert` is the negative control: the
same DAG with `V1 = [1,1]`, which must **fail** the square bracket (since
`x₀+x₁+1` reaches `3/2 > 1`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sound

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Probe6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dOne dZero dRat)

set_option autoImplicit false

/-! ## The toy certificate -/

/-- Six nodes: `cst 1`, `coord 0`, `coord 1`, `add 0 1`, `add 3 2`, `sqrt 4`. -/
def toyCert : NLICert6 where
  lo := fun _ => ⟨0, 0⟩          -- 0
  hi := fun _ => ⟨1, 1⟩          -- 1/2
  cq := fun _ => ⟨1, 3⟩          -- 1/4
  wq := fun _ => ⟨1, 3⟩          -- 1/4
  nodes := [
    ⟨0, 0, 0, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨1, 0, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨1, 1, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨2, 0, 1, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨2, 3, 2, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨6, 4, 0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, 0, 0, dRat (n := 6) dZero⟩
  ]

/-- The negative control: same DAG, but the `sqrt` bracket `V1 = [1,1]` misses
`sqrt (3/2)`, and the `dVB` bracket `V2 = [1,1]` misses `sqrt 2`. -/
def badCert : NLICert6 where
  lo := fun _ => ⟨0, 0⟩
  hi := fun _ => ⟨1, 1⟩
  cq := fun _ => ⟨1, 3⟩
  wq := fun _ => ⟨1, 3⟩
  nodes := [
    ⟨0, 0, 0, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨1, 0, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨1, 1, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨2, 0, 1, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨2, 3, 2, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0, dRat (n := 6) dZero⟩,
    ⟨6, 4, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, dRat (n := 6) dZero⟩
  ]

/-- Shape precondition used by the toy instance: known tags `0`–`6`. -/
def toyPre (nd : NNode 6) : Bool := nodeOK nd && decide (nd.op ≤ 6)

/-- The toy box `[0, 1/2]^6`. -/
noncomputable def toyBox : Set (Fin 6 → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2}

noncomputable def toyC : Fin 6 → ℝ := fun _ => 1 / 4

def toyWQ : Fin 6 → ℚ := fun _ => 1 / 4

/-- Semantic context of the toy certificate. -/
noncomputable def toyCtx : NLCtx toyCert where
  D := toyBox
  c := toyC
  wQ := toyWQ
  hc := by
    simp only [toyBox]
    intro i
    have hc' : toyC i = 1 / 4 := rfl
    rw [hc']
    exact ⟨by norm_num, by norm_num⟩
  hcdef := by
    funext k
    simp only [toyC]
    norm_num [toyCert, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  hW := by
    intro k
    norm_num [toyCert, toyWQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  hconv := by
    intro x hx t ht
    simp only [toyBox] at hx ⊢
    intro i
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1 : 0 ≤ x i := (hx i).1
    have h2 : x i ≤ 1 / 2 := (hx i).2
    have key : 1 / 4 + t * (x i - 1 / 4) = (1 - t) * (1 / 4) + t * x i := by ring
    have h1t : (0 : ℝ) ≤ 1 - t := by linarith
    simp only [toyC]
    rw [key]
    constructor
    · nlinarith [mul_nonneg h1t (by norm_num : (0:ℝ) ≤ 1/4), mul_nonneg ht0 h1]
    · nlinarith [mul_le_mul_of_nonneg_left (by norm_num : (1/4:ℝ) ≤ 1/2) h1t,
        mul_le_mul_of_nonneg_left h2 ht0]
  hw := by
    intro x hx i
    simp only [toyBox] at hx
    have h1 : 0 ≤ x i := (hx i).1
    have h2 : x i ≤ 1 / 2 := (hx i).2
    have h3 : |x i - 1 / 4| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith
    have hc : toyC i = 1 / 4 := rfl
    have hw' : ((toyWQ i : ℚ) : ℝ) = 1 / 4 := by norm_num [toyWQ]
    rw [hc, hw']
    exact h3

/-- Per-node step soundness for the toy certificate. -/
theorem toyHstep :
    ∀ (prev : List (SJet toyCtx.D toyCtx.c toyCtx.wQ)) (nd : NNode 6) (X : Jet 6),
      toyPre nd = true → evalStep toyCert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep toyCert toyCtx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  have h1 := Bool.and_eq_true_iff.mp hpre
  exact stdStep_sound toyCert toyCtx prev nd X h1.1 (of_decide_eq_true h1.2) h

/-! ## The kernel decisions (one per certificate) -/

/-- **The 6D decide**: the six-node, 28-channel certificate passes the kernel
checker under default limits. -/
theorem toyCheck : checkNLI6 toyPre toyCert = true := by decide +kernel

/-- **Negative control**: the bracket-deficient certificate is rejected. -/
theorem badCheck : checkNLI6 toyPre badCert = false := by decide +kernel

/-! ## End-to-end soundness -/

/-- **`checkNLI6_sound` applied end-to-end**: `sqrt(x₀+x₁+1) > 0` on `[0,1/2]^6`. -/
theorem toyPos :
    ∀ x ∈ toyCtx.D, 0 < (sRoot toyCert toyCtx (stdStep toyCert toyCtx)).f x :=
  checkNLI6_sound toyPre toyCert toyCtx (stdStep toyCert toyCtx) toyHstep toyCheck

/-! ## Axiom audit -/

#print axioms toyCheck
#print axioms badCheck
#print axioms toyPos

end Probe6
end NLI6
end Kepler.Text.TaylorSecond
