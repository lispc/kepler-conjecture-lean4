/-
Kepler.Text.TaylorCert.TraceNeg — lane `taylor-cert-hmem-trace-w1` (2026-12-02).

**Positive semantic controls and structural negative controls for `traceCheck`.**

Positive controls (each `traceCheck = true` by kernel `decide`, then
`traceCheck_sound` gives the real interval on the box):

1. `(x+1)²` on `[0,1]` — a 4-node DAG with a *shared* child (`mul [2,2]`);
   conclusion `(x+1)² ∈ [1,4]`.
2. `1/x` on `[1,2]` — sign-definite reciprocal; conclusion `x⁻¹ ∈ [1/2,1]`.
3. `sqrt(x+1)` on `[0,1]` — endpoint-square rule; conclusion
   `√(x+1) ∈ [1,2]`.
4. `atan x` on `[0,1/2]` — `TraceAtan` rational bound; conclusion
   `atan x ∈ [0,1/2]`.

Negative controls (all `traceCheck = false` by `decide`): narrowed output
interval, reversed endpoints, child index out of bounds, self-reference
(cycle), arity 1 and arity 3 for a binary op, skipped child index, sqrt on a
negative interval, sqrt upper square too small, inv on an interval straddling
zero, forged `const` output, root index out of bounds, coordinate output
narrower than the box slice.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.TraceSound

namespace Kepler.Text.TaylorCert
namespace TraceNeg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-! ## Exact rational literals -/

def qz : QR := ⟨0, 0⟩
def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩
def q3 : QR := ⟨3, 0⟩
def q4 : QR := ⟨4, 0⟩
def q5 : QR := ⟨5, 0⟩
def q6 : QR := ⟨6, 0⟩
def qm1 : QR := ⟨-1, 0⟩
def qHalf : QR := ⟨1, 1⟩

theorem qz_toQ : qz.toQ = 0 := by norm_num [qz, QR.toQ]
theorem q1_toQ : q1.toQ = 1 := by norm_num [q1, QR.toQ]
theorem q2_toQ : q2.toQ = 2 := by norm_num [q2, QR.toQ]
theorem q4_toQ : q4.toQ = 4 := by norm_num [q4, QR.toQ]
theorem qHalf_toQ : qHalf.toQ = 1 / 2 := by norm_num [qHalf, QR.toQ]

/-! ## Boxes -/

def boxUnit : Box 1 := ⟨fun _ => qz, fun _ => q1⟩
def boxInv : Box 1 := ⟨fun _ => q1, fun _ => q2⟩
def boxAtan : Box 1 := ⟨fun _ => qz, fun _ => qHalf⟩

/-! ## Positive control 1: `(x+1)² ∈ [1,4]` on `[0,1]` (shared child) -/

def traceSq : Trace 1 where
  nodes := [
    ⟨.coord 0, [], ⟨qz, q1⟩⟩,
    ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 1], ⟨q1, q2⟩⟩,
    ⟨.mul, [2, 2], ⟨q1, q4⟩⟩]
  root := 3

theorem traceSq_check : traceCheck boxUnit traceSq = true := by decide

theorem sqSound : ∀ x ∈ boxUnit.toSet,
    (1 : ℝ) ≤ (x 0 + 1) * (x 0 + 1) ∧ (x 0 + 1) * (x 0 + 1) ≤ 4 := by
  intro x hx
  have h := traceCheck_sound traceSq_check x hx
  simpa [SemAt, traceSq, evalFrom, Node.sem, Trace.rootOut, Trace.ivs, QI.toQI,
    QInterval.mem, qz_toQ, q1_toQ, q4_toQ] using h

/-! ## Positive control 2: `x⁻¹ ∈ [1/2,1]` on `[1,2]` -/

def traceInv : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨q1, q2⟩⟩, ⟨.inv, [0], ⟨qHalf, q1⟩⟩]
  root := 1

theorem traceInv_check : traceCheck boxInv traceInv = true := by decide

theorem invSound : ∀ x ∈ boxInv.toSet, (1 / 2 : ℝ) ≤ (x 0)⁻¹ ∧ (x 0)⁻¹ ≤ 1 := by
  intro x hx
  have h := traceCheck_sound traceInv_check x hx
  simpa [SemAt, traceInv, evalFrom, Node.sem, Trace.rootOut, Trace.ivs, QI.toQI,
    QInterval.mem, q1_toQ, q2_toQ, qHalf_toQ] using h

/-! ## Positive control 3: `√(x+1) ∈ [1,2]` on `[0,1]` -/

def traceSqrt : Trace 1 where
  nodes := [
    ⟨.coord 0, [], ⟨qz, q1⟩⟩,
    ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 1], ⟨q1, q2⟩⟩,
    ⟨.sqrt, [2], ⟨q1, q2⟩⟩]
  root := 3

theorem traceSqrt_check : traceCheck boxUnit traceSqrt = true := by decide

theorem sqrtSound : ∀ x ∈ boxUnit.toSet,
    (1 : ℝ) ≤ Real.sqrt (x 0 + 1) ∧ Real.sqrt (x 0 + 1) ≤ 2 := by
  intro x hx
  have h := traceCheck_sound traceSqrt_check x hx
  simpa [SemAt, traceSqrt, evalFrom, Node.sem, Trace.rootOut, Trace.ivs, QI.toQI,
    QInterval.mem, qz_toQ, q1_toQ, q2_toQ] using h

/-! ## Positive control 4: `atan x ∈ [0,1/2]` on `[0,1/2]` -/

def traceAtan : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qz, qHalf⟩⟩, ⟨.atan, [0], ⟨qz, qHalf⟩⟩]
  root := 1

theorem traceAtan_check : traceCheck boxAtan traceAtan = true := by decide

theorem atanSound : ∀ x ∈ boxAtan.toSet,
    (0 : ℝ) ≤ Real.arctan (x 0) ∧ Real.arctan (x 0) ≤ 1 / 2 := by
  intro x hx
  have h := traceCheck_sound traceAtan_check x hx
  simpa [SemAt, traceAtan, evalFrom, Node.sem, Trace.rootOut, Trace.ivs, QI.toQI,
    QInterval.mem, qz_toQ, qHalf_toQ] using h

/-! ## Negative controls -/

/-- Output interval too narrow: the exact hull of `[1,2] * [1,2]` is `[1,4]`,
the declared `[1,3]` misses the upper endpoint. -/
def traceSqNarrow : Trace 1 where
  nodes := [
    ⟨.coord 0, [], ⟨qz, q1⟩⟩,
    ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 1], ⟨q1, q2⟩⟩,
    ⟨.mul, [2, 2], ⟨q1, q3⟩⟩]
  root := 3

theorem narrowMul_rejected : traceCheck boxUnit traceSqNarrow = false := by decide

/-- Reversed endpoints on the output interval. -/
def traceSqRev : Trace 1 where
  nodes := [
    ⟨.coord 0, [], ⟨qz, q1⟩⟩,
    ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 1], ⟨q1, q2⟩⟩,
    ⟨.mul, [2, 2], ⟨q4, q1⟩⟩]
  root := 3

theorem revMul_rejected : traceCheck boxUnit traceSqRev = false := by decide

/-- Child index out of bounds (`kids = [5]` with only two nodes). -/
def traceKidOOB : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qz, q1⟩⟩, ⟨.neg, [5], ⟨qm1, qz⟩⟩]
  root := 1

theorem kidOOB_rejected : traceCheck boxUnit traceKidOOB = false := by decide

/-- Self-reference (cycle): node 1 lists itself as a child. -/
def traceCycle : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qz, q1⟩⟩, ⟨.neg, [1], ⟨qm1, qz⟩⟩]
  root := 1

theorem cycle_rejected : traceCheck boxUnit traceCycle = false := by decide

/-- `add` with one child (arity mismatch). -/
def traceArity1 : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qz, q1⟩⟩, ⟨.add, [0], ⟨qz, q2⟩⟩]
  root := 1

theorem arity1_rejected : traceCheck boxUnit traceArity1 = false := by decide

/-- `add` with three children (arity mismatch). -/
def traceArity3 : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qz, q1⟩⟩, ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 1, 0], ⟨q1, q2⟩⟩]
  root := 2

theorem arity3_rejected : traceCheck boxUnit traceArity3 = false := by decide

/-- Skipped (forward) child index. -/
def traceSkip : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qz, q1⟩⟩, ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 3], ⟨q1, q2⟩⟩]
  root := 2

theorem skip_rejected : traceCheck boxUnit traceSkip = false := by decide

/-- `sqrt` on an interval whose lower endpoint is negative (domain guard). -/
def traceSqrtNeg : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qm1, q1⟩⟩, ⟨.sqrt, [0], ⟨qz, q1⟩⟩]
  root := 1

theorem sqrtNeg_rejected : traceCheck boxUnit traceSqrtNeg = false := by decide

/-- `sqrt` with too small an upper square: `√2 ≤ 1` is false. -/
def traceSqrtTight : Trace 1 where
  nodes := [
    ⟨.coord 0, [], ⟨qz, q1⟩⟩,
    ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [0, 1], ⟨q1, q2⟩⟩,
    ⟨.sqrt, [2], ⟨q1, q1⟩⟩]
  root := 3

theorem sqrtTight_rejected : traceCheck boxUnit traceSqrtTight = false := by decide

/-- `inv` on an interval straddling zero (no sign constraint). -/
def traceInvCross : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qm1, q1⟩⟩, ⟨.inv, [0], ⟨qm1, q1⟩⟩]
  root := 1

theorem invCross_rejected : traceCheck boxUnit traceInvCross = false := by decide

/-- Forged `const` output: `6 ∉ [5,5]`. -/
def traceConstForged : Trace 1 where
  nodes := [⟨.const q6, [], ⟨q5, q5⟩⟩]
  root := 0

theorem constForged_rejected : traceCheck boxUnit traceConstForged = false := by decide

/-- Root index out of bounds. -/
def traceRootOOB : Trace 1 where
  nodes := [⟨.const q1, [], ⟨q1, q1⟩⟩]
  root := 7

theorem rootOOB_rejected : traceCheck boxUnit traceRootOOB = false := by decide

/-- Coordinate output narrower than the box slice (`[1/2,1/2]` on `[0,1]`). -/
def traceCoordNarrow : Trace 1 where
  nodes := [⟨.coord 0, [], ⟨qHalf, qHalf⟩⟩]
  root := 0

theorem coordNarrow_rejected : traceCheck boxUnit traceCoordNarrow = false := by decide

/-! ## Axiom audit -/

#print axioms sqSound
#print axioms invSound
#print axioms sqrtSound
#print axioms atanSound
#print axioms narrowMul_rejected

end TraceNeg
end Kepler.Text.TaylorCert
