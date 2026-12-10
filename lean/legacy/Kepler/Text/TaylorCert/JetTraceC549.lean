/-
Kepler.Text.TaylorCert.JetTraceC549 — lane `taylor-cert-jet-trace-w1` (2026-12-02).

**The S2 (whole-box) Jet checker on the C549 93-node DAG.**

Two measured facts, both kernel-decided:

* `c549Box` (the leaf box `[4, 11469/2500]^6`): the interval fold **fails at
  node 82 (the `sqrt` node)** — `c549BoxFails`, with prefixes 82/83 isolating
  the failure.  The cause is interval dependency loss, not rounding: the value
  channel of node 19 (a sum of two opposite-signed products) is `0 ± 20.18`
  where the exact value is `0`, and the widths then grow through the product
  chain to `≈ 1.1e6` at node 81 (exact value `≈ 2719`); the `sqrt` square
  bracket `p2/p3` (`p2² ≈ 1776 ≤ A.v.lo`) can then not be met.
* `pointBox` (the degenerate box at the leaf centre): the same fold
  **succeeds on all 93 nodes**, the checker accepts the certificate, and the
  root's `(v,g,e)` encloses the trace function's jet at the centre (all 21
  lower-triangular Hessian entries).

So the 21-channel checker is exercised end-to-end on the real C549 DAG; the
*whole-box* instance is blocked by the value-channel blowup — a quantitative
confirmation that the kit's "point value + derivative inflation" channel
semantics is not replaceable by plain whole-box interval propagation.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` is
elaboration-only (kernel decisions over 93 nodes).
-/
import Kepler.Text.TaylorCert.JetTraceCheck
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI0

namespace Kepler.Text.TaylorCert
namespace JetTraceC549

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.C549NLI0
open Kepler.Text.TaylorCert.JetTrace
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)

set_option autoImplicit false
set_option maxRecDepth 8000

/-! ## The leaf box and the centre point -/

/-- The leaf box `[4, 11469/2500]^6` as a `TaylorCert.Box`. -/
def c549Box : Box 6 := ⟨c549Lo, c549Hi⟩

/-- The degenerate box at the leaf centre `21469/5000`. -/
def pointBox : Box 6 := ⟨c549Cq, c549Cq⟩

/-- The S2 certificate fold on the leaf box. -/
def c549Hints : Option (List (JetQI 6)) := jEvalOpt c549Box [] c549Cert.nodes

/-- The S2 certificate fold on the centre point. -/
def pointHints : Option (List (JetQI 6)) := jEvalOpt pointBox [] c549Cert.nodes

/-! ## Whole-box failure (kernel-decided) -/

/-- The S2 fold fails on the leaf box. -/
theorem c549BoxFails : c549Hints.isSome = false := by decide +kernel

/-- The prefix through node 81 (the future `sqrt` argument) still succeeds. -/
theorem c549BoxFailsAt82 :
    (jEvalOpt c549Box [] (c549Cert.nodes.take 82)).isSome = true := by decide +kernel

/-- Prefix length 83 fails: the first failing node is index 82 (`sqrt`). -/
theorem c549BoxFailsAt83 :
    (jEvalOpt c549Box [] (c549Cert.nodes.take 83)).isSome = false := by decide +kernel

/-! ## Point-box success (kernel-decided) -/

theorem c549PointSome : pointHints.isSome = true := by decide +kernel

/-- The certificate exists as a list. -/
theorem c549PointHintsEq : ∃ l : List (JetQI 6), pointHints = some l := by
  have hs : pointHints.isSome = true := c549PointSome
  cases h : pointHints with
  | none => rw [h] at hs; simp at hs
  | some l => exact ⟨l, rfl⟩

/-- **The checker accepts the whole 93-node C549 DAG at the centre point.** -/
theorem c549PointCheck : ∃ l : List (JetQI 6),
    jcheckNodes pointBox [] c549Cert.nodes l = true := by
  obtain ⟨l, hl⟩ := c549PointHintsEq
  exact ⟨l, jcheck_jEval pointBox c549Cert.nodes [] l hl⟩

/-- **The root interval encloses the trace function's jet at the centre**
(all 21 lower-triangular Hessian entries included). -/
theorem c549PointEncl : ∃ l : List (JetQI 6),
    Encl pointBox (l.getD 92 (JetQI.zero 6))
      ((jfnAll [] c549Cert.nodes).getD 92 (fun _ => 0)) := by
  obtain ⟨l, hl⟩ := c549PointHintsEq
  exact ⟨l, jetTraceCheck_node_sound (jcheck_jEval pointBox c549Cert.nodes [] l hl) 92
    (by decide)⟩

/-- The certified point Hessian (all 21 lower-triangular entries), extracted. -/
theorem c549PointHmem :
    ∃ l : List (JetQI 6), ∀ i j (hij : j ≤ i),
      ((l.getD 92 (JetQI.zero 6)).e i j).toQI.mem
        (partial2 j i ((jfnAll [] c549Cert.nodes).getD 92 (fun _ => 0)) cC) := by
  obtain ⟨l, hl⟩ := c549PointEncl
  exact ⟨l, fun i j hij => hl.e_mem i j hij cC (fun i => ⟨le_rfl, le_rfl⟩)⟩

#print axioms c549BoxFails
#print axioms c549BoxFailsAt82
#print axioms c549BoxFailsAt83
#print axioms c549PointSome
#print axioms c549PointCheck
#print axioms c549PointEncl
#print axioms c549PointHmem

end JetTraceC549
end Kepler.Text.TaylorCert
