/-
Kepler.Text.TaylorCert.OxCse432Neg — lane `taylor-cert-ox736-integration-w1`.

**Negative controls for the 432-node packed Ox certificate.**

Four controls on the assembled certificate (each is a kernel `decide`, no
`axiom` / `sorry` / `native_decide`):

1. `neg_tag7_swap` — the per-cert tag-7 table with `A2`/`TWO_A1` swapped no
   longer matches the DAG's inline literals (the data invariant
   `nd.lit = dCst (table nd.a)` fails);
2. `neg_dag_node` — node 5's `mul` replaced by an out-of-range coordinate
   (`a = 7`): the packed rule rejects the node;
3. `neg_cycle` — node 5's second operand points at the future node 400: the
   operand-shape test rejects it;
4. `neg_box` — `lo_0` raised above `hi_0`: the box shape test rejects it.

Note: `pCheck` is the *recompute* checker (the certificate carries no hints),
so a wrong constant **value** is not by itself a `pCheck` failure — control 1
therefore targets the literal-table data invariant that the semantic
reduction consumes, not a checker rejection.
-/
import Kepler.Text.TaylorCert.OxCse432

namespace Kepler.Text.TaylorCert.OxCse432

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- **Negative 1 (tag-7 A2 wrong).**  The table with the two literals swapped
does not match the DAG: the literal data invariant fails. -/
def cseLitInvSwap (nd : NNode 6) : Bool :=
  if nd.op = 7 then
    (decide (nd.a = 1) && jetEqB nd.lit (dCst (n := 6) twoA1V)) ||
      (decide (nd.a = 2) && jetEqB nd.lit (dCst (n := 6) a2V))
  else true

theorem neg_tag7_swap : cseNodes.all cseLitInvSwap = false := by
  decide +kernel

/-- **Negative 2 (DAG node wrong).**  Node 5's `mul` replaced by an
out-of-range coordinate (`a = 7`): the packed rule rejects it. -/
def badNodeA : NNode 6 := ⟨1, 7, 0, dZero, dZero, dZero, dZero, 0, 0, dCst (n := 6) a2V⟩

theorem neg_dag_node :
    pCheck cseLit7P (cseWP { cseCert0 with nodes := cseNodes.set 5 badNodeA })
      { cseCert0 with nodes := cseNodes.set 5 badNodeA } = false := by
  decide +kernel

/-- **Negative 3 (index cycle).**  Node 5's second operand points at node 400
(a future node): the operand-shape test rejects it. -/
def badNodeB : NNode 6 := ⟨4, 4, 400, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩

theorem neg_cycle :
    pCheck cseLit7P (cseWP { cseCert0 with nodes := cseNodes.set 5 badNodeB })
      { cseCert0 with nodes := cseNodes.set 5 badNodeB } = false := by
  decide +kernel

/-- **Negative 4 (box wrong).**  `lo_0 = 3` is above `hi_0 = 63/25`: the box
shape test rejects it. -/
theorem neg_box :
    dBoxOK { cseCert0 with lo := fun i => if i = 0 then ⟨(3 : Int), 0⟩ else cseLeaf0Lo i } = false := by
  decide +kernel

#print axioms neg_tag7_swap
#print axioms neg_dag_node
#print axioms neg_cycle
#print axioms neg_box

end Kepler.Text.TaylorCert.OxCse432
