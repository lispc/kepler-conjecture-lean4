/-
Lane `tag11-halfatn-packed-w1` — synthetic controls for the tight tag-11 rule.

The landed `NliUnifiedToy` 6-node DAG (`x0 ∈ [2,3]`, `|x0| > 1/2`):

* `boundaryFallback` — `pCheckXT` accepts: the tight guard is out of range, the
  delegated exact `dAtanWide` fallback covers the node;
* `negTightGuard` — the tight-only checker rejects (the guard boundary is
  enforced);
* `negIndex` — a tag-11 operand index out of range rejects;
* `tightToy` — on the rescaled box `x0 ∈ [1/10, 1/5]` the tight-only checker
  accepts (the packed Taylor branch fires).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.ToyPackedWide
import Kepler.Text.TaylorCert.PackedRuleXTight

namespace Kepler.Text.TaylorCert
namespace ToyTight

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.ToyPackedWide (toyWP toyLit7P)
open Kepler.Text.TaylorCert.NliUnifiedToy (cert)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-- `|x0| = 5/2 > 1/2`: the tight guard is out of range and the delegated
fallback accepts. -/
theorem boundaryFallback : pCheckXT toyLit7P toyWP cert = true := by
  decide +kernel

/-- The tight-only checker rejects the same certificate (guard enforced). -/
theorem negTightGuard : pCheckXTNo toyLit7P toyWP cert = false := by
  decide +kernel

/-- A tag-11 operand index out of range rejects. -/
def badNodes : List (NNode 6) :=
  ((List.range cert.nodes.length).zip cert.nodes).map (fun (i, nd) =>
    if i = 1 then { nd with a := 99 } else nd)

def badCert : NLICert 6 := { cert with nodes := badNodes }

theorem negIndex : pCheckXT toyLit7P toyWP badCert = false := by
  decide +kernel

/-- The rescaled toy box `x0 ∈ [1/10, 1/5]` (`|x0| ≤ 1/2`, positive): the
tight-only checker accepts. -/
def smallCert : NLICert 6 :=
  { cert with
    lo := ![⟨(1 : Int), 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    hi := ![⟨(1 : Int), 4⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    cq := ![⟨(3 : Int), 19⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩],
    wq := ![⟨(1 : Int), 19⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] }

theorem tightToy : pCheckXTNo toyLit7P toyWP smallCert = true := by
  decide +kernel

#print axioms boundaryFallback
#print axioms negTightGuard
#print axioms negIndex
#print axioms tightToy

end ToyTight
end Kepler.Text.TaylorCert
