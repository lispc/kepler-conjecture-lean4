/-
Kepler.Text.TaylorCert.PackedT11Neg — lane `packed-t11-probe-w1` (2026-12-03).

**Negative controls for the packed T11 `1_1_1` acceptance.**

All controls are kernel-decided rejections (`= false` or `¬`):

1. `negLit7WrongTable` — the wrong tag-`7` table (`a = 1` mapped to the
   packed `π` bracket instead of the packed `const1` bracket) is **not
   dominated** by the leaf's true literal: `coversJet` fails;
2. `negIndexFwd` — node 5's operand index replaced by a forward index (the
   packed shape guard `pKidsOK` rejects it);
3. `negCoordOOB` — the tag-`1` coordinate node 6 with `a = 6` (outside
   `Fin 6`; `pRuleWith` returns `none`);
4. `negRevPackedInterval` — a packed `π` interval with its endpoints
   reversed fails `covers` against the exact `π` literal (the "reversed
   interval" control).  Note `pCheck` never reads `cert.lo`/`cert.hi`; the
   certificate box enters the statement only through `nliBox`/`nliData`, and
   the landed `Leaf0.cq_low/cq_high/w_ge_lo/w_ge_hi` are the adapter's box
   obligations;
5. `negZeroWidthBridge` — the zero width vector does not dominate the leaf's
   widths, so the weight bridge `hW` of `coversJet_pMulJet` fails (the
   checker alone would not catch it: `pCheck` does not validate `wp`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedT11

namespace Kepler.Text.TaylorCert
namespace PackedT11Neg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dCst)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## 1. Wrong tag-7 table (`a = 1` is `π`, not `const1`) -/

/-- The packed `π` bracket does **not** contain the exact `const1` literal:
the wrong tag-`7` table cannot be dominated. -/
theorem negLit7WrongTable :
    coversJet (packJet (NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))).toJet
      (NLI6.dCst (n := 6) (const1V : QI)) = false := by
  decide +kernel

/-- The leaf's own `a = 1` tag-`7` node (DAG index 126, `const1Lit`): the
true table returns the `const1` bracket, which the packed `π` bracket above
does not contain. -/
def tag7Const1Node : NNode 6 := NliT11.cert.nodes.get ⟨126, by decide⟩

/-- The leaf's true tag-`7` table at the `a = 1` node is the `const1`
bracket, so the wrong table is rejected by the guard. -/
theorem t11Lit7_a1_is_const1 :
    NliT11.t11Lit7 tag7Const1Node = some (NLI6.dCst (n := 6) (const1V : QI)) := rfl

/-! ## 2. Forward operand index -/

/-- Node 5 with a forward operand index. -/
def node5bad : NNode 6 :=
  { (NliT11.cert.nodes.get ⟨5, by decide⟩) with a := 10 }

/-- The DAG with node 5's operand replaced. -/
def certIdx : NLICert 6 := { NliT11.cert with nodes := NliT11.cert.nodes.set 5 node5bad }

/-- **A forward operand index is rejected by the packed shape guard.** -/
theorem negIndexFwd : pCheck PackedT11.t11Lit7P PackedT11.t11WP certIdx = false := by
  decide +kernel

/-! ## 3. Coordinate index out of bounds -/

/-- Node 6 (tag `1`, coordinate `1`) with `a = 6`. -/
def node6bad : NNode 6 :=
  { (NliT11.cert.nodes.get ⟨6, by decide⟩) with a := 6 }

/-- The DAG with node 6's coordinate index outside `Fin 6`. -/
def certCoord : NLICert 6 := { NliT11.cert with nodes := NliT11.cert.nodes.set 6 node6bad }

/-- **A coordinate index outside `Fin 6` is rejected (`pRuleWith` = `none`).** -/
theorem negCoordOOB : pCheck PackedT11.t11Lit7P PackedT11.t11WP certCoord = false := by
  decide +kernel

/-! ## 4. Reversed packed interval -/

/-- Swap the endpoints of a packed interval. -/
def revPQI (I : PQI) : PQI := ⟨I.hi, I.lo⟩

/-- **A reversed packed `π` interval does not contain the exact `π`
literal.** -/
theorem negRevPackedInterval :
    covers (revPQI (packJet (NLI6.dCst (n := 6)
        (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))).v).toQI
      (NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)).v = false := by
  decide +kernel

/-! ## 4b. Reversed certificate box breaks the context obligation -/

/-- Reversing the certificate box (`lo := hi`) makes the low endpoint exceed
the centre, so the `mkCtx` obligation `lo ≤ cq` fails on coordinate `0`
(`pCheck` itself never reads `lo`/`hi`; the box enters through
`nliBox`/`ValidA` and the landed `Leaf0.cq_low/cq_high` adapter facts). -/
theorem negRevBox :
    ¬ ((NliT11.cert.hi 0).toQ ≤ (NliT11.cert.cq 0).toQ) := by
  decide +kernel

/-! ## 5. Zero width does not dominate the leaf's widths -/

/-- **The zero width vector fails the weight bridge** (`w ≤ wp`), so the
packed `dMul` domination `coversJet_pMulJet` does not apply. -/
theorem negZeroWidthBridge : ¬ ((NliT11.cert.wq 0).toQ ≤ (⟨0⟩ : PInt).toQ) := by
  decide +kernel

#print axioms negLit7WrongTable
#print axioms t11Lit7_a1_is_const1
#print axioms negIndexFwd
#print axioms negCoordOOB
#print axioms negRevPackedInterval
#print axioms negRevBox
#print axioms negZeroWidthBridge

end

end PackedT11Neg
end Kepler.Text.TaylorCert
