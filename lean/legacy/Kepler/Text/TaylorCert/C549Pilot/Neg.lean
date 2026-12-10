/-
C549 shared-DAG pilot — **negative controls** (lane `c549-taylorcert-pilot-w1`,
2026-12-02).

Six kernel-checked rejections on the leaf-0 data:

* `badBox_rejected` — one box endpoint reversed (`lo₀ > hi₀`), exact checker;
* `badSqrt_rejected` — the single `sqrt` node's value bracket made empty
  (`U.lo > U.hi`), exact checker (the fold fails at node 82);
* `badSqrtPacked_rejected` — the same tampered leaf under the packed checker;
* `badPiNode_rejected` — a tag-7 node with a non-`π` literal fails `c549Pre`;
* `badLit7A1_rejected` — the packed tag-7 table rejects a selector `a ≠ 0`;
* `badCenter_rejected` / `badSlack_rejected` — `tmCheckA` rejects an
  out-of-box centre and a forged (negative) `f_int`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.C549Pilot.Leaf0
import Kepler.Text.TaylorCert.C549SharedPacked

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace Neg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.C549Pilot.Leaf0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## 1. Wrong box: one endpoint reversed -/

/-- Leaf 0's `lo` with coordinate 0 pushed above `hi₀` (`11470/2500 > 11469/2500`). -/
def badLo : Fin 6 → QR :=
  ![⟨(11470 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩,
    ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def badBoxCert : NLICert 6 :=
  c549MkCert badLo c549Hi c549Cq c549Wq
    ⟨(13036728631751 : Int), 249999999999⟩ ⟨(10429382905401 : Int), 199999999999⟩
    ⟨(42152357420627 : Int), 999999999999⟩ ⟨(60512644573321 : Int), 999999999999⟩

theorem badBox_rejected : checkNLI6 c549Pre badBoxCert = false := by
  decide +kernel

/-! ## 2. Wrong `sqrt` bracket: empty value interval -/

/-- Leaf 0 with the `sqrt` value bracket reversed (`U.lo = 11470/2500 > U.hi`). -/
def badSqrtCert : NLICert 6 :=
  c549MkCert c549Lo c549Hi c549Cq c549Wq
    ⟨(11470 : Int), 2499⟩ ⟨(10429382905401 : Int), 199999999999⟩
    ⟨(42152357420627 : Int), 999999999999⟩ ⟨(60512644573321 : Int), 999999999999⟩

theorem badSqrt_rejected : checkNLI6 c549Pre badSqrtCert = false := by
  decide +kernel

/-- The same tampered leaf under the packed checker (`2^-96`). -/
def badWP : Fin 6 → PInt := fun i => packQRup (c549Wq i)

theorem badSqrtPacked_rejected : pCheck c549Lit7P badWP badSqrtCert = false := by
  decide +kernel

/-! ## 3. Wrong tag-7 literal -/

/-- A tag-7 node carrying the zero literal instead of `π`. -/
def badPiNode : NNode 6 :=
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dCst (n := 6) dZeroI⟩

theorem badPiNode_rejected : c549Pre badPiNode = false := by
  decide

/-- The packed tag-7 table rejects a selector `a ≠ 0`. -/
def piNodeA1 : NNode 6 :=
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dCst (n := 6) dZeroI⟩

theorem badLit7A1_rejected : (c549Lit7P piNodeA1).isSome = false := by
  decide

/-! ## 4. Wrong `AffineData` -/

/-- The leaf certificate's data with the centre moved outside the box. -/
def badCenterData : AffineData 6 :=
  { nliData c549Cert (dZeroJet 6) with c := fun _ => (⟨(11470 : Int), 2499⟩ : QR) }

theorem badCenter_rejected :
    tmCheckA ⟨nliBox c549Cert, badCenterData⟩ = false := by
  decide

/-- A forged negative `f_int` (`[-2,-1]`) on otherwise good data. -/
def badSlackData : AffineData 6 :=
  { nliData c549Cert (dZeroJet 6) with
      fint := ⟨(⟨(-2 : Int), 0⟩ : QR), (⟨(-1 : Int), 0⟩ : QR)⟩ }

theorem badSlack_rejected :
    tmCheckA ⟨nliBox c549Cert, badSlackData⟩ = false := by
  decide

#print axioms badBox_rejected
#print axioms badSqrt_rejected
#print axioms badSqrtPacked_rejected
#print axioms badPiNode_rejected
#print axioms badLit7A1_rejected
#print axioms badCenter_rejected
#print axioms badSlack_rejected

end Neg
end C549Pilot
end Kepler.Text.TaylorCert
