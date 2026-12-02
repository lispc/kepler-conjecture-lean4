/-
Ox gamma4 cell — unified checker (`nliCheckWithX`) pass and negative controls
(lane `ox-atan2-bridge-w1`, 2026-12-03).

* `L` is the per-cert `Lit7` table: `a = 0` is the 20-digit `π` bracket,
  `a = 2` the landed `sol0` bracket (both with exact membership witnesses);
* `hints` is the data `evalStep` fold (fold order, root first);
* `nliCheckWithX L.tab ⟨cert, hints⟩ = true` — one kernel decision;
* negative controls (all kernel `decide` rejections):
  - `negStdChecker`: the landed `nliCheck` (no tag 11) rejects the same cert;
  - `negWrongLit7`: a per-cert table with `π` replaced by `3` rejects;
  - `negSqrtBracket`: a certificate with the first `sqrt` value bracket
  reversed rejects (`dSqrtOK` fails);
  - `negBoxReversed`: the certificate with `lo`/`hi` swapped rejects (`dBoxOK`);
  - `negSplit`: a `Cover6` split certificate with a non-midpoint cut rejects.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.OxGamma4Cell0Data
import Kepler.Text.TaylorSecond.NLI6.Cover6

namespace Kepler.Text.OxGamma4Cell

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)
open Kepler.Text.TaylorCert
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The per-cert tag-7 literal table -/

/-- The tag-7 literal: `a = 0` is `π`, `a = 2` is `sol0`. -/
def litQIOf (nd : NNode 6) : QI := if nd.a = 0 then (piV : QI) else (sol0V : QI)

noncomputable def litValOf (nd : NNode 6) : ℝ := if nd.a = 0 then Real.pi else sol0

def litTab (nd : NNode 6) : Option (Jet 6) :=
  if nd.op = 7 then some (dCst (n := 6) (litQIOf nd)) else none

/-- **The `Lit7` witnesses for the cell certificate.** -/
noncomputable def L : Lit7 6 where
  tab := litTab
  q := litQIOf
  val := litValOf
  eq := by
    intro nd h7
    simp only [litTab, h7, if_true]
  mem := by
    intro nd _
    by_cases ha : nd.a = 0
    · simp only [litQIOf, litValOf, if_pos ha]
      exact piMem
    · simp only [litQIOf, litValOf, if_neg ha]
      exact sol0Mem

/-- The data fold (fold order, root first). -/
noncomputable def hints : List (Jet 6) :=
  (Fold (evalStep cert) cert.nodes []).getD []

noncomputable def nliCert : NliCert 6 := ⟨cert, hints⟩

/-- **The unified checker accepts the 413-node cell certificate** (tag 11 wide
`atan` + the per-cert tag-7 table). -/
theorem cellNliCheck : nliCheckWithX L.tab nliCert = true := by
  decide +kernel

/-! ## Negative controls -/

/-- The landed standard checker (no tag `11`) rejects the same certificate. -/
theorem negStdChecker : nliCheck nliCert = false := by
  decide +kernel

/-- A per-cert table with `π` replaced by `3` rejects. -/
def litQIBad (nd : NNode 6) : QI :=
  if nd.a = 0 then QI.const ⟨(3 : Int), 0⟩ else (sol0V : QI)

noncomputable def litValBad (nd : NNode 6) : ℝ := if nd.a = 0 then 3 else sol0

def litTabBad (nd : NNode 6) : Option (Jet 6) :=
  if nd.op = 7 then some (dCst (n := 6) (litQIBad nd)) else none

theorem litMemBad : ∀ nd, nd.op = 7 → (litQIBad nd).toQI.mem (litValBad nd) := by
  intro nd _
  by_cases ha : nd.a = 0
  · simp only [litQIBad, litValBad, if_pos ha]
    constructor <;> norm_num [QI.const, QI.toQI, QR.toQ]
  · simp only [litQIBad, litValBad, if_neg ha]
    exact sol0Mem

noncomputable def LBad : Lit7 6 where
  tab := litTabBad
  q := litQIBad
  val := litValBad
  eq := by
    intro nd h7
    simp only [litTabBad, h7, if_true]
  mem := litMemBad

/-- **`negWrongLit7`**: the wrong `π` bracket (`3`) is rejected. -/
theorem negWrongLit7 : nliCheckWithX LBad.tab nliCert = false := by
  decide +kernel

/-- The certificate with the first `sqrt` value bracket reversed (node index 48
of the evaluation-order node list). -/
def badNodes : List (NNode 6) :=
  ((List.range cert.nodes.length).zip cert.nodes).map (fun (i, nd) =>
    if i = 48 then { nd with p0 := nd.p1, p1 := nd.p0 } else nd)

def badSqrtCert : NLICert6 := { cert with nodes := badNodes }

/-- **`negSqrtBracket`**: a reversed `sqrt` endpoint bracket fails `dSqrtOK`. -/
theorem negSqrtBracket : checkNLI6 preC badSqrtCert = false := by
  decide +kernel

/-- **`negBoxReversed`**: swapped `lo`/`hi` fails `dBoxOK`. -/
theorem negBoxReversed :
    checkNLI6 preC { cert with lo := cert.hi, hi := cert.lo } = false := by
  decide +kernel

/-- Parent box `[0,2] x [0,1]^5` for the split negative. -/
def spBox : Box6 :=
  ⟨![⟨(0:Int), 0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩],
   ![⟨(2:Int), 0⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩]⟩

/-- Left child `[0,1]`. -/
def spL : Box6 :=
  ⟨![⟨(0:Int), 0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩],
   ![⟨(1:Int), 0⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩]⟩

/-- Wrong right child `[3/2,2]` (the cut is `1`, not `3/2`). -/
def spRBad : Box6 :=
  ⟨![⟨(3:Int), 1⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩, ⟨(0:Int),0⟩],
   ![⟨(2:Int), 0⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩, ⟨(0:Int),1⟩]⟩

/-- **`negSplit`**: a non-exact `Cover6` split is rejected. -/
theorem negSplit : splitOKB spBox spL spRBad ⟨0, by decide⟩ ⟨(1:Int), 0⟩ = false := by
  decide +kernel

#print axioms cellNliCheck
#print axioms negStdChecker
#print axioms negWrongLit7
#print axioms negSqrtBracket
#print axioms negBoxReversed
#print axioms negSplit

end Kepler.Text.OxGamma4Cell
