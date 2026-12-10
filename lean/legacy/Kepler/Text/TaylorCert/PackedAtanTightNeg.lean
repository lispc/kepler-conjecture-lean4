/-
Kepler.Text.TaylorCert.PackedAtanTightNeg — lane `ox-bprime-residual-w1`
(2026-12-05).

**Kernel negative controls for the tight second channel and the packed root
slack.**  Each control is a `decide +kernel` refutation of a *wrong* variant:

* `neg_cap_too_small` — the constant bracket `[-1/2, 1/2]` does **not** contain
  `atanSecondWide` at the point box `t = 1/2` (the kit bound is `16/25 = 0.64`),
  so a cap below the bound is rejected;
* `neg_floor_quotient` — computing the tight quotient with floor rounding
  instead of ceil is rejected at `t = 1/2` (the exact value `16/25` is not on
  the `2^-96` grid);
* `neg_no_R_branch` — the branch-free `min(tight, cap)` (i.e. dropping the
  `R > 1` "inv" branch) is rejected at `t = 2`, where the kit's `gt` branch
  gives `1/5 = 0.2` but `tight = 4/25 = 0.16`;
* `neg_slack_weight_direction` — the packed slack with weights *below* the
  certificate's (`wp < w`) accepts a point jet whose kit inflation equals the
  value (`dSlackOk = false`), so the `w ≤ wp` hypothesis of
  `pSlackOk_sound` is load-bearing.

All four are decided by the kernel (`decide +kernel`), no `sorry`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedAtanTightNative
import Kepler.Text.TaylorCert.PackedFusePack

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le dZero dOne dTwo dHalf)
open Kepler.Text.TaylorSecond.NLI6
  (atanSecondWide atanWideBQR toQ_atanWideBQR_of_le toQ_atanWideBQR_of_gt dSlackOk)

set_option autoImplicit false

/-! ## Wrong variants -/

/-- Floor-rounded quotient (the wrong direction). -/
def pQuotDn (a b : PInt) : PInt := ⟨Int.ediv (a.n * (pS : Int)) b.n⟩

/-- The tight term with the wrong (floor) quotient. -/
def pWideBFloor (R r2 : PInt) : PInt :=
  PInt.min (pQuotDn (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))) pCap2

/-- The branch-free `min(tight, cap)` (the wrong `R > 1` branch). -/
def pWideBNoBranch (R r2 : PInt) : PInt :=
  PInt.min (pQuotUp (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))) pCap2

/-- The wrong (floor) bracket. -/
def pCapTightFloor (V : PQI) : PQI :=
  let B := pWideBFloor (pR V) (pSqMinLo V)
  ⟨B.neg, B⟩

/-- The wrong (branch-free) bracket. -/
def pCapTightNoBranch (V : PQI) : PQI :=
  let B := pWideBNoBranch (pR V) (pSqMinLo V)
  ⟨B.neg, B⟩

/-! ## Negative controls -/

/-- The point box `t = 1/2`, where the kit second channel is `16/25 = 0.64`. -/
def halfBox : QI := ⟨dHalf, dHalf⟩

/-- The point box `t = 2`, where the kit's `gt` branch is `1/5 = 0.2`. -/
def twoBox : QI := ⟨dTwo, dTwo⟩

/-- A bracket of radius `1/2` (the wrong, too-small cap). -/
def halfCap : PQI := ⟨⟨-((pS : Int) / 2)⟩, ⟨(pS : Int) / 2⟩⟩

/-- The point box `1/2` as a packed interval (exact on the grid). -/
def halfP : PQI := ⟨⟨(pS : Int) / 2⟩, ⟨(pS : Int) / 2⟩⟩

/-- The point box `2` as a packed interval (exact on the grid). -/
def twoP : PQI := ⟨⟨2 * (pS : Int)⟩, ⟨2 * (pS : Int)⟩⟩

/-- **Negative 1**: the `1/2` cap does not contain `atanSecondWide (1/2)`. -/
theorem neg_cap_too_small : covers halfCap.toQI (atanSecondWide halfBox) = false := by
  decide +kernel

/-- **Negative 2**: the floor-rounded tight quotient is rejected at `1/2`. -/
theorem neg_floor_quotient :
    covers (pCapTightFloor halfP).toQI (atanSecondWide halfBox) = false := by
  decide +kernel

/-- **Negative 3**: the branch-free bound is rejected at `t = 2`. -/
theorem neg_no_R_branch :
    covers (pCapTightNoBranch twoP).toQI (atanSecondWide twoBox) = false := by
  decide +kernel

/-- A point jet `v = g = 1`, `e = 0` (n = 1). -/
def unitJet : PJet 1 :=
  ⟨⟨pOne, pOne⟩, fun _ => ⟨pOne, pOne⟩, fun _ _ => ⟨pZero, pZero⟩⟩

/-- **Negative 4**: with `wp = 0 < w = 1`, the packed slack says `true` while
the kit slack says `false`. -/
theorem neg_slack_weight_direction :
    pSlackOk (fun _ => pZero) unitJet = true ∧
      dSlackOk (fun _ => dOne) unitJet.toJet = false := by
  decide +kernel

#print axioms neg_cap_too_small
#print axioms neg_floor_quotient
#print axioms neg_no_R_branch
#print axioms neg_slack_weight_direction

end Packed
end Kepler.Text.TaylorCert
