/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaLeaf5Probe — lane `ixpotpa-collapse-pilot-w1` (2026-12-01).

Kernel-decided exact values of the parent/child slack and partial bounds on the
real IXPOTPA leaf 5 (`decide +kernel`, the exact `QR`/`QI` arithmetic).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`
beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaLeaf5

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaPilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)

set_option autoImplicit false

/-- Parent value lower end `v.lo ≈ 336.946`. -/
theorem parent_v_lo :
    (dataRoot cert).v.lo.toQ =
      ((135362760638777966612194929818021335269588764741939681235915975 : ℚ) /
        (401734511064747568885490523085290650630550748445698208825344 : ℚ)) := by
  decide +kernel

/-- Parent inflation `≈ 357.872` (greater than `v.lo`: the 6D cert fails). -/
theorem parent_infl :
    (dInfl cert.wq (dataRoot cert)).toQ =
      ((143769637501092913498364744269357583353259047767172316297936163 : ℚ) /
        (401734511064747568885490523085290650630550748445698208825344 : ℚ)) := by
  decide +kernel

/-- Parent `dPB` on axis `4` (`y5`): `[≈153.87, ≈597.31]`, so `0 ≤ lo`. -/
theorem parent_dPB4_lo :
    (dPB cert.wq (dataRoot cert) 4).lo.toQ =
      ((1799058333720584411341518698532163169451164597687929 : ℚ) /
        (11692013098647223345629478661730264157247460343808 : ℚ)) := by
  decide +kernel

theorem parent_dPB4_hi :
    (dPB cert.wq (dataRoot cert) 4).hi.toQ =
      ((6983721535200547538969672620248465300107283885699161 : ℚ) /
        (11692013098647223345629478661730264157247460343808 : ℚ)) := by
  decide +kernel

/-- Child (face `y5 = lo`) value lower end `≈ 279.469`. -/
theorem child_v_lo :
    (dataRoot childCert).v.lo.toQ =
      ((112272191560830445357475558195832394693281739685726211535321875 : ℚ) /
        (401734511064747568885490523085290650630550748445698208825344 : ℚ)) := by
  decide +kernel

/-- Child inflation `≈ 276.404` (below `v.lo`: the 5D face cert passes). -/
theorem child_infl :
    (dInfl childWq (dataRoot childCert)).toQ =
      ((111040845021717687673066479561010337350163871682276606663141503 : ℚ) /
        (401734511064747568885490523085290650630550748445698208825344 : ℚ)) := by
  decide +kernel

/-- Child `dPB` on axis `4` (`w_4 = 0`): `≈ 250.0`. -/
theorem child_dPB4_lo :
    (dPB childWq (dataRoot childCert) 4).lo.toQ =
      ((1461543014036664202909927950127477442889111395407187 : ℚ) /
        (5846006549323611672814739330865132078623730171904 : ℚ)) := by
  decide +kernel

#print axioms parent_v_lo
#print axioms parent_infl
#print axioms parent_dPB4_lo
#print axioms parent_dPB4_hi
#print axioms child_v_lo
#print axioms child_infl
#print axioms child_dPB4_lo

end IxpotpaPilot
end NLI6
end Kepler.Text.TaylorSecond
