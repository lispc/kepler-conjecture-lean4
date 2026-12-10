/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl — lane `lp350-routeB-w1` (2026-12-10).
1-leaf positive probes (Num1Y4, DY1, F4D) + 2 negative controls confirming
full-box single-leaf `pCheckFuseSymK2T` genuinely returns `false` for DY1 and F4D.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Num1Y4.NCommon
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.DCommon
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.FCommon

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.NLI6.Taum350B (wingDom)
set_option autoImplicit false

/-- Positive 1-leaf probe: Step 1 Num1Y4 leaf 0. -/
theorem probe_num1_leaf0 : ∀ y, ((⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩]⟩ : Box6)).mem y → wingDom y → Num1Y4.num1Pred y :=
  Num1Y4.leafBankN ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 199⟩, ⟨(13 : Int), 99⟩, ⟨(7 : Int), 79⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩] (by decide +kernel) (by decide +kernel)

/-- Positive 1-leaf probe: Step 2 DY1 leaf 0. -/
theorem probe_dy1_leaf0 : ∀ y, ((⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩]⟩ : Box6)).mem y → wingDom y → DY1.dy1Pred y :=
  DY1.leafBankD0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(301 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩] ![⟨(13 : Int), 199⟩, ⟨(13 : Int), 199⟩, ⟨(13 : Int), 199⟩, ⟨(0 : Int), 0⟩, ⟨(13 : Int), 199⟩, ⟨(13 : Int), 199⟩] ![![⟨(512707799299 : Int), 39999999999⟩, ⟨(3204423745619 : Int), 249999999999⟩, ⟨(5355118554359 : Int), 499999999999⟩, ⟨(914034305981 : Int), 62499999999⟩]] (by decide +kernel) (by decide +kernel)

/-- Positive 1-leaf probe: Step 3 F4D leaf 0. -/
theorem probe_f4d_leaf0 : ∀ x, ((⟨![⟨(4 : Int), 0⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(90601 : Int), 9999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩]⟩ : Box6)).mem x → wingDom x → F4D.res350Pred x :=
  F4D.leafBankF0 ![⟨(4 : Int), 0⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩] ![⟨(4 : Int), 0⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(90601 : Int), 9999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩] ![⟨(4 : Int), 0⟩, ⟨(44407 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(90601 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩] ![⟨(0 : Int), 0⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(0 : Int), 0⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩] ![![⟨(12632687209593 : Int), 999999999999⟩, ⟨(6316343604797 : Int), 499999999999⟩, ⟨(11192122528199 : Int), 999999999999⟩, ⟨(13925012229247 : Int), 999999999999⟩], ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩, ⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩], ![⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩, ⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩]] (by decide +kernel) (by decide +kernel)

/-- Negative control 1: full 5D box single-leaf DY1 checker MUST return `false`. -/
theorem neg_control_dy1_fullbox :
    pCheckFuseSymK2T lit7P755
      (wp755 (DY1.mkCertD0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(0 : Int), 0⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] ![![⟨(512707799299 : Int), 39999999999⟩, ⟨(3204423745619 : Int), 249999999999⟩, ⟨(5355118554359 : Int), 499999999999⟩, ⟨(914034305981 : Int), 62499999999⟩]]))
      (DY1.mkCertD0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(0 : Int), 0⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] ![![⟨(512707799299 : Int), 39999999999⟩, ⟨(3204423745619 : Int), 249999999999⟩, ⟨(5355118554359 : Int), 499999999999⟩, ⟨(914034305981 : Int), 62499999999⟩]]) = false := by
  decide +kernel

/-- Negative control 2: full 4D box single-leaf F4D checker MUST return `false`. -/
theorem neg_control_f4d_fullbox :
    pCheckFuseSymK2T lit7P755
      (wp755 (F4D.mkCertF0 ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩] ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩] ![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩] ![⟨(0 : Int), 0⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(0 : Int), 0⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩] ![![⟨(12632687209593 : Int), 999999999999⟩, ⟨(6316343604797 : Int), 499999999999⟩, ⟨(11192122528199 : Int), 999999999999⟩, ⟨(13925012229247 : Int), 999999999999⟩], ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩, ⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩], ![⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩, ⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩]]))
      (F4D.mkCertF0 ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩] ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩] ![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩] ![⟨(0 : Int), 0⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(0 : Int), 0⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩] ![![⟨(12632687209593 : Int), 999999999999⟩, ⟨(6316343604797 : Int), 499999999999⟩, ⟨(11192122528199 : Int), 999999999999⟩, ⟨(13925012229247 : Int), 999999999999⟩], ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩, ⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩], ![⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩, ⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩]]) = false := by
  decide +kernel

#print axioms probe_num1_leaf0
#print axioms probe_dy1_leaf0
#print axioms probe_f4d_leaf0
#print axioms neg_control_dy1_fullbox
#print axioms neg_control_f4d_fullbox
end Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl
