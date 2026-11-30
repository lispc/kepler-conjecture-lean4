/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1011 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 101 G4 fleet leaves (`C549NLI1510`..
`C549NLI1610`, in `CoverTree1983.Shard1011.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1011
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1510
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1511
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1512
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1513
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1514
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1515
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1516
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1517
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1518
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1519
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1520
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1521
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1522
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1523
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1524
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1525
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1526
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1527
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1528
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1529
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1530
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1531
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1532
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1533
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1534
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1535
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1536
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1537
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1538
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1539
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1540
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1541
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1542
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1543
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1544
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1545
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1546
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1547
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1548
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1549
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1550
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1551
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1552
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1553
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1554
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1555
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1556
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1557
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1558
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1559
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1560
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1561
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1562
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1563
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1564
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1565
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1566
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1567
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1568
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1569
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1570
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1571
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1572
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1573
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1574
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1575
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1576
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1577
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1578
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1579
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1580
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1581
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1582
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1583
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1584
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1585
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1586
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1587
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1588
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1589
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1590
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1591
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1592
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1593
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1594
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1595
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1596
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1597
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1598
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1599
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1600
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1601
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1602
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1603
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1604
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1605
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1606
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1607
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1608
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1609
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1610

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1011

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1510` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1510.ctxC.D := hx
  have hsrc : (pnodes ⟨(70079009849337 : Int), 999999999999⟩ ⟨(35039504924669 : Int), 499999999999⟩ ⟨(56090529241761 : Int), 999999999999⟩ ⟨(81706718036561 : Int), 999999999999⟩).map PNode6.src = C549NLI1510.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1510.c549Cert C549NLI1510.ctxC
      C549NLI1510.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1510.c549Cert C549NLI1510.ctxC
      C549NLI1510.sStepC C549NLI1510.preC C549NLI1510.hstepC
      C549NLI1510.c549Check
      (hpre610_of_preC C549NLI1510.piLit C549NLI1510.preC fun _ => rfl)
      C549NLI1510.piSJet rfl (fun _ _ => rfl) ⟨(70079009849337 : Int), 999999999999⟩ ⟨(35039504924669 : Int), 499999999999⟩ ⟨(56090529241761 : Int), 999999999999⟩ ⟨(81706718036561 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1510.leaf_pos x hmem

/-- Leaf `1511` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1511.ctxC.D := hx
  have hsrc : (pnodes ⟨(18245607772159 : Int), 249999999999⟩ ⟨(72982431088637 : Int), 999999999999⟩ ⟨(590019748341 : Int), 9999999999⟩ ⟨(8468552096369 : Int), 99999999999⟩).map PNode6.src = C549NLI1511.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1511.c549Cert C549NLI1511.ctxC
      C549NLI1511.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1511.c549Cert C549NLI1511.ctxC
      C549NLI1511.sStepC C549NLI1511.preC C549NLI1511.hstepC
      C549NLI1511.c549Check
      (hpre610_of_preC C549NLI1511.piLit C549NLI1511.preC fun _ => rfl)
      C549NLI1511.piSJet rfl (fun _ _ => rfl) ⟨(18245607772159 : Int), 249999999999⟩ ⟨(72982431088637 : Int), 999999999999⟩ ⟨(590019748341 : Int), 9999999999⟩ ⟨(8468552096369 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1511.leaf_pos x hmem

/-- Leaf `1512` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1512.ctxC.D := hx
  have hsrc : (pnodes ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩).map PNode6.src = C549NLI1512.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1512.c549Cert C549NLI1512.ctxC
      C549NLI1512.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1512.c549Cert C549NLI1512.ctxC
      C549NLI1512.sStepC C549NLI1512.preC C549NLI1512.hstepC
      C549NLI1512.c549Check
      (hpre610_of_preC C549NLI1512.piLit C549NLI1512.preC fun _ => rfl)
      C549NLI1512.piSJet rfl (fun _ _ => rfl) ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1512.leaf_pos x hmem

/-- Leaf `1513` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1513.ctxC.D := hx
  have hsrc : (pnodes ⟨(36147950913643 : Int), 499999999999⟩ ⟨(72295901827287 : Int), 999999999999⟩ ⟨(30335831605063 : Int), 499999999999⟩ ⟨(82294253294859 : Int), 999999999999⟩).map PNode6.src = C549NLI1513.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1513.c549Cert C549NLI1513.ctxC
      C549NLI1513.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1513.c549Cert C549NLI1513.ctxC
      C549NLI1513.sStepC C549NLI1513.preC C549NLI1513.hstepC
      C549NLI1513.c549Check
      (hpre610_of_preC C549NLI1513.piLit C549NLI1513.preC fun _ => rfl)
      C549NLI1513.piSJet rfl (fun _ _ => rfl) ⟨(36147950913643 : Int), 499999999999⟩ ⟨(72295901827287 : Int), 999999999999⟩ ⟨(30335831605063 : Int), 499999999999⟩ ⟨(82294253294859 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1513.leaf_pos x hmem

/-- Leaf `1514` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1514.ctxC.D := hx
  have hsrc : (pnodes ⟨(37033533362791 : Int), 499999999999⟩ ⟨(74067066725583 : Int), 999999999999⟩ ⟨(59679134777427 : Int), 999999999999⟩ ⟨(43041438227833 : Int), 499999999999⟩).map PNode6.src = C549NLI1514.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1514.c549Cert C549NLI1514.ctxC
      C549NLI1514.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1514.c549Cert C549NLI1514.ctxC
      C549NLI1514.sStepC C549NLI1514.preC C549NLI1514.hstepC
      C549NLI1514.c549Check
      (hpre610_of_preC C549NLI1514.piLit C549NLI1514.preC fun _ => rfl)
      C549NLI1514.piSJet rfl (fun _ _ => rfl) ⟨(37033533362791 : Int), 499999999999⟩ ⟨(74067066725583 : Int), 999999999999⟩ ⟨(59679134777427 : Int), 999999999999⟩ ⟨(43041438227833 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1514.leaf_pos x hmem

/-- Leaf `1515` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1515.ctxC.D := hx
  have hsrc : (pnodes ⟨(17906095015891 : Int), 249999999999⟩ ⟨(14324876012713 : Int), 199999999999⟩ ⟨(57552970879311 : Int), 999999999999⟩ ⟨(41676609692803 : Int), 499999999999⟩).map PNode6.src = C549NLI1515.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1515.c549Cert C549NLI1515.ctxC
      C549NLI1515.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1515.c549Cert C549NLI1515.ctxC
      C549NLI1515.sStepC C549NLI1515.preC C549NLI1515.hstepC
      C549NLI1515.c549Check
      (hpre610_of_preC C549NLI1515.piLit C549NLI1515.preC fun _ => rfl)
      C549NLI1515.piSJet rfl (fun _ _ => rfl) ⟨(17906095015891 : Int), 249999999999⟩ ⟨(14324876012713 : Int), 199999999999⟩ ⟨(57552970879311 : Int), 999999999999⟩ ⟨(41676609692803 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1515.leaf_pos x hmem

/-- Leaf `1516` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1516.ctxC.D := hx
  have hsrc : (pnodes ⟨(37320215752503 : Int), 499999999999⟩ ⟨(74640431505007 : Int), 999999999999⟩ ⟨(30260251876167 : Int), 499999999999⟩ ⟨(86485008273521 : Int), 999999999999⟩).map PNode6.src = C549NLI1516.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1516.c549Cert C549NLI1516.ctxC
      C549NLI1516.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1516.c549Cert C549NLI1516.ctxC
      C549NLI1516.sStepC C549NLI1516.preC C549NLI1516.hstepC
      C549NLI1516.c549Check
      (hpre610_of_preC C549NLI1516.piLit C549NLI1516.preC fun _ => rfl)
      C549NLI1516.piSJet rfl (fun _ _ => rfl) ⟨(37320215752503 : Int), 499999999999⟩ ⟨(74640431505007 : Int), 999999999999⟩ ⟨(30260251876167 : Int), 499999999999⟩ ⟨(86485008273521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1516.leaf_pos x hmem

/-- Leaf `1517` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1517.ctxC.D := hx
  have hsrc : (pnodes ⟨(17817155510539 : Int), 249999999999⟩ ⟨(71268622042157 : Int), 999999999999⟩ ⟨(930952694483 : Int), 15624999999⟩ ⟨(81292931413843 : Int), 999999999999⟩).map PNode6.src = C549NLI1517.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1517.c549Cert C549NLI1517.ctxC
      C549NLI1517.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1517.c549Cert C549NLI1517.ctxC
      C549NLI1517.sStepC C549NLI1517.preC C549NLI1517.hstepC
      C549NLI1517.c549Check
      (hpre610_of_preC C549NLI1517.piLit C549NLI1517.preC fun _ => rfl)
      C549NLI1517.piSJet rfl (fun _ _ => rfl) ⟨(17817155510539 : Int), 249999999999⟩ ⟨(71268622042157 : Int), 999999999999⟩ ⟨(930952694483 : Int), 15624999999⟩ ⟨(81292931413843 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1517.leaf_pos x hmem

/-- Leaf `1518` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1518.ctxC.D := hx
  have hsrc : (pnodes ⟨(74066730395379 : Int), 999999999999⟩ ⟨(3703336519769 : Int), 49999999999⟩ ⟨(62376659458639 : Int), 999999999999⟩ ⟨(42074081860763 : Int), 499999999999⟩).map PNode6.src = C549NLI1518.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1518.c549Cert C549NLI1518.ctxC
      C549NLI1518.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1518.c549Cert C549NLI1518.ctxC
      C549NLI1518.sStepC C549NLI1518.preC C549NLI1518.hstepC
      C549NLI1518.c549Check
      (hpre610_of_preC C549NLI1518.piLit C549NLI1518.preC fun _ => rfl)
      C549NLI1518.piSJet rfl (fun _ _ => rfl) ⟨(74066730395379 : Int), 999999999999⟩ ⟨(3703336519769 : Int), 49999999999⟩ ⟨(62376659458639 : Int), 999999999999⟩ ⟨(42074081860763 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1518.leaf_pos x hmem

/-- Leaf `1519` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1519.ctxC.D := hx
  have hsrc : (pnodes ⟨(37994133667249 : Int), 499999999999⟩ ⟨(75988267334499 : Int), 999999999999⟩ ⟨(15390091637843 : Int), 249999999999⟩ ⟨(88083794281691 : Int), 999999999999⟩).map PNode6.src = C549NLI1519.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1519.c549Cert C549NLI1519.ctxC
      C549NLI1519.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1519.c549Cert C549NLI1519.ctxC
      C549NLI1519.sStepC C549NLI1519.preC C549NLI1519.hstepC
      C549NLI1519.c549Check
      (hpre610_of_preC C549NLI1519.piLit C549NLI1519.preC fun _ => rfl)
      C549NLI1519.piSJet rfl (fun _ _ => rfl) ⟨(37994133667249 : Int), 499999999999⟩ ⟨(75988267334499 : Int), 999999999999⟩ ⟨(15390091637843 : Int), 249999999999⟩ ⟨(88083794281691 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1519.leaf_pos x hmem

/-- Leaf `1520` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1520.ctxC.D := hx
  have hsrc : (pnodes ⟨(18245607772159 : Int), 249999999999⟩ ⟨(72982431088637 : Int), 999999999999⟩ ⟨(59004218833769 : Int), 999999999999⟩ ⟨(21170989370823 : Int), 249999999999⟩).map PNode6.src = C549NLI1520.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1520.c549Cert C549NLI1520.ctxC
      C549NLI1520.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1520.c549Cert C549NLI1520.ctxC
      C549NLI1520.sStepC C549NLI1520.preC C549NLI1520.hstepC
      C549NLI1520.c549Check
      (hpre610_of_preC C549NLI1520.piLit C549NLI1520.preC fun _ => rfl)
      C549NLI1520.piSJet rfl (fun _ _ => rfl) ⟨(18245607772159 : Int), 249999999999⟩ ⟨(72982431088637 : Int), 999999999999⟩ ⟨(59004218833769 : Int), 999999999999⟩ ⟨(21170989370823 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1520.leaf_pos x hmem

/-- Leaf `1521` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1521.ctxC.D := hx
  have hsrc : (pnodes ⟨(75906357233049 : Int), 999999999999⟩ ⟨(1518127144661 : Int), 19999999999⟩ ⟨(30919850343971 : Int), 499999999999⟩ ⟨(87746233854271 : Int), 999999999999⟩).map PNode6.src = C549NLI1521.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1521.c549Cert C549NLI1521.ctxC
      C549NLI1521.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1521.c549Cert C549NLI1521.ctxC
      C549NLI1521.sStepC C549NLI1521.preC C549NLI1521.hstepC
      C549NLI1521.c549Check
      (hpre610_of_preC C549NLI1521.piLit C549NLI1521.preC fun _ => rfl)
      C549NLI1521.piSJet rfl (fun _ _ => rfl) ⟨(75906357233049 : Int), 999999999999⟩ ⟨(1518127144661 : Int), 19999999999⟩ ⟨(30919850343971 : Int), 499999999999⟩ ⟨(87746233854271 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1521.leaf_pos x hmem

/-- Leaf `1522` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1522.ctxC.D := hx
  have hsrc : (pnodes ⟨(18505527848319 : Int), 249999999999⟩ ⟨(74022111393277 : Int), 999999999999⟩ ⟨(7450839953457 : Int), 124999999999⟩ ⟨(86055708267769 : Int), 999999999999⟩).map PNode6.src = C549NLI1522.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1522.c549Cert C549NLI1522.ctxC
      C549NLI1522.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1522.c549Cert C549NLI1522.ctxC
      C549NLI1522.sStepC C549NLI1522.preC C549NLI1522.hstepC
      C549NLI1522.c549Check
      (hpre610_of_preC C549NLI1522.piLit C549NLI1522.preC fun _ => rfl)
      C549NLI1522.piSJet rfl (fun _ _ => rfl) ⟨(18505527848319 : Int), 249999999999⟩ ⟨(74022111393277 : Int), 999999999999⟩ ⟨(7450839953457 : Int), 124999999999⟩ ⟨(86055708267769 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1522.leaf_pos x hmem

/-- Leaf `1523` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1523.ctxC.D := hx
  have hsrc : (pnodes ⟨(77188991620721 : Int), 999999999999⟩ ⟨(38594495810361 : Int), 499999999999⟩ ⟨(31391174459869 : Int), 499999999999⟩ ⟨(44650468975611 : Int), 499999999999⟩).map PNode6.src = C549NLI1523.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1523.c549Cert C549NLI1523.ctxC
      C549NLI1523.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1523.c549Cert C549NLI1523.ctxC
      C549NLI1523.sStepC C549NLI1523.preC C549NLI1523.hstepC
      C549NLI1523.c549Check
      (hpre610_of_preC C549NLI1523.piLit C549NLI1523.preC fun _ => rfl)
      C549NLI1523.piSJet rfl (fun _ _ => rfl) ⟨(77188991620721 : Int), 999999999999⟩ ⟨(38594495810361 : Int), 499999999999⟩ ⟨(31391174459869 : Int), 499999999999⟩ ⟨(44650468975611 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1523.leaf_pos x hmem

/-- Leaf `1524` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1524.ctxC.D := hx
  have hsrc : (pnodes ⟨(37320215752503 : Int), 499999999999⟩ ⟨(74640431505007 : Int), 999999999999⟩ ⟨(6052542808013 : Int), 99999999999⟩ ⟨(2162039052929 : Int), 24999999999⟩).map PNode6.src = C549NLI1524.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1524.c549Cert C549NLI1524.ctxC
      C549NLI1524.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1524.c549Cert C549NLI1524.ctxC
      C549NLI1524.sStepC C549NLI1524.preC C549NLI1524.hstepC
      C549NLI1524.c549Check
      (hpre610_of_preC C549NLI1524.piLit C549NLI1524.preC fun _ => rfl)
      C549NLI1524.piSJet rfl (fun _ _ => rfl) ⟨(37320215752503 : Int), 499999999999⟩ ⟨(74640431505007 : Int), 999999999999⟩ ⟨(6052542808013 : Int), 99999999999⟩ ⟨(2162039052929 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1524.leaf_pos x hmem

/-- Leaf `1525` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1525.ctxC.D := hx
  have hsrc : (pnodes ⟨(77696503596573 : Int), 999999999999⟩ ⟨(38848251798287 : Int), 499999999999⟩ ⟨(15879848766141 : Int), 249999999999⟩ ⟨(22414810662953 : Int), 249999999999⟩).map PNode6.src = C549NLI1525.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1525.c549Cert C549NLI1525.ctxC
      C549NLI1525.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1525.c549Cert C549NLI1525.ctxC
      C549NLI1525.sStepC C549NLI1525.preC C549NLI1525.hstepC
      C549NLI1525.c549Check
      (hpre610_of_preC C549NLI1525.piLit C549NLI1525.preC fun _ => rfl)
      C549NLI1525.piSJet rfl (fun _ _ => rfl) ⟨(77696503596573 : Int), 999999999999⟩ ⟨(38848251798287 : Int), 499999999999⟩ ⟨(15879848766141 : Int), 249999999999⟩ ⟨(22414810662953 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1525.leaf_pos x hmem

/-- Leaf `1526` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1526.ctxC.D := hx
  have hsrc : (pnodes ⟨(18978805792269 : Int), 249999999999⟩ ⟨(75915223169077 : Int), 999999999999⟩ ⟨(614560069431 : Int), 9999999999⟩ ⟨(88030684583451 : Int), 999999999999⟩).map PNode6.src = C549NLI1526.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1526.c549Cert C549NLI1526.ctxC
      C549NLI1526.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1526.c549Cert C549NLI1526.ctxC
      C549NLI1526.sStepC C549NLI1526.preC C549NLI1526.hstepC
      C549NLI1526.c549Check
      (hpre610_of_preC C549NLI1526.piLit C549NLI1526.preC fun _ => rfl)
      C549NLI1526.piSJet rfl (fun _ _ => rfl) ⟨(18978805792269 : Int), 249999999999⟩ ⟨(75915223169077 : Int), 999999999999⟩ ⟨(614560069431 : Int), 9999999999⟩ ⟨(88030684583451 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1526.leaf_pos x hmem

/-- Leaf `1527` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1527.ctxC.D := hx
  have hsrc : (pnodes ⟨(39598615494139 : Int), 499999999999⟩ ⟨(79197230988279 : Int), 999999999999⟩ ⟨(64763657251909 : Int), 999999999999⟩ ⟨(45689362798629 : Int), 499999999999⟩).map PNode6.src = C549NLI1527.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1527.c549Cert C549NLI1527.ctxC
      C549NLI1527.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1527.c549Cert C549NLI1527.ctxC
      C549NLI1527.sStepC C549NLI1527.preC C549NLI1527.hstepC
      C549NLI1527.c549Check
      (hpre610_of_preC C549NLI1527.piLit C549NLI1527.preC fun _ => rfl)
      C549NLI1527.piSJet rfl (fun _ _ => rfl) ⟨(39598615494139 : Int), 499999999999⟩ ⟨(79197230988279 : Int), 999999999999⟩ ⟨(64763657251909 : Int), 999999999999⟩ ⟨(45689362798629 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1527.leaf_pos x hmem

/-- Leaf `1528` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1528.ctxC.D := hx
  have hsrc : (pnodes ⟨(14605467465761 : Int), 199999999999⟩ ⟨(36513668664403 : Int), 499999999999⟩ ⟨(15264451282099 : Int), 249999999999⟩ ⟨(8329422805677 : Int), 99999999999⟩).map PNode6.src = C549NLI1528.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1528.c549Cert C549NLI1528.ctxC
      C549NLI1528.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1528.c549Cert C549NLI1528.ctxC
      C549NLI1528.sStepC C549NLI1528.preC C549NLI1528.hstepC
      C549NLI1528.c549Check
      (hpre610_of_preC C549NLI1528.piLit C549NLI1528.preC fun _ => rfl)
      C549NLI1528.piSJet rfl (fun _ _ => rfl) ⟨(14605467465761 : Int), 199999999999⟩ ⟨(36513668664403 : Int), 499999999999⟩ ⟨(15264451282099 : Int), 249999999999⟩ ⟨(8329422805677 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1528.leaf_pos x hmem

/-- Leaf `1529` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1529.ctxC.D := hx
  have hsrc : (pnodes ⟨(9510080145999 : Int), 124999999999⟩ ⟨(76080641167993 : Int), 999999999999⟩ ⟨(16036451480857 : Int), 249999999999⟩ ⟨(3455278513463 : Int), 39999999999⟩).map PNode6.src = C549NLI1529.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1529.c549Cert C549NLI1529.ctxC
      C549NLI1529.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1529.c549Cert C549NLI1529.ctxC
      C549NLI1529.sStepC C549NLI1529.preC C549NLI1529.hstepC
      C549NLI1529.c549Check
      (hpre610_of_preC C549NLI1529.piLit C549NLI1529.preC fun _ => rfl)
      C549NLI1529.piSJet rfl (fun _ _ => rfl) ⟨(9510080145999 : Int), 124999999999⟩ ⟨(76080641167993 : Int), 999999999999⟩ ⟨(16036451480857 : Int), 249999999999⟩ ⟨(3455278513463 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1529.leaf_pos x hmem

/-- Leaf `1530` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1530.ctxC.D := hx
  have hsrc : (pnodes ⟨(77897218971871 : Int), 999999999999⟩ ⟨(2434288092871 : Int), 31249999999⟩ ⟨(63064862023753 : Int), 999999999999⟩ ⟨(18065189315397 : Int), 199999999999⟩).map PNode6.src = C549NLI1530.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1530.c549Cert C549NLI1530.ctxC
      C549NLI1530.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1530.c549Cert C549NLI1530.ctxC
      C549NLI1530.sStepC C549NLI1530.preC C549NLI1530.hstepC
      C549NLI1530.c549Check
      (hpre610_of_preC C549NLI1530.piLit C549NLI1530.preC fun _ => rfl)
      C549NLI1530.piSJet rfl (fun _ _ => rfl) ⟨(77897218971871 : Int), 999999999999⟩ ⟨(2434288092871 : Int), 31249999999⟩ ⟨(63064862023753 : Int), 999999999999⟩ ⟨(18065189315397 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1530.leaf_pos x hmem

/-- Leaf `1531` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1531.ctxC.D := hx
  have hsrc : (pnodes ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩).map PNode6.src = C549NLI1531.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1531.c549Cert C549NLI1531.ctxC
      C549NLI1531.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1531.c549Cert C549NLI1531.ctxC
      C549NLI1531.sStepC C549NLI1531.preC C549NLI1531.hstepC
      C549NLI1531.c549Check
      (hpre610_of_preC C549NLI1531.piLit C549NLI1531.preC fun _ => rfl)
      C549NLI1531.piSJet rfl (fun _ _ => rfl) ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1531.leaf_pos x hmem

/-- Leaf `1532` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1532.ctxC.D := hx
  have hsrc : (pnodes ⟨(615271725509 : Int), 7999999999⟩ ⟨(38454482844313 : Int), 499999999999⟩ ⟨(8090210467953 : Int), 124999999999⟩ ⟨(43706640399311 : Int), 499999999999⟩).map PNode6.src = C549NLI1532.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1532.c549Cert C549NLI1532.ctxC
      C549NLI1532.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1532.c549Cert C549NLI1532.ctxC
      C549NLI1532.sStepC C549NLI1532.preC C549NLI1532.hstepC
      C549NLI1532.c549Check
      (hpre610_of_preC C549NLI1532.piLit C549NLI1532.preC fun _ => rfl)
      C549NLI1532.piSJet rfl (fun _ _ => rfl) ⟨(615271725509 : Int), 7999999999⟩ ⟨(38454482844313 : Int), 499999999999⟩ ⟨(8090210467953 : Int), 124999999999⟩ ⟨(43706640399311 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1532.leaf_pos x hmem

/-- Leaf `1533` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1533.ctxC.D := hx
  have hsrc : (pnodes ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩).map PNode6.src = C549NLI1533.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1533.c549Cert C549NLI1533.ctxC
      C549NLI1533.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1533.c549Cert C549NLI1533.ctxC
      C549NLI1533.sStepC C549NLI1533.preC C549NLI1533.hstepC
      C549NLI1533.c549Check
      (hpre610_of_preC C549NLI1533.piLit C549NLI1533.preC fun _ => rfl)
      C549NLI1533.piSJet rfl (fun _ _ => rfl) ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1533.leaf_pos x hmem

/-- Leaf `1534` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1534.ctxC.D := hx
  have hsrc : (pnodes ⟨(20116234242961 : Int), 249999999999⟩ ⟨(16092987394369 : Int), 199999999999⟩ ⟨(13661458435917 : Int), 199999999999⟩ ⟨(91012779316197 : Int), 999999999999⟩).map PNode6.src = C549NLI1534.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1534.c549Cert C549NLI1534.ctxC
      C549NLI1534.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1534.c549Cert C549NLI1534.ctxC
      C549NLI1534.sStepC C549NLI1534.preC C549NLI1534.hstepC
      C549NLI1534.c549Check
      (hpre610_of_preC C549NLI1534.piLit C549NLI1534.preC fun _ => rfl)
      C549NLI1534.piSJet rfl (fun _ _ => rfl) ⟨(20116234242961 : Int), 249999999999⟩ ⟨(16092987394369 : Int), 199999999999⟩ ⟨(13661458435917 : Int), 199999999999⟩ ⟨(91012779316197 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1534.leaf_pos x hmem

/-- Leaf `1535` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1535.ctxC.D := hx
  have hsrc : (pnodes ⟨(38284400482549 : Int), 499999999999⟩ ⟨(76568800965099 : Int), 999999999999⟩ ⟨(12335369812097 : Int), 199999999999⟩ ⟨(89002971031511 : Int), 999999999999⟩).map PNode6.src = C549NLI1535.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1535.c549Cert C549NLI1535.ctxC
      C549NLI1535.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1535.c549Cert C549NLI1535.ctxC
      C549NLI1535.sStepC C549NLI1535.preC C549NLI1535.hstepC
      C549NLI1535.c549Check
      (hpre610_of_preC C549NLI1535.piLit C549NLI1535.preC fun _ => rfl)
      C549NLI1535.piSJet rfl (fun _ _ => rfl) ⟨(38284400482549 : Int), 499999999999⟩ ⟨(76568800965099 : Int), 999999999999⟩ ⟨(12335369812097 : Int), 199999999999⟩ ⟨(89002971031511 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1535.leaf_pos x hmem

/-- Leaf `1536` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1536.ctxC.D := hx
  have hsrc : (pnodes ⟨(39944718214543 : Int), 499999999999⟩ ⟨(79889436429087 : Int), 999999999999⟩ ⟨(32506301931533 : Int), 499999999999⟩ ⟨(11550166019409 : Int), 124999999999⟩).map PNode6.src = C549NLI1536.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1536.c549Cert C549NLI1536.ctxC
      C549NLI1536.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1536.c549Cert C549NLI1536.ctxC
      C549NLI1536.sStepC C549NLI1536.preC C549NLI1536.hstepC
      C549NLI1536.c549Check
      (hpre610_of_preC C549NLI1536.piLit C549NLI1536.preC fun _ => rfl)
      C549NLI1536.piSJet rfl (fun _ _ => rfl) ⟨(39944718214543 : Int), 499999999999⟩ ⟨(79889436429087 : Int), 999999999999⟩ ⟨(32506301931533 : Int), 499999999999⟩ ⟨(11550166019409 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1536.leaf_pos x hmem

/-- Leaf `1537` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1537.ctxC.D := hx
  have hsrc : (pnodes ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩).map PNode6.src = C549NLI1537.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1537.c549Cert C549NLI1537.ctxC
      C549NLI1537.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1537.c549Cert C549NLI1537.ctxC
      C549NLI1537.sStepC C549NLI1537.preC C549NLI1537.hstepC
      C549NLI1537.c549Check
      (hpre610_of_preC C549NLI1537.piLit C549NLI1537.preC fun _ => rfl)
      C549NLI1537.piSJet rfl (fun _ _ => rfl) ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1537.leaf_pos x hmem

/-- Leaf `1538` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1538.ctxC.D := hx
  have hsrc : (pnodes ⟨(15820994002247 : Int), 199999999999⟩ ⟨(19776242502809 : Int), 249999999999⟩ ⟨(66880508842257 : Int), 999999999999⟩ ⟨(89678258780809 : Int), 999999999999⟩).map PNode6.src = C549NLI1538.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1538.c549Cert C549NLI1538.ctxC
      C549NLI1538.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1538.c549Cert C549NLI1538.ctxC
      C549NLI1538.sStepC C549NLI1538.preC C549NLI1538.hstepC
      C549NLI1538.c549Check
      (hpre610_of_preC C549NLI1538.piLit C549NLI1538.preC fun _ => rfl)
      C549NLI1538.piSJet rfl (fun _ _ => rfl) ⟨(15820994002247 : Int), 199999999999⟩ ⟨(19776242502809 : Int), 249999999999⟩ ⟨(66880508842257 : Int), 999999999999⟩ ⟨(89678258780809 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1538.leaf_pos x hmem

/-- Leaf `1539` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1539.ctxC.D := hx
  have hsrc : (pnodes ⟨(81117968433533 : Int), 999999999999⟩ ⟨(40558984216767 : Int), 499999999999⟩ ⟨(8229773683937 : Int), 124999999999⟩ ⟨(18788914191813 : Int), 199999999999⟩).map PNode6.src = C549NLI1539.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1539.c549Cert C549NLI1539.ctxC
      C549NLI1539.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1539.c549Cert C549NLI1539.ctxC
      C549NLI1539.sStepC C549NLI1539.preC C549NLI1539.hstepC
      C549NLI1539.c549Check
      (hpre610_of_preC C549NLI1539.piLit C549NLI1539.preC fun _ => rfl)
      C549NLI1539.piSJet rfl (fun _ _ => rfl) ⟨(81117968433533 : Int), 999999999999⟩ ⟨(40558984216767 : Int), 499999999999⟩ ⟨(8229773683937 : Int), 124999999999⟩ ⟨(18788914191813 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1539.leaf_pos x hmem

/-- Leaf `1540` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1540.ctxC.D := hx
  have hsrc : (pnodes ⟨(77944527746217 : Int), 999999999999⟩ ⟨(38972263873109 : Int), 499999999999⟩ ⟨(63140863447073 : Int), 999999999999⟩ ⟨(22588617396711 : Int), 249999999999⟩).map PNode6.src = C549NLI1540.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1540.c549Cert C549NLI1540.ctxC
      C549NLI1540.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1540.c549Cert C549NLI1540.ctxC
      C549NLI1540.sStepC C549NLI1540.preC C549NLI1540.hstepC
      C549NLI1540.c549Check
      (hpre610_of_preC C549NLI1540.piLit C549NLI1540.preC fun _ => rfl)
      C549NLI1540.piSJet rfl (fun _ _ => rfl) ⟨(77944527746217 : Int), 999999999999⟩ ⟨(38972263873109 : Int), 499999999999⟩ ⟨(63140863447073 : Int), 999999999999⟩ ⟨(22588617396711 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1540.leaf_pos x hmem

/-- Leaf `1541` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1541.ctxC.D := hx
  have hsrc : (pnodes ⟨(634608496253 : Int), 7812499999⟩ ⟨(16245977504077 : Int), 199999999999⟩ ⟨(66409897935331 : Int), 999999999999⟩ ⟨(11716917996379 : Int), 124999999999⟩).map PNode6.src = C549NLI1541.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1541.c549Cert C549NLI1541.ctxC
      C549NLI1541.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1541.c549Cert C549NLI1541.ctxC
      C549NLI1541.sStepC C549NLI1541.preC C549NLI1541.hstepC
      C549NLI1541.c549Check
      (hpre610_of_preC C549NLI1541.piLit C549NLI1541.preC fun _ => rfl)
      C549NLI1541.piSJet rfl (fun _ _ => rfl) ⟨(634608496253 : Int), 7812499999⟩ ⟨(16245977504077 : Int), 199999999999⟩ ⟨(66409897935331 : Int), 999999999999⟩ ⟨(11716917996379 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1541.leaf_pos x hmem

/-- Leaf `1542` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1542.ctxC.D := hx
  have hsrc : (pnodes ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩).map PNode6.src = C549NLI1542.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1542.c549Cert C549NLI1542.ctxC
      C549NLI1542.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1542.c549Cert C549NLI1542.ctxC
      C549NLI1542.sStepC C549NLI1542.preC C549NLI1542.hstepC
      C549NLI1542.c549Check
      (hpre610_of_preC C549NLI1542.piLit C549NLI1542.preC fun _ => rfl)
      C549NLI1542.piSJet rfl (fun _ _ => rfl) ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1542.leaf_pos x hmem

/-- Leaf `1543` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1543.ctxC.D := hx
  have hsrc : (pnodes ⟨(20116234242961 : Int), 249999999999⟩ ⟨(16092987394369 : Int), 199999999999⟩ ⟨(13661458435917 : Int), 199999999999⟩ ⟨(91012779316197 : Int), 999999999999⟩).map PNode6.src = C549NLI1543.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1543.c549Cert C549NLI1543.ctxC
      C549NLI1543.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1543.c549Cert C549NLI1543.ctxC
      C549NLI1543.sStepC C549NLI1543.preC C549NLI1543.hstepC
      C549NLI1543.c549Check
      (hpre610_of_preC C549NLI1543.piLit C549NLI1543.preC fun _ => rfl)
      C549NLI1543.piSJet rfl (fun _ _ => rfl) ⟨(20116234242961 : Int), 249999999999⟩ ⟨(16092987394369 : Int), 199999999999⟩ ⟨(13661458435917 : Int), 199999999999⟩ ⟨(91012779316197 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1543.leaf_pos x hmem

/-- Leaf `1544` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1544.ctxC.D := hx
  have hsrc : (pnodes ⟨(82393717566157 : Int), 999999999999⟩ ⟨(41196858783079 : Int), 499999999999⟩ ⟨(67143386904187 : Int), 999999999999⟩ ⟨(95232426115153 : Int), 999999999999⟩).map PNode6.src = C549NLI1544.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1544.c549Cert C549NLI1544.ctxC
      C549NLI1544.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1544.c549Cert C549NLI1544.ctxC
      C549NLI1544.sStepC C549NLI1544.preC C549NLI1544.hstepC
      C549NLI1544.c549Check
      (hpre610_of_preC C549NLI1544.piLit C549NLI1544.preC fun _ => rfl)
      C549NLI1544.piSJet rfl (fun _ _ => rfl) ⟨(82393717566157 : Int), 999999999999⟩ ⟨(41196858783079 : Int), 499999999999⟩ ⟨(67143386904187 : Int), 999999999999⟩ ⟨(95232426115153 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1544.leaf_pos x hmem

/-- Leaf `1545` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1545.ctxC.D := hx
  have hsrc : (pnodes ⟨(15993260901191 : Int), 199999999999⟩ ⟨(19991576126489 : Int), 249999999999⟩ ⟨(65122247882249 : Int), 999999999999⟩ ⟨(46228542437117 : Int), 499999999999⟩).map PNode6.src = C549NLI1545.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1545.c549Cert C549NLI1545.ctxC
      C549NLI1545.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1545.c549Cert C549NLI1545.ctxC
      C549NLI1545.sStepC C549NLI1545.preC C549NLI1545.hstepC
      C549NLI1545.c549Check
      (hpre610_of_preC C549NLI1545.piLit C549NLI1545.preC fun _ => rfl)
      C549NLI1545.piSJet rfl (fun _ _ => rfl) ⟨(15993260901191 : Int), 199999999999⟩ ⟨(19991576126489 : Int), 249999999999⟩ ⟨(65122247882249 : Int), 999999999999⟩ ⟨(46228542437117 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1545.leaf_pos x hmem

/-- Leaf `1546` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1546.ctxC.D := hx
  have hsrc : (pnodes ⟨(41671629788313 : Int), 499999999999⟩ ⟨(83343259576627 : Int), 999999999999⟩ ⟨(34239497304901 : Int), 499999999999⟩ ⟨(47965678174463 : Int), 499999999999⟩).map PNode6.src = C549NLI1546.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1546.c549Cert C549NLI1546.ctxC
      C549NLI1546.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1546.c549Cert C549NLI1546.ctxC
      C549NLI1546.sStepC C549NLI1546.preC C549NLI1546.hstepC
      C549NLI1546.c549Check
      (hpre610_of_preC C549NLI1546.piLit C549NLI1546.preC fun _ => rfl)
      C549NLI1546.piSJet rfl (fun _ _ => rfl) ⟨(41671629788313 : Int), 499999999999⟩ ⟨(83343259576627 : Int), 999999999999⟩ ⟨(34239497304901 : Int), 499999999999⟩ ⟨(47965678174463 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1546.leaf_pos x hmem

/-- Leaf `1547` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1547.ctxC.D := hx
  have hsrc : (pnodes ⟨(81117968433533 : Int), 999999999999⟩ ⟨(40558984216767 : Int), 499999999999⟩ ⟨(8229773683937 : Int), 124999999999⟩ ⟨(18788914191813 : Int), 199999999999⟩).map PNode6.src = C549NLI1547.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1547.c549Cert C549NLI1547.ctxC
      C549NLI1547.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1547.c549Cert C549NLI1547.ctxC
      C549NLI1547.sStepC C549NLI1547.preC C549NLI1547.hstepC
      C549NLI1547.c549Check
      (hpre610_of_preC C549NLI1547.piLit C549NLI1547.preC fun _ => rfl)
      C549NLI1547.piSJet rfl (fun _ _ => rfl) ⟨(81117968433533 : Int), 999999999999⟩ ⟨(40558984216767 : Int), 499999999999⟩ ⟨(8229773683937 : Int), 124999999999⟩ ⟨(18788914191813 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1547.leaf_pos x hmem

/-- Leaf `1548` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1548.ctxC.D := hx
  have hsrc : (pnodes ⟨(84762806168683 : Int), 999999999999⟩ ⟨(21190701542171 : Int), 249999999999⟩ ⟨(3475169573829 : Int), 49999999999⟩ ⟨(12208312480919 : Int), 124999999999⟩).map PNode6.src = C549NLI1548.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1548.c549Cert C549NLI1548.ctxC
      C549NLI1548.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1548.c549Cert C549NLI1548.ctxC
      C549NLI1548.sStepC C549NLI1548.preC C549NLI1548.hstepC
      C549NLI1548.c549Check
      (hpre610_of_preC C549NLI1548.piLit C549NLI1548.preC fun _ => rfl)
      C549NLI1548.piSJet rfl (fun _ _ => rfl) ⟨(84762806168683 : Int), 999999999999⟩ ⟨(21190701542171 : Int), 249999999999⟩ ⟨(3475169573829 : Int), 49999999999⟩ ⟨(12208312480919 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1548.leaf_pos x hmem

/-- Leaf `1549` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1549.ctxC.D := hx
  have hsrc : (pnodes ⟨(4621480174633 : Int), 62499999999⟩ ⟨(73943682794129 : Int), 999999999999⟩ ⟨(30305644480869 : Int), 499999999999⟩ ⟨(42607534840431 : Int), 499999999999⟩).map PNode6.src = C549NLI1549.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1549.c549Cert C549NLI1549.ctxC
      C549NLI1549.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1549.c549Cert C549NLI1549.ctxC
      C549NLI1549.sStepC C549NLI1549.preC C549NLI1549.hstepC
      C549NLI1549.c549Check
      (hpre610_of_preC C549NLI1549.piLit C549NLI1549.preC fun _ => rfl)
      C549NLI1549.piSJet rfl (fun _ _ => rfl) ⟨(4621480174633 : Int), 62499999999⟩ ⟨(73943682794129 : Int), 999999999999⟩ ⟨(30305644480869 : Int), 499999999999⟩ ⟨(42607534840431 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1549.leaf_pos x hmem

/-- Leaf `1550` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1550.ctxC.D := hx
  have hsrc : (pnodes ⟨(38561314121047 : Int), 499999999999⟩ ⟨(15424525648419 : Int), 199999999999⟩ ⟨(31864334067343 : Int), 499999999999⟩ ⟨(885124648381 : Int), 9999999999⟩).map PNode6.src = C549NLI1550.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1550.c549Cert C549NLI1550.ctxC
      C549NLI1550.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1550.c549Cert C549NLI1550.ctxC
      C549NLI1550.sStepC C549NLI1550.preC C549NLI1550.hstepC
      C549NLI1550.c549Check
      (hpre610_of_preC C549NLI1550.piLit C549NLI1550.preC fun _ => rfl)
      C549NLI1550.piSJet rfl (fun _ _ => rfl) ⟨(38561314121047 : Int), 499999999999⟩ ⟨(15424525648419 : Int), 199999999999⟩ ⟨(31864334067343 : Int), 499999999999⟩ ⟨(885124648381 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1550.leaf_pos x hmem

/-- Leaf `1551` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1551.ctxC.D := hx
  have hsrc : (pnodes ⟨(18855443584523 : Int), 249999999999⟩ ⟨(75421774338093 : Int), 999999999999⟩ ⟨(61793436277717 : Int), 999999999999⟩ ⟨(8693940028321 : Int), 99999999999⟩).map PNode6.src = C549NLI1551.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1551.c549Cert C549NLI1551.ctxC
      C549NLI1551.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1551.c549Cert C549NLI1551.ctxC
      C549NLI1551.sStepC C549NLI1551.preC C549NLI1551.hstepC
      C549NLI1551.c549Check
      (hpre610_of_preC C549NLI1551.piLit C549NLI1551.preC fun _ => rfl)
      C549NLI1551.piSJet rfl (fun _ _ => rfl) ⟨(18855443584523 : Int), 249999999999⟩ ⟨(75421774338093 : Int), 999999999999⟩ ⟨(61793436277717 : Int), 999999999999⟩ ⟨(8693940028321 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1551.leaf_pos x hmem

/-- Leaf `1552` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1552.ctxC.D := hx
  have hsrc : (pnodes ⟨(19683255004589 : Int), 249999999999⟩ ⟨(78733020018357 : Int), 999999999999⟩ ⟨(16275156503913 : Int), 249999999999⟩ ⟨(45165488414253 : Int), 499999999999⟩).map PNode6.src = C549NLI1552.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1552.c549Cert C549NLI1552.ctxC
      C549NLI1552.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1552.c549Cert C549NLI1552.ctxC
      C549NLI1552.sStepC C549NLI1552.preC C549NLI1552.hstepC
      C549NLI1552.c549Check
      (hpre610_of_preC C549NLI1552.piLit C549NLI1552.preC fun _ => rfl)
      C549NLI1552.piSJet rfl (fun _ _ => rfl) ⟨(19683255004589 : Int), 249999999999⟩ ⟨(78733020018357 : Int), 999999999999⟩ ⟨(16275156503913 : Int), 249999999999⟩ ⟨(45165488414253 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1552.leaf_pos x hmem

/-- Leaf `1553` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1553.ctxC.D := hx
  have hsrc : (pnodes ⟨(18793526643803 : Int), 249999999999⟩ ⟨(75174106575213 : Int), 999999999999⟩ ⟨(15435315470563 : Int), 249999999999⟩ ⟨(86546572317741 : Int), 999999999999⟩).map PNode6.src = C549NLI1553.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1553.c549Cert C549NLI1553.ctxC
      C549NLI1553.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1553.c549Cert C549NLI1553.ctxC
      C549NLI1553.sStepC C549NLI1553.preC C549NLI1553.hstepC
      C549NLI1553.c549Check
      (hpre610_of_preC C549NLI1553.piLit C549NLI1553.preC fun _ => rfl)
      C549NLI1553.piSJet rfl (fun _ _ => rfl) ⟨(18793526643803 : Int), 249999999999⟩ ⟨(75174106575213 : Int), 999999999999⟩ ⟨(15435315470563 : Int), 249999999999⟩ ⟨(86546572317741 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1553.leaf_pos x hmem

/-- Leaf `1554` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1554.ctxC.D := hx
  have hsrc : (pnodes ⟨(78524066131101 : Int), 999999999999⟩ ⟨(39262033065551 : Int), 499999999999⟩ ⟨(16254754496413 : Int), 249999999999⟩ ⟨(4501273493053 : Int), 49999999999⟩).map PNode6.src = C549NLI1554.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1554.c549Cert C549NLI1554.ctxC
      C549NLI1554.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1554.c549Cert C549NLI1554.ctxC
      C549NLI1554.sStepC C549NLI1554.preC C549NLI1554.hstepC
      C549NLI1554.c549Check
      (hpre610_of_preC C549NLI1554.piLit C549NLI1554.preC fun _ => rfl)
      C549NLI1554.piSJet rfl (fun _ _ => rfl) ⟨(78524066131101 : Int), 999999999999⟩ ⟨(39262033065551 : Int), 499999999999⟩ ⟨(16254754496413 : Int), 249999999999⟩ ⟨(4501273493053 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1554.leaf_pos x hmem

/-- Leaf `1555` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1555.ctxC.D := hx
  have hsrc : (pnodes ⟨(38484822596061 : Int), 499999999999⟩ ⟨(76969645192123 : Int), 999999999999⟩ ⟨(3955343635559 : Int), 62499999999⟩ ⟨(88564091388729 : Int), 999999999999⟩).map PNode6.src = C549NLI1555.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1555.c549Cert C549NLI1555.ctxC
      C549NLI1555.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1555.c549Cert C549NLI1555.ctxC
      C549NLI1555.sStepC C549NLI1555.preC C549NLI1555.hstepC
      C549NLI1555.c549Check
      (hpre610_of_preC C549NLI1555.piLit C549NLI1555.preC fun _ => rfl)
      C549NLI1555.piSJet rfl (fun _ _ => rfl) ⟨(38484822596061 : Int), 499999999999⟩ ⟨(76969645192123 : Int), 999999999999⟩ ⟨(3955343635559 : Int), 62499999999⟩ ⟨(88564091388729 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1555.leaf_pos x hmem

/-- Leaf `1556` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1556.ctxC.D := hx
  have hsrc : (pnodes ⟨(80432715846703 : Int), 999999999999⟩ ⟨(5027044740419 : Int), 62499999999⟩ ⟨(833795141173 : Int), 12499999999⟩ ⟨(92138329685931 : Int), 999999999999⟩).map PNode6.src = C549NLI1556.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1556.c549Cert C549NLI1556.ctxC
      C549NLI1556.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1556.c549Cert C549NLI1556.ctxC
      C549NLI1556.sStepC C549NLI1556.preC C549NLI1556.hstepC
      C549NLI1556.c549Check
      (hpre610_of_preC C549NLI1556.piLit C549NLI1556.preC fun _ => rfl)
      C549NLI1556.piSJet rfl (fun _ _ => rfl) ⟨(80432715846703 : Int), 999999999999⟩ ⟨(5027044740419 : Int), 62499999999⟩ ⟨(833795141173 : Int), 12499999999⟩ ⟨(92138329685931 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1556.leaf_pos x hmem

/-- Leaf `1557` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1557.ctxC.D := hx
  have hsrc : (pnodes ⟨(19703517276421 : Int), 249999999999⟩ ⟨(15762813821137 : Int), 199999999999⟩ ⟨(31168312451691 : Int), 499999999999⟩ ⟨(11549797193597 : Int), 124999999999⟩).map PNode6.src = C549NLI1557.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1557.c549Cert C549NLI1557.ctxC
      C549NLI1557.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1557.c549Cert C549NLI1557.ctxC
      C549NLI1557.sStepC C549NLI1557.preC C549NLI1557.hstepC
      C549NLI1557.c549Check
      (hpre610_of_preC C549NLI1557.piLit C549NLI1557.preC fun _ => rfl)
      C549NLI1557.piSJet rfl (fun _ _ => rfl) ⟨(19703517276421 : Int), 249999999999⟩ ⟨(15762813821137 : Int), 199999999999⟩ ⟨(31168312451691 : Int), 499999999999⟩ ⟨(11549797193597 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1557.leaf_pos x hmem

/-- Leaf `1558` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1558.ctxC.D := hx
  have hsrc : (pnodes ⟨(80512053919031 : Int), 999999999999⟩ ⟨(10064006739879 : Int), 124999999999⟩ ⟨(31861506810549 : Int), 499999999999⟩ ⟨(94359732871429 : Int), 999999999999⟩).map PNode6.src = C549NLI1558.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1558.c549Cert C549NLI1558.ctxC
      C549NLI1558.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1558.c549Cert C549NLI1558.ctxC
      C549NLI1558.sStepC C549NLI1558.preC C549NLI1558.hstepC
      C549NLI1558.c549Check
      (hpre610_of_preC C549NLI1558.piLit C549NLI1558.preC fun _ => rfl)
      C549NLI1558.piSJet rfl (fun _ _ => rfl) ⟨(80512053919031 : Int), 999999999999⟩ ⟨(10064006739879 : Int), 124999999999⟩ ⟨(31861506810549 : Int), 499999999999⟩ ⟨(94359732871429 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1558.leaf_pos x hmem

/-- Leaf `1559` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1559.ctxC.D := hx
  have hsrc : (pnodes ⟨(10038466132529 : Int), 124999999999⟩ ⟨(80307729060233 : Int), 999999999999⟩ ⟨(6360101049347 : Int), 99999999999⟩ ⟨(11761679141013 : Int), 124999999999⟩).map PNode6.src = C549NLI1559.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1559.c549Cert C549NLI1559.ctxC
      C549NLI1559.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1559.c549Cert C549NLI1559.ctxC
      C549NLI1559.sStepC C549NLI1559.preC C549NLI1559.hstepC
      C549NLI1559.c549Check
      (hpre610_of_preC C549NLI1559.piLit C549NLI1559.preC fun _ => rfl)
      C549NLI1559.piSJet rfl (fun _ _ => rfl) ⟨(10038466132529 : Int), 124999999999⟩ ⟨(80307729060233 : Int), 999999999999⟩ ⟨(6360101049347 : Int), 99999999999⟩ ⟨(11761679141013 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1559.leaf_pos x hmem

/-- Leaf `1560` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1560.ctxC.D := hx
  have hsrc : (pnodes ⟨(82266825519611 : Int), 999999999999⟩ ⟨(20566706379903 : Int), 249999999999⟩ ⟨(4079678608893 : Int), 62499999999⟩ ⟨(96306043989317 : Int), 999999999999⟩).map PNode6.src = C549NLI1560.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1560.c549Cert C549NLI1560.ctxC
      C549NLI1560.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1560.c549Cert C549NLI1560.ctxC
      C549NLI1560.sStepC C549NLI1560.preC C549NLI1560.hstepC
      C549NLI1560.c549Check
      (hpre610_of_preC C549NLI1560.piLit C549NLI1560.preC fun _ => rfl)
      C549NLI1560.piSJet rfl (fun _ _ => rfl) ⟨(82266825519611 : Int), 999999999999⟩ ⟨(20566706379903 : Int), 249999999999⟩ ⟨(4079678608893 : Int), 62499999999⟩ ⟨(96306043989317 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1560.leaf_pos x hmem

/-- Leaf `1561` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1561.ctxC.D := hx
  have hsrc : (pnodes ⟨(3174806208727 : Int), 39999999999⟩ ⟨(310039668821 : Int), 3906249999⟩ ⟨(65356086688513 : Int), 999999999999⟩ ⟨(91256917608903 : Int), 999999999999⟩).map PNode6.src = C549NLI1561.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1561.c549Cert C549NLI1561.ctxC
      C549NLI1561.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1561.c549Cert C549NLI1561.ctxC
      C549NLI1561.sStepC C549NLI1561.preC C549NLI1561.hstepC
      C549NLI1561.c549Check
      (hpre610_of_preC C549NLI1561.piLit C549NLI1561.preC fun _ => rfl)
      C549NLI1561.piSJet rfl (fun _ _ => rfl) ⟨(3174806208727 : Int), 39999999999⟩ ⟨(310039668821 : Int), 3906249999⟩ ⟨(65356086688513 : Int), 999999999999⟩ ⟨(91256917608903 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1561.leaf_pos x hmem

/-- Leaf `1562` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1562.ctxC.D := hx
  have hsrc : (pnodes ⟨(41434788028953 : Int), 499999999999⟩ ⟨(82869576057907 : Int), 999999999999⟩ ⟨(68821348903153 : Int), 999999999999⟩ ⟨(11857457573707 : Int), 124999999999⟩).map PNode6.src = C549NLI1562.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1562.c549Cert C549NLI1562.ctxC
      C549NLI1562.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1562.c549Cert C549NLI1562.ctxC
      C549NLI1562.sStepC C549NLI1562.preC C549NLI1562.hstepC
      C549NLI1562.c549Check
      (hpre610_of_preC C549NLI1562.piLit C549NLI1562.preC fun _ => rfl)
      C549NLI1562.piSJet rfl (fun _ _ => rfl) ⟨(41434788028953 : Int), 499999999999⟩ ⟨(82869576057907 : Int), 999999999999⟩ ⟨(68821348903153 : Int), 999999999999⟩ ⟨(11857457573707 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1562.leaf_pos x hmem

/-- Leaf `1563` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1563.ctxC.D := hx
  have hsrc : (pnodes ⟨(16145692644907 : Int), 199999999999⟩ ⟨(10091057903067 : Int), 124999999999⟩ ⟨(33159287434751 : Int), 499999999999⟩ ⟨(92930168279567 : Int), 999999999999⟩).map PNode6.src = C549NLI1563.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1563.c549Cert C549NLI1563.ctxC
      C549NLI1563.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1563.c549Cert C549NLI1563.ctxC
      C549NLI1563.sStepC C549NLI1563.preC C549NLI1563.hstepC
      C549NLI1563.c549Check
      (hpre610_of_preC C549NLI1563.piLit C549NLI1563.preC fun _ => rfl)
      C549NLI1563.piSJet rfl (fun _ _ => rfl) ⟨(16145692644907 : Int), 199999999999⟩ ⟨(10091057903067 : Int), 124999999999⟩ ⟨(33159287434751 : Int), 499999999999⟩ ⟨(92930168279567 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1563.leaf_pos x hmem

/-- Leaf `1564` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1564.ctxC.D := hx
  have hsrc : (pnodes ⟨(84399075548757 : Int), 999999999999⟩ ⟨(42199537774379 : Int), 499999999999⟩ ⟨(35011201398183 : Int), 499999999999⟩ ⟨(96660597006191 : Int), 999999999999⟩).map PNode6.src = C549NLI1564.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1564.c549Cert C549NLI1564.ctxC
      C549NLI1564.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1564.c549Cert C549NLI1564.ctxC
      C549NLI1564.sStepC C549NLI1564.preC C549NLI1564.hstepC
      C549NLI1564.c549Check
      (hpre610_of_preC C549NLI1564.piLit C549NLI1564.preC fun _ => rfl)
      C549NLI1564.piSJet rfl (fun _ _ => rfl) ⟨(84399075548757 : Int), 999999999999⟩ ⟨(42199537774379 : Int), 499999999999⟩ ⟨(35011201398183 : Int), 499999999999⟩ ⟨(96660597006191 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1564.leaf_pos x hmem

/-- Leaf `1565` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1565.ctxC.D := hx
  have hsrc : (pnodes ⟨(40499529078973 : Int), 499999999999⟩ ⟨(80999058157947 : Int), 999999999999⟩ ⟨(66909602999701 : Int), 999999999999⟩ ⟨(23244353980283 : Int), 249999999999⟩).map PNode6.src = C549NLI1565.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1565.c549Cert C549NLI1565.ctxC
      C549NLI1565.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1565.c549Cert C549NLI1565.ctxC
      C549NLI1565.sStepC C549NLI1565.preC C549NLI1565.hstepC
      C549NLI1565.c549Check
      (hpre610_of_preC C549NLI1565.piLit C549NLI1565.preC fun _ => rfl)
      C549NLI1565.piSJet rfl (fun _ _ => rfl) ⟨(40499529078973 : Int), 499999999999⟩ ⟨(80999058157947 : Int), 999999999999⟩ ⟨(66909602999701 : Int), 999999999999⟩ ⟨(23244353980283 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1565.leaf_pos x hmem

/-- Leaf `1566` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1566.ctxC.D := hx
  have hsrc : (pnodes ⟨(42314452259279 : Int), 499999999999⟩ ⟨(84628904518559 : Int), 999999999999⟩ ⟨(70477891073541 : Int), 999999999999⟩ ⟨(3869257257893 : Int), 39999999999⟩).map PNode6.src = C549NLI1566.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1566.c549Cert C549NLI1566.ctxC
      C549NLI1566.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1566.c549Cert C549NLI1566.ctxC
      C549NLI1566.sStepC C549NLI1566.preC C549NLI1566.hstepC
      C549NLI1566.c549Check
      (hpre610_of_preC C549NLI1566.piLit C549NLI1566.preC fun _ => rfl)
      C549NLI1566.piSJet rfl (fun _ _ => rfl) ⟨(42314452259279 : Int), 499999999999⟩ ⟨(84628904518559 : Int), 999999999999⟩ ⟨(70477891073541 : Int), 999999999999⟩ ⟨(3869257257893 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1566.leaf_pos x hmem

/-- Leaf `1567` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1567.ctxC.D := hx
  have hsrc : (pnodes ⟨(4135595587913 : Int), 49999999999⟩ ⟨(82711911758261 : Int), 999999999999⟩ ⟨(68286718031967 : Int), 999999999999⟩ ⟨(4748537889139 : Int), 49999999999⟩).map PNode6.src = C549NLI1567.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1567.c549Cert C549NLI1567.ctxC
      C549NLI1567.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1567.c549Cert C549NLI1567.ctxC
      C549NLI1567.sStepC C549NLI1567.preC C549NLI1567.hstepC
      C549NLI1567.c549Check
      (hpre610_of_preC C549NLI1567.piLit C549NLI1567.preC fun _ => rfl)
      C549NLI1567.piSJet rfl (fun _ _ => rfl) ⟨(4135595587913 : Int), 49999999999⟩ ⟨(82711911758261 : Int), 999999999999⟩ ⟨(68286718031967 : Int), 999999999999⟩ ⟨(4748537889139 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1567.leaf_pos x hmem

/-- Leaf `1568` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1568.ctxC.D := hx
  have hsrc : (pnodes ⟨(43245920288719 : Int), 499999999999⟩ ⟨(86491840577439 : Int), 999999999999⟩ ⟨(36036451340927 : Int), 499999999999⟩ ⟨(9882901229881 : Int), 99999999999⟩).map PNode6.src = C549NLI1568.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1568.c549Cert C549NLI1568.ctxC
      C549NLI1568.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1568.c549Cert C549NLI1568.ctxC
      C549NLI1568.sStepC C549NLI1568.preC C549NLI1568.hstepC
      C549NLI1568.c549Check
      (hpre610_of_preC C549NLI1568.piLit C549NLI1568.preC fun _ => rfl)
      C549NLI1568.piSJet rfl (fun _ _ => rfl) ⟨(43245920288719 : Int), 499999999999⟩ ⟨(86491840577439 : Int), 999999999999⟩ ⟨(36036451340927 : Int), 499999999999⟩ ⟨(9882901229881 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1568.leaf_pos x hmem

/-- Leaf `1569` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1569.ctxC.D := hx
  have hsrc : (pnodes ⟨(5294978915603 : Int), 62499999999⟩ ⟨(84719662649649 : Int), 999999999999⟩ ⟨(6739803159251 : Int), 99999999999⟩ ⟨(49528647812139 : Int), 499999999999⟩).map PNode6.src = C549NLI1569.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1569.c549Cert C549NLI1569.ctxC
      C549NLI1569.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1569.c549Cert C549NLI1569.ctxC
      C549NLI1569.sStepC C549NLI1569.preC C549NLI1569.hstepC
      C549NLI1569.c549Check
      (hpre610_of_preC C549NLI1569.piLit C549NLI1569.preC fun _ => rfl)
      C549NLI1569.piSJet rfl (fun _ _ => rfl) ⟨(5294978915603 : Int), 62499999999⟩ ⟨(84719662649649 : Int), 999999999999⟩ ⟨(6739803159251 : Int), 99999999999⟩ ⟨(49528647812139 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1569.leaf_pos x hmem

/-- Leaf `1570` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1570.ctxC.D := hx
  have hsrc : (pnodes ⟨(8635601148389 : Int), 99999999999⟩ ⟨(86356011483891 : Int), 999999999999⟩ ⟨(68625738021611 : Int), 999999999999⟩ ⟨(50510468023473 : Int), 499999999999⟩).map PNode6.src = C549NLI1570.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1570.c549Cert C549NLI1570.ctxC
      C549NLI1570.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1570.c549Cert C549NLI1570.ctxC
      C549NLI1570.sStepC C549NLI1570.preC C549NLI1570.hstepC
      C549NLI1570.c549Check
      (hpre610_of_preC C549NLI1570.piLit C549NLI1570.preC fun _ => rfl)
      C549NLI1570.piSJet rfl (fun _ _ => rfl) ⟨(8635601148389 : Int), 99999999999⟩ ⟨(86356011483891 : Int), 999999999999⟩ ⟨(68625738021611 : Int), 999999999999⟩ ⟨(50510468023473 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1570.leaf_pos x hmem

/-- Leaf `1571` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1571.ctxC.D := hx
  have hsrc : (pnodes ⟨(17316129181699 : Int), 199999999999⟩ ⟨(5411290369281 : Int), 62499999999⟩ ⟨(539616572541 : Int), 7812499999⟩ ⟨(4044081962507 : Int), 39999999999⟩).map PNode6.src = C549NLI1571.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1571.c549Cert C549NLI1571.ctxC
      C549NLI1571.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1571.c549Cert C549NLI1571.ctxC
      C549NLI1571.sStepC C549NLI1571.preC C549NLI1571.hstepC
      C549NLI1571.c549Check
      (hpre610_of_preC C549NLI1571.piLit C549NLI1571.preC fun _ => rfl)
      C549NLI1571.piSJet rfl (fun _ _ => rfl) ⟨(17316129181699 : Int), 199999999999⟩ ⟨(5411290369281 : Int), 62499999999⟩ ⟨(539616572541 : Int), 7812499999⟩ ⟨(4044081962507 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1571.leaf_pos x hmem

/-- Leaf `1572` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1572.ctxC.D := hx
  have hsrc : (pnodes ⟨(22127729059809 : Int), 249999999999⟩ ⟨(88510916239237 : Int), 999999999999⟩ ⟨(4416071621799 : Int), 62499999999⟩ ⟨(25831100820269 : Int), 249999999999⟩).map PNode6.src = C549NLI1572.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1572.c549Cert C549NLI1572.ctxC
      C549NLI1572.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1572.c549Cert C549NLI1572.ctxC
      C549NLI1572.sStepC C549NLI1572.preC C549NLI1572.hstepC
      C549NLI1572.c549Check
      (hpre610_of_preC C549NLI1572.piLit C549NLI1572.preC fun _ => rfl)
      C549NLI1572.piSJet rfl (fun _ _ => rfl) ⟨(22127729059809 : Int), 249999999999⟩ ⟨(88510916239237 : Int), 999999999999⟩ ⟨(4416071621799 : Int), 62499999999⟩ ⟨(25831100820269 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1572.leaf_pos x hmem

/-- Leaf `1573` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1573.ctxC.D := hx
  have hsrc : (pnodes ⟨(75345463951629 : Int), 999999999999⟩ ⟨(7534546395163 : Int), 99999999999⟩ ⟨(61239602387577 : Int), 999999999999⟩ ⟨(87198560627937 : Int), 999999999999⟩).map PNode6.src = C549NLI1573.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1573.c549Cert C549NLI1573.ctxC
      C549NLI1573.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1573.c549Cert C549NLI1573.ctxC
      C549NLI1573.sStepC C549NLI1573.preC C549NLI1573.hstepC
      C549NLI1573.c549Check
      (hpre610_of_preC C549NLI1573.piLit C549NLI1573.preC fun _ => rfl)
      C549NLI1573.piSJet rfl (fun _ _ => rfl) ⟨(75345463951629 : Int), 999999999999⟩ ⟨(7534546395163 : Int), 99999999999⟩ ⟨(61239602387577 : Int), 999999999999⟩ ⟨(87198560627937 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1573.leaf_pos x hmem

/-- Leaf `1574` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1574.ctxC.D := hx
  have hsrc : (pnodes ⟨(38608867805529 : Int), 499999999999⟩ ⟨(77217735611059 : Int), 999999999999⟩ ⟨(62949520080161 : Int), 999999999999⟩ ⟨(89232927260491 : Int), 999999999999⟩).map PNode6.src = C549NLI1574.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1574.c549Cert C549NLI1574.ctxC
      C549NLI1574.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1574.c549Cert C549NLI1574.ctxC
      C549NLI1574.sStepC C549NLI1574.preC C549NLI1574.hstepC
      C549NLI1574.c549Check
      (hpre610_of_preC C549NLI1574.piLit C549NLI1574.preC fun _ => rfl)
      C549NLI1574.piSJet rfl (fun _ _ => rfl) ⟨(38608867805529 : Int), 499999999999⟩ ⟨(77217735611059 : Int), 999999999999⟩ ⟨(62949520080161 : Int), 999999999999⟩ ⟨(89232927260491 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1574.leaf_pos x hmem

/-- Leaf `1575` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1575.ctxC.D := hx
  have hsrc : (pnodes ⟨(38325981493813 : Int), 499999999999⟩ ⟨(76651962987627 : Int), 999999999999⟩ ⟨(1944624284571 : Int), 31249999999⟩ ⟨(44381093173147 : Int), 499999999999⟩).map PNode6.src = C549NLI1575.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1575.c549Cert C549NLI1575.ctxC
      C549NLI1575.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1575.c549Cert C549NLI1575.ctxC
      C549NLI1575.sStepC C549NLI1575.preC C549NLI1575.hstepC
      C549NLI1575.c549Check
      (hpre610_of_preC C549NLI1575.piLit C549NLI1575.preC fun _ => rfl)
      C549NLI1575.piSJet rfl (fun _ _ => rfl) ⟨(38325981493813 : Int), 499999999999⟩ ⟨(76651962987627 : Int), 999999999999⟩ ⟨(1944624284571 : Int), 31249999999⟩ ⟨(44381093173147 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1575.leaf_pos x hmem

/-- Leaf `1576` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1576.ctxC.D := hx
  have hsrc : (pnodes ⟨(39370841211217 : Int), 499999999999⟩ ⟨(15748336484487 : Int), 199999999999⟩ ⟨(64236392140621 : Int), 999999999999⟩ ⟨(90962580362407 : Int), 999999999999⟩).map PNode6.src = C549NLI1576.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1576.c549Cert C549NLI1576.ctxC
      C549NLI1576.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1576.c549Cert C549NLI1576.ctxC
      C549NLI1576.sStepC C549NLI1576.preC C549NLI1576.hstepC
      C549NLI1576.c549Check
      (hpre610_of_preC C549NLI1576.piLit C549NLI1576.preC fun _ => rfl)
      C549NLI1576.piSJet rfl (fun _ _ => rfl) ⟨(39370841211217 : Int), 499999999999⟩ ⟨(15748336484487 : Int), 199999999999⟩ ⟨(64236392140621 : Int), 999999999999⟩ ⟨(90962580362407 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1576.leaf_pos x hmem

/-- Leaf `1577` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1577.ctxC.D := hx
  have hsrc : (pnodes ⟨(15634944745059 : Int), 199999999999⟩ ⟨(4885920232831 : Int), 62499999999⟩ ⟨(61717960431993 : Int), 999999999999⟩ ⟨(91724959630231 : Int), 999999999999⟩).map PNode6.src = C549NLI1577.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1577.c549Cert C549NLI1577.ctxC
      C549NLI1577.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1577.c549Cert C549NLI1577.ctxC
      C549NLI1577.sStepC C549NLI1577.preC C549NLI1577.hstepC
      C549NLI1577.c549Check
      (hpre610_of_preC C549NLI1577.piLit C549NLI1577.preC fun _ => rfl)
      C549NLI1577.piSJet rfl (fun _ _ => rfl) ⟨(15634944745059 : Int), 199999999999⟩ ⟨(4885920232831 : Int), 62499999999⟩ ⟨(61717960431993 : Int), 999999999999⟩ ⟨(91724959630231 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1577.leaf_pos x hmem

/-- Leaf `1578` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1578.ctxC.D := hx
  have hsrc : (pnodes ⟨(39336955902317 : Int), 499999999999⟩ ⟨(15734782360927 : Int), 199999999999⟩ ⟨(12844865579121 : Int), 199999999999⟩ ⟨(90853753382261 : Int), 999999999999⟩).map PNode6.src = C549NLI1578.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1578.c549Cert C549NLI1578.ctxC
      C549NLI1578.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1578.c549Cert C549NLI1578.ctxC
      C549NLI1578.sStepC C549NLI1578.preC C549NLI1578.hstepC
      C549NLI1578.c549Check
      (hpre610_of_preC C549NLI1578.piLit C549NLI1578.preC fun _ => rfl)
      C549NLI1578.piSJet rfl (fun _ _ => rfl) ⟨(39336955902317 : Int), 499999999999⟩ ⟨(15734782360927 : Int), 199999999999⟩ ⟨(12844865579121 : Int), 199999999999⟩ ⟨(90853753382261 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1578.leaf_pos x hmem

/-- Leaf `1579` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1579.ctxC.D := hx
  have hsrc : (pnodes ⟨(80870811107111 : Int), 999999999999⟩ ⟨(10108851388389 : Int), 124999999999⟩ ⟨(66285897141903 : Int), 999999999999⟩ ⟨(93200622413893 : Int), 999999999999⟩).map PNode6.src = C549NLI1579.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1579.c549Cert C549NLI1579.ctxC
      C549NLI1579.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1579.c549Cert C549NLI1579.ctxC
      C549NLI1579.sStepC C549NLI1579.preC C549NLI1579.hstepC
      C549NLI1579.c549Check
      (hpre610_of_preC C549NLI1579.piLit C549NLI1579.preC fun _ => rfl)
      C549NLI1579.piSJet rfl (fun _ _ => rfl) ⟨(80870811107111 : Int), 999999999999⟩ ⟨(10108851388389 : Int), 124999999999⟩ ⟨(66285897141903 : Int), 999999999999⟩ ⟨(93200622413893 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1579.leaf_pos x hmem

/-- Leaf `1580` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1580.ctxC.D := hx
  have hsrc : (pnodes ⟨(39612250077031 : Int), 499999999999⟩ ⟨(79224500154063 : Int), 999999999999⟩ ⟨(12566162568051 : Int), 199999999999⟩ ⟨(1449451994973 : Int), 15624999999⟩).map PNode6.src = C549NLI1580.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1580.c549Cert C549NLI1580.ctxC
      C549NLI1580.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1580.c549Cert C549NLI1580.ctxC
      C549NLI1580.sStepC C549NLI1580.preC C549NLI1580.hstepC
      C549NLI1580.c549Check
      (hpre610_of_preC C549NLI1580.piLit C549NLI1580.preC fun _ => rfl)
      C549NLI1580.piSJet rfl (fun _ _ => rfl) ⟨(39612250077031 : Int), 499999999999⟩ ⟨(79224500154063 : Int), 999999999999⟩ ⟨(12566162568051 : Int), 199999999999⟩ ⟨(1449451994973 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1580.leaf_pos x hmem

/-- Leaf `1581` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1581.ctxC.D := hx
  have hsrc : (pnodes ⟨(8085900216411 : Int), 99999999999⟩ ⟨(80859002164111 : Int), 999999999999⟩ ⟨(64120996974919 : Int), 999999999999⟩ ⟨(47341457014159 : Int), 499999999999⟩).map PNode6.src = C549NLI1581.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1581.c549Cert C549NLI1581.ctxC
      C549NLI1581.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1581.c549Cert C549NLI1581.ctxC
      C549NLI1581.sStepC C549NLI1581.preC C549NLI1581.hstepC
      C549NLI1581.c549Check
      (hpre610_of_preC C549NLI1581.piLit C549NLI1581.preC fun _ => rfl)
      C549NLI1581.piSJet rfl (fun _ _ => rfl) ⟨(8085900216411 : Int), 99999999999⟩ ⟨(80859002164111 : Int), 999999999999⟩ ⟨(64120996974919 : Int), 999999999999⟩ ⟨(47341457014159 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1581.leaf_pos x hmem

/-- Leaf `1582` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1582.ctxC.D := hx
  have hsrc : (pnodes ⟨(40610381308369 : Int), 499999999999⟩ ⟨(81220762616739 : Int), 999999999999⟩ ⟨(64676298494397 : Int), 999999999999⟩ ⟨(9492418539631 : Int), 99999999999⟩).map PNode6.src = C549NLI1582.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1582.c549Cert C549NLI1582.ctxC
      C549NLI1582.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1582.c549Cert C549NLI1582.ctxC
      C549NLI1582.sStepC C549NLI1582.preC C549NLI1582.hstepC
      C549NLI1582.c549Check
      (hpre610_of_preC C549NLI1582.piLit C549NLI1582.preC fun _ => rfl)
      C549NLI1582.piSJet rfl (fun _ _ => rfl) ⟨(40610381308369 : Int), 499999999999⟩ ⟨(81220762616739 : Int), 999999999999⟩ ⟨(64676298494397 : Int), 999999999999⟩ ⟨(9492418539631 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1582.leaf_pos x hmem

/-- Leaf `1583` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1583.ctxC.D := hx
  have hsrc : (pnodes ⟨(41525770469689 : Int), 499999999999⟩ ⟨(83051540939379 : Int), 999999999999⟩ ⟨(8269663314057 : Int), 124999999999⟩ ⟨(97048069016479 : Int), 999999999999⟩).map PNode6.src = C549NLI1583.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1583.c549Cert C549NLI1583.ctxC
      C549NLI1583.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1583.c549Cert C549NLI1583.ctxC
      C549NLI1583.sStepC C549NLI1583.preC C549NLI1583.hstepC
      C549NLI1583.c549Check
      (hpre610_of_preC C549NLI1583.piLit C549NLI1583.preC fun _ => rfl)
      C549NLI1583.piSJet rfl (fun _ _ => rfl) ⟨(41525770469689 : Int), 499999999999⟩ ⟨(83051540939379 : Int), 999999999999⟩ ⟨(8269663314057 : Int), 124999999999⟩ ⟨(97048069016479 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1583.leaf_pos x hmem

/-- Leaf `1584` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1584.ctxC.D := hx
  have hsrc : (pnodes ⟨(40286647086837 : Int), 499999999999⟩ ⟨(3222931766947 : Int), 39999999999⟩ ⟨(65680026597969 : Int), 999999999999⟩ ⟨(11639269182173 : Int), 124999999999⟩).map PNode6.src = C549NLI1584.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1584.c549Cert C549NLI1584.ctxC
      C549NLI1584.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1584.c549Cert C549NLI1584.ctxC
      C549NLI1584.sStepC C549NLI1584.preC C549NLI1584.hstepC
      C549NLI1584.c549Check
      (hpre610_of_preC C549NLI1584.piLit C549NLI1584.preC fun _ => rfl)
      C549NLI1584.piSJet rfl (fun _ _ => rfl) ⟨(40286647086837 : Int), 499999999999⟩ ⟨(3222931766947 : Int), 39999999999⟩ ⟨(65680026597969 : Int), 999999999999⟩ ⟨(11639269182173 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1584.leaf_pos x hmem

/-- Leaf `1585` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1585.ctxC.D := hx
  have hsrc : (pnodes ⟨(82730294942883 : Int), 999999999999⟩ ⟨(20682573735721 : Int), 249999999999⟩ ⟨(67711171942031 : Int), 999999999999⟩ ⟨(4770691930137 : Int), 49999999999⟩).map PNode6.src = C549NLI1585.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1585.c549Cert C549NLI1585.ctxC
      C549NLI1585.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1585.c549Cert C549NLI1585.ctxC
      C549NLI1585.sStepC C549NLI1585.preC C549NLI1585.hstepC
      C549NLI1585.c549Check
      (hpre610_of_preC C549NLI1585.piLit C549NLI1585.preC fun _ => rfl)
      C549NLI1585.piSJet rfl (fun _ _ => rfl) ⟨(82730294942883 : Int), 999999999999⟩ ⟨(20682573735721 : Int), 249999999999⟩ ⟨(67711171942031 : Int), 999999999999⟩ ⟨(4770691930137 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1585.leaf_pos x hmem

/-- Leaf `1586` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1586.ctxC.D := hx
  have hsrc : (pnodes ⟨(81761502936719 : Int), 999999999999⟩ ⟨(1022018786709 : Int), 12499999999⟩ ⟨(66458565109751 : Int), 999999999999⟩ ⟨(18924212901461 : Int), 199999999999⟩).map PNode6.src = C549NLI1586.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1586.c549Cert C549NLI1586.ctxC
      C549NLI1586.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1586.c549Cert C549NLI1586.ctxC
      C549NLI1586.sStepC C549NLI1586.preC C549NLI1586.hstepC
      C549NLI1586.c549Check
      (hpre610_of_preC C549NLI1586.piLit C549NLI1586.preC fun _ => rfl)
      C549NLI1586.piSJet rfl (fun _ _ => rfl) ⟨(81761502936719 : Int), 999999999999⟩ ⟨(1022018786709 : Int), 12499999999⟩ ⟨(66458565109751 : Int), 999999999999⟩ ⟨(18924212901461 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1586.leaf_pos x hmem

/-- Leaf `1587` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1587.ctxC.D := hx
  have hsrc : (pnodes ⟨(84174780396183 : Int), 999999999999⟩ ⟨(10521847549523 : Int), 124999999999⟩ ⟨(68821068099489 : Int), 999999999999⟩ ⟨(19426217228413 : Int), 199999999999⟩).map PNode6.src = C549NLI1587.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1587.c549Cert C549NLI1587.ctxC
      C549NLI1587.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1587.c549Cert C549NLI1587.ctxC
      C549NLI1587.sStepC C549NLI1587.preC C549NLI1587.hstepC
      C549NLI1587.c549Check
      (hpre610_of_preC C549NLI1587.piLit C549NLI1587.preC fun _ => rfl)
      C549NLI1587.piSJet rfl (fun _ _ => rfl) ⟨(84174780396183 : Int), 999999999999⟩ ⟨(10521847549523 : Int), 124999999999⟩ ⟨(68821068099489 : Int), 999999999999⟩ ⟨(19426217228413 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1587.leaf_pos x hmem

/-- Leaf `1588` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1588.ctxC.D := hx
  have hsrc : (pnodes ⟨(83826882649409 : Int), 999999999999⟩ ⟨(8382688264941 : Int), 99999999999⟩ ⟨(33228907660487 : Int), 499999999999⟩ ⟨(49084751431069 : Int), 499999999999⟩).map PNode6.src = C549NLI1588.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1588.c549Cert C549NLI1588.ctxC
      C549NLI1588.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1588.c549Cert C549NLI1588.ctxC
      C549NLI1588.sStepC C549NLI1588.preC C549NLI1588.hstepC
      C549NLI1588.c549Check
      (hpre610_of_preC C549NLI1588.piLit C549NLI1588.preC fun _ => rfl)
      C549NLI1588.piSJet rfl (fun _ _ => rfl) ⟨(83826882649409 : Int), 999999999999⟩ ⟨(8382688264941 : Int), 99999999999⟩ ⟨(33228907660487 : Int), 499999999999⟩ ⟨(49084751431069 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1588.leaf_pos x hmem

/-- Leaf `1589` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1589.ctxC.D := hx
  have hsrc : (pnodes ⟨(16823836490333 : Int), 199999999999⟩ ⟨(42059591225833 : Int), 499999999999⟩ ⟨(8601009392811 : Int), 124999999999⟩ ⟨(24260980127381 : Int), 249999999999⟩).map PNode6.src = C549NLI1589.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1589.c549Cert C549NLI1589.ctxC
      C549NLI1589.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1589.c549Cert C549NLI1589.ctxC
      C549NLI1589.sStepC C549NLI1589.preC C549NLI1589.hstepC
      C549NLI1589.c549Check
      (hpre610_of_preC C549NLI1589.piLit C549NLI1589.preC fun _ => rfl)
      C549NLI1589.piSJet rfl (fun _ _ => rfl) ⟨(16823836490333 : Int), 199999999999⟩ ⟨(42059591225833 : Int), 499999999999⟩ ⟨(8601009392811 : Int), 124999999999⟩ ⟨(24260980127381 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1589.leaf_pos x hmem

/-- Leaf `1590` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1590.ctxC.D := hx
  have hsrc : (pnodes ⟨(1082540116663 : Int), 12499999999⟩ ⟨(86603209333041 : Int), 999999999999⟩ ⟨(17803160317499 : Int), 249999999999⟩ ⟨(99644324760197 : Int), 999999999999⟩).map PNode6.src = C549NLI1590.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1590.c549Cert C549NLI1590.ctxC
      C549NLI1590.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1590.c549Cert C549NLI1590.ctxC
      C549NLI1590.sStepC C549NLI1590.preC C549NLI1590.hstepC
      C549NLI1590.c549Check
      (hpre610_of_preC C549NLI1590.piLit C549NLI1590.preC fun _ => rfl)
      C549NLI1590.piSJet rfl (fun _ _ => rfl) ⟨(1082540116663 : Int), 12499999999⟩ ⟨(86603209333041 : Int), 999999999999⟩ ⟨(17803160317499 : Int), 249999999999⟩ ⟨(99644324760197 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1590.leaf_pos x hmem

/-- Leaf `1591` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1591.ctxC.D := hx
  have hsrc : (pnodes ⟨(85027018042301 : Int), 999999999999⟩ ⟨(42513509021151 : Int), 499999999999⟩ ⟨(13549609635067 : Int), 199999999999⟩ ⟨(49672400693857 : Int), 499999999999⟩).map PNode6.src = C549NLI1591.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1591.c549Cert C549NLI1591.ctxC
      C549NLI1591.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1591.c549Cert C549NLI1591.ctxC
      C549NLI1591.sStepC C549NLI1591.preC C549NLI1591.hstepC
      C549NLI1591.c549Check
      (hpre610_of_preC C549NLI1591.piLit C549NLI1591.preC fun _ => rfl)
      C549NLI1591.piSJet rfl (fun _ _ => rfl) ⟨(85027018042301 : Int), 999999999999⟩ ⟨(42513509021151 : Int), 499999999999⟩ ⟨(13549609635067 : Int), 199999999999⟩ ⟨(49672400693857 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1591.leaf_pos x hmem

/-- Leaf `1592` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1592.ctxC.D := hx
  have hsrc : (pnodes ⟨(21650206457439 : Int), 249999999999⟩ ⟨(86600825829757 : Int), 999999999999⟩ ⟨(68857349935637 : Int), 999999999999⟩ ⟨(4051285510281 : Int), 39999999999⟩).map PNode6.src = C549NLI1592.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1592.c549Cert C549NLI1592.ctxC
      C549NLI1592.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1592.c549Cert C549NLI1592.ctxC
      C549NLI1592.sStepC C549NLI1592.preC C549NLI1592.hstepC
      C549NLI1592.c549Check
      (hpre610_of_preC C549NLI1592.piLit C549NLI1592.preC fun _ => rfl)
      C549NLI1592.piSJet rfl (fun _ _ => rfl) ⟨(21650206457439 : Int), 249999999999⟩ ⟨(86600825829757 : Int), 999999999999⟩ ⟨(68857349935637 : Int), 999999999999⟩ ⟨(4051285510281 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1592.leaf_pos x hmem

/-- Leaf `1593` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1593.ctxC.D := hx
  have hsrc : (pnodes ⟨(17458767249419 : Int), 199999999999⟩ ⟨(10911729530887 : Int), 124999999999⟩ ⟨(69866232733061 : Int), 999999999999⟩ ⟨(50889923406209 : Int), 499999999999⟩).map PNode6.src = C549NLI1593.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1593.c549Cert C549NLI1593.ctxC
      C549NLI1593.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1593.c549Cert C549NLI1593.ctxC
      C549NLI1593.sStepC C549NLI1593.preC C549NLI1593.hstepC
      C549NLI1593.c549Check
      (hpre610_of_preC C549NLI1593.piLit C549NLI1593.preC fun _ => rfl)
      C549NLI1593.piSJet rfl (fun _ _ => rfl) ⟨(17458767249419 : Int), 199999999999⟩ ⟨(10911729530887 : Int), 124999999999⟩ ⟨(69866232733061 : Int), 999999999999⟩ ⟨(50889923406209 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1593.leaf_pos x hmem

/-- Leaf `1594` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1594.ctxC.D := hx
  have hsrc : (pnodes ⟨(44549207088623 : Int), 499999999999⟩ ⟨(89098414177247 : Int), 999999999999⟩ ⟨(556751957283 : Int), 7812499999⟩ ⟨(103915645664553 : Int), 999999999999⟩).map PNode6.src = C549NLI1594.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1594.c549Cert C549NLI1594.ctxC
      C549NLI1594.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1594.c549Cert C549NLI1594.ctxC
      C549NLI1594.sStepC C549NLI1594.preC C549NLI1594.hstepC
      C549NLI1594.c549Check
      (hpre610_of_preC C549NLI1594.piLit C549NLI1594.preC fun _ => rfl)
      C549NLI1594.piSJet rfl (fun _ _ => rfl) ⟨(44549207088623 : Int), 499999999999⟩ ⟨(89098414177247 : Int), 999999999999⟩ ⟨(556751957283 : Int), 7812499999⟩ ⟨(103915645664553 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1594.leaf_pos x hmem

/-- Leaf `1595` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1595.ctxC.D := hx
  have hsrc : (pnodes ⟨(3236449227239 : Int), 39999999999⟩ ⟨(5056951917561 : Int), 62499999999⟩ ⟨(8142256269463 : Int), 124999999999⟩ ⟨(94075974204539 : Int), 999999999999⟩).map PNode6.src = C549NLI1595.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1595.c549Cert C549NLI1595.ctxC
      C549NLI1595.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1595.c549Cert C549NLI1595.ctxC
      C549NLI1595.sStepC C549NLI1595.preC C549NLI1595.hstepC
      C549NLI1595.c549Check
      (hpre610_of_preC C549NLI1595.piLit C549NLI1595.preC fun _ => rfl)
      C549NLI1595.piSJet rfl (fun _ _ => rfl) ⟨(3236449227239 : Int), 39999999999⟩ ⟨(5056951917561 : Int), 62499999999⟩ ⟨(8142256269463 : Int), 124999999999⟩ ⟨(94075974204539 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1595.leaf_pos x hmem

/-- Leaf `1596` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1596.ctxC.D := hx
  have hsrc : (pnodes ⟨(20680508874897 : Int), 249999999999⟩ ⟨(82722035499589 : Int), 999999999999⟩ ⟨(33343058853069 : Int), 499999999999⟩ ⟨(12014855401019 : Int), 124999999999⟩).map PNode6.src = C549NLI1596.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1596.c549Cert C549NLI1596.ctxC
      C549NLI1596.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1596.c549Cert C549NLI1596.ctxC
      C549NLI1596.sStepC C549NLI1596.preC C549NLI1596.hstepC
      C549NLI1596.c549Check
      (hpre610_of_preC C549NLI1596.piLit C549NLI1596.preC fun _ => rfl)
      C549NLI1596.piSJet rfl (fun _ _ => rfl) ⟨(20680508874897 : Int), 249999999999⟩ ⟨(82722035499589 : Int), 999999999999⟩ ⟨(33343058853069 : Int), 499999999999⟩ ⟨(12014855401019 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1596.leaf_pos x hmem

/-- Leaf `1597` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1597.ctxC.D := hx
  have hsrc : (pnodes ⟨(16512701869723 : Int), 199999999999⟩ ⟨(10320438668577 : Int), 124999999999⟩ ⟨(33279399776441 : Int), 499999999999⟩ ⟨(23983578176011 : Int), 249999999999⟩).map PNode6.src = C549NLI1597.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1597.c549Cert C549NLI1597.ctxC
      C549NLI1597.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1597.c549Cert C549NLI1597.ctxC
      C549NLI1597.sStepC C549NLI1597.preC C549NLI1597.hstepC
      C549NLI1597.c549Check
      (hpre610_of_preC C549NLI1597.piLit C549NLI1597.preC fun _ => rfl)
      C549NLI1597.piSJet rfl (fun _ _ => rfl) ⟨(16512701869723 : Int), 199999999999⟩ ⟨(10320438668577 : Int), 124999999999⟩ ⟨(33279399776441 : Int), 499999999999⟩ ⟨(23983578176011 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1597.leaf_pos x hmem

/-- Leaf `1598` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1598.ctxC.D := hx
  have hsrc : (pnodes ⟨(84648952417123 : Int), 999999999999⟩ ⟨(21162238104281 : Int), 249999999999⟩ ⟨(34202694371069 : Int), 499999999999⟩ ⟨(98242521759521 : Int), 999999999999⟩).map PNode6.src = C549NLI1598.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1598.c549Cert C549NLI1598.ctxC
      C549NLI1598.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1598.c549Cert C549NLI1598.ctxC
      C549NLI1598.sStepC C549NLI1598.preC C549NLI1598.hstepC
      C549NLI1598.c549Check
      (hpre610_of_preC C549NLI1598.piLit C549NLI1598.preC fun _ => rfl)
      C549NLI1598.piSJet rfl (fun _ _ => rfl) ⟨(84648952417123 : Int), 999999999999⟩ ⟨(21162238104281 : Int), 249999999999⟩ ⟨(34202694371069 : Int), 499999999999⟩ ⟨(98242521759521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1598.leaf_pos x hmem

/-- Leaf `1599` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1599.ctxC.D := hx
  have hsrc : (pnodes ⟨(84156622618561 : Int), 999999999999⟩ ⟨(42078311309281 : Int), 499999999999⟩ ⟨(34147229530077 : Int), 499999999999⟩ ⟨(9747071930999 : Int), 99999999999⟩).map PNode6.src = C549NLI1599.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1599.c549Cert C549NLI1599.ctxC
      C549NLI1599.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1599.c549Cert C549NLI1599.ctxC
      C549NLI1599.sStepC C549NLI1599.preC C549NLI1599.hstepC
      C549NLI1599.c549Check
      (hpre610_of_preC C549NLI1599.piLit C549NLI1599.preC fun _ => rfl)
      C549NLI1599.piSJet rfl (fun _ _ => rfl) ⟨(84156622618561 : Int), 999999999999⟩ ⟨(42078311309281 : Int), 499999999999⟩ ⟨(34147229530077 : Int), 499999999999⟩ ⟨(9747071930999 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1599.leaf_pos x hmem

/-- Leaf `1600` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1600.ctxC.D := hx
  have hsrc : (pnodes ⟨(10769004037173 : Int), 124999999999⟩ ⟨(17230406459477 : Int), 199999999999⟩ ⟨(35017698647569 : Int), 499999999999⟩ ⟨(24924120425367 : Int), 249999999999⟩).map PNode6.src = C549NLI1600.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1600.c549Cert C549NLI1600.ctxC
      C549NLI1600.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1600.c549Cert C549NLI1600.ctxC
      C549NLI1600.sStepC C549NLI1600.preC C549NLI1600.hstepC
      C549NLI1600.c549Check
      (hpre610_of_preC C549NLI1600.piLit C549NLI1600.preC fun _ => rfl)
      C549NLI1600.piSJet rfl (fun _ _ => rfl) ⟨(10769004037173 : Int), 124999999999⟩ ⟨(17230406459477 : Int), 199999999999⟩ ⟨(35017698647569 : Int), 499999999999⟩ ⟨(24924120425367 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1600.leaf_pos x hmem

/-- Leaf `1601` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1601.ctxC.D := hx
  have hsrc : (pnodes ⟨(21503182497701 : Int), 249999999999⟩ ⟨(17202545998161 : Int), 199999999999⟩ ⟨(69893616074163 : Int), 999999999999⟩ ⟨(99555320666551 : Int), 999999999999⟩).map PNode6.src = C549NLI1601.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1601.c549Cert C549NLI1601.ctxC
      C549NLI1601.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1601.c549Cert C549NLI1601.ctxC
      C549NLI1601.sStepC C549NLI1601.preC C549NLI1601.hstepC
      C549NLI1601.c549Check
      (hpre610_of_preC C549NLI1601.piLit C549NLI1601.preC fun _ => rfl)
      C549NLI1601.piSJet rfl (fun _ _ => rfl) ⟨(21503182497701 : Int), 249999999999⟩ ⟨(17202545998161 : Int), 199999999999⟩ ⟨(69893616074163 : Int), 999999999999⟩ ⟨(99555320666551 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1601.leaf_pos x hmem

/-- Leaf `1602` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1602.ctxC.D := hx
  have hsrc : (pnodes ⟨(22059565889703 : Int), 249999999999⟩ ⟨(88238263558813 : Int), 999999999999⟩ ⟨(71897775448609 : Int), 999999999999⟩ ⟨(101993589000929 : Int), 999999999999⟩).map PNode6.src = C549NLI1602.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1602.c549Cert C549NLI1602.ctxC
      C549NLI1602.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1602.c549Cert C549NLI1602.ctxC
      C549NLI1602.sStepC C549NLI1602.preC C549NLI1602.hstepC
      C549NLI1602.c549Check
      (hpre610_of_preC C549NLI1602.piLit C549NLI1602.preC fun _ => rfl)
      C549NLI1602.piSJet rfl (fun _ _ => rfl) ⟨(22059565889703 : Int), 249999999999⟩ ⟨(88238263558813 : Int), 999999999999⟩ ⟨(71897775448609 : Int), 999999999999⟩ ⟨(101993589000929 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1602.leaf_pos x hmem

/-- Leaf `1603` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1603.ctxC.D := hx
  have hsrc : (pnodes ⟨(10885983910789 : Int), 124999999999⟩ ⟨(87087871286313 : Int), 999999999999⟩ ⟨(70505046794657 : Int), 999999999999⟩ ⟨(50491665220227 : Int), 499999999999⟩).map PNode6.src = C549NLI1603.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1603.c549Cert C549NLI1603.ctxC
      C549NLI1603.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1603.c549Cert C549NLI1603.ctxC
      C549NLI1603.sStepC C549NLI1603.preC C549NLI1603.hstepC
      C549NLI1603.c549Check
      (hpre610_of_preC C549NLI1603.piLit C549NLI1603.preC fun _ => rfl)
      C549NLI1603.piSJet rfl (fun _ _ => rfl) ⟨(10885983910789 : Int), 124999999999⟩ ⟨(87087871286313 : Int), 999999999999⟩ ⟨(70505046794657 : Int), 999999999999⟩ ⟨(50491665220227 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1603.leaf_pos x hmem

/-- Leaf `1604` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1604.ctxC.D := hx
  have hsrc : (pnodes ⟨(44434490449407 : Int), 499999999999⟩ ⟨(17773796179763 : Int), 199999999999⟩ ⟨(71967955318569 : Int), 999999999999⟩ ⟨(51516999474087 : Int), 499999999999⟩).map PNode6.src = C549NLI1604.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1604.c549Cert C549NLI1604.ctxC
      C549NLI1604.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1604.c549Cert C549NLI1604.ctxC
      C549NLI1604.sStepC C549NLI1604.preC C549NLI1604.hstepC
      C549NLI1604.c549Check
      (hpre610_of_preC C549NLI1604.piLit C549NLI1604.preC fun _ => rfl)
      C549NLI1604.piSJet rfl (fun _ _ => rfl) ⟨(44434490449407 : Int), 499999999999⟩ ⟨(17773796179763 : Int), 199999999999⟩ ⟨(71967955318569 : Int), 999999999999⟩ ⟨(51516999474087 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1604.leaf_pos x hmem

/-- Leaf `1605` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1605.ctxC.D := hx
  have hsrc : (pnodes ⟨(89045890475029 : Int), 999999999999⟩ ⟨(8904589047503 : Int), 99999999999⟩ ⟨(36128334986221 : Int), 499999999999⟩ ⟨(51568679606607 : Int), 499999999999⟩).map PNode6.src = C549NLI1605.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1605.c549Cert C549NLI1605.ctxC
      C549NLI1605.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1605.c549Cert C549NLI1605.ctxC
      C549NLI1605.sStepC C549NLI1605.preC C549NLI1605.hstepC
      C549NLI1605.c549Check
      (hpre610_of_preC C549NLI1605.piLit C549NLI1605.preC fun _ => rfl)
      C549NLI1605.piSJet rfl (fun _ _ => rfl) ⟨(89045890475029 : Int), 999999999999⟩ ⟨(8904589047503 : Int), 99999999999⟩ ⟨(36128334986221 : Int), 499999999999⟩ ⟨(51568679606607 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1605.leaf_pos x hmem

/-- Leaf `1606` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1606.ctxC.D := hx
  have hsrc : (pnodes ⟨(22783654695167 : Int), 249999999999⟩ ⟨(91134618780669 : Int), 999999999999⟩ ⟨(74057889725347 : Int), 999999999999⟩ ⟨(13185258369923 : Int), 124999999999⟩).map PNode6.src = C549NLI1606.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1606.c549Cert C549NLI1606.ctxC
      C549NLI1606.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1606.c549Cert C549NLI1606.ctxC
      C549NLI1606.sStepC C549NLI1606.preC C549NLI1606.hstepC
      C549NLI1606.c549Check
      (hpre610_of_preC C549NLI1606.piLit C549NLI1606.preC fun _ => rfl)
      C549NLI1606.piSJet rfl (fun _ _ => rfl) ⟨(22783654695167 : Int), 249999999999⟩ ⟨(91134618780669 : Int), 999999999999⟩ ⟨(74057889725347 : Int), 999999999999⟩ ⟨(13185258369923 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1606.leaf_pos x hmem

/-- Leaf `1607` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1607.ctxC.D := hx
  have hsrc : (pnodes ⟨(1813649545139 : Int), 19999999999⟩ ⟨(90682477256951 : Int), 999999999999⟩ ⟨(74038606745113 : Int), 999999999999⟩ ⟨(52356728493473 : Int), 499999999999⟩).map PNode6.src = C549NLI1607.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1607.c549Cert C549NLI1607.ctxC
      C549NLI1607.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1607.c549Cert C549NLI1607.ctxC
      C549NLI1607.sStepC C549NLI1607.preC C549NLI1607.hstepC
      C549NLI1607.c549Check
      (hpre610_of_preC C549NLI1607.piLit C549NLI1607.preC fun _ => rfl)
      C549NLI1607.piSJet rfl (fun _ _ => rfl) ⟨(1813649545139 : Int), 19999999999⟩ ⟨(90682477256951 : Int), 999999999999⟩ ⟨(74038606745113 : Int), 999999999999⟩ ⟨(52356728493473 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1607.leaf_pos x hmem

/-- Leaf `1608` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1608.ctxC.D := hx
  have hsrc : (pnodes ⟨(23170333360461 : Int), 249999999999⟩ ⟨(18536266688369 : Int), 199999999999⟩ ⟨(18929295044999 : Int), 249999999999⟩ ⟨(53494316900739 : Int), 499999999999⟩).map PNode6.src = C549NLI1608.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1608.c549Cert C549NLI1608.ctxC
      C549NLI1608.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1608.c549Cert C549NLI1608.ctxC
      C549NLI1608.sStepC C549NLI1608.preC C549NLI1608.hstepC
      C549NLI1608.c549Check
      (hpre610_of_preC C549NLI1608.piLit C549NLI1608.preC fun _ => rfl)
      C549NLI1608.piSJet rfl (fun _ _ => rfl) ⟨(23170333360461 : Int), 249999999999⟩ ⟨(18536266688369 : Int), 199999999999⟩ ⟨(18929295044999 : Int), 249999999999⟩ ⟨(53494316900739 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1608.leaf_pos x hmem

/-- Leaf `1609` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1609.ctxC.D := hx
  have hsrc : (pnodes ⟨(92837744761379 : Int), 999999999999⟩ ⟨(4641887238069 : Int), 49999999999⟩ ⟨(75975351409161 : Int), 999999999999⟩ ⟨(10707679339153 : Int), 99999999999⟩).map PNode6.src = C549NLI1609.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1609.c549Cert C549NLI1609.ctxC
      C549NLI1609.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1609.c549Cert C549NLI1609.ctxC
      C549NLI1609.sStepC C549NLI1609.preC C549NLI1609.hstepC
      C549NLI1609.c549Check
      (hpre610_of_preC C549NLI1609.piLit C549NLI1609.preC fun _ => rfl)
      C549NLI1609.piSJet rfl (fun _ _ => rfl) ⟨(92837744761379 : Int), 999999999999⟩ ⟨(4641887238069 : Int), 49999999999⟩ ⟨(75975351409161 : Int), 999999999999⟩ ⟨(10707679339153 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1609.leaf_pos x hmem

/-- Leaf `1610` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1610.ctxC.D := hx
  have hsrc : (pnodes ⟨(23774197288133 : Int), 249999999999⟩ ⟨(95096789152533 : Int), 999999999999⟩ ⟨(4872094307799 : Int), 62499999999⟩ ⟨(109590369378683 : Int), 999999999999⟩).map PNode6.src = C549NLI1610.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1610.c549Cert C549NLI1610.ctxC
      C549NLI1610.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1610.c549Cert C549NLI1610.ctxC
      C549NLI1610.sStepC C549NLI1610.preC C549NLI1610.hstepC
      C549NLI1610.c549Check
      (hpre610_of_preC C549NLI1610.piLit C549NLI1610.preC fun _ => rfl)
      C549NLI1610.piSJet rfl (fun _ _ => rfl) ⟨(23774197288133 : Int), 249999999999⟩ ⟨(95096789152533 : Int), 999999999999⟩ ⟨(4872094307799 : Int), 62499999999⟩ ⟨(109590369378683 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1610.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 101-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 101) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1011.leafB j).mem x) :
    0 < C549Align.F549cert x := by
  match j, hx with
  | ⟨0, _⟩, hx => exact lf0 x hx
  | ⟨1, _⟩, hx => exact lf1 x hx
  | ⟨2, _⟩, hx => exact lf2 x hx
  | ⟨3, _⟩, hx => exact lf3 x hx
  | ⟨4, _⟩, hx => exact lf4 x hx
  | ⟨5, _⟩, hx => exact lf5 x hx
  | ⟨6, _⟩, hx => exact lf6 x hx
  | ⟨7, _⟩, hx => exact lf7 x hx
  | ⟨8, _⟩, hx => exact lf8 x hx
  | ⟨9, _⟩, hx => exact lf9 x hx
  | ⟨10, _⟩, hx => exact lf10 x hx
  | ⟨11, _⟩, hx => exact lf11 x hx
  | ⟨12, _⟩, hx => exact lf12 x hx
  | ⟨13, _⟩, hx => exact lf13 x hx
  | ⟨14, _⟩, hx => exact lf14 x hx
  | ⟨15, _⟩, hx => exact lf15 x hx
  | ⟨16, _⟩, hx => exact lf16 x hx
  | ⟨17, _⟩, hx => exact lf17 x hx
  | ⟨18, _⟩, hx => exact lf18 x hx
  | ⟨19, _⟩, hx => exact lf19 x hx
  | ⟨20, _⟩, hx => exact lf20 x hx
  | ⟨21, _⟩, hx => exact lf21 x hx
  | ⟨22, _⟩, hx => exact lf22 x hx
  | ⟨23, _⟩, hx => exact lf23 x hx
  | ⟨24, _⟩, hx => exact lf24 x hx
  | ⟨25, _⟩, hx => exact lf25 x hx
  | ⟨26, _⟩, hx => exact lf26 x hx
  | ⟨27, _⟩, hx => exact lf27 x hx
  | ⟨28, _⟩, hx => exact lf28 x hx
  | ⟨29, _⟩, hx => exact lf29 x hx
  | ⟨30, _⟩, hx => exact lf30 x hx
  | ⟨31, _⟩, hx => exact lf31 x hx
  | ⟨32, _⟩, hx => exact lf32 x hx
  | ⟨33, _⟩, hx => exact lf33 x hx
  | ⟨34, _⟩, hx => exact lf34 x hx
  | ⟨35, _⟩, hx => exact lf35 x hx
  | ⟨36, _⟩, hx => exact lf36 x hx
  | ⟨37, _⟩, hx => exact lf37 x hx
  | ⟨38, _⟩, hx => exact lf38 x hx
  | ⟨39, _⟩, hx => exact lf39 x hx
  | ⟨40, _⟩, hx => exact lf40 x hx
  | ⟨41, _⟩, hx => exact lf41 x hx
  | ⟨42, _⟩, hx => exact lf42 x hx
  | ⟨43, _⟩, hx => exact lf43 x hx
  | ⟨44, _⟩, hx => exact lf44 x hx
  | ⟨45, _⟩, hx => exact lf45 x hx
  | ⟨46, _⟩, hx => exact lf46 x hx
  | ⟨47, _⟩, hx => exact lf47 x hx
  | ⟨48, _⟩, hx => exact lf48 x hx
  | ⟨49, _⟩, hx => exact lf49 x hx
  | ⟨50, _⟩, hx => exact lf50 x hx
  | ⟨51, _⟩, hx => exact lf51 x hx
  | ⟨52, _⟩, hx => exact lf52 x hx
  | ⟨53, _⟩, hx => exact lf53 x hx
  | ⟨54, _⟩, hx => exact lf54 x hx
  | ⟨55, _⟩, hx => exact lf55 x hx
  | ⟨56, _⟩, hx => exact lf56 x hx
  | ⟨57, _⟩, hx => exact lf57 x hx
  | ⟨58, _⟩, hx => exact lf58 x hx
  | ⟨59, _⟩, hx => exact lf59 x hx
  | ⟨60, _⟩, hx => exact lf60 x hx
  | ⟨61, _⟩, hx => exact lf61 x hx
  | ⟨62, _⟩, hx => exact lf62 x hx
  | ⟨63, _⟩, hx => exact lf63 x hx
  | ⟨64, _⟩, hx => exact lf64 x hx
  | ⟨65, _⟩, hx => exact lf65 x hx
  | ⟨66, _⟩, hx => exact lf66 x hx
  | ⟨67, _⟩, hx => exact lf67 x hx
  | ⟨68, _⟩, hx => exact lf68 x hx
  | ⟨69, _⟩, hx => exact lf69 x hx
  | ⟨70, _⟩, hx => exact lf70 x hx
  | ⟨71, _⟩, hx => exact lf71 x hx
  | ⟨72, _⟩, hx => exact lf72 x hx
  | ⟨73, _⟩, hx => exact lf73 x hx
  | ⟨74, _⟩, hx => exact lf74 x hx
  | ⟨75, _⟩, hx => exact lf75 x hx
  | ⟨76, _⟩, hx => exact lf76 x hx
  | ⟨77, _⟩, hx => exact lf77 x hx
  | ⟨78, _⟩, hx => exact lf78 x hx
  | ⟨79, _⟩, hx => exact lf79 x hx
  | ⟨80, _⟩, hx => exact lf80 x hx
  | ⟨81, _⟩, hx => exact lf81 x hx
  | ⟨82, _⟩, hx => exact lf82 x hx
  | ⟨83, _⟩, hx => exact lf83 x hx
  | ⟨84, _⟩, hx => exact lf84 x hx
  | ⟨85, _⟩, hx => exact lf85 x hx
  | ⟨86, _⟩, hx => exact lf86 x hx
  | ⟨87, _⟩, hx => exact lf87 x hx
  | ⟨88, _⟩, hx => exact lf88 x hx
  | ⟨89, _⟩, hx => exact lf89 x hx
  | ⟨90, _⟩, hx => exact lf90 x hx
  | ⟨91, _⟩, hx => exact lf91 x hx
  | ⟨92, _⟩, hx => exact lf92 x hx
  | ⟨93, _⟩, hx => exact lf93 x hx
  | ⟨94, _⟩, hx => exact lf94 x hx
  | ⟨95, _⟩, hx => exact lf95 x hx
  | ⟨96, _⟩, hx => exact lf96 x hx
  | ⟨97, _⟩, hx => exact lf97 x hx
  | ⟨98, _⟩, hx => exact lf98 x hx
  | ⟨99, _⟩, hx => exact lf99 x hx
  | ⟨100, _⟩, hx => exact lf100 x hx
  | ⟨j + 101, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1011
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
