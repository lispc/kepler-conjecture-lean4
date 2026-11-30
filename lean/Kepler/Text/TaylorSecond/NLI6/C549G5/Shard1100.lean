/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1100 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 106 G4 fleet leaves (`C549NLI1611`..
`C549NLI1716`, in `CoverTree1983.Shard1100.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1100
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1611
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1612
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1613
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1614
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1615
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1616
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1617
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1618
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1619
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1620
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1621
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1622
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1623
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1624
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1625
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1626
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1627
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1628
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1629
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1630
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1631
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1632
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1633
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1634
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1635
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1636
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1637
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1638
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1639
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1640
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1641
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1642
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1643
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1644
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1645
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1646
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1647
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1648
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1649
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1650
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1651
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1652
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1653
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1654
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1655
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1656
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1657
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1658
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1659
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1660
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1661
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1662
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1663
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1664
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1665
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1666
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1667
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1668
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1669
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1670
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1671
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1672
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1673
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1674
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1675
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1676
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1677
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1678
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1679
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1680
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1681
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1682
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1683
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1684
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1685
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1686
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1687
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1688
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1689
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1690
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1691
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1692
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1693
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1694
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1695
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1696
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1697
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1698
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1699
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1700
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1701
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1702
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1703
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1704
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1705
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1706
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1707
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1708
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1709
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1710
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1711
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1712
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1713
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1714
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1715
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1716

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1100

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1611` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1611.ctxC.D := hx
  have hsrc : (pnodes ⟨(66694675042497 : Int), 999999999999⟩ ⟨(33347337521249 : Int), 499999999999⟩ ⟨(53179696978607 : Int), 999999999999⟩ ⟨(7789916037617 : Int), 99999999999⟩).map PNode6.src = C549NLI1611.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1611.c549Cert C549NLI1611.ctxC
      C549NLI1611.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1611.c549Cert C549NLI1611.ctxC
      C549NLI1611.sStepC C549NLI1611.preC C549NLI1611.hstepC
      C549NLI1611.c549Check
      (hpre610_of_preC C549NLI1611.piLit C549NLI1611.preC fun _ => rfl)
      C549NLI1611.piSJet rfl (fun _ _ => rfl) ⟨(66694675042497 : Int), 999999999999⟩ ⟨(33347337521249 : Int), 499999999999⟩ ⟨(53179696978607 : Int), 999999999999⟩ ⟨(7789916037617 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1611.leaf_pos x hmem

/-- Leaf `1612` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1612.ctxC.D := hx
  have hsrc : (pnodes ⟨(68770496350993 : Int), 999999999999⟩ ⟨(34385248175497 : Int), 499999999999⟩ ⟨(1100341787647 : Int), 19999999999⟩ ⟨(39159675919 : Int), 488281249⟩).map PNode6.src = C549NLI1612.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1612.c549Cert C549NLI1612.ctxC
      C549NLI1612.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1612.c549Cert C549NLI1612.ctxC
      C549NLI1612.sStepC C549NLI1612.preC C549NLI1612.hstepC
      C549NLI1612.c549Check
      (hpre610_of_preC C549NLI1612.piLit C549NLI1612.preC fun _ => rfl)
      C549NLI1612.piSJet rfl (fun _ _ => rfl) ⟨(68770496350993 : Int), 999999999999⟩ ⟨(34385248175497 : Int), 499999999999⟩ ⟨(1100341787647 : Int), 19999999999⟩ ⟨(39159675919 : Int), 488281249⟩ hsrc
  rw [← hgen]
  exact C549NLI1612.leaf_pos x hmem

/-- Leaf `1613` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1613.ctxC.D := hx
  have hsrc : (pnodes ⟨(68770496350993 : Int), 999999999999⟩ ⟨(34385248175497 : Int), 499999999999⟩ ⟨(13763811158347 : Int), 249999999999⟩ ⟨(80172828159431 : Int), 999999999999⟩).map PNode6.src = C549NLI1613.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1613.c549Cert C549NLI1613.ctxC
      C549NLI1613.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1613.c549Cert C549NLI1613.ctxC
      C549NLI1613.sStepC C549NLI1613.preC C549NLI1613.hstepC
      C549NLI1613.c549Check
      (hpre610_of_preC C549NLI1613.piLit C549NLI1613.preC fun _ => rfl)
      C549NLI1613.piSJet rfl (fun _ _ => rfl) ⟨(68770496350993 : Int), 999999999999⟩ ⟨(34385248175497 : Int), 499999999999⟩ ⟨(13763811158347 : Int), 249999999999⟩ ⟨(80172828159431 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1613.leaf_pos x hmem

/-- Leaf `1614` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1614.ctxC.D := hx
  have hsrc : (pnodes ⟨(711234740061 : Int), 9999999999⟩ ⟨(71123474006101 : Int), 999999999999⟩ ⟨(57232049284479 : Int), 999999999999⟩ ⟨(16542780472571 : Int), 199999999999⟩).map PNode6.src = C549NLI1614.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1614.c549Cert C549NLI1614.ctxC
      C549NLI1614.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1614.c549Cert C549NLI1614.ctxC
      C549NLI1614.sStepC C549NLI1614.preC C549NLI1614.hstepC
      C549NLI1614.c549Check
      (hpre610_of_preC C549NLI1614.piLit C549NLI1614.preC fun _ => rfl)
      C549NLI1614.piSJet rfl (fun _ _ => rfl) ⟨(711234740061 : Int), 9999999999⟩ ⟨(71123474006101 : Int), 999999999999⟩ ⟨(57232049284479 : Int), 999999999999⟩ ⟨(16542780472571 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1614.leaf_pos x hmem

/-- Leaf `1615` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1615.ctxC.D := hx
  have hsrc : (pnodes ⟨(69195485527821 : Int), 999999999999⟩ ⟨(34597742763911 : Int), 499999999999⟩ ⟨(6957643088321 : Int), 124999999999⟩ ⟨(40242599955819 : Int), 499999999999⟩).map PNode6.src = C549NLI1615.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1615.c549Cert C549NLI1615.ctxC
      C549NLI1615.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1615.c549Cert C549NLI1615.ctxC
      C549NLI1615.sStepC C549NLI1615.preC C549NLI1615.hstepC
      C549NLI1615.c549Check
      (hpre610_of_preC C549NLI1615.piLit C549NLI1615.preC fun _ => rfl)
      C549NLI1615.piSJet rfl (fun _ _ => rfl) ⟨(69195485527821 : Int), 999999999999⟩ ⟨(34597742763911 : Int), 499999999999⟩ ⟨(6957643088321 : Int), 124999999999⟩ ⟨(40242599955819 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1615.leaf_pos x hmem

/-- Leaf `1616` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1616.ctxC.D := hx
  have hsrc : (pnodes ⟨(14288271844193 : Int), 199999999999⟩ ⟨(35720679610483 : Int), 499999999999⟩ ⟨(28830184953591 : Int), 499999999999⟩ ⟨(41481976076499 : Int), 499999999999⟩).map PNode6.src = C549NLI1616.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1616.c549Cert C549NLI1616.ctxC
      C549NLI1616.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1616.c549Cert C549NLI1616.ctxC
      C549NLI1616.sStepC C549NLI1616.preC C549NLI1616.hstepC
      C549NLI1616.c549Check
      (hpre610_of_preC C549NLI1616.piLit C549NLI1616.preC fun _ => rfl)
      C549NLI1616.piSJet rfl (fun _ _ => rfl) ⟨(14288271844193 : Int), 199999999999⟩ ⟨(35720679610483 : Int), 499999999999⟩ ⟨(28830184953591 : Int), 499999999999⟩ ⟨(41481976076499 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1616.leaf_pos x hmem

/-- Leaf `1617` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1617.ctxC.D := hx
  have hsrc : (pnodes ⟨(14288271844193 : Int), 199999999999⟩ ⟨(35720679610483 : Int), 499999999999⟩ ⟨(28845388617133 : Int), 499999999999⟩ ⟨(41471405319763 : Int), 499999999999⟩).map PNode6.src = C549NLI1617.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1617.c549Cert C549NLI1617.ctxC
      C549NLI1617.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1617.c549Cert C549NLI1617.ctxC
      C549NLI1617.sStepC C549NLI1617.preC C549NLI1617.hstepC
      C549NLI1617.c549Check
      (hpre610_of_preC C549NLI1617.piLit C549NLI1617.preC fun _ => rfl)
      C549NLI1617.piSJet rfl (fun _ _ => rfl) ⟨(14288271844193 : Int), 199999999999⟩ ⟨(35720679610483 : Int), 499999999999⟩ ⟨(28845388617133 : Int), 499999999999⟩ ⟨(41471405319763 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1617.leaf_pos x hmem

/-- Leaf `1618` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1618.ctxC.D := hx
  have hsrc : (pnodes ⟨(36971902487713 : Int), 499999999999⟩ ⟨(73943804975427 : Int), 999999999999⟩ ⟨(60015132735531 : Int), 999999999999⟩ ⟨(85636186458907 : Int), 999999999999⟩).map PNode6.src = C549NLI1618.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1618.c549Cert C549NLI1618.ctxC
      C549NLI1618.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1618.c549Cert C549NLI1618.ctxC
      C549NLI1618.sStepC C549NLI1618.preC C549NLI1618.hstepC
      C549NLI1618.c549Check
      (hpre610_of_preC C549NLI1618.piLit C549NLI1618.preC fun _ => rfl)
      C549NLI1618.piSJet rfl (fun _ _ => rfl) ⟨(36971902487713 : Int), 499999999999⟩ ⟨(73943804975427 : Int), 999999999999⟩ ⟨(60015132735531 : Int), 999999999999⟩ ⟨(85636186458907 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1618.leaf_pos x hmem

/-- Leaf `1619` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1619.ctxC.D := hx
  have hsrc : (pnodes ⟨(67820743854891 : Int), 999999999999⟩ ⟨(16955185963723 : Int), 249999999999⟩ ⟨(27028836749043 : Int), 499999999999⟩ ⟨(39613995412089 : Int), 499999999999⟩).map PNode6.src = C549NLI1619.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1619.c549Cert C549NLI1619.ctxC
      C549NLI1619.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1619.c549Cert C549NLI1619.ctxC
      C549NLI1619.sStepC C549NLI1619.preC C549NLI1619.hstepC
      C549NLI1619.c549Check
      (hpre610_of_preC C549NLI1619.piLit C549NLI1619.preC fun _ => rfl)
      C549NLI1619.piSJet rfl (fun _ _ => rfl) ⟨(67820743854891 : Int), 999999999999⟩ ⟨(16955185963723 : Int), 249999999999⟩ ⟨(27028836749043 : Int), 499999999999⟩ ⟨(39613995412089 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1619.leaf_pos x hmem

/-- Leaf `1620` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1620.ctxC.D := hx
  have hsrc : (pnodes ⟨(69751851998383 : Int), 999999999999⟩ ⟨(4359490749899 : Int), 62499999999⟩ ⟨(55714571283267 : Int), 999999999999⟩ ⟨(10175436309081 : Int), 124999999999⟩).map PNode6.src = C549NLI1620.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1620.c549Cert C549NLI1620.ctxC
      C549NLI1620.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1620.c549Cert C549NLI1620.ctxC
      C549NLI1620.sStepC C549NLI1620.preC C549NLI1620.hstepC
      C549NLI1620.c549Check
      (hpre610_of_preC C549NLI1620.piLit C549NLI1620.preC fun _ => rfl)
      C549NLI1620.piSJet rfl (fun _ _ => rfl) ⟨(69751851998383 : Int), 999999999999⟩ ⟨(4359490749899 : Int), 62499999999⟩ ⟨(55714571283267 : Int), 999999999999⟩ ⟨(10175436309081 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1620.leaf_pos x hmem

/-- Leaf `1621` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1621.ctxC.D := hx
  have hsrc : (pnodes ⟨(35079065285267 : Int), 499999999999⟩ ⟨(14031626114107 : Int), 199999999999⟩ ⟨(109831311359 : Int), 1953124999⟩ ⟨(16348829032191 : Int), 199999999999⟩).map PNode6.src = C549NLI1621.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1621.c549Cert C549NLI1621.ctxC
      C549NLI1621.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1621.c549Cert C549NLI1621.ctxC
      C549NLI1621.sStepC C549NLI1621.preC C549NLI1621.hstepC
      C549NLI1621.c549Check
      (hpre610_of_preC C549NLI1621.piLit C549NLI1621.preC fun _ => rfl)
      C549NLI1621.piSJet rfl (fun _ _ => rfl) ⟨(35079065285267 : Int), 499999999999⟩ ⟨(14031626114107 : Int), 199999999999⟩ ⟨(109831311359 : Int), 1953124999⟩ ⟨(16348829032191 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1621.leaf_pos x hmem

/-- Leaf `1622` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1622.ctxC.D := hx
  have hsrc : (pnodes ⟨(9048683439973 : Int), 124999999999⟩ ⟨(14477893503957 : Int), 199999999999⟩ ⟨(5825846971263 : Int), 99999999999⟩ ⟨(84180880978631 : Int), 999999999999⟩).map PNode6.src = C549NLI1622.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1622.c549Cert C549NLI1622.ctxC
      C549NLI1622.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1622.c549Cert C549NLI1622.ctxC
      C549NLI1622.sStepC C549NLI1622.preC C549NLI1622.hstepC
      C549NLI1622.c549Check
      (hpre610_of_preC C549NLI1622.piLit C549NLI1622.preC fun _ => rfl)
      C549NLI1622.piSJet rfl (fun _ _ => rfl) ⟨(9048683439973 : Int), 124999999999⟩ ⟨(14477893503957 : Int), 199999999999⟩ ⟨(5825846971263 : Int), 99999999999⟩ ⟨(84180880978631 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1622.leaf_pos x hmem

/-- Leaf `1623` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1623.ctxC.D := hx
  have hsrc : (pnodes ⟨(35263791401407 : Int), 499999999999⟩ ⟨(14105516560563 : Int), 199999999999⟩ ⟨(56747763177873 : Int), 999999999999⟩ ⟨(16404842268457 : Int), 199999999999⟩).map PNode6.src = C549NLI1623.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1623.c549Cert C549NLI1623.ctxC
      C549NLI1623.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1623.c549Cert C549NLI1623.ctxC
      C549NLI1623.sStepC C549NLI1623.preC C549NLI1623.hstepC
      C549NLI1623.c549Check
      (hpre610_of_preC C549NLI1623.piLit C549NLI1623.preC fun _ => rfl)
      C549NLI1623.piSJet rfl (fun _ _ => rfl) ⟨(35263791401407 : Int), 499999999999⟩ ⟨(14105516560563 : Int), 199999999999⟩ ⟨(56747763177873 : Int), 999999999999⟩ ⟨(16404842268457 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1623.leaf_pos x hmem

/-- Leaf `1624` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1624.ctxC.D := hx
  have hsrc : (pnodes ⟨(4541001086553 : Int), 62499999999⟩ ⟨(72656017384849 : Int), 999999999999⟩ ⟨(58601579559769 : Int), 999999999999⟩ ⟨(84401709683837 : Int), 999999999999⟩).map PNode6.src = C549NLI1624.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1624.c549Cert C549NLI1624.ctxC
      C549NLI1624.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1624.c549Cert C549NLI1624.ctxC
      C549NLI1624.sStepC C549NLI1624.preC C549NLI1624.hstepC
      C549NLI1624.c549Check
      (hpre610_of_preC C549NLI1624.piLit C549NLI1624.preC fun _ => rfl)
      C549NLI1624.piSJet rfl (fun _ _ => rfl) ⟨(4541001086553 : Int), 62499999999⟩ ⟨(72656017384849 : Int), 999999999999⟩ ⟨(58601579559769 : Int), 999999999999⟩ ⟨(84401709683837 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1624.leaf_pos x hmem

/-- Leaf `1625` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1625.ctxC.D := hx
  have hsrc : (pnodes ⟨(72985359896517 : Int), 999999999999⟩ ⟨(36492679948259 : Int), 499999999999⟩ ⟨(59030234495327 : Int), 999999999999⟩ ⟨(84670874176869 : Int), 999999999999⟩).map PNode6.src = C549NLI1625.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1625.c549Cert C549NLI1625.ctxC
      C549NLI1625.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1625.c549Cert C549NLI1625.ctxC
      C549NLI1625.sStepC C549NLI1625.preC C549NLI1625.hstepC
      C549NLI1625.c549Check
      (hpre610_of_preC C549NLI1625.piLit C549NLI1625.preC fun _ => rfl)
      C549NLI1625.piSJet rfl (fun _ _ => rfl) ⟨(72985359896517 : Int), 999999999999⟩ ⟨(36492679948259 : Int), 499999999999⟩ ⟨(59030234495327 : Int), 999999999999⟩ ⟨(84670874176869 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1625.leaf_pos x hmem

/-- Leaf `1626` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1626.ctxC.D := hx
  have hsrc : (pnodes ⟨(18848116364633 : Int), 249999999999⟩ ⟨(75392465458533 : Int), 999999999999⟩ ⟨(12244951452001 : Int), 199999999999⟩ ⟨(43645093636873 : Int), 499999999999⟩).map PNode6.src = C549NLI1626.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1626.c549Cert C549NLI1626.ctxC
      C549NLI1626.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1626.c549Cert C549NLI1626.ctxC
      C549NLI1626.sStepC C549NLI1626.preC C549NLI1626.hstepC
      C549NLI1626.c549Check
      (hpre610_of_preC C549NLI1626.piLit C549NLI1626.preC fun _ => rfl)
      C549NLI1626.piSJet rfl (fun _ _ => rfl) ⟨(18848116364633 : Int), 249999999999⟩ ⟨(75392465458533 : Int), 999999999999⟩ ⟨(12244951452001 : Int), 199999999999⟩ ⟨(43645093636873 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1626.leaf_pos x hmem

/-- Leaf `1627` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1627.ctxC.D := hx
  have hsrc : (pnodes ⟨(71371205650039 : Int), 999999999999⟩ ⟨(1784280141251 : Int), 24999999999⟩ ⟨(28614780485697 : Int), 499999999999⟩ ⟨(83141297457413 : Int), 999999999999⟩).map PNode6.src = C549NLI1627.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1627.c549Cert C549NLI1627.ctxC
      C549NLI1627.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1627.c549Cert C549NLI1627.ctxC
      C549NLI1627.sStepC C549NLI1627.preC C549NLI1627.hstepC
      C549NLI1627.c549Check
      (hpre610_of_preC C549NLI1627.piLit C549NLI1627.preC fun _ => rfl)
      C549NLI1627.piSJet rfl (fun _ _ => rfl) ⟨(71371205650039 : Int), 999999999999⟩ ⟨(1784280141251 : Int), 24999999999⟩ ⟨(28614780485697 : Int), 499999999999⟩ ⟨(83141297457413 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1627.leaf_pos x hmem

/-- Leaf `1628` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1628.ctxC.D := hx
  have hsrc : (pnodes ⟨(36915478070289 : Int), 499999999999⟩ ⟨(73830956140579 : Int), 999999999999⟩ ⟨(29741264491431 : Int), 499999999999⟩ ⟨(85812871499951 : Int), 999999999999⟩).map PNode6.src = C549NLI1628.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1628.c549Cert C549NLI1628.ctxC
      C549NLI1628.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1628.c549Cert C549NLI1628.ctxC
      C549NLI1628.sStepC C549NLI1628.preC C549NLI1628.hstepC
      C549NLI1628.c549Check
      (hpre610_of_preC C549NLI1628.piLit C549NLI1628.preC fun _ => rfl)
      C549NLI1628.piSJet rfl (fun _ _ => rfl) ⟨(36915478070289 : Int), 499999999999⟩ ⟨(73830956140579 : Int), 999999999999⟩ ⟨(29741264491431 : Int), 499999999999⟩ ⟨(85812871499951 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1628.leaf_pos x hmem

/-- Leaf `1629` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1629.ctxC.D := hx
  have hsrc : (pnodes ⟨(14680681722097 : Int), 199999999999⟩ ⟨(36701704305243 : Int), 499999999999⟩ ⟨(14745651813423 : Int), 249999999999⟩ ⟨(85423491106561 : Int), 999999999999⟩).map PNode6.src = C549NLI1629.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1629.c549Cert C549NLI1629.ctxC
      C549NLI1629.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1629.c549Cert C549NLI1629.ctxC
      C549NLI1629.sStepC C549NLI1629.preC C549NLI1629.hstepC
      C549NLI1629.c549Check
      (hpre610_of_preC C549NLI1629.piLit C549NLI1629.preC fun _ => rfl)
      C549NLI1629.piSJet rfl (fun _ _ => rfl) ⟨(14680681722097 : Int), 199999999999⟩ ⟨(36701704305243 : Int), 499999999999⟩ ⟨(14745651813423 : Int), 249999999999⟩ ⟨(85423491106561 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1629.leaf_pos x hmem

/-- Leaf `1630` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1630.ctxC.D := hx
  have hsrc : (pnodes ⟨(76179105087753 : Int), 999999999999⟩ ⟨(38089552543877 : Int), 499999999999⟩ ⟨(1926663206871 : Int), 31249999999⟩ ⟨(88348130962271 : Int), 999999999999⟩).map PNode6.src = C549NLI1630.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1630.c549Cert C549NLI1630.ctxC
      C549NLI1630.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1630.c549Cert C549NLI1630.ctxC
      C549NLI1630.sStepC C549NLI1630.preC C549NLI1630.hstepC
      C549NLI1630.c549Check
      (hpre610_of_preC C549NLI1630.piLit C549NLI1630.preC fun _ => rfl)
      C549NLI1630.piSJet rfl (fun _ _ => rfl) ⟨(76179105087753 : Int), 999999999999⟩ ⟨(38089552543877 : Int), 499999999999⟩ ⟨(1926663206871 : Int), 31249999999⟩ ⟨(88348130962271 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1630.leaf_pos x hmem

/-- Leaf `1631` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1631.ctxC.D := hx
  have hsrc : (pnodes ⟨(74219749447009 : Int), 999999999999⟩ ⟨(7421974944701 : Int), 99999999999⟩ ⟨(12010624568729 : Int), 199999999999⟩ ⟨(43042899683571 : Int), 499999999999⟩).map PNode6.src = C549NLI1631.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1631.c549Cert C549NLI1631.ctxC
      C549NLI1631.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1631.c549Cert C549NLI1631.ctxC
      C549NLI1631.sStepC C549NLI1631.preC C549NLI1631.hstepC
      C549NLI1631.c549Check
      (hpre610_of_preC C549NLI1631.piLit C549NLI1631.preC fun _ => rfl)
      C549NLI1631.piSJet rfl (fun _ _ => rfl) ⟨(74219749447009 : Int), 999999999999⟩ ⟨(7421974944701 : Int), 99999999999⟩ ⟨(12010624568729 : Int), 199999999999⟩ ⟨(43042899683571 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1631.leaf_pos x hmem

/-- Leaf `1632` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1632.ctxC.D := hx
  have hsrc : (pnodes ⟨(76806192833297 : Int), 999999999999⟩ ⟨(38403096416649 : Int), 499999999999⟩ ⟨(12485475866847 : Int), 199999999999⟩ ⟨(44444360791193 : Int), 499999999999⟩).map PNode6.src = C549NLI1632.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1632.c549Cert C549NLI1632.ctxC
      C549NLI1632.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1632.c549Cert C549NLI1632.ctxC
      C549NLI1632.sStepC C549NLI1632.preC C549NLI1632.hstepC
      C549NLI1632.c549Check
      (hpre610_of_preC C549NLI1632.piLit C549NLI1632.preC fun _ => rfl)
      C549NLI1632.piSJet rfl (fun _ _ => rfl) ⟨(76806192833297 : Int), 999999999999⟩ ⟨(38403096416649 : Int), 499999999999⟩ ⟨(12485475866847 : Int), 199999999999⟩ ⟨(44444360791193 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1632.leaf_pos x hmem

/-- Leaf `1633` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1633.ctxC.D := hx
  have hsrc : (pnodes ⟨(7645960901847 : Int), 99999999999⟩ ⟨(76459609018471 : Int), 999999999999⟩ ⟨(775335344421 : Int), 12499999999⟩ ⟨(11071370939091 : Int), 124999999999⟩).map PNode6.src = C549NLI1633.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1633.c549Cert C549NLI1633.ctxC
      C549NLI1633.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1633.c549Cert C549NLI1633.ctxC
      C549NLI1633.sStepC C549NLI1633.preC C549NLI1633.hstepC
      C549NLI1633.c549Check
      (hpre610_of_preC C549NLI1633.piLit C549NLI1633.preC fun _ => rfl)
      C549NLI1633.piSJet rfl (fun _ _ => rfl) ⟨(7645960901847 : Int), 99999999999⟩ ⟨(76459609018471 : Int), 999999999999⟩ ⟨(775335344421 : Int), 12499999999⟩ ⟨(11071370939091 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1633.leaf_pos x hmem

/-- Leaf `1634` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1634.ctxC.D := hx
  have hsrc : (pnodes ⟨(39669655999477 : Int), 499999999999⟩ ⟨(15867862399791 : Int), 199999999999⟩ ⟨(12955925994263 : Int), 199999999999⟩ ⟨(91613603780849 : Int), 999999999999⟩).map PNode6.src = C549NLI1634.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1634.c549Cert C549NLI1634.ctxC
      C549NLI1634.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1634.c549Cert C549NLI1634.ctxC
      C549NLI1634.sStepC C549NLI1634.preC C549NLI1634.hstepC
      C549NLI1634.c549Check
      (hpre610_of_preC C549NLI1634.piLit C549NLI1634.preC fun _ => rfl)
      C549NLI1634.piSJet rfl (fun _ _ => rfl) ⟨(39669655999477 : Int), 499999999999⟩ ⟨(15867862399791 : Int), 199999999999⟩ ⟨(12955925994263 : Int), 199999999999⟩ ⟨(91613603780849 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1634.leaf_pos x hmem

/-- Leaf `1635` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1635.ctxC.D := hx
  have hsrc : (pnodes ⟨(72767136779153 : Int), 999999999999⟩ ⟨(36383568389577 : Int), 499999999999⟩ ⟨(58415558234551 : Int), 999999999999⟩ ⟨(84721514069437 : Int), 999999999999⟩).map PNode6.src = C549NLI1635.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1635.c549Cert C549NLI1635.ctxC
      C549NLI1635.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1635.c549Cert C549NLI1635.ctxC
      C549NLI1635.sStepC C549NLI1635.preC C549NLI1635.hstepC
      C549NLI1635.c549Check
      (hpre610_of_preC C549NLI1635.piLit C549NLI1635.preC fun _ => rfl)
      C549NLI1635.piSJet rfl (fun _ _ => rfl) ⟨(72767136779153 : Int), 999999999999⟩ ⟨(36383568389577 : Int), 499999999999⟩ ⟨(58415558234551 : Int), 999999999999⟩ ⟨(84721514069437 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1635.leaf_pos x hmem

/-- Leaf `1636` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1636.ctxC.D := hx
  have hsrc : (pnodes ⟨(2346858247349 : Int), 31249999999⟩ ⟨(75099463915169 : Int), 999999999999⟩ ⟨(60508643753023 : Int), 999999999999⟩ ⟨(43642189999647 : Int), 499999999999⟩).map PNode6.src = C549NLI1636.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1636.c549Cert C549NLI1636.ctxC
      C549NLI1636.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1636.c549Cert C549NLI1636.ctxC
      C549NLI1636.sStepC C549NLI1636.preC C549NLI1636.hstepC
      C549NLI1636.c549Check
      (hpre610_of_preC C549NLI1636.piLit C549NLI1636.preC fun _ => rfl)
      C549NLI1636.piSJet rfl (fun _ _ => rfl) ⟨(2346858247349 : Int), 31249999999⟩ ⟨(75099463915169 : Int), 999999999999⟩ ⟨(60508643753023 : Int), 999999999999⟩ ⟨(43642189999647 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1636.leaf_pos x hmem

/-- Leaf `1637` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1637.ctxC.D := hx
  have hsrc : (pnodes ⟨(2346858247349 : Int), 31249999999⟩ ⟨(75099463915169 : Int), 999999999999⟩ ⟨(3784081705349 : Int), 62499999999⟩ ⟨(87258952127479 : Int), 999999999999⟩).map PNode6.src = C549NLI1637.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1637.c549Cert C549NLI1637.ctxC
      C549NLI1637.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1637.c549Cert C549NLI1637.ctxC
      C549NLI1637.sStepC C549NLI1637.preC C549NLI1637.hstepC
      C549NLI1637.c549Check
      (hpre610_of_preC C549NLI1637.piLit C549NLI1637.preC fun _ => rfl)
      C549NLI1637.piSJet rfl (fun _ _ => rfl) ⟨(2346858247349 : Int), 31249999999⟩ ⟨(75099463915169 : Int), 999999999999⟩ ⟨(3784081705349 : Int), 62499999999⟩ ⟨(87258952127479 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1637.leaf_pos x hmem

/-- Leaf `1638` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1638.ctxC.D := hx
  have hsrc : (pnodes ⟨(77767296819739 : Int), 999999999999⟩ ⟨(3888364840987 : Int), 49999999999⟩ ⟨(63045913790597 : Int), 999999999999⟩ ⟨(4505751231373 : Int), 49999999999⟩).map PNode6.src = C549NLI1638.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1638.c549Cert C549NLI1638.ctxC
      C549NLI1638.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1638.c549Cert C549NLI1638.ctxC
      C549NLI1638.sStepC C549NLI1638.preC C549NLI1638.hstepC
      C549NLI1638.c549Check
      (hpre610_of_preC C549NLI1638.piLit C549NLI1638.preC fun _ => rfl)
      C549NLI1638.piSJet rfl (fun _ _ => rfl) ⟨(77767296819739 : Int), 999999999999⟩ ⟨(3888364840987 : Int), 49999999999⟩ ⟨(63045913790597 : Int), 999999999999⟩ ⟨(4505751231373 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1638.leaf_pos x hmem

/-- Leaf `1639` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1639.ctxC.D := hx
  have hsrc : (pnodes ⟨(75816571337027 : Int), 999999999999⟩ ⟨(18954142834257 : Int), 249999999999⟩ ⟨(61451598852679 : Int), 999999999999⟩ ⟨(87863564559233 : Int), 999999999999⟩).map PNode6.src = C549NLI1639.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1639.c549Cert C549NLI1639.ctxC
      C549NLI1639.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1639.c549Cert C549NLI1639.ctxC
      C549NLI1639.sStepC C549NLI1639.preC C549NLI1639.hstepC
      C549NLI1639.c549Check
      (hpre610_of_preC C549NLI1639.piLit C549NLI1639.preC fun _ => rfl)
      C549NLI1639.piSJet rfl (fun _ _ => rfl) ⟨(75816571337027 : Int), 999999999999⟩ ⟨(18954142834257 : Int), 249999999999⟩ ⟨(61451598852679 : Int), 999999999999⟩ ⟨(87863564559233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1639.leaf_pos x hmem

/-- Leaf `1640` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1640.ctxC.D := hx
  have hsrc : (pnodes ⟨(78303255723131 : Int), 999999999999⟩ ⟨(19575813930783 : Int), 249999999999⟩ ⟨(31844693987761 : Int), 499999999999⟩ ⟨(45294761211943 : Int), 499999999999⟩).map PNode6.src = C549NLI1640.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1640.c549Cert C549NLI1640.ctxC
      C549NLI1640.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1640.c549Cert C549NLI1640.ctxC
      C549NLI1640.sStepC C549NLI1640.preC C549NLI1640.hstepC
      C549NLI1640.c549Check
      (hpre610_of_preC C549NLI1640.piLit C549NLI1640.preC fun _ => rfl)
      C549NLI1640.piSJet rfl (fun _ _ => rfl) ⟨(78303255723131 : Int), 999999999999⟩ ⟨(19575813930783 : Int), 249999999999⟩ ⟨(31844693987761 : Int), 499999999999⟩ ⟨(45294761211943 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1640.leaf_pos x hmem

/-- Leaf `1641` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1641.ctxC.D := hx
  have hsrc : (pnodes ⟨(78303255723131 : Int), 999999999999⟩ ⟨(19575813930783 : Int), 249999999999⟩ ⟨(31863981476149 : Int), 499999999999⟩ ⟨(3622495593181 : Int), 39999999999⟩).map PNode6.src = C549NLI1641.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1641.c549Cert C549NLI1641.ctxC
      C549NLI1641.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1641.c549Cert C549NLI1641.ctxC
      C549NLI1641.sStepC C549NLI1641.preC C549NLI1641.hstepC
      C549NLI1641.c549Check
      (hpre610_of_preC C549NLI1641.piLit C549NLI1641.preC fun _ => rfl)
      C549NLI1641.piSJet rfl (fun _ _ => rfl) ⟨(78303255723131 : Int), 999999999999⟩ ⟨(19575813930783 : Int), 249999999999⟩ ⟨(31863981476149 : Int), 499999999999⟩ ⟨(3622495593181 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1641.leaf_pos x hmem

/-- Leaf `1642` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1642.ctxC.D := hx
  have hsrc : (pnodes ⟨(81102385374141 : Int), 999999999999⟩ ⟨(40551192687071 : Int), 499999999999⟩ ⟨(66343250505271 : Int), 999999999999⟩ ⟨(730949747183 : Int), 7812499999⟩).map PNode6.src = C549NLI1642.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1642.c549Cert C549NLI1642.ctxC
      C549NLI1642.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1642.c549Cert C549NLI1642.ctxC
      C549NLI1642.sStepC C549NLI1642.preC C549NLI1642.hstepC
      C549NLI1642.c549Check
      (hpre610_of_preC C549NLI1642.piLit C549NLI1642.preC fun _ => rfl)
      C549NLI1642.piSJet rfl (fun _ _ => rfl) ⟨(81102385374141 : Int), 999999999999⟩ ⟨(40551192687071 : Int), 499999999999⟩ ⟨(66343250505271 : Int), 999999999999⟩ ⟨(730949747183 : Int), 7812499999⟩ hsrc
  rw [← hgen]
  exact C549NLI1642.leaf_pos x hmem

/-- Leaf `1643` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1643.ctxC.D := hx
  have hsrc : (pnodes ⟨(70367045532791 : Int), 999999999999⟩ ⟨(8795880691599 : Int), 124999999999⟩ ⟨(5743455603219 : Int), 99999999999⟩ ⟨(40633465171621 : Int), 499999999999⟩).map PNode6.src = C549NLI1643.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1643.c549Cert C549NLI1643.ctxC
      C549NLI1643.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1643.c549Cert C549NLI1643.ctxC
      C549NLI1643.sStepC C549NLI1643.preC C549NLI1643.hstepC
      C549NLI1643.c549Check
      (hpre610_of_preC C549NLI1643.piLit C549NLI1643.preC fun _ => rfl)
      C549NLI1643.piSJet rfl (fun _ _ => rfl) ⟨(70367045532791 : Int), 999999999999⟩ ⟨(8795880691599 : Int), 124999999999⟩ ⟨(5743455603219 : Int), 99999999999⟩ ⟨(40633465171621 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1643.leaf_pos x hmem

/-- Leaf `1644` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1644.ctxC.D := hx
  have hsrc : (pnodes ⟨(3645318773413 : Int), 49999999999⟩ ⟨(72906375468261 : Int), 999999999999⟩ ⟨(14952495041249 : Int), 249999999999⟩ ⟨(41992396456087 : Int), 499999999999⟩).map PNode6.src = C549NLI1644.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1644.c549Cert C549NLI1644.ctxC
      C549NLI1644.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1644.c549Cert C549NLI1644.ctxC
      C549NLI1644.sStepC C549NLI1644.preC C549NLI1644.hstepC
      C549NLI1644.c549Check
      (hpre610_of_preC C549NLI1644.piLit C549NLI1644.preC fun _ => rfl)
      C549NLI1644.piSJet rfl (fun _ _ => rfl) ⟨(3645318773413 : Int), 49999999999⟩ ⟨(72906375468261 : Int), 999999999999⟩ ⟨(14952495041249 : Int), 249999999999⟩ ⟨(41992396456087 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1644.leaf_pos x hmem

/-- Leaf `1645` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1645.ctxC.D := hx
  have hsrc : (pnodes ⟨(3645318773413 : Int), 49999999999⟩ ⟨(72906375468261 : Int), 999999999999⟩ ⟨(59819753432213 : Int), 999999999999⟩ ⟨(671822655987 : Int), 7999999999⟩).map PNode6.src = C549NLI1645.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1645.c549Cert C549NLI1645.ctxC
      C549NLI1645.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1645.c549Cert C549NLI1645.ctxC
      C549NLI1645.sStepC C549NLI1645.preC C549NLI1645.hstepC
      C549NLI1645.c549Check
      (hpre610_of_preC C549NLI1645.piLit C549NLI1645.preC fun _ => rfl)
      C549NLI1645.piSJet rfl (fun _ _ => rfl) ⟨(3645318773413 : Int), 49999999999⟩ ⟨(72906375468261 : Int), 999999999999⟩ ⟨(59819753432213 : Int), 999999999999⟩ ⟨(671822655987 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1645.leaf_pos x hmem

/-- Leaf `1646` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1646.ctxC.D := hx
  have hsrc : (pnodes ⟨(75619094393347 : Int), 999999999999⟩ ⟨(18904773598337 : Int), 249999999999⟩ ⟨(15596069075897 : Int), 249999999999⟩ ⟨(5428763435331 : Int), 62499999999⟩).map PNode6.src = C549NLI1646.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1646.c549Cert C549NLI1646.ctxC
      C549NLI1646.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1646.c549Cert C549NLI1646.ctxC
      C549NLI1646.sStepC C549NLI1646.preC C549NLI1646.hstepC
      C549NLI1646.c549Check
      (hpre610_of_preC C549NLI1646.piLit C549NLI1646.preC fun _ => rfl)
      C549NLI1646.piSJet rfl (fun _ _ => rfl) ⟨(75619094393347 : Int), 999999999999⟩ ⟨(18904773598337 : Int), 249999999999⟩ ⟨(15596069075897 : Int), 249999999999⟩ ⟨(5428763435331 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1646.leaf_pos x hmem

/-- Leaf `1647` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1647.ctxC.D := hx
  have hsrc : (pnodes ⟨(14548342359761 : Int), 199999999999⟩ ⟨(36370855899403 : Int), 499999999999⟩ ⟨(59711967204757 : Int), 999999999999⟩ ⟨(41884347444419 : Int), 499999999999⟩).map PNode6.src = C549NLI1647.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1647.c549Cert C549NLI1647.ctxC
      C549NLI1647.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1647.c549Cert C549NLI1647.ctxC
      C549NLI1647.sStepC C549NLI1647.preC C549NLI1647.hstepC
      C549NLI1647.c549Check
      (hpre610_of_preC C549NLI1647.piLit C549NLI1647.preC fun _ => rfl)
      C549NLI1647.piSJet rfl (fun _ _ => rfl) ⟨(14548342359761 : Int), 199999999999⟩ ⟨(36370855899403 : Int), 499999999999⟩ ⟨(59711967204757 : Int), 999999999999⟩ ⟨(41884347444419 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1647.leaf_pos x hmem

/-- Leaf `1648` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1648.ctxC.D := hx
  have hsrc : (pnodes ⟨(15097950528263 : Int), 199999999999⟩ ⟨(18872438160329 : Int), 249999999999⟩ ⟨(62309081013559 : Int), 999999999999⟩ ⟨(86689006978623 : Int), 999999999999⟩).map PNode6.src = C549NLI1648.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1648.c549Cert C549NLI1648.ctxC
      C549NLI1648.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1648.c549Cert C549NLI1648.ctxC
      C549NLI1648.sStepC C549NLI1648.preC C549NLI1648.hstepC
      C549NLI1648.c549Check
      (hpre610_of_preC C549NLI1648.piLit C549NLI1648.preC fun _ => rfl)
      C549NLI1648.piSJet rfl (fun _ _ => rfl) ⟨(15097950528263 : Int), 199999999999⟩ ⟨(18872438160329 : Int), 249999999999⟩ ⟨(62309081013559 : Int), 999999999999⟩ ⟨(86689006978623 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1648.leaf_pos x hmem

/-- Leaf `1649` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1649.ctxC.D := hx
  have hsrc : (pnodes ⟨(38510542779799 : Int), 499999999999⟩ ⟨(77021085559599 : Int), 999999999999⟩ ⟨(60888128252359 : Int), 999999999999⟩ ⟨(90316837187107 : Int), 999999999999⟩).map PNode6.src = C549NLI1649.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1649.c549Cert C549NLI1649.ctxC
      C549NLI1649.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1649.c549Cert C549NLI1649.ctxC
      C549NLI1649.sStepC C549NLI1649.preC C549NLI1649.hstepC
      C549NLI1649.c549Check
      (hpre610_of_preC C549NLI1649.piLit C549NLI1649.preC fun _ => rfl)
      C549NLI1649.piSJet rfl (fun _ _ => rfl) ⟨(38510542779799 : Int), 499999999999⟩ ⟨(77021085559599 : Int), 999999999999⟩ ⟨(60888128252359 : Int), 999999999999⟩ ⟨(90316837187107 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1649.leaf_pos x hmem

/-- Leaf `1650` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1650.ctxC.D := hx
  have hsrc : (pnodes ⟨(8970529517523 : Int), 124999999999⟩ ⟨(14352847228037 : Int), 199999999999⟩ ⟨(1832462831917 : Int), 31249999999⟩ ⟨(20708846338103 : Int), 249999999999⟩).map PNode6.src = C549NLI1650.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1650.c549Cert C549NLI1650.ctxC
      C549NLI1650.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1650.c549Cert C549NLI1650.ctxC
      C549NLI1650.sStepC C549NLI1650.preC C549NLI1650.hstepC
      C549NLI1650.c549Check
      (hpre610_of_preC C549NLI1650.piLit C549NLI1650.preC fun _ => rfl)
      C549NLI1650.piSJet rfl (fun _ _ => rfl) ⟨(8970529517523 : Int), 124999999999⟩ ⟨(14352847228037 : Int), 199999999999⟩ ⟨(1832462831917 : Int), 31249999999⟩ ⟨(20708846338103 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1650.leaf_pos x hmem

/-- Leaf `1651` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1651.ctxC.D := hx
  have hsrc : (pnodes ⟨(74210960628979 : Int), 999999999999⟩ ⟨(3710548031449 : Int), 49999999999⟩ ⟨(760568660621 : Int), 12499999999⟩ ⟨(42756167259331 : Int), 499999999999⟩).map PNode6.src = C549NLI1651.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1651.c549Cert C549NLI1651.ctxC
      C549NLI1651.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1651.c549Cert C549NLI1651.ctxC
      C549NLI1651.sStepC C549NLI1651.preC C549NLI1651.hstepC
      C549NLI1651.c549Check
      (hpre610_of_preC C549NLI1651.piLit C549NLI1651.preC fun _ => rfl)
      C549NLI1651.piSJet rfl (fun _ _ => rfl) ⟨(74210960628979 : Int), 999999999999⟩ ⟨(3710548031449 : Int), 49999999999⟩ ⟨(760568660621 : Int), 12499999999⟩ ⟨(42756167259331 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1651.leaf_pos x hmem

/-- Leaf `1652` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1652.ctxC.D := hx
  have hsrc : (pnodes ⟨(74533432595533 : Int), 999999999999⟩ ⟨(37266716297767 : Int), 499999999999⟩ ⟨(61260394103633 : Int), 999999999999⟩ ⟨(85776624223697 : Int), 999999999999⟩).map PNode6.src = C549NLI1652.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1652.c549Cert C549NLI1652.ctxC
      C549NLI1652.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1652.c549Cert C549NLI1652.ctxC
      C549NLI1652.sStepC C549NLI1652.preC C549NLI1652.hstepC
      C549NLI1652.c549Check
      (hpre610_of_preC C549NLI1652.piLit C549NLI1652.preC fun _ => rfl)
      C549NLI1652.piSJet rfl (fun _ _ => rfl) ⟨(74533432595533 : Int), 999999999999⟩ ⟨(37266716297767 : Int), 499999999999⟩ ⟨(61260394103633 : Int), 999999999999⟩ ⟨(85776624223697 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1652.leaf_pos x hmem

/-- Leaf `1653` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1653.ctxC.D := hx
  have hsrc : (pnodes ⟨(77174615610873 : Int), 999999999999⟩ ⟨(38587307805437 : Int), 499999999999⟩ ⟨(2548111991727 : Int), 39999999999⟩ ⟨(88621644578979 : Int), 999999999999⟩).map PNode6.src = C549NLI1653.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1653.c549Cert C549NLI1653.ctxC
      C549NLI1653.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1653.c549Cert C549NLI1653.ctxC
      C549NLI1653.sStepC C549NLI1653.preC C549NLI1653.hstepC
      C549NLI1653.c549Check
      (hpre610_of_preC C549NLI1653.piLit C549NLI1653.preC fun _ => rfl)
      C549NLI1653.piSJet rfl (fun _ _ => rfl) ⟨(77174615610873 : Int), 999999999999⟩ ⟨(38587307805437 : Int), 499999999999⟩ ⟨(2548111991727 : Int), 39999999999⟩ ⟨(88621644578979 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1653.leaf_pos x hmem

/-- Leaf `1654` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1654.ctxC.D := hx
  have hsrc : (pnodes ⟨(14877457791857 : Int), 199999999999⟩ ⟨(37193644479643 : Int), 499999999999⟩ ⟨(61191423238711 : Int), 999999999999⟩ ⟨(42785941731617 : Int), 499999999999⟩).map PNode6.src = C549NLI1654.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1654.c549Cert C549NLI1654.ctxC
      C549NLI1654.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1654.c549Cert C549NLI1654.ctxC
      C549NLI1654.sStepC C549NLI1654.preC C549NLI1654.hstepC
      C549NLI1654.c549Check
      (hpre610_of_preC C549NLI1654.piLit C549NLI1654.preC fun _ => rfl)
      C549NLI1654.piSJet rfl (fun _ _ => rfl) ⟨(14877457791857 : Int), 199999999999⟩ ⟨(37193644479643 : Int), 499999999999⟩ ⟨(61191423238711 : Int), 999999999999⟩ ⟨(42785941731617 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1654.leaf_pos x hmem

/-- Leaf `1655` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1655.ctxC.D := hx
  have hsrc : (pnodes ⟨(77062284837661 : Int), 999999999999⟩ ⟨(38531142418831 : Int), 499999999999⟩ ⟨(15913522537479 : Int), 249999999999⟩ ⟨(44230499364093 : Int), 499999999999⟩).map PNode6.src = C549NLI1655.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1655.c549Cert C549NLI1655.ctxC
      C549NLI1655.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1655.c549Cert C549NLI1655.ctxC
      C549NLI1655.sStepC C549NLI1655.preC C549NLI1655.hstepC
      C549NLI1655.c549Check
      (hpre610_of_preC C549NLI1655.piLit C549NLI1655.preC fun _ => rfl)
      C549NLI1655.piSJet rfl (fun _ _ => rfl) ⟨(77062284837661 : Int), 999999999999⟩ ⟨(38531142418831 : Int), 499999999999⟩ ⟨(15913522537479 : Int), 249999999999⟩ ⟨(44230499364093 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1655.leaf_pos x hmem

/-- Leaf `1656` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1656.ctxC.D := hx
  have hsrc : (pnodes ⟨(39412717205607 : Int), 499999999999⟩ ⟨(15765086882243 : Int), 199999999999⟩ ⟨(12505818001401 : Int), 199999999999⟩ ⟨(18457530845841 : Int), 199999999999⟩).map PNode6.src = C549NLI1656.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1656.c549Cert C549NLI1656.ctxC
      C549NLI1656.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1656.c549Cert C549NLI1656.ctxC
      C549NLI1656.sStepC C549NLI1656.preC C549NLI1656.hstepC
      C549NLI1656.c549Check
      (hpre610_of_preC C549NLI1656.piLit C549NLI1656.preC fun _ => rfl)
      C549NLI1656.piSJet rfl (fun _ _ => rfl) ⟨(39412717205607 : Int), 499999999999⟩ ⟨(15765086882243 : Int), 199999999999⟩ ⟨(12505818001401 : Int), 199999999999⟩ ⟨(18457530845841 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1656.leaf_pos x hmem

/-- Leaf `1657` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1657.ctxC.D := hx
  have hsrc : (pnodes ⟨(15104228484541 : Int), 199999999999⟩ ⟨(37760571211353 : Int), 499999999999⟩ ⟨(62020470582449 : Int), 999999999999⟩ ⟨(8695025666663 : Int), 99999999999⟩).map PNode6.src = C549NLI1657.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1657.c549Cert C549NLI1657.ctxC
      C549NLI1657.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1657.c549Cert C549NLI1657.ctxC
      C549NLI1657.sStepC C549NLI1657.preC C549NLI1657.hstepC
      C549NLI1657.c549Check
      (hpre610_of_preC C549NLI1657.piLit C549NLI1657.preC fun _ => rfl)
      C549NLI1657.piSJet rfl (fun _ _ => rfl) ⟨(15104228484541 : Int), 199999999999⟩ ⟨(37760571211353 : Int), 499999999999⟩ ⟨(62020470582449 : Int), 999999999999⟩ ⟨(8695025666663 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1657.leaf_pos x hmem

/-- Leaf `1658` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1658.ctxC.D := hx
  have hsrc : (pnodes ⟨(3137412327391 : Int), 39999999999⟩ ⟨(9804413523097 : Int), 124999999999⟩ ⟨(64773543164743 : Int), 999999999999⟩ ⟨(90047672074111 : Int), 999999999999⟩).map PNode6.src = C549NLI1658.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1658.c549Cert C549NLI1658.ctxC
      C549NLI1658.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1658.c549Cert C549NLI1658.ctxC
      C549NLI1658.sStepC C549NLI1658.preC C549NLI1658.hstepC
      C549NLI1658.c549Check
      (hpre610_of_preC C549NLI1658.piLit C549NLI1658.preC fun _ => rfl)
      C549NLI1658.piSJet rfl (fun _ _ => rfl) ⟨(3137412327391 : Int), 39999999999⟩ ⟨(9804413523097 : Int), 124999999999⟩ ⟨(64773543164743 : Int), 999999999999⟩ ⟨(90047672074111 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1658.leaf_pos x hmem

/-- Leaf `1659` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1659.ctxC.D := hx
  have hsrc : (pnodes ⟨(39047977296373 : Int), 499999999999⟩ ⟨(78095954592747 : Int), 999999999999⟩ ⟨(32182861655561 : Int), 499999999999⟩ ⟨(22437426754951 : Int), 249999999999⟩).map PNode6.src = C549NLI1659.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1659.c549Cert C549NLI1659.ctxC
      C549NLI1659.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1659.c549Cert C549NLI1659.ctxC
      C549NLI1659.sStepC C549NLI1659.preC C549NLI1659.hstepC
      C549NLI1659.c549Check
      (hpre610_of_preC C549NLI1659.piLit C549NLI1659.preC fun _ => rfl)
      C549NLI1659.piSJet rfl (fun _ _ => rfl) ⟨(39047977296373 : Int), 499999999999⟩ ⟨(78095954592747 : Int), 999999999999⟩ ⟨(32182861655561 : Int), 499999999999⟩ ⟨(22437426754951 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1659.leaf_pos x hmem

/-- Leaf `1660` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1660.ctxC.D := hx
  have hsrc : (pnodes ⟨(81214758916701 : Int), 999999999999⟩ ⟨(40607379458351 : Int), 499999999999⟩ ⟨(67376045206511 : Int), 999999999999⟩ ⟨(93016894509149 : Int), 999999999999⟩).map PNode6.src = C549NLI1660.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1660.c549Cert C549NLI1660.ctxC
      C549NLI1660.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1660.c549Cert C549NLI1660.ctxC
      C549NLI1660.sStepC C549NLI1660.preC C549NLI1660.hstepC
      C549NLI1660.c549Check
      (hpre610_of_preC C549NLI1660.piLit C549NLI1660.preC fun _ => rfl)
      C549NLI1660.piSJet rfl (fun _ _ => rfl) ⟨(81214758916701 : Int), 999999999999⟩ ⟨(40607379458351 : Int), 499999999999⟩ ⟨(67376045206511 : Int), 999999999999⟩ ⟨(93016894509149 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1660.leaf_pos x hmem

/-- Leaf `1661` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1661.ctxC.D := hx
  have hsrc : (pnodes ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(1974805274463 : Int), 31249999999⟩ ⟨(93687542422097 : Int), 999999999999⟩).map PNode6.src = C549NLI1661.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1661.c549Cert C549NLI1661.ctxC
      C549NLI1661.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1661.c549Cert C549NLI1661.ctxC
      C549NLI1661.sStepC C549NLI1661.preC C549NLI1661.hstepC
      C549NLI1661.c549Check
      (hpre610_of_preC C549NLI1661.piLit C549NLI1661.preC fun _ => rfl)
      C549NLI1661.piSJet rfl (fun _ _ => rfl) ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(1974805274463 : Int), 31249999999⟩ ⟨(93687542422097 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1661.leaf_pos x hmem

/-- Leaf `1662` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1662.ctxC.D := hx
  have hsrc : (pnodes ⟨(3312560529551 : Int), 39999999999⟩ ⟨(10351751654847 : Int), 124999999999⟩ ⟨(13174063612709 : Int), 199999999999⟩ ⟨(4841854700327 : Int), 49999999999⟩).map PNode6.src = C549NLI1662.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1662.c549Cert C549NLI1662.ctxC
      C549NLI1662.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1662.c549Cert C549NLI1662.ctxC
      C549NLI1662.sStepC C549NLI1662.preC C549NLI1662.hstepC
      C549NLI1662.c549Check
      (hpre610_of_preC C549NLI1662.piLit C549NLI1662.preC fun _ => rfl)
      C549NLI1662.piSJet rfl (fun _ _ => rfl) ⟨(3312560529551 : Int), 39999999999⟩ ⟨(10351751654847 : Int), 124999999999⟩ ⟨(13174063612709 : Int), 199999999999⟩ ⟨(4841854700327 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1662.leaf_pos x hmem

/-- Leaf `1663` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1663.ctxC.D := hx
  have hsrc : (pnodes ⟨(77116745697133 : Int), 999999999999⟩ ⟨(38558372848567 : Int), 499999999999⟩ ⟨(2536950703109 : Int), 39999999999⟩ ⟨(5545060668091 : Int), 62499999999⟩).map PNode6.src = C549NLI1663.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1663.c549Cert C549NLI1663.ctxC
      C549NLI1663.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1663.c549Cert C549NLI1663.ctxC
      C549NLI1663.sStepC C549NLI1663.preC C549NLI1663.hstepC
      C549NLI1663.c549Check
      (hpre610_of_preC C549NLI1663.piLit C549NLI1663.preC fun _ => rfl)
      C549NLI1663.piSJet rfl (fun _ _ => rfl) ⟨(77116745697133 : Int), 999999999999⟩ ⟨(38558372848567 : Int), 499999999999⟩ ⟨(2536950703109 : Int), 39999999999⟩ ⟨(5545060668091 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1663.leaf_pos x hmem

/-- Leaf `1664` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1664.ctxC.D := hx
  have hsrc : (pnodes ⟨(39978711595829 : Int), 499999999999⟩ ⟨(79957423191659 : Int), 999999999999⟩ ⟨(33025099187359 : Int), 499999999999⟩ ⟨(91780991177697 : Int), 999999999999⟩).map PNode6.src = C549NLI1664.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1664.c549Cert C549NLI1664.ctxC
      C549NLI1664.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1664.c549Cert C549NLI1664.ctxC
      C549NLI1664.sStepC C549NLI1664.preC C549NLI1664.hstepC
      C549NLI1664.c549Check
      (hpre610_of_preC C549NLI1664.piLit C549NLI1664.preC fun _ => rfl)
      C549NLI1664.piSJet rfl (fun _ _ => rfl) ⟨(39978711595829 : Int), 499999999999⟩ ⟨(79957423191659 : Int), 999999999999⟩ ⟨(33025099187359 : Int), 499999999999⟩ ⟨(91780991177697 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1664.leaf_pos x hmem

/-- Leaf `1665` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1665.ctxC.D := hx
  have hsrc : (pnodes ⟨(20395332257443 : Int), 249999999999⟩ ⟨(81581329029773 : Int), 999999999999⟩ ⟨(806781993813 : Int), 12499999999⟩ ⟨(19126196177041 : Int), 199999999999⟩).map PNode6.src = C549NLI1665.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1665.c549Cert C549NLI1665.ctxC
      C549NLI1665.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1665.c549Cert C549NLI1665.ctxC
      C549NLI1665.sStepC C549NLI1665.preC C549NLI1665.hstepC
      C549NLI1665.c549Check
      (hpre610_of_preC C549NLI1665.piLit C549NLI1665.preC fun _ => rfl)
      C549NLI1665.piSJet rfl (fun _ _ => rfl) ⟨(20395332257443 : Int), 249999999999⟩ ⟨(81581329029773 : Int), 999999999999⟩ ⟨(806781993813 : Int), 12499999999⟩ ⟨(19126196177041 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1665.leaf_pos x hmem

/-- Leaf `1666` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1666.ctxC.D := hx
  have hsrc : (pnodes ⟨(2554028567301 : Int), 31249999999⟩ ⟨(81728914153633 : Int), 999999999999⟩ ⟨(32425375551461 : Int), 499999999999⟩ ⟨(23918626239359 : Int), 249999999999⟩).map PNode6.src = C549NLI1666.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1666.c549Cert C549NLI1666.ctxC
      C549NLI1666.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1666.c549Cert C549NLI1666.ctxC
      C549NLI1666.sStepC C549NLI1666.preC C549NLI1666.hstepC
      C549NLI1666.c549Check
      (hpre610_of_preC C549NLI1666.piLit C549NLI1666.preC fun _ => rfl)
      C549NLI1666.piSJet rfl (fun _ _ => rfl) ⟨(2554028567301 : Int), 31249999999⟩ ⟨(81728914153633 : Int), 999999999999⟩ ⟨(32425375551461 : Int), 499999999999⟩ ⟨(23918626239359 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1666.leaf_pos x hmem

/-- Leaf `1667` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1667.ctxC.D := hx
  have hsrc : (pnodes ⟨(1697124216237 : Int), 19999999999⟩ ⟨(84856210811851 : Int), 999999999999⟩ ⟨(67766183249789 : Int), 999999999999⟩ ⟨(12379984750121 : Int), 124999999999⟩).map PNode6.src = C549NLI1667.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1667.c549Cert C549NLI1667.ctxC
      C549NLI1667.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1667.c549Cert C549NLI1667.ctxC
      C549NLI1667.sStepC C549NLI1667.preC C549NLI1667.hstepC
      C549NLI1667.c549Check
      (hpre610_of_preC C549NLI1667.piLit C549NLI1667.preC fun _ => rfl)
      C549NLI1667.piSJet rfl (fun _ _ => rfl) ⟨(1697124216237 : Int), 19999999999⟩ ⟨(84856210811851 : Int), 999999999999⟩ ⟨(67766183249789 : Int), 999999999999⟩ ⟨(12379984750121 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1667.leaf_pos x hmem

/-- Leaf `1668` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1668.ctxC.D := hx
  have hsrc : (pnodes ⟨(17549867627941 : Int), 249999999999⟩ ⟨(14039894102353 : Int), 199999999999⟩ ⟨(11228639854991 : Int), 199999999999⟩ ⟨(81877179332443 : Int), 999999999999⟩).map PNode6.src = C549NLI1668.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1668.c549Cert C549NLI1668.ctxC
      C549NLI1668.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1668.c549Cert C549NLI1668.ctxC
      C549NLI1668.sStepC C549NLI1668.preC C549NLI1668.hstepC
      C549NLI1668.c549Check
      (hpre610_of_preC C549NLI1668.piLit C549NLI1668.preC fun _ => rfl)
      C549NLI1668.piSJet rfl (fun _ _ => rfl) ⟨(17549867627941 : Int), 249999999999⟩ ⟨(14039894102353 : Int), 199999999999⟩ ⟨(11228639854991 : Int), 199999999999⟩ ⟨(81877179332443 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1668.leaf_pos x hmem

/-- Leaf `1669` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1669.ctxC.D := hx
  have hsrc : (pnodes ⟨(71020653012591 : Int), 999999999999⟩ ⟨(4438790813287 : Int), 62499999999⟩ ⟨(56598187944699 : Int), 999999999999⟩ ⟨(82972956016081 : Int), 999999999999⟩).map PNode6.src = C549NLI1669.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1669.c549Cert C549NLI1669.ctxC
      C549NLI1669.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1669.c549Cert C549NLI1669.ctxC
      C549NLI1669.sStepC C549NLI1669.preC C549NLI1669.hstepC
      C549NLI1669.c549Check
      (hpre610_of_preC C549NLI1669.piLit C549NLI1669.preC fun _ => rfl)
      C549NLI1669.piSJet rfl (fun _ _ => rfl) ⟨(71020653012591 : Int), 999999999999⟩ ⟨(4438790813287 : Int), 62499999999⟩ ⟨(56598187944699 : Int), 999999999999⟩ ⟨(82972956016081 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1669.leaf_pos x hmem

/-- Leaf `1670` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1670.ctxC.D := hx
  have hsrc : (pnodes ⟨(569032110637 : Int), 7812499999⟩ ⟨(72836110161537 : Int), 999999999999⟩ ⟨(58706327855539 : Int), 999999999999⟩ ⟨(84639027384801 : Int), 999999999999⟩).map PNode6.src = C549NLI1670.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1670.c549Cert C549NLI1670.ctxC
      C549NLI1670.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1670.c549Cert C549NLI1670.ctxC
      C549NLI1670.sStepC C549NLI1670.preC C549NLI1670.hstepC
      C549NLI1670.c549Check
      (hpre610_of_preC C549NLI1670.piLit C549NLI1670.preC fun _ => rfl)
      C549NLI1670.piSJet rfl (fun _ _ => rfl) ⟨(569032110637 : Int), 7812499999⟩ ⟨(72836110161537 : Int), 999999999999⟩ ⟨(58706327855539 : Int), 999999999999⟩ ⟨(84639027384801 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1670.leaf_pos x hmem

/-- Leaf `1671` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1671.ctxC.D := hx
  have hsrc : (pnodes ⟨(36976453097421 : Int), 499999999999⟩ ⟨(73952906194843 : Int), 999999999999⟩ ⟨(148825744509 : Int), 2499999999⟩ ⟨(42994791291333 : Int), 499999999999⟩).map PNode6.src = C549NLI1671.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1671.c549Cert C549NLI1671.ctxC
      C549NLI1671.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1671.c549Cert C549NLI1671.ctxC
      C549NLI1671.sStepC C549NLI1671.preC C549NLI1671.hstepC
      C549NLI1671.c549Check
      (hpre610_of_preC C549NLI1671.piLit C549NLI1671.preC fun _ => rfl)
      C549NLI1671.piSJet rfl (fun _ _ => rfl) ⟨(36976453097421 : Int), 499999999999⟩ ⟨(73952906194843 : Int), 999999999999⟩ ⟨(148825744509 : Int), 2499999999⟩ ⟨(42994791291333 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1671.leaf_pos x hmem

/-- Leaf `1672` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1672.ctxC.D := hx
  have hsrc : (pnodes ⟨(584443853231 : Int), 7999999999⟩ ⟨(18263870413469 : Int), 249999999999⟩ ⟨(58971622268457 : Int), 999999999999⟩ ⟨(84832508900691 : Int), 999999999999⟩).map PNode6.src = C549NLI1672.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1672.c549Cert C549NLI1672.ctxC
      C549NLI1672.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1672.c549Cert C549NLI1672.ctxC
      C549NLI1672.sStepC C549NLI1672.preC C549NLI1672.hstepC
      C549NLI1672.c549Check
      (hpre610_of_preC C549NLI1672.piLit C549NLI1672.preC fun _ => rfl)
      C549NLI1672.piSJet rfl (fun _ _ => rfl) ⟨(584443853231 : Int), 7999999999⟩ ⟨(18263870413469 : Int), 249999999999⟩ ⟨(58971622268457 : Int), 999999999999⟩ ⟨(84832508900691 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1672.leaf_pos x hmem

/-- Leaf `1673` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1673.ctxC.D := hx
  have hsrc : (pnodes ⟨(18519790081243 : Int), 249999999999⟩ ⟨(74079160324973 : Int), 999999999999⟩ ⟨(59629494112763 : Int), 999999999999⟩ ⟨(43069035921303 : Int), 499999999999⟩).map PNode6.src = C549NLI1673.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1673.c549Cert C549NLI1673.ctxC
      C549NLI1673.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1673.c549Cert C549NLI1673.ctxC
      C549NLI1673.sStepC C549NLI1673.preC C549NLI1673.hstepC
      C549NLI1673.c549Check
      (hpre610_of_preC C549NLI1673.piLit C549NLI1673.preC fun _ => rfl)
      C549NLI1673.piSJet rfl (fun _ _ => rfl) ⟨(18519790081243 : Int), 249999999999⟩ ⟨(74079160324973 : Int), 999999999999⟩ ⟨(59629494112763 : Int), 999999999999⟩ ⟨(43069035921303 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1673.leaf_pos x hmem

/-- Leaf `1674` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1674.ctxC.D := hx
  have hsrc : (pnodes ⟨(18955355086989 : Int), 249999999999⟩ ⟨(75821420347957 : Int), 999999999999⟩ ⟨(12329827428853 : Int), 199999999999⟩ ⟨(87733456882371 : Int), 999999999999⟩).map PNode6.src = C549NLI1674.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1674.c549Cert C549NLI1674.ctxC
      C549NLI1674.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1674.c549Cert C549NLI1674.ctxC
      C549NLI1674.sStepC C549NLI1674.preC C549NLI1674.hstepC
      C549NLI1674.c549Check
      (hpre610_of_preC C549NLI1674.piLit C549NLI1674.preC fun _ => rfl)
      C549NLI1674.piSJet rfl (fun _ _ => rfl) ⟨(18955355086989 : Int), 249999999999⟩ ⟨(75821420347957 : Int), 999999999999⟩ ⟨(12329827428853 : Int), 199999999999⟩ ⟨(87733456882371 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1674.leaf_pos x hmem

/-- Leaf `1675` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1675.ctxC.D := hx
  have hsrc : (pnodes ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(62656163394787 : Int), 999999999999⟩ ⟨(44635047158453 : Int), 499999999999⟩).map PNode6.src = C549NLI1675.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1675.c549Cert C549NLI1675.ctxC
      C549NLI1675.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1675.c549Cert C549NLI1675.ctxC
      C549NLI1675.sStepC C549NLI1675.preC C549NLI1675.hstepC
      C549NLI1675.c549Check
      (hpre610_of_preC C549NLI1675.piLit C549NLI1675.preC fun _ => rfl)
      C549NLI1675.piSJet rfl (fun _ _ => rfl) ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(62656163394787 : Int), 999999999999⟩ ⟨(44635047158453 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1675.leaf_pos x hmem

/-- Leaf `1676` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1676.ctxC.D := hx
  have hsrc : (pnodes ⟨(35494699917239 : Int), 499999999999⟩ ⟨(70989399834479 : Int), 999999999999⟩ ⟨(11320480086111 : Int), 199999999999⟩ ⟨(5182285799367 : Int), 62499999999⟩).map PNode6.src = C549NLI1676.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1676.c549Cert C549NLI1676.ctxC
      C549NLI1676.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1676.c549Cert C549NLI1676.ctxC
      C549NLI1676.sStepC C549NLI1676.preC C549NLI1676.hstepC
      C549NLI1676.c549Check
      (hpre610_of_preC C549NLI1676.piLit C549NLI1676.preC fun _ => rfl)
      C549NLI1676.piSJet rfl (fun _ _ => rfl) ⟨(35494699917239 : Int), 499999999999⟩ ⟨(70989399834479 : Int), 999999999999⟩ ⟨(11320480086111 : Int), 199999999999⟩ ⟨(5182285799367 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1676.leaf_pos x hmem

/-- Leaf `1677` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1677.ctxC.D := hx
  have hsrc : (pnodes ⟨(17456020116421 : Int), 249999999999⟩ ⟨(13964816093137 : Int), 199999999999⟩ ⟨(11596406076629 : Int), 199999999999⟩ ⟨(79930523446333 : Int), 999999999999⟩).map PNode6.src = C549NLI1677.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1677.c549Cert C549NLI1677.ctxC
      C549NLI1677.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1677.c549Cert C549NLI1677.ctxC
      C549NLI1677.sStepC C549NLI1677.preC C549NLI1677.hstepC
      C549NLI1677.c549Check
      (hpre610_of_preC C549NLI1677.piLit C549NLI1677.preC fun _ => rfl)
      C549NLI1677.piSJet rfl (fun _ _ => rfl) ⟨(17456020116421 : Int), 249999999999⟩ ⟨(13964816093137 : Int), 199999999999⟩ ⟨(11596406076629 : Int), 199999999999⟩ ⟨(79930523446333 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1677.leaf_pos x hmem

/-- Leaf `1678` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1678.ctxC.D := hx
  have hsrc : (pnodes ⟨(73162371388563 : Int), 999999999999⟩ ⟨(18290592847141 : Int), 249999999999⟩ ⟨(12266658078991 : Int), 199999999999⟩ ⟨(5208051407933 : Int), 62499999999⟩).map PNode6.src = C549NLI1678.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1678.c549Cert C549NLI1678.ctxC
      C549NLI1678.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1678.c549Cert C549NLI1678.ctxC
      C549NLI1678.sStepC C549NLI1678.preC C549NLI1678.hstepC
      C549NLI1678.c549Check
      (hpre610_of_preC C549NLI1678.piLit C549NLI1678.preC fun _ => rfl)
      C549NLI1678.piSJet rfl (fun _ _ => rfl) ⟨(73162371388563 : Int), 999999999999⟩ ⟨(18290592847141 : Int), 249999999999⟩ ⟨(12266658078991 : Int), 199999999999⟩ ⟨(5208051407933 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1678.leaf_pos x hmem

/-- Leaf `1679` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1679.ctxC.D := hx
  have hsrc : (pnodes ⟨(36968950492019 : Int), 499999999999⟩ ⟨(73937900984039 : Int), 999999999999⟩ ⟨(29765649541689 : Int), 499999999999⟩ ⟨(85963078314451 : Int), 999999999999⟩).map PNode6.src = C549NLI1679.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1679.c549Cert C549NLI1679.ctxC
      C549NLI1679.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1679.c549Cert C549NLI1679.ctxC
      C549NLI1679.sStepC C549NLI1679.preC C549NLI1679.hstepC
      C549NLI1679.c549Check
      (hpre610_of_preC C549NLI1679.piLit C549NLI1679.preC fun _ => rfl)
      C549NLI1679.piSJet rfl (fun _ _ => rfl) ⟨(36968950492019 : Int), 499999999999⟩ ⟨(73937900984039 : Int), 999999999999⟩ ⟨(29765649541689 : Int), 499999999999⟩ ⟨(85963078314451 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1679.leaf_pos x hmem

/-- Leaf `1680` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1680.ctxC.D := hx
  have hsrc : (pnodes ⟨(37422913661067 : Int), 499999999999⟩ ⟨(14969165464427 : Int), 199999999999⟩ ⟨(60092783842781 : Int), 999999999999⟩ ⟨(17427166224139 : Int), 199999999999⟩).map PNode6.src = C549NLI1680.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1680.c549Cert C549NLI1680.ctxC
      C549NLI1680.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1680.c549Cert C549NLI1680.ctxC
      C549NLI1680.sStepC C549NLI1680.preC C549NLI1680.hstepC
      C549NLI1680.c549Check
      (hpre610_of_preC C549NLI1680.piLit C549NLI1680.preC fun _ => rfl)
      C549NLI1680.piSJet rfl (fun _ _ => rfl) ⟨(37422913661067 : Int), 499999999999⟩ ⟨(14969165464427 : Int), 199999999999⟩ ⟨(60092783842781 : Int), 999999999999⟩ ⟨(17427166224139 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1680.leaf_pos x hmem

/-- Leaf `1681` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1681.ctxC.D := hx
  have hsrc : (pnodes ⟨(74109110505581 : Int), 999999999999⟩ ⟨(37054555252791 : Int), 499999999999⟩ ⟨(59703878425903 : Int), 999999999999⟩ ⟨(43069035921303 : Int), 499999999999⟩).map PNode6.src = C549NLI1681.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1681.c549Cert C549NLI1681.ctxC
      C549NLI1681.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1681.c549Cert C549NLI1681.ctxC
      C549NLI1681.sStepC C549NLI1681.preC C549NLI1681.hstepC
      C549NLI1681.c549Check
      (hpre610_of_preC C549NLI1681.piLit C549NLI1681.preC fun _ => rfl)
      C549NLI1681.piSJet rfl (fun _ _ => rfl) ⟨(74109110505581 : Int), 999999999999⟩ ⟨(37054555252791 : Int), 499999999999⟩ ⟨(59703878425903 : Int), 999999999999⟩ ⟨(43069035921303 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1681.leaf_pos x hmem

/-- Leaf `1682` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1682.ctxC.D := hx
  have hsrc : (pnodes ⟨(74926164516217 : Int), 999999999999⟩ ⟨(37463082258109 : Int), 499999999999⟩ ⟨(7512871288727 : Int), 124999999999⟩ ⟨(87266793330339 : Int), 999999999999⟩).map PNode6.src = C549NLI1682.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1682.c549Cert C549NLI1682.ctxC
      C549NLI1682.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1682.c549Cert C549NLI1682.ctxC
      C549NLI1682.sStepC C549NLI1682.preC C549NLI1682.hstepC
      C549NLI1682.c549Check
      (hpre610_of_preC C549NLI1682.piLit C549NLI1682.preC fun _ => rfl)
      C549NLI1682.piSJet rfl (fun _ _ => rfl) ⟨(74926164516217 : Int), 999999999999⟩ ⟨(37463082258109 : Int), 499999999999⟩ ⟨(7512871288727 : Int), 124999999999⟩ ⟨(87266793330339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1682.leaf_pos x hmem

/-- Leaf `1683` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1683.ctxC.D := hx
  have hsrc : (pnodes ⟨(19283560693129 : Int), 249999999999⟩ ⟨(77134242772517 : Int), 999999999999⟩ ⟨(979570653269 : Int), 15624999999⟩ ⟨(11158678324921 : Int), 124999999999⟩).map PNode6.src = C549NLI1683.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1683.c549Cert C549NLI1683.ctxC
      C549NLI1683.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1683.c549Cert C549NLI1683.ctxC
      C549NLI1683.sStepC C549NLI1683.preC C549NLI1683.hstepC
      C549NLI1683.c549Check
      (hpre610_of_preC C549NLI1683.piLit C549NLI1683.preC fun _ => rfl)
      C549NLI1683.piSJet rfl (fun _ _ => rfl) ⟨(19283560693129 : Int), 249999999999⟩ ⟨(77134242772517 : Int), 999999999999⟩ ⟨(979570653269 : Int), 15624999999⟩ ⟨(11158678324921 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1683.leaf_pos x hmem

/-- Leaf `1684` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1684.ctxC.D := hx
  have hsrc : (pnodes ⟨(78255130437209 : Int), 999999999999⟩ ⟨(7825513043721 : Int), 99999999999⟩ ⟨(63467234595677 : Int), 999999999999⟩ ⟨(45331117933123 : Int), 499999999999⟩).map PNode6.src = C549NLI1684.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1684.c549Cert C549NLI1684.ctxC
      C549NLI1684.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1684.c549Cert C549NLI1684.ctxC
      C549NLI1684.sStepC C549NLI1684.preC C549NLI1684.hstepC
      C549NLI1684.c549Check
      (hpre610_of_preC C549NLI1684.piLit C549NLI1684.preC fun _ => rfl)
      C549NLI1684.piSJet rfl (fun _ _ => rfl) ⟨(78255130437209 : Int), 999999999999⟩ ⟨(7825513043721 : Int), 99999999999⟩ ⟨(63467234595677 : Int), 999999999999⟩ ⟨(45331117933123 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1684.leaf_pos x hmem

/-- Leaf `1685` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1685.ctxC.D := hx
  have hsrc : (pnodes ⟨(7560871407983 : Int), 99999999999⟩ ⟨(75608714079831 : Int), 999999999999⟩ ⟨(2439415715507 : Int), 39999999999⟩ ⟨(21957540196859 : Int), 249999999999⟩).map PNode6.src = C549NLI1685.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1685.c549Cert C549NLI1685.ctxC
      C549NLI1685.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1685.c549Cert C549NLI1685.ctxC
      C549NLI1685.sStepC C549NLI1685.preC C549NLI1685.hstepC
      C549NLI1685.c549Check
      (hpre610_of_preC C549NLI1685.piLit C549NLI1685.preC fun _ => rfl)
      C549NLI1685.piSJet rfl (fun _ _ => rfl) ⟨(7560871407983 : Int), 99999999999⟩ ⟨(75608714079831 : Int), 999999999999⟩ ⟨(2439415715507 : Int), 39999999999⟩ ⟨(21957540196859 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1685.leaf_pos x hmem

/-- Leaf `1686` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1686.ctxC.D := hx
  have hsrc : (pnodes ⟨(76751883862617 : Int), 999999999999⟩ ⟨(38375941931309 : Int), 499999999999⟩ ⟨(61792906740013 : Int), 999999999999⟩ ⟨(8923754831651 : Int), 99999999999⟩).map PNode6.src = C549NLI1686.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1686.c549Cert C549NLI1686.ctxC
      C549NLI1686.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1686.c549Cert C549NLI1686.ctxC
      C549NLI1686.sStepC C549NLI1686.preC C549NLI1686.hstepC
      C549NLI1686.c549Check
      (hpre610_of_preC C549NLI1686.piLit C549NLI1686.preC fun _ => rfl)
      C549NLI1686.piSJet rfl (fun _ _ => rfl) ⟨(76751883862617 : Int), 999999999999⟩ ⟨(38375941931309 : Int), 499999999999⟩ ⟨(61792906740013 : Int), 999999999999⟩ ⟨(8923754831651 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1686.leaf_pos x hmem

/-- Leaf `1687` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1687.ctxC.D := hx
  have hsrc : (pnodes ⟨(15654977712901 : Int), 199999999999⟩ ⟨(39137444282253 : Int), 499999999999⟩ ⟨(12708461030161 : Int), 199999999999⟩ ⟨(18128752649527 : Int), 199999999999⟩).map PNode6.src = C549NLI1687.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1687.c549Cert C549NLI1687.ctxC
      C549NLI1687.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1687.c549Cert C549NLI1687.ctxC
      C549NLI1687.sStepC C549NLI1687.preC C549NLI1687.hstepC
      C549NLI1687.c549Check
      (hpre610_of_preC C549NLI1687.piLit C549NLI1687.preC fun _ => rfl)
      C549NLI1687.piSJet rfl (fun _ _ => rfl) ⟨(15654977712901 : Int), 199999999999⟩ ⟨(39137444282253 : Int), 499999999999⟩ ⟨(12708461030161 : Int), 199999999999⟩ ⟨(18128752649527 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1687.leaf_pos x hmem

/-- Leaf `1688` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1688.ctxC.D := hx
  have hsrc : (pnodes ⟨(19936095999283 : Int), 249999999999⟩ ⟨(79744383997133 : Int), 999999999999⟩ ⟨(161868532971 : Int), 2499999999⟩ ⟨(92336915930601 : Int), 999999999999⟩).map PNode6.src = C549NLI1688.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1688.c549Cert C549NLI1688.ctxC
      C549NLI1688.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1688.c549Cert C549NLI1688.ctxC
      C549NLI1688.sStepC C549NLI1688.preC C549NLI1688.hstepC
      C549NLI1688.c549Check
      (hpre610_of_preC C549NLI1688.piLit C549NLI1688.preC fun _ => rfl)
      C549NLI1688.piSJet rfl (fun _ _ => rfl) ⟨(19936095999283 : Int), 249999999999⟩ ⟨(79744383997133 : Int), 999999999999⟩ ⟨(161868532971 : Int), 2499999999⟩ ⟨(92336915930601 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1688.leaf_pos x hmem

/-- Leaf `1689` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1689.ctxC.D := hx
  have hsrc : (pnodes ⟨(78729395898839 : Int), 999999999999⟩ ⟨(1968234897471 : Int), 24999999999⟩ ⟨(64067686884759 : Int), 999999999999⟩ ⟨(45530119301483 : Int), 499999999999⟩).map PNode6.src = C549NLI1689.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1689.c549Cert C549NLI1689.ctxC
      C549NLI1689.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1689.c549Cert C549NLI1689.ctxC
      C549NLI1689.sStepC C549NLI1689.preC C549NLI1689.hstepC
      C549NLI1689.c549Check
      (hpre610_of_preC C549NLI1689.piLit C549NLI1689.preC fun _ => rfl)
      C549NLI1689.piSJet rfl (fun _ _ => rfl) ⟨(78729395898839 : Int), 999999999999⟩ ⟨(1968234897471 : Int), 24999999999⟩ ⟨(64067686884759 : Int), 999999999999⟩ ⟨(45530119301483 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1689.leaf_pos x hmem

/-- Leaf `1690` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1690.ctxC.D := hx
  have hsrc : (pnodes ⟨(80037183678141 : Int), 999999999999⟩ ⟨(40018591839071 : Int), 499999999999⟩ ⟨(65039514045431 : Int), 999999999999⟩ ⟨(92637806294143 : Int), 999999999999⟩).map PNode6.src = C549NLI1690.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1690.c549Cert C549NLI1690.ctxC
      C549NLI1690.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1690.c549Cert C549NLI1690.ctxC
      C549NLI1690.sStepC C549NLI1690.preC C549NLI1690.hstepC
      C549NLI1690.c549Check
      (hpre610_of_preC C549NLI1690.piLit C549NLI1690.preC fun _ => rfl)
      C549NLI1690.piSJet rfl (fun _ _ => rfl) ⟨(80037183678141 : Int), 999999999999⟩ ⟨(40018591839071 : Int), 499999999999⟩ ⟨(65039514045431 : Int), 999999999999⟩ ⟨(92637806294143 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1690.leaf_pos x hmem

/-- Leaf `1691` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1691.ctxC.D := hx
  have hsrc : (pnodes ⟨(16487762720649 : Int), 199999999999⟩ ⟨(41219406801623 : Int), 499999999999⟩ ⟨(65417328311061 : Int), 999999999999⟩ ⟨(48251655757249 : Int), 499999999999⟩).map PNode6.src = C549NLI1691.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1691.c549Cert C549NLI1691.ctxC
      C549NLI1691.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1691.c549Cert C549NLI1691.ctxC
      C549NLI1691.sStepC C549NLI1691.preC C549NLI1691.hstepC
      C549NLI1691.c549Check
      (hpre610_of_preC C549NLI1691.piLit C549NLI1691.preC fun _ => rfl)
      C549NLI1691.piSJet rfl (fun _ _ => rfl) ⟨(16487762720649 : Int), 199999999999⟩ ⟨(41219406801623 : Int), 499999999999⟩ ⟨(65417328311061 : Int), 999999999999⟩ ⟨(48251655757249 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1691.leaf_pos x hmem

/-- Leaf `1692` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1692.ctxC.D := hx
  have hsrc : (pnodes ⟨(3835191975127 : Int), 49999999999⟩ ⟨(76703839502541 : Int), 999999999999⟩ ⟨(386235810481 : Int), 6249999999⟩ ⟨(44575774237909 : Int), 499999999999⟩).map PNode6.src = C549NLI1692.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1692.c549Cert C549NLI1692.ctxC
      C549NLI1692.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1692.c549Cert C549NLI1692.ctxC
      C549NLI1692.sStepC C549NLI1692.preC C549NLI1692.hstepC
      C549NLI1692.c549Check
      (hpre610_of_preC C549NLI1692.piLit C549NLI1692.preC fun _ => rfl)
      C549NLI1692.piSJet rfl (fun _ _ => rfl) ⟨(3835191975127 : Int), 49999999999⟩ ⟨(76703839502541 : Int), 999999999999⟩ ⟨(386235810481 : Int), 6249999999⟩ ⟨(44575774237909 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1692.leaf_pos x hmem

/-- Leaf `1693` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1693.ctxC.D := hx
  have hsrc : (pnodes ⟨(19406353240133 : Int), 249999999999⟩ ⟨(77625412960533 : Int), 999999999999⟩ ⟨(60870860929 : Int), 976562499⟩ ⟨(3614672537647 : Int), 39999999999⟩).map PNode6.src = C549NLI1693.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1693.c549Cert C549NLI1693.ctxC
      C549NLI1693.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1693.c549Cert C549NLI1693.ctxC
      C549NLI1693.sStepC C549NLI1693.preC C549NLI1693.hstepC
      C549NLI1693.c549Check
      (hpre610_of_preC C549NLI1693.piLit C549NLI1693.preC fun _ => rfl)
      C549NLI1693.piSJet rfl (fun _ _ => rfl) ⟨(19406353240133 : Int), 249999999999⟩ ⟨(77625412960533 : Int), 999999999999⟩ ⟨(60870860929 : Int), 976562499⟩ ⟨(3614672537647 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1693.leaf_pos x hmem

/-- Leaf `1694` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1694.ctxC.D := hx
  have hsrc : (pnodes ⟨(79713560061819 : Int), 999999999999⟩ ⟨(3985678003091 : Int), 49999999999⟩ ⟨(16187543738353 : Int), 249999999999⟩ ⟨(92281732531207 : Int), 999999999999⟩).map PNode6.src = C549NLI1694.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1694.c549Cert C549NLI1694.ctxC
      C549NLI1694.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1694.c549Cert C549NLI1694.ctxC
      C549NLI1694.sStepC C549NLI1694.preC C549NLI1694.hstepC
      C549NLI1694.c549Check
      (hpre610_of_preC C549NLI1694.piLit C549NLI1694.preC fun _ => rfl)
      C549NLI1694.piSJet rfl (fun _ _ => rfl) ⟨(79713560061819 : Int), 999999999999⟩ ⟨(3985678003091 : Int), 49999999999⟩ ⟨(16187543738353 : Int), 249999999999⟩ ⟨(92281732531207 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1694.leaf_pos x hmem

/-- Leaf `1695` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1695.ctxC.D := hx
  have hsrc : (pnodes ⟨(40495145047231 : Int), 499999999999⟩ ⟨(80990290094463 : Int), 999999999999⟩ ⟨(65720072783921 : Int), 999999999999⟩ ⟨(46903427946277 : Int), 499999999999⟩).map PNode6.src = C549NLI1695.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1695.c549Cert C549NLI1695.ctxC
      C549NLI1695.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1695.c549Cert C549NLI1695.ctxC
      C549NLI1695.sStepC C549NLI1695.preC C549NLI1695.hstepC
      C549NLI1695.c549Check
      (hpre610_of_preC C549NLI1695.piLit C549NLI1695.preC fun _ => rfl)
      C549NLI1695.piSJet rfl (fun _ _ => rfl) ⟨(40495145047231 : Int), 499999999999⟩ ⟨(80990290094463 : Int), 999999999999⟩ ⟨(65720072783921 : Int), 999999999999⟩ ⟨(46903427946277 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1695.leaf_pos x hmem

/-- Leaf `1696` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1696.ctxC.D := hx
  have hsrc : (pnodes ⟨(8008322828881 : Int), 99999999999⟩ ⟨(80083228288811 : Int), 999999999999⟩ ⟨(32576843636599 : Int), 499999999999⟩ ⟨(5789822678167 : Int), 62499999999⟩).map PNode6.src = C549NLI1696.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1696.c549Cert C549NLI1696.ctxC
      C549NLI1696.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1696.c549Cert C549NLI1696.ctxC
      C549NLI1696.sStepC C549NLI1696.preC C549NLI1696.hstepC
      C549NLI1696.c549Check
      (hpre610_of_preC C549NLI1696.piLit C549NLI1696.preC fun _ => rfl)
      C549NLI1696.piSJet rfl (fun _ _ => rfl) ⟨(8008322828881 : Int), 99999999999⟩ ⟨(80083228288811 : Int), 999999999999⟩ ⟨(32576843636599 : Int), 499999999999⟩ ⟨(5789822678167 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1696.leaf_pos x hmem

/-- Leaf `1697` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1697.ctxC.D := hx
  have hsrc : (pnodes ⟨(81202975796761 : Int), 999999999999⟩ ⟨(40601487898381 : Int), 499999999999⟩ ⟨(32948040439993 : Int), 499999999999⟩ ⟨(11756350066797 : Int), 124999999999⟩).map PNode6.src = C549NLI1697.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1697.c549Cert C549NLI1697.ctxC
      C549NLI1697.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1697.c549Cert C549NLI1697.ctxC
      C549NLI1697.sStepC C549NLI1697.preC C549NLI1697.hstepC
      C549NLI1697.c549Check
      (hpre610_of_preC C549NLI1697.piLit C549NLI1697.preC fun _ => rfl)
      C549NLI1697.piSJet rfl (fun _ _ => rfl) ⟨(81202975796761 : Int), 999999999999⟩ ⟨(40601487898381 : Int), 499999999999⟩ ⟨(32948040439993 : Int), 499999999999⟩ ⟨(11756350066797 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1697.leaf_pos x hmem

/-- Leaf `1698` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1698.ctxC.D := hx
  have hsrc : (pnodes ⟨(42002709517159 : Int), 499999999999⟩ ⟨(84005419034319 : Int), 999999999999⟩ ⟨(66763913188947 : Int), 999999999999⟩ ⟨(98266987080919 : Int), 999999999999⟩).map PNode6.src = C549NLI1698.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1698.c549Cert C549NLI1698.ctxC
      C549NLI1698.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1698.c549Cert C549NLI1698.ctxC
      C549NLI1698.sStepC C549NLI1698.preC C549NLI1698.hstepC
      C549NLI1698.c549Check
      (hpre610_of_preC C549NLI1698.piLit C549NLI1698.preC fun _ => rfl)
      C549NLI1698.piSJet rfl (fun _ _ => rfl) ⟨(42002709517159 : Int), 499999999999⟩ ⟨(84005419034319 : Int), 999999999999⟩ ⟨(66763913188947 : Int), 999999999999⟩ ⟨(98266987080919 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1698.leaf_pos x hmem

/-- Leaf `1699` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1699.ctxC.D := hx
  have hsrc : (pnodes ⟨(75539131871087 : Int), 999999999999⟩ ⟨(4721195741943 : Int), 62499999999⟩ ⟨(60087315695329 : Int), 999999999999⟩ ⟨(706623990771 : Int), 7999999999⟩).map PNode6.src = C549NLI1699.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1699.c549Cert C549NLI1699.ctxC
      C549NLI1699.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1699.c549Cert C549NLI1699.ctxC
      C549NLI1699.sStepC C549NLI1699.preC C549NLI1699.hstepC
      C549NLI1699.c549Check
      (hpre610_of_preC C549NLI1699.piLit C549NLI1699.preC fun _ => rfl)
      C549NLI1699.piSJet rfl (fun _ _ => rfl) ⟨(75539131871087 : Int), 999999999999⟩ ⟨(4721195741943 : Int), 62499999999⟩ ⟨(60087315695329 : Int), 999999999999⟩ ⟨(706623990771 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1699.leaf_pos x hmem

/-- Leaf `1700` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1700.ctxC.D := hx
  have hsrc : (pnodes ⟨(39267360319537 : Int), 499999999999⟩ ⟨(3141388825563 : Int), 39999999999⟩ ⟨(62965669526841 : Int), 999999999999⟩ ⟨(91491688981851 : Int), 999999999999⟩).map PNode6.src = C549NLI1700.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1700.c549Cert C549NLI1700.ctxC
      C549NLI1700.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1700.c549Cert C549NLI1700.ctxC
      C549NLI1700.sStepC C549NLI1700.preC C549NLI1700.hstepC
      C549NLI1700.c549Check
      (hpre610_of_preC C549NLI1700.piLit C549NLI1700.preC fun _ => rfl)
      C549NLI1700.piSJet rfl (fun _ _ => rfl) ⟨(39267360319537 : Int), 499999999999⟩ ⟨(3141388825563 : Int), 39999999999⟩ ⟨(62965669526841 : Int), 999999999999⟩ ⟨(91491688981851 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1700.leaf_pos x hmem

/-- Leaf `1701` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1701.ctxC.D := hx
  have hsrc : (pnodes ⟨(78452629408119 : Int), 999999999999⟩ ⟨(1961315735203 : Int), 24999999999⟩ ⟨(62877607696059 : Int), 999999999999⟩ ⟨(91411359100037 : Int), 999999999999⟩).map PNode6.src = C549NLI1701.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1701.c549Cert C549NLI1701.ctxC
      C549NLI1701.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1701.c549Cert C549NLI1701.ctxC
      C549NLI1701.sStepC C549NLI1701.preC C549NLI1701.hstepC
      C549NLI1701.c549Check
      (hpre610_of_preC C549NLI1701.piLit C549NLI1701.preC fun _ => rfl)
      C549NLI1701.piSJet rfl (fun _ _ => rfl) ⟨(78452629408119 : Int), 999999999999⟩ ⟨(1961315735203 : Int), 24999999999⟩ ⟨(62877607696059 : Int), 999999999999⟩ ⟨(91411359100037 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1701.leaf_pos x hmem

/-- Leaf `1702` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1702.ctxC.D := hx
  have hsrc : (pnodes ⟨(40804057992401 : Int), 499999999999⟩ ⟨(81608115984803 : Int), 999999999999⟩ ⟨(32965635721549 : Int), 499999999999⟩ ⟨(47362529057987 : Int), 499999999999⟩).map PNode6.src = C549NLI1702.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1702.c549Cert C549NLI1702.ctxC
      C549NLI1702.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1702.c549Cert C549NLI1702.ctxC
      C549NLI1702.sStepC C549NLI1702.preC C549NLI1702.hstepC
      C549NLI1702.c549Check
      (hpre610_of_preC C549NLI1702.piLit C549NLI1702.preC fun _ => rfl)
      C549NLI1702.piSJet rfl (fun _ _ => rfl) ⟨(40804057992401 : Int), 499999999999⟩ ⟨(81608115984803 : Int), 999999999999⟩ ⟨(32965635721549 : Int), 499999999999⟩ ⟨(47362529057987 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1702.leaf_pos x hmem

/-- Leaf `1703` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1703.ctxC.D := hx
  have hsrc : (pnodes ⟨(75979827833771 : Int), 999999999999⟩ ⟨(18994956958443 : Int), 249999999999⟩ ⟨(3115180576229 : Int), 49999999999⟩ ⟨(87545008231727 : Int), 999999999999⟩).map PNode6.src = C549NLI1703.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1703.c549Cert C549NLI1703.ctxC
      C549NLI1703.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1703.c549Cert C549NLI1703.ctxC
      C549NLI1703.sStepC C549NLI1703.preC C549NLI1703.hstepC
      C549NLI1703.c549Check
      (hpre610_of_preC C549NLI1703.piLit C549NLI1703.preC fun _ => rfl)
      C549NLI1703.piSJet rfl (fun _ _ => rfl) ⟨(75979827833771 : Int), 999999999999⟩ ⟨(18994956958443 : Int), 249999999999⟩ ⟨(3115180576229 : Int), 49999999999⟩ ⟨(87545008231727 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1703.leaf_pos x hmem

/-- Leaf `1704` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1704.ctxC.D := hx
  have hsrc : (pnodes ⟨(38558748259327 : Int), 499999999999⟩ ⟨(15423499303731 : Int), 199999999999⟩ ⟨(31540223960291 : Int), 499999999999⟩ ⟨(22241674887399 : Int), 249999999999⟩).map PNode6.src = C549NLI1704.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1704.c549Cert C549NLI1704.ctxC
      C549NLI1704.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1704.c549Cert C549NLI1704.ctxC
      C549NLI1704.sStepC C549NLI1704.preC C549NLI1704.hstepC
      C549NLI1704.c549Check
      (hpre610_of_preC C549NLI1704.piLit C549NLI1704.preC fun _ => rfl)
      C549NLI1704.piSJet rfl (fun _ _ => rfl) ⟨(38558748259327 : Int), 499999999999⟩ ⟨(15423499303731 : Int), 199999999999⟩ ⟨(31540223960291 : Int), 499999999999⟩ ⟨(22241674887399 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1704.leaf_pos x hmem

/-- Leaf `1705` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1705.ctxC.D := hx
  have hsrc : (pnodes ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(6406616531861 : Int), 99999999999⟩ ⟨(11636643684551 : Int), 124999999999⟩).map PNode6.src = C549NLI1705.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1705.c549Cert C549NLI1705.ctxC
      C549NLI1705.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1705.c549Cert C549NLI1705.ctxC
      C549NLI1705.sStepC C549NLI1705.preC C549NLI1705.hstepC
      C549NLI1705.c549Check
      (hpre610_of_preC C549NLI1705.piLit C549NLI1705.preC fun _ => rfl)
      C549NLI1705.piSJet rfl (fun _ _ => rfl) ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(6406616531861 : Int), 99999999999⟩ ⟨(11636643684551 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1705.leaf_pos x hmem

/-- Leaf `1706` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1706.ctxC.D := hx
  have hsrc : (pnodes ⟨(2470969967373 : Int), 31249999999⟩ ⟨(79071038955937 : Int), 999999999999⟩ ⟨(32699441071863 : Int), 499999999999⟩ ⟨(45352631173653 : Int), 499999999999⟩).map PNode6.src = C549NLI1706.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1706.c549Cert C549NLI1706.ctxC
      C549NLI1706.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1706.c549Cert C549NLI1706.ctxC
      C549NLI1706.sStepC C549NLI1706.preC C549NLI1706.hstepC
      C549NLI1706.c549Check
      (hpre610_of_preC C549NLI1706.piLit C549NLI1706.preC fun _ => rfl)
      C549NLI1706.piSJet rfl (fun _ _ => rfl) ⟨(2470969967373 : Int), 31249999999⟩ ⟨(79071038955937 : Int), 999999999999⟩ ⟨(32699441071863 : Int), 499999999999⟩ ⟨(45352631173653 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1706.leaf_pos x hmem

/-- Leaf `1707` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1707.ctxC.D := hx
  have hsrc : (pnodes ⟨(80463464567611 : Int), 999999999999⟩ ⟨(20115866141903 : Int), 249999999999⟩ ⟨(33223218971983 : Int), 499999999999⟩ ⟨(92377535932743 : Int), 999999999999⟩).map PNode6.src = C549NLI1707.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1707.c549Cert C549NLI1707.ctxC
      C549NLI1707.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1707.c549Cert C549NLI1707.ctxC
      C549NLI1707.sStepC C549NLI1707.preC C549NLI1707.hstepC
      C549NLI1707.c549Check
      (hpre610_of_preC C549NLI1707.piLit C549NLI1707.preC fun _ => rfl)
      C549NLI1707.piSJet rfl (fun _ _ => rfl) ⟨(80463464567611 : Int), 999999999999⟩ ⟨(20115866141903 : Int), 249999999999⟩ ⟨(33223218971983 : Int), 499999999999⟩ ⟨(92377535932743 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1707.leaf_pos x hmem

/-- Leaf `1708` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1708.ctxC.D := hx
  have hsrc : (pnodes ⟨(2601038571023 : Int), 31249999999⟩ ⟨(83233234272737 : Int), 999999999999⟩ ⟨(3364203080889 : Int), 49999999999⟩ ⟨(603647688899 : Int), 6249999999⟩).map PNode6.src = C549NLI1708.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1708.c549Cert C549NLI1708.ctxC
      C549NLI1708.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1708.c549Cert C549NLI1708.ctxC
      C549NLI1708.sStepC C549NLI1708.preC C549NLI1708.hstepC
      C549NLI1708.c549Check
      (hpre610_of_preC C549NLI1708.piLit C549NLI1708.preC fun _ => rfl)
      C549NLI1708.piSJet rfl (fun _ _ => rfl) ⟨(2601038571023 : Int), 31249999999⟩ ⟨(83233234272737 : Int), 999999999999⟩ ⟨(3364203080889 : Int), 49999999999⟩ ⟨(603647688899 : Int), 6249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1708.leaf_pos x hmem

/-- Leaf `1709` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1709.ctxC.D := hx
  have hsrc : (pnodes ⟨(81569167765057 : Int), 999999999999⟩ ⟨(40784583882529 : Int), 499999999999⟩ ⟨(65409478291093 : Int), 999999999999⟩ ⟨(47509626417851 : Int), 499999999999⟩).map PNode6.src = C549NLI1709.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1709.c549Cert C549NLI1709.ctxC
      C549NLI1709.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1709.c549Cert C549NLI1709.ctxC
      C549NLI1709.sStepC C549NLI1709.preC C549NLI1709.hstepC
      C549NLI1709.c549Check
      (hpre610_of_preC C549NLI1709.piLit C549NLI1709.preC fun _ => rfl)
      C549NLI1709.piSJet rfl (fun _ _ => rfl) ⟨(81569167765057 : Int), 999999999999⟩ ⟨(40784583882529 : Int), 499999999999⟩ ⟨(65409478291093 : Int), 999999999999⟩ ⟨(47509626417851 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1709.leaf_pos x hmem

/-- Leaf `1710` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1710.ctxC.D := hx
  have hsrc : (pnodes ⟨(16934668716151 : Int), 199999999999⟩ ⟨(21168335895189 : Int), 249999999999⟩ ⟨(68342270441599 : Int), 999999999999⟩ ⟨(98328451107381 : Int), 999999999999⟩).map PNode6.src = C549NLI1710.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1710.c549Cert C549NLI1710.ctxC
      C549NLI1710.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1710.c549Cert C549NLI1710.ctxC
      C549NLI1710.sStepC C549NLI1710.preC C549NLI1710.hstepC
      C549NLI1710.c549Check
      (hpre610_of_preC C549NLI1710.piLit C549NLI1710.preC fun _ => rfl)
      C549NLI1710.piSJet rfl (fun _ _ => rfl) ⟨(16934668716151 : Int), 199999999999⟩ ⟨(21168335895189 : Int), 249999999999⟩ ⟨(68342270441599 : Int), 999999999999⟩ ⟨(98328451107381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1710.leaf_pos x hmem

/-- Leaf `1711` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1711.ctxC.D := hx
  have hsrc : (pnodes ⟨(42386037186741 : Int), 499999999999⟩ ⟨(84772074373483 : Int), 999999999999⟩ ⟨(68539477580701 : Int), 999999999999⟩ ⟨(12295164954243 : Int), 124999999999⟩).map PNode6.src = C549NLI1711.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1711.c549Cert C549NLI1711.ctxC
      C549NLI1711.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1711.c549Cert C549NLI1711.ctxC
      C549NLI1711.sStepC C549NLI1711.preC C549NLI1711.hstepC
      C549NLI1711.c549Check
      (hpre610_of_preC C549NLI1711.piLit C549NLI1711.preC fun _ => rfl)
      C549NLI1711.piSJet rfl (fun _ _ => rfl) ⟨(42386037186741 : Int), 499999999999⟩ ⟨(84772074373483 : Int), 999999999999⟩ ⟨(68539477580701 : Int), 999999999999⟩ ⟨(12295164954243 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1711.leaf_pos x hmem

/-- Leaf `1712` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1712.ctxC.D := hx
  have hsrc : (pnodes ⟨(17613029294397 : Int), 199999999999⟩ ⟨(44032573235993 : Int), 499999999999⟩ ⟨(35832220291463 : Int), 499999999999⟩ ⟨(25464617612239 : Int), 249999999999⟩).map PNode6.src = C549NLI1712.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1712.c549Cert C549NLI1712.ctxC
      C549NLI1712.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1712.c549Cert C549NLI1712.ctxC
      C549NLI1712.sStepC C549NLI1712.preC C549NLI1712.hstepC
      C549NLI1712.c549Check
      (hpre610_of_preC C549NLI1712.piLit C549NLI1712.preC fun _ => rfl)
      C549NLI1712.piSJet rfl (fun _ _ => rfl) ⟨(17613029294397 : Int), 199999999999⟩ ⟨(44032573235993 : Int), 499999999999⟩ ⟨(35832220291463 : Int), 499999999999⟩ ⟨(25464617612239 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1712.leaf_pos x hmem

/-- Leaf `1713` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1713.ctxC.D := hx
  have hsrc : (pnodes ⟨(20725140284817 : Int), 249999999999⟩ ⟨(82900561139269 : Int), 999999999999⟩ ⟨(66470025425959 : Int), 999999999999⟩ ⟨(48287528913487 : Int), 499999999999⟩).map PNode6.src = C549NLI1713.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1713.c549Cert C549NLI1713.ctxC
      C549NLI1713.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1713.c549Cert C549NLI1713.ctxC
      C549NLI1713.sStepC C549NLI1713.preC C549NLI1713.hstepC
      C549NLI1713.c549Check
      (hpre610_of_preC C549NLI1713.piLit C549NLI1713.preC fun _ => rfl)
      C549NLI1713.piSJet rfl (fun _ _ => rfl) ⟨(20725140284817 : Int), 249999999999⟩ ⟨(82900561139269 : Int), 999999999999⟩ ⟨(66470025425959 : Int), 999999999999⟩ ⟨(48287528913487 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1713.leaf_pos x hmem

/-- Leaf `1714` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1714.ctxC.D := hx
  have hsrc : (pnodes ⟨(10790257982797 : Int), 124999999999⟩ ⟨(86322063862377 : Int), 999999999999⟩ ⟨(69754926162847 : Int), 999999999999⟩ ⟨(50093032686533 : Int), 499999999999⟩).map PNode6.src = C549NLI1714.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1714.c549Cert C549NLI1714.ctxC
      C549NLI1714.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1714.c549Cert C549NLI1714.ctxC
      C549NLI1714.sStepC C549NLI1714.preC C549NLI1714.hstepC
      C549NLI1714.c549Check
      (hpre610_of_preC C549NLI1714.piLit C549NLI1714.preC fun _ => rfl)
      C549NLI1714.piSJet rfl (fun _ _ => rfl) ⟨(10790257982797 : Int), 124999999999⟩ ⟨(86322063862377 : Int), 999999999999⟩ ⟨(69754926162847 : Int), 999999999999⟩ ⟨(50093032686533 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1714.leaf_pos x hmem

/-- Leaf `1715` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1715.ctxC.D := hx
  have hsrc : (pnodes ⟨(17280938202797 : Int), 199999999999⟩ ⟨(43202345506993 : Int), 499999999999⟩ ⟨(2796383894869 : Int), 39999999999⟩ ⟨(12527587964773 : Int), 124999999999⟩).map PNode6.src = C549NLI1715.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1715.c549Cert C549NLI1715.ctxC
      C549NLI1715.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1715.c549Cert C549NLI1715.ctxC
      C549NLI1715.sStepC C549NLI1715.preC C549NLI1715.hstepC
      C549NLI1715.c549Check
      (hpre610_of_preC C549NLI1715.piLit C549NLI1715.preC fun _ => rfl)
      C549NLI1715.piSJet rfl (fun _ _ => rfl) ⟨(17280938202797 : Int), 199999999999⟩ ⟨(43202345506993 : Int), 499999999999⟩ ⟨(2796383894869 : Int), 39999999999⟩ ⟨(12527587964773 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1715.leaf_pos x hmem

/-- Leaf `1716` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1716.ctxC.D := hx
  have hsrc : (pnodes ⟨(17992187889651 : Int), 199999999999⟩ ⟨(1405639678879 : Int), 15624999999⟩ ⟨(18329941532587 : Int), 249999999999⟩ ⟨(51985943165957 : Int), 499999999999⟩).map PNode6.src = C549NLI1716.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1716.c549Cert C549NLI1716.ctxC
      C549NLI1716.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1716.c549Cert C549NLI1716.ctxC
      C549NLI1716.sStepC C549NLI1716.preC C549NLI1716.hstepC
      C549NLI1716.c549Check
      (hpre610_of_preC C549NLI1716.piLit C549NLI1716.preC fun _ => rfl)
      C549NLI1716.piSJet rfl (fun _ _ => rfl) ⟨(17992187889651 : Int), 199999999999⟩ ⟨(1405639678879 : Int), 15624999999⟩ ⟨(18329941532587 : Int), 249999999999⟩ ⟨(51985943165957 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1716.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 106-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 106) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1100.leafB j).mem x) :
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
  | ⟨101, _⟩, hx => exact lf101 x hx
  | ⟨102, _⟩, hx => exact lf102 x hx
  | ⟨103, _⟩, hx => exact lf103 x hx
  | ⟨104, _⟩, hx => exact lf104 x hx
  | ⟨105, _⟩, hx => exact lf105 x hx
  | ⟨j + 106, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1100
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
