/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1101 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 99 G4 fleet leaves (`C549NLI1717`..
`C549NLI1815`, in `CoverTree1983.Shard1101.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1101
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1717
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1718
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1719
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1720
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1721
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1722
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1723
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1724
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1725
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1726
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1727
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1728
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1729
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1730
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1731
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1732
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1733
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1734
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1735
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1736
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1737
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1738
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1739
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1740
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1741
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1742
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1743
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1744
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1745
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1746
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1747
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1748
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1749
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1750
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1751
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1752
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1753
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1754
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1755
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1756
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1757
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1758
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1759
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1760
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1761
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1762
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1763
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1764
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1765
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1766
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1767
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1768
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1769
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1770
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1771
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1772
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1773
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1774
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1775
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1776
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1777
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1778
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1779
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1780
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1781
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1782
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1783
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1784
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1785
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1786
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1787
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1788
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1789
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1790
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1791
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1792
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1793
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1794
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1795
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1796
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1797
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1798
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1799
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1800
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1801
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1802
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1803
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1804
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1805
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1806
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1807
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1808
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1809
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1810
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1811
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1812
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1813
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1814
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1815

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1101

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1717` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1717.ctxC.D := hx
  have hsrc : (pnodes ⟨(17549867627941 : Int), 249999999999⟩ ⟨(14039894102353 : Int), 199999999999⟩ ⟨(56164050629521 : Int), 999999999999⟩ ⟨(40931438825031 : Int), 499999999999⟩).map PNode6.src = C549NLI1717.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1717.c549Cert C549NLI1717.ctxC
      C549NLI1717.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1717.c549Cert C549NLI1717.ctxC
      C549NLI1717.sStepC C549NLI1717.preC C549NLI1717.hstepC
      C549NLI1717.c549Check
      (hpre610_of_preC C549NLI1717.piLit C549NLI1717.preC fun _ => rfl)
      C549NLI1717.piSJet rfl (fun _ _ => rfl) ⟨(17549867627941 : Int), 249999999999⟩ ⟨(14039894102353 : Int), 199999999999⟩ ⟨(56164050629521 : Int), 999999999999⟩ ⟨(40931438825031 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1717.leaf_pos x hmem

/-- Leaf `1718` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1718.ctxC.D := hx
  have hsrc : (pnodes ⟨(569032110637 : Int), 7812499999⟩ ⟨(72836110161537 : Int), 999999999999⟩ ⟨(58738027817943 : Int), 999999999999⟩ ⟨(5288564452173 : Int), 62499999999⟩).map PNode6.src = C549NLI1718.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1718.c549Cert C549NLI1718.ctxC
      C549NLI1718.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1718.c549Cert C549NLI1718.ctxC
      C549NLI1718.sStepC C549NLI1718.preC C549NLI1718.hstepC
      C549NLI1718.c549Check
      (hpre610_of_preC C549NLI1718.piLit C549NLI1718.preC fun _ => rfl)
      C549NLI1718.piSJet rfl (fun _ _ => rfl) ⟨(569032110637 : Int), 7812499999⟩ ⟨(72836110161537 : Int), 999999999999⟩ ⟨(58738027817943 : Int), 999999999999⟩ ⟨(5288564452173 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1718.leaf_pos x hmem

/-- Leaf `1719` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1719.ctxC.D := hx
  have hsrc : (pnodes ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩).map PNode6.src = C549NLI1719.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1719.c549Cert C549NLI1719.ctxC
      C549NLI1719.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1719.c549Cert C549NLI1719.ctxC
      C549NLI1719.sStepC C549NLI1719.preC C549NLI1719.hstepC
      C549NLI1719.c549Check
      (hpre610_of_preC C549NLI1719.piLit C549NLI1719.preC fun _ => rfl)
      C549NLI1719.piSJet rfl (fun _ _ => rfl) ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57739030065273 : Int), 999999999999⟩ ⟨(39678062549927 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1719.leaf_pos x hmem

/-- Leaf `1720` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1720.ctxC.D := hx
  have hsrc : (pnodes ⟨(9062332095757 : Int), 124999999999⟩ ⟨(72498656766057 : Int), 999999999999⟩ ⟨(60871182935221 : Int), 999999999999⟩ ⟨(5156461947853 : Int), 62499999999⟩).map PNode6.src = C549NLI1720.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1720.c549Cert C549NLI1720.ctxC
      C549NLI1720.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1720.c549Cert C549NLI1720.ctxC
      C549NLI1720.sStepC C549NLI1720.preC C549NLI1720.hstepC
      C549NLI1720.c549Check
      (hpre610_of_preC C549NLI1720.piLit C549NLI1720.preC fun _ => rfl)
      C549NLI1720.piSJet rfl (fun _ _ => rfl) ⟨(9062332095757 : Int), 124999999999⟩ ⟨(72498656766057 : Int), 999999999999⟩ ⟨(60871182935221 : Int), 999999999999⟩ ⟨(5156461947853 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1720.leaf_pos x hmem

/-- Leaf `1721` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1721.ctxC.D := hx
  have hsrc : (pnodes ⟨(36976453097421 : Int), 499999999999⟩ ⟨(73952906194843 : Int), 999999999999⟩ ⟨(59516499720123 : Int), 999999999999⟩ ⟨(4299956665593 : Int), 49999999999⟩).map PNode6.src = C549NLI1721.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1721.c549Cert C549NLI1721.ctxC
      C549NLI1721.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1721.c549Cert C549NLI1721.ctxC
      C549NLI1721.sStepC C549NLI1721.preC C549NLI1721.hstepC
      C549NLI1721.c549Check
      (hpre610_of_preC C549NLI1721.piLit C549NLI1721.preC fun _ => rfl)
      C549NLI1721.piSJet rfl (fun _ _ => rfl) ⟨(36976453097421 : Int), 499999999999⟩ ⟨(73952906194843 : Int), 999999999999⟩ ⟨(59516499720123 : Int), 999999999999⟩ ⟨(4299956665593 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1721.leaf_pos x hmem

/-- Leaf `1722` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1722.ctxC.D := hx
  have hsrc : (pnodes ⟨(584443853231 : Int), 7999999999⟩ ⟨(18263870413469 : Int), 249999999999⟩ ⟨(14753832539899 : Int), 249999999999⟩ ⟨(84802108496861 : Int), 999999999999⟩).map PNode6.src = C549NLI1722.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1722.c549Cert C549NLI1722.ctxC
      C549NLI1722.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1722.c549Cert C549NLI1722.ctxC
      C549NLI1722.sStepC C549NLI1722.preC C549NLI1722.hstepC
      C549NLI1722.c549Check
      (hpre610_of_preC C549NLI1722.piLit C549NLI1722.preC fun _ => rfl)
      C549NLI1722.piSJet rfl (fun _ _ => rfl) ⟨(584443853231 : Int), 7999999999⟩ ⟨(18263870413469 : Int), 249999999999⟩ ⟨(14753832539899 : Int), 249999999999⟩ ⟨(84802108496861 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1722.leaf_pos x hmem

/-- Leaf `1723` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1723.ctxC.D := hx
  have hsrc : (pnodes ⟨(18955355086989 : Int), 249999999999⟩ ⟨(75821420347957 : Int), 999999999999⟩ ⟨(3084159507941 : Int), 49999999999⟩ ⟨(17541903681179 : Int), 199999999999⟩).map PNode6.src = C549NLI1723.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1723.c549Cert C549NLI1723.ctxC
      C549NLI1723.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1723.c549Cert C549NLI1723.ctxC
      C549NLI1723.sStepC C549NLI1723.preC C549NLI1723.hstepC
      C549NLI1723.c549Check
      (hpre610_of_preC C549NLI1723.piLit C549NLI1723.preC fun _ => rfl)
      C549NLI1723.piSJet rfl (fun _ _ => rfl) ⟨(18955355086989 : Int), 249999999999⟩ ⟨(75821420347957 : Int), 999999999999⟩ ⟨(3084159507941 : Int), 49999999999⟩ ⟨(17541903681179 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1723.leaf_pos x hmem

/-- Leaf `1724` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1724.ctxC.D := hx
  have hsrc : (pnodes ⟨(18519790081243 : Int), 249999999999⟩ ⟨(74079160324973 : Int), 999999999999⟩ ⟨(59619718268133 : Int), 999999999999⟩ ⟨(43072419198759 : Int), 499999999999⟩).map PNode6.src = C549NLI1724.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1724.c549Cert C549NLI1724.ctxC
      C549NLI1724.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1724.c549Cert C549NLI1724.ctxC
      C549NLI1724.sStepC C549NLI1724.preC C549NLI1724.hstepC
      C549NLI1724.c549Check
      (hpre610_of_preC C549NLI1724.piLit C549NLI1724.preC fun _ => rfl)
      C549NLI1724.piSJet rfl (fun _ _ => rfl) ⟨(18519790081243 : Int), 249999999999⟩ ⟨(74079160324973 : Int), 999999999999⟩ ⟨(59619718268133 : Int), 999999999999⟩ ⟨(43072419198759 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1724.leaf_pos x hmem

/-- Leaf `1725` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1725.ctxC.D := hx
  have hsrc : (pnodes ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(31337423991301 : Int), 499999999999⟩ ⟨(22314244303053 : Int), 249999999999⟩).map PNode6.src = C549NLI1725.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1725.c549Cert C549NLI1725.ctxC
      C549NLI1725.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1725.c549Cert C549NLI1725.ctxC
      C549NLI1725.sStepC C549NLI1725.preC C549NLI1725.hstepC
      C549NLI1725.c549Check
      (hpre610_of_preC C549NLI1725.piLit C549NLI1725.preC fun _ => rfl)
      C549NLI1725.piSJet rfl (fun _ _ => rfl) ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(31337423991301 : Int), 499999999999⟩ ⟨(22314244303053 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1725.leaf_pos x hmem

/-- Leaf `1726` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1726.ctxC.D := hx
  have hsrc : (pnodes ⟨(71847451421091 : Int), 999999999999⟩ ⟨(17961862855273 : Int), 249999999999⟩ ⟨(57690828091103 : Int), 999999999999⟩ ⟨(83641382733519 : Int), 999999999999⟩).map PNode6.src = C549NLI1726.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1726.c549Cert C549NLI1726.ctxC
      C549NLI1726.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1726.c549Cert C549NLI1726.ctxC
      C549NLI1726.sStepC C549NLI1726.preC C549NLI1726.hstepC
      C549NLI1726.c549Check
      (hpre610_of_preC C549NLI1726.piLit C549NLI1726.preC fun _ => rfl)
      C549NLI1726.piSJet rfl (fun _ _ => rfl) ⟨(71847451421091 : Int), 999999999999⟩ ⟨(17961862855273 : Int), 249999999999⟩ ⟨(57690828091103 : Int), 999999999999⟩ ⟨(83641382733519 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1726.leaf_pos x hmem

/-- Leaf `1727` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1727.ctxC.D := hx
  have hsrc : (pnodes ⟨(74380993276671 : Int), 999999999999⟩ ⟨(290550754987 : Int), 3906249999⟩ ⟨(60082335379979 : Int), 999999999999⟩ ⟨(10792921071917 : Int), 124999999999⟩).map PNode6.src = C549NLI1727.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1727.c549Cert C549NLI1727.ctxC
      C549NLI1727.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1727.c549Cert C549NLI1727.ctxC
      C549NLI1727.sStepC C549NLI1727.preC C549NLI1727.hstepC
      C549NLI1727.c549Check
      (hpre610_of_preC C549NLI1727.piLit C549NLI1727.preC fun _ => rfl)
      C549NLI1727.piSJet rfl (fun _ _ => rfl) ⟨(74380993276671 : Int), 999999999999⟩ ⟨(290550754987 : Int), 3906249999⟩ ⟨(60082335379979 : Int), 999999999999⟩ ⟨(10792921071917 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1727.leaf_pos x hmem

/-- Leaf `1728` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1728.ctxC.D := hx
  have hsrc : (pnodes ⟨(72933752602567 : Int), 999999999999⟩ ⟨(9116719075321 : Int), 124999999999⟩ ⟨(58406281579217 : Int), 999999999999⟩ ⟨(42506972397109 : Int), 499999999999⟩).map PNode6.src = C549NLI1728.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1728.c549Cert C549NLI1728.ctxC
      C549NLI1728.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1728.c549Cert C549NLI1728.ctxC
      C549NLI1728.sStepC C549NLI1728.preC C549NLI1728.hstepC
      C549NLI1728.c549Check
      (hpre610_of_preC C549NLI1728.piLit C549NLI1728.preC fun _ => rfl)
      C549NLI1728.piSJet rfl (fun _ _ => rfl) ⟨(72933752602567 : Int), 999999999999⟩ ⟨(9116719075321 : Int), 124999999999⟩ ⟨(58406281579217 : Int), 999999999999⟩ ⟨(42506972397109 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1728.leaf_pos x hmem

/-- Leaf `1729` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1729.ctxC.D := hx
  have hsrc : (pnodes ⟨(18944346643991 : Int), 249999999999⟩ ⟨(15155477315193 : Int), 199999999999⟩ ⟨(1530508502897 : Int), 24999999999⟩ ⟨(21989336319939 : Int), 249999999999⟩).map PNode6.src = C549NLI1729.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1729.c549Cert C549NLI1729.ctxC
      C549NLI1729.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1729.c549Cert C549NLI1729.ctxC
      C549NLI1729.sStepC C549NLI1729.preC C549NLI1729.hstepC
      C549NLI1729.c549Check
      (hpre610_of_preC C549NLI1729.piLit C549NLI1729.preC fun _ => rfl)
      C549NLI1729.piSJet rfl (fun _ _ => rfl) ⟨(18944346643991 : Int), 249999999999⟩ ⟨(15155477315193 : Int), 199999999999⟩ ⟨(1530508502897 : Int), 24999999999⟩ ⟨(21989336319939 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1729.leaf_pos x hmem

/-- Leaf `1730` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1730.ctxC.D := hx
  have hsrc : (pnodes ⟨(37406445249693 : Int), 499999999999⟩ ⟨(74812890499387 : Int), 999999999999⟩ ⟨(30309777444457 : Int), 499999999999⟩ ⟨(21678339902447 : Int), 249999999999⟩).map PNode6.src = C549NLI1730.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1730.c549Cert C549NLI1730.ctxC
      C549NLI1730.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1730.c549Cert C549NLI1730.ctxC
      C549NLI1730.sStepC C549NLI1730.preC C549NLI1730.hstepC
      C549NLI1730.c549Check
      (hpre610_of_preC C549NLI1730.piLit C549NLI1730.preC fun _ => rfl)
      C549NLI1730.piSJet rfl (fun _ _ => rfl) ⟨(37406445249693 : Int), 499999999999⟩ ⟨(74812890499387 : Int), 999999999999⟩ ⟨(30309777444457 : Int), 499999999999⟩ ⟨(21678339902447 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1730.leaf_pos x hmem

/-- Leaf `1731` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1731.ctxC.D := hx
  have hsrc : (pnodes ⟨(77501831178607 : Int), 999999999999⟩ ⟨(4843864448663 : Int), 62499999999⟩ ⟨(63154256703169 : Int), 999999999999⟩ ⟨(44790086884111 : Int), 499999999999⟩).map PNode6.src = C549NLI1731.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1731.c549Cert C549NLI1731.ctxC
      C549NLI1731.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1731.c549Cert C549NLI1731.ctxC
      C549NLI1731.sStepC C549NLI1731.preC C549NLI1731.hstepC
      C549NLI1731.c549Check
      (hpre610_of_preC C549NLI1731.piLit C549NLI1731.preC fun _ => rfl)
      C549NLI1731.piSJet rfl (fun _ _ => rfl) ⟨(77501831178607 : Int), 999999999999⟩ ⟨(4843864448663 : Int), 62499999999⟩ ⟨(63154256703169 : Int), 999999999999⟩ ⟨(44790086884111 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1731.leaf_pos x hmem

/-- Leaf `1732` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1732.ctxC.D := hx
  have hsrc : (pnodes ⟨(76055620521791 : Int), 999999999999⟩ ⟨(1188369070653 : Int), 15624999999⟩ ⟨(61519241266513 : Int), 999999999999⟩ ⟨(22057166890693 : Int), 249999999999⟩).map PNode6.src = C549NLI1732.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1732.c549Cert C549NLI1732.ctxC
      C549NLI1732.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1732.c549Cert C549NLI1732.ctxC
      C549NLI1732.sStepC C549NLI1732.preC C549NLI1732.hstepC
      C549NLI1732.c549Check
      (hpre610_of_preC C549NLI1732.piLit C549NLI1732.preC fun _ => rfl)
      C549NLI1732.piSJet rfl (fun _ _ => rfl) ⟨(76055620521791 : Int), 999999999999⟩ ⟨(1188369070653 : Int), 15624999999⟩ ⟨(61519241266513 : Int), 999999999999⟩ ⟨(22057166890693 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1732.leaf_pos x hmem

/-- Leaf `1733` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1733.ctxC.D := hx
  have hsrc : (pnodes ⟨(3161373581617 : Int), 39999999999⟩ ⟨(39517169770213 : Int), 499999999999⟩ ⟨(64455181974439 : Int), 999999999999⟩ ⟨(91314747822159 : Int), 999999999999⟩).map PNode6.src = C549NLI1733.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1733.c549Cert C549NLI1733.ctxC
      C549NLI1733.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1733.c549Cert C549NLI1733.ctxC
      C549NLI1733.sStepC C549NLI1733.preC C549NLI1733.hstepC
      C549NLI1733.c549Check
      (hpre610_of_preC C549NLI1733.piLit C549NLI1733.preC fun _ => rfl)
      C549NLI1733.piSJet rfl (fun _ _ => rfl) ⟨(3161373581617 : Int), 39999999999⟩ ⟨(39517169770213 : Int), 499999999999⟩ ⟨(64455181974439 : Int), 999999999999⟩ ⟨(91314747822159 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1733.leaf_pos x hmem

/-- Leaf `1734` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1734.ctxC.D := hx
  have hsrc : (pnodes ⟨(14605467465761 : Int), 199999999999⟩ ⟨(36513668664403 : Int), 499999999999⟩ ⟨(15264451282099 : Int), 249999999999⟩ ⟨(8329422805677 : Int), 99999999999⟩).map PNode6.src = C549NLI1734.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1734.c549Cert C549NLI1734.ctxC
      C549NLI1734.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1734.c549Cert C549NLI1734.ctxC
      C549NLI1734.sStepC C549NLI1734.preC C549NLI1734.hstepC
      C549NLI1734.c549Check
      (hpre610_of_preC C549NLI1734.piLit C549NLI1734.preC fun _ => rfl)
      C549NLI1734.piSJet rfl (fun _ _ => rfl) ⟨(14605467465761 : Int), 199999999999⟩ ⟨(36513668664403 : Int), 499999999999⟩ ⟨(15264451282099 : Int), 249999999999⟩ ⟨(8329422805677 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1734.leaf_pos x hmem

/-- Leaf `1735` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1735.ctxC.D := hx
  have hsrc : (pnodes ⟨(19057389954607 : Int), 249999999999⟩ ⟨(76229559818429 : Int), 999999999999⟩ ⟨(64284500919519 : Int), 999999999999⟩ ⟨(43270643979929 : Int), 499999999999⟩).map PNode6.src = C549NLI1735.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1735.c549Cert C549NLI1735.ctxC
      C549NLI1735.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1735.c549Cert C549NLI1735.ctxC
      C549NLI1735.sStepC C549NLI1735.preC C549NLI1735.hstepC
      C549NLI1735.c549Check
      (hpre610_of_preC C549NLI1735.piLit C549NLI1735.preC fun _ => rfl)
      C549NLI1735.piSJet rfl (fun _ _ => rfl) ⟨(19057389954607 : Int), 249999999999⟩ ⟨(76229559818429 : Int), 999999999999⟩ ⟨(64284500919519 : Int), 999999999999⟩ ⟨(43270643979929 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1735.leaf_pos x hmem

/-- Leaf `1736` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1736.ctxC.D := hx
  have hsrc : (pnodes ⟨(77808600090773 : Int), 999999999999⟩ ⟨(38904300045387 : Int), 499999999999⟩ ⟨(31485321632853 : Int), 499999999999⟩ ⟨(18047775023947 : Int), 199999999999⟩).map PNode6.src = C549NLI1736.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1736.c549Cert C549NLI1736.ctxC
      C549NLI1736.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1736.c549Cert C549NLI1736.ctxC
      C549NLI1736.sStepC C549NLI1736.preC C549NLI1736.hstepC
      C549NLI1736.c549Check
      (hpre610_of_preC C549NLI1736.piLit C549NLI1736.preC fun _ => rfl)
      C549NLI1736.piSJet rfl (fun _ _ => rfl) ⟨(77808600090773 : Int), 999999999999⟩ ⟨(38904300045387 : Int), 499999999999⟩ ⟨(31485321632853 : Int), 499999999999⟩ ⟨(18047775023947 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1736.leaf_pos x hmem

/-- Leaf `1737` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1737.ctxC.D := hx
  have hsrc : (pnodes ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩).map PNode6.src = C549NLI1737.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1737.c549Cert C549NLI1737.ctxC
      C549NLI1737.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1737.c549Cert C549NLI1737.ctxC
      C549NLI1737.sStepC C549NLI1737.preC C549NLI1737.hstepC
      C549NLI1737.c549Check
      (hpre610_of_preC C549NLI1737.piLit C549NLI1737.preC fun _ => rfl)
      C549NLI1737.piSJet rfl (fun _ _ => rfl) ⟨(18369854571721 : Int), 249999999999⟩ ⟨(14695883657377 : Int), 199999999999⟩ ⟨(7648767188757 : Int), 124999999999⟩ ⟨(83989385609483 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1737.leaf_pos x hmem

/-- Leaf `1738` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1738.ctxC.D := hx
  have hsrc : (pnodes ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩).map PNode6.src = C549NLI1738.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1738.c549Cert C549NLI1738.ctxC
      C549NLI1738.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1738.c549Cert C549NLI1738.ctxC
      C549NLI1738.sStepC C549NLI1738.preC C549NLI1738.hstepC
      C549NLI1738.c549Check
      (hpre610_of_preC C549NLI1738.piLit C549NLI1738.preC fun _ => rfl)
      C549NLI1738.piSJet rfl (fun _ _ => rfl) ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1738.leaf_pos x hmem

/-- Leaf `1739` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1739.ctxC.D := hx
  have hsrc : (pnodes ⟨(78764056986527 : Int), 999999999999⟩ ⟨(2461376780829 : Int), 31249999999⟩ ⟨(6350834853517 : Int), 99999999999⟩ ⟨(91510890129477 : Int), 999999999999⟩).map PNode6.src = C549NLI1739.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1739.c549Cert C549NLI1739.ctxC
      C549NLI1739.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1739.c549Cert C549NLI1739.ctxC
      C549NLI1739.sStepC C549NLI1739.preC C549NLI1739.hstepC
      C549NLI1739.c549Check
      (hpre610_of_preC C549NLI1739.piLit C549NLI1739.preC fun _ => rfl)
      C549NLI1739.piSJet rfl (fun _ _ => rfl) ⟨(78764056986527 : Int), 999999999999⟩ ⟨(2461376780829 : Int), 31249999999⟩ ⟨(6350834853517 : Int), 99999999999⟩ ⟨(91510890129477 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1739.leaf_pos x hmem

/-- Leaf `1740` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1740.ctxC.D := hx
  have hsrc : (pnodes ⟨(3119550901861 : Int), 39999999999⟩ ⟨(38994386273263 : Int), 499999999999⟩ ⟨(15789227487279 : Int), 249999999999⟩ ⟨(90419588653713 : Int), 999999999999⟩).map PNode6.src = C549NLI1740.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1740.c549Cert C549NLI1740.ctxC
      C549NLI1740.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1740.c549Cert C549NLI1740.ctxC
      C549NLI1740.sStepC C549NLI1740.preC C549NLI1740.hstepC
      C549NLI1740.c549Check
      (hpre610_of_preC C549NLI1740.piLit C549NLI1740.preC fun _ => rfl)
      C549NLI1740.piSJet rfl (fun _ _ => rfl) ⟨(3119550901861 : Int), 39999999999⟩ ⟨(38994386273263 : Int), 499999999999⟩ ⟨(15789227487279 : Int), 249999999999⟩ ⟨(90419588653713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1740.leaf_pos x hmem

/-- Leaf `1741` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1741.ctxC.D := hx
  have hsrc : (pnodes ⟨(81172272532959 : Int), 999999999999⟩ ⟨(507326703331 : Int), 6249999999⟩ ⟨(16583360954367 : Int), 249999999999⟩ ⟨(5855602915039 : Int), 62499999999⟩).map PNode6.src = C549NLI1741.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1741.c549Cert C549NLI1741.ctxC
      C549NLI1741.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1741.c549Cert C549NLI1741.ctxC
      C549NLI1741.sStepC C549NLI1741.preC C549NLI1741.hstepC
      C549NLI1741.c549Check
      (hpre610_of_preC C549NLI1741.piLit C549NLI1741.preC fun _ => rfl)
      C549NLI1741.piSJet rfl (fun _ _ => rfl) ⟨(81172272532959 : Int), 999999999999⟩ ⟨(507326703331 : Int), 6249999999⟩ ⟨(16583360954367 : Int), 249999999999⟩ ⟨(5855602915039 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1741.leaf_pos x hmem

/-- Leaf `1742` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1742.ctxC.D := hx
  have hsrc : (pnodes ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩).map PNode6.src = C549NLI1742.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1742.c549Cert C549NLI1742.ctxC
      C549NLI1742.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1742.c549Cert C549NLI1742.ctxC
      C549NLI1742.sStepC C549NLI1742.preC C549NLI1742.hstepC
      C549NLI1742.c549Check
      (hpre610_of_preC C549NLI1742.piLit C549NLI1742.preC fun _ => rfl)
      C549NLI1742.piSJet rfl (fun _ _ => rfl) ⟨(7699247099663 : Int), 99999999999⟩ ⟨(76992470996631 : Int), 999999999999⟩ ⟨(32382635771747 : Int), 499999999999⟩ ⟨(87527942865303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1742.leaf_pos x hmem

/-- Leaf `1743` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1743.ctxC.D := hx
  have hsrc : (pnodes ⟨(644283018391 : Int), 7999999999⟩ ⟨(20133844324719 : Int), 249999999999⟩ ⟨(2734486389527 : Int), 39999999999⟩ ⟨(91096153098123 : Int), 999999999999⟩).map PNode6.src = C549NLI1743.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1743.c549Cert C549NLI1743.ctxC
      C549NLI1743.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1743.c549Cert C549NLI1743.ctxC
      C549NLI1743.sStepC C549NLI1743.preC C549NLI1743.hstepC
      C549NLI1743.c549Check
      (hpre610_of_preC C549NLI1743.piLit C549NLI1743.preC fun _ => rfl)
      C549NLI1743.piSJet rfl (fun _ _ => rfl) ⟨(644283018391 : Int), 7999999999⟩ ⟨(20133844324719 : Int), 249999999999⟩ ⟨(2734486389527 : Int), 39999999999⟩ ⟨(91096153098123 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1743.leaf_pos x hmem

/-- Leaf `1744` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1744.ctxC.D := hx
  have hsrc : (pnodes ⟨(10293979928093 : Int), 124999999999⟩ ⟨(16470367884949 : Int), 199999999999⟩ ⟨(33552200938323 : Int), 499999999999⟩ ⟨(47593723751287 : Int), 499999999999⟩).map PNode6.src = C549NLI1744.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1744.c549Cert C549NLI1744.ctxC
      C549NLI1744.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1744.c549Cert C549NLI1744.ctxC
      C549NLI1744.sStepC C549NLI1744.preC C549NLI1744.hstepC
      C549NLI1744.c549Check
      (hpre610_of_preC C549NLI1744.piLit C549NLI1744.preC fun _ => rfl)
      C549NLI1744.piSJet rfl (fun _ _ => rfl) ⟨(10293979928093 : Int), 124999999999⟩ ⟨(16470367884949 : Int), 199999999999⟩ ⟨(33552200938323 : Int), 499999999999⟩ ⟨(47593723751287 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1744.leaf_pos x hmem

/-- Leaf `1745` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1745.ctxC.D := hx
  have hsrc : (pnodes ⟨(3835191975127 : Int), 49999999999⟩ ⟨(76703839502541 : Int), 999999999999⟩ ⟨(61805880234101 : Int), 999999999999⟩ ⟨(17829179630427 : Int), 199999999999⟩).map PNode6.src = C549NLI1745.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1745.c549Cert C549NLI1745.ctxC
      C549NLI1745.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1745.c549Cert C549NLI1745.ctxC
      C549NLI1745.sStepC C549NLI1745.preC C549NLI1745.hstepC
      C549NLI1745.c549Check
      (hpre610_of_preC C549NLI1745.piLit C549NLI1745.preC fun _ => rfl)
      C549NLI1745.piSJet rfl (fun _ _ => rfl) ⟨(3835191975127 : Int), 49999999999⟩ ⟨(76703839502541 : Int), 999999999999⟩ ⟨(61805880234101 : Int), 999999999999⟩ ⟨(17829179630427 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1745.leaf_pos x hmem

/-- Leaf `1746` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1746.ctxC.D := hx
  have hsrc : (pnodes ⟨(79713560061819 : Int), 999999999999⟩ ⟨(3985678003091 : Int), 49999999999⟩ ⟨(64767157838493 : Int), 999999999999⟩ ⟨(23067453507299 : Int), 249999999999⟩).map PNode6.src = C549NLI1746.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1746.c549Cert C549NLI1746.ctxC
      C549NLI1746.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1746.c549Cert C549NLI1746.ctxC
      C549NLI1746.sStepC C549NLI1746.preC C549NLI1746.hstepC
      C549NLI1746.c549Check
      (hpre610_of_preC C549NLI1746.piLit C549NLI1746.preC fun _ => rfl)
      C549NLI1746.piSJet rfl (fun _ _ => rfl) ⟨(79713560061819 : Int), 999999999999⟩ ⟨(3985678003091 : Int), 49999999999⟩ ⟨(64767157838493 : Int), 999999999999⟩ ⟨(23067453507299 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1746.leaf_pos x hmem

/-- Leaf `1747` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1747.ctxC.D := hx
  have hsrc : (pnodes ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩).map PNode6.src = C549NLI1747.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1747.c549Cert C549NLI1747.ctxC
      C549NLI1747.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1747.c549Cert C549NLI1747.ctxC
      C549NLI1747.sStepC C549NLI1747.preC C549NLI1747.hstepC
      C549NLI1747.c549Check
      (hpre610_of_preC C549NLI1747.piLit C549NLI1747.preC fun _ => rfl)
      C549NLI1747.piSJet rfl (fun _ _ => rfl) ⟨(75774878350039 : Int), 999999999999⟩ ⟨(1894371958751 : Int), 24999999999⟩ ⟨(31754891726239 : Int), 499999999999⟩ ⟨(17262875523789 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1747.leaf_pos x hmem

/-- Leaf `1748` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1748.ctxC.D := hx
  have hsrc : (pnodes ⟨(39659863290379 : Int), 499999999999⟩ ⟨(79319726580759 : Int), 999999999999⟩ ⟨(67090454057561 : Int), 999999999999⟩ ⟨(5618784421489 : Int), 62499999999⟩).map PNode6.src = C549NLI1748.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1748.c549Cert C549NLI1748.ctxC
      C549NLI1748.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1748.c549Cert C549NLI1748.ctxC
      C549NLI1748.sStepC C549NLI1748.preC C549NLI1748.hstepC
      C549NLI1748.c549Check
      (hpre610_of_preC C549NLI1748.piLit C549NLI1748.preC fun _ => rfl)
      C549NLI1748.piSJet rfl (fun _ _ => rfl) ⟨(39659863290379 : Int), 499999999999⟩ ⟨(79319726580759 : Int), 999999999999⟩ ⟨(67090454057561 : Int), 999999999999⟩ ⟨(5618784421489 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1748.leaf_pos x hmem

/-- Leaf `1749` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1749.ctxC.D := hx
  have hsrc : (pnodes ⟨(40495145047231 : Int), 499999999999⟩ ⟨(80990290094463 : Int), 999999999999⟩ ⟨(8210838328639 : Int), 124999999999⟩ ⟨(93830223016847 : Int), 999999999999⟩).map PNode6.src = C549NLI1749.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1749.c549Cert C549NLI1749.ctxC
      C549NLI1749.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1749.c549Cert C549NLI1749.ctxC
      C549NLI1749.sStepC C549NLI1749.preC C549NLI1749.hstepC
      C549NLI1749.c549Check
      (hpre610_of_preC C549NLI1749.piLit C549NLI1749.preC fun _ => rfl)
      C549NLI1749.piSJet rfl (fun _ _ => rfl) ⟨(40495145047231 : Int), 499999999999⟩ ⟨(80990290094463 : Int), 999999999999⟩ ⟨(8210838328639 : Int), 124999999999⟩ ⟨(93830223016847 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1749.leaf_pos x hmem

/-- Leaf `1750` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1750.ctxC.D := hx
  have hsrc : (pnodes ⟨(8008322828881 : Int), 99999999999⟩ ⟨(80083228288811 : Int), 999999999999⟩ ⟨(32596449168147 : Int), 499999999999⟩ ⟨(92609572468667 : Int), 999999999999⟩).map PNode6.src = C549NLI1750.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1750.c549Cert C549NLI1750.ctxC
      C549NLI1750.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1750.c549Cert C549NLI1750.ctxC
      C549NLI1750.sStepC C549NLI1750.preC C549NLI1750.hstepC
      C549NLI1750.c549Check
      (hpre610_of_preC C549NLI1750.piLit C549NLI1750.preC fun _ => rfl)
      C549NLI1750.piSJet rfl (fun _ _ => rfl) ⟨(8008322828881 : Int), 99999999999⟩ ⟨(80083228288811 : Int), 999999999999⟩ ⟨(32596449168147 : Int), 499999999999⟩ ⟨(92609572468667 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1750.leaf_pos x hmem

/-- Leaf `1751` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1751.ctxC.D := hx
  have hsrc : (pnodes ⟨(4160069169703 : Int), 49999999999⟩ ⟨(83201383394061 : Int), 999999999999⟩ ⟨(1705649377447 : Int), 24999999999⟩ ⟨(95865305086431 : Int), 999999999999⟩).map PNode6.src = C549NLI1751.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1751.c549Cert C549NLI1751.ctxC
      C549NLI1751.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1751.c549Cert C549NLI1751.ctxC
      C549NLI1751.sStepC C549NLI1751.preC C549NLI1751.hstepC
      C549NLI1751.c549Check
      (hpre610_of_preC C549NLI1751.piLit C549NLI1751.preC fun _ => rfl)
      C549NLI1751.piSJet rfl (fun _ _ => rfl) ⟨(4160069169703 : Int), 49999999999⟩ ⟨(83201383394061 : Int), 999999999999⟩ ⟨(1705649377447 : Int), 24999999999⟩ ⟨(95865305086431 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1751.leaf_pos x hmem

/-- Leaf `1752` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1752.ctxC.D := hx
  have hsrc : (pnodes ⟨(81202975796761 : Int), 999999999999⟩ ⟨(40601487898381 : Int), 499999999999⟩ ⟨(4116810273441 : Int), 62499999999⟩ ⟨(94069793710077 : Int), 999999999999⟩).map PNode6.src = C549NLI1752.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1752.c549Cert C549NLI1752.ctxC
      C549NLI1752.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1752.c549Cert C549NLI1752.ctxC
      C549NLI1752.sStepC C549NLI1752.preC C549NLI1752.hstepC
      C549NLI1752.c549Check
      (hpre610_of_preC C549NLI1752.piLit C549NLI1752.preC fun _ => rfl)
      C549NLI1752.piSJet rfl (fun _ _ => rfl) ⟨(81202975796761 : Int), 999999999999⟩ ⟨(40601487898381 : Int), 499999999999⟩ ⟨(4116810273441 : Int), 62499999999⟩ ⟨(94069793710077 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1752.leaf_pos x hmem

/-- Leaf `1753` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1753.ctxC.D := hx
  have hsrc : (pnodes ⟨(1693046923481 : Int), 19999999999⟩ ⟨(84652346174051 : Int), 999999999999⟩ ⟨(110955313819 : Int), 1599999999⟩ ⟨(97585978246261 : Int), 999999999999⟩).map PNode6.src = C549NLI1753.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1753.c549Cert C549NLI1753.ctxC
      C549NLI1753.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1753.c549Cert C549NLI1753.ctxC
      C549NLI1753.sStepC C549NLI1753.preC C549NLI1753.hstepC
      C549NLI1753.c549Check
      (hpre610_of_preC C549NLI1753.piLit C549NLI1753.preC fun _ => rfl)
      C549NLI1753.piSJet rfl (fun _ _ => rfl) ⟨(1693046923481 : Int), 19999999999⟩ ⟨(84652346174051 : Int), 999999999999⟩ ⟨(110955313819 : Int), 1599999999⟩ ⟨(97585978246261 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1753.leaf_pos x hmem

/-- Leaf `1754` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1754.ctxC.D := hx
  have hsrc : (pnodes ⟨(37405016619621 : Int), 499999999999⟩ ⟨(74810033239243 : Int), 999999999999⟩ ⟨(61472155623101 : Int), 999999999999⟩ ⟨(86106075450937 : Int), 999999999999⟩).map PNode6.src = C549NLI1754.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1754.c549Cert C549NLI1754.ctxC
      C549NLI1754.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1754.c549Cert C549NLI1754.ctxC
      C549NLI1754.sStepC C549NLI1754.preC C549NLI1754.hstepC
      C549NLI1754.c549Check
      (hpre610_of_preC C549NLI1754.piLit C549NLI1754.preC fun _ => rfl)
      C549NLI1754.piSJet rfl (fun _ _ => rfl) ⟨(37405016619621 : Int), 499999999999⟩ ⟨(74810033239243 : Int), 999999999999⟩ ⟨(61472155623101 : Int), 999999999999⟩ ⟨(86106075450937 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1754.leaf_pos x hmem

/-- Leaf `1755` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1755.ctxC.D := hx
  have hsrc : (pnodes ⟨(15541606470701 : Int), 199999999999⟩ ⟨(38854016176753 : Int), 499999999999⟩ ⟨(32135405741649 : Int), 499999999999⟩ ⟨(44571121187899 : Int), 499999999999⟩).map PNode6.src = C549NLI1755.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1755.c549Cert C549NLI1755.ctxC
      C549NLI1755.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1755.c549Cert C549NLI1755.ctxC
      C549NLI1755.sStepC C549NLI1755.preC C549NLI1755.hstepC
      C549NLI1755.c549Check
      (hpre610_of_preC C549NLI1755.piLit C549NLI1755.preC fun _ => rfl)
      C549NLI1755.piSJet rfl (fun _ _ => rfl) ⟨(15541606470701 : Int), 199999999999⟩ ⟨(38854016176753 : Int), 499999999999⟩ ⟨(32135405741649 : Int), 499999999999⟩ ⟨(44571121187899 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1755.leaf_pos x hmem

/-- Leaf `1756` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1756.ctxC.D := hx
  have hsrc : (pnodes ⟨(76125722098557 : Int), 999999999999⟩ ⟨(38062861049279 : Int), 499999999999⟩ ⟨(12491370062729 : Int), 199999999999⟩ ⟨(21922295983417 : Int), 249999999999⟩).map PNode6.src = C549NLI1756.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1756.c549Cert C549NLI1756.ctxC
      C549NLI1756.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1756.c549Cert C549NLI1756.ctxC
      C549NLI1756.sStepC C549NLI1756.preC C549NLI1756.hstepC
      C549NLI1756.c549Check
      (hpre610_of_preC C549NLI1756.piLit C549NLI1756.preC fun _ => rfl)
      C549NLI1756.piSJet rfl (fun _ _ => rfl) ⟨(76125722098557 : Int), 999999999999⟩ ⟨(38062861049279 : Int), 499999999999⟩ ⟨(12491370062729 : Int), 199999999999⟩ ⟨(21922295983417 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1756.leaf_pos x hmem

/-- Leaf `1757` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1757.ctxC.D := hx
  have hsrc : (pnodes ⟨(79222548242717 : Int), 999999999999⟩ ⟨(39611274121359 : Int), 499999999999⟩ ⟨(65531741970153 : Int), 999999999999⟩ ⟨(5679601347179 : Int), 62499999999⟩).map PNode6.src = C549NLI1757.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1757.c549Cert C549NLI1757.ctxC
      C549NLI1757.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1757.c549Cert C549NLI1757.ctxC
      C549NLI1757.sStepC C549NLI1757.preC C549NLI1757.hstepC
      C549NLI1757.c549Check
      (hpre610_of_preC C549NLI1757.piLit C549NLI1757.preC fun _ => rfl)
      C549NLI1757.piSJet rfl (fun _ _ => rfl) ⟨(79222548242717 : Int), 999999999999⟩ ⟨(39611274121359 : Int), 499999999999⟩ ⟨(65531741970153 : Int), 999999999999⟩ ⟨(5679601347179 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1757.leaf_pos x hmem

/-- Leaf `1758` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1758.ctxC.D := hx
  have hsrc : (pnodes ⟨(39612250077031 : Int), 499999999999⟩ ⟨(79224500154063 : Int), 999999999999⟩ ⟨(12566162568051 : Int), 199999999999⟩ ⟨(1449451994973 : Int), 15624999999⟩).map PNode6.src = C549NLI1758.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1758.c549Cert C549NLI1758.ctxC
      C549NLI1758.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1758.c549Cert C549NLI1758.ctxC
      C549NLI1758.sStepC C549NLI1758.preC C549NLI1758.hstepC
      C549NLI1758.c549Check
      (hpre610_of_preC C549NLI1758.piLit C549NLI1758.preC fun _ => rfl)
      C549NLI1758.piSJet rfl (fun _ _ => rfl) ⟨(39612250077031 : Int), 499999999999⟩ ⟨(79224500154063 : Int), 999999999999⟩ ⟨(12566162568051 : Int), 199999999999⟩ ⟨(1449451994973 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1758.leaf_pos x hmem

/-- Leaf `1759` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1759.ctxC.D := hx
  have hsrc : (pnodes ⟨(8085900216411 : Int), 99999999999⟩ ⟨(80859002164111 : Int), 999999999999⟩ ⟨(64120996974919 : Int), 999999999999⟩ ⟨(47341457014159 : Int), 499999999999⟩).map PNode6.src = C549NLI1759.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1759.c549Cert C549NLI1759.ctxC
      C549NLI1759.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1759.c549Cert C549NLI1759.ctxC
      C549NLI1759.sStepC C549NLI1759.preC C549NLI1759.hstepC
      C549NLI1759.c549Check
      (hpre610_of_preC C549NLI1759.piLit C549NLI1759.preC fun _ => rfl)
      C549NLI1759.piSJet rfl (fun _ _ => rfl) ⟨(8085900216411 : Int), 99999999999⟩ ⟨(80859002164111 : Int), 999999999999⟩ ⟨(64120996974919 : Int), 999999999999⟩ ⟨(47341457014159 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1759.leaf_pos x hmem

/-- Leaf `1760` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1760.ctxC.D := hx
  have hsrc : (pnodes ⟨(15634944745059 : Int), 199999999999⟩ ⟨(4885920232831 : Int), 62499999999⟩ ⟨(61717960431993 : Int), 999999999999⟩ ⟨(91724959630231 : Int), 999999999999⟩).map PNode6.src = C549NLI1760.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1760.c549Cert C549NLI1760.ctxC
      C549NLI1760.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1760.c549Cert C549NLI1760.ctxC
      C549NLI1760.sStepC C549NLI1760.preC C549NLI1760.hstepC
      C549NLI1760.c549Check
      (hpre610_of_preC C549NLI1760.piLit C549NLI1760.preC fun _ => rfl)
      C549NLI1760.piSJet rfl (fun _ _ => rfl) ⟨(15634944745059 : Int), 199999999999⟩ ⟨(4885920232831 : Int), 62499999999⟩ ⟨(61717960431993 : Int), 999999999999⟩ ⟨(91724959630231 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1760.leaf_pos x hmem

/-- Leaf `1761` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1761.ctxC.D := hx
  have hsrc : (pnodes ⟨(19553828834061 : Int), 249999999999⟩ ⟨(15643063067249 : Int), 199999999999⟩ ⟨(32229529571401 : Int), 499999999999⟩ ⟨(17978098676691 : Int), 199999999999⟩).map PNode6.src = C549NLI1761.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1761.c549Cert C549NLI1761.ctxC
      C549NLI1761.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1761.c549Cert C549NLI1761.ctxC
      C549NLI1761.sStepC C549NLI1761.preC C549NLI1761.hstepC
      C549NLI1761.c549Check
      (hpre610_of_preC C549NLI1761.piLit C549NLI1761.preC fun _ => rfl)
      C549NLI1761.piSJet rfl (fun _ _ => rfl) ⟨(19553828834061 : Int), 249999999999⟩ ⟨(15643063067249 : Int), 199999999999⟩ ⟨(32229529571401 : Int), 499999999999⟩ ⟨(17978098676691 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1761.leaf_pos x hmem

/-- Leaf `1762` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1762.ctxC.D := hx
  have hsrc : (pnodes ⟨(81273486060363 : Int), 999999999999⟩ ⟨(20318371515091 : Int), 249999999999⟩ ⟨(16857900452711 : Int), 249999999999⟩ ⟨(46539601819397 : Int), 499999999999⟩).map PNode6.src = C549NLI1762.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1762.c549Cert C549NLI1762.ctxC
      C549NLI1762.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1762.c549Cert C549NLI1762.ctxC
      C549NLI1762.sStepC C549NLI1762.preC C549NLI1762.hstepC
      C549NLI1762.c549Check
      (hpre610_of_preC C549NLI1762.piLit C549NLI1762.preC fun _ => rfl)
      C549NLI1762.piSJet rfl (fun _ _ => rfl) ⟨(81273486060363 : Int), 999999999999⟩ ⟨(20318371515091 : Int), 249999999999⟩ ⟨(16857900452711 : Int), 249999999999⟩ ⟨(46539601819397 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1762.leaf_pos x hmem

/-- Leaf `1763` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1763.ctxC.D := hx
  have hsrc : (pnodes ⟨(40610381308369 : Int), 499999999999⟩ ⟨(81220762616739 : Int), 999999999999⟩ ⟨(64676298494397 : Int), 999999999999⟩ ⟨(9492418539631 : Int), 99999999999⟩).map PNode6.src = C549NLI1763.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1763.c549Cert C549NLI1763.ctxC
      C549NLI1763.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1763.c549Cert C549NLI1763.ctxC
      C549NLI1763.sStepC C549NLI1763.preC C549NLI1763.hstepC
      C549NLI1763.c549Check
      (hpre610_of_preC C549NLI1763.piLit C549NLI1763.preC fun _ => rfl)
      C549NLI1763.piSJet rfl (fun _ _ => rfl) ⟨(40610381308369 : Int), 499999999999⟩ ⟨(81220762616739 : Int), 999999999999⟩ ⟨(64676298494397 : Int), 999999999999⟩ ⟨(9492418539631 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1763.leaf_pos x hmem

/-- Leaf `1764` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1764.ctxC.D := hx
  have hsrc : (pnodes ⟨(41525770469689 : Int), 499999999999⟩ ⟨(83051540939379 : Int), 999999999999⟩ ⟨(8269663314057 : Int), 124999999999⟩ ⟨(97048069016479 : Int), 999999999999⟩).map PNode6.src = C549NLI1764.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1764.c549Cert C549NLI1764.ctxC
      C549NLI1764.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1764.c549Cert C549NLI1764.ctxC
      C549NLI1764.sStepC C549NLI1764.preC C549NLI1764.hstepC
      C549NLI1764.c549Check
      (hpre610_of_preC C549NLI1764.piLit C549NLI1764.preC fun _ => rfl)
      C549NLI1764.piSJet rfl (fun _ _ => rfl) ⟨(41525770469689 : Int), 499999999999⟩ ⟨(83051540939379 : Int), 999999999999⟩ ⟨(8269663314057 : Int), 124999999999⟩ ⟨(97048069016479 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1764.leaf_pos x hmem

/-- Leaf `1765` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1765.ctxC.D := hx
  have hsrc : (pnodes ⟨(39978711595829 : Int), 499999999999⟩ ⟨(79957423191659 : Int), 999999999999⟩ ⟨(13183723367147 : Int), 199999999999⟩ ⟨(18375108164431 : Int), 199999999999⟩).map PNode6.src = C549NLI1765.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1765.c549Cert C549NLI1765.ctxC
      C549NLI1765.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1765.c549Cert C549NLI1765.ctxC
      C549NLI1765.sStepC C549NLI1765.preC C549NLI1765.hstepC
      C549NLI1765.c549Check
      (hpre610_of_preC C549NLI1765.piLit C549NLI1765.preC fun _ => rfl)
      C549NLI1765.piSJet rfl (fun _ _ => rfl) ⟨(39978711595829 : Int), 499999999999⟩ ⟨(79957423191659 : Int), 999999999999⟩ ⟨(13183723367147 : Int), 199999999999⟩ ⟨(18375108164431 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1765.leaf_pos x hmem

/-- Leaf `1766` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1766.ctxC.D := hx
  have hsrc : (pnodes ⟨(83296175125459 : Int), 999999999999⟩ ⟨(4164808756273 : Int), 49999999999⟩ ⟨(13842415227807 : Int), 199999999999⟩ ⟨(11915191260521 : Int), 124999999999⟩).map PNode6.src = C549NLI1766.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1766.c549Cert C549NLI1766.ctxC
      C549NLI1766.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1766.c549Cert C549NLI1766.ctxC
      C549NLI1766.sStepC C549NLI1766.preC C549NLI1766.hstepC
      C549NLI1766.c549Check
      (hpre610_of_preC C549NLI1766.piLit C549NLI1766.preC fun _ => rfl)
      C549NLI1766.piSJet rfl (fun _ _ => rfl) ⟨(83296175125459 : Int), 999999999999⟩ ⟨(4164808756273 : Int), 49999999999⟩ ⟨(13842415227807 : Int), 199999999999⟩ ⟨(11915191260521 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1766.leaf_pos x hmem

/-- Leaf `1767` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1767.ctxC.D := hx
  have hsrc : (pnodes ⟨(16230929920277 : Int), 199999999999⟩ ⟨(40577324800693 : Int), 499999999999⟩ ⟨(33347185143853 : Int), 499999999999⟩ ⟨(46701218602339 : Int), 499999999999⟩).map PNode6.src = C549NLI1767.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1767.c549Cert C549NLI1767.ctxC
      C549NLI1767.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1767.c549Cert C549NLI1767.ctxC
      C549NLI1767.sStepC C549NLI1767.preC C549NLI1767.hstepC
      C549NLI1767.c549Check
      (hpre610_of_preC C549NLI1767.piLit C549NLI1767.preC fun _ => rfl)
      C549NLI1767.piSJet rfl (fun _ _ => rfl) ⟨(16230929920277 : Int), 199999999999⟩ ⟨(40577324800693 : Int), 499999999999⟩ ⟨(33347185143853 : Int), 499999999999⟩ ⟨(46701218602339 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1767.leaf_pos x hmem

/-- Leaf `1768` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1768.ctxC.D := hx
  have hsrc : (pnodes ⟨(84731014061797 : Int), 999999999999⟩ ⟨(42365507030899 : Int), 499999999999⟩ ⟨(70298279438879 : Int), 999999999999⟩ ⟨(48520205574107 : Int), 499999999999⟩).map PNode6.src = C549NLI1768.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1768.c549Cert C549NLI1768.ctxC
      C549NLI1768.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1768.c549Cert C549NLI1768.ctxC
      C549NLI1768.sStepC C549NLI1768.preC C549NLI1768.hstepC
      C549NLI1768.c549Check
      (hpre610_of_preC C549NLI1768.piLit C549NLI1768.preC fun _ => rfl)
      C549NLI1768.piSJet rfl (fun _ _ => rfl) ⟨(84731014061797 : Int), 999999999999⟩ ⟨(42365507030899 : Int), 499999999999⟩ ⟨(70298279438879 : Int), 999999999999⟩ ⟨(48520205574107 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1768.leaf_pos x hmem

/-- Leaf `1769` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1769.ctxC.D := hx
  have hsrc : (pnodes ⟨(85027018042301 : Int), 999999999999⟩ ⟨(42513509021151 : Int), 499999999999⟩ ⟨(13549609635067 : Int), 199999999999⟩ ⟨(49672400693857 : Int), 499999999999⟩).map PNode6.src = C549NLI1769.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1769.c549Cert C549NLI1769.ctxC
      C549NLI1769.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1769.c549Cert C549NLI1769.ctxC
      C549NLI1769.sStepC C549NLI1769.preC C549NLI1769.hstepC
      C549NLI1769.c549Check
      (hpre610_of_preC C549NLI1769.piLit C549NLI1769.preC fun _ => rfl)
      C549NLI1769.piSJet rfl (fun _ _ => rfl) ⟨(85027018042301 : Int), 999999999999⟩ ⟨(42513509021151 : Int), 499999999999⟩ ⟨(13549609635067 : Int), 199999999999⟩ ⟨(49672400693857 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1769.leaf_pos x hmem

/-- Leaf `1770` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1770.ctxC.D := hx
  have hsrc : (pnodes ⟨(21650206457439 : Int), 249999999999⟩ ⟨(86600825829757 : Int), 999999999999⟩ ⟨(68857349935637 : Int), 999999999999⟩ ⟨(4051285510281 : Int), 39999999999⟩).map PNode6.src = C549NLI1770.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1770.c549Cert C549NLI1770.ctxC
      C549NLI1770.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1770.c549Cert C549NLI1770.ctxC
      C549NLI1770.sStepC C549NLI1770.preC C549NLI1770.hstepC
      C549NLI1770.c549Check
      (hpre610_of_preC C549NLI1770.piLit C549NLI1770.preC fun _ => rfl)
      C549NLI1770.piSJet rfl (fun _ _ => rfl) ⟨(21650206457439 : Int), 249999999999⟩ ⟨(86600825829757 : Int), 999999999999⟩ ⟨(68857349935637 : Int), 999999999999⟩ ⟨(4051285510281 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1770.leaf_pos x hmem

/-- Leaf `1771` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1771.ctxC.D := hx
  have hsrc : (pnodes ⟨(83826882649409 : Int), 999999999999⟩ ⟨(8382688264941 : Int), 99999999999⟩ ⟨(33228907660487 : Int), 499999999999⟩ ⟨(49084751431069 : Int), 499999999999⟩).map PNode6.src = C549NLI1771.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1771.c549Cert C549NLI1771.ctxC
      C549NLI1771.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1771.c549Cert C549NLI1771.ctxC
      C549NLI1771.sStepC C549NLI1771.preC C549NLI1771.hstepC
      C549NLI1771.c549Check
      (hpre610_of_preC C549NLI1771.piLit C549NLI1771.preC fun _ => rfl)
      C549NLI1771.piSJet rfl (fun _ _ => rfl) ⟨(83826882649409 : Int), 999999999999⟩ ⟨(8382688264941 : Int), 99999999999⟩ ⟨(33228907660487 : Int), 499999999999⟩ ⟨(49084751431069 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1771.leaf_pos x hmem

/-- Leaf `1772` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1772.ctxC.D := hx
  have hsrc : (pnodes ⟨(20889010751537 : Int), 249999999999⟩ ⟨(83556043006149 : Int), 999999999999⟩ ⟨(69052258629667 : Int), 999999999999⟩ ⟨(95890615932073 : Int), 999999999999⟩).map PNode6.src = C549NLI1772.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1772.c549Cert C549NLI1772.ctxC
      C549NLI1772.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1772.c549Cert C549NLI1772.ctxC
      C549NLI1772.sStepC C549NLI1772.preC C549NLI1772.hstepC
      C549NLI1772.c549Check
      (hpre610_of_preC C549NLI1772.piLit C549NLI1772.preC fun _ => rfl)
      C549NLI1772.piSJet rfl (fun _ _ => rfl) ⟨(20889010751537 : Int), 249999999999⟩ ⟨(83556043006149 : Int), 999999999999⟩ ⟨(69052258629667 : Int), 999999999999⟩ ⟨(95890615932073 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1772.leaf_pos x hmem

/-- Leaf `1773` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1773.ctxC.D := hx
  have hsrc : (pnodes ⟨(8710434959429 : Int), 99999999999⟩ ⟨(87104349594291 : Int), 999999999999⟩ ⟨(9075650201069 : Int), 124999999999⟩ ⟨(12439114302191 : Int), 124999999999⟩).map PNode6.src = C549NLI1773.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1773.c549Cert C549NLI1773.ctxC
      C549NLI1773.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1773.c549Cert C549NLI1773.ctxC
      C549NLI1773.sStepC C549NLI1773.preC C549NLI1773.hstepC
      C549NLI1773.c549Check
      (hpre610_of_preC C549NLI1773.piLit C549NLI1773.preC fun _ => rfl)
      C549NLI1773.piSJet rfl (fun _ _ => rfl) ⟨(8710434959429 : Int), 99999999999⟩ ⟨(87104349594291 : Int), 999999999999⟩ ⟨(9075650201069 : Int), 124999999999⟩ ⟨(12439114302191 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1773.leaf_pos x hmem

/-- Leaf `1774` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1774.ctxC.D := hx
  have hsrc : (pnodes ⟨(17458767249419 : Int), 199999999999⟩ ⟨(10911729530887 : Int), 124999999999⟩ ⟨(69866232733061 : Int), 999999999999⟩ ⟨(50889923406209 : Int), 499999999999⟩).map PNode6.src = C549NLI1774.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1774.c549Cert C549NLI1774.ctxC
      C549NLI1774.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1774.c549Cert C549NLI1774.ctxC
      C549NLI1774.sStepC C549NLI1774.preC C549NLI1774.hstepC
      C549NLI1774.c549Check
      (hpre610_of_preC C549NLI1774.piLit C549NLI1774.preC fun _ => rfl)
      C549NLI1774.piSJet rfl (fun _ _ => rfl) ⟨(17458767249419 : Int), 199999999999⟩ ⟨(10911729530887 : Int), 124999999999⟩ ⟨(69866232733061 : Int), 999999999999⟩ ⟨(50889923406209 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1774.leaf_pos x hmem

/-- Leaf `1775` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1775.ctxC.D := hx
  have hsrc : (pnodes ⟨(44549207088623 : Int), 499999999999⟩ ⟨(89098414177247 : Int), 999999999999⟩ ⟨(556751957283 : Int), 7812499999⟩ ⟨(103915645664553 : Int), 999999999999⟩).map PNode6.src = C549NLI1775.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1775.c549Cert C549NLI1775.ctxC
      C549NLI1775.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1775.c549Cert C549NLI1775.ctxC
      C549NLI1775.sStepC C549NLI1775.preC C549NLI1775.hstepC
      C549NLI1775.c549Check
      (hpre610_of_preC C549NLI1775.piLit C549NLI1775.preC fun _ => rfl)
      C549NLI1775.piSJet rfl (fun _ _ => rfl) ⟨(44549207088623 : Int), 499999999999⟩ ⟨(89098414177247 : Int), 999999999999⟩ ⟨(556751957283 : Int), 7812499999⟩ ⟨(103915645664553 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1775.leaf_pos x hmem

/-- Leaf `1776` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1776.ctxC.D := hx
  have hsrc : (pnodes ⟨(37415288416727 : Int), 499999999999⟩ ⟨(14966115366691 : Int), 199999999999⟩ ⟨(12110671207183 : Int), 199999999999⟩ ⟨(10848762552737 : Int), 124999999999⟩).map PNode6.src = C549NLI1776.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1776.c549Cert C549NLI1776.ctxC
      C549NLI1776.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1776.c549Cert C549NLI1776.ctxC
      C549NLI1776.sStepC C549NLI1776.preC C549NLI1776.hstepC
      C549NLI1776.c549Check
      (hpre610_of_preC C549NLI1776.piLit C549NLI1776.preC fun _ => rfl)
      C549NLI1776.piSJet rfl (fun _ _ => rfl) ⟨(37415288416727 : Int), 499999999999⟩ ⟨(14966115366691 : Int), 199999999999⟩ ⟨(12110671207183 : Int), 199999999999⟩ ⟨(10848762552737 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1776.leaf_pos x hmem

/-- Leaf `1777` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1777.ctxC.D := hx
  have hsrc : (pnodes ⟨(4764580630411 : Int), 62499999999⟩ ⟨(76233290086577 : Int), 999999999999⟩ ⟨(61723252537479 : Int), 999999999999⟩ ⟨(11049087300431 : Int), 124999999999⟩).map PNode6.src = C549NLI1777.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1777.c549Cert C549NLI1777.ctxC
      C549NLI1777.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1777.c549Cert C549NLI1777.ctxC
      C549NLI1777.sStepC C549NLI1777.preC C549NLI1777.hstepC
      C549NLI1777.c549Check
      (hpre610_of_preC C549NLI1777.piLit C549NLI1777.preC fun _ => rfl)
      C549NLI1777.piSJet rfl (fun _ _ => rfl) ⟨(4764580630411 : Int), 62499999999⟩ ⟨(76233290086577 : Int), 999999999999⟩ ⟨(61723252537479 : Int), 999999999999⟩ ⟨(11049087300431 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1777.leaf_pos x hmem

/-- Leaf `1778` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1778.ctxC.D := hx
  have hsrc : (pnodes ⟨(4764580630411 : Int), 62499999999⟩ ⟨(76233290086577 : Int), 999999999999⟩ ⟨(61719603254143 : Int), 999999999999⟩ ⟨(44197623264717 : Int), 499999999999⟩).map PNode6.src = C549NLI1778.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1778.c549Cert C549NLI1778.ctxC
      C549NLI1778.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1778.c549Cert C549NLI1778.ctxC
      C549NLI1778.sStepC C549NLI1778.preC C549NLI1778.hstepC
      C549NLI1778.c549Check
      (hpre610_of_preC C549NLI1778.piLit C549NLI1778.preC fun _ => rfl)
      C549NLI1778.piSJet rfl (fun _ _ => rfl) ⟨(4764580630411 : Int), 62499999999⟩ ⟨(76233290086577 : Int), 999999999999⟩ ⟨(61719603254143 : Int), 999999999999⟩ ⟨(44197623264717 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1778.leaf_pos x hmem

/-- Leaf `1779` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1779.ctxC.D := hx
  have hsrc : (pnodes ⟨(77919058661007 : Int), 999999999999⟩ ⟨(4869941166313 : Int), 62499999999⟩ ⟨(15814717347439 : Int), 249999999999⟩ ⟨(90227905044753 : Int), 999999999999⟩).map PNode6.src = C549NLI1779.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1779.c549Cert C549NLI1779.ctxC
      C549NLI1779.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1779.c549Cert C549NLI1779.ctxC
      C549NLI1779.sStepC C549NLI1779.preC C549NLI1779.hstepC
      C549NLI1779.c549Check
      (hpre610_of_preC C549NLI1779.piLit C549NLI1779.preC fun _ => rfl)
      C549NLI1779.piSJet rfl (fun _ _ => rfl) ⟨(77919058661007 : Int), 999999999999⟩ ⟨(4869941166313 : Int), 62499999999⟩ ⟨(15814717347439 : Int), 249999999999⟩ ⟨(90227905044753 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1779.leaf_pos x hmem

/-- Leaf `1780` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1780.ctxC.D := hx
  have hsrc : (pnodes ⟨(19703517276421 : Int), 249999999999⟩ ⟨(15762813821137 : Int), 199999999999⟩ ⟨(31168312451691 : Int), 499999999999⟩ ⟨(11549797193597 : Int), 124999999999⟩).map PNode6.src = C549NLI1780.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1780.c549Cert C549NLI1780.ctxC
      C549NLI1780.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1780.c549Cert C549NLI1780.ctxC
      C549NLI1780.sStepC C549NLI1780.preC C549NLI1780.hstepC
      C549NLI1780.c549Check
      (hpre610_of_preC C549NLI1780.piLit C549NLI1780.preC fun _ => rfl)
      C549NLI1780.piSJet rfl (fun _ _ => rfl) ⟨(19703517276421 : Int), 249999999999⟩ ⟨(15762813821137 : Int), 199999999999⟩ ⟨(31168312451691 : Int), 499999999999⟩ ⟨(11549797193597 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1780.leaf_pos x hmem

/-- Leaf `1781` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1781.ctxC.D := hx
  have hsrc : (pnodes ⟨(80512053919031 : Int), 999999999999⟩ ⟨(10064006739879 : Int), 124999999999⟩ ⟨(31861506810549 : Int), 499999999999⟩ ⟨(94359732871429 : Int), 999999999999⟩).map PNode6.src = C549NLI1781.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1781.c549Cert C549NLI1781.ctxC
      C549NLI1781.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1781.c549Cert C549NLI1781.ctxC
      C549NLI1781.sStepC C549NLI1781.preC C549NLI1781.hstepC
      C549NLI1781.c549Check
      (hpre610_of_preC C549NLI1781.piLit C549NLI1781.preC fun _ => rfl)
      C549NLI1781.piSJet rfl (fun _ _ => rfl) ⟨(80512053919031 : Int), 999999999999⟩ ⟨(10064006739879 : Int), 124999999999⟩ ⟨(31861506810549 : Int), 499999999999⟩ ⟨(94359732871429 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1781.leaf_pos x hmem

/-- Leaf `1782` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1782.ctxC.D := hx
  have hsrc : (pnodes ⟨(4764580630411 : Int), 62499999999⟩ ⟨(76233290086577 : Int), 999999999999⟩ ⟨(61722286816319 : Int), 999999999999⟩ ⟨(88393372743731 : Int), 999999999999⟩).map PNode6.src = C549NLI1782.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1782.c549Cert C549NLI1782.ctxC
      C549NLI1782.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1782.c549Cert C549NLI1782.ctxC
      C549NLI1782.sStepC C549NLI1782.preC C549NLI1782.hstepC
      C549NLI1782.c549Check
      (hpre610_of_preC C549NLI1782.piLit C549NLI1782.preC fun _ => rfl)
      C549NLI1782.piSJet rfl (fun _ _ => rfl) ⟨(4764580630411 : Int), 62499999999⟩ ⟨(76233290086577 : Int), 999999999999⟩ ⟨(61722286816319 : Int), 999999999999⟩ ⟨(88393372743731 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1782.leaf_pos x hmem

/-- Leaf `1783` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1783.ctxC.D := hx
  have hsrc : (pnodes ⟨(19363308319967 : Int), 249999999999⟩ ⟨(77453233279869 : Int), 999999999999⟩ ⟨(62669710715851 : Int), 999999999999⟩ ⟨(44918019907947 : Int), 499999999999⟩).map PNode6.src = C549NLI1783.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1783.c549Cert C549NLI1783.ctxC
      C549NLI1783.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1783.c549Cert C549NLI1783.ctxC
      C549NLI1783.sStepC C549NLI1783.preC C549NLI1783.hstepC
      C549NLI1783.c549Check
      (hpre610_of_preC C549NLI1783.piLit C549NLI1783.preC fun _ => rfl)
      C549NLI1783.piSJet rfl (fun _ _ => rfl) ⟨(19363308319967 : Int), 249999999999⟩ ⟨(77453233279869 : Int), 999999999999⟩ ⟨(62669710715851 : Int), 999999999999⟩ ⟨(44918019907947 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1783.leaf_pos x hmem

/-- Leaf `1784` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1784.ctxC.D := hx
  have hsrc : (pnodes ⟨(77933297346867 : Int), 999999999999⟩ ⟨(19483324336717 : Int), 249999999999⟩ ⟨(63256042514231 : Int), 999999999999⟩ ⟨(22563619440579 : Int), 249999999999⟩).map PNode6.src = C549NLI1784.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1784.c549Cert C549NLI1784.ctxC
      C549NLI1784.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1784.c549Cert C549NLI1784.ctxC
      C549NLI1784.sStepC C549NLI1784.preC C549NLI1784.hstepC
      C549NLI1784.c549Check
      (hpre610_of_preC C549NLI1784.piLit C549NLI1784.preC fun _ => rfl)
      C549NLI1784.piSJet rfl (fun _ _ => rfl) ⟨(77933297346867 : Int), 999999999999⟩ ⟨(19483324336717 : Int), 249999999999⟩ ⟨(63256042514231 : Int), 999999999999⟩ ⟨(22563619440579 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1784.leaf_pos x hmem

/-- Leaf `1785` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1785.ctxC.D := hx
  have hsrc : (pnodes ⟨(79457484392027 : Int), 999999999999⟩ ⟨(19864371098007 : Int), 249999999999⟩ ⟨(32283921128641 : Int), 499999999999⟩ ⟨(45983631321529 : Int), 499999999999⟩).map PNode6.src = C549NLI1785.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1785.c549Cert C549NLI1785.ctxC
      C549NLI1785.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1785.c549Cert C549NLI1785.ctxC
      C549NLI1785.sStepC C549NLI1785.preC C549NLI1785.hstepC
      C549NLI1785.c549Check
      (hpre610_of_preC C549NLI1785.piLit C549NLI1785.preC fun _ => rfl)
      C549NLI1785.piSJet rfl (fun _ _ => rfl) ⟨(79457484392027 : Int), 999999999999⟩ ⟨(19864371098007 : Int), 249999999999⟩ ⟨(32283921128641 : Int), 499999999999⟩ ⟨(45983631321529 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1785.leaf_pos x hmem

/-- Leaf `1786` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1786.ctxC.D := hx
  have hsrc : (pnodes ⟨(10038466132529 : Int), 124999999999⟩ ⟨(80307729060233 : Int), 999999999999⟩ ⟨(6360101049347 : Int), 99999999999⟩ ⟨(11761679141013 : Int), 124999999999⟩).map PNode6.src = C549NLI1786.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1786.c549Cert C549NLI1786.ctxC
      C549NLI1786.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1786.c549Cert C549NLI1786.ctxC
      C549NLI1786.sStepC C549NLI1786.preC C549NLI1786.hstepC
      C549NLI1786.c549Check
      (hpre610_of_preC C549NLI1786.piLit C549NLI1786.preC fun _ => rfl)
      C549NLI1786.piSJet rfl (fun _ _ => rfl) ⟨(10038466132529 : Int), 124999999999⟩ ⟨(80307729060233 : Int), 999999999999⟩ ⟨(6360101049347 : Int), 99999999999⟩ ⟨(11761679141013 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1786.leaf_pos x hmem

/-- Leaf `1787` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1787.ctxC.D := hx
  have hsrc : (pnodes ⟨(82266825519611 : Int), 999999999999⟩ ⟨(20566706379903 : Int), 249999999999⟩ ⟨(4079678608893 : Int), 62499999999⟩ ⟨(96306043989317 : Int), 999999999999⟩).map PNode6.src = C549NLI1787.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1787.c549Cert C549NLI1787.ctxC
      C549NLI1787.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1787.c549Cert C549NLI1787.ctxC
      C549NLI1787.sStepC C549NLI1787.preC C549NLI1787.hstepC
      C549NLI1787.c549Check
      (hpre610_of_preC C549NLI1787.piLit C549NLI1787.preC fun _ => rfl)
      C549NLI1787.piSJet rfl (fun _ _ => rfl) ⟨(82266825519611 : Int), 999999999999⟩ ⟨(20566706379903 : Int), 249999999999⟩ ⟨(4079678608893 : Int), 62499999999⟩ ⟨(96306043989317 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1787.leaf_pos x hmem

/-- Leaf `1788` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1788.ctxC.D := hx
  have hsrc : (pnodes ⟨(40112077182383 : Int), 499999999999⟩ ⟨(80224154364767 : Int), 999999999999⟩ ⟨(32644510901471 : Int), 499999999999⟩ ⟨(9278563207253 : Int), 99999999999⟩).map PNode6.src = C549NLI1788.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1788.c549Cert C549NLI1788.ctxC
      C549NLI1788.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1788.c549Cert C549NLI1788.ctxC
      C549NLI1788.sStepC C549NLI1788.preC C549NLI1788.hstepC
      C549NLI1788.c549Check
      (hpre610_of_preC C549NLI1788.piLit C549NLI1788.preC fun _ => rfl)
      C549NLI1788.piSJet rfl (fun _ _ => rfl) ⟨(40112077182383 : Int), 499999999999⟩ ⟨(80224154364767 : Int), 999999999999⟩ ⟨(32644510901471 : Int), 499999999999⟩ ⟨(9278563207253 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1788.leaf_pos x hmem

/-- Leaf `1789` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1789.ctxC.D := hx
  have hsrc : (pnodes ⟨(82013158154527 : Int), 999999999999⟩ ⟨(2562911192329 : Int), 31249999999⟩ ⟨(33445327586009 : Int), 499999999999⟩ ⟨(5922004936443 : Int), 62499999999⟩).map PNode6.src = C549NLI1789.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1789.c549Cert C549NLI1789.ctxC
      C549NLI1789.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1789.c549Cert C549NLI1789.ctxC
      C549NLI1789.sStepC C549NLI1789.preC C549NLI1789.hstepC
      C549NLI1789.c549Check
      (hpre610_of_preC C549NLI1789.piLit C549NLI1789.preC fun _ => rfl)
      C549NLI1789.piSJet rfl (fun _ _ => rfl) ⟨(82013158154527 : Int), 999999999999⟩ ⟨(2562911192329 : Int), 31249999999⟩ ⟨(33445327586009 : Int), 499999999999⟩ ⟨(5922004936443 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1789.leaf_pos x hmem

/-- Leaf `1790` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1790.ctxC.D := hx
  have hsrc : (pnodes ⟨(20376990602261 : Int), 249999999999⟩ ⟨(16301592481809 : Int), 199999999999⟩ ⟨(66238434331139 : Int), 999999999999⟩ ⟨(47168754725739 : Int), 499999999999⟩).map PNode6.src = C549NLI1790.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1790.c549Cert C549NLI1790.ctxC
      C549NLI1790.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1790.c549Cert C549NLI1790.ctxC
      C549NLI1790.sStepC C549NLI1790.preC C549NLI1790.hstepC
      C549NLI1790.c549Check
      (hpre610_of_preC C549NLI1790.piLit C549NLI1790.preC fun _ => rfl)
      C549NLI1790.piSJet rfl (fun _ _ => rfl) ⟨(20376990602261 : Int), 249999999999⟩ ⟨(16301592481809 : Int), 199999999999⟩ ⟨(66238434331139 : Int), 999999999999⟩ ⟨(47168754725739 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1790.leaf_pos x hmem

/-- Leaf `1791` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1791.ctxC.D := hx
  have hsrc : (pnodes ⟨(4180856871101 : Int), 49999999999⟩ ⟨(83617137422021 : Int), 999999999999⟩ ⟨(68252770761143 : Int), 999999999999⟩ ⟨(9656713014651 : Int), 99999999999⟩).map PNode6.src = C549NLI1791.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1791.c549Cert C549NLI1791.ctxC
      C549NLI1791.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1791.c549Cert C549NLI1791.ctxC
      C549NLI1791.sStepC C549NLI1791.preC C549NLI1791.hstepC
      C549NLI1791.c549Check
      (hpre610_of_preC C549NLI1791.piLit C549NLI1791.preC fun _ => rfl)
      C549NLI1791.piSJet rfl (fun _ _ => rfl) ⟨(4180856871101 : Int), 49999999999⟩ ⟨(83617137422021 : Int), 999999999999⟩ ⟨(68252770761143 : Int), 999999999999⟩ ⟨(9656713014651 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1791.leaf_pos x hmem

/-- Leaf `1792` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1792.ctxC.D := hx
  have hsrc : (pnodes ⟨(5294978915603 : Int), 62499999999⟩ ⟨(84719662649649 : Int), 999999999999⟩ ⟨(6739803159251 : Int), 99999999999⟩ ⟨(49528647812139 : Int), 499999999999⟩).map PNode6.src = C549NLI1792.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1792.c549Cert C549NLI1792.ctxC
      C549NLI1792.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1792.c549Cert C549NLI1792.ctxC
      C549NLI1792.sStepC C549NLI1792.preC C549NLI1792.hstepC
      C549NLI1792.c549Check
      (hpre610_of_preC C549NLI1792.piLit C549NLI1792.preC fun _ => rfl)
      C549NLI1792.piSJet rfl (fun _ _ => rfl) ⟨(5294978915603 : Int), 62499999999⟩ ⟨(84719662649649 : Int), 999999999999⟩ ⟨(6739803159251 : Int), 99999999999⟩ ⟨(49528647812139 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1792.leaf_pos x hmem

/-- Leaf `1793` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1793.ctxC.D := hx
  have hsrc : (pnodes ⟨(8635601148389 : Int), 99999999999⟩ ⟨(86356011483891 : Int), 999999999999⟩ ⟨(68625738021611 : Int), 999999999999⟩ ⟨(50510468023473 : Int), 499999999999⟩).map PNode6.src = C549NLI1793.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1793.c549Cert C549NLI1793.ctxC
      C549NLI1793.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1793.c549Cert C549NLI1793.ctxC
      C549NLI1793.sStepC C549NLI1793.preC C549NLI1793.hstepC
      C549NLI1793.c549Check
      (hpre610_of_preC C549NLI1793.piLit C549NLI1793.preC fun _ => rfl)
      C549NLI1793.piSJet rfl (fun _ _ => rfl) ⟨(8635601148389 : Int), 99999999999⟩ ⟨(86356011483891 : Int), 999999999999⟩ ⟨(68625738021611 : Int), 999999999999⟩ ⟨(50510468023473 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1793.leaf_pos x hmem

/-- Leaf `1794` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1794.ctxC.D := hx
  have hsrc : (pnodes ⟨(20499543515959 : Int), 249999999999⟩ ⟨(81998174063837 : Int), 999999999999⟩ ⟨(33445773138437 : Int), 499999999999⟩ ⟨(47362754713739 : Int), 499999999999⟩).map PNode6.src = C549NLI1794.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1794.c549Cert C549NLI1794.ctxC
      C549NLI1794.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1794.c549Cert C549NLI1794.ctxC
      C549NLI1794.sStepC C549NLI1794.preC C549NLI1794.hstepC
      C549NLI1794.c549Check
      (hpre610_of_preC C549NLI1794.piLit C549NLI1794.preC fun _ => rfl)
      C549NLI1794.piSJet rfl (fun _ _ => rfl) ⟨(20499543515959 : Int), 249999999999⟩ ⟨(81998174063837 : Int), 999999999999⟩ ⟨(33445773138437 : Int), 499999999999⟩ ⟨(47362754713739 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1794.leaf_pos x hmem

/-- Leaf `1795` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1795.ctxC.D := hx
  have hsrc : (pnodes ⟨(4180856871101 : Int), 49999999999⟩ ⟨(83617137422021 : Int), 999999999999⟩ ⟨(17068165286483 : Int), 249999999999⟩ ⟨(48276534365463 : Int), 499999999999⟩).map PNode6.src = C549NLI1795.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1795.c549Cert C549NLI1795.ctxC
      C549NLI1795.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1795.c549Cert C549NLI1795.ctxC
      C549NLI1795.sStepC C549NLI1795.preC C549NLI1795.hstepC
      C549NLI1795.c549Check
      (hpre610_of_preC C549NLI1795.piLit C549NLI1795.preC fun _ => rfl)
      C549NLI1795.piSJet rfl (fun _ _ => rfl) ⟨(4180856871101 : Int), 49999999999⟩ ⟨(83617137422021 : Int), 999999999999⟩ ⟨(17068165286483 : Int), 249999999999⟩ ⟨(48276534365463 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1795.leaf_pos x hmem

/-- Leaf `1796` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1796.ctxC.D := hx
  have hsrc : (pnodes ⟨(4180856871101 : Int), 49999999999⟩ ⟨(83617137422021 : Int), 999999999999⟩ ⟨(68252770761143 : Int), 999999999999⟩ ⟨(9656713014651 : Int), 99999999999⟩).map PNode6.src = C549NLI1796.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1796.c549Cert C549NLI1796.ctxC
      C549NLI1796.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1796.c549Cert C549NLI1796.ctxC
      C549NLI1796.sStepC C549NLI1796.preC C549NLI1796.hstepC
      C549NLI1796.c549Check
      (hpre610_of_preC C549NLI1796.piLit C549NLI1796.preC fun _ => rfl)
      C549NLI1796.piSJet rfl (fun _ _ => rfl) ⟨(4180856871101 : Int), 49999999999⟩ ⟨(83617137422021 : Int), 999999999999⟩ ⟨(68252770761143 : Int), 999999999999⟩ ⟨(9656713014651 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1796.leaf_pos x hmem

/-- Leaf `1797` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1797.ctxC.D := hx
  have hsrc : (pnodes ⟨(42786973720097 : Int), 499999999999⟩ ⟨(17114789488039 : Int), 199999999999⟩ ⟨(70077691919667 : Int), 999999999999⟩ ⟨(98665688343043 : Int), 999999999999⟩).map PNode6.src = C549NLI1797.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1797.c549Cert C549NLI1797.ctxC
      C549NLI1797.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1797.c549Cert C549NLI1797.ctxC
      C549NLI1797.sStepC C549NLI1797.preC C549NLI1797.hstepC
      C549NLI1797.c549Check
      (hpre610_of_preC C549NLI1797.piLit C549NLI1797.preC fun _ => rfl)
      C549NLI1797.piSJet rfl (fun _ _ => rfl) ⟨(42786973720097 : Int), 499999999999⟩ ⟨(17114789488039 : Int), 199999999999⟩ ⟨(70077691919667 : Int), 999999999999⟩ ⟨(98665688343043 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1797.leaf_pos x hmem

/-- Leaf `1798` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1798.ctxC.D := hx
  have hsrc : (pnodes ⟨(17316129181699 : Int), 199999999999⟩ ⟨(5411290369281 : Int), 62499999999⟩ ⟨(539616572541 : Int), 7812499999⟩ ⟨(4044081962507 : Int), 39999999999⟩).map PNode6.src = C549NLI1798.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1798.c549Cert C549NLI1798.ctxC
      C549NLI1798.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1798.c549Cert C549NLI1798.ctxC
      C549NLI1798.sStepC C549NLI1798.preC C549NLI1798.hstepC
      C549NLI1798.c549Check
      (hpre610_of_preC C549NLI1798.piLit C549NLI1798.preC fun _ => rfl)
      C549NLI1798.piSJet rfl (fun _ _ => rfl) ⟨(17316129181699 : Int), 199999999999⟩ ⟨(5411290369281 : Int), 62499999999⟩ ⟨(539616572541 : Int), 7812499999⟩ ⟨(4044081962507 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1798.leaf_pos x hmem

/-- Leaf `1799` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1799.ctxC.D := hx
  have hsrc : (pnodes ⟨(22127729059809 : Int), 249999999999⟩ ⟨(88510916239237 : Int), 999999999999⟩ ⟨(4416071621799 : Int), 62499999999⟩ ⟨(25831100820269 : Int), 249999999999⟩).map PNode6.src = C549NLI1799.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1799.c549Cert C549NLI1799.ctxC
      C549NLI1799.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1799.c549Cert C549NLI1799.ctxC
      C549NLI1799.sStepC C549NLI1799.preC C549NLI1799.hstepC
      C549NLI1799.c549Check
      (hpre610_of_preC C549NLI1799.piLit C549NLI1799.preC fun _ => rfl)
      C549NLI1799.piSJet rfl (fun _ _ => rfl) ⟨(22127729059809 : Int), 249999999999⟩ ⟨(88510916239237 : Int), 999999999999⟩ ⟨(4416071621799 : Int), 62499999999⟩ ⟨(25831100820269 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1799.leaf_pos x hmem

/-- Leaf `1800` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1800.ctxC.D := hx
  have hsrc : (pnodes ⟨(3236449227239 : Int), 39999999999⟩ ⟨(5056951917561 : Int), 62499999999⟩ ⟨(8142256269463 : Int), 124999999999⟩ ⟨(94075974204539 : Int), 999999999999⟩).map PNode6.src = C549NLI1800.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1800.c549Cert C549NLI1800.ctxC
      C549NLI1800.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1800.c549Cert C549NLI1800.ctxC
      C549NLI1800.sStepC C549NLI1800.preC C549NLI1800.hstepC
      C549NLI1800.c549Check
      (hpre610_of_preC C549NLI1800.piLit C549NLI1800.preC fun _ => rfl)
      C549NLI1800.piSJet rfl (fun _ _ => rfl) ⟨(3236449227239 : Int), 39999999999⟩ ⟨(5056951917561 : Int), 62499999999⟩ ⟨(8142256269463 : Int), 124999999999⟩ ⟨(94075974204539 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1800.leaf_pos x hmem

/-- Leaf `1801` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1801.ctxC.D := hx
  have hsrc : (pnodes ⟨(20680508874897 : Int), 249999999999⟩ ⟨(82722035499589 : Int), 999999999999⟩ ⟨(33343058853069 : Int), 499999999999⟩ ⟨(12014855401019 : Int), 124999999999⟩).map PNode6.src = C549NLI1801.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1801.c549Cert C549NLI1801.ctxC
      C549NLI1801.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1801.c549Cert C549NLI1801.ctxC
      C549NLI1801.sStepC C549NLI1801.preC C549NLI1801.hstepC
      C549NLI1801.c549Check
      (hpre610_of_preC C549NLI1801.piLit C549NLI1801.preC fun _ => rfl)
      C549NLI1801.piSJet rfl (fun _ _ => rfl) ⟨(20680508874897 : Int), 249999999999⟩ ⟨(82722035499589 : Int), 999999999999⟩ ⟨(33343058853069 : Int), 499999999999⟩ ⟨(12014855401019 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1801.leaf_pos x hmem

/-- Leaf `1802` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1802.ctxC.D := hx
  have hsrc : (pnodes ⟨(84156622618561 : Int), 999999999999⟩ ⟨(42078311309281 : Int), 499999999999⟩ ⟨(34147229530077 : Int), 499999999999⟩ ⟨(9747071930999 : Int), 99999999999⟩).map PNode6.src = C549NLI1802.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1802.c549Cert C549NLI1802.ctxC
      C549NLI1802.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1802.c549Cert C549NLI1802.ctxC
      C549NLI1802.sStepC C549NLI1802.preC C549NLI1802.hstepC
      C549NLI1802.c549Check
      (hpre610_of_preC C549NLI1802.piLit C549NLI1802.preC fun _ => rfl)
      C549NLI1802.piSJet rfl (fun _ _ => rfl) ⟨(84156622618561 : Int), 999999999999⟩ ⟨(42078311309281 : Int), 499999999999⟩ ⟨(34147229530077 : Int), 499999999999⟩ ⟨(9747071930999 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1802.leaf_pos x hmem

/-- Leaf `1803` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1803.ctxC.D := hx
  have hsrc : (pnodes ⟨(10769004037173 : Int), 124999999999⟩ ⟨(17230406459477 : Int), 199999999999⟩ ⟨(35017698647569 : Int), 499999999999⟩ ⟨(24924120425367 : Int), 249999999999⟩).map PNode6.src = C549NLI1803.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1803.c549Cert C549NLI1803.ctxC
      C549NLI1803.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1803.c549Cert C549NLI1803.ctxC
      C549NLI1803.sStepC C549NLI1803.preC C549NLI1803.hstepC
      C549NLI1803.c549Check
      (hpre610_of_preC C549NLI1803.piLit C549NLI1803.preC fun _ => rfl)
      C549NLI1803.piSJet rfl (fun _ _ => rfl) ⟨(10769004037173 : Int), 124999999999⟩ ⟨(17230406459477 : Int), 199999999999⟩ ⟨(35017698647569 : Int), 499999999999⟩ ⟨(24924120425367 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1803.leaf_pos x hmem

/-- Leaf `1804` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1804.ctxC.D := hx
  have hsrc : (pnodes ⟨(16512701869723 : Int), 199999999999⟩ ⟨(10320438668577 : Int), 124999999999⟩ ⟨(33279399776441 : Int), 499999999999⟩ ⟨(23983578176011 : Int), 249999999999⟩).map PNode6.src = C549NLI1804.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1804.c549Cert C549NLI1804.ctxC
      C549NLI1804.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1804.c549Cert C549NLI1804.ctxC
      C549NLI1804.sStepC C549NLI1804.preC C549NLI1804.hstepC
      C549NLI1804.c549Check
      (hpre610_of_preC C549NLI1804.piLit C549NLI1804.preC fun _ => rfl)
      C549NLI1804.piSJet rfl (fun _ _ => rfl) ⟨(16512701869723 : Int), 199999999999⟩ ⟨(10320438668577 : Int), 124999999999⟩ ⟨(33279399776441 : Int), 499999999999⟩ ⟨(23983578176011 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1804.leaf_pos x hmem

/-- Leaf `1805` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1805.ctxC.D := hx
  have hsrc : (pnodes ⟨(84648952417123 : Int), 999999999999⟩ ⟨(21162238104281 : Int), 249999999999⟩ ⟨(34202694371069 : Int), 499999999999⟩ ⟨(98242521759521 : Int), 999999999999⟩).map PNode6.src = C549NLI1805.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1805.c549Cert C549NLI1805.ctxC
      C549NLI1805.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1805.c549Cert C549NLI1805.ctxC
      C549NLI1805.sStepC C549NLI1805.preC C549NLI1805.hstepC
      C549NLI1805.c549Check
      (hpre610_of_preC C549NLI1805.piLit C549NLI1805.preC fun _ => rfl)
      C549NLI1805.piSJet rfl (fun _ _ => rfl) ⟨(84648952417123 : Int), 999999999999⟩ ⟨(21162238104281 : Int), 249999999999⟩ ⟨(34202694371069 : Int), 499999999999⟩ ⟨(98242521759521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1805.leaf_pos x hmem

/-- Leaf `1806` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1806.ctxC.D := hx
  have hsrc : (pnodes ⟨(21503182497701 : Int), 249999999999⟩ ⟨(17202545998161 : Int), 199999999999⟩ ⟨(69893616074163 : Int), 999999999999⟩ ⟨(99555320666551 : Int), 999999999999⟩).map PNode6.src = C549NLI1806.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1806.c549Cert C549NLI1806.ctxC
      C549NLI1806.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1806.c549Cert C549NLI1806.ctxC
      C549NLI1806.sStepC C549NLI1806.preC C549NLI1806.hstepC
      C549NLI1806.c549Check
      (hpre610_of_preC C549NLI1806.piLit C549NLI1806.preC fun _ => rfl)
      C549NLI1806.piSJet rfl (fun _ _ => rfl) ⟨(21503182497701 : Int), 249999999999⟩ ⟨(17202545998161 : Int), 199999999999⟩ ⟨(69893616074163 : Int), 999999999999⟩ ⟨(99555320666551 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1806.leaf_pos x hmem

/-- Leaf `1807` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1807.ctxC.D := hx
  have hsrc : (pnodes ⟨(22059565889703 : Int), 249999999999⟩ ⟨(88238263558813 : Int), 999999999999⟩ ⟨(71897775448609 : Int), 999999999999⟩ ⟨(101993589000929 : Int), 999999999999⟩).map PNode6.src = C549NLI1807.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1807.c549Cert C549NLI1807.ctxC
      C549NLI1807.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1807.c549Cert C549NLI1807.ctxC
      C549NLI1807.sStepC C549NLI1807.preC C549NLI1807.hstepC
      C549NLI1807.c549Check
      (hpre610_of_preC C549NLI1807.piLit C549NLI1807.preC fun _ => rfl)
      C549NLI1807.piSJet rfl (fun _ _ => rfl) ⟨(22059565889703 : Int), 249999999999⟩ ⟨(88238263558813 : Int), 999999999999⟩ ⟨(71897775448609 : Int), 999999999999⟩ ⟨(101993589000929 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1807.leaf_pos x hmem

/-- Leaf `1808` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1808.ctxC.D := hx
  have hsrc : (pnodes ⟨(10885983910789 : Int), 124999999999⟩ ⟨(87087871286313 : Int), 999999999999⟩ ⟨(70505046794657 : Int), 999999999999⟩ ⟨(50491665220227 : Int), 499999999999⟩).map PNode6.src = C549NLI1808.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1808.c549Cert C549NLI1808.ctxC
      C549NLI1808.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1808.c549Cert C549NLI1808.ctxC
      C549NLI1808.sStepC C549NLI1808.preC C549NLI1808.hstepC
      C549NLI1808.c549Check
      (hpre610_of_preC C549NLI1808.piLit C549NLI1808.preC fun _ => rfl)
      C549NLI1808.piSJet rfl (fun _ _ => rfl) ⟨(10885983910789 : Int), 124999999999⟩ ⟨(87087871286313 : Int), 999999999999⟩ ⟨(70505046794657 : Int), 999999999999⟩ ⟨(50491665220227 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1808.leaf_pos x hmem

/-- Leaf `1809` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1809.ctxC.D := hx
  have hsrc : (pnodes ⟨(44434490449407 : Int), 499999999999⟩ ⟨(17773796179763 : Int), 199999999999⟩ ⟨(71967955318569 : Int), 999999999999⟩ ⟨(51516999474087 : Int), 499999999999⟩).map PNode6.src = C549NLI1809.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1809.c549Cert C549NLI1809.ctxC
      C549NLI1809.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1809.c549Cert C549NLI1809.ctxC
      C549NLI1809.sStepC C549NLI1809.preC C549NLI1809.hstepC
      C549NLI1809.c549Check
      (hpre610_of_preC C549NLI1809.piLit C549NLI1809.preC fun _ => rfl)
      C549NLI1809.piSJet rfl (fun _ _ => rfl) ⟨(44434490449407 : Int), 499999999999⟩ ⟨(17773796179763 : Int), 199999999999⟩ ⟨(71967955318569 : Int), 999999999999⟩ ⟨(51516999474087 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1809.leaf_pos x hmem

/-- Leaf `1810` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1810.ctxC.D := hx
  have hsrc : (pnodes ⟨(1813649545139 : Int), 19999999999⟩ ⟨(90682477256951 : Int), 999999999999⟩ ⟨(74038606745113 : Int), 999999999999⟩ ⟨(52356728493473 : Int), 499999999999⟩).map PNode6.src = C549NLI1810.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1810.c549Cert C549NLI1810.ctxC
      C549NLI1810.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1810.c549Cert C549NLI1810.ctxC
      C549NLI1810.sStepC C549NLI1810.preC C549NLI1810.hstepC
      C549NLI1810.c549Check
      (hpre610_of_preC C549NLI1810.piLit C549NLI1810.preC fun _ => rfl)
      C549NLI1810.piSJet rfl (fun _ _ => rfl) ⟨(1813649545139 : Int), 19999999999⟩ ⟨(90682477256951 : Int), 999999999999⟩ ⟨(74038606745113 : Int), 999999999999⟩ ⟨(52356728493473 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1810.leaf_pos x hmem

/-- Leaf `1811` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1811.ctxC.D := hx
  have hsrc : (pnodes ⟨(23170333360461 : Int), 249999999999⟩ ⟨(18536266688369 : Int), 199999999999⟩ ⟨(18929295044999 : Int), 249999999999⟩ ⟨(53494316900739 : Int), 499999999999⟩).map PNode6.src = C549NLI1811.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1811.c549Cert C549NLI1811.ctxC
      C549NLI1811.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1811.c549Cert C549NLI1811.ctxC
      C549NLI1811.sStepC C549NLI1811.preC C549NLI1811.hstepC
      C549NLI1811.c549Check
      (hpre610_of_preC C549NLI1811.piLit C549NLI1811.preC fun _ => rfl)
      C549NLI1811.piSJet rfl (fun _ _ => rfl) ⟨(23170333360461 : Int), 249999999999⟩ ⟨(18536266688369 : Int), 199999999999⟩ ⟨(18929295044999 : Int), 249999999999⟩ ⟨(53494316900739 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1811.leaf_pos x hmem

/-- Leaf `1812` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1812.ctxC.D := hx
  have hsrc : (pnodes ⟨(89045890475029 : Int), 999999999999⟩ ⟨(8904589047503 : Int), 99999999999⟩ ⟨(36128334986221 : Int), 499999999999⟩ ⟨(51568679606607 : Int), 499999999999⟩).map PNode6.src = C549NLI1812.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1812.c549Cert C549NLI1812.ctxC
      C549NLI1812.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1812.c549Cert C549NLI1812.ctxC
      C549NLI1812.sStepC C549NLI1812.preC C549NLI1812.hstepC
      C549NLI1812.c549Check
      (hpre610_of_preC C549NLI1812.piLit C549NLI1812.preC fun _ => rfl)
      C549NLI1812.piSJet rfl (fun _ _ => rfl) ⟨(89045890475029 : Int), 999999999999⟩ ⟨(8904589047503 : Int), 99999999999⟩ ⟨(36128334986221 : Int), 499999999999⟩ ⟨(51568679606607 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1812.leaf_pos x hmem

/-- Leaf `1813` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1813.ctxC.D := hx
  have hsrc : (pnodes ⟨(22783654695167 : Int), 249999999999⟩ ⟨(91134618780669 : Int), 999999999999⟩ ⟨(74057889725347 : Int), 999999999999⟩ ⟨(13185258369923 : Int), 124999999999⟩).map PNode6.src = C549NLI1813.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1813.c549Cert C549NLI1813.ctxC
      C549NLI1813.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1813.c549Cert C549NLI1813.ctxC
      C549NLI1813.sStepC C549NLI1813.preC C549NLI1813.hstepC
      C549NLI1813.c549Check
      (hpre610_of_preC C549NLI1813.piLit C549NLI1813.preC fun _ => rfl)
      C549NLI1813.piSJet rfl (fun _ _ => rfl) ⟨(22783654695167 : Int), 249999999999⟩ ⟨(91134618780669 : Int), 999999999999⟩ ⟨(74057889725347 : Int), 999999999999⟩ ⟨(13185258369923 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1813.leaf_pos x hmem

/-- Leaf `1814` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1814.ctxC.D := hx
  have hsrc : (pnodes ⟨(92837744761379 : Int), 999999999999⟩ ⟨(4641887238069 : Int), 49999999999⟩ ⟨(75975351409161 : Int), 999999999999⟩ ⟨(10707679339153 : Int), 99999999999⟩).map PNode6.src = C549NLI1814.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1814.c549Cert C549NLI1814.ctxC
      C549NLI1814.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1814.c549Cert C549NLI1814.ctxC
      C549NLI1814.sStepC C549NLI1814.preC C549NLI1814.hstepC
      C549NLI1814.c549Check
      (hpre610_of_preC C549NLI1814.piLit C549NLI1814.preC fun _ => rfl)
      C549NLI1814.piSJet rfl (fun _ _ => rfl) ⟨(92837744761379 : Int), 999999999999⟩ ⟨(4641887238069 : Int), 49999999999⟩ ⟨(75975351409161 : Int), 999999999999⟩ ⟨(10707679339153 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1814.leaf_pos x hmem

/-- Leaf `1815` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1815.ctxC.D := hx
  have hsrc : (pnodes ⟨(23774197288133 : Int), 249999999999⟩ ⟨(95096789152533 : Int), 999999999999⟩ ⟨(4872094307799 : Int), 62499999999⟩ ⟨(109590369378683 : Int), 999999999999⟩).map PNode6.src = C549NLI1815.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1815.c549Cert C549NLI1815.ctxC
      C549NLI1815.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1815.c549Cert C549NLI1815.ctxC
      C549NLI1815.sStepC C549NLI1815.preC C549NLI1815.hstepC
      C549NLI1815.c549Check
      (hpre610_of_preC C549NLI1815.piLit C549NLI1815.preC fun _ => rfl)
      C549NLI1815.piSJet rfl (fun _ _ => rfl) ⟨(23774197288133 : Int), 249999999999⟩ ⟨(95096789152533 : Int), 999999999999⟩ ⟨(4872094307799 : Int), 62499999999⟩ ⟨(109590369378683 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1815.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 99-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 99) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1101.leafB j).mem x) :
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
  | ⟨j + 99, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1101
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
