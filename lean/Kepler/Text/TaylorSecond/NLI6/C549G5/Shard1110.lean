/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1110 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 92 G4 fleet leaves (`C549NLI1816`..
`C549NLI1907`, in `CoverTree1983.Shard1110.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1110
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1816
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1817
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1818
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1819
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1820
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1821
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1822
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1823
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1824
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1825
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1826
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1827
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1828
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1829
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1830
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1831
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1832
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1833
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1834
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1835
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1836
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1837
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1838
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1839
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1840
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1841
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1842
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1843
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1844
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1845
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1846
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1847
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1848
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1849
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1850
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1851
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1852
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1853
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1854
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1855
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1856
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1857
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1858
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1859
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1860
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1861
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1862
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1863
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1864
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1865
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1866
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1867
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1868
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1869
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1870
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1871
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1872
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1873
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1874
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1875
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1876
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1877
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1878
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1879
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1880
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1881
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1882
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1883
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1884
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1885
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1886
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1887
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1888
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1889
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1890
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1891
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1892
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1893
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1894
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1895
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1896
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1897
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1898
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1899
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1900
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1901
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1902
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1903
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1904
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1905
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1906
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1907

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1110

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1816` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1816.ctxC.D := hx
  have hsrc : (pnodes ⟨(711234740061 : Int), 9999999999⟩ ⟨(71123474006101 : Int), 999999999999⟩ ⟨(28746560255609 : Int), 499999999999⟩ ⟨(16506529863391 : Int), 199999999999⟩).map PNode6.src = C549NLI1816.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1816.c549Cert C549NLI1816.ctxC
      C549NLI1816.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1816.c549Cert C549NLI1816.ctxC
      C549NLI1816.sStepC C549NLI1816.preC C549NLI1816.hstepC
      C549NLI1816.c549Check
      (hpre610_of_preC C549NLI1816.piLit C549NLI1816.preC fun _ => rfl)
      C549NLI1816.piSJet rfl (fun _ _ => rfl) ⟨(711234740061 : Int), 9999999999⟩ ⟨(71123474006101 : Int), 999999999999⟩ ⟨(28746560255609 : Int), 499999999999⟩ ⟨(16506529863391 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1816.leaf_pos x hmem

/-- Leaf `1817` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1817.ctxC.D := hx
  have hsrc : (pnodes ⟨(73546259219453 : Int), 999999999999⟩ ⟨(36773129609727 : Int), 499999999999⟩ ⟨(29858882032563 : Int), 499999999999⟩ ⟨(10644756004581 : Int), 124999999999⟩).map PNode6.src = C549NLI1817.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1817.c549Cert C549NLI1817.ctxC
      C549NLI1817.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1817.c549Cert C549NLI1817.ctxC
      C549NLI1817.sStepC C549NLI1817.preC C549NLI1817.hstepC
      C549NLI1817.c549Check
      (hpre610_of_preC C549NLI1817.piLit C549NLI1817.preC fun _ => rfl)
      C549NLI1817.piSJet rfl (fun _ _ => rfl) ⟨(73546259219453 : Int), 999999999999⟩ ⟨(36773129609727 : Int), 499999999999⟩ ⟨(29858882032563 : Int), 499999999999⟩ ⟨(10644756004581 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1817.leaf_pos x hmem

/-- Leaf `1818` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1818.ctxC.D := hx
  have hsrc : (pnodes ⟨(73546259219453 : Int), 999999999999⟩ ⟨(36773129609727 : Int), 499999999999⟩ ⟨(7466443026729 : Int), 124999999999⟩ ⟨(10643547866681 : Int), 124999999999⟩).map PNode6.src = C549NLI1818.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1818.c549Cert C549NLI1818.ctxC
      C549NLI1818.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1818.c549Cert C549NLI1818.ctxC
      C549NLI1818.sStepC C549NLI1818.preC C549NLI1818.hstepC
      C549NLI1818.c549Check
      (hpre610_of_preC C549NLI1818.piLit C549NLI1818.preC fun _ => rfl)
      C549NLI1818.piSJet rfl (fun _ _ => rfl) ⟨(73546259219453 : Int), 999999999999⟩ ⟨(36773129609727 : Int), 499999999999⟩ ⟨(7466443026729 : Int), 124999999999⟩ ⟨(10643547866681 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1818.leaf_pos x hmem

/-- Leaf `1819` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1819.ctxC.D := hx
  have hsrc : (pnodes ⟨(38103549154411 : Int), 499999999999⟩ ⟨(76207098308823 : Int), 999999999999⟩ ⟨(7778073163319 : Int), 124999999999⟩ ⟨(21998784978847 : Int), 249999999999⟩).map PNode6.src = C549NLI1819.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1819.c549Cert C549NLI1819.ctxC
      C549NLI1819.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1819.c549Cert C549NLI1819.ctxC
      C549NLI1819.sStepC C549NLI1819.preC C549NLI1819.hstepC
      C549NLI1819.c549Check
      (hpre610_of_preC C549NLI1819.piLit C549NLI1819.preC fun _ => rfl)
      C549NLI1819.piSJet rfl (fun _ _ => rfl) ⟨(38103549154411 : Int), 499999999999⟩ ⟨(76207098308823 : Int), 999999999999⟩ ⟨(7778073163319 : Int), 124999999999⟩ ⟨(21998784978847 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1819.leaf_pos x hmem

/-- Leaf `1820` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1820.ctxC.D := hx
  have hsrc : (pnodes ⟨(3626216930501 : Int), 49999999999⟩ ⟨(72524338610021 : Int), 999999999999⟩ ⟨(58736426508193 : Int), 999999999999⟩ ⟨(16816172671199 : Int), 199999999999⟩).map PNode6.src = C549NLI1820.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1820.c549Cert C549NLI1820.ctxC
      C549NLI1820.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1820.c549Cert C549NLI1820.ctxC
      C549NLI1820.sStepC C549NLI1820.preC C549NLI1820.hstepC
      C549NLI1820.c549Check
      (hpre610_of_preC C549NLI1820.piLit C549NLI1820.preC fun _ => rfl)
      C549NLI1820.piSJet rfl (fun _ _ => rfl) ⟨(3626216930501 : Int), 49999999999⟩ ⟨(72524338610021 : Int), 999999999999⟩ ⟨(58736426508193 : Int), 999999999999⟩ ⟨(16816172671199 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1820.leaf_pos x hmem

/-- Leaf `1821` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1821.ctxC.D := hx
  have hsrc : (pnodes ⟨(15026555802139 : Int), 199999999999⟩ ⟨(9391597376337 : Int), 124999999999⟩ ⟨(7644932127857 : Int), 124999999999⟩ ⟨(86887224494799 : Int), 999999999999⟩).map PNode6.src = C549NLI1821.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1821.c549Cert C549NLI1821.ctxC
      C549NLI1821.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1821.c549Cert C549NLI1821.ctxC
      C549NLI1821.sStepC C549NLI1821.preC C549NLI1821.hstepC
      C549NLI1821.c549Check
      (hpre610_of_preC C549NLI1821.piLit C549NLI1821.preC fun _ => rfl)
      C549NLI1821.piSJet rfl (fun _ _ => rfl) ⟨(15026555802139 : Int), 199999999999⟩ ⟨(9391597376337 : Int), 124999999999⟩ ⟨(7644932127857 : Int), 124999999999⟩ ⟨(86887224494799 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1821.leaf_pos x hmem

/-- Leaf `1822` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1822.ctxC.D := hx
  have hsrc : (pnodes ⟨(15026555802139 : Int), 199999999999⟩ ⟨(9391597376337 : Int), 124999999999⟩ ⟨(6116335536257 : Int), 99999999999⟩ ⟨(4344224017167 : Int), 49999999999⟩).map PNode6.src = C549NLI1822.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1822.c549Cert C549NLI1822.ctxC
      C549NLI1822.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1822.c549Cert C549NLI1822.ctxC
      C549NLI1822.sStepC C549NLI1822.preC C549NLI1822.hstepC
      C549NLI1822.c549Check
      (hpre610_of_preC C549NLI1822.piLit C549NLI1822.preC fun _ => rfl)
      C549NLI1822.piSJet rfl (fun _ _ => rfl) ⟨(15026555802139 : Int), 199999999999⟩ ⟨(9391597376337 : Int), 124999999999⟩ ⟨(6116335536257 : Int), 99999999999⟩ ⟨(4344224017167 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1822.leaf_pos x hmem

/-- Leaf `1823` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1823.ctxC.D := hx
  have hsrc : (pnodes ⟨(77961882801251 : Int), 999999999999⟩ ⟨(19490470700313 : Int), 249999999999⟩ ⟨(31934287578731 : Int), 499999999999⟩ ⟨(89871660979353 : Int), 999999999999⟩).map PNode6.src = C549NLI1823.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1823.c549Cert C549NLI1823.ctxC
      C549NLI1823.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1823.c549Cert C549NLI1823.ctxC
      C549NLI1823.sStepC C549NLI1823.preC C549NLI1823.hstepC
      C549NLI1823.c549Check
      (hpre610_of_preC C549NLI1823.piLit C549NLI1823.preC fun _ => rfl)
      C549NLI1823.piSJet rfl (fun _ _ => rfl) ⟨(77961882801251 : Int), 999999999999⟩ ⟨(19490470700313 : Int), 249999999999⟩ ⟨(31934287578731 : Int), 499999999999⟩ ⟨(89871660979353 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1823.leaf_pos x hmem

/-- Leaf `1824` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1824.ctxC.D := hx
  have hsrc : (pnodes ⟨(7265895935013 : Int), 99999999999⟩ ⟨(72658959350131 : Int), 999999999999⟩ ⟨(1838721995011 : Int), 31249999999⟩ ⟨(84241371112727 : Int), 999999999999⟩).map PNode6.src = C549NLI1824.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1824.c549Cert C549NLI1824.ctxC
      C549NLI1824.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1824.c549Cert C549NLI1824.ctxC
      C549NLI1824.sStepC C549NLI1824.preC C549NLI1824.hstepC
      C549NLI1824.c549Check
      (hpre610_of_preC C549NLI1824.piLit C549NLI1824.preC fun _ => rfl)
      C549NLI1824.piSJet rfl (fun _ _ => rfl) ⟨(7265895935013 : Int), 99999999999⟩ ⟨(72658959350131 : Int), 999999999999⟩ ⟨(1838721995011 : Int), 31249999999⟩ ⟨(84241371112727 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1824.leaf_pos x hmem

/-- Leaf `1825` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1825.ctxC.D := hx
  have hsrc : (pnodes ⟨(74987803449023 : Int), 999999999999⟩ ⟨(1171684428891 : Int), 15624999999⟩ ⟨(60885303829853 : Int), 999999999999⟩ ⟨(86829264132349 : Int), 999999999999⟩).map PNode6.src = C549NLI1825.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1825.c549Cert C549NLI1825.ctxC
      C549NLI1825.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1825.c549Cert C549NLI1825.ctxC
      C549NLI1825.sStepC C549NLI1825.preC C549NLI1825.hstepC
      C549NLI1825.c549Check
      (hpre610_of_preC C549NLI1825.piLit C549NLI1825.preC fun _ => rfl)
      C549NLI1825.piSJet rfl (fun _ _ => rfl) ⟨(74987803449023 : Int), 999999999999⟩ ⟨(1171684428891 : Int), 15624999999⟩ ⟨(60885303829853 : Int), 999999999999⟩ ⟨(86829264132349 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1825.leaf_pos x hmem

/-- Leaf `1826` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1826.ctxC.D := hx
  have hsrc : (pnodes ⟨(1881199755501 : Int), 24999999999⟩ ⟨(75247990220041 : Int), 999999999999⟩ ⟨(61242877416759 : Int), 999999999999⟩ ⟨(10878469295777 : Int), 124999999999⟩).map PNode6.src = C549NLI1826.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1826.c549Cert C549NLI1826.ctxC
      C549NLI1826.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1826.c549Cert C549NLI1826.ctxC
      C549NLI1826.sStepC C549NLI1826.preC C549NLI1826.hstepC
      C549NLI1826.c549Check
      (hpre610_of_preC C549NLI1826.piLit C549NLI1826.preC fun _ => rfl)
      C549NLI1826.piSJet rfl (fun _ _ => rfl) ⟨(1881199755501 : Int), 24999999999⟩ ⟨(75247990220041 : Int), 999999999999⟩ ⟨(61242877416759 : Int), 999999999999⟩ ⟨(10878469295777 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1826.leaf_pos x hmem

/-- Leaf `1827` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1827.ctxC.D := hx
  have hsrc : (pnodes ⟨(19459108546663 : Int), 249999999999⟩ ⟨(77836434186653 : Int), 999999999999⟩ ⟨(63612478832481 : Int), 999999999999⟩ ⟨(44917907093311 : Int), 499999999999⟩).map PNode6.src = C549NLI1827.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1827.c549Cert C549NLI1827.ctxC
      C549NLI1827.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1827.c549Cert C549NLI1827.ctxC
      C549NLI1827.sStepC C549NLI1827.preC C549NLI1827.hstepC
      C549NLI1827.c549Check
      (hpre610_of_preC C549NLI1827.piLit C549NLI1827.preC fun _ => rfl)
      C549NLI1827.piSJet rfl (fun _ _ => rfl) ⟨(19459108546663 : Int), 249999999999⟩ ⟨(77836434186653 : Int), 999999999999⟩ ⟨(63612478832481 : Int), 999999999999⟩ ⟨(44917907093311 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1827.leaf_pos x hmem

/-- Leaf `1828` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1828.ctxC.D := hx
  have hsrc : (pnodes ⟨(74264437051249 : Int), 999999999999⟩ ⟨(59411549641 : Int), 799999999⟩ ⟨(7537849487231 : Int), 124999999999⟩ ⟨(85988290063127 : Int), 999999999999⟩).map PNode6.src = C549NLI1828.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1828.c549Cert C549NLI1828.ctxC
      C549NLI1828.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1828.c549Cert C549NLI1828.ctxC
      C549NLI1828.sStepC C549NLI1828.preC C549NLI1828.hstepC
      C549NLI1828.c549Check
      (hpre610_of_preC C549NLI1828.piLit C549NLI1828.preC fun _ => rfl)
      C549NLI1828.piSJet rfl (fun _ _ => rfl) ⟨(74264437051249 : Int), 999999999999⟩ ⟨(59411549641 : Int), 799999999⟩ ⟨(7537849487231 : Int), 124999999999⟩ ⟨(85988290063127 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1828.leaf_pos x hmem

/-- Leaf `1829` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1829.ctxC.D := hx
  have hsrc : (pnodes ⟨(38399681863429 : Int), 499999999999⟩ ⟨(76799363726859 : Int), 999999999999⟩ ⟨(7824065058549 : Int), 124999999999⟩ ⟨(88760694674583 : Int), 999999999999⟩).map PNode6.src = C549NLI1829.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1829.c549Cert C549NLI1829.ctxC
      C549NLI1829.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1829.c549Cert C549NLI1829.ctxC
      C549NLI1829.sStepC C549NLI1829.preC C549NLI1829.hstepC
      C549NLI1829.c549Check
      (hpre610_of_preC C549NLI1829.piLit C549NLI1829.preC fun _ => rfl)
      C549NLI1829.piSJet rfl (fun _ _ => rfl) ⟨(38399681863429 : Int), 499999999999⟩ ⟨(76799363726859 : Int), 999999999999⟩ ⟨(7824065058549 : Int), 124999999999⟩ ⟨(88760694674583 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1829.leaf_pos x hmem

/-- Leaf `1830` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1830.ctxC.D := hx
  have hsrc : (pnodes ⟨(76995812249403 : Int), 999999999999⟩ ⟨(19248953062351 : Int), 249999999999⟩ ⟨(3930064656731 : Int), 62499999999⟩ ⟨(11112131396539 : Int), 124999999999⟩).map PNode6.src = C549NLI1830.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1830.c549Cert C549NLI1830.ctxC
      C549NLI1830.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1830.c549Cert C549NLI1830.ctxC
      C549NLI1830.sStepC C549NLI1830.preC C549NLI1830.hstepC
      C549NLI1830.c549Check
      (hpre610_of_preC C549NLI1830.piLit C549NLI1830.preC fun _ => rfl)
      C549NLI1830.piSJet rfl (fun _ _ => rfl) ⟨(76995812249403 : Int), 999999999999⟩ ⟨(19248953062351 : Int), 249999999999⟩ ⟨(3930064656731 : Int), 62499999999⟩ ⟨(11112131396539 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1830.leaf_pos x hmem

/-- Leaf `1831` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1831.ctxC.D := hx
  have hsrc : (pnodes ⟨(9971596321497 : Int), 124999999999⟩ ⟨(79772770571977 : Int), 999999999999⟩ ⟨(32738922679441 : Int), 499999999999⟩ ⟨(45934849560591 : Int), 499999999999⟩).map PNode6.src = C549NLI1831.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1831.c549Cert C549NLI1831.ctxC
      C549NLI1831.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1831.c549Cert C549NLI1831.ctxC
      C549NLI1831.sStepC C549NLI1831.preC C549NLI1831.hstepC
      C549NLI1831.c549Check
      (hpre610_of_preC C549NLI1831.piLit C549NLI1831.preC fun _ => rfl)
      C549NLI1831.piSJet rfl (fun _ _ => rfl) ⟨(9971596321497 : Int), 124999999999⟩ ⟨(79772770571977 : Int), 999999999999⟩ ⟨(32738922679441 : Int), 499999999999⟩ ⟨(45934849560591 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1831.leaf_pos x hmem

/-- Leaf `1832` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1832.ctxC.D := hx
  have hsrc : (pnodes ⟨(9557838124703 : Int), 124999999999⟩ ⟨(611701639981 : Int), 7999999999⟩ ⟨(3111834986009 : Int), 49999999999⟩ ⟨(88428975562581 : Int), 999999999999⟩).map PNode6.src = C549NLI1832.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1832.c549Cert C549NLI1832.ctxC
      C549NLI1832.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1832.c549Cert C549NLI1832.ctxC
      C549NLI1832.sStepC C549NLI1832.preC C549NLI1832.hstepC
      C549NLI1832.c549Check
      (hpre610_of_preC C549NLI1832.piLit C549NLI1832.preC fun _ => rfl)
      C549NLI1832.piSJet rfl (fun _ _ => rfl) ⟨(9557838124703 : Int), 124999999999⟩ ⟨(611701639981 : Int), 7999999999⟩ ⟨(3111834986009 : Int), 49999999999⟩ ⟨(88428975562581 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1832.leaf_pos x hmem

/-- Leaf `1833` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1833.ctxC.D := hx
  have hsrc : (pnodes ⟨(15837454676809 : Int), 199999999999⟩ ⟨(39593636692023 : Int), 499999999999⟩ ⟨(8094622098447 : Int), 124999999999⟩ ⟨(9136619992827 : Int), 99999999999⟩).map PNode6.src = C549NLI1833.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1833.c549Cert C549NLI1833.ctxC
      C549NLI1833.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1833.c549Cert C549NLI1833.ctxC
      C549NLI1833.sStepC C549NLI1833.preC C549NLI1833.hstepC
      C549NLI1833.c549Check
      (hpre610_of_preC C549NLI1833.piLit C549NLI1833.preC fun _ => rfl)
      C549NLI1833.piSJet rfl (fun _ _ => rfl) ⟨(15837454676809 : Int), 199999999999⟩ ⟨(39593636692023 : Int), 499999999999⟩ ⟨(8094622098447 : Int), 124999999999⟩ ⟨(9136619992827 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1833.leaf_pos x hmem

/-- Leaf `1834` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1834.ctxC.D := hx
  have hsrc : (pnodes ⟨(1578269313193 : Int), 19999999999⟩ ⟨(78913465659651 : Int), 999999999999⟩ ⟨(32212694425573 : Int), 499999999999⟩ ⟨(11390812770203 : Int), 124999999999⟩).map PNode6.src = C549NLI1834.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1834.c549Cert C549NLI1834.ctxC
      C549NLI1834.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1834.c549Cert C549NLI1834.ctxC
      C549NLI1834.sStepC C549NLI1834.preC C549NLI1834.hstepC
      C549NLI1834.c549Check
      (hpre610_of_preC C549NLI1834.piLit C549NLI1834.preC fun _ => rfl)
      C549NLI1834.piSJet rfl (fun _ _ => rfl) ⟨(1578269313193 : Int), 19999999999⟩ ⟨(78913465659651 : Int), 999999999999⟩ ⟨(32212694425573 : Int), 499999999999⟩ ⟨(11390812770203 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1834.leaf_pos x hmem

/-- Leaf `1835` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1835.ctxC.D := hx
  have hsrc : (pnodes ⟨(16382244828477 : Int), 199999999999⟩ ⟨(40955612071193 : Int), 499999999999⟩ ⟨(67287111496303 : Int), 999999999999⟩ ⟨(23573478089121 : Int), 249999999999⟩).map PNode6.src = C549NLI1835.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1835.c549Cert C549NLI1835.ctxC
      C549NLI1835.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1835.c549Cert C549NLI1835.ctxC
      C549NLI1835.sStepC C549NLI1835.preC C549NLI1835.hstepC
      C549NLI1835.c549Check
      (hpre610_of_preC C549NLI1835.piLit C549NLI1835.preC fun _ => rfl)
      C549NLI1835.piSJet rfl (fun _ _ => rfl) ⟨(16382244828477 : Int), 199999999999⟩ ⟨(40955612071193 : Int), 499999999999⟩ ⟨(67287111496303 : Int), 999999999999⟩ ⟨(23573478089121 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1835.leaf_pos x hmem

/-- Leaf `1836` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1836.ctxC.D := hx
  have hsrc : (pnodes ⟨(78152230541877 : Int), 999999999999⟩ ⟨(39076115270939 : Int), 499999999999⟩ ⟨(12753755723379 : Int), 199999999999⟩ ⟨(90272283404437 : Int), 999999999999⟩).map PNode6.src = C549NLI1836.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1836.c549Cert C549NLI1836.ctxC
      C549NLI1836.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1836.c549Cert C549NLI1836.ctxC
      C549NLI1836.sStepC C549NLI1836.preC C549NLI1836.hstepC
      C549NLI1836.c549Check
      (hpre610_of_preC C549NLI1836.piLit C549NLI1836.preC fun _ => rfl)
      C549NLI1836.piSJet rfl (fun _ _ => rfl) ⟨(78152230541877 : Int), 999999999999⟩ ⟨(39076115270939 : Int), 499999999999⟩ ⟨(12753755723379 : Int), 199999999999⟩ ⟨(90272283404437 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1836.leaf_pos x hmem

/-- Leaf `1837` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1837.ctxC.D := hx
  have hsrc : (pnodes ⟨(81026595078367 : Int), 999999999999⟩ ⟨(2532081096199 : Int), 31249999999⟩ ⟨(16620542805037 : Int), 249999999999⟩ ⟨(93331340555263 : Int), 999999999999⟩).map PNode6.src = C549NLI1837.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1837.c549Cert C549NLI1837.ctxC
      C549NLI1837.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1837.c549Cert C549NLI1837.ctxC
      C549NLI1837.sStepC C549NLI1837.preC C549NLI1837.hstepC
      C549NLI1837.c549Check
      (hpre610_of_preC C549NLI1837.piLit C549NLI1837.preC fun _ => rfl)
      C549NLI1837.piSJet rfl (fun _ _ => rfl) ⟨(81026595078367 : Int), 999999999999⟩ ⟨(2532081096199 : Int), 31249999999⟩ ⟨(16620542805037 : Int), 249999999999⟩ ⟨(93331340555263 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1837.leaf_pos x hmem

/-- Leaf `1838` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1838.ctxC.D := hx
  have hsrc : (pnodes ⟨(40409931171423 : Int), 499999999999⟩ ⟨(80819862342847 : Int), 999999999999⟩ ⟨(66223754284113 : Int), 999999999999⟩ ⟨(46578199478809 : Int), 499999999999⟩).map PNode6.src = C549NLI1838.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1838.c549Cert C549NLI1838.ctxC
      C549NLI1838.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1838.c549Cert C549NLI1838.ctxC
      C549NLI1838.sStepC C549NLI1838.preC C549NLI1838.hstepC
      C549NLI1838.c549Check
      (hpre610_of_preC C549NLI1838.piLit C549NLI1838.preC fun _ => rfl)
      C549NLI1838.piSJet rfl (fun _ _ => rfl) ⟨(40409931171423 : Int), 499999999999⟩ ⟨(80819862342847 : Int), 999999999999⟩ ⟨(66223754284113 : Int), 999999999999⟩ ⟨(46578199478809 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1838.leaf_pos x hmem

/-- Leaf `1839` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1839.ctxC.D := hx
  have hsrc : (pnodes ⟨(41974464523329 : Int), 499999999999⟩ ⟨(83948929046659 : Int), 999999999999⟩ ⟨(69242939006817 : Int), 999999999999⟩ ⟨(24109464912483 : Int), 249999999999⟩).map PNode6.src = C549NLI1839.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1839.c549Cert C549NLI1839.ctxC
      C549NLI1839.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1839.c549Cert C549NLI1839.ctxC
      C549NLI1839.sStepC C549NLI1839.preC C549NLI1839.hstepC
      C549NLI1839.c549Check
      (hpre610_of_preC C549NLI1839.piLit C549NLI1839.preC fun _ => rfl)
      C549NLI1839.piSJet rfl (fun _ _ => rfl) ⟨(41974464523329 : Int), 499999999999⟩ ⟨(83948929046659 : Int), 999999999999⟩ ⟨(69242939006817 : Int), 999999999999⟩ ⟨(24109464912483 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1839.leaf_pos x hmem

/-- Leaf `1840` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1840.ctxC.D := hx
  have hsrc : (pnodes ⟨(78259188719979 : Int), 999999999999⟩ ⟨(3912959435999 : Int), 49999999999⟩ ⟨(63855324562871 : Int), 999999999999⟩ ⟨(90396342642769 : Int), 999999999999⟩).map PNode6.src = C549NLI1840.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1840.c549Cert C549NLI1840.ctxC
      C549NLI1840.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1840.c549Cert C549NLI1840.ctxC
      C549NLI1840.sStepC C549NLI1840.preC C549NLI1840.hstepC
      C549NLI1840.c549Check
      (hpre610_of_preC C549NLI1840.piLit C549NLI1840.preC fun _ => rfl)
      C549NLI1840.piSJet rfl (fun _ _ => rfl) ⟨(78259188719979 : Int), 999999999999⟩ ⟨(3912959435999 : Int), 49999999999⟩ ⟨(63855324562871 : Int), 999999999999⟩ ⟨(90396342642769 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1840.leaf_pos x hmem

/-- Leaf `1841` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1841.ctxC.D := hx
  have hsrc : (pnodes ⟨(20227027198897 : Int), 249999999999⟩ ⟨(80908108795589 : Int), 999999999999⟩ ⟨(13249215847553 : Int), 199999999999⟩ ⟨(93293628525111 : Int), 999999999999⟩).map PNode6.src = C549NLI1841.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1841.c549Cert C549NLI1841.ctxC
      C549NLI1841.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1841.c549Cert C549NLI1841.ctxC
      C549NLI1841.sStepC C549NLI1841.preC C549NLI1841.hstepC
      C549NLI1841.c549Check
      (hpre610_of_preC C549NLI1841.piLit C549NLI1841.preC fun _ => rfl)
      C549NLI1841.piSJet rfl (fun _ _ => rfl) ⟨(20227027198897 : Int), 249999999999⟩ ⟨(80908108795589 : Int), 999999999999⟩ ⟨(13249215847553 : Int), 199999999999⟩ ⟨(93293628525111 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1841.leaf_pos x hmem

/-- Leaf `1842` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1842.ctxC.D := hx
  have hsrc : (pnodes ⟨(20227027198897 : Int), 249999999999⟩ ⟨(80908108795589 : Int), 999999999999⟩ ⟨(16569261080921 : Int), 249999999999⟩ ⟨(93271633058899 : Int), 999999999999⟩).map PNode6.src = C549NLI1842.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1842.c549Cert C549NLI1842.ctxC
      C549NLI1842.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1842.c549Cert C549NLI1842.ctxC
      C549NLI1842.sStepC C549NLI1842.preC C549NLI1842.hstepC
      C549NLI1842.c549Check
      (hpre610_of_preC C549NLI1842.piLit C549NLI1842.preC fun _ => rfl)
      C549NLI1842.piSJet rfl (fun _ _ => rfl) ⟨(20227027198897 : Int), 249999999999⟩ ⟨(80908108795589 : Int), 999999999999⟩ ⟨(16569261080921 : Int), 249999999999⟩ ⟨(93271633058899 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1842.leaf_pos x hmem

/-- Leaf `1843` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1843.ctxC.D := hx
  have hsrc : (pnodes ⟨(83849229022349 : Int), 999999999999⟩ ⟨(1676984580447 : Int), 19999999999⟩ ⟨(69031503281483 : Int), 999999999999⟩ ⟨(48207981626447 : Int), 499999999999⟩).map PNode6.src = C549NLI1843.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1843.c549Cert C549NLI1843.ctxC
      C549NLI1843.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1843.c549Cert C549NLI1843.ctxC
      C549NLI1843.sStepC C549NLI1843.preC C549NLI1843.hstepC
      C549NLI1843.c549Check
      (hpre610_of_preC C549NLI1843.piLit C549NLI1843.preC fun _ => rfl)
      C549NLI1843.piSJet rfl (fun _ _ => rfl) ⟨(83849229022349 : Int), 999999999999⟩ ⟨(1676984580447 : Int), 19999999999⟩ ⟨(69031503281483 : Int), 999999999999⟩ ⟨(48207981626447 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1843.leaf_pos x hmem

/-- Leaf `1844` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1844.ctxC.D := hx
  have hsrc : (pnodes ⟨(80150487113031 : Int), 999999999999⟩ ⟨(10018810889129 : Int), 124999999999⟩ ⟨(2051302616789 : Int), 31249999999⟩ ⟨(23102178637863 : Int), 249999999999⟩).map PNode6.src = C549NLI1844.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1844.c549Cert C549NLI1844.ctxC
      C549NLI1844.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1844.c549Cert C549NLI1844.ctxC
      C549NLI1844.sStepC C549NLI1844.preC C549NLI1844.hstepC
      C549NLI1844.c549Check
      (hpre610_of_preC C549NLI1844.piLit C549NLI1844.preC fun _ => rfl)
      C549NLI1844.piSJet rfl (fun _ _ => rfl) ⟨(80150487113031 : Int), 999999999999⟩ ⟨(10018810889129 : Int), 124999999999⟩ ⟨(2051302616789 : Int), 31249999999⟩ ⟨(23102178637863 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1844.leaf_pos x hmem

/-- Leaf `1845` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1845.ctxC.D := hx
  have hsrc : (pnodes ⟨(41485226636887 : Int), 499999999999⟩ ⟨(3318818130951 : Int), 39999999999⟩ ⟨(13649777419239 : Int), 199999999999⟩ ⟨(23861948845183 : Int), 249999999999⟩).map PNode6.src = C549NLI1845.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1845.c549Cert C549NLI1845.ctxC
      C549NLI1845.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1845.c549Cert C549NLI1845.ctxC
      C549NLI1845.sStepC C549NLI1845.preC C549NLI1845.hstepC
      C549NLI1845.c549Check
      (hpre610_of_preC C549NLI1845.piLit C549NLI1845.preC fun _ => rfl)
      C549NLI1845.piSJet rfl (fun _ _ => rfl) ⟨(41485226636887 : Int), 499999999999⟩ ⟨(3318818130951 : Int), 39999999999⟩ ⟨(13649777419239 : Int), 199999999999⟩ ⟨(23861948845183 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1845.leaf_pos x hmem

/-- Leaf `1846` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1846.ctxC.D := hx
  have hsrc : (pnodes ⟨(84606348451847 : Int), 999999999999⟩ ⟨(10575793556481 : Int), 124999999999⟩ ⟨(66707782216939 : Int), 999999999999⟩ ⟨(99330459519767 : Int), 999999999999⟩).map PNode6.src = C549NLI1846.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1846.c549Cert C549NLI1846.ctxC
      C549NLI1846.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1846.c549Cert C549NLI1846.ctxC
      C549NLI1846.sStepC C549NLI1846.preC C549NLI1846.hstepC
      C549NLI1846.c549Check
      (hpre610_of_preC C549NLI1846.piLit C549NLI1846.preC fun _ => rfl)
      C549NLI1846.piSJet rfl (fun _ _ => rfl) ⟨(84606348451847 : Int), 999999999999⟩ ⟨(10575793556481 : Int), 124999999999⟩ ⟨(66707782216939 : Int), 999999999999⟩ ⟨(99330459519767 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1846.leaf_pos x hmem

/-- Leaf `1847` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1847.ctxC.D := hx
  have hsrc : (pnodes ⟨(14891792250477 : Int), 199999999999⟩ ⟨(37229480626193 : Int), 499999999999⟩ ⟨(15326596805193 : Int), 249999999999⟩ ⟨(85614255282081 : Int), 999999999999⟩).map PNode6.src = C549NLI1847.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1847.c549Cert C549NLI1847.ctxC
      C549NLI1847.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1847.c549Cert C549NLI1847.ctxC
      C549NLI1847.sStepC C549NLI1847.preC C549NLI1847.hstepC
      C549NLI1847.c549Check
      (hpre610_of_preC C549NLI1847.piLit C549NLI1847.preC fun _ => rfl)
      C549NLI1847.piSJet rfl (fun _ _ => rfl) ⟨(14891792250477 : Int), 199999999999⟩ ⟨(37229480626193 : Int), 499999999999⟩ ⟨(15326596805193 : Int), 249999999999⟩ ⟨(85614255282081 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1847.leaf_pos x hmem

/-- Leaf `1848` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1848.ctxC.D := hx
  have hsrc : (pnodes ⟨(77427454179587 : Int), 999999999999⟩ ⟨(19356863544897 : Int), 249999999999⟩ ⟨(64122147709017 : Int), 999999999999⟩ ⟨(88760190934039 : Int), 999999999999⟩).map PNode6.src = C549NLI1848.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1848.c549Cert C549NLI1848.ctxC
      C549NLI1848.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1848.c549Cert C549NLI1848.ctxC
      C549NLI1848.sStepC C549NLI1848.preC C549NLI1848.hstepC
      C549NLI1848.c549Check
      (hpre610_of_preC C549NLI1848.piLit C549NLI1848.preC fun _ => rfl)
      C549NLI1848.piSJet rfl (fun _ _ => rfl) ⟨(77427454179587 : Int), 999999999999⟩ ⟨(19356863544897 : Int), 249999999999⟩ ⟨(64122147709017 : Int), 999999999999⟩ ⟨(88760190934039 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1848.leaf_pos x hmem

/-- Leaf `1849` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1849.ctxC.D := hx
  have hsrc : (pnodes ⟨(79058961183567 : Int), 999999999999⟩ ⟨(4941185073973 : Int), 62499999999⟩ ⟨(7836720572719 : Int), 124999999999⟩ ⟨(46287499849899 : Int), 499999999999⟩).map PNode6.src = C549NLI1849.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1849.c549Cert C549NLI1849.ctxC
      C549NLI1849.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1849.c549Cert C549NLI1849.ctxC
      C549NLI1849.sStepC C549NLI1849.preC C549NLI1849.hstepC
      C549NLI1849.c549Check
      (hpre610_of_preC C549NLI1849.piLit C549NLI1849.preC fun _ => rfl)
      C549NLI1849.piSJet rfl (fun _ _ => rfl) ⟨(79058961183567 : Int), 999999999999⟩ ⟨(4941185073973 : Int), 62499999999⟩ ⟨(7836720572719 : Int), 124999999999⟩ ⟨(46287499849899 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1849.leaf_pos x hmem

/-- Leaf `1850` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1850.ctxC.D := hx
  have hsrc : (pnodes ⟨(37781814154117 : Int), 499999999999⟩ ⟨(15112725661647 : Int), 199999999999⟩ ⟨(62264558157933 : Int), 999999999999⟩ ⟨(86849574803839 : Int), 999999999999⟩).map PNode6.src = C549NLI1850.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1850.c549Cert C549NLI1850.ctxC
      C549NLI1850.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1850.c549Cert C549NLI1850.ctxC
      C549NLI1850.sStepC C549NLI1850.preC C549NLI1850.hstepC
      C549NLI1850.c549Check
      (hpre610_of_preC C549NLI1850.piLit C549NLI1850.preC fun _ => rfl)
      C549NLI1850.piSJet rfl (fun _ _ => rfl) ⟨(37781814154117 : Int), 499999999999⟩ ⟨(15112725661647 : Int), 199999999999⟩ ⟨(62264558157933 : Int), 999999999999⟩ ⟨(86849574803839 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1850.leaf_pos x hmem

/-- Leaf `1851` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1851.ctxC.D := hx
  have hsrc : (pnodes ⟨(19691786524739 : Int), 249999999999⟩ ⟨(78767146098957 : Int), 999999999999⟩ ⟨(104510311153 : Int), 1599999999⟩ ⟨(90232821647071 : Int), 999999999999⟩).map PNode6.src = C549NLI1851.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1851.c549Cert C549NLI1851.ctxC
      C549NLI1851.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1851.c549Cert C549NLI1851.ctxC
      C549NLI1851.sStepC C549NLI1851.preC C549NLI1851.hstepC
      C549NLI1851.c549Check
      (hpre610_of_preC C549NLI1851.piLit C549NLI1851.preC fun _ => rfl)
      C549NLI1851.piSJet rfl (fun _ _ => rfl) ⟨(19691786524739 : Int), 249999999999⟩ ⟨(78767146098957 : Int), 999999999999⟩ ⟨(104510311153 : Int), 1599999999⟩ ⟨(90232821647071 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1851.leaf_pos x hmem

/-- Leaf `1852` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1852.ctxC.D := hx
  have hsrc : (pnodes ⟨(16101348767141 : Int), 199999999999⟩ ⟨(40253371917853 : Int), 499999999999⟩ ⟨(6386101264697 : Int), 99999999999⟩ ⟨(23564330392777 : Int), 249999999999⟩).map PNode6.src = C549NLI1852.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1852.c549Cert C549NLI1852.ctxC
      C549NLI1852.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1852.c549Cert C549NLI1852.ctxC
      C549NLI1852.sStepC C549NLI1852.preC C549NLI1852.hstepC
      C549NLI1852.c549Check
      (hpre610_of_preC C549NLI1852.piLit C549NLI1852.preC fun _ => rfl)
      C549NLI1852.piSJet rfl (fun _ _ => rfl) ⟨(16101348767141 : Int), 199999999999⟩ ⟨(40253371917853 : Int), 499999999999⟩ ⟨(6386101264697 : Int), 99999999999⟩ ⟨(23564330392777 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1852.leaf_pos x hmem

/-- Leaf `1853` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1853.ctxC.D := hx
  have hsrc : (pnodes ⟨(152705948353 : Int), 1999999999⟩ ⟨(76352974176501 : Int), 999999999999⟩ ⟨(7879957899921 : Int), 124999999999⟩ ⟨(21916823154407 : Int), 249999999999⟩).map PNode6.src = C549NLI1853.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1853.c549Cert C549NLI1853.ctxC
      C549NLI1853.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1853.c549Cert C549NLI1853.ctxC
      C549NLI1853.sStepC C549NLI1853.preC C549NLI1853.hstepC
      C549NLI1853.c549Check
      (hpre610_of_preC C549NLI1853.piLit C549NLI1853.preC fun _ => rfl)
      C549NLI1853.piSJet rfl (fun _ _ => rfl) ⟨(152705948353 : Int), 1999999999⟩ ⟨(76352974176501 : Int), 999999999999⟩ ⟨(7879957899921 : Int), 124999999999⟩ ⟨(21916823154407 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1853.leaf_pos x hmem

/-- Leaf `1854` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1854.ctxC.D := hx
  have hsrc : (pnodes ⟨(39632277086621 : Int), 499999999999⟩ ⟨(79264554173243 : Int), 999999999999⟩ ⟨(32875037106961 : Int), 499999999999⟩ ⟨(5674320869823 : Int), 62499999999⟩).map PNode6.src = C549NLI1854.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1854.c549Cert C549NLI1854.ctxC
      C549NLI1854.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1854.c549Cert C549NLI1854.ctxC
      C549NLI1854.sStepC C549NLI1854.preC C549NLI1854.hstepC
      C549NLI1854.c549Check
      (hpre610_of_preC C549NLI1854.piLit C549NLI1854.preC fun _ => rfl)
      C549NLI1854.piSJet rfl (fun _ _ => rfl) ⟨(39632277086621 : Int), 499999999999⟩ ⟨(79264554173243 : Int), 999999999999⟩ ⟨(32875037106961 : Int), 499999999999⟩ ⟨(5674320869823 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1854.leaf_pos x hmem

/-- Leaf `1855` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1855.ctxC.D := hx
  have hsrc : (pnodes ⟨(81072987681139 : Int), 999999999999⟩ ⟨(4053649384057 : Int), 49999999999⟩ ⟨(16136600306241 : Int), 249999999999⟩ ⟨(94759805571763 : Int), 999999999999⟩).map PNode6.src = C549NLI1855.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1855.c549Cert C549NLI1855.ctxC
      C549NLI1855.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1855.c549Cert C549NLI1855.ctxC
      C549NLI1855.sStepC C549NLI1855.preC C549NLI1855.hstepC
      C549NLI1855.c549Check
      (hpre610_of_preC C549NLI1855.piLit C549NLI1855.preC fun _ => rfl)
      C549NLI1855.piSJet rfl (fun _ _ => rfl) ⟨(81072987681139 : Int), 999999999999⟩ ⟨(4053649384057 : Int), 49999999999⟩ ⟨(16136600306241 : Int), 249999999999⟩ ⟨(94759805571763 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1855.leaf_pos x hmem

/-- Leaf `1856` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1856.ctxC.D := hx
  have hsrc : (pnodes ⟨(7771119166143 : Int), 99999999999⟩ ⟨(77711191661431 : Int), 999999999999⟩ ⟨(64256624687493 : Int), 999999999999⟩ ⟨(17831595332611 : Int), 199999999999⟩).map PNode6.src = C549NLI1856.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1856.c549Cert C549NLI1856.ctxC
      C549NLI1856.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1856.c549Cert C549NLI1856.ctxC
      C549NLI1856.sStepC C549NLI1856.preC C549NLI1856.hstepC
      C549NLI1856.c549Check
      (hpre610_of_preC C549NLI1856.piLit C549NLI1856.preC fun _ => rfl)
      C549NLI1856.piSJet rfl (fun _ _ => rfl) ⟨(7771119166143 : Int), 99999999999⟩ ⟨(77711191661431 : Int), 999999999999⟩ ⟨(64256624687493 : Int), 999999999999⟩ ⟨(17831595332611 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1856.leaf_pos x hmem

/-- Leaf `1857` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1857.ctxC.D := hx
  have hsrc : (pnodes ⟨(80870811107111 : Int), 999999999999⟩ ⟨(10108851388389 : Int), 124999999999⟩ ⟨(2689617412989 : Int), 39999999999⟩ ⟨(46257161703853 : Int), 499999999999⟩).map PNode6.src = C549NLI1857.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1857.c549Cert C549NLI1857.ctxC
      C549NLI1857.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1857.c549Cert C549NLI1857.ctxC
      C549NLI1857.sStepC C549NLI1857.preC C549NLI1857.hstepC
      C549NLI1857.c549Check
      (hpre610_of_preC C549NLI1857.piLit C549NLI1857.preC fun _ => rfl)
      C549NLI1857.piSJet rfl (fun _ _ => rfl) ⟨(80870811107111 : Int), 999999999999⟩ ⟨(10108851388389 : Int), 124999999999⟩ ⟨(2689617412989 : Int), 39999999999⟩ ⟨(46257161703853 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1857.leaf_pos x hmem

/-- Leaf `1858` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1858.ctxC.D := hx
  have hsrc : (pnodes ⟨(41367723801089 : Int), 499999999999⟩ ⟨(82735447602179 : Int), 999999999999⟩ ⟨(65923997519101 : Int), 999999999999⟩ ⟨(24166525312619 : Int), 249999999999⟩).map PNode6.src = C549NLI1858.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1858.c549Cert C549NLI1858.ctxC
      C549NLI1858.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1858.c549Cert C549NLI1858.ctxC
      C549NLI1858.sStepC C549NLI1858.preC C549NLI1858.hstepC
      C549NLI1858.c549Check
      (hpre610_of_preC C549NLI1858.piLit C549NLI1858.preC fun _ => rfl)
      C549NLI1858.piSJet rfl (fun _ _ => rfl) ⟨(41367723801089 : Int), 499999999999⟩ ⟨(82735447602179 : Int), 999999999999⟩ ⟨(65923997519101 : Int), 999999999999⟩ ⟨(24166525312619 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1858.leaf_pos x hmem

/-- Leaf `1859` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1859.ctxC.D := hx
  have hsrc : (pnodes ⟨(82068218060931 : Int), 999999999999⟩ ⟨(20517054515233 : Int), 249999999999⟩ ⟨(16284198362887 : Int), 249999999999⟩ ⟨(96060309026381 : Int), 999999999999⟩).map PNode6.src = C549NLI1859.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1859.c549Cert C549NLI1859.ctxC
      C549NLI1859.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1859.c549Cert C549NLI1859.ctxC
      C549NLI1859.sStepC C549NLI1859.preC C549NLI1859.hstepC
      C549NLI1859.c549Check
      (hpre610_of_preC C549NLI1859.piLit C549NLI1859.preC fun _ => rfl)
      C549NLI1859.piSJet rfl (fun _ _ => rfl) ⟨(82068218060931 : Int), 999999999999⟩ ⟨(20517054515233 : Int), 249999999999⟩ ⟨(16284198362887 : Int), 249999999999⟩ ⟨(96060309026381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1859.leaf_pos x hmem

/-- Leaf `1860` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1860.ctxC.D := hx
  have hsrc : (pnodes ⟨(85211904342427 : Int), 999999999999⟩ ⟨(21302976085607 : Int), 249999999999⟩ ⟨(13614865740351 : Int), 199999999999⟩ ⟨(19887707816771 : Int), 199999999999⟩).map PNode6.src = C549NLI1860.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1860.c549Cert C549NLI1860.ctxC
      C549NLI1860.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1860.c549Cert C549NLI1860.ctxC
      C549NLI1860.sStepC C549NLI1860.preC C549NLI1860.hstepC
      C549NLI1860.c549Check
      (hpre610_of_preC C549NLI1860.piLit C549NLI1860.preC fun _ => rfl)
      C549NLI1860.piSJet rfl (fun _ _ => rfl) ⟨(85211904342427 : Int), 999999999999⟩ ⟨(21302976085607 : Int), 249999999999⟩ ⟨(13614865740351 : Int), 199999999999⟩ ⟨(19887707816771 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1860.leaf_pos x hmem

/-- Leaf `1861` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1861.ctxC.D := hx
  have hsrc : (pnodes ⟨(81779425086289 : Int), 999999999999⟩ ⟨(8177942508629 : Int), 99999999999⟩ ⟨(6795423524403 : Int), 99999999999⟩ ⟨(93584029873089 : Int), 999999999999⟩).map PNode6.src = C549NLI1861.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1861.c549Cert C549NLI1861.ctxC
      C549NLI1861.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1861.c549Cert C549NLI1861.ctxC
      C549NLI1861.sStepC C549NLI1861.preC C549NLI1861.hstepC
      C549NLI1861.c549Check
      (hpre610_of_preC C549NLI1861.piLit C549NLI1861.preC fun _ => rfl)
      C549NLI1861.piSJet rfl (fun _ _ => rfl) ⟨(81779425086289 : Int), 999999999999⟩ ⟨(8177942508629 : Int), 99999999999⟩ ⟨(6795423524403 : Int), 99999999999⟩ ⟨(93584029873089 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1861.leaf_pos x hmem

/-- Leaf `1862` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1862.ctxC.D := hx
  have hsrc : (pnodes ⟨(85243161575591 : Int), 999999999999⟩ ⟨(10655395196949 : Int), 124999999999⟩ ⟨(17820358287157 : Int), 249999999999⟩ ⟨(3038128548503 : Int), 31249999999⟩).map PNode6.src = C549NLI1862.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1862.c549Cert C549NLI1862.ctxC
      C549NLI1862.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1862.c549Cert C549NLI1862.ctxC
      C549NLI1862.sStepC C549NLI1862.preC C549NLI1862.hstepC
      C549NLI1862.c549Check
      (hpre610_of_preC C549NLI1862.piLit C549NLI1862.preC fun _ => rfl)
      C549NLI1862.piSJet rfl (fun _ _ => rfl) ⟨(85243161575591 : Int), 999999999999⟩ ⟨(10655395196949 : Int), 124999999999⟩ ⟨(17820358287157 : Int), 249999999999⟩ ⟨(3038128548503 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1862.leaf_pos x hmem

/-- Leaf `1863` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1863.ctxC.D := hx
  have hsrc : (pnodes ⟨(86991768833279 : Int), 999999999999⟩ ⟨(67962319401 : Int), 781249999⟩ ⟨(69626897078089 : Int), 999999999999⟩ ⟨(101425987265409 : Int), 999999999999⟩).map PNode6.src = C549NLI1863.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1863.c549Cert C549NLI1863.ctxC
      C549NLI1863.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1863.c549Cert C549NLI1863.ctxC
      C549NLI1863.sStepC C549NLI1863.preC C549NLI1863.hstepC
      C549NLI1863.c549Check
      (hpre610_of_preC C549NLI1863.piLit C549NLI1863.preC fun _ => rfl)
      C549NLI1863.piSJet rfl (fun _ _ => rfl) ⟨(86991768833279 : Int), 999999999999⟩ ⟨(67962319401 : Int), 781249999⟩ ⟨(69626897078089 : Int), 999999999999⟩ ⟨(101425987265409 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1863.leaf_pos x hmem

/-- Leaf `1864` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1864.ctxC.D := hx
  have hsrc : (pnodes ⟨(84143126284957 : Int), 999999999999⟩ ⟨(42071563142479 : Int), 499999999999⟩ ⟨(33534529109447 : Int), 499999999999⟩ ⟨(24573706516879 : Int), 249999999999⟩).map PNode6.src = C549NLI1864.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1864.c549Cert C549NLI1864.ctxC
      C549NLI1864.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1864.c549Cert C549NLI1864.ctxC
      C549NLI1864.sStepC C549NLI1864.preC C549NLI1864.hstepC
      C549NLI1864.c549Check
      (hpre610_of_preC C549NLI1864.piLit C549NLI1864.preC fun _ => rfl)
      C549NLI1864.piSJet rfl (fun _ _ => rfl) ⟨(84143126284957 : Int), 999999999999⟩ ⟨(42071563142479 : Int), 499999999999⟩ ⟨(33534529109447 : Int), 499999999999⟩ ⟨(24573706516879 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1864.leaf_pos x hmem

/-- Leaf `1865` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1865.ctxC.D := hx
  have hsrc : (pnodes ⟨(87459882978171 : Int), 999999999999⟩ ⟨(21864970744543 : Int), 249999999999⟩ ⟨(35093031818349 : Int), 499999999999⟩ ⟨(25461218956847 : Int), 249999999999⟩).map PNode6.src = C549NLI1865.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1865.c549Cert C549NLI1865.ctxC
      C549NLI1865.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1865.c549Cert C549NLI1865.ctxC
      C549NLI1865.sStepC C549NLI1865.preC C549NLI1865.hstepC
      C549NLI1865.c549Check
      (hpre610_of_preC C549NLI1865.piLit C549NLI1865.preC fun _ => rfl)
      C549NLI1865.piSJet rfl (fun _ _ => rfl) ⟨(87459882978171 : Int), 999999999999⟩ ⟨(21864970744543 : Int), 249999999999⟩ ⟨(35093031818349 : Int), 499999999999⟩ ⟨(25461218956847 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1865.leaf_pos x hmem

/-- Leaf `1866` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1866.ctxC.D := hx
  have hsrc : (pnodes ⟨(85930828829993 : Int), 999999999999⟩ ⟨(42965414414997 : Int), 499999999999⟩ ⟨(68605081165081 : Int), 999999999999⟩ ⟨(25076828852987 : Int), 249999999999⟩).map PNode6.src = C549NLI1866.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1866.c549Cert C549NLI1866.ctxC
      C549NLI1866.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1866.c549Cert C549NLI1866.ctxC
      C549NLI1866.sStepC C549NLI1866.preC C549NLI1866.hstepC
      C549NLI1866.c549Check
      (hpre610_of_preC C549NLI1866.piLit C549NLI1866.preC fun _ => rfl)
      C549NLI1866.piSJet rfl (fun _ _ => rfl) ⟨(85930828829993 : Int), 999999999999⟩ ⟨(42965414414997 : Int), 499999999999⟩ ⟨(68605081165081 : Int), 999999999999⟩ ⟨(25076828852987 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1866.leaf_pos x hmem

/-- Leaf `1867` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1867.ctxC.D := hx
  have hsrc : (pnodes ⟨(89450975947131 : Int), 999999999999⟩ ⟨(22362743986783 : Int), 249999999999⟩ ⟨(71940482184847 : Int), 999999999999⟩ ⟨(2081107514647 : Int), 19999999999⟩).map PNode6.src = C549NLI1867.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1867.c549Cert C549NLI1867.ctxC
      C549NLI1867.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1867.c549Cert C549NLI1867.ctxC
      C549NLI1867.sStepC C549NLI1867.preC C549NLI1867.hstepC
      C549NLI1867.c549Check
      (hpre610_of_preC C549NLI1867.piLit C549NLI1867.preC fun _ => rfl)
      C549NLI1867.piSJet rfl (fun _ _ => rfl) ⟨(89450975947131 : Int), 999999999999⟩ ⟨(22362743986783 : Int), 249999999999⟩ ⟨(71940482184847 : Int), 999999999999⟩ ⟨(2081107514647 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1867.leaf_pos x hmem

/-- Leaf `1868` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1868.ctxC.D := hx
  have hsrc : (pnodes ⟨(75345463951629 : Int), 999999999999⟩ ⟨(7534546395163 : Int), 99999999999⟩ ⟨(61206276451203 : Int), 999999999999⟩ ⟨(17444391189321 : Int), 199999999999⟩).map PNode6.src = C549NLI1868.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1868.c549Cert C549NLI1868.ctxC
      C549NLI1868.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1868.c549Cert C549NLI1868.ctxC
      C549NLI1868.sStepC C549NLI1868.preC C549NLI1868.hstepC
      C549NLI1868.c549Check
      (hpre610_of_preC C549NLI1868.piLit C549NLI1868.preC fun _ => rfl)
      C549NLI1868.piSJet rfl (fun _ _ => rfl) ⟨(75345463951629 : Int), 999999999999⟩ ⟨(7534546395163 : Int), 99999999999⟩ ⟨(61206276451203 : Int), 999999999999⟩ ⟨(17444391189321 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1868.leaf_pos x hmem

/-- Leaf `1869` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1869.ctxC.D := hx
  have hsrc : (pnodes ⟨(76565061440777 : Int), 999999999999⟩ ⟨(38282530720389 : Int), 499999999999⟩ ⟨(62062649194273 : Int), 999999999999⟩ ⟨(44363962970661 : Int), 499999999999⟩).map PNode6.src = C549NLI1869.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1869.c549Cert C549NLI1869.ctxC
      C549NLI1869.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1869.c549Cert C549NLI1869.ctxC
      C549NLI1869.sStepC C549NLI1869.preC C549NLI1869.hstepC
      C549NLI1869.c549Check
      (hpre610_of_preC C549NLI1869.piLit C549NLI1869.preC fun _ => rfl)
      C549NLI1869.piSJet rfl (fun _ _ => rfl) ⟨(76565061440777 : Int), 999999999999⟩ ⟨(38282530720389 : Int), 499999999999⟩ ⟨(62062649194273 : Int), 999999999999⟩ ⟨(44363962970661 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1869.leaf_pos x hmem

/-- Leaf `1870` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1870.ctxC.D := hx
  have hsrc : (pnodes ⟨(79058961183567 : Int), 999999999999⟩ ⟨(4941185073973 : Int), 62499999999⟩ ⟨(7836720572719 : Int), 124999999999⟩ ⟨(46287499849899 : Int), 499999999999⟩).map PNode6.src = C549NLI1870.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1870.c549Cert C549NLI1870.ctxC
      C549NLI1870.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1870.c549Cert C549NLI1870.ctxC
      C549NLI1870.sStepC C549NLI1870.preC C549NLI1870.hstepC
      C549NLI1870.c549Check
      (hpre610_of_preC C549NLI1870.piLit C549NLI1870.preC fun _ => rfl)
      C549NLI1870.piSJet rfl (fun _ _ => rfl) ⟨(79058961183567 : Int), 999999999999⟩ ⟨(4941185073973 : Int), 62499999999⟩ ⟨(7836720572719 : Int), 124999999999⟩ ⟨(46287499849899 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1870.leaf_pos x hmem

/-- Leaf `1871` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1871.ctxC.D := hx
  have hsrc : (pnodes ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(62871391233349 : Int), 999999999999⟩ ⟨(89118644037523 : Int), 999999999999⟩).map PNode6.src = C549NLI1871.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1871.c549Cert C549NLI1871.ctxC
      C549NLI1871.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1871.c549Cert C549NLI1871.ctxC
      C549NLI1871.sStepC C549NLI1871.preC C549NLI1871.hstepC
      C549NLI1871.c549Check
      (hpre610_of_preC C549NLI1871.piLit C549NLI1871.preC fun _ => rfl)
      C549NLI1871.piSJet rfl (fun _ _ => rfl) ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(62871391233349 : Int), 999999999999⟩ ⟨(89118644037523 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1871.leaf_pos x hmem

/-- Leaf `1872` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1872.ctxC.D := hx
  have hsrc : (pnodes ⟨(39266375791719 : Int), 499999999999⟩ ⟨(78532751583439 : Int), 999999999999⟩ ⟨(63965947575451 : Int), 999999999999⟩ ⟨(45395880025909 : Int), 499999999999⟩).map PNode6.src = C549NLI1872.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1872.c549Cert C549NLI1872.ctxC
      C549NLI1872.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1872.c549Cert C549NLI1872.ctxC
      C549NLI1872.sStepC C549NLI1872.preC C549NLI1872.hstepC
      C549NLI1872.c549Check
      (hpre610_of_preC C549NLI1872.piLit C549NLI1872.preC fun _ => rfl)
      C549NLI1872.piSJet rfl (fun _ _ => rfl) ⟨(39266375791719 : Int), 499999999999⟩ ⟨(78532751583439 : Int), 999999999999⟩ ⟨(63965947575451 : Int), 999999999999⟩ ⟨(45395880025909 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1872.leaf_pos x hmem

/-- Leaf `1873` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1873.ctxC.D := hx
  have hsrc : (pnodes ⟨(81072987681139 : Int), 999999999999⟩ ⟨(4053649384057 : Int), 49999999999⟩ ⟨(16136600306241 : Int), 249999999999⟩ ⟨(94759805571763 : Int), 999999999999⟩).map PNode6.src = C549NLI1873.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1873.c549Cert C549NLI1873.ctxC
      C549NLI1873.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1873.c549Cert C549NLI1873.ctxC
      C549NLI1873.sStepC C549NLI1873.preC C549NLI1873.hstepC
      C549NLI1873.c549Check
      (hpre610_of_preC C549NLI1873.piLit C549NLI1873.preC fun _ => rfl)
      C549NLI1873.piSJet rfl (fun _ _ => rfl) ⟨(81072987681139 : Int), 999999999999⟩ ⟨(4053649384057 : Int), 49999999999⟩ ⟨(16136600306241 : Int), 249999999999⟩ ⟨(94759805571763 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1873.leaf_pos x hmem

/-- Leaf `1874` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1874.ctxC.D := hx
  have hsrc : (pnodes ⟨(38325981493813 : Int), 499999999999⟩ ⟨(76651962987627 : Int), 999999999999⟩ ⟨(248806708303 : Int), 3999999999⟩ ⟨(8878061854187 : Int), 99999999999⟩).map PNode6.src = C549NLI1874.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1874.c549Cert C549NLI1874.ctxC
      C549NLI1874.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1874.c549Cert C549NLI1874.ctxC
      C549NLI1874.sStepC C549NLI1874.preC C549NLI1874.hstepC
      C549NLI1874.c549Check
      (hpre610_of_preC C549NLI1874.piLit C549NLI1874.preC fun _ => rfl)
      C549NLI1874.piSJet rfl (fun _ _ => rfl) ⟨(38325981493813 : Int), 499999999999⟩ ⟨(76651962987627 : Int), 999999999999⟩ ⟨(248806708303 : Int), 3999999999⟩ ⟨(8878061854187 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1874.leaf_pos x hmem

/-- Leaf `1875` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1875.ctxC.D := hx
  have hsrc : (pnodes ⟨(15538832214919 : Int), 199999999999⟩ ⟨(19423540268649 : Int), 249999999999⟩ ⟨(31421232176137 : Int), 499999999999⟩ ⟨(18026192059671 : Int), 199999999999⟩).map PNode6.src = C549NLI1875.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1875.c549Cert C549NLI1875.ctxC
      C549NLI1875.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1875.c549Cert C549NLI1875.ctxC
      C549NLI1875.sStepC C549NLI1875.preC C549NLI1875.hstepC
      C549NLI1875.c549Check
      (hpre610_of_preC C549NLI1875.piLit C549NLI1875.preC fun _ => rfl)
      C549NLI1875.piSJet rfl (fun _ _ => rfl) ⟨(15538832214919 : Int), 199999999999⟩ ⟨(19423540268649 : Int), 249999999999⟩ ⟨(31421232176137 : Int), 499999999999⟩ ⟨(18026192059671 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1875.leaf_pos x hmem

/-- Leaf `1876` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1876.ctxC.D := hx
  have hsrc : (pnodes ⟨(16101348767141 : Int), 199999999999⟩ ⟨(40253371917853 : Int), 499999999999⟩ ⟨(6386101264697 : Int), 99999999999⟩ ⟨(23564330392777 : Int), 249999999999⟩).map PNode6.src = C549NLI1876.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1876.c549Cert C549NLI1876.ctxC
      C549NLI1876.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1876.c549Cert C549NLI1876.ctxC
      C549NLI1876.sStepC C549NLI1876.preC C549NLI1876.hstepC
      C549NLI1876.c549Check
      (hpre610_of_preC C549NLI1876.piLit C549NLI1876.preC fun _ => rfl)
      C549NLI1876.piSJet rfl (fun _ _ => rfl) ⟨(16101348767141 : Int), 199999999999⟩ ⟨(40253371917853 : Int), 499999999999⟩ ⟨(6386101264697 : Int), 99999999999⟩ ⟨(23564330392777 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1876.leaf_pos x hmem

/-- Leaf `1877` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1877.ctxC.D := hx
  have hsrc : (pnodes ⟨(39336955902317 : Int), 499999999999⟩ ⟨(15734782360927 : Int), 199999999999⟩ ⟨(64166333309013 : Int), 999999999999⟩ ⟨(45447360943633 : Int), 499999999999⟩).map PNode6.src = C549NLI1877.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1877.c549Cert C549NLI1877.ctxC
      C549NLI1877.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1877.c549Cert C549NLI1877.ctxC
      C549NLI1877.sStepC C549NLI1877.preC C549NLI1877.hstepC
      C549NLI1877.c549Check
      (hpre610_of_preC C549NLI1877.piLit C549NLI1877.preC fun _ => rfl)
      C549NLI1877.piSJet rfl (fun _ _ => rfl) ⟨(39336955902317 : Int), 499999999999⟩ ⟨(15734782360927 : Int), 199999999999⟩ ⟨(64166333309013 : Int), 999999999999⟩ ⟨(45447360943633 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1877.leaf_pos x hmem

/-- Leaf `1878` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1878.ctxC.D := hx
  have hsrc : (pnodes ⟨(79934554480013 : Int), 999999999999⟩ ⟨(39967277240007 : Int), 499999999999⟩ ⟨(8129573500323 : Int), 124999999999⟩ ⟨(92462469255469 : Int), 999999999999⟩).map PNode6.src = C549NLI1878.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1878.c549Cert C549NLI1878.ctxC
      C549NLI1878.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1878.c549Cert C549NLI1878.ctxC
      C549NLI1878.sStepC C549NLI1878.preC C549NLI1878.hstepC
      C549NLI1878.c549Check
      (hpre610_of_preC C549NLI1878.piLit C549NLI1878.preC fun _ => rfl)
      C549NLI1878.piSJet rfl (fun _ _ => rfl) ⟨(79934554480013 : Int), 999999999999⟩ ⟨(39967277240007 : Int), 499999999999⟩ ⟨(8129573500323 : Int), 124999999999⟩ ⟨(92462469255469 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1878.leaf_pos x hmem

/-- Leaf `1879` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1879.ctxC.D := hx
  have hsrc : (pnodes ⟨(41367723801089 : Int), 499999999999⟩ ⟨(82735447602179 : Int), 999999999999⟩ ⟨(65923997519101 : Int), 999999999999⟩ ⟨(24166525312619 : Int), 249999999999⟩).map PNode6.src = C549NLI1879.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1879.c549Cert C549NLI1879.ctxC
      C549NLI1879.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1879.c549Cert C549NLI1879.ctxC
      C549NLI1879.sStepC C549NLI1879.preC C549NLI1879.hstepC
      C549NLI1879.c549Check
      (hpre610_of_preC C549NLI1879.piLit C549NLI1879.preC fun _ => rfl)
      C549NLI1879.piSJet rfl (fun _ _ => rfl) ⟨(41367723801089 : Int), 499999999999⟩ ⟨(82735447602179 : Int), 999999999999⟩ ⟨(65923997519101 : Int), 999999999999⟩ ⟨(24166525312619 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1879.leaf_pos x hmem

/-- Leaf `1880` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1880.ctxC.D := hx
  have hsrc : (pnodes ⟨(82068218060931 : Int), 999999999999⟩ ⟨(20517054515233 : Int), 249999999999⟩ ⟨(16284198362887 : Int), 249999999999⟩ ⟨(96060309026381 : Int), 999999999999⟩).map PNode6.src = C549NLI1880.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1880.c549Cert C549NLI1880.ctxC
      C549NLI1880.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1880.c549Cert C549NLI1880.ctxC
      C549NLI1880.sStepC C549NLI1880.preC C549NLI1880.hstepC
      C549NLI1880.c549Check
      (hpre610_of_preC C549NLI1880.piLit C549NLI1880.preC fun _ => rfl)
      C549NLI1880.piSJet rfl (fun _ _ => rfl) ⟨(82068218060931 : Int), 999999999999⟩ ⟨(20517054515233 : Int), 249999999999⟩ ⟨(16284198362887 : Int), 249999999999⟩ ⟨(96060309026381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1880.leaf_pos x hmem

/-- Leaf `1881` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1881.ctxC.D := hx
  have hsrc : (pnodes ⟨(85211904342427 : Int), 999999999999⟩ ⟨(21302976085607 : Int), 249999999999⟩ ⟨(13614865740351 : Int), 199999999999⟩ ⟨(19887707816771 : Int), 199999999999⟩).map PNode6.src = C549NLI1881.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1881.c549Cert C549NLI1881.ctxC
      C549NLI1881.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1881.c549Cert C549NLI1881.ctxC
      C549NLI1881.sStepC C549NLI1881.preC C549NLI1881.hstepC
      C549NLI1881.c549Check
      (hpre610_of_preC C549NLI1881.piLit C549NLI1881.preC fun _ => rfl)
      C549NLI1881.piSJet rfl (fun _ _ => rfl) ⟨(85211904342427 : Int), 999999999999⟩ ⟨(21302976085607 : Int), 249999999999⟩ ⟨(13614865740351 : Int), 199999999999⟩ ⟨(19887707816771 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1881.leaf_pos x hmem

/-- Leaf `1882` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1882.ctxC.D := hx
  have hsrc : (pnodes ⟨(84143126284957 : Int), 999999999999⟩ ⟨(42071563142479 : Int), 499999999999⟩ ⟨(33534529109447 : Int), 499999999999⟩ ⟨(24573706516879 : Int), 249999999999⟩).map PNode6.src = C549NLI1882.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1882.c549Cert C549NLI1882.ctxC
      C549NLI1882.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1882.c549Cert C549NLI1882.ctxC
      C549NLI1882.sStepC C549NLI1882.preC C549NLI1882.hstepC
      C549NLI1882.c549Check
      (hpre610_of_preC C549NLI1882.piLit C549NLI1882.preC fun _ => rfl)
      C549NLI1882.piSJet rfl (fun _ _ => rfl) ⟨(84143126284957 : Int), 999999999999⟩ ⟨(42071563142479 : Int), 499999999999⟩ ⟨(33534529109447 : Int), 499999999999⟩ ⟨(24573706516879 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1882.leaf_pos x hmem

/-- Leaf `1883` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1883.ctxC.D := hx
  have hsrc : (pnodes ⟨(87459882978171 : Int), 999999999999⟩ ⟨(21864970744543 : Int), 249999999999⟩ ⟨(35093031818349 : Int), 499999999999⟩ ⟨(25461218956847 : Int), 249999999999⟩).map PNode6.src = C549NLI1883.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1883.c549Cert C549NLI1883.ctxC
      C549NLI1883.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1883.c549Cert C549NLI1883.ctxC
      C549NLI1883.sStepC C549NLI1883.preC C549NLI1883.hstepC
      C549NLI1883.c549Check
      (hpre610_of_preC C549NLI1883.piLit C549NLI1883.preC fun _ => rfl)
      C549NLI1883.piSJet rfl (fun _ _ => rfl) ⟨(87459882978171 : Int), 999999999999⟩ ⟨(21864970744543 : Int), 249999999999⟩ ⟨(35093031818349 : Int), 499999999999⟩ ⟨(25461218956847 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1883.leaf_pos x hmem

/-- Leaf `1884` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1884.ctxC.D := hx
  have hsrc : (pnodes ⟨(41431931367679 : Int), 499999999999⟩ ⟨(82863862735359 : Int), 999999999999⟩ ⟨(16970948042121 : Int), 249999999999⟩ ⟨(95522930522857 : Int), 999999999999⟩).map PNode6.src = C549NLI1884.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1884.c549Cert C549NLI1884.ctxC
      C549NLI1884.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1884.c549Cert C549NLI1884.ctxC
      C549NLI1884.sStepC C549NLI1884.preC C549NLI1884.hstepC
      C549NLI1884.c549Check
      (hpre610_of_preC C549NLI1884.piLit C549NLI1884.preC fun _ => rfl)
      C549NLI1884.piSJet rfl (fun _ _ => rfl) ⟨(41431931367679 : Int), 499999999999⟩ ⟨(82863862735359 : Int), 999999999999⟩ ⟨(16970948042121 : Int), 249999999999⟩ ⟨(95522930522857 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1884.leaf_pos x hmem

/-- Leaf `1885` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1885.ctxC.D := hx
  have hsrc : (pnodes ⟨(84174780396183 : Int), 999999999999⟩ ⟨(10521847549523 : Int), 124999999999⟩ ⟨(68823109224969 : Int), 999999999999⟩ ⟨(97129639894831 : Int), 999999999999⟩).map PNode6.src = C549NLI1885.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1885.c549Cert C549NLI1885.ctxC
      C549NLI1885.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1885.c549Cert C549NLI1885.ctxC
      C549NLI1885.sStepC C549NLI1885.preC C549NLI1885.hstepC
      C549NLI1885.c549Check
      (hpre610_of_preC C549NLI1885.piLit C549NLI1885.preC fun _ => rfl)
      C549NLI1885.piSJet rfl (fun _ _ => rfl) ⟨(84174780396183 : Int), 999999999999⟩ ⟨(10521847549523 : Int), 124999999999⟩ ⟨(68823109224969 : Int), 999999999999⟩ ⟨(97129639894831 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1885.leaf_pos x hmem

/-- Leaf `1886` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1886.ctxC.D := hx
  have hsrc : (pnodes ⟨(86991768833279 : Int), 999999999999⟩ ⟨(67962319401 : Int), 781249999⟩ ⟨(69626897078089 : Int), 999999999999⟩ ⟨(101425987265409 : Int), 999999999999⟩).map PNode6.src = C549NLI1886.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1886.c549Cert C549NLI1886.ctxC
      C549NLI1886.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1886.c549Cert C549NLI1886.ctxC
      C549NLI1886.sStepC C549NLI1886.preC C549NLI1886.hstepC
      C549NLI1886.c549Check
      (hpre610_of_preC C549NLI1886.piLit C549NLI1886.preC fun _ => rfl)
      C549NLI1886.piSJet rfl (fun _ _ => rfl) ⟨(86991768833279 : Int), 999999999999⟩ ⟨(67962319401 : Int), 781249999⟩ ⟨(69626897078089 : Int), 999999999999⟩ ⟨(101425987265409 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1886.leaf_pos x hmem

/-- Leaf `1887` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1887.ctxC.D := hx
  have hsrc : (pnodes ⟨(85930828829993 : Int), 999999999999⟩ ⟨(42965414414997 : Int), 499999999999⟩ ⟨(68605081165081 : Int), 999999999999⟩ ⟨(25076828852987 : Int), 249999999999⟩).map PNode6.src = C549NLI1887.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1887.c549Cert C549NLI1887.ctxC
      C549NLI1887.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1887.c549Cert C549NLI1887.ctxC
      C549NLI1887.sStepC C549NLI1887.preC C549NLI1887.hstepC
      C549NLI1887.c549Check
      (hpre610_of_preC C549NLI1887.piLit C549NLI1887.preC fun _ => rfl)
      C549NLI1887.piSJet rfl (fun _ _ => rfl) ⟨(85930828829993 : Int), 999999999999⟩ ⟨(42965414414997 : Int), 499999999999⟩ ⟨(68605081165081 : Int), 999999999999⟩ ⟨(25076828852987 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1887.leaf_pos x hmem

/-- Leaf `1888` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1888.ctxC.D := hx
  have hsrc : (pnodes ⟨(89450975947131 : Int), 999999999999⟩ ⟨(22362743986783 : Int), 249999999999⟩ ⟨(71940482184847 : Int), 999999999999⟩ ⟨(2081107514647 : Int), 19999999999⟩).map PNode6.src = C549NLI1888.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1888.c549Cert C549NLI1888.ctxC
      C549NLI1888.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1888.c549Cert C549NLI1888.ctxC
      C549NLI1888.sStepC C549NLI1888.preC C549NLI1888.hstepC
      C549NLI1888.c549Check
      (hpre610_of_preC C549NLI1888.piLit C549NLI1888.preC fun _ => rfl)
      C549NLI1888.piSJet rfl (fun _ _ => rfl) ⟨(89450975947131 : Int), 999999999999⟩ ⟨(22362743986783 : Int), 249999999999⟩ ⟨(71940482184847 : Int), 999999999999⟩ ⟨(2081107514647 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1888.leaf_pos x hmem

/-- Leaf `1889` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1889.ctxC.D := hx
  have hsrc : (pnodes ⟨(20181077794581 : Int), 249999999999⟩ ⟨(3228972447133 : Int), 39999999999⟩ ⟨(8116289643511 : Int), 124999999999⟩ ⟨(18779651482899 : Int), 199999999999⟩).map PNode6.src = C549NLI1889.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1889.c549Cert C549NLI1889.ctxC
      C549NLI1889.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1889.c549Cert C549NLI1889.ctxC
      C549NLI1889.sStepC C549NLI1889.preC C549NLI1889.hstepC
      C549NLI1889.c549Check
      (hpre610_of_preC C549NLI1889.piLit C549NLI1889.preC fun _ => rfl)
      C549NLI1889.piSJet rfl (fun _ _ => rfl) ⟨(20181077794581 : Int), 249999999999⟩ ⟨(3228972447133 : Int), 39999999999⟩ ⟨(8116289643511 : Int), 124999999999⟩ ⟨(18779651482899 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1889.leaf_pos x hmem

/-- Leaf `1890` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1890.ctxC.D := hx
  have hsrc : (pnodes ⟨(84053623243009 : Int), 999999999999⟩ ⟨(8405362324301 : Int), 99999999999⟩ ⟨(68178988372673 : Int), 999999999999⟩ ⟨(48686878892147 : Int), 499999999999⟩).map PNode6.src = C549NLI1890.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1890.c549Cert C549NLI1890.ctxC
      C549NLI1890.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1890.c549Cert C549NLI1890.ctxC
      C549NLI1890.sStepC C549NLI1890.preC C549NLI1890.hstepC
      C549NLI1890.c549Check
      (hpre610_of_preC C549NLI1890.piLit C549NLI1890.preC fun _ => rfl)
      C549NLI1890.piSJet rfl (fun _ _ => rfl) ⟨(84053623243009 : Int), 999999999999⟩ ⟨(8405362324301 : Int), 99999999999⟩ ⟨(68178988372673 : Int), 999999999999⟩ ⟨(48686878892147 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1890.leaf_pos x hmem

/-- Leaf `1891` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1891.ctxC.D := hx
  have hsrc : (pnodes ⟨(81339090777289 : Int), 999999999999⟩ ⟨(8133909077729 : Int), 99999999999⟩ ⟨(33843254072673 : Int), 499999999999⟩ ⟨(11626096717113 : Int), 124999999999⟩).map PNode6.src = C549NLI1891.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1891.c549Cert C549NLI1891.ctxC
      C549NLI1891.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1891.c549Cert C549NLI1891.ctxC
      C549NLI1891.sStepC C549NLI1891.preC C549NLI1891.hstepC
      C549NLI1891.c549Check
      (hpre610_of_preC C549NLI1891.piLit C549NLI1891.preC fun _ => rfl)
      C549NLI1891.piSJet rfl (fun _ _ => rfl) ⟨(81339090777289 : Int), 999999999999⟩ ⟨(8133909077729 : Int), 99999999999⟩ ⟨(33843254072673 : Int), 499999999999⟩ ⟨(11626096717113 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1891.leaf_pos x hmem

/-- Leaf `1892` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1892.ctxC.D := hx
  have hsrc : (pnodes ⟨(83337956987261 : Int), 999999999999⟩ ⟨(41668978493631 : Int), 499999999999⟩ ⟨(13883796400721 : Int), 199999999999⟩ ⟨(95244081638727 : Int), 999999999999⟩).map PNode6.src = C549NLI1892.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1892.c549Cert C549NLI1892.ctxC
      C549NLI1892.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1892.c549Cert C549NLI1892.ctxC
      C549NLI1892.sStepC C549NLI1892.preC C549NLI1892.hstepC
      C549NLI1892.c549Check
      (hpre610_of_preC C549NLI1892.piLit C549NLI1892.preC fun _ => rfl)
      C549NLI1892.piSJet rfl (fun _ _ => rfl) ⟨(83337956987261 : Int), 999999999999⟩ ⟨(41668978493631 : Int), 499999999999⟩ ⟨(13883796400721 : Int), 199999999999⟩ ⟨(95244081638727 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1892.leaf_pos x hmem

/-- Leaf `1893` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1893.ctxC.D := hx
  have hsrc : (pnodes ⟨(85924870107109 : Int), 999999999999⟩ ⟨(8592487010711 : Int), 99999999999⟩ ⟨(13963114838019 : Int), 199999999999⟩ ⟨(99458293803757 : Int), 999999999999⟩).map PNode6.src = C549NLI1893.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1893.c549Cert C549NLI1893.ctxC
      C549NLI1893.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1893.c549Cert C549NLI1893.ctxC
      C549NLI1893.sStepC C549NLI1893.preC C549NLI1893.hstepC
      C549NLI1893.c549Check
      (hpre610_of_preC C549NLI1893.piLit C549NLI1893.preC fun _ => rfl)
      C549NLI1893.piSJet rfl (fun _ _ => rfl) ⟨(85924870107109 : Int), 999999999999⟩ ⟨(8592487010711 : Int), 99999999999⟩ ⟨(13963114838019 : Int), 199999999999⟩ ⟨(99458293803757 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1893.leaf_pos x hmem

/-- Leaf `1894` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1894.ctxC.D := hx
  have hsrc : (pnodes ⟨(81513611761779 : Int), 999999999999⟩ ⟨(4075680588089 : Int), 49999999999⟩ ⟨(16935457037139 : Int), 249999999999⟩ ⟨(23318424212401 : Int), 249999999999⟩).map PNode6.src = C549NLI1894.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1894.c549Cert C549NLI1894.ctxC
      C549NLI1894.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1894.c549Cert C549NLI1894.ctxC
      C549NLI1894.sStepC C549NLI1894.preC C549NLI1894.hstepC
      C549NLI1894.c549Check
      (hpre610_of_preC C549NLI1894.piLit C549NLI1894.preC fun _ => rfl)
      C549NLI1894.piSJet rfl (fun _ _ => rfl) ⟨(81513611761779 : Int), 999999999999⟩ ⟨(4075680588089 : Int), 49999999999⟩ ⟨(16935457037139 : Int), 249999999999⟩ ⟨(23318424212401 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1894.leaf_pos x hmem

/-- Leaf `1895` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1895.ctxC.D := hx
  have hsrc : (pnodes ⟨(5197120119031 : Int), 62499999999⟩ ⟨(83153921904497 : Int), 999999999999⟩ ⟨(69086442873617 : Int), 999999999999⟩ ⟨(3806565458209 : Int), 39999999999⟩).map PNode6.src = C549NLI1895.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1895.c549Cert C549NLI1895.ctxC
      C549NLI1895.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1895.c549Cert C549NLI1895.ctxC
      C549NLI1895.sStepC C549NLI1895.preC C549NLI1895.hstepC
      C549NLI1895.c549Check
      (hpre610_of_preC C549NLI1895.piLit C549NLI1895.preC fun _ => rfl)
      C549NLI1895.piSJet rfl (fun _ _ => rfl) ⟨(5197120119031 : Int), 62499999999⟩ ⟨(83153921904497 : Int), 999999999999⟩ ⟨(69086442873617 : Int), 999999999999⟩ ⟨(3806565458209 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1895.leaf_pos x hmem

/-- Leaf `1896` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1896.ctxC.D := hx
  have hsrc : (pnodes ⟨(85924870107109 : Int), 999999999999⟩ ⟨(8592487010711 : Int), 99999999999⟩ ⟨(13963114838019 : Int), 199999999999⟩ ⟨(99458293803757 : Int), 999999999999⟩).map PNode6.src = C549NLI1896.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1896.c549Cert C549NLI1896.ctxC
      C549NLI1896.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1896.c549Cert C549NLI1896.ctxC
      C549NLI1896.sStepC C549NLI1896.preC C549NLI1896.hstepC
      C549NLI1896.c549Check
      (hpre610_of_preC C549NLI1896.piLit C549NLI1896.preC fun _ => rfl)
      C549NLI1896.piSJet rfl (fun _ _ => rfl) ⟨(85924870107109 : Int), 999999999999⟩ ⟨(8592487010711 : Int), 99999999999⟩ ⟨(13963114838019 : Int), 199999999999⟩ ⟨(99458293803757 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1896.leaf_pos x hmem

/-- Leaf `1897` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1897.ctxC.D := hx
  have hsrc : (pnodes ⟨(83364580849939 : Int), 999999999999⟩ ⟨(4168229042497 : Int), 49999999999⟩ ⟨(4342680440879 : Int), 62499999999⟩ ⟨(95244081638727 : Int), 999999999999⟩).map PNode6.src = C549NLI1897.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1897.c549Cert C549NLI1897.ctxC
      C549NLI1897.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1897.c549Cert C549NLI1897.ctxC
      C549NLI1897.sStepC C549NLI1897.preC C549NLI1897.hstepC
      C549NLI1897.c549Check
      (hpre610_of_preC C549NLI1897.piLit C549NLI1897.preC fun _ => rfl)
      C549NLI1897.piSJet rfl (fun _ _ => rfl) ⟨(83364580849939 : Int), 999999999999⟩ ⟨(4168229042497 : Int), 49999999999⟩ ⟨(4342680440879 : Int), 62499999999⟩ ⟨(95244081638727 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1897.leaf_pos x hmem

/-- Leaf `1898` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1898.ctxC.D := hx
  have hsrc : (pnodes ⟨(85250953442949 : Int), 999999999999⟩ ⟨(1705019068859 : Int), 19999999999⟩ ⟨(7108139932729 : Int), 99999999999⟩ ⟨(12172513090167 : Int), 124999999999⟩).map PNode6.src = C549NLI1898.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1898.c549Cert C549NLI1898.ctxC
      C549NLI1898.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1898.c549Cert C549NLI1898.ctxC
      C549NLI1898.sStepC C549NLI1898.preC C549NLI1898.hstepC
      C549NLI1898.c549Check
      (hpre610_of_preC C549NLI1898.piLit C549NLI1898.preC fun _ => rfl)
      C549NLI1898.piSJet rfl (fun _ _ => rfl) ⟨(85250953442949 : Int), 999999999999⟩ ⟨(1705019068859 : Int), 19999999999⟩ ⟨(7108139932729 : Int), 99999999999⟩ ⟨(12172513090167 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1898.leaf_pos x hmem

/-- Leaf `1899` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1899.ctxC.D := hx
  have hsrc : (pnodes ⟨(44020847491001 : Int), 499999999999⟩ ⟨(88041694982003 : Int), 999999999999⟩ ⟨(143394955901 : Int), 1999999999⟩ ⟨(101794654899683 : Int), 999999999999⟩).map PNode6.src = C549NLI1899.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1899.c549Cert C549NLI1899.ctxC
      C549NLI1899.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1899.c549Cert C549NLI1899.ctxC
      C549NLI1899.sStepC C549NLI1899.preC C549NLI1899.hstepC
      C549NLI1899.c549Check
      (hpre610_of_preC C549NLI1899.piLit C549NLI1899.preC fun _ => rfl)
      C549NLI1899.piSJet rfl (fun _ _ => rfl) ⟨(44020847491001 : Int), 499999999999⟩ ⟨(88041694982003 : Int), 999999999999⟩ ⟨(143394955901 : Int), 1999999999⟩ ⟨(101794654899683 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1899.leaf_pos x hmem

/-- Leaf `1900` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1900.ctxC.D := hx
  have hsrc : (pnodes ⟨(87307911482357 : Int), 999999999999⟩ ⟨(43653955741179 : Int), 499999999999⟩ ⟨(17725422523403 : Int), 249999999999⟩ ⟨(20217114687009 : Int), 199999999999⟩).map PNode6.src = C549NLI1900.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1900.c549Cert C549NLI1900.ctxC
      C549NLI1900.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1900.c549Cert C549NLI1900.ctxC
      C549NLI1900.sStepC C549NLI1900.preC C549NLI1900.hstepC
      C549NLI1900.c549Check
      (hpre610_of_preC C549NLI1900.piLit C549NLI1900.preC fun _ => rfl)
      C549NLI1900.piSJet rfl (fun _ _ => rfl) ⟨(87307911482357 : Int), 999999999999⟩ ⟨(43653955741179 : Int), 499999999999⟩ ⟨(17725422523403 : Int), 249999999999⟩ ⟨(20217114687009 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1900.leaf_pos x hmem

/-- Leaf `1901` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1901.ctxC.D := hx
  have hsrc : (pnodes ⟨(90801741631141 : Int), 999999999999⟩ ⟨(45400870815571 : Int), 499999999999⟩ ⟨(37136369203981 : Int), 499999999999⟩ ⟨(26188586368731 : Int), 249999999999⟩).map PNode6.src = C549NLI1901.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1901.c549Cert C549NLI1901.ctxC
      C549NLI1901.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1901.c549Cert C549NLI1901.ctxC
      C549NLI1901.sStepC C549NLI1901.preC C549NLI1901.hstepC
      C549NLI1901.c549Check
      (hpre610_of_preC C549NLI1901.piLit C549NLI1901.preC fun _ => rfl)
      C549NLI1901.piSJet rfl (fun _ _ => rfl) ⟨(90801741631141 : Int), 999999999999⟩ ⟨(45400870815571 : Int), 499999999999⟩ ⟨(37136369203981 : Int), 499999999999⟩ ⟨(26188586368731 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1901.leaf_pos x hmem

/-- Leaf `1902` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1902.ctxC.D := hx
  have hsrc : (pnodes ⟨(89233567514517 : Int), 999999999999⟩ ⟨(44616783757259 : Int), 499999999999⟩ ⟨(36299161832237 : Int), 499999999999⟩ ⟨(103221812345281 : Int), 999999999999⟩).map PNode6.src = C549NLI1902.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1902.c549Cert C549NLI1902.ctxC
      C549NLI1902.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1902.c549Cert C549NLI1902.ctxC
      C549NLI1902.sStepC C549NLI1902.preC C549NLI1902.hstepC
      C549NLI1902.c549Check
      (hpre610_of_preC C549NLI1902.piLit C549NLI1902.preC fun _ => rfl)
      C549NLI1902.piSJet rfl (fun _ _ => rfl) ⟨(89233567514517 : Int), 999999999999⟩ ⟨(44616783757259 : Int), 499999999999⟩ ⟨(36299161832237 : Int), 499999999999⟩ ⟨(103221812345281 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1902.leaf_pos x hmem

/-- Leaf `1903` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1903.ctxC.D := hx
  have hsrc : (pnodes ⟨(46470511869071 : Int), 499999999999⟩ ⟨(92941023738143 : Int), 999999999999⟩ ⟨(76186623687887 : Int), 999999999999⟩ ⟨(6694116516001 : Int), 62499999999⟩).map PNode6.src = C549NLI1903.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1903.c549Cert C549NLI1903.ctxC
      C549NLI1903.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1903.c549Cert C549NLI1903.ctxC
      C549NLI1903.sStepC C549NLI1903.preC C549NLI1903.hstepC
      C549NLI1903.c549Check
      (hpre610_of_preC C549NLI1903.piLit C549NLI1903.preC fun _ => rfl)
      C549NLI1903.piSJet rfl (fun _ _ => rfl) ⟨(46470511869071 : Int), 499999999999⟩ ⟨(92941023738143 : Int), 999999999999⟩ ⟨(76186623687887 : Int), 999999999999⟩ ⟨(6694116516001 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1903.leaf_pos x hmem

/-- Leaf `1904` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1904.ctxC.D := hx
  have hsrc : (pnodes ⟨(89233567514517 : Int), 999999999999⟩ ⟨(44616783757259 : Int), 499999999999⟩ ⟨(36299161832237 : Int), 499999999999⟩ ⟨(103221812345281 : Int), 999999999999⟩).map PNode6.src = C549NLI1904.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1904.c549Cert C549NLI1904.ctxC
      C549NLI1904.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1904.c549Cert C549NLI1904.ctxC
      C549NLI1904.sStepC C549NLI1904.preC C549NLI1904.hstepC
      C549NLI1904.c549Check
      (hpre610_of_preC C549NLI1904.piLit C549NLI1904.preC fun _ => rfl)
      C549NLI1904.piSJet rfl (fun _ _ => rfl) ⟨(89233567514517 : Int), 999999999999⟩ ⟨(44616783757259 : Int), 499999999999⟩ ⟨(36299161832237 : Int), 499999999999⟩ ⟨(103221812345281 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1904.leaf_pos x hmem

/-- Leaf `1905` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1905.ctxC.D := hx
  have hsrc : (pnodes ⟨(46470511869071 : Int), 499999999999⟩ ⟨(92941023738143 : Int), 999999999999⟩ ⟨(76186623687887 : Int), 999999999999⟩ ⟨(6694116516001 : Int), 62499999999⟩).map PNode6.src = C549NLI1905.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1905.c549Cert C549NLI1905.ctxC
      C549NLI1905.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1905.c549Cert C549NLI1905.ctxC
      C549NLI1905.sStepC C549NLI1905.preC C549NLI1905.hstepC
      C549NLI1905.c549Check
      (hpre610_of_preC C549NLI1905.piLit C549NLI1905.preC fun _ => rfl)
      C549NLI1905.piSJet rfl (fun _ _ => rfl) ⟨(46470511869071 : Int), 499999999999⟩ ⟨(92941023738143 : Int), 999999999999⟩ ⟨(76186623687887 : Int), 999999999999⟩ ⟨(6694116516001 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1905.leaf_pos x hmem

/-- Leaf `1906` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1906.ctxC.D := hx
  have hsrc : (pnodes ⟨(91449876236343 : Int), 999999999999⟩ ⟨(11431234529543 : Int), 124999999999⟩ ⟨(9323819731351 : Int), 124999999999⟩ ⟨(4226091983247 : Int), 39999999999⟩).map PNode6.src = C549NLI1906.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1906.c549Cert C549NLI1906.ctxC
      C549NLI1906.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1906.c549Cert C549NLI1906.ctxC
      C549NLI1906.sStepC C549NLI1906.preC C549NLI1906.hstepC
      C549NLI1906.c549Check
      (hpre610_of_preC C549NLI1906.piLit C549NLI1906.preC fun _ => rfl)
      C549NLI1906.piSJet rfl (fun _ _ => rfl) ⟨(91449876236343 : Int), 999999999999⟩ ⟨(11431234529543 : Int), 124999999999⟩ ⟨(9323819731351 : Int), 124999999999⟩ ⟨(4226091983247 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1906.leaf_pos x hmem

/-- Leaf `1907` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1907.ctxC.D := hx
  have hsrc : (pnodes ⟨(95324123445767 : Int), 999999999999⟩ ⟨(11915515430721 : Int), 124999999999⟩ ⟨(4897872461059 : Int), 62499999999⟩ ⟨(109691172991901 : Int), 999999999999⟩).map PNode6.src = C549NLI1907.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1907.c549Cert C549NLI1907.ctxC
      C549NLI1907.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1907.c549Cert C549NLI1907.ctxC
      C549NLI1907.sStepC C549NLI1907.preC C549NLI1907.hstepC
      C549NLI1907.c549Check
      (hpre610_of_preC C549NLI1907.piLit C549NLI1907.preC fun _ => rfl)
      C549NLI1907.piSJet rfl (fun _ _ => rfl) ⟨(95324123445767 : Int), 999999999999⟩ ⟨(11915515430721 : Int), 124999999999⟩ ⟨(4897872461059 : Int), 62499999999⟩ ⟨(109691172991901 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1907.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 92-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 92) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1110.leafB j).mem x) :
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
  | ⟨j + 92, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1110
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
