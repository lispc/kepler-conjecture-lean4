/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1111 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 75 G4 fleet leaves (`C549NLI1908`..
`C549NLI1982`, in `CoverTree1983.Shard1111.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1111
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1908
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1909
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1910
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1911
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1912
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1913
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1914
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1915
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1916
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1917
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1918
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1919
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1920
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1921
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1922
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1923
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1924
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1925
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1926
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1927
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1928
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1929
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1930
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1931
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1932
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1933
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1934
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1935
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1936
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1937
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1938
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1939
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1940
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1941
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1942
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1943
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1944
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1945
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1946
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1947
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1948
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1949
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1950
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1951
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1952
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1953
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1954
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1955
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1956
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1957
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1958
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1959
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1960
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1961
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1962
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1963
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1964
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1965
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1966
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1967
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1968
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1969
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1970
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1971
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1972
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1973
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1974
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1975
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1976
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1977
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1978
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1979
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1980
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1981
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1982

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1111

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1908` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1908.ctxC.D := hx
  have hsrc : (pnodes ⟨(75345463951629 : Int), 999999999999⟩ ⟨(7534546395163 : Int), 99999999999⟩ ⟨(30622721076043 : Int), 499999999999⟩ ⟨(17438891813149 : Int), 199999999999⟩).map PNode6.src = C549NLI1908.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1908.c549Cert C549NLI1908.ctxC
      C549NLI1908.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1908.c549Cert C549NLI1908.ctxC
      C549NLI1908.sStepC C549NLI1908.preC C549NLI1908.hstepC
      C549NLI1908.c549Check
      (hpre610_of_preC C549NLI1908.piLit C549NLI1908.preC fun _ => rfl)
      C549NLI1908.piSJet rfl (fun _ _ => rfl) ⟨(75345463951629 : Int), 999999999999⟩ ⟨(7534546395163 : Int), 99999999999⟩ ⟨(30622721076043 : Int), 499999999999⟩ ⟨(17438891813149 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1908.leaf_pos x hmem

/-- Leaf `1909` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1909.ctxC.D := hx
  have hsrc : (pnodes ⟨(78251993090007 : Int), 999999999999⟩ ⟨(9781499136251 : Int), 124999999999⟩ ⟨(6404655934881 : Int), 99999999999⟩ ⟨(5640529632399 : Int), 62499999999⟩).map PNode6.src = C549NLI1909.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1909.c549Cert C549NLI1909.ctxC
      C549NLI1909.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1909.c549Cert C549NLI1909.ctxC
      C549NLI1909.sStepC C549NLI1909.preC C549NLI1909.hstepC
      C549NLI1909.c549Check
      (hpre610_of_preC C549NLI1909.piLit C549NLI1909.preC fun _ => rfl)
      C549NLI1909.piSJet rfl (fun _ _ => rfl) ⟨(78251993090007 : Int), 999999999999⟩ ⟨(9781499136251 : Int), 124999999999⟩ ⟨(6404655934881 : Int), 99999999999⟩ ⟨(5640529632399 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1909.leaf_pos x hmem

/-- Leaf `1910` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1910.ctxC.D := hx
  have hsrc : (pnodes ⟨(76565061440777 : Int), 999999999999⟩ ⟨(38282530720389 : Int), 499999999999⟩ ⟨(62089008115079 : Int), 999999999999⟩ ⟨(17741896559439 : Int), 199999999999⟩).map PNode6.src = C549NLI1910.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1910.c549Cert C549NLI1910.ctxC
      C549NLI1910.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1910.c549Cert C549NLI1910.ctxC
      C549NLI1910.sStepC C549NLI1910.preC C549NLI1910.hstepC
      C549NLI1910.c549Check
      (hpre610_of_preC C549NLI1910.piLit C549NLI1910.preC fun _ => rfl)
      C549NLI1910.piSJet rfl (fun _ _ => rfl) ⟨(76565061440777 : Int), 999999999999⟩ ⟨(38282530720389 : Int), 499999999999⟩ ⟨(62089008115079 : Int), 999999999999⟩ ⟨(17741896559439 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1910.leaf_pos x hmem

/-- Leaf `1911` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1911.ctxC.D := hx
  have hsrc : (pnodes ⟨(15945670277413 : Int), 199999999999⟩ ⟨(39864175693533 : Int), 499999999999⟩ ⟨(16310550995393 : Int), 249999999999⟩ ⟨(359219456179 : Int), 3906249999⟩).map PNode6.src = C549NLI1911.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1911.c549Cert C549NLI1911.ctxC
      C549NLI1911.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1911.c549Cert C549NLI1911.ctxC
      C549NLI1911.sStepC C549NLI1911.preC C549NLI1911.hstepC
      C549NLI1911.c549Check
      (hpre610_of_preC C549NLI1911.piLit C549NLI1911.preC fun _ => rfl)
      C549NLI1911.piSJet rfl (fun _ _ => rfl) ⟨(15945670277413 : Int), 199999999999⟩ ⟨(39864175693533 : Int), 499999999999⟩ ⟨(16310550995393 : Int), 249999999999⟩ ⟨(359219456179 : Int), 3906249999⟩ hsrc
  rw [← hgen]
  exact C549NLI1911.leaf_pos x hmem

/-- Leaf `1912` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1912.ctxC.D := hx
  have hsrc : (pnodes ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(31454760144533 : Int), 499999999999⟩ ⟨(17818346508813 : Int), 199999999999⟩).map PNode6.src = C549NLI1912.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1912.c549Cert C549NLI1912.ctxC
      C549NLI1912.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1912.c549Cert C549NLI1912.ctxC
      C549NLI1912.sStepC C549NLI1912.preC C549NLI1912.hstepC
      C549NLI1912.c549Check
      (hpre610_of_preC C549NLI1912.piLit C549NLI1912.preC fun _ => rfl)
      C549NLI1912.piSJet rfl (fun _ _ => rfl) ⟨(77119856556867 : Int), 999999999999⟩ ⟨(19279964139217 : Int), 249999999999⟩ ⟨(31454760144533 : Int), 499999999999⟩ ⟨(17818346508813 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1912.leaf_pos x hmem

/-- Leaf `1913` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1913.ctxC.D := hx
  have hsrc : (pnodes ⟨(10022286774667 : Int), 124999999999⟩ ⟨(80178294197337 : Int), 999999999999⟩ ⟨(32945384201341 : Int), 499999999999⟩ ⟨(92279598829283 : Int), 999999999999⟩).map PNode6.src = C549NLI1913.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1913.c549Cert C549NLI1913.ctxC
      C549NLI1913.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1913.c549Cert C549NLI1913.ctxC
      C549NLI1913.sStepC C549NLI1913.preC C549NLI1913.hstepC
      C549NLI1913.c549Check
      (hpre610_of_preC C549NLI1913.piLit C549NLI1913.preC fun _ => rfl)
      C549NLI1913.piSJet rfl (fun _ _ => rfl) ⟨(10022286774667 : Int), 124999999999⟩ ⟨(80178294197337 : Int), 999999999999⟩ ⟨(32945384201341 : Int), 499999999999⟩ ⟨(92279598829283 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1913.leaf_pos x hmem

/-- Leaf `1914` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1914.ctxC.D := hx
  have hsrc : (pnodes ⟨(39266375791719 : Int), 499999999999⟩ ⟨(78532751583439 : Int), 999999999999⟩ ⟨(64026191659381 : Int), 999999999999⟩ ⟨(18149857216109 : Int), 199999999999⟩).map PNode6.src = C549NLI1914.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1914.c549Cert C549NLI1914.ctxC
      C549NLI1914.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1914.c549Cert C549NLI1914.ctxC
      C549NLI1914.sStepC C549NLI1914.preC C549NLI1914.hstepC
      C549NLI1914.c549Check
      (hpre610_of_preC C549NLI1914.piLit C549NLI1914.preC fun _ => rfl)
      C549NLI1914.piSJet rfl (fun _ _ => rfl) ⟨(39266375791719 : Int), 499999999999⟩ ⟨(78532751583439 : Int), 999999999999⟩ ⟨(64026191659381 : Int), 999999999999⟩ ⟨(18149857216109 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1914.leaf_pos x hmem

/-- Leaf `1915` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1915.ctxC.D := hx
  have hsrc : (pnodes ⟨(16366362519883 : Int), 199999999999⟩ ⟨(10228976574927 : Int), 124999999999⟩ ⟨(67266188913387 : Int), 999999999999⟩ ⟨(4708543016603 : Int), 49999999999⟩).map PNode6.src = C549NLI1915.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1915.c549Cert C549NLI1915.ctxC
      C549NLI1915.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1915.c549Cert C549NLI1915.ctxC
      C549NLI1915.sStepC C549NLI1915.preC C549NLI1915.hstepC
      C549NLI1915.c549Check
      (hpre610_of_preC C549NLI1915.piLit C549NLI1915.preC fun _ => rfl)
      C549NLI1915.piSJet rfl (fun _ _ => rfl) ⟨(16366362519883 : Int), 199999999999⟩ ⟨(10228976574927 : Int), 124999999999⟩ ⟨(67266188913387 : Int), 999999999999⟩ ⟨(4708543016603 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1915.leaf_pos x hmem

/-- Leaf `1916` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1916.ctxC.D := hx
  have hsrc : (pnodes ⟨(38608867805529 : Int), 499999999999⟩ ⟨(77217735611059 : Int), 999999999999⟩ ⟨(31479020807701 : Int), 499999999999⟩ ⟨(89226915119553 : Int), 999999999999⟩).map PNode6.src = C549NLI1916.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1916.c549Cert C549NLI1916.ctxC
      C549NLI1916.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1916.c549Cert C549NLI1916.ctxC
      C549NLI1916.sStepC C549NLI1916.preC C549NLI1916.hstepC
      C549NLI1916.c549Check
      (hpre610_of_preC C549NLI1916.piLit C549NLI1916.preC fun _ => rfl)
      C549NLI1916.piSJet rfl (fun _ _ => rfl) ⟨(38608867805529 : Int), 499999999999⟩ ⟨(77217735611059 : Int), 999999999999⟩ ⟨(31479020807701 : Int), 499999999999⟩ ⟨(89226915119553 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1916.leaf_pos x hmem

/-- Leaf `1917` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1917.ctxC.D := hx
  have hsrc : (pnodes ⟨(16014035481551 : Int), 199999999999⟩ ⟨(20017544351939 : Int), 249999999999⟩ ⟨(32828369675077 : Int), 499999999999⟩ ⟨(92258653784481 : Int), 999999999999⟩).map PNode6.src = C549NLI1917.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1917.c549Cert C549NLI1917.ctxC
      C549NLI1917.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1917.c549Cert C549NLI1917.ctxC
      C549NLI1917.sStepC C549NLI1917.preC C549NLI1917.hstepC
      C549NLI1917.c549Check
      (hpre610_of_preC C549NLI1917.piLit C549NLI1917.preC fun _ => rfl)
      C549NLI1917.piSJet rfl (fun _ _ => rfl) ⟨(16014035481551 : Int), 199999999999⟩ ⟨(20017544351939 : Int), 249999999999⟩ ⟨(32828369675077 : Int), 499999999999⟩ ⟨(92258653784481 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1917.leaf_pos x hmem

/-- Leaf `1918` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1918.ctxC.D := hx
  have hsrc : (pnodes ⟨(78614759149131 : Int), 999999999999⟩ ⟨(19653689787283 : Int), 249999999999⟩ ⟨(16008642478611 : Int), 249999999999⟩ ⟨(18177056492209 : Int), 199999999999⟩).map PNode6.src = C549NLI1918.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1918.c549Cert C549NLI1918.ctxC
      C549NLI1918.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1918.c549Cert C549NLI1918.ctxC
      C549NLI1918.sStepC C549NLI1918.preC C549NLI1918.hstepC
      C549NLI1918.c549Check
      (hpre610_of_preC C549NLI1918.piLit C549NLI1918.preC fun _ => rfl)
      C549NLI1918.piSJet rfl (fun _ _ => rfl) ⟨(78614759149131 : Int), 999999999999⟩ ⟨(19653689787283 : Int), 249999999999⟩ ⟨(16008642478611 : Int), 249999999999⟩ ⟨(18177056492209 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1918.leaf_pos x hmem

/-- Leaf `1919` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1919.ctxC.D := hx
  have hsrc : (pnodes ⟨(81739458866317 : Int), 999999999999⟩ ⟨(40869729433159 : Int), 499999999999⟩ ⟨(33544631733151 : Int), 499999999999⟩ ⟨(11767081333551 : Int), 124999999999⟩).map PNode6.src = C549NLI1919.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1919.c549Cert C549NLI1919.ctxC
      C549NLI1919.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1919.c549Cert C549NLI1919.ctxC
      C549NLI1919.sStepC C549NLI1919.preC C549NLI1919.hstepC
      C549NLI1919.c549Check
      (hpre610_of_preC C549NLI1919.piLit C549NLI1919.preC fun _ => rfl)
      C549NLI1919.piSJet rfl (fun _ _ => rfl) ⟨(81739458866317 : Int), 999999999999⟩ ⟨(40869729433159 : Int), 499999999999⟩ ⟨(33544631733151 : Int), 499999999999⟩ ⟨(11767081333551 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1919.leaf_pos x hmem

/-- Leaf `1920` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1920.ctxC.D := hx
  have hsrc : (pnodes ⟨(39556562665961 : Int), 499999999999⟩ ⟨(79113125331923 : Int), 999999999999⟩ ⟨(32385125262947 : Int), 499999999999⟩ ⟨(45614109238211 : Int), 499999999999⟩).map PNode6.src = C549NLI1920.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1920.c549Cert C549NLI1920.ctxC
      C549NLI1920.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1920.c549Cert C549NLI1920.ctxC
      C549NLI1920.sStepC C549NLI1920.preC C549NLI1920.hstepC
      C549NLI1920.c549Check
      (hpre610_of_preC C549NLI1920.piLit C549NLI1920.preC fun _ => rfl)
      C549NLI1920.piSJet rfl (fun _ _ => rfl) ⟨(39556562665961 : Int), 499999999999⟩ ⟨(79113125331923 : Int), 999999999999⟩ ⟨(32385125262947 : Int), 499999999999⟩ ⟨(45614109238211 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1920.leaf_pos x hmem

/-- Leaf `1921` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1921.ctxC.D := hx
  have hsrc : (pnodes ⟨(82137875447569 : Int), 999999999999⟩ ⟨(8213787544757 : Int), 99999999999⟩ ⟨(4228312713777 : Int), 62499999999⟩ ⟨(94426332631719 : Int), 999999999999⟩).map PNode6.src = C549NLI1921.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1921.c549Cert C549NLI1921.ctxC
      C549NLI1921.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1921.c549Cert C549NLI1921.ctxC
      C549NLI1921.sStepC C549NLI1921.preC C549NLI1921.hstepC
      C549NLI1921.c549Check
      (hpre610_of_preC C549NLI1921.piLit C549NLI1921.preC fun _ => rfl)
      C549NLI1921.piSJet rfl (fun _ _ => rfl) ⟨(82137875447569 : Int), 999999999999⟩ ⟨(8213787544757 : Int), 99999999999⟩ ⟨(4228312713777 : Int), 62499999999⟩ ⟨(94426332631719 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1921.leaf_pos x hmem

/-- Leaf `1922` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1922.ctxC.D := hx
  have hsrc : (pnodes ⟨(10083093134407 : Int), 124999999999⟩ ⟨(80664745075257 : Int), 999999999999⟩ ⟨(33004145753981 : Int), 499999999999⟩ ⟨(9304035494511 : Int), 99999999999⟩).map PNode6.src = C549NLI1922.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1922.c549Cert C549NLI1922.ctxC
      C549NLI1922.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1922.c549Cert C549NLI1922.ctxC
      C549NLI1922.sStepC C549NLI1922.preC C549NLI1922.hstepC
      C549NLI1922.c549Check
      (hpre610_of_preC C549NLI1922.piLit C549NLI1922.preC fun _ => rfl)
      C549NLI1922.piSJet rfl (fun _ _ => rfl) ⟨(10083093134407 : Int), 124999999999⟩ ⟨(80664745075257 : Int), 999999999999⟩ ⟨(33004145753981 : Int), 499999999999⟩ ⟨(9304035494511 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1922.leaf_pos x hmem

/-- Leaf `1923` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1923.ctxC.D := hx
  have hsrc : (pnodes ⟨(83946109164061 : Int), 999999999999⟩ ⟨(41973054582031 : Int), 499999999999⟩ ⟨(34604746211927 : Int), 499999999999⟩ ⟨(4822847873923 : Int), 49999999999⟩).map PNode6.src = C549NLI1923.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1923.c549Cert C549NLI1923.ctxC
      C549NLI1923.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1923.c549Cert C549NLI1923.ctxC
      C549NLI1923.sStepC C549NLI1923.preC C549NLI1923.hstepC
      C549NLI1923.c549Check
      (hpre610_of_preC C549NLI1923.piLit C549NLI1923.preC fun _ => rfl)
      C549NLI1923.piSJet rfl (fun _ _ => rfl) ⟨(83946109164061 : Int), 999999999999⟩ ⟨(41973054582031 : Int), 499999999999⟩ ⟨(34604746211927 : Int), 499999999999⟩ ⟨(4822847873923 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1923.leaf_pos x hmem

/-- Leaf `1924` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1924.ctxC.D := hx
  have hsrc : (pnodes ⟨(10083093134407 : Int), 124999999999⟩ ⟨(80664745075257 : Int), 999999999999⟩ ⟨(32912951567141 : Int), 499999999999⟩ ⟨(93169483591293 : Int), 999999999999⟩).map PNode6.src = C549NLI1924.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1924.c549Cert C549NLI1924.ctxC
      C549NLI1924.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1924.c549Cert C549NLI1924.ctxC
      C549NLI1924.sStepC C549NLI1924.preC C549NLI1924.hstepC
      C549NLI1924.c549Check
      (hpre610_of_preC C549NLI1924.piLit C549NLI1924.preC fun _ => rfl)
      C549NLI1924.piSJet rfl (fun _ _ => rfl) ⟨(10083093134407 : Int), 124999999999⟩ ⟨(80664745075257 : Int), 999999999999⟩ ⟨(32912951567141 : Int), 499999999999⟩ ⟨(93169483591293 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1924.leaf_pos x hmem

/-- Leaf `1925` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1925.ctxC.D := hx
  have hsrc : (pnodes ⟨(83946109164061 : Int), 999999999999⟩ ⟨(41973054582031 : Int), 499999999999⟩ ⟨(34527181852187 : Int), 499999999999⟩ ⟨(96568076199917 : Int), 999999999999⟩).map PNode6.src = C549NLI1925.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1925.c549Cert C549NLI1925.ctxC
      C549NLI1925.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1925.c549Cert C549NLI1925.ctxC
      C549NLI1925.sStepC C549NLI1925.preC C549NLI1925.hstepC
      C549NLI1925.c549Check
      (hpre610_of_preC C549NLI1925.piLit C549NLI1925.preC fun _ => rfl)
      C549NLI1925.piSJet rfl (fun _ _ => rfl) ⟨(83946109164061 : Int), 999999999999⟩ ⟨(41973054582031 : Int), 499999999999⟩ ⟨(34527181852187 : Int), 499999999999⟩ ⟨(96568076199917 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1925.leaf_pos x hmem

/-- Leaf `1926` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1926.ctxC.D := hx
  have hsrc : (pnodes ⟨(81761502936719 : Int), 999999999999⟩ ⟨(1022018786709 : Int), 12499999999⟩ ⟨(66458565109751 : Int), 999999999999⟩ ⟨(18924212901461 : Int), 199999999999⟩).map PNode6.src = C549NLI1926.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1926.c549Cert C549NLI1926.ctxC
      C549NLI1926.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1926.c549Cert C549NLI1926.ctxC
      C549NLI1926.sStepC C549NLI1926.preC C549NLI1926.hstepC
      C549NLI1926.c549Check
      (hpre610_of_preC C549NLI1926.piLit C549NLI1926.preC fun _ => rfl)
      C549NLI1926.piSJet rfl (fun _ _ => rfl) ⟨(81761502936719 : Int), 999999999999⟩ ⟨(1022018786709 : Int), 12499999999⟩ ⟨(66458565109751 : Int), 999999999999⟩ ⟨(18924212901461 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1926.leaf_pos x hmem

/-- Leaf `1927` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1927.ctxC.D := hx
  have hsrc : (pnodes ⟨(8534123315163 : Int), 99999999999⟩ ⟨(85341233151631 : Int), 999999999999⟩ ⟨(7007120010791 : Int), 99999999999⟩ ⟨(9826636793491 : Int), 99999999999⟩).map PNode6.src = C549NLI1927.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1927.c549Cert C549NLI1927.ctxC
      C549NLI1927.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1927.c549Cert C549NLI1927.ctxC
      C549NLI1927.sStepC C549NLI1927.preC C549NLI1927.hstepC
      C549NLI1927.c549Check
      (hpre610_of_preC C549NLI1927.piLit C549NLI1927.preC fun _ => rfl)
      C549NLI1927.piSJet rfl (fun _ _ => rfl) ⟨(8534123315163 : Int), 99999999999⟩ ⟨(85341233151631 : Int), 999999999999⟩ ⟨(7007120010791 : Int), 99999999999⟩ ⟨(9826636793491 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1927.leaf_pos x hmem

/-- Leaf `1928` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1928.ctxC.D := hx
  have hsrc : (pnodes ⟨(10349068034987 : Int), 124999999999⟩ ⟨(82792544279897 : Int), 999999999999⟩ ⟨(1697973457577 : Int), 24999999999⟩ ⟨(19074830113487 : Int), 199999999999⟩).map PNode6.src = C549NLI1928.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1928.c549Cert C549NLI1928.ctxC
      C549NLI1928.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1928.c549Cert C549NLI1928.ctxC
      C549NLI1928.sStepC C549NLI1928.preC C549NLI1928.hstepC
      C549NLI1928.c549Check
      (hpre610_of_preC C549NLI1928.piLit C549NLI1928.preC fun _ => rfl)
      C549NLI1928.piSJet rfl (fun _ _ => rfl) ⟨(10349068034987 : Int), 124999999999⟩ ⟨(82792544279897 : Int), 999999999999⟩ ⟨(1697973457577 : Int), 24999999999⟩ ⟨(19074830113487 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1928.leaf_pos x hmem

/-- Leaf `1929` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1929.ctxC.D := hx
  have hsrc : (pnodes ⟨(1723741569371 : Int), 19999999999⟩ ⟨(86187078468551 : Int), 999999999999⟩ ⟨(17804157763819 : Int), 249999999999⟩ ⟨(98917220194589 : Int), 999999999999⟩).map PNode6.src = C549NLI1929.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1929.c549Cert C549NLI1929.ctxC
      C549NLI1929.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1929.c549Cert C549NLI1929.ctxC
      C549NLI1929.sStepC C549NLI1929.preC C549NLI1929.hstepC
      C549NLI1929.c549Check
      (hpre610_of_preC C549NLI1929.piLit C549NLI1929.preC fun _ => rfl)
      C549NLI1929.piSJet rfl (fun _ _ => rfl) ⟨(1723741569371 : Int), 19999999999⟩ ⟨(86187078468551 : Int), 999999999999⟩ ⟨(17804157763819 : Int), 249999999999⟩ ⟨(98917220194589 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1929.leaf_pos x hmem

/-- Leaf `1930` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1930.ctxC.D := hx
  have hsrc : (pnodes ⟨(16823836490333 : Int), 199999999999⟩ ⟨(42059591225833 : Int), 499999999999⟩ ⟨(8601009392811 : Int), 124999999999⟩ ⟨(24260980127381 : Int), 249999999999⟩).map PNode6.src = C549NLI1930.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1930.c549Cert C549NLI1930.ctxC
      C549NLI1930.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1930.c549Cert C549NLI1930.ctxC
      C549NLI1930.sStepC C549NLI1930.preC C549NLI1930.hstepC
      C549NLI1930.c549Check
      (hpre610_of_preC C549NLI1930.piLit C549NLI1930.preC fun _ => rfl)
      C549NLI1930.piSJet rfl (fun _ _ => rfl) ⟨(16823836490333 : Int), 199999999999⟩ ⟨(42059591225833 : Int), 499999999999⟩ ⟨(8601009392811 : Int), 124999999999⟩ ⟨(24260980127381 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1930.leaf_pos x hmem

/-- Leaf `1931` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1931.ctxC.D := hx
  have hsrc : (pnodes ⟨(87793385460313 : Int), 999999999999⟩ ⟨(43896692730157 : Int), 499999999999⟩ ⟨(7248604923491 : Int), 99999999999⟩ ⟨(100802429174503 : Int), 999999999999⟩).map PNode6.src = C549NLI1931.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1931.c549Cert C549NLI1931.ctxC
      C549NLI1931.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1931.c549Cert C549NLI1931.ctxC
      C549NLI1931.sStepC C549NLI1931.preC C549NLI1931.hstepC
      C549NLI1931.c549Check
      (hpre610_of_preC C549NLI1931.piLit C549NLI1931.preC fun _ => rfl)
      C549NLI1931.piSJet rfl (fun _ _ => rfl) ⟨(87793385460313 : Int), 999999999999⟩ ⟨(43896692730157 : Int), 499999999999⟩ ⟨(7248604923491 : Int), 99999999999⟩ ⟨(100802429174503 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1931.leaf_pos x hmem

/-- Leaf `1932` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1932.ctxC.D := hx
  have hsrc : (pnodes ⟨(41431931367679 : Int), 499999999999⟩ ⟨(82863862735359 : Int), 999999999999⟩ ⟨(33965611932469 : Int), 499999999999⟩ ⟨(95489205248867 : Int), 999999999999⟩).map PNode6.src = C549NLI1932.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1932.c549Cert C549NLI1932.ctxC
      C549NLI1932.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1932.c549Cert C549NLI1932.ctxC
      C549NLI1932.sStepC C549NLI1932.preC C549NLI1932.hstepC
      C549NLI1932.c549Check
      (hpre610_of_preC C549NLI1932.piLit C549NLI1932.preC fun _ => rfl)
      C549NLI1932.piSJet rfl (fun _ _ => rfl) ⟨(41431931367679 : Int), 499999999999⟩ ⟨(82863862735359 : Int), 999999999999⟩ ⟨(33965611932469 : Int), 499999999999⟩ ⟨(95489205248867 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1932.leaf_pos x hmem

/-- Leaf `1933` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1933.ctxC.D := hx
  have hsrc : (pnodes ⟨(86104242492353 : Int), 999999999999⟩ ⟨(43052121246177 : Int), 499999999999⟩ ⟨(71065481816423 : Int), 999999999999⟩ ⟨(38625640063 : Int), 390624999⟩).map PNode6.src = C549NLI1933.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1933.c549Cert C549NLI1933.ctxC
      C549NLI1933.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1933.c549Cert C549NLI1933.ctxC
      C549NLI1933.sStepC C549NLI1933.preC C549NLI1933.hstepC
      C549NLI1933.c549Check
      (hpre610_of_preC C549NLI1933.piLit C549NLI1933.preC fun _ => rfl)
      C549NLI1933.piSJet rfl (fun _ _ => rfl) ⟨(86104242492353 : Int), 999999999999⟩ ⟨(43052121246177 : Int), 499999999999⟩ ⟨(71065481816423 : Int), 999999999999⟩ ⟨(38625640063 : Int), 390624999⟩ hsrc
  rw [← hgen]
  exact C549NLI1933.leaf_pos x hmem

/-- Leaf `1934` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1934.ctxC.D := hx
  have hsrc : (pnodes ⟨(84174780396183 : Int), 999999999999⟩ ⟨(10521847549523 : Int), 124999999999⟩ ⟨(68821068099489 : Int), 999999999999⟩ ⟨(19426217228413 : Int), 199999999999⟩).map PNode6.src = C549NLI1934.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1934.c549Cert C549NLI1934.ctxC
      C549NLI1934.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1934.c549Cert C549NLI1934.ctxC
      C549NLI1934.sStepC C549NLI1934.preC C549NLI1934.hstepC
      C549NLI1934.c549Check
      (hpre610_of_preC C549NLI1934.piLit C549NLI1934.preC fun _ => rfl)
      C549NLI1934.piSJet rfl (fun _ _ => rfl) ⟨(84174780396183 : Int), 999999999999⟩ ⟨(10521847549523 : Int), 124999999999⟩ ⟨(68821068099489 : Int), 999999999999⟩ ⟨(19426217228413 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1934.leaf_pos x hmem

/-- Leaf `1935` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1935.ctxC.D := hx
  have hsrc : (pnodes ⟨(87726074638601 : Int), 999999999999⟩ ⟨(43863037319301 : Int), 499999999999⟩ ⟨(3619103285773 : Int), 49999999999⟩ ⟨(100759937007513 : Int), 999999999999⟩).map PNode6.src = C549NLI1935.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1935.c549Cert C549NLI1935.ctxC
      C549NLI1935.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1935.c549Cert C549NLI1935.ctxC
      C549NLI1935.sStepC C549NLI1935.preC C549NLI1935.hstepC
      C549NLI1935.c549Check
      (hpre610_of_preC C549NLI1935.piLit C549NLI1935.preC fun _ => rfl)
      C549NLI1935.piSJet rfl (fun _ _ => rfl) ⟨(87726074638601 : Int), 999999999999⟩ ⟨(43863037319301 : Int), 499999999999⟩ ⟨(3619103285773 : Int), 49999999999⟩ ⟨(100759937007513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1935.leaf_pos x hmem

/-- Leaf `1936` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1936.ctxC.D := hx
  have hsrc : (pnodes ⟨(86881418057187 : Int), 999999999999⟩ ⟨(21720354514297 : Int), 249999999999⟩ ⟨(68560891427263 : Int), 999999999999⟩ ⟨(101961589699037 : Int), 999999999999⟩).map PNode6.src = C549NLI1936.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1936.c549Cert C549NLI1936.ctxC
      C549NLI1936.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1936.c549Cert C549NLI1936.ctxC
      C549NLI1936.sStepC C549NLI1936.preC C549NLI1936.hstepC
      C549NLI1936.c549Check
      (hpre610_of_preC C549NLI1936.piLit C549NLI1936.preC fun _ => rfl)
      C549NLI1936.piSJet rfl (fun _ _ => rfl) ⟨(86881418057187 : Int), 999999999999⟩ ⟨(21720354514297 : Int), 249999999999⟩ ⟨(68560891427263 : Int), 999999999999⟩ ⟨(101961589699037 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1936.leaf_pos x hmem

/-- Leaf `1937` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1937.ctxC.D := hx
  have hsrc : (pnodes ⟨(1082540116663 : Int), 12499999999⟩ ⟨(86603209333041 : Int), 999999999999⟩ ⟨(17803160317499 : Int), 249999999999⟩ ⟨(99644324760197 : Int), 999999999999⟩).map PNode6.src = C549NLI1937.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1937.c549Cert C549NLI1937.ctxC
      C549NLI1937.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1937.c549Cert C549NLI1937.ctxC
      C549NLI1937.sStepC C549NLI1937.preC C549NLI1937.hstepC
      C549NLI1937.c549Check
      (hpre610_of_preC C549NLI1937.piLit C549NLI1937.preC fun _ => rfl)
      C549NLI1937.piSJet rfl (fun _ _ => rfl) ⟨(1082540116663 : Int), 12499999999⟩ ⟨(86603209333041 : Int), 999999999999⟩ ⟨(17803160317499 : Int), 249999999999⟩ ⟨(99644324760197 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1937.leaf_pos x hmem

/-- Leaf `1938` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1938.ctxC.D := hx
  have hsrc : (pnodes ⟨(45135796397549 : Int), 499999999999⟩ ⟨(90271592795099 : Int), 999999999999⟩ ⟨(37428934728159 : Int), 499999999999⟩ ⟨(103412863377769 : Int), 999999999999⟩).map PNode6.src = C549NLI1938.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1938.c549Cert C549NLI1938.ctxC
      C549NLI1938.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1938.c549Cert C549NLI1938.ctxC
      C549NLI1938.sStepC C549NLI1938.preC C549NLI1938.hstepC
      C549NLI1938.c549Check
      (hpre610_of_preC C549NLI1938.piLit C549NLI1938.preC fun _ => rfl)
      C549NLI1938.piSJet rfl (fun _ _ => rfl) ⟨(45135796397549 : Int), 499999999999⟩ ⟨(90271592795099 : Int), 999999999999⟩ ⟨(37428934728159 : Int), 499999999999⟩ ⟨(103412863377769 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1938.leaf_pos x hmem

/-- Leaf `1939` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1939.ctxC.D := hx
  have hsrc : (pnodes ⟨(81474663416477 : Int), 999999999999⟩ ⟨(40737331708239 : Int), 499999999999⟩ ⟨(64867899956767 : Int), 999999999999⟩ ⟨(47614065970193 : Int), 499999999999⟩).map PNode6.src = C549NLI1939.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1939.c549Cert C549NLI1939.ctxC
      C549NLI1939.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1939.c549Cert C549NLI1939.ctxC
      C549NLI1939.sStepC C549NLI1939.preC C549NLI1939.hstepC
      C549NLI1939.c549Check
      (hpre610_of_preC C549NLI1939.piLit C549NLI1939.preC fun _ => rfl)
      C549NLI1939.piSJet rfl (fun _ _ => rfl) ⟨(81474663416477 : Int), 999999999999⟩ ⟨(40737331708239 : Int), 499999999999⟩ ⟨(64867899956767 : Int), 999999999999⟩ ⟨(47614065970193 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1939.leaf_pos x hmem

/-- Leaf `1940` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1940.ctxC.D := hx
  have hsrc : (pnodes ⟨(10415812210787 : Int), 124999999999⟩ ⟨(83326497686297 : Int), 999999999999⟩ ⟨(66415084504021 : Int), 999999999999⟩ ⟨(97342934944723 : Int), 999999999999⟩).map PNode6.src = C549NLI1940.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1940.c549Cert C549NLI1940.ctxC
      C549NLI1940.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1940.c549Cert C549NLI1940.ctxC
      C549NLI1940.sStepC C549NLI1940.preC C549NLI1940.hstepC
      C549NLI1940.c549Check
      (hpre610_of_preC C549NLI1940.piLit C549NLI1940.preC fun _ => rfl)
      C549NLI1940.piSJet rfl (fun _ _ => rfl) ⟨(10415812210787 : Int), 124999999999⟩ ⟨(83326497686297 : Int), 999999999999⟩ ⟨(66415084504021 : Int), 999999999999⟩ ⟨(97342934944723 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1940.leaf_pos x hmem

/-- Leaf `1941` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1941.ctxC.D := hx
  have hsrc : (pnodes ⟨(20785609309617 : Int), 249999999999⟩ ⟨(83142437238469 : Int), 999999999999⟩ ⟨(2651651686249 : Int), 39999999999⟩ ⟨(48556138448613 : Int), 499999999999⟩).map PNode6.src = C549NLI1941.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1941.c549Cert C549NLI1941.ctxC
      C549NLI1941.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1941.c549Cert C549NLI1941.ctxC
      C549NLI1941.sStepC C549NLI1941.preC C549NLI1941.hstepC
      C549NLI1941.c549Check
      (hpre610_of_preC C549NLI1941.piLit C549NLI1941.preC fun _ => rfl)
      C549NLI1941.piSJet rfl (fun _ _ => rfl) ⟨(20785609309617 : Int), 249999999999⟩ ⟨(83142437238469 : Int), 999999999999⟩ ⟨(2651651686249 : Int), 39999999999⟩ ⟨(48556138448613 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1941.leaf_pos x hmem

/-- Leaf `1942` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1942.ctxC.D := hx
  have hsrc : (pnodes ⟨(266292854153 : Int), 3124999999⟩ ⟨(85213713328961 : Int), 999999999999⟩ ⟨(68079532084531 : Int), 999999999999⟩ ⟨(49719038581241 : Int), 499999999999⟩).map PNode6.src = C549NLI1942.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1942.c549Cert C549NLI1942.ctxC
      C549NLI1942.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1942.c549Cert C549NLI1942.ctxC
      C549NLI1942.sStepC C549NLI1942.preC C549NLI1942.hstepC
      C549NLI1942.c549Check
      (hpre610_of_preC C549NLI1942.piLit C549NLI1942.preC fun _ => rfl)
      C549NLI1942.piSJet rfl (fun _ _ => rfl) ⟨(266292854153 : Int), 3124999999⟩ ⟨(85213713328961 : Int), 999999999999⟩ ⟨(68079532084531 : Int), 999999999999⟩ ⟨(49719038581241 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1942.leaf_pos x hmem

/-- Leaf `1943` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1943.ctxC.D := hx
  have hsrc : (pnodes ⟨(83637801665993 : Int), 999999999999⟩ ⟨(41818900832997 : Int), 499999999999⟩ ⟨(16721259395983 : Int), 249999999999⟩ ⟨(12194360557777 : Int), 124999999999⟩).map PNode6.src = C549NLI1943.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1943.c549Cert C549NLI1943.ctxC
      C549NLI1943.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1943.c549Cert C549NLI1943.ctxC
      C549NLI1943.sStepC C549NLI1943.preC C549NLI1943.hstepC
      C549NLI1943.c549Check
      (hpre610_of_preC C549NLI1943.piLit C549NLI1943.preC fun _ => rfl)
      C549NLI1943.piSJet rfl (fun _ _ => rfl) ⟨(83637801665993 : Int), 999999999999⟩ ⟨(41818900832997 : Int), 499999999999⟩ ⟨(16721259395983 : Int), 249999999999⟩ ⟨(12194360557777 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1943.leaf_pos x hmem

/-- Leaf `1944` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1944.ctxC.D := hx
  have hsrc : (pnodes ⟨(42822649982009 : Int), 499999999999⟩ ⟨(85645299964019 : Int), 999999999999⟩ ⟨(68593575513633 : Int), 999999999999⟩ ⟨(99825629024359 : Int), 999999999999⟩).map PNode6.src = C549NLI1944.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1944.c549Cert C549NLI1944.ctxC
      C549NLI1944.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1944.c549Cert C549NLI1944.ctxC
      C549NLI1944.sStepC C549NLI1944.preC C549NLI1944.hstepC
      C549NLI1944.c549Check
      (hpre610_of_preC C549NLI1944.piLit C549NLI1944.preC fun _ => rfl)
      C549NLI1944.piSJet rfl (fun _ _ => rfl) ⟨(42822649982009 : Int), 499999999999⟩ ⟨(85645299964019 : Int), 999999999999⟩ ⟨(68593575513633 : Int), 999999999999⟩ ⟨(99825629024359 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1944.leaf_pos x hmem

/-- Leaf `1945` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1945.ctxC.D := hx
  have hsrc : (pnodes ⟨(85479214970381 : Int), 999999999999⟩ ⟨(42739607485191 : Int), 499999999999⟩ ⟨(547646192771 : Int), 7999999999⟩ ⟨(49817665984999 : Int), 499999999999⟩).map PNode6.src = C549NLI1945.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1945.c549Cert C549NLI1945.ctxC
      C549NLI1945.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1945.c549Cert C549NLI1945.ctxC
      C549NLI1945.sStepC C549NLI1945.preC C549NLI1945.hstepC
      C549NLI1945.c549Check
      (hpre610_of_preC C549NLI1945.piLit C549NLI1945.preC fun _ => rfl)
      C549NLI1945.piSJet rfl (fun _ _ => rfl) ⟨(85479214970381 : Int), 999999999999⟩ ⟨(42739607485191 : Int), 499999999999⟩ ⟨(547646192771 : Int), 7999999999⟩ ⟨(49817665984999 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1945.leaf_pos x hmem

/-- Leaf `1946` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1946.ctxC.D := hx
  have hsrc : (pnodes ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(70374800118851 : Int), 999999999999⟩ ⟨(102071689028067 : Int), 999999999999⟩).map PNode6.src = C549NLI1946.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1946.c549Cert C549NLI1946.ctxC
      C549NLI1946.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1946.c549Cert C549NLI1946.ctxC
      C549NLI1946.sStepC C549NLI1946.preC C549NLI1946.hstepC
      C549NLI1946.c549Check
      (hpre610_of_preC C549NLI1946.piLit C549NLI1946.preC fun _ => rfl)
      C549NLI1946.piSJet rfl (fun _ _ => rfl) ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(70374800118851 : Int), 999999999999⟩ ⟨(102071689028067 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1946.leaf_pos x hmem

/-- Leaf `1947` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1947.ctxC.D := hx
  have hsrc : (pnodes ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(35119283203263 : Int), 499999999999⟩ ⟨(6385342707487 : Int), 62499999999⟩).map PNode6.src = C549NLI1947.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1947.c549Cert C549NLI1947.ctxC
      C549NLI1947.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1947.c549Cert C549NLI1947.ctxC
      C549NLI1947.sStepC C549NLI1947.preC C549NLI1947.hstepC
      C549NLI1947.c549Check
      (hpre610_of_preC C549NLI1947.piLit C549NLI1947.preC fun _ => rfl)
      C549NLI1947.piSJet rfl (fun _ _ => rfl) ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(35119283203263 : Int), 499999999999⟩ ⟨(6385342707487 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1947.leaf_pos x hmem

/-- Leaf `1948` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1948.ctxC.D := hx
  have hsrc : (pnodes ⟨(44746088599797 : Int), 499999999999⟩ ⟨(17898435439919 : Int), 199999999999⟩ ⟨(35850614489281 : Int), 499999999999⟩ ⟨(26072774740631 : Int), 249999999999⟩).map PNode6.src = C549NLI1948.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1948.c549Cert C549NLI1948.ctxC
      C549NLI1948.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1948.c549Cert C549NLI1948.ctxC
      C549NLI1948.sStepC C549NLI1948.preC C549NLI1948.hstepC
      C549NLI1948.c549Check
      (hpre610_of_preC C549NLI1948.piLit C549NLI1948.preC fun _ => rfl)
      C549NLI1948.piSJet rfl (fun _ _ => rfl) ⟨(44746088599797 : Int), 499999999999⟩ ⟨(17898435439919 : Int), 199999999999⟩ ⟨(35850614489281 : Int), 499999999999⟩ ⟨(26072774740631 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1948.leaf_pos x hmem

/-- Leaf `1949` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1949.ctxC.D := hx
  have hsrc : (pnodes ⟨(17939052088417 : Int), 199999999999⟩ ⟨(44847630221043 : Int), 499999999999⟩ ⟨(14412320187481 : Int), 199999999999⟩ ⟨(52195797632293 : Int), 499999999999⟩).map PNode6.src = C549NLI1949.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1949.c549Cert C549NLI1949.ctxC
      C549NLI1949.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1949.c549Cert C549NLI1949.ctxC
      C549NLI1949.sStepC C549NLI1949.preC C549NLI1949.hstepC
      C549NLI1949.c549Check
      (hpre610_of_preC C549NLI1949.piLit C549NLI1949.preC fun _ => rfl)
      C549NLI1949.piSJet rfl (fun _ _ => rfl) ⟨(17939052088417 : Int), 199999999999⟩ ⟨(44847630221043 : Int), 499999999999⟩ ⟨(14412320187481 : Int), 199999999999⟩ ⟨(52195797632293 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1949.leaf_pos x hmem

/-- Leaf `1950` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1950.ctxC.D := hx
  have hsrc : (pnodes ⟨(2867787807657 : Int), 31249999999⟩ ⟨(3670768393801 : Int), 39999999999⟩ ⟨(3689888855421 : Int), 49999999999⟩ ⟨(106757031829367 : Int), 999999999999⟩).map PNode6.src = C549NLI1950.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1950.c549Cert C549NLI1950.ctxC
      C549NLI1950.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1950.c549Cert C549NLI1950.ctxC
      C549NLI1950.sStepC C549NLI1950.preC C549NLI1950.hstepC
      C549NLI1950.c549Check
      (hpre610_of_preC C549NLI1950.piLit C549NLI1950.preC fun _ => rfl)
      C549NLI1950.piSJet rfl (fun _ _ => rfl) ⟨(2867787807657 : Int), 31249999999⟩ ⟨(3670768393801 : Int), 39999999999⟩ ⟨(3689888855421 : Int), 49999999999⟩ ⟨(106757031829367 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1950.leaf_pos x hmem

/-- Leaf `1951` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1951.ctxC.D := hx
  have hsrc : (pnodes ⟨(90094798900271 : Int), 999999999999⟩ ⟨(5630924931267 : Int), 62499999999⟩ ⟨(9067196778537 : Int), 124999999999⟩ ⟨(10474944344881 : Int), 99999999999⟩).map PNode6.src = C549NLI1951.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1951.c549Cert C549NLI1951.ctxC
      C549NLI1951.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1951.c549Cert C549NLI1951.ctxC
      C549NLI1951.sStepC C549NLI1951.preC C549NLI1951.hstepC
      C549NLI1951.c549Check
      (hpre610_of_preC C549NLI1951.piLit C549NLI1951.preC fun _ => rfl)
      C549NLI1951.piSJet rfl (fun _ _ => rfl) ⟨(90094798900271 : Int), 999999999999⟩ ⟨(5630924931267 : Int), 62499999999⟩ ⟨(9067196778537 : Int), 124999999999⟩ ⟨(10474944344881 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1951.leaf_pos x hmem

/-- Leaf `1952` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1952.ctxC.D := hx
  have hsrc : (pnodes ⟨(92106409527141 : Int), 999999999999⟩ ⟨(46053204763571 : Int), 499999999999⟩ ⟨(37090324418893 : Int), 499999999999⟩ ⟨(1672999963953 : Int), 15624999999⟩).map PNode6.src = C549NLI1952.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1952.c549Cert C549NLI1952.ctxC
      C549NLI1952.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1952.c549Cert C549NLI1952.ctxC
      C549NLI1952.sStepC C549NLI1952.preC C549NLI1952.hstepC
      C549NLI1952.c549Check
      (hpre610_of_preC C549NLI1952.piLit C549NLI1952.preC fun _ => rfl)
      C549NLI1952.piSJet rfl (fun _ _ => rfl) ⟨(92106409527141 : Int), 999999999999⟩ ⟨(46053204763571 : Int), 499999999999⟩ ⟨(37090324418893 : Int), 499999999999⟩ ⟨(1672999963953 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1952.leaf_pos x hmem

/-- Leaf `1953` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1953.ctxC.D := hx
  have hsrc : (pnodes ⟨(9229042789561 : Int), 99999999999⟩ ⟨(92290427895611 : Int), 999999999999⟩ ⟨(14902668764907 : Int), 199999999999⟩ ⟨(107157863707693 : Int), 999999999999⟩).map PNode6.src = C549NLI1953.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1953.c549Cert C549NLI1953.ctxC
      C549NLI1953.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1953.c549Cert C549NLI1953.ctxC
      C549NLI1953.sStepC C549NLI1953.preC C549NLI1953.hstepC
      C549NLI1953.c549Check
      (hpre610_of_preC C549NLI1953.piLit C549NLI1953.preC fun _ => rfl)
      C549NLI1953.piSJet rfl (fun _ _ => rfl) ⟨(9229042789561 : Int), 99999999999⟩ ⟨(92290427895611 : Int), 999999999999⟩ ⟨(14902668764907 : Int), 199999999999⟩ ⟨(107157863707693 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1953.leaf_pos x hmem

/-- Leaf `1954` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1954.ctxC.D := hx
  have hsrc : (pnodes ⟨(94510556517203 : Int), 999999999999⟩ ⟨(23627639129301 : Int), 249999999999⟩ ⟨(76400742499291 : Int), 999999999999⟩ ⟨(10966958161651 : Int), 99999999999⟩).map PNode6.src = C549NLI1954.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1954.c549Cert C549NLI1954.ctxC
      C549NLI1954.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1954.c549Cert C549NLI1954.ctxC
      C549NLI1954.sStepC C549NLI1954.preC C549NLI1954.hstepC
      C549NLI1954.c549Check
      (hpre610_of_preC C549NLI1954.piLit C549NLI1954.preC fun _ => rfl)
      C549NLI1954.piSJet rfl (fun _ _ => rfl) ⟨(94510556517203 : Int), 999999999999⟩ ⟨(23627639129301 : Int), 249999999999⟩ ⟨(76400742499291 : Int), 999999999999⟩ ⟨(10966958161651 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1954.leaf_pos x hmem

/-- Leaf `1955` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1955.ctxC.D := hx
  have hsrc : (pnodes ⟨(81474663416477 : Int), 999999999999⟩ ⟨(40737331708239 : Int), 499999999999⟩ ⟨(64867899956767 : Int), 999999999999⟩ ⟨(47614065970193 : Int), 499999999999⟩).map PNode6.src = C549NLI1955.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1955.c549Cert C549NLI1955.ctxC
      C549NLI1955.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1955.c549Cert C549NLI1955.ctxC
      C549NLI1955.sStepC C549NLI1955.preC C549NLI1955.hstepC
      C549NLI1955.c549Check
      (hpre610_of_preC C549NLI1955.piLit C549NLI1955.preC fun _ => rfl)
      C549NLI1955.piSJet rfl (fun _ _ => rfl) ⟨(81474663416477 : Int), 999999999999⟩ ⟨(40737331708239 : Int), 499999999999⟩ ⟨(64867899956767 : Int), 999999999999⟩ ⟨(47614065970193 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1955.leaf_pos x hmem

/-- Leaf `1956` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1956.ctxC.D := hx
  have hsrc : (pnodes ⟨(10415812210787 : Int), 124999999999⟩ ⟨(83326497686297 : Int), 999999999999⟩ ⟨(66415084504021 : Int), 999999999999⟩ ⟨(97342934944723 : Int), 999999999999⟩).map PNode6.src = C549NLI1956.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1956.c549Cert C549NLI1956.ctxC
      C549NLI1956.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1956.c549Cert C549NLI1956.ctxC
      C549NLI1956.sStepC C549NLI1956.preC C549NLI1956.hstepC
      C549NLI1956.c549Check
      (hpre610_of_preC C549NLI1956.piLit C549NLI1956.preC fun _ => rfl)
      C549NLI1956.piSJet rfl (fun _ _ => rfl) ⟨(10415812210787 : Int), 124999999999⟩ ⟨(83326497686297 : Int), 999999999999⟩ ⟨(66415084504021 : Int), 999999999999⟩ ⟨(97342934944723 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1956.leaf_pos x hmem

/-- Leaf `1957` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1957.ctxC.D := hx
  have hsrc : (pnodes ⟨(83637801665993 : Int), 999999999999⟩ ⟨(41818900832997 : Int), 499999999999⟩ ⟨(16721259395983 : Int), 249999999999⟩ ⟨(12194360557777 : Int), 124999999999⟩).map PNode6.src = C549NLI1957.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1957.c549Cert C549NLI1957.ctxC
      C549NLI1957.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1957.c549Cert C549NLI1957.ctxC
      C549NLI1957.sStepC C549NLI1957.preC C549NLI1957.hstepC
      C549NLI1957.c549Check
      (hpre610_of_preC C549NLI1957.piLit C549NLI1957.preC fun _ => rfl)
      C549NLI1957.piSJet rfl (fun _ _ => rfl) ⟨(83637801665993 : Int), 999999999999⟩ ⟨(41818900832997 : Int), 499999999999⟩ ⟨(16721259395983 : Int), 249999999999⟩ ⟨(12194360557777 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1957.leaf_pos x hmem

/-- Leaf `1958` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1958.ctxC.D := hx
  have hsrc : (pnodes ⟨(42822649982009 : Int), 499999999999⟩ ⟨(85645299964019 : Int), 999999999999⟩ ⟨(68593575513633 : Int), 999999999999⟩ ⟨(99825629024359 : Int), 999999999999⟩).map PNode6.src = C549NLI1958.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1958.c549Cert C549NLI1958.ctxC
      C549NLI1958.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1958.c549Cert C549NLI1958.ctxC
      C549NLI1958.sStepC C549NLI1958.preC C549NLI1958.hstepC
      C549NLI1958.c549Check
      (hpre610_of_preC C549NLI1958.piLit C549NLI1958.preC fun _ => rfl)
      C549NLI1958.piSJet rfl (fun _ _ => rfl) ⟨(42822649982009 : Int), 499999999999⟩ ⟨(85645299964019 : Int), 999999999999⟩ ⟨(68593575513633 : Int), 999999999999⟩ ⟨(99825629024359 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1958.leaf_pos x hmem

/-- Leaf `1959` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1959.ctxC.D := hx
  have hsrc : (pnodes ⟨(20785609309617 : Int), 249999999999⟩ ⟨(83142437238469 : Int), 999999999999⟩ ⟨(2651651686249 : Int), 39999999999⟩ ⟨(48556138448613 : Int), 499999999999⟩).map PNode6.src = C549NLI1959.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1959.c549Cert C549NLI1959.ctxC
      C549NLI1959.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1959.c549Cert C549NLI1959.ctxC
      C549NLI1959.sStepC C549NLI1959.preC C549NLI1959.hstepC
      C549NLI1959.c549Check
      (hpre610_of_preC C549NLI1959.piLit C549NLI1959.preC fun _ => rfl)
      C549NLI1959.piSJet rfl (fun _ _ => rfl) ⟨(20785609309617 : Int), 249999999999⟩ ⟨(83142437238469 : Int), 999999999999⟩ ⟨(2651651686249 : Int), 39999999999⟩ ⟨(48556138448613 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1959.leaf_pos x hmem

/-- Leaf `1960` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1960.ctxC.D := hx
  have hsrc : (pnodes ⟨(266292854153 : Int), 3124999999⟩ ⟨(85213713328961 : Int), 999999999999⟩ ⟨(68079532084531 : Int), 999999999999⟩ ⟨(49719038581241 : Int), 499999999999⟩).map PNode6.src = C549NLI1960.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1960.c549Cert C549NLI1960.ctxC
      C549NLI1960.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1960.c549Cert C549NLI1960.ctxC
      C549NLI1960.sStepC C549NLI1960.preC C549NLI1960.hstepC
      C549NLI1960.c549Check
      (hpre610_of_preC C549NLI1960.piLit C549NLI1960.preC fun _ => rfl)
      C549NLI1960.piSJet rfl (fun _ _ => rfl) ⟨(266292854153 : Int), 3124999999⟩ ⟨(85213713328961 : Int), 999999999999⟩ ⟨(68079532084531 : Int), 999999999999⟩ ⟨(49719038581241 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1960.leaf_pos x hmem

/-- Leaf `1961` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1961.ctxC.D := hx
  have hsrc : (pnodes ⟨(85479214970381 : Int), 999999999999⟩ ⟨(42739607485191 : Int), 499999999999⟩ ⟨(547646192771 : Int), 7999999999⟩ ⟨(49817665984999 : Int), 499999999999⟩).map PNode6.src = C549NLI1961.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1961.c549Cert C549NLI1961.ctxC
      C549NLI1961.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1961.c549Cert C549NLI1961.ctxC
      C549NLI1961.sStepC C549NLI1961.preC C549NLI1961.hstepC
      C549NLI1961.c549Check
      (hpre610_of_preC C549NLI1961.piLit C549NLI1961.preC fun _ => rfl)
      C549NLI1961.piSJet rfl (fun _ _ => rfl) ⟨(85479214970381 : Int), 999999999999⟩ ⟨(42739607485191 : Int), 499999999999⟩ ⟨(547646192771 : Int), 7999999999⟩ ⟨(49817665984999 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1961.leaf_pos x hmem

/-- Leaf `1962` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1962.ctxC.D := hx
  have hsrc : (pnodes ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(70374800118851 : Int), 999999999999⟩ ⟨(102071689028067 : Int), 999999999999⟩).map PNode6.src = C549NLI1962.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1962.c549Cert C549NLI1962.ctxC
      C549NLI1962.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1962.c549Cert C549NLI1962.ctxC
      C549NLI1962.sStepC C549NLI1962.preC C549NLI1962.hstepC
      C549NLI1962.c549Check
      (hpre610_of_preC C549NLI1962.piLit C549NLI1962.preC fun _ => rfl)
      C549NLI1962.piSJet rfl (fun _ _ => rfl) ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(70374800118851 : Int), 999999999999⟩ ⟨(102071689028067 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1962.leaf_pos x hmem

/-- Leaf `1963` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1963.ctxC.D := hx
  have hsrc : (pnodes ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(35119283203263 : Int), 499999999999⟩ ⟨(6385342707487 : Int), 62499999999⟩).map PNode6.src = C549NLI1963.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1963.c549Cert C549NLI1963.ctxC
      C549NLI1963.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1963.c549Cert C549NLI1963.ctxC
      C549NLI1963.sStepC C549NLI1963.preC C549NLI1963.hstepC
      C549NLI1963.c549Check
      (hpre610_of_preC C549NLI1963.piLit C549NLI1963.preC fun _ => rfl)
      C549NLI1963.piSJet rfl (fun _ _ => rfl) ⟨(43833837090783 : Int), 499999999999⟩ ⟨(87667674181567 : Int), 999999999999⟩ ⟨(35119283203263 : Int), 499999999999⟩ ⟨(6385342707487 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1963.leaf_pos x hmem

/-- Leaf `1964` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1964.ctxC.D := hx
  have hsrc : (pnodes ⟨(44746088599797 : Int), 499999999999⟩ ⟨(17898435439919 : Int), 199999999999⟩ ⟨(35850614489281 : Int), 499999999999⟩ ⟨(26072774740631 : Int), 249999999999⟩).map PNode6.src = C549NLI1964.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1964.c549Cert C549NLI1964.ctxC
      C549NLI1964.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1964.c549Cert C549NLI1964.ctxC
      C549NLI1964.sStepC C549NLI1964.preC C549NLI1964.hstepC
      C549NLI1964.c549Check
      (hpre610_of_preC C549NLI1964.piLit C549NLI1964.preC fun _ => rfl)
      C549NLI1964.piSJet rfl (fun _ _ => rfl) ⟨(44746088599797 : Int), 499999999999⟩ ⟨(17898435439919 : Int), 199999999999⟩ ⟨(35850614489281 : Int), 499999999999⟩ ⟨(26072774740631 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1964.leaf_pos x hmem

/-- Leaf `1965` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1965.ctxC.D := hx
  have hsrc : (pnodes ⟨(90094798900271 : Int), 999999999999⟩ ⟨(5630924931267 : Int), 62499999999⟩ ⟨(9067196778537 : Int), 124999999999⟩ ⟨(10474944344881 : Int), 99999999999⟩).map PNode6.src = C549NLI1965.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1965.c549Cert C549NLI1965.ctxC
      C549NLI1965.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1965.c549Cert C549NLI1965.ctxC
      C549NLI1965.sStepC C549NLI1965.preC C549NLI1965.hstepC
      C549NLI1965.c549Check
      (hpre610_of_preC C549NLI1965.piLit C549NLI1965.preC fun _ => rfl)
      C549NLI1965.piSJet rfl (fun _ _ => rfl) ⟨(90094798900271 : Int), 999999999999⟩ ⟨(5630924931267 : Int), 62499999999⟩ ⟨(9067196778537 : Int), 124999999999⟩ ⟨(10474944344881 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1965.leaf_pos x hmem

/-- Leaf `1966` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1966.ctxC.D := hx
  have hsrc : (pnodes ⟨(92106409527141 : Int), 999999999999⟩ ⟨(46053204763571 : Int), 499999999999⟩ ⟨(37090324418893 : Int), 499999999999⟩ ⟨(1672999963953 : Int), 15624999999⟩).map PNode6.src = C549NLI1966.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1966.c549Cert C549NLI1966.ctxC
      C549NLI1966.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1966.c549Cert C549NLI1966.ctxC
      C549NLI1966.sStepC C549NLI1966.preC C549NLI1966.hstepC
      C549NLI1966.c549Check
      (hpre610_of_preC C549NLI1966.piLit C549NLI1966.preC fun _ => rfl)
      C549NLI1966.piSJet rfl (fun _ _ => rfl) ⟨(92106409527141 : Int), 999999999999⟩ ⟨(46053204763571 : Int), 499999999999⟩ ⟨(37090324418893 : Int), 499999999999⟩ ⟨(1672999963953 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1966.leaf_pos x hmem

/-- Leaf `1967` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1967.ctxC.D := hx
  have hsrc : (pnodes ⟨(17939052088417 : Int), 199999999999⟩ ⟨(44847630221043 : Int), 499999999999⟩ ⟨(14412320187481 : Int), 199999999999⟩ ⟨(52195797632293 : Int), 499999999999⟩).map PNode6.src = C549NLI1967.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1967.c549Cert C549NLI1967.ctxC
      C549NLI1967.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1967.c549Cert C549NLI1967.ctxC
      C549NLI1967.sStepC C549NLI1967.preC C549NLI1967.hstepC
      C549NLI1967.c549Check
      (hpre610_of_preC C549NLI1967.piLit C549NLI1967.preC fun _ => rfl)
      C549NLI1967.piSJet rfl (fun _ _ => rfl) ⟨(17939052088417 : Int), 199999999999⟩ ⟨(44847630221043 : Int), 499999999999⟩ ⟨(14412320187481 : Int), 199999999999⟩ ⟨(52195797632293 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1967.leaf_pos x hmem

/-- Leaf `1968` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1968.ctxC.D := hx
  have hsrc : (pnodes ⟨(2867787807657 : Int), 31249999999⟩ ⟨(3670768393801 : Int), 39999999999⟩ ⟨(3689888855421 : Int), 49999999999⟩ ⟨(106757031829367 : Int), 999999999999⟩).map PNode6.src = C549NLI1968.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1968.c549Cert C549NLI1968.ctxC
      C549NLI1968.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1968.c549Cert C549NLI1968.ctxC
      C549NLI1968.sStepC C549NLI1968.preC C549NLI1968.hstepC
      C549NLI1968.c549Check
      (hpre610_of_preC C549NLI1968.piLit C549NLI1968.preC fun _ => rfl)
      C549NLI1968.piSJet rfl (fun _ _ => rfl) ⟨(2867787807657 : Int), 31249999999⟩ ⟨(3670768393801 : Int), 39999999999⟩ ⟨(3689888855421 : Int), 49999999999⟩ ⟨(106757031829367 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1968.leaf_pos x hmem

/-- Leaf `1969` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1969.ctxC.D := hx
  have hsrc : (pnodes ⟨(9229042789561 : Int), 99999999999⟩ ⟨(92290427895611 : Int), 999999999999⟩ ⟨(14902668764907 : Int), 199999999999⟩ ⟨(107157863707693 : Int), 999999999999⟩).map PNode6.src = C549NLI1969.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1969.c549Cert C549NLI1969.ctxC
      C549NLI1969.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1969.c549Cert C549NLI1969.ctxC
      C549NLI1969.sStepC C549NLI1969.preC C549NLI1969.hstepC
      C549NLI1969.c549Check
      (hpre610_of_preC C549NLI1969.piLit C549NLI1969.preC fun _ => rfl)
      C549NLI1969.piSJet rfl (fun _ _ => rfl) ⟨(9229042789561 : Int), 99999999999⟩ ⟨(92290427895611 : Int), 999999999999⟩ ⟨(14902668764907 : Int), 199999999999⟩ ⟨(107157863707693 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1969.leaf_pos x hmem

/-- Leaf `1970` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1970.ctxC.D := hx
  have hsrc : (pnodes ⟨(94510556517203 : Int), 999999999999⟩ ⟨(23627639129301 : Int), 249999999999⟩ ⟨(76400742499291 : Int), 999999999999⟩ ⟨(10966958161651 : Int), 99999999999⟩).map PNode6.src = C549NLI1970.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1970.c549Cert C549NLI1970.ctxC
      C549NLI1970.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1970.c549Cert C549NLI1970.ctxC
      C549NLI1970.sStepC C549NLI1970.preC C549NLI1970.hstepC
      C549NLI1970.c549Check
      (hpre610_of_preC C549NLI1970.piLit C549NLI1970.preC fun _ => rfl)
      C549NLI1970.piSJet rfl (fun _ _ => rfl) ⟨(94510556517203 : Int), 999999999999⟩ ⟨(23627639129301 : Int), 249999999999⟩ ⟨(76400742499291 : Int), 999999999999⟩ ⟨(10966958161651 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1970.leaf_pos x hmem

/-- Leaf `1971` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1971.ctxC.D := hx
  have hsrc : (pnodes ⟨(86781286852483 : Int), 999999999999⟩ ⟨(21695321713121 : Int), 249999999999⟩ ⟨(35381141825177 : Int), 499999999999⟩ ⟨(25068260196079 : Int), 249999999999⟩).map PNode6.src = C549NLI1971.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1971.c549Cert C549NLI1971.ctxC
      C549NLI1971.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1971.c549Cert C549NLI1971.ctxC
      C549NLI1971.sStepC C549NLI1971.preC C549NLI1971.hstepC
      C549NLI1971.c549Check
      (hpre610_of_preC C549NLI1971.piLit C549NLI1971.preC fun _ => rfl)
      C549NLI1971.piSJet rfl (fun _ _ => rfl) ⟨(86781286852483 : Int), 999999999999⟩ ⟨(21695321713121 : Int), 249999999999⟩ ⟨(35381141825177 : Int), 499999999999⟩ ⟨(25068260196079 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1971.leaf_pos x hmem

/-- Leaf `1972` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1972.ctxC.D := hx
  have hsrc : (pnodes ⟨(17792532048813 : Int), 199999999999⟩ ⟨(44481330122033 : Int), 499999999999⟩ ⟨(14542728074763 : Int), 199999999999⟩ ⟨(102671497208279 : Int), 999999999999⟩).map PNode6.src = C549NLI1972.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1972.c549Cert C549NLI1972.ctxC
      C549NLI1972.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1972.c549Cert C549NLI1972.ctxC
      C549NLI1972.sStepC C549NLI1972.preC C549NLI1972.hstepC
      C549NLI1972.c549Check
      (hpre610_of_preC C549NLI1972.piLit C549NLI1972.preC fun _ => rfl)
      C549NLI1972.piSJet rfl (fun _ _ => rfl) ⟨(17792532048813 : Int), 199999999999⟩ ⟨(44481330122033 : Int), 499999999999⟩ ⟨(14542728074763 : Int), 199999999999⟩ ⟨(102671497208279 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1972.leaf_pos x hmem

/-- Leaf `1973` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1973.ctxC.D := hx
  have hsrc : (pnodes ⟨(44420128044447 : Int), 499999999999⟩ ⟨(17768051217779 : Int), 199999999999⟩ ⟨(72574627440581 : Int), 999999999999⟩ ⟨(102557816161137 : Int), 999999999999⟩).map PNode6.src = C549NLI1973.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1973.c549Cert C549NLI1973.ctxC
      C549NLI1973.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1973.c549Cert C549NLI1973.ctxC
      C549NLI1973.sStepC C549NLI1973.preC C549NLI1973.hstepC
      C549NLI1973.c549Check
      (hpre610_of_preC C549NLI1973.piLit C549NLI1973.preC fun _ => rfl)
      C549NLI1973.piSJet rfl (fun _ _ => rfl) ⟨(44420128044447 : Int), 499999999999⟩ ⟨(17768051217779 : Int), 199999999999⟩ ⟨(72574627440581 : Int), 999999999999⟩ ⟨(102557816161137 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1973.leaf_pos x hmem

/-- Leaf `1974` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1974.ctxC.D := hx
  have hsrc : (pnodes ⟨(91211193958799 : Int), 999999999999⟩ ⟨(228027984897 : Int), 2499999999⟩ ⟨(74725229229907 : Int), 999999999999⟩ ⟨(6571453393311 : Int), 62499999999⟩).map PNode6.src = C549NLI1974.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1974.c549Cert C549NLI1974.ctxC
      C549NLI1974.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1974.c549Cert C549NLI1974.ctxC
      C549NLI1974.sStepC C549NLI1974.preC C549NLI1974.hstepC
      C549NLI1974.c549Check
      (hpre610_of_preC C549NLI1974.piLit C549NLI1974.preC fun _ => rfl)
      C549NLI1974.piSJet rfl (fun _ _ => rfl) ⟨(91211193958799 : Int), 999999999999⟩ ⟨(228027984897 : Int), 2499999999⟩ ⟨(74725229229907 : Int), 999999999999⟩ ⟨(6571453393311 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1974.leaf_pos x hmem

/-- Leaf `1975` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1975.ctxC.D := hx
  have hsrc : (pnodes ⟨(44420128044447 : Int), 499999999999⟩ ⟨(17768051217779 : Int), 199999999999⟩ ⟨(72574627440581 : Int), 999999999999⟩ ⟨(102557816161137 : Int), 999999999999⟩).map PNode6.src = C549NLI1975.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1975.c549Cert C549NLI1975.ctxC
      C549NLI1975.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1975.c549Cert C549NLI1975.ctxC
      C549NLI1975.sStepC C549NLI1975.preC C549NLI1975.hstepC
      C549NLI1975.c549Check
      (hpre610_of_preC C549NLI1975.piLit C549NLI1975.preC fun _ => rfl)
      C549NLI1975.piSJet rfl (fun _ _ => rfl) ⟨(44420128044447 : Int), 499999999999⟩ ⟨(17768051217779 : Int), 199999999999⟩ ⟨(72574627440581 : Int), 999999999999⟩ ⟨(102557816161137 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1975.leaf_pos x hmem

/-- Leaf `1976` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1976.ctxC.D := hx
  have hsrc : (pnodes ⟨(91211193958799 : Int), 999999999999⟩ ⟨(228027984897 : Int), 2499999999⟩ ⟨(74725229229907 : Int), 999999999999⟩ ⟨(6571453393311 : Int), 62499999999⟩).map PNode6.src = C549NLI1976.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1976.c549Cert C549NLI1976.ctxC
      C549NLI1976.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1976.c549Cert C549NLI1976.ctxC
      C549NLI1976.sStepC C549NLI1976.preC C549NLI1976.hstepC
      C549NLI1976.c549Check
      (hpre610_of_preC C549NLI1976.piLit C549NLI1976.preC fun _ => rfl)
      C549NLI1976.piSJet rfl (fun _ _ => rfl) ⟨(91211193958799 : Int), 999999999999⟩ ⟨(228027984897 : Int), 2499999999⟩ ⟨(74725229229907 : Int), 999999999999⟩ ⟨(6571453393311 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1976.leaf_pos x hmem

/-- Leaf `1977` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1977.ctxC.D := hx
  have hsrc : (pnodes ⟨(46214863487871 : Int), 499999999999⟩ ⟨(92429726975743 : Int), 999999999999⟩ ⟨(73216379288201 : Int), 999999999999⟩ ⟨(108286059405387 : Int), 999999999999⟩).map PNode6.src = C549NLI1977.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1977.c549Cert C549NLI1977.ctxC
      C549NLI1977.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1977.c549Cert C549NLI1977.ctxC
      C549NLI1977.sStepC C549NLI1977.preC C549NLI1977.hstepC
      C549NLI1977.c549Check
      (hpre610_of_preC C549NLI1977.piLit C549NLI1977.preC fun _ => rfl)
      C549NLI1977.piSJet rfl (fun _ _ => rfl) ⟨(46214863487871 : Int), 499999999999⟩ ⟨(92429726975743 : Int), 999999999999⟩ ⟨(73216379288201 : Int), 999999999999⟩ ⟨(108286059405387 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1977.leaf_pos x hmem

/-- Leaf `1978` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1978.ctxC.D := hx
  have hsrc : (pnodes ⟨(1872529560553 : Int), 19999999999⟩ ⟨(93626478027651 : Int), 999999999999⟩ ⟨(76865004348793 : Int), 999999999999⟩ ⟨(53906414001917 : Int), 499999999999⟩).map PNode6.src = C549NLI1978.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1978.c549Cert C549NLI1978.ctxC
      C549NLI1978.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1978.c549Cert C549NLI1978.ctxC
      C549NLI1978.sStepC C549NLI1978.preC C549NLI1978.hstepC
      C549NLI1978.c549Check
      (hpre610_of_preC C549NLI1978.piLit C549NLI1978.preC fun _ => rfl)
      C549NLI1978.piSJet rfl (fun _ _ => rfl) ⟨(1872529560553 : Int), 19999999999⟩ ⟨(93626478027651 : Int), 999999999999⟩ ⟨(76865004348793 : Int), 999999999999⟩ ⟨(53906414001917 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1978.leaf_pos x hmem

/-- Leaf `1979` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1979.ctxC.D := hx
  have hsrc : (pnodes ⟨(95841299663827 : Int), 999999999999⟩ ⟨(23960324915957 : Int), 249999999999⟩ ⟨(19688856821337 : Int), 249999999999⟩ ⟨(55155897498829 : Int), 499999999999⟩).map PNode6.src = C549NLI1979.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1979.c549Cert C549NLI1979.ctxC
      C549NLI1979.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1979.c549Cert C549NLI1979.ctxC
      C549NLI1979.sStepC C549NLI1979.preC C549NLI1979.hstepC
      C549NLI1979.c549Check
      (hpre610_of_preC C549NLI1979.piLit C549NLI1979.preC fun _ => rfl)
      C549NLI1979.piSJet rfl (fun _ _ => rfl) ⟨(95841299663827 : Int), 999999999999⟩ ⟨(23960324915957 : Int), 249999999999⟩ ⟨(19688856821337 : Int), 249999999999⟩ ⟨(55155897498829 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1979.leaf_pos x hmem

/-- Leaf `1980` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1980.ctxC.D := hx
  have hsrc : (pnodes ⟨(24317121418917 : Int), 249999999999⟩ ⟨(97268485675669 : Int), 999999999999⟩ ⟨(38758471312773 : Int), 499999999999⟩ ⟨(56818659385063 : Int), 499999999999⟩).map PNode6.src = C549NLI1980.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1980.c549Cert C549NLI1980.ctxC
      C549NLI1980.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1980.c549Cert C549NLI1980.ctxC
      C549NLI1980.sStepC C549NLI1980.preC C549NLI1980.hstepC
      C549NLI1980.c549Check
      (hpre610_of_preC C549NLI1980.piLit C549NLI1980.preC fun _ => rfl)
      C549NLI1980.piSJet rfl (fun _ _ => rfl) ⟨(24317121418917 : Int), 249999999999⟩ ⟨(97268485675669 : Int), 999999999999⟩ ⟨(38758471312773 : Int), 499999999999⟩ ⟨(56818659385063 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1980.leaf_pos x hmem

/-- Leaf `1981` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1981.ctxC.D := hx
  have hsrc : (pnodes ⟨(24317121418917 : Int), 249999999999⟩ ⟨(97268485675669 : Int), 999999999999⟩ ⟨(38758471312773 : Int), 499999999999⟩ ⟨(56818659385063 : Int), 499999999999⟩).map PNode6.src = C549NLI1981.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1981.c549Cert C549NLI1981.ctxC
      C549NLI1981.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1981.c549Cert C549NLI1981.ctxC
      C549NLI1981.sStepC C549NLI1981.preC C549NLI1981.hstepC
      C549NLI1981.c549Check
      (hpre610_of_preC C549NLI1981.piLit C549NLI1981.preC fun _ => rfl)
      C549NLI1981.piSJet rfl (fun _ _ => rfl) ⟨(24317121418917 : Int), 249999999999⟩ ⟨(97268485675669 : Int), 999999999999⟩ ⟨(38758471312773 : Int), 499999999999⟩ ⟨(56818659385063 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1981.leaf_pos x hmem

/-- Leaf `1982` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1982.ctxC.D := hx
  have hsrc : (pnodes ⟨(1998211141021 : Int), 19999999999⟩ ⟨(99910557051051 : Int), 999999999999⟩ ⟨(9992091921923 : Int), 124999999999⟩ ⟨(116509043245699 : Int), 999999999999⟩).map PNode6.src = C549NLI1982.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1982.c549Cert C549NLI1982.ctxC
      C549NLI1982.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1982.c549Cert C549NLI1982.ctxC
      C549NLI1982.sStepC C549NLI1982.preC C549NLI1982.hstepC
      C549NLI1982.c549Check
      (hpre610_of_preC C549NLI1982.piLit C549NLI1982.preC fun _ => rfl)
      C549NLI1982.piSJet rfl (fun _ _ => rfl) ⟨(1998211141021 : Int), 19999999999⟩ ⟨(99910557051051 : Int), 999999999999⟩ ⟨(9992091921923 : Int), 124999999999⟩ ⟨(116509043245699 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1982.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 75-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 75) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1111.leafB j).mem x) :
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
  | ⟨j + 75, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1111
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
