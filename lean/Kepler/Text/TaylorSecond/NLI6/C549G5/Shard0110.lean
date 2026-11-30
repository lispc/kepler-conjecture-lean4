/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0110 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 150 G4 fleet leaves (`C549NLI853`..
`C549NLI1002`, in `CoverTree1983.Shard0110.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0110
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI853
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI854
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI855
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI856
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI857
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI858
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI859
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI860
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI861
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI862
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI863
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI864
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI865
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI866
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI867
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI868
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI869
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI870
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI871
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI872
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI873
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI874
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI875
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI876
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI877
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI878
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI879
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI880
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI881
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI882
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI883
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI884
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI885
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI886
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI887
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI888
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI889
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI890
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI891
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI892
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI893
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI894
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI895
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI896
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI897
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI898
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI899
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI900
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI901
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI902
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI903
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI904
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI905
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI906
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI907
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI908
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI909
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI910
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI911
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI912
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI913
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI914
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI915
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI916
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI917
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI918
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI919
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI920
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI921
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI922
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI923
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI924
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI925
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI926
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI927
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI928
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI929
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI930
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI931
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI932
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI933
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI934
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI935
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI936
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI937
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI938
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI939
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI940
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI941
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI942
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI943
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI944
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI945
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI946
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI947
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI948
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI949
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI950
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI951
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI952
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI953
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI954
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI955
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI956
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI957
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI958
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI959
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI960
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI961
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI962
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI963
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI964
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI965
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI966
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI967
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI968
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI969
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI970
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI971
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI972
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI973
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI974
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI975
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI976
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI977
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI978
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI979
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI980
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI981
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI982
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI983
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI984
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI985
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI986
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI987
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI988
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI989
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI990
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI991
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI992
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI993
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI994
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI995
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI996
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI997
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI998
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI999
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1000
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1001
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1002

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0110

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `853` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI853.ctxC.D := hx
  have hsrc : (pnodes ⟨(29462270329269 : Int), 499999999999⟩ ⟨(58924540658539 : Int), 999999999999⟩ ⟨(924865520751 : Int), 19999999999⟩ ⟨(13864721280941 : Int), 199999999999⟩).map PNode6.src = C549NLI853.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI853.c549Cert C549NLI853.ctxC
      C549NLI853.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI853.c549Cert C549NLI853.ctxC
      C549NLI853.sStepC C549NLI853.preC C549NLI853.hstepC
      C549NLI853.c549Check
      (hpre610_of_preC C549NLI853.piLit C549NLI853.preC fun _ => rfl)
      C549NLI853.piSJet rfl (fun _ _ => rfl) ⟨(29462270329269 : Int), 499999999999⟩ ⟨(58924540658539 : Int), 999999999999⟩ ⟨(924865520751 : Int), 19999999999⟩ ⟨(13864721280941 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI853.leaf_pos x hmem

/-- Leaf `854` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI854.ctxC.D := hx
  have hsrc : (pnodes ⟨(3039885633 : Int), 49999999⟩ ⟨(60797712660001 : Int), 999999999999⟩ ⟨(47875989421519 : Int), 999999999999⟩ ⟨(71418578579293 : Int), 999999999999⟩).map PNode6.src = C549NLI854.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI854.c549Cert C549NLI854.ctxC
      C549NLI854.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI854.c549Cert C549NLI854.ctxC
      C549NLI854.sStepC C549NLI854.preC C549NLI854.hstepC
      C549NLI854.c549Check
      (hpre610_of_preC C549NLI854.piLit C549NLI854.preC fun _ => rfl)
      C549NLI854.piSJet rfl (fun _ _ => rfl) ⟨(3039885633 : Int), 49999999⟩ ⟨(60797712660001 : Int), 999999999999⟩ ⟨(47875989421519 : Int), 999999999999⟩ ⟨(71418578579293 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI854.leaf_pos x hmem

/-- Leaf `855` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI855.ctxC.D := hx
  have hsrc : (pnodes ⟨(7641206061043 : Int), 124999999999⟩ ⟨(12225929697669 : Int), 199999999999⟩ ⟨(4835137212087 : Int), 99999999999⟩ ⟨(35832292218913 : Int), 499999999999⟩).map PNode6.src = C549NLI855.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI855.c549Cert C549NLI855.ctxC
      C549NLI855.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI855.c549Cert C549NLI855.ctxC
      C549NLI855.sStepC C549NLI855.preC C549NLI855.hstepC
      C549NLI855.c549Check
      (hpre610_of_preC C549NLI855.piLit C549NLI855.preC fun _ => rfl)
      C549NLI855.piSJet rfl (fun _ _ => rfl) ⟨(7641206061043 : Int), 124999999999⟩ ⟨(12225929697669 : Int), 199999999999⟩ ⟨(4835137212087 : Int), 99999999999⟩ ⟨(35832292218913 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI855.leaf_pos x hmem

/-- Leaf `856` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI856.ctxC.D := hx
  have hsrc : (pnodes ⟨(12636113307737 : Int), 199999999999⟩ ⟨(31590283269343 : Int), 499999999999⟩ ⟨(627509305531 : Int), 12499999999⟩ ⟨(7391517593647 : Int), 99999999999⟩).map PNode6.src = C549NLI856.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI856.c549Cert C549NLI856.ctxC
      C549NLI856.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI856.c549Cert C549NLI856.ctxC
      C549NLI856.sStepC C549NLI856.preC C549NLI856.hstepC
      C549NLI856.c549Check
      (hpre610_of_preC C549NLI856.piLit C549NLI856.preC fun _ => rfl)
      C549NLI856.piSJet rfl (fun _ _ => rfl) ⟨(12636113307737 : Int), 199999999999⟩ ⟨(31590283269343 : Int), 499999999999⟩ ⟨(627509305531 : Int), 12499999999⟩ ⟨(7391517593647 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI856.leaf_pos x hmem

/-- Leaf `857` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI857.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(9650421304287 : Int), 199999999999⟩ ⟨(67930231730433 : Int), 999999999999⟩).map PNode6.src = C549NLI857.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI857.c549Cert C549NLI857.ctxC
      C549NLI857.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI857.c549Cert C549NLI857.ctxC
      C549NLI857.sStepC C549NLI857.preC C549NLI857.hstepC
      C549NLI857.c549Check
      (hpre610_of_preC C549NLI857.piLit C549NLI857.preC fun _ => rfl)
      C549NLI857.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(9650421304287 : Int), 199999999999⟩ ⟨(67930231730433 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI857.leaf_pos x hmem

/-- Leaf `858` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI858.ctxC.D := hx
  have hsrc : (pnodes ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩).map PNode6.src = C549NLI858.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI858.c549Cert C549NLI858.ctxC
      C549NLI858.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI858.c549Cert C549NLI858.ctxC
      C549NLI858.sStepC C549NLI858.preC C549NLI858.hstepC
      C549NLI858.c549Check
      (hpre610_of_preC C549NLI858.piLit C549NLI858.preC fun _ => rfl)
      C549NLI858.piSJet rfl (fun _ _ => rfl) ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI858.leaf_pos x hmem

/-- Leaf `859` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI859.ctxC.D := hx
  have hsrc : (pnodes ⟨(61920236122587 : Int), 999999999999⟩ ⟨(15480059030647 : Int), 249999999999⟩ ⟨(48865543361017 : Int), 999999999999⟩ ⟨(72666291738237 : Int), 999999999999⟩).map PNode6.src = C549NLI859.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI859.c549Cert C549NLI859.ctxC
      C549NLI859.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI859.c549Cert C549NLI859.ctxC
      C549NLI859.sStepC C549NLI859.preC C549NLI859.hstepC
      C549NLI859.c549Check
      (hpre610_of_preC C549NLI859.piLit C549NLI859.preC fun _ => rfl)
      C549NLI859.piSJet rfl (fun _ _ => rfl) ⟨(61920236122587 : Int), 999999999999⟩ ⟨(15480059030647 : Int), 249999999999⟩ ⟨(48865543361017 : Int), 999999999999⟩ ⟨(72666291738237 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI859.leaf_pos x hmem

/-- Leaf `860` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI860.ctxC.D := hx
  have hsrc : (pnodes ⟨(62134124973437 : Int), 999999999999⟩ ⟨(31067062486719 : Int), 499999999999⟩ ⟨(49188938678697 : Int), 999999999999⟩ ⟨(2912523932013 : Int), 39999999999⟩).map PNode6.src = C549NLI860.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI860.c549Cert C549NLI860.ctxC
      C549NLI860.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI860.c549Cert C549NLI860.ctxC
      C549NLI860.sStepC C549NLI860.preC C549NLI860.hstepC
      C549NLI860.c549Check
      (hpre610_of_preC C549NLI860.piLit C549NLI860.preC fun _ => rfl)
      C549NLI860.piSJet rfl (fun _ _ => rfl) ⟨(62134124973437 : Int), 999999999999⟩ ⟨(31067062486719 : Int), 499999999999⟩ ⟨(49188938678697 : Int), 999999999999⟩ ⟨(2912523932013 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI860.leaf_pos x hmem

/-- Leaf `861` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI861.ctxC.D := hx
  have hsrc : (pnodes ⟨(64418737916451 : Int), 999999999999⟩ ⟨(16104684479113 : Int), 249999999999⟩ ⟨(6411627767989 : Int), 124999999999⟩ ⟨(75289929398567 : Int), 999999999999⟩).map PNode6.src = C549NLI861.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI861.c549Cert C549NLI861.ctxC
      C549NLI861.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI861.c549Cert C549NLI861.ctxC
      C549NLI861.sStepC C549NLI861.preC C549NLI861.hstepC
      C549NLI861.c549Check
      (hpre610_of_preC C549NLI861.piLit C549NLI861.preC fun _ => rfl)
      C549NLI861.piSJet rfl (fun _ _ => rfl) ⟨(64418737916451 : Int), 999999999999⟩ ⟨(16104684479113 : Int), 249999999999⟩ ⟨(6411627767989 : Int), 124999999999⟩ ⟨(75289929398567 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI861.leaf_pos x hmem

/-- Leaf `862` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI862.ctxC.D := hx
  have hsrc : (pnodes ⟨(14995822286647 : Int), 249999999999⟩ ⟨(59983289146589 : Int), 999999999999⟩ ⟨(23514054838147 : Int), 499999999999⟩ ⟨(70599906897679 : Int), 999999999999⟩).map PNode6.src = C549NLI862.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI862.c549Cert C549NLI862.ctxC
      C549NLI862.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI862.c549Cert C549NLI862.ctxC
      C549NLI862.sStepC C549NLI862.preC C549NLI862.hstepC
      C549NLI862.c549Check
      (hpre610_of_preC C549NLI862.piLit C549NLI862.preC fun _ => rfl)
      C549NLI862.piSJet rfl (fun _ _ => rfl) ⟨(14995822286647 : Int), 249999999999⟩ ⟨(59983289146589 : Int), 999999999999⟩ ⟨(23514054838147 : Int), 499999999999⟩ ⟨(70599906897679 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI862.leaf_pos x hmem

/-- Leaf `863` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI863.ctxC.D := hx
  have hsrc : (pnodes ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩).map PNode6.src = C549NLI863.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI863.c549Cert C549NLI863.ctxC
      C549NLI863.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI863.c549Cert C549NLI863.ctxC
      C549NLI863.sStepC C549NLI863.preC C549NLI863.hstepC
      C549NLI863.c549Check
      (hpre610_of_preC C549NLI863.piLit C549NLI863.preC fun _ => rfl)
      C549NLI863.piSJet rfl (fun _ _ => rfl) ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI863.leaf_pos x hmem

/-- Leaf `864` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI864.ctxC.D := hx
  have hsrc : (pnodes ⟨(62784473683867 : Int), 999999999999⟩ ⟨(15696118420967 : Int), 249999999999⟩ ⟨(25952916332297 : Int), 499999999999⟩ ⟨(72038634127221 : Int), 999999999999⟩).map PNode6.src = C549NLI864.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI864.c549Cert C549NLI864.ctxC
      C549NLI864.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI864.c549Cert C549NLI864.ctxC
      C549NLI864.sStepC C549NLI864.preC C549NLI864.hstepC
      C549NLI864.c549Check
      (hpre610_of_preC C549NLI864.piLit C549NLI864.preC fun _ => rfl)
      C549NLI864.piSJet rfl (fun _ _ => rfl) ⟨(62784473683867 : Int), 999999999999⟩ ⟨(15696118420967 : Int), 249999999999⟩ ⟨(25952916332297 : Int), 499999999999⟩ ⟨(72038634127221 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI864.leaf_pos x hmem

/-- Leaf `865` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI865.ctxC.D := hx
  have hsrc : (pnodes ⟨(62299447527903 : Int), 999999999999⟩ ⟨(1946857735247 : Int), 31249999999⟩ ⟨(12314687745099 : Int), 249999999999⟩ ⟨(73048051147279 : Int), 999999999999⟩).map PNode6.src = C549NLI865.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI865.c549Cert C549NLI865.ctxC
      C549NLI865.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI865.c549Cert C549NLI865.ctxC
      C549NLI865.sStepC C549NLI865.preC C549NLI865.hstepC
      C549NLI865.c549Check
      (hpre610_of_preC C549NLI865.piLit C549NLI865.preC fun _ => rfl)
      C549NLI865.piSJet rfl (fun _ _ => rfl) ⟨(62299447527903 : Int), 999999999999⟩ ⟨(1946857735247 : Int), 31249999999⟩ ⟨(12314687745099 : Int), 249999999999⟩ ⟨(73048051147279 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI865.leaf_pos x hmem

/-- Leaf `866` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI866.ctxC.D := hx
  have hsrc : (pnodes ⟨(8030663735237 : Int), 124999999999⟩ ⟨(64245309881897 : Int), 999999999999⟩ ⟨(50977517588367 : Int), 999999999999⟩ ⟨(37603897351769 : Int), 499999999999⟩).map PNode6.src = C549NLI866.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI866.c549Cert C549NLI866.ctxC
      C549NLI866.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI866.c549Cert C549NLI866.ctxC
      C549NLI866.sStepC C549NLI866.preC C549NLI866.hstepC
      C549NLI866.c549Check
      (hpre610_of_preC C549NLI866.piLit C549NLI866.preC fun _ => rfl)
      C549NLI866.piSJet rfl (fun _ _ => rfl) ⟨(8030663735237 : Int), 124999999999⟩ ⟨(64245309881897 : Int), 999999999999⟩ ⟨(50977517588367 : Int), 999999999999⟩ ⟨(37603897351769 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI866.leaf_pos x hmem

/-- Leaf `867` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI867.ctxC.D := hx
  have hsrc : (pnodes ⟨(60054404042097 : Int), 999999999999⟩ ⟨(30027202021049 : Int), 499999999999⟩ ⟨(49248627557183 : Int), 999999999999⟩ ⟨(69192742202033 : Int), 999999999999⟩).map PNode6.src = C549NLI867.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI867.c549Cert C549NLI867.ctxC
      C549NLI867.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI867.c549Cert C549NLI867.ctxC
      C549NLI867.sStepC C549NLI867.preC C549NLI867.hstepC
      C549NLI867.c549Check
      (hpre610_of_preC C549NLI867.piLit C549NLI867.preC fun _ => rfl)
      C549NLI867.piSJet rfl (fun _ _ => rfl) ⟨(60054404042097 : Int), 999999999999⟩ ⟨(30027202021049 : Int), 499999999999⟩ ⟨(49248627557183 : Int), 999999999999⟩ ⟨(69192742202033 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI867.leaf_pos x hmem

/-- Leaf `868` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI868.ctxC.D := hx
  have hsrc : (pnodes ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩).map PNode6.src = C549NLI868.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI868.c549Cert C549NLI868.ctxC
      C549NLI868.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI868.c549Cert C549NLI868.ctxC
      C549NLI868.sStepC C549NLI868.preC C549NLI868.hstepC
      C549NLI868.c549Check
      (hpre610_of_preC C549NLI868.piLit C549NLI868.preC fun _ => rfl)
      C549NLI868.piSJet rfl (fun _ _ => rfl) ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI868.leaf_pos x hmem

/-- Leaf `869` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI869.ctxC.D := hx
  have hsrc : (pnodes ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩).map PNode6.src = C549NLI869.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI869.c549Cert C549NLI869.ctxC
      C549NLI869.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI869.c549Cert C549NLI869.ctxC
      C549NLI869.sStepC C549NLI869.preC C549NLI869.hstepC
      C549NLI869.c549Check
      (hpre610_of_preC C549NLI869.piLit C549NLI869.preC fun _ => rfl)
      C549NLI869.piSJet rfl (fun _ _ => rfl) ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI869.leaf_pos x hmem

/-- Leaf `870` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI870.ctxC.D := hx
  have hsrc : (pnodes ⟨(64077905017023 : Int), 999999999999⟩ ⟨(1001217265891 : Int), 15624999999⟩ ⟨(53070539997237 : Int), 999999999999⟩ ⟨(14690777524887 : Int), 199999999999⟩).map PNode6.src = C549NLI870.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI870.c549Cert C549NLI870.ctxC
      C549NLI870.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI870.c549Cert C549NLI870.ctxC
      C549NLI870.sStepC C549NLI870.preC C549NLI870.hstepC
      C549NLI870.c549Check
      (hpre610_of_preC C549NLI870.piLit C549NLI870.preC fun _ => rfl)
      C549NLI870.piSJet rfl (fun _ _ => rfl) ⟨(64077905017023 : Int), 999999999999⟩ ⟨(1001217265891 : Int), 15624999999⟩ ⟨(53070539997237 : Int), 999999999999⟩ ⟨(14690777524887 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI870.leaf_pos x hmem

/-- Leaf `871` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI871.ctxC.D := hx
  have hsrc : (pnodes ⟨(63472492528017 : Int), 999999999999⟩ ⟨(31736246264009 : Int), 499999999999⟩ ⟨(50274700883041 : Int), 999999999999⟩ ⟨(9295470222909 : Int), 124999999999⟩).map PNode6.src = C549NLI871.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI871.c549Cert C549NLI871.ctxC
      C549NLI871.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI871.c549Cert C549NLI871.ctxC
      C549NLI871.sStepC C549NLI871.preC C549NLI871.hstepC
      C549NLI871.c549Check
      (hpre610_of_preC C549NLI871.piLit C549NLI871.preC fun _ => rfl)
      C549NLI871.piSJet rfl (fun _ _ => rfl) ⟨(63472492528017 : Int), 999999999999⟩ ⟨(31736246264009 : Int), 499999999999⟩ ⟨(50274700883041 : Int), 999999999999⟩ ⟨(9295470222909 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI871.leaf_pos x hmem

/-- Leaf `872` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI872.ctxC.D := hx
  have hsrc : (pnodes ⟨(513053173361 : Int), 7812499999⟩ ⟨(65670806190209 : Int), 999999999999⟩ ⟨(10452152586547 : Int), 199999999999⟩ ⟨(76773186914653 : Int), 999999999999⟩).map PNode6.src = C549NLI872.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI872.c549Cert C549NLI872.ctxC
      C549NLI872.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI872.c549Cert C549NLI872.ctxC
      C549NLI872.sStepC C549NLI872.preC C549NLI872.hstepC
      C549NLI872.c549Check
      (hpre610_of_preC C549NLI872.piLit C549NLI872.preC fun _ => rfl)
      C549NLI872.piSJet rfl (fun _ _ => rfl) ⟨(513053173361 : Int), 7812499999⟩ ⟨(65670806190209 : Int), 999999999999⟩ ⟨(10452152586547 : Int), 199999999999⟩ ⟨(76773186914653 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI872.leaf_pos x hmem

/-- Leaf `873` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI873.ctxC.D := hx
  have hsrc : (pnodes ⟨(65269427702999 : Int), 999999999999⟩ ⟨(65269427703 : Int), 999999999⟩ ⟨(52157893875037 : Int), 999999999999⟩ ⟨(3046243717597 : Int), 39999999999⟩).map PNode6.src = C549NLI873.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI873.c549Cert C549NLI873.ctxC
      C549NLI873.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI873.c549Cert C549NLI873.ctxC
      C549NLI873.sStepC C549NLI873.preC C549NLI873.hstepC
      C549NLI873.c549Check
      (hpre610_of_preC C549NLI873.piLit C549NLI873.preC fun _ => rfl)
      C549NLI873.piSJet rfl (fun _ _ => rfl) ⟨(65269427702999 : Int), 999999999999⟩ ⟨(65269427703 : Int), 999999999⟩ ⟨(52157893875037 : Int), 999999999999⟩ ⟨(3046243717597 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI873.leaf_pos x hmem

/-- Leaf `874` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI874.ctxC.D := hx
  have hsrc : (pnodes ⟨(13481833214559 : Int), 199999999999⟩ ⟨(16852291518199 : Int), 249999999999⟩ ⟨(13515952489601 : Int), 249999999999⟩ ⟨(78518123984473 : Int), 999999999999⟩).map PNode6.src = C549NLI874.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI874.c549Cert C549NLI874.ctxC
      C549NLI874.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI874.c549Cert C549NLI874.ctxC
      C549NLI874.sStepC C549NLI874.preC C549NLI874.hstepC
      C549NLI874.c549Check
      (hpre610_of_preC C549NLI874.piLit C549NLI874.preC fun _ => rfl)
      C549NLI874.piSJet rfl (fun _ _ => rfl) ⟨(13481833214559 : Int), 199999999999⟩ ⟨(16852291518199 : Int), 249999999999⟩ ⟨(13515952489601 : Int), 249999999999⟩ ⟨(78518123984473 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI874.leaf_pos x hmem

/-- Leaf `875` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI875.ctxC.D := hx
  have hsrc : (pnodes ⟨(16902223189463 : Int), 249999999999⟩ ⟨(67608892757853 : Int), 999999999999⟩ ⟨(13592428418993 : Int), 249999999999⟩ ⟨(78650232006513 : Int), 999999999999⟩).map PNode6.src = C549NLI875.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI875.c549Cert C549NLI875.ctxC
      C549NLI875.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI875.c549Cert C549NLI875.ctxC
      C549NLI875.sStepC C549NLI875.preC C549NLI875.hstepC
      C549NLI875.c549Check
      (hpre610_of_preC C549NLI875.piLit C549NLI875.preC fun _ => rfl)
      C549NLI875.piSJet rfl (fun _ _ => rfl) ⟨(16902223189463 : Int), 249999999999⟩ ⟨(67608892757853 : Int), 999999999999⟩ ⟨(13592428418993 : Int), 249999999999⟩ ⟨(78650232006513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI875.leaf_pos x hmem

/-- Leaf `876` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI876.ctxC.D := hx
  have hsrc : (pnodes ⟨(17488765672573 : Int), 249999999999⟩ ⟨(69955062690293 : Int), 999999999999⟩ ⟨(56534920037971 : Int), 999999999999⟩ ⟨(81186356047711 : Int), 999999999999⟩).map PNode6.src = C549NLI876.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI876.c549Cert C549NLI876.ctxC
      C549NLI876.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI876.c549Cert C549NLI876.ctxC
      C549NLI876.sStepC C549NLI876.preC C549NLI876.hstepC
      C549NLI876.c549Check
      (hpre610_of_preC C549NLI876.piLit C549NLI876.preC fun _ => rfl)
      C549NLI876.piSJet rfl (fun _ _ => rfl) ⟨(17488765672573 : Int), 249999999999⟩ ⟨(69955062690293 : Int), 999999999999⟩ ⟨(56534920037971 : Int), 999999999999⟩ ⟨(81186356047711 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI876.leaf_pos x hmem

/-- Leaf `877` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI877.ctxC.D := hx
  have hsrc : (pnodes ⟨(51873944273 : Int), 781249999⟩ ⟨(66398648669441 : Int), 999999999999⟩ ⟨(53126751330617 : Int), 999999999999⟩ ⟨(77428091693587 : Int), 999999999999⟩).map PNode6.src = C549NLI877.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI877.c549Cert C549NLI877.ctxC
      C549NLI877.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI877.c549Cert C549NLI877.ctxC
      C549NLI877.sStepC C549NLI877.preC C549NLI877.hstepC
      C549NLI877.c549Check
      (hpre610_of_preC C549NLI877.piLit C549NLI877.preC fun _ => rfl)
      C549NLI877.piSJet rfl (fun _ _ => rfl) ⟨(51873944273 : Int), 781249999⟩ ⟨(66398648669441 : Int), 999999999999⟩ ⟨(53126751330617 : Int), 999999999999⟩ ⟨(77428091693587 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI877.leaf_pos x hmem

/-- Leaf `878` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI878.ctxC.D := hx
  have hsrc : (pnodes ⟨(68757309077579 : Int), 999999999999⟩ ⟨(3437865453879 : Int), 49999999999⟩ ⟨(55268981411291 : Int), 999999999999⟩ ⟨(40001483712913 : Int), 499999999999⟩).map PNode6.src = C549NLI878.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI878.c549Cert C549NLI878.ctxC
      C549NLI878.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI878.c549Cert C549NLI878.ctxC
      C549NLI878.sStepC C549NLI878.preC C549NLI878.hstepC
      C549NLI878.c549Check
      (hpre610_of_preC C549NLI878.piLit C549NLI878.preC fun _ => rfl)
      C549NLI878.piSJet rfl (fun _ _ => rfl) ⟨(68757309077579 : Int), 999999999999⟩ ⟨(3437865453879 : Int), 49999999999⟩ ⟨(55268981411291 : Int), 999999999999⟩ ⟨(40001483712913 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI878.leaf_pos x hmem

/-- Leaf `879` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI879.ctxC.D := hx
  have hsrc : (pnodes ⟨(34447828094477 : Int), 499999999999⟩ ⟨(13779131237791 : Int), 199999999999⟩ ⟨(55480142521487 : Int), 999999999999⟩ ⟨(16018959603181 : Int), 199999999999⟩).map PNode6.src = C549NLI879.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI879.c549Cert C549NLI879.ctxC
      C549NLI879.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI879.c549Cert C549NLI879.ctxC
      C549NLI879.sStepC C549NLI879.preC C549NLI879.hstepC
      C549NLI879.c549Check
      (hpre610_of_preC C549NLI879.piLit C549NLI879.preC fun _ => rfl)
      C549NLI879.piSJet rfl (fun _ _ => rfl) ⟨(34447828094477 : Int), 499999999999⟩ ⟨(13779131237791 : Int), 199999999999⟩ ⟨(55480142521487 : Int), 999999999999⟩ ⟨(16018959603181 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI879.leaf_pos x hmem

/-- Leaf `880` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI880.ctxC.D := hx
  have hsrc : (pnodes ⟨(71444029745499 : Int), 999999999999⟩ ⟨(142888059491 : Int), 1999999999⟩ ⟨(57871458868843 : Int), 999999999999⟩ ⟨(82821452661393 : Int), 999999999999⟩).map PNode6.src = C549NLI880.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI880.c549Cert C549NLI880.ctxC
      C549NLI880.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI880.c549Cert C549NLI880.ctxC
      C549NLI880.sStepC C549NLI880.preC C549NLI880.hstepC
      C549NLI880.c549Check
      (hpre610_of_preC C549NLI880.piLit C549NLI880.preC fun _ => rfl)
      C549NLI880.piSJet rfl (fun _ _ => rfl) ⟨(71444029745499 : Int), 999999999999⟩ ⟨(142888059491 : Int), 1999999999⟩ ⟨(57871458868843 : Int), 999999999999⟩ ⟨(82821452661393 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI880.leaf_pos x hmem

/-- Leaf `881` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI881.ctxC.D := hx
  have hsrc : (pnodes ⟨(16639911956987 : Int), 249999999999⟩ ⟨(66559647827949 : Int), 999999999999⟩ ⟨(26601860463227 : Int), 499999999999⟩ ⟨(77651384517863 : Int), 999999999999⟩).map PNode6.src = C549NLI881.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI881.c549Cert C549NLI881.ctxC
      C549NLI881.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI881.c549Cert C549NLI881.ctxC
      C549NLI881.sStepC C549NLI881.preC C549NLI881.hstepC
      C549NLI881.c549Check
      (hpre610_of_preC C549NLI881.piLit C549NLI881.preC fun _ => rfl)
      C549NLI881.piSJet rfl (fun _ _ => rfl) ⟨(16639911956987 : Int), 249999999999⟩ ⟨(66559647827949 : Int), 999999999999⟩ ⟨(26601860463227 : Int), 499999999999⟩ ⟨(77651384517863 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI881.leaf_pos x hmem

/-- Leaf `882` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI882.ctxC.D := hx
  have hsrc : (pnodes ⟨(68587029917747 : Int), 999999999999⟩ ⟨(17146757479437 : Int), 249999999999⟩ ⟨(54969793534649 : Int), 999999999999⟩ ⟨(15983345262659 : Int), 199999999999⟩).map PNode6.src = C549NLI882.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI882.c549Cert C549NLI882.ctxC
      C549NLI882.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI882.c549Cert C549NLI882.ctxC
      C549NLI882.sStepC C549NLI882.preC C549NLI882.hstepC
      C549NLI882.c549Check
      (hpre610_of_preC C549NLI882.piLit C549NLI882.preC fun _ => rfl)
      C549NLI882.piSJet rfl (fun _ _ => rfl) ⟨(68587029917747 : Int), 999999999999⟩ ⟨(17146757479437 : Int), 249999999999⟩ ⟨(54969793534649 : Int), 999999999999⟩ ⟨(15983345262659 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI882.leaf_pos x hmem

/-- Leaf `883` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI883.ctxC.D := hx
  have hsrc : (pnodes ⟨(34518244852397 : Int), 499999999999⟩ ⟨(13807297940959 : Int), 199999999999⟩ ⟨(3473564902817 : Int), 62499999999⟩ ⟨(40134980438501 : Int), 499999999999⟩).map PNode6.src = C549NLI883.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI883.c549Cert C549NLI883.ctxC
      C549NLI883.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI883.c549Cert C549NLI883.ctxC
      C549NLI883.sStepC C549NLI883.preC C549NLI883.hstepC
      C549NLI883.c549Check
      (hpre610_of_preC C549NLI883.piLit C549NLI883.preC fun _ => rfl)
      C549NLI883.piSJet rfl (fun _ _ => rfl) ⟨(34518244852397 : Int), 499999999999⟩ ⟨(13807297940959 : Int), 199999999999⟩ ⟨(3473564902817 : Int), 62499999999⟩ ⟨(40134980438501 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI883.leaf_pos x hmem

/-- Leaf `884` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI884.ctxC.D := hx
  have hsrc : (pnodes ⟨(4455878846931 : Int), 62499999999⟩ ⟨(71294061550897 : Int), 999999999999⟩ ⟨(28789791432001 : Int), 499999999999⟩ ⟨(82766406603487 : Int), 999999999999⟩).map PNode6.src = C549NLI884.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI884.c549Cert C549NLI884.ctxC
      C549NLI884.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI884.c549Cert C549NLI884.ctxC
      C549NLI884.sStepC C549NLI884.preC C549NLI884.hstepC
      C549NLI884.c549Check
      (hpre610_of_preC C549NLI884.piLit C549NLI884.preC fun _ => rfl)
      C549NLI884.piSJet rfl (fun _ _ => rfl) ⟨(4455878846931 : Int), 62499999999⟩ ⟨(71294061550897 : Int), 999999999999⟩ ⟨(28789791432001 : Int), 499999999999⟩ ⟨(82766406603487 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI884.leaf_pos x hmem

/-- Leaf `885` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI885.ctxC.D := hx
  have hsrc : (pnodes ⟨(2121733976891 : Int), 31249999999⟩ ⟨(67895487260513 : Int), 999999999999⟩ ⟨(27196864239209 : Int), 499999999999⟩ ⟨(3956297727327 : Int), 49999999999⟩).map PNode6.src = C549NLI885.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI885.c549Cert C549NLI885.ctxC
      C549NLI885.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI885.c549Cert C549NLI885.ctxC
      C549NLI885.sStepC C549NLI885.preC C549NLI885.hstepC
      C549NLI885.c549Check
      (hpre610_of_preC C549NLI885.piLit C549NLI885.preC fun _ => rfl)
      C549NLI885.piSJet rfl (fun _ _ => rfl) ⟨(2121733976891 : Int), 31249999999⟩ ⟨(67895487260513 : Int), 999999999999⟩ ⟨(27196864239209 : Int), 499999999999⟩ ⟨(3956297727327 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI885.leaf_pos x hmem

/-- Leaf `886` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI886.ctxC.D := hx
  have hsrc : (pnodes ⟨(175403856899 : Int), 2499999999⟩ ⟨(70161542759601 : Int), 999999999999⟩ ⟨(2256380369519 : Int), 39999999999⟩ ⟨(8162874146001 : Int), 99999999999⟩).map PNode6.src = C549NLI886.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI886.c549Cert C549NLI886.ctxC
      C549NLI886.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI886.c549Cert C549NLI886.ctxC
      C549NLI886.sStepC C549NLI886.preC C549NLI886.hstepC
      C549NLI886.c549Check
      (hpre610_of_preC C549NLI886.piLit C549NLI886.preC fun _ => rfl)
      C549NLI886.piSJet rfl (fun _ _ => rfl) ⟨(175403856899 : Int), 2499999999⟩ ⟨(70161542759601 : Int), 999999999999⟩ ⟨(2256380369519 : Int), 39999999999⟩ ⟨(8162874146001 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI886.leaf_pos x hmem

/-- Leaf `887` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI887.ctxC.D := hx
  have hsrc : (pnodes ⟨(17622167648017 : Int), 249999999999⟩ ⟨(70488670592069 : Int), 999999999999⟩ ⟨(56870640992649 : Int), 999999999999⟩ ⟨(10234008529133 : Int), 124999999999⟩).map PNode6.src = C549NLI887.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI887.c549Cert C549NLI887.ctxC
      C549NLI887.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI887.c549Cert C549NLI887.ctxC
      C549NLI887.sStepC C549NLI887.preC C549NLI887.hstepC
      C549NLI887.c549Check
      (hpre610_of_preC C549NLI887.piLit C549NLI887.preC fun _ => rfl)
      C549NLI887.piSJet rfl (fun _ _ => rfl) ⟨(17622167648017 : Int), 249999999999⟩ ⟨(70488670592069 : Int), 999999999999⟩ ⟨(56870640992649 : Int), 999999999999⟩ ⟨(10234008529133 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI887.leaf_pos x hmem

/-- Leaf `888` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI888.ctxC.D := hx
  have hsrc : (pnodes ⟨(18241967276049 : Int), 249999999999⟩ ⟨(72967869104197 : Int), 999999999999⟩ ⟨(11828542454013 : Int), 199999999999⟩ ⟨(84562163102387 : Int), 999999999999⟩).map PNode6.src = C549NLI888.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI888.c549Cert C549NLI888.ctxC
      C549NLI888.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI888.c549Cert C549NLI888.ctxC
      C549NLI888.sStepC C549NLI888.preC C549NLI888.hstepC
      C549NLI888.c549Check
      (hpre610_of_preC C549NLI888.piLit C549NLI888.preC fun _ => rfl)
      C549NLI888.piSJet rfl (fun _ _ => rfl) ⟨(18241967276049 : Int), 249999999999⟩ ⟨(72967869104197 : Int), 999999999999⟩ ⟨(11828542454013 : Int), 199999999999⟩ ⟨(84562163102387 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI888.leaf_pos x hmem

/-- Leaf `889` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI889.ctxC.D := hx
  have hsrc : (pnodes ⟨(15219168253067 : Int), 249999999999⟩ ⟨(60876673012269 : Int), 999999999999⟩ ⟨(313046632753 : Int), 6249999999⟩ ⟨(70022745308713 : Int), 999999999999⟩).map PNode6.src = C549NLI889.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI889.c549Cert C549NLI889.ctxC
      C549NLI889.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI889.c549Cert C549NLI889.ctxC
      C549NLI889.sStepC C549NLI889.preC C549NLI889.hstepC
      C549NLI889.c549Check
      (hpre610_of_preC C549NLI889.piLit C549NLI889.preC fun _ => rfl)
      C549NLI889.piSJet rfl (fun _ _ => rfl) ⟨(15219168253067 : Int), 249999999999⟩ ⟨(60876673012269 : Int), 999999999999⟩ ⟨(313046632753 : Int), 6249999999⟩ ⟨(70022745308713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI889.leaf_pos x hmem

/-- Leaf `890` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI890.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI890.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI890.c549Cert C549NLI890.ctxC
      C549NLI890.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI890.c549Cert C549NLI890.ctxC
      C549NLI890.sStepC C549NLI890.preC C549NLI890.hstepC
      C549NLI890.c549Check
      (hpre610_of_preC C549NLI890.piLit C549NLI890.preC fun _ => rfl)
      C549NLI890.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI890.leaf_pos x hmem

/-- Leaf `891` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI891.ctxC.D := hx
  have hsrc : (pnodes ⟨(15918848526133 : Int), 249999999999⟩ ⟨(63675394104533 : Int), 999999999999⟩ ⟨(51244391492057 : Int), 999999999999⟩ ⟨(74048119282963 : Int), 999999999999⟩).map PNode6.src = C549NLI891.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI891.c549Cert C549NLI891.ctxC
      C549NLI891.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI891.c549Cert C549NLI891.ctxC
      C549NLI891.sStepC C549NLI891.preC C549NLI891.hstepC
      C549NLI891.c549Check
      (hpre610_of_preC C549NLI891.piLit C549NLI891.preC fun _ => rfl)
      C549NLI891.piSJet rfl (fun _ _ => rfl) ⟨(15918848526133 : Int), 249999999999⟩ ⟨(63675394104533 : Int), 999999999999⟩ ⟨(51244391492057 : Int), 999999999999⟩ ⟨(74048119282963 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI891.leaf_pos x hmem

/-- Leaf `892` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI892.ctxC.D := hx
  have hsrc : (pnodes ⟨(1597085168969 : Int), 24999999999⟩ ⟨(63883406758761 : Int), 999999999999⟩ ⟨(51532495582807 : Int), 999999999999⟩ ⟨(74206342163043 : Int), 999999999999⟩).map PNode6.src = C549NLI892.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI892.c549Cert C549NLI892.ctxC
      C549NLI892.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI892.c549Cert C549NLI892.ctxC
      C549NLI892.sStepC C549NLI892.preC C549NLI892.hstepC
      C549NLI892.c549Check
      (hpre610_of_preC C549NLI892.piLit C549NLI892.preC fun _ => rfl)
      C549NLI892.piSJet rfl (fun _ _ => rfl) ⟨(1597085168969 : Int), 24999999999⟩ ⟨(63883406758761 : Int), 999999999999⟩ ⟨(51532495582807 : Int), 999999999999⟩ ⟨(74206342163043 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI892.leaf_pos x hmem

/-- Leaf `893` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI893.ctxC.D := hx
  have hsrc : (pnodes ⟨(33195906246301 : Int), 499999999999⟩ ⟨(66391812492603 : Int), 999999999999⟩ ⟨(13472663238591 : Int), 249999999999⟩ ⟨(38443279829699 : Int), 499999999999⟩).map PNode6.src = C549NLI893.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI893.c549Cert C549NLI893.ctxC
      C549NLI893.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI893.c549Cert C549NLI893.ctxC
      C549NLI893.sStepC C549NLI893.preC C549NLI893.hstepC
      C549NLI893.c549Check
      (hpre610_of_preC C549NLI893.piLit C549NLI893.preC fun _ => rfl)
      C549NLI893.piSJet rfl (fun _ _ => rfl) ⟨(33195906246301 : Int), 499999999999⟩ ⟨(66391812492603 : Int), 999999999999⟩ ⟨(13472663238591 : Int), 249999999999⟩ ⟨(38443279829699 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI893.leaf_pos x hmem

/-- Leaf `894` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI894.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI894.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI894.c549Cert C549NLI894.ctxC
      C549NLI894.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI894.c549Cert C549NLI894.ctxC
      C549NLI894.sStepC C549NLI894.preC C549NLI894.hstepC
      C549NLI894.c549Check
      (hpre610_of_preC C549NLI894.piLit C549NLI894.preC fun _ => rfl)
      C549NLI894.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI894.leaf_pos x hmem

/-- Leaf `895` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI895.ctxC.D := hx
  have hsrc : (pnodes ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩).map PNode6.src = C549NLI895.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI895.c549Cert C549NLI895.ctxC
      C549NLI895.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI895.c549Cert C549NLI895.ctxC
      C549NLI895.sStepC C549NLI895.preC C549NLI895.hstepC
      C549NLI895.c549Check
      (hpre610_of_preC C549NLI895.piLit C549NLI895.preC fun _ => rfl)
      C549NLI895.piSJet rfl (fun _ _ => rfl) ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI895.leaf_pos x hmem

/-- Leaf `896` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI896.ctxC.D := hx
  have hsrc : (pnodes ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩).map PNode6.src = C549NLI896.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI896.c549Cert C549NLI896.ctxC
      C549NLI896.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI896.c549Cert C549NLI896.ctxC
      C549NLI896.sStepC C549NLI896.preC C549NLI896.hstepC
      C549NLI896.c549Check
      (hpre610_of_preC C549NLI896.piLit C549NLI896.preC fun _ => rfl)
      C549NLI896.piSJet rfl (fun _ _ => rfl) ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI896.leaf_pos x hmem

/-- Leaf `897` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI897.ctxC.D := hx
  have hsrc : (pnodes ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩).map PNode6.src = C549NLI897.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI897.c549Cert C549NLI897.ctxC
      C549NLI897.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI897.c549Cert C549NLI897.ctxC
      C549NLI897.sStepC C549NLI897.preC C549NLI897.hstepC
      C549NLI897.c549Check
      (hpre610_of_preC C549NLI897.piLit C549NLI897.preC fun _ => rfl)
      C549NLI897.piSJet rfl (fun _ _ => rfl) ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI897.leaf_pos x hmem

/-- Leaf `898` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI898.ctxC.D := hx
  have hsrc : (pnodes ⟨(32287999643073 : Int), 499999999999⟩ ⟨(64575999286147 : Int), 999999999999⟩ ⟨(10413893315129 : Int), 199999999999⟩ ⟨(75025928972167 : Int), 999999999999⟩).map PNode6.src = C549NLI898.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI898.c549Cert C549NLI898.ctxC
      C549NLI898.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI898.c549Cert C549NLI898.ctxC
      C549NLI898.sStepC C549NLI898.preC C549NLI898.hstepC
      C549NLI898.c549Check
      (hpre610_of_preC C549NLI898.piLit C549NLI898.preC fun _ => rfl)
      C549NLI898.piSJet rfl (fun _ _ => rfl) ⟨(32287999643073 : Int), 499999999999⟩ ⟨(64575999286147 : Int), 999999999999⟩ ⟨(10413893315129 : Int), 199999999999⟩ ⟨(75025928972167 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI898.leaf_pos x hmem

/-- Leaf `899` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI899.ctxC.D := hx
  have hsrc : (pnodes ⟨(33682288160421 : Int), 499999999999⟩ ⟨(67364576320843 : Int), 999999999999⟩ ⟨(54731059295457 : Int), 999999999999⟩ ⟨(38988727326531 : Int), 499999999999⟩).map PNode6.src = C549NLI899.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI899.c549Cert C549NLI899.ctxC
      C549NLI899.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI899.c549Cert C549NLI899.ctxC
      C549NLI899.sStepC C549NLI899.preC C549NLI899.hstepC
      C549NLI899.c549Check
      (hpre610_of_preC C549NLI899.piLit C549NLI899.preC fun _ => rfl)
      C549NLI899.piSJet rfl (fun _ _ => rfl) ⟨(33682288160421 : Int), 499999999999⟩ ⟨(67364576320843 : Int), 999999999999⟩ ⟨(54731059295457 : Int), 999999999999⟩ ⟨(38988727326531 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI899.leaf_pos x hmem

/-- Leaf `900` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI900.ctxC.D := hx
  have hsrc : (pnodes ⟨(12458749140769 : Int), 199999999999⟩ ⟨(31146872851923 : Int), 499999999999⟩ ⟨(12847078709419 : Int), 249999999999⟩ ⟨(715560102701 : Int), 9999999999⟩).map PNode6.src = C549NLI900.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI900.c549Cert C549NLI900.ctxC
      C549NLI900.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI900.c549Cert C549NLI900.ctxC
      C549NLI900.sStepC C549NLI900.preC C549NLI900.hstepC
      C549NLI900.c549Check
      (hpre610_of_preC C549NLI900.piLit C549NLI900.preC fun _ => rfl)
      C549NLI900.piSJet rfl (fun _ _ => rfl) ⟨(12458749140769 : Int), 199999999999⟩ ⟨(31146872851923 : Int), 499999999999⟩ ⟨(12847078709419 : Int), 249999999999⟩ ⟨(715560102701 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI900.leaf_pos x hmem

/-- Leaf `901` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI901.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI901.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI901.c549Cert C549NLI901.ctxC
      C549NLI901.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI901.c549Cert C549NLI901.ctxC
      C549NLI901.sStepC C549NLI901.preC C549NLI901.hstepC
      C549NLI901.c549Check
      (hpre610_of_preC C549NLI901.piLit C549NLI901.preC fun _ => rfl)
      C549NLI901.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI901.leaf_pos x hmem

/-- Leaf `902` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI902.ctxC.D := hx
  have hsrc : (pnodes ⟨(4029628371587 : Int), 62499999999⟩ ⟨(64474053945393 : Int), 999999999999⟩ ⟨(53480841438789 : Int), 999999999999⟩ ⟨(18462135005373 : Int), 249999999999⟩).map PNode6.src = C549NLI902.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI902.c549Cert C549NLI902.ctxC
      C549NLI902.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI902.c549Cert C549NLI902.ctxC
      C549NLI902.sStepC C549NLI902.preC C549NLI902.hstepC
      C549NLI902.c549Check
      (hpre610_of_preC C549NLI902.piLit C549NLI902.preC fun _ => rfl)
      C549NLI902.piSJet rfl (fun _ _ => rfl) ⟨(4029628371587 : Int), 62499999999⟩ ⟨(64474053945393 : Int), 999999999999⟩ ⟨(53480841438789 : Int), 999999999999⟩ ⟨(18462135005373 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI902.leaf_pos x hmem

/-- Leaf `903` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI903.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI903.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI903.c549Cert C549NLI903.ctxC
      C549NLI903.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI903.c549Cert C549NLI903.ctxC
      C549NLI903.sStepC C549NLI903.preC C549NLI903.hstepC
      C549NLI903.c549Check
      (hpre610_of_preC C549NLI903.piLit C549NLI903.preC fun _ => rfl)
      C549NLI903.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI903.leaf_pos x hmem

/-- Leaf `904` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI904.ctxC.D := hx
  have hsrc : (pnodes ⟨(65500693376057 : Int), 999999999999⟩ ⟨(32750346688029 : Int), 499999999999⟩ ⟨(26476499154217 : Int), 499999999999⟩ ⟨(18555750181 : Int), 244140624⟩).map PNode6.src = C549NLI904.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI904.c549Cert C549NLI904.ctxC
      C549NLI904.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI904.c549Cert C549NLI904.ctxC
      C549NLI904.sStepC C549NLI904.preC C549NLI904.hstepC
      C549NLI904.c549Check
      (hpre610_of_preC C549NLI904.piLit C549NLI904.preC fun _ => rfl)
      C549NLI904.piSJet rfl (fun _ _ => rfl) ⟨(65500693376057 : Int), 999999999999⟩ ⟨(32750346688029 : Int), 499999999999⟩ ⟨(26476499154217 : Int), 499999999999⟩ ⟨(18555750181 : Int), 244140624⟩ hsrc
  rw [← hgen]
  exact C549NLI904.leaf_pos x hmem

/-- Leaf `905` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI905.ctxC.D := hx
  have hsrc : (pnodes ⟨(67936600318469 : Int), 999999999999⟩ ⟨(6793660031847 : Int), 99999999999⟩ ⟨(27595244032421 : Int), 499999999999⟩ ⟨(19660832498949 : Int), 249999999999⟩).map PNode6.src = C549NLI905.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI905.c549Cert C549NLI905.ctxC
      C549NLI905.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI905.c549Cert C549NLI905.ctxC
      C549NLI905.sStepC C549NLI905.preC C549NLI905.hstepC
      C549NLI905.c549Check
      (hpre610_of_preC C549NLI905.piLit C549NLI905.preC fun _ => rfl)
      C549NLI905.piSJet rfl (fun _ _ => rfl) ⟨(67936600318469 : Int), 999999999999⟩ ⟨(6793660031847 : Int), 99999999999⟩ ⟨(27595244032421 : Int), 499999999999⟩ ⟨(19660832498949 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI905.leaf_pos x hmem

/-- Leaf `906` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI906.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI906.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI906.c549Cert C549NLI906.ctxC
      C549NLI906.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI906.c549Cert C549NLI906.ctxC
      C549NLI906.sStepC C549NLI906.preC C549NLI906.hstepC
      C549NLI906.c549Check
      (hpre610_of_preC C549NLI906.piLit C549NLI906.preC fun _ => rfl)
      C549NLI906.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI906.leaf_pos x hmem

/-- Leaf `907` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI907.ctxC.D := hx
  have hsrc : (pnodes ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩).map PNode6.src = C549NLI907.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI907.c549Cert C549NLI907.ctxC
      C549NLI907.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI907.c549Cert C549NLI907.ctxC
      C549NLI907.sStepC C549NLI907.preC C549NLI907.hstepC
      C549NLI907.c549Check
      (hpre610_of_preC C549NLI907.piLit C549NLI907.preC fun _ => rfl)
      C549NLI907.piSJet rfl (fun _ _ => rfl) ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI907.leaf_pos x hmem

/-- Leaf `908` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI908.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI908.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI908.c549Cert C549NLI908.ctxC
      C549NLI908.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI908.c549Cert C549NLI908.ctxC
      C549NLI908.sStepC C549NLI908.preC C549NLI908.hstepC
      C549NLI908.c549Check
      (hpre610_of_preC C549NLI908.piLit C549NLI908.preC fun _ => rfl)
      C549NLI908.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI908.leaf_pos x hmem

/-- Leaf `909` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI909.ctxC.D := hx
  have hsrc : (pnodes ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩).map PNode6.src = C549NLI909.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI909.c549Cert C549NLI909.ctxC
      C549NLI909.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI909.c549Cert C549NLI909.ctxC
      C549NLI909.sStepC C549NLI909.preC C549NLI909.hstepC
      C549NLI909.c549Check
      (hpre610_of_preC C549NLI909.piLit C549NLI909.preC fun _ => rfl)
      C549NLI909.piSJet rfl (fun _ _ => rfl) ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI909.leaf_pos x hmem

/-- Leaf `910` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI910.ctxC.D := hx
  have hsrc : (pnodes ⟨(33203917496343 : Int), 499999999999⟩ ⟨(66407834992687 : Int), 999999999999⟩ ⟨(53717483450569 : Int), 999999999999⟩ ⟨(77035271587563 : Int), 999999999999⟩).map PNode6.src = C549NLI910.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI910.c549Cert C549NLI910.ctxC
      C549NLI910.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI910.c549Cert C549NLI910.ctxC
      C549NLI910.sStepC C549NLI910.preC C549NLI910.hstepC
      C549NLI910.c549Check
      (hpre610_of_preC C549NLI910.piLit C549NLI910.preC fun _ => rfl)
      C549NLI910.piSJet rfl (fun _ _ => rfl) ⟨(33203917496343 : Int), 499999999999⟩ ⟨(66407834992687 : Int), 999999999999⟩ ⟨(53717483450569 : Int), 999999999999⟩ ⟨(77035271587563 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI910.leaf_pos x hmem

/-- Leaf `911` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI911.ctxC.D := hx
  have hsrc : (pnodes ⟨(69135152305887 : Int), 999999999999⟩ ⟨(2160473509559 : Int), 31249999999⟩ ⟨(28135561236189 : Int), 499999999999⟩ ⟨(1998890214659 : Int), 24999999999⟩).map PNode6.src = C549NLI911.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI911.c549Cert C549NLI911.ctxC
      C549NLI911.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI911.c549Cert C549NLI911.ctxC
      C549NLI911.sStepC C549NLI911.preC C549NLI911.hstepC
      C549NLI911.c549Check
      (hpre610_of_preC C549NLI911.piLit C549NLI911.preC fun _ => rfl)
      C549NLI911.piSJet rfl (fun _ _ => rfl) ⟨(69135152305887 : Int), 999999999999⟩ ⟨(2160473509559 : Int), 31249999999⟩ ⟨(28135561236189 : Int), 499999999999⟩ ⟨(1998890214659 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI911.leaf_pos x hmem

/-- Leaf `912` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI912.ctxC.D := hx
  have hsrc : (pnodes ⟨(68085381418077 : Int), 999999999999⟩ ⟨(34042690709039 : Int), 499999999999⟩ ⟨(55410184457891 : Int), 999999999999⟩ ⟨(19686527410949 : Int), 249999999999⟩).map PNode6.src = C549NLI912.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI912.c549Cert C549NLI912.ctxC
      C549NLI912.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI912.c549Cert C549NLI912.ctxC
      C549NLI912.sStepC C549NLI912.preC C549NLI912.hstepC
      C549NLI912.c549Check
      (hpre610_of_preC C549NLI912.piLit C549NLI912.preC fun _ => rfl)
      C549NLI912.piSJet rfl (fun _ _ => rfl) ⟨(68085381418077 : Int), 999999999999⟩ ⟨(34042690709039 : Int), 499999999999⟩ ⟨(55410184457891 : Int), 999999999999⟩ ⟨(19686527410949 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI912.leaf_pos x hmem

/-- Leaf `913` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI913.ctxC.D := hx
  have hsrc : (pnodes ⟨(4423438436421 : Int), 62499999999⟩ ⟨(70775014982737 : Int), 999999999999⟩ ⟨(3620816554627 : Int), 62499999999⟩ ⟨(40810432140307 : Int), 499999999999⟩).map PNode6.src = C549NLI913.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI913.c549Cert C549NLI913.ctxC
      C549NLI913.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI913.c549Cert C549NLI913.ctxC
      C549NLI913.sStepC C549NLI913.preC C549NLI913.hstepC
      C549NLI913.c549Check
      (hpre610_of_preC C549NLI913.piLit C549NLI913.preC fun _ => rfl)
      C549NLI913.piSJet rfl (fun _ _ => rfl) ⟨(4423438436421 : Int), 62499999999⟩ ⟨(70775014982737 : Int), 999999999999⟩ ⟨(3620816554627 : Int), 62499999999⟩ ⟨(40810432140307 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI913.leaf_pos x hmem

/-- Leaf `914` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI914.ctxC.D := hx
  have hsrc : (pnodes ⟨(70909425578857 : Int), 999999999999⟩ ⟨(35454712789429 : Int), 499999999999⟩ ⟨(58114435099677 : Int), 999999999999⟩ ⟨(20431296007737 : Int), 249999999999⟩).map PNode6.src = C549NLI914.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI914.c549Cert C549NLI914.ctxC
      C549NLI914.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI914.c549Cert C549NLI914.ctxC
      C549NLI914.sStepC C549NLI914.preC C549NLI914.hstepC
      C549NLI914.c549Check
      (hpre610_of_preC C549NLI914.piLit C549NLI914.preC fun _ => rfl)
      C549NLI914.piSJet rfl (fun _ _ => rfl) ⟨(70909425578857 : Int), 999999999999⟩ ⟨(35454712789429 : Int), 499999999999⟩ ⟨(58114435099677 : Int), 999999999999⟩ ⟨(20431296007737 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI914.leaf_pos x hmem

/-- Leaf `915` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI915.ctxC.D := hx
  have hsrc : (pnodes ⟨(92132363493 : Int), 1249999999⟩ ⟨(73705890794401 : Int), 999999999999⟩ ⟨(60773965087287 : Int), 999999999999⟩ ⟨(8468554683747 : Int), 99999999999⟩).map PNode6.src = C549NLI915.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI915.c549Cert C549NLI915.ctxC
      C549NLI915.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI915.c549Cert C549NLI915.ctxC
      C549NLI915.sStepC C549NLI915.preC C549NLI915.hstepC
      C549NLI915.c549Check
      (hpre610_of_preC C549NLI915.piLit C549NLI915.preC fun _ => rfl)
      C549NLI915.piSJet rfl (fun _ _ => rfl) ⟨(92132363493 : Int), 1249999999⟩ ⟨(73705890794401 : Int), 999999999999⟩ ⟨(60773965087287 : Int), 999999999999⟩ ⟨(8468554683747 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI915.leaf_pos x hmem

/-- Leaf `916` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI916.ctxC.D := hx
  have hsrc : (pnodes ⟨(13698663340557 : Int), 199999999999⟩ ⟨(34246658351393 : Int), 499999999999⟩ ⟨(28594200505459 : Int), 499999999999⟩ ⟨(39090138320651 : Int), 499999999999⟩).map PNode6.src = C549NLI916.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI916.c549Cert C549NLI916.ctxC
      C549NLI916.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI916.c549Cert C549NLI916.ctxC
      C549NLI916.sStepC C549NLI916.preC C549NLI916.hstepC
      C549NLI916.c549Check
      (hpre610_of_preC C549NLI916.piLit C549NLI916.preC fun _ => rfl)
      C549NLI916.piSJet rfl (fun _ _ => rfl) ⟨(13698663340557 : Int), 199999999999⟩ ⟨(34246658351393 : Int), 499999999999⟩ ⟨(28594200505459 : Int), 499999999999⟩ ⟨(39090138320651 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI916.leaf_pos x hmem

/-- Leaf `917` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI917.ctxC.D := hx
  have hsrc : (pnodes ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩).map PNode6.src = C549NLI917.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI917.c549Cert C549NLI917.ctxC
      C549NLI917.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI917.c549Cert C549NLI917.ctxC
      C549NLI917.sStepC C549NLI917.preC C549NLI917.hstepC
      C549NLI917.c549Check
      (hpre610_of_preC C549NLI917.piLit C549NLI917.preC fun _ => rfl)
      C549NLI917.piSJet rfl (fun _ _ => rfl) ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI917.leaf_pos x hmem

/-- Leaf `918` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI918.ctxC.D := hx
  have hsrc : (pnodes ⟨(71839984340073 : Int), 999999999999⟩ ⟨(35919992170037 : Int), 499999999999⟩ ⟨(11773616968743 : Int), 199999999999⟩ ⟨(41402038859207 : Int), 499999999999⟩).map PNode6.src = C549NLI918.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI918.c549Cert C549NLI918.ctxC
      C549NLI918.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI918.c549Cert C549NLI918.ctxC
      C549NLI918.sStepC C549NLI918.preC C549NLI918.hstepC
      C549NLI918.c549Check
      (hpre610_of_preC C549NLI918.piLit C549NLI918.preC fun _ => rfl)
      C549NLI918.piSJet rfl (fun _ _ => rfl) ⟨(71839984340073 : Int), 999999999999⟩ ⟨(35919992170037 : Int), 499999999999⟩ ⟨(11773616968743 : Int), 199999999999⟩ ⟨(41402038859207 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI918.leaf_pos x hmem

/-- Leaf `919` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI919.ctxC.D := hx
  have hsrc : (pnodes ⟨(35958672183851 : Int), 499999999999⟩ ⟨(71917344367703 : Int), 999999999999⟩ ⟨(11794717186521 : Int), 199999999999⟩ ⟨(41431645526261 : Int), 499999999999⟩).map PNode6.src = C549NLI919.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI919.c549Cert C549NLI919.ctxC
      C549NLI919.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI919.c549Cert C549NLI919.ctxC
      C549NLI919.sStepC C549NLI919.preC C549NLI919.hstepC
      C549NLI919.c549Check
      (hpre610_of_preC C549NLI919.piLit C549NLI919.preC fun _ => rfl)
      C549NLI919.piSJet rfl (fun _ _ => rfl) ⟨(35958672183851 : Int), 499999999999⟩ ⟨(71917344367703 : Int), 999999999999⟩ ⟨(11794717186521 : Int), 199999999999⟩ ⟨(41431645526261 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI919.leaf_pos x hmem

/-- Leaf `920` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI920.ctxC.D := hx
  have hsrc : (pnodes ⟨(9370272533457 : Int), 124999999999⟩ ⟨(74962180267657 : Int), 999999999999⟩ ⟨(15471964239289 : Int), 249999999999⟩ ⟨(8607293478331 : Int), 99999999999⟩).map PNode6.src = C549NLI920.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI920.c549Cert C549NLI920.ctxC
      C549NLI920.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI920.c549Cert C549NLI920.ctxC
      C549NLI920.sStepC C549NLI920.preC C549NLI920.hstepC
      C549NLI920.c549Check
      (hpre610_of_preC C549NLI920.piLit C549NLI920.preC fun _ => rfl)
      C549NLI920.piSJet rfl (fun _ _ => rfl) ⟨(9370272533457 : Int), 124999999999⟩ ⟨(74962180267657 : Int), 999999999999⟩ ⟨(15471964239289 : Int), 249999999999⟩ ⟨(8607293478331 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI920.leaf_pos x hmem

/-- Leaf `921` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI921.ctxC.D := hx
  have hsrc : (pnodes ⟨(17449078300459 : Int), 249999999999⟩ ⟨(69796313201837 : Int), 999999999999⟩ ⟨(56935423849691 : Int), 999999999999⟩ ⟨(20157827549419 : Int), 249999999999⟩).map PNode6.src = C549NLI921.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI921.c549Cert C549NLI921.ctxC
      C549NLI921.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI921.c549Cert C549NLI921.ctxC
      C549NLI921.sStepC C549NLI921.preC C549NLI921.hstepC
      C549NLI921.c549Check
      (hpre610_of_preC C549NLI921.piLit C549NLI921.preC fun _ => rfl)
      C549NLI921.piSJet rfl (fun _ _ => rfl) ⟨(17449078300459 : Int), 249999999999⟩ ⟨(69796313201837 : Int), 999999999999⟩ ⟨(56935423849691 : Int), 999999999999⟩ ⟨(20157827549419 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI921.leaf_pos x hmem

/-- Leaf `922` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI922.ctxC.D := hx
  have hsrc : (pnodes ⟨(72408757859331 : Int), 999999999999⟩ ⟨(18102189464833 : Int), 249999999999⟩ ⟨(59330641521279 : Int), 999999999999⟩ ⟨(8346215553253 : Int), 99999999999⟩).map PNode6.src = C549NLI922.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI922.c549Cert C549NLI922.ctxC
      C549NLI922.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI922.c549Cert C549NLI922.ctxC
      C549NLI922.sStepC C549NLI922.preC C549NLI922.hstepC
      C549NLI922.c549Check
      (hpre610_of_preC C549NLI922.piLit C549NLI922.preC fun _ => rfl)
      C549NLI922.piSJet rfl (fun _ _ => rfl) ⟨(72408757859331 : Int), 999999999999⟩ ⟨(18102189464833 : Int), 249999999999⟩ ⟨(59330641521279 : Int), 999999999999⟩ ⟨(8346215553253 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI922.leaf_pos x hmem

/-- Leaf `923` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI923.ctxC.D := hx
  have hsrc : (pnodes ⟨(74178453261197 : Int), 999999999999⟩ ⟨(37089226630599 : Int), 499999999999⟩ ⟨(58285262243721 : Int), 999999999999⟩ ⟨(87222210827449 : Int), 999999999999⟩).map PNode6.src = C549NLI923.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI923.c549Cert C549NLI923.ctxC
      C549NLI923.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI923.c549Cert C549NLI923.ctxC
      C549NLI923.sStepC C549NLI923.preC C549NLI923.hstepC
      C549NLI923.c549Check
      (hpre610_of_preC C549NLI923.piLit C549NLI923.preC fun _ => rfl)
      C549NLI923.piSJet rfl (fun _ _ => rfl) ⟨(74178453261197 : Int), 999999999999⟩ ⟨(37089226630599 : Int), 499999999999⟩ ⟨(58285262243721 : Int), 999999999999⟩ ⟨(87222210827449 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI923.leaf_pos x hmem

/-- Leaf `924` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI924.ctxC.D := hx
  have hsrc : (pnodes ⟨(2833921532053 : Int), 39999999999⟩ ⟨(35424019150663 : Int), 499999999999⟩ ⟨(57854394083359 : Int), 999999999999⟩ ⟨(81803167099689 : Int), 999999999999⟩).map PNode6.src = C549NLI924.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI924.c549Cert C549NLI924.ctxC
      C549NLI924.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI924.c549Cert C549NLI924.ctxC
      C549NLI924.sStepC C549NLI924.preC C549NLI924.hstepC
      C549NLI924.c549Check
      (hpre610_of_preC C549NLI924.piLit C549NLI924.preC fun _ => rfl)
      C549NLI924.piSJet rfl (fun _ _ => rfl) ⟨(2833921532053 : Int), 39999999999⟩ ⟨(35424019150663 : Int), 499999999999⟩ ⟨(57854394083359 : Int), 999999999999⟩ ⟨(81803167099689 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI924.leaf_pos x hmem

/-- Leaf `925` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI925.ctxC.D := hx
  have hsrc : (pnodes ⟨(9217613206699 : Int), 124999999999⟩ ⟨(73740905653593 : Int), 999999999999⟩ ⟨(60551972219499 : Int), 999999999999⟩ ⟨(84905247149709 : Int), 999999999999⟩).map PNode6.src = C549NLI925.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI925.c549Cert C549NLI925.ctxC
      C549NLI925.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI925.c549Cert C549NLI925.ctxC
      C549NLI925.sStepC C549NLI925.preC C549NLI925.hstepC
      C549NLI925.c549Check
      (hpre610_of_preC C549NLI925.piLit C549NLI925.preC fun _ => rfl)
      C549NLI925.piSJet rfl (fun _ _ => rfl) ⟨(9217613206699 : Int), 124999999999⟩ ⟨(73740905653593 : Int), 999999999999⟩ ⟨(60551972219499 : Int), 999999999999⟩ ⟨(84905247149709 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI925.leaf_pos x hmem

/-- Leaf `926` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI926.ctxC.D := hx
  have hsrc : (pnodes ⟨(18486289053731 : Int), 249999999999⟩ ⟨(2957806248597 : Int), 39999999999⟩ ⟨(60830740316211 : Int), 999999999999⟩ ⟨(2126527875417 : Int), 24999999999⟩).map PNode6.src = C549NLI926.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI926.c549Cert C549NLI926.ctxC
      C549NLI926.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI926.c549Cert C549NLI926.ctxC
      C549NLI926.sStepC C549NLI926.preC C549NLI926.hstepC
      C549NLI926.c549Check
      (hpre610_of_preC C549NLI926.piLit C549NLI926.preC fun _ => rfl)
      C549NLI926.piSJet rfl (fun _ _ => rfl) ⟨(18486289053731 : Int), 249999999999⟩ ⟨(2957806248597 : Int), 39999999999⟩ ⟨(60830740316211 : Int), 999999999999⟩ ⟨(2126527875417 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI926.leaf_pos x hmem

/-- Leaf `927` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI927.ctxC.D := hx
  have hsrc : (pnodes ⟨(7694837419741 : Int), 99999999999⟩ ⟨(76948374197411 : Int), 999999999999⟩ ⟨(31839116463811 : Int), 499999999999⟩ ⟨(22061260212283 : Int), 249999999999⟩).map PNode6.src = C549NLI927.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI927.c549Cert C549NLI927.ctxC
      C549NLI927.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI927.c549Cert C549NLI927.ctxC
      C549NLI927.sStepC C549NLI927.preC C549NLI927.hstepC
      C549NLI927.c549Check
      (hpre610_of_preC C549NLI927.piLit C549NLI927.preC fun _ => rfl)
      C549NLI927.piSJet rfl (fun _ _ => rfl) ⟨(7694837419741 : Int), 99999999999⟩ ⟨(76948374197411 : Int), 999999999999⟩ ⟨(31839116463811 : Int), 499999999999⟩ ⟨(22061260212283 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI927.leaf_pos x hmem

/-- Leaf `928` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI928.ctxC.D := hx
  have hsrc : (pnodes ⟨(15219168253067 : Int), 249999999999⟩ ⟨(60876673012269 : Int), 999999999999⟩ ⟨(313046632753 : Int), 6249999999⟩ ⟨(70022745308713 : Int), 999999999999⟩).map PNode6.src = C549NLI928.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI928.c549Cert C549NLI928.ctxC
      C549NLI928.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI928.c549Cert C549NLI928.ctxC
      C549NLI928.sStepC C549NLI928.preC C549NLI928.hstepC
      C549NLI928.c549Check
      (hpre610_of_preC C549NLI928.piLit C549NLI928.preC fun _ => rfl)
      C549NLI928.piSJet rfl (fun _ _ => rfl) ⟨(15219168253067 : Int), 249999999999⟩ ⟨(60876673012269 : Int), 999999999999⟩ ⟨(313046632753 : Int), 6249999999⟩ ⟨(70022745308713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI928.leaf_pos x hmem

/-- Leaf `929` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI929.ctxC.D := hx
  have hsrc : (pnodes ⟨(12632230686339 : Int), 199999999999⟩ ⟨(3947572089481 : Int), 62499999999⟩ ⟨(163419499613 : Int), 3124999999⟩ ⟨(72415295907833 : Int), 999999999999⟩).map PNode6.src = C549NLI929.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI929.c549Cert C549NLI929.ctxC
      C549NLI929.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI929.c549Cert C549NLI929.ctxC
      C549NLI929.sStepC C549NLI929.preC C549NLI929.hstepC
      C549NLI929.c549Check
      (hpre610_of_preC C549NLI929.piLit C549NLI929.preC fun _ => rfl)
      C549NLI929.piSJet rfl (fun _ _ => rfl) ⟨(12632230686339 : Int), 199999999999⟩ ⟨(3947572089481 : Int), 62499999999⟩ ⟨(163419499613 : Int), 3124999999⟩ ⟨(72415295907833 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI929.leaf_pos x hmem

/-- Leaf `930` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI930.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI930.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI930.c549Cert C549NLI930.ctxC
      C549NLI930.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI930.c549Cert C549NLI930.ctxC
      C549NLI930.sStepC C549NLI930.preC C549NLI930.hstepC
      C549NLI930.c549Check
      (hpre610_of_preC C549NLI930.piLit C549NLI930.preC fun _ => rfl)
      C549NLI930.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI930.leaf_pos x hmem

/-- Leaf `931` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI931.ctxC.D := hx
  have hsrc : (pnodes ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩).map PNode6.src = C549NLI931.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI931.c549Cert C549NLI931.ctxC
      C549NLI931.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI931.c549Cert C549NLI931.ctxC
      C549NLI931.sStepC C549NLI931.preC C549NLI931.hstepC
      C549NLI931.c549Check
      (hpre610_of_preC C549NLI931.piLit C549NLI931.preC fun _ => rfl)
      C549NLI931.piSJet rfl (fun _ _ => rfl) ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI931.leaf_pos x hmem

/-- Leaf `932` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI932.ctxC.D := hx
  have hsrc : (pnodes ⟨(64667380620559 : Int), 999999999999⟩ ⟨(808342257757 : Int), 12499999999⟩ ⟨(25718046245083 : Int), 499999999999⟩ ⟨(37808956022323 : Int), 499999999999⟩).map PNode6.src = C549NLI932.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI932.c549Cert C549NLI932.ctxC
      C549NLI932.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI932.c549Cert C549NLI932.ctxC
      C549NLI932.sStepC C549NLI932.preC C549NLI932.hstepC
      C549NLI932.c549Check
      (hpre610_of_preC C549NLI932.piLit C549NLI932.preC fun _ => rfl)
      C549NLI932.piSJet rfl (fun _ _ => rfl) ⟨(64667380620559 : Int), 999999999999⟩ ⟨(808342257757 : Int), 12499999999⟩ ⟨(25718046245083 : Int), 499999999999⟩ ⟨(37808956022323 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI932.leaf_pos x hmem

/-- Leaf `933` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI933.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628441310409 : Int), 999999999999⟩ ⟨(6562844131041 : Int), 99999999999⟩ ⟨(52060790933937 : Int), 999999999999⟩ ⟨(38418285571459 : Int), 499999999999⟩).map PNode6.src = C549NLI933.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI933.c549Cert C549NLI933.ctxC
      C549NLI933.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI933.c549Cert C549NLI933.ctxC
      C549NLI933.sStepC C549NLI933.preC C549NLI933.hstepC
      C549NLI933.c549Check
      (hpre610_of_preC C549NLI933.piLit C549NLI933.preC fun _ => rfl)
      C549NLI933.piSJet rfl (fun _ _ => rfl) ⟨(65628441310409 : Int), 999999999999⟩ ⟨(6562844131041 : Int), 99999999999⟩ ⟨(52060790933937 : Int), 999999999999⟩ ⟨(38418285571459 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI933.leaf_pos x hmem

/-- Leaf `934` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI934.ctxC.D := hx
  have hsrc : (pnodes ⟨(12458749140769 : Int), 199999999999⟩ ⟨(31146872851923 : Int), 499999999999⟩ ⟨(12847078709419 : Int), 249999999999⟩ ⟨(715560102701 : Int), 9999999999⟩).map PNode6.src = C549NLI934.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI934.c549Cert C549NLI934.ctxC
      C549NLI934.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI934.c549Cert C549NLI934.ctxC
      C549NLI934.sStepC C549NLI934.preC C549NLI934.hstepC
      C549NLI934.c549Check
      (hpre610_of_preC C549NLI934.piLit C549NLI934.preC fun _ => rfl)
      C549NLI934.piSJet rfl (fun _ _ => rfl) ⟨(12458749140769 : Int), 199999999999⟩ ⟨(31146872851923 : Int), 499999999999⟩ ⟨(12847078709419 : Int), 249999999999⟩ ⟨(715560102701 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI934.leaf_pos x hmem

/-- Leaf `935` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI935.ctxC.D := hx
  have hsrc : (pnodes ⟨(4029628371587 : Int), 62499999999⟩ ⟨(64474053945393 : Int), 999999999999⟩ ⟨(53480841438789 : Int), 999999999999⟩ ⟨(18462135005373 : Int), 249999999999⟩).map PNode6.src = C549NLI935.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI935.c549Cert C549NLI935.ctxC
      C549NLI935.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI935.c549Cert C549NLI935.ctxC
      C549NLI935.sStepC C549NLI935.preC C549NLI935.hstepC
      C549NLI935.c549Check
      (hpre610_of_preC C549NLI935.piLit C549NLI935.preC fun _ => rfl)
      C549NLI935.piSJet rfl (fun _ _ => rfl) ⟨(4029628371587 : Int), 62499999999⟩ ⟨(64474053945393 : Int), 999999999999⟩ ⟨(53480841438789 : Int), 999999999999⟩ ⟨(18462135005373 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI935.leaf_pos x hmem

/-- Leaf `936` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI936.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI936.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI936.c549Cert C549NLI936.ctxC
      C549NLI936.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI936.c549Cert C549NLI936.ctxC
      C549NLI936.sStepC C549NLI936.preC C549NLI936.hstepC
      C549NLI936.c549Check
      (hpre610_of_preC C549NLI936.piLit C549NLI936.preC fun _ => rfl)
      C549NLI936.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI936.leaf_pos x hmem

/-- Leaf `937` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI937.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI937.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI937.c549Cert C549NLI937.ctxC
      C549NLI937.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI937.c549Cert C549NLI937.ctxC
      C549NLI937.sStepC C549NLI937.preC C549NLI937.hstepC
      C549NLI937.c549Check
      (hpre610_of_preC C549NLI937.piLit C549NLI937.preC fun _ => rfl)
      C549NLI937.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI937.leaf_pos x hmem

/-- Leaf `938` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI938.ctxC.D := hx
  have hsrc : (pnodes ⟨(66136481367069 : Int), 999999999999⟩ ⟨(6613648136707 : Int), 99999999999⟩ ⟨(10553945053979 : Int), 199999999999⟩ ⟨(77223211731793 : Int), 999999999999⟩).map PNode6.src = C549NLI938.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI938.c549Cert C549NLI938.ctxC
      C549NLI938.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI938.c549Cert C549NLI938.ctxC
      C549NLI938.sStepC C549NLI938.preC C549NLI938.hstepC
      C549NLI938.c549Check
      (hpre610_of_preC C549NLI938.piLit C549NLI938.preC fun _ => rfl)
      C549NLI938.piSJet rfl (fun _ _ => rfl) ⟨(66136481367069 : Int), 999999999999⟩ ⟨(6613648136707 : Int), 99999999999⟩ ⟨(10553945053979 : Int), 199999999999⟩ ⟨(77223211731793 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI938.leaf_pos x hmem

/-- Leaf `939` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI939.ctxC.D := hx
  have hsrc : (pnodes ⟨(67330755266961 : Int), 999999999999⟩ ⟨(33665377633481 : Int), 499999999999⟩ ⟨(53680638976579 : Int), 999999999999⟩ ⟨(78646361700367 : Int), 999999999999⟩).map PNode6.src = C549NLI939.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI939.c549Cert C549NLI939.ctxC
      C549NLI939.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI939.c549Cert C549NLI939.ctxC
      C549NLI939.sStepC C549NLI939.preC C549NLI939.hstepC
      C549NLI939.c549Check
      (hpre610_of_preC C549NLI939.piLit C549NLI939.preC fun _ => rfl)
      C549NLI939.piSJet rfl (fun _ _ => rfl) ⟨(67330755266961 : Int), 999999999999⟩ ⟨(33665377633481 : Int), 499999999999⟩ ⟨(53680638976579 : Int), 999999999999⟩ ⟨(78646361700367 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI939.leaf_pos x hmem

/-- Leaf `940` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI940.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI940.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI940.c549Cert C549NLI940.ctxC
      C549NLI940.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI940.c549Cert C549NLI940.ctxC
      C549NLI940.sStepC C549NLI940.preC C549NLI940.hstepC
      C549NLI940.c549Check
      (hpre610_of_preC C549NLI940.piLit C549NLI940.preC fun _ => rfl)
      C549NLI940.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI940.leaf_pos x hmem

/-- Leaf `941` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI941.ctxC.D := hx
  have hsrc : (pnodes ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩).map PNode6.src = C549NLI941.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI941.c549Cert C549NLI941.ctxC
      C549NLI941.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI941.c549Cert C549NLI941.ctxC
      C549NLI941.sStepC C549NLI941.preC C549NLI941.hstepC
      C549NLI941.c549Check
      (hpre610_of_preC C549NLI941.piLit C549NLI941.preC fun _ => rfl)
      C549NLI941.piSJet rfl (fun _ _ => rfl) ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI941.leaf_pos x hmem

/-- Leaf `942` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI942.ctxC.D := hx
  have hsrc : (pnodes ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩).map PNode6.src = C549NLI942.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI942.c549Cert C549NLI942.ctxC
      C549NLI942.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI942.c549Cert C549NLI942.ctxC
      C549NLI942.sStepC C549NLI942.preC C549NLI942.hstepC
      C549NLI942.c549Check
      (hpre610_of_preC C549NLI942.piLit C549NLI942.preC fun _ => rfl)
      C549NLI942.piSJet rfl (fun _ _ => rfl) ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI942.leaf_pos x hmem

/-- Leaf `943` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI943.ctxC.D := hx
  have hsrc : (pnodes ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩).map PNode6.src = C549NLI943.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI943.c549Cert C549NLI943.ctxC
      C549NLI943.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI943.c549Cert C549NLI943.ctxC
      C549NLI943.sStepC C549NLI943.preC C549NLI943.hstepC
      C549NLI943.c549Check
      (hpre610_of_preC C549NLI943.piLit C549NLI943.preC fun _ => rfl)
      C549NLI943.piSJet rfl (fun _ _ => rfl) ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI943.leaf_pos x hmem

/-- Leaf `944` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI944.ctxC.D := hx
  have hsrc : (pnodes ⟨(65588607838959 : Int), 999999999999⟩ ⟨(819857597987 : Int), 12499999999⟩ ⟨(2599805412509 : Int), 49999999999⟩ ⟨(7681234069693 : Int), 99999999999⟩).map PNode6.src = C549NLI944.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI944.c549Cert C549NLI944.ctxC
      C549NLI944.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI944.c549Cert C549NLI944.ctxC
      C549NLI944.sStepC C549NLI944.preC C549NLI944.hstepC
      C549NLI944.c549Check
      (hpre610_of_preC C549NLI944.piLit C549NLI944.preC fun _ => rfl)
      C549NLI944.piSJet rfl (fun _ _ => rfl) ⟨(65588607838959 : Int), 999999999999⟩ ⟨(819857597987 : Int), 12499999999⟩ ⟨(2599805412509 : Int), 49999999999⟩ ⟨(7681234069693 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI944.leaf_pos x hmem

/-- Leaf `945` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI945.ctxC.D := hx
  have hsrc : (pnodes ⟨(16591485149727 : Int), 249999999999⟩ ⟨(66365940598909 : Int), 999999999999⟩ ⟨(10479099783401 : Int), 199999999999⟩ ⟨(38934521431481 : Int), 499999999999⟩).map PNode6.src = C549NLI945.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI945.c549Cert C549NLI945.ctxC
      C549NLI945.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI945.c549Cert C549NLI945.ctxC
      C549NLI945.sStepC C549NLI945.preC C549NLI945.hstepC
      C549NLI945.c549Check
      (hpre610_of_preC C549NLI945.piLit C549NLI945.preC fun _ => rfl)
      C549NLI945.piSJet rfl (fun _ _ => rfl) ⟨(16591485149727 : Int), 249999999999⟩ ⟨(66365940598909 : Int), 999999999999⟩ ⟨(10479099783401 : Int), 199999999999⟩ ⟨(38934521431481 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI945.leaf_pos x hmem

/-- Leaf `946` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI946.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI946.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI946.c549Cert C549NLI946.ctxC
      C549NLI946.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI946.c549Cert C549NLI946.ctxC
      C549NLI946.sStepC C549NLI946.preC C549NLI946.hstepC
      C549NLI946.c549Check
      (hpre610_of_preC C549NLI946.piLit C549NLI946.preC fun _ => rfl)
      C549NLI946.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI946.leaf_pos x hmem

/-- Leaf `947` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI947.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI947.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI947.c549Cert C549NLI947.ctxC
      C549NLI947.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI947.c549Cert C549NLI947.ctxC
      C549NLI947.sStepC C549NLI947.preC C549NLI947.hstepC
      C549NLI947.c549Check
      (hpre610_of_preC C549NLI947.piLit C549NLI947.preC fun _ => rfl)
      C549NLI947.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI947.leaf_pos x hmem

/-- Leaf `948` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI948.ctxC.D := hx
  have hsrc : (pnodes ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩).map PNode6.src = C549NLI948.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI948.c549Cert C549NLI948.ctxC
      C549NLI948.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI948.c549Cert C549NLI948.ctxC
      C549NLI948.sStepC C549NLI948.preC C549NLI948.hstepC
      C549NLI948.c549Check
      (hpre610_of_preC C549NLI948.piLit C549NLI948.preC fun _ => rfl)
      C549NLI948.piSJet rfl (fun _ _ => rfl) ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI948.leaf_pos x hmem

/-- Leaf `949` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI949.ctxC.D := hx
  have hsrc : (pnodes ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩).map PNode6.src = C549NLI949.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI949.c549Cert C549NLI949.ctxC
      C549NLI949.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI949.c549Cert C549NLI949.ctxC
      C549NLI949.sStepC C549NLI949.preC C549NLI949.hstepC
      C549NLI949.c549Check
      (hpre610_of_preC C549NLI949.piLit C549NLI949.preC fun _ => rfl)
      C549NLI949.piSJet rfl (fun _ _ => rfl) ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI949.leaf_pos x hmem

/-- Leaf `950` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI950.ctxC.D := hx
  have hsrc : (pnodes ⟨(262757942131 : Int), 3906249999⟩ ⟨(67266033185537 : Int), 999999999999⟩ ⟨(53587630994933 : Int), 999999999999⟩ ⟨(19649752297081 : Int), 249999999999⟩).map PNode6.src = C549NLI950.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI950.c549Cert C549NLI950.ctxC
      C549NLI950.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI950.c549Cert C549NLI950.ctxC
      C549NLI950.sStepC C549NLI950.preC C549NLI950.hstepC
      C549NLI950.c549Check
      (hpre610_of_preC C549NLI950.piLit C549NLI950.preC fun _ => rfl)
      C549NLI950.piSJet rfl (fun _ _ => rfl) ⟨(262757942131 : Int), 3906249999⟩ ⟨(67266033185537 : Int), 999999999999⟩ ⟨(53587630994933 : Int), 999999999999⟩ ⟨(19649752297081 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI950.leaf_pos x hmem

/-- Leaf `951` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI951.ctxC.D := hx
  have hsrc : (pnodes ⟨(68300443719323 : Int), 999999999999⟩ ⟨(17075110929831 : Int), 249999999999⟩ ⟨(13575911822259 : Int), 249999999999⟩ ⟨(79881256347287 : Int), 999999999999⟩).map PNode6.src = C549NLI951.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI951.c549Cert C549NLI951.ctxC
      C549NLI951.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI951.c549Cert C549NLI951.ctxC
      C549NLI951.sStepC C549NLI951.preC C549NLI951.hstepC
      C549NLI951.c549Check
      (hpre610_of_preC C549NLI951.piLit C549NLI951.preC fun _ => rfl)
      C549NLI951.piSJet rfl (fun _ _ => rfl) ⟨(68300443719323 : Int), 999999999999⟩ ⟨(17075110929831 : Int), 249999999999⟩ ⟨(13575911822259 : Int), 249999999999⟩ ⟨(79881256347287 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI951.leaf_pos x hmem

/-- Leaf `952` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI952.ctxC.D := hx
  have hsrc : (pnodes ⟨(6895036390017 : Int), 99999999999⟩ ⟨(68950363900171 : Int), 999999999999⟩ ⟨(55319461650969 : Int), 999999999999⟩ ⟨(80299828932439 : Int), 999999999999⟩).map PNode6.src = C549NLI952.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI952.c549Cert C549NLI952.ctxC
      C549NLI952.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI952.c549Cert C549NLI952.ctxC
      C549NLI952.sStepC C549NLI952.preC C549NLI952.hstepC
      C549NLI952.c549Check
      (hpre610_of_preC C549NLI952.piLit C549NLI952.preC fun _ => rfl)
      C549NLI952.piSJet rfl (fun _ _ => rfl) ⟨(6895036390017 : Int), 99999999999⟩ ⟨(68950363900171 : Int), 999999999999⟩ ⟨(55319461650969 : Int), 999999999999⟩ ⟨(80299828932439 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI952.leaf_pos x hmem

/-- Leaf `953` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI953.ctxC.D := hx
  have hsrc : (pnodes ⟨(17483151222473 : Int), 249999999999⟩ ⟨(69932604889893 : Int), 999999999999⟩ ⟨(55926836764377 : Int), 999999999999⟩ ⟨(81567931093673 : Int), 999999999999⟩).map PNode6.src = C549NLI953.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI953.c549Cert C549NLI953.ctxC
      C549NLI953.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI953.c549Cert C549NLI953.ctxC
      C549NLI953.sStepC C549NLI953.preC C549NLI953.hstepC
      C549NLI953.c549Check
      (hpre610_of_preC C549NLI953.piLit C549NLI953.preC fun _ => rfl)
      C549NLI953.piSJet rfl (fun _ _ => rfl) ⟨(17483151222473 : Int), 249999999999⟩ ⟨(69932604889893 : Int), 999999999999⟩ ⟨(55926836764377 : Int), 999999999999⟩ ⟨(81567931093673 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI953.leaf_pos x hmem

/-- Leaf `954` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI954.ctxC.D := hx
  have hsrc : (pnodes ⟨(35856375811863 : Int), 499999999999⟩ ⟨(71712751623727 : Int), 999999999999⟩ ⟨(58011898536597 : Int), 999999999999⟩ ⟨(2079672017271 : Int), 24999999999⟩).map PNode6.src = C549NLI954.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI954.c549Cert C549NLI954.ctxC
      C549NLI954.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI954.c549Cert C549NLI954.ctxC
      C549NLI954.sStepC C549NLI954.preC C549NLI954.hstepC
      C549NLI954.c549Check
      (hpre610_of_preC C549NLI954.piLit C549NLI954.preC fun _ => rfl)
      C549NLI954.piSJet rfl (fun _ _ => rfl) ⟨(35856375811863 : Int), 499999999999⟩ ⟨(71712751623727 : Int), 999999999999⟩ ⟨(58011898536597 : Int), 999999999999⟩ ⟨(2079672017271 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI954.leaf_pos x hmem

/-- Leaf `955` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI955.ctxC.D := hx
  have hsrc : (pnodes ⟨(72924524189557 : Int), 999999999999⟩ ⟨(36462262094779 : Int), 499999999999⟩ ⟨(58902132358149 : Int), 999999999999⟩ ⟨(10581906181817 : Int), 124999999999⟩).map PNode6.src = C549NLI955.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI955.c549Cert C549NLI955.ctxC
      C549NLI955.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI955.c549Cert C549NLI955.ctxC
      C549NLI955.sStepC C549NLI955.preC C549NLI955.hstepC
      C549NLI955.c549Check
      (hpre610_of_preC C549NLI955.piLit C549NLI955.preC fun _ => rfl)
      C549NLI955.piSJet rfl (fun _ _ => rfl) ⟨(72924524189557 : Int), 999999999999⟩ ⟨(36462262094779 : Int), 499999999999⟩ ⟨(58902132358149 : Int), 999999999999⟩ ⟨(10581906181817 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI955.leaf_pos x hmem

/-- Leaf `956` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI956.ctxC.D := hx
  have hsrc : (pnodes ⟨(17629191153161 : Int), 249999999999⟩ ⟨(14103352922529 : Int), 199999999999⟩ ⟨(5675030721133 : Int), 99999999999⟩ ⟨(82003846338389 : Int), 999999999999⟩).map PNode6.src = C549NLI956.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI956.c549Cert C549NLI956.ctxC
      C549NLI956.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI956.c549Cert C549NLI956.ctxC
      C549NLI956.sStepC C549NLI956.preC C549NLI956.hstepC
      C549NLI956.c549Check
      (hpre610_of_preC C549NLI956.piLit C549NLI956.preC fun _ => rfl)
      C549NLI956.piSJet rfl (fun _ _ => rfl) ⟨(17629191153161 : Int), 249999999999⟩ ⟨(14103352922529 : Int), 199999999999⟩ ⟨(5675030721133 : Int), 99999999999⟩ ⟨(82003846338389 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI956.leaf_pos x hmem

/-- Leaf `957` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI957.ctxC.D := hx
  have hsrc : (pnodes ⟨(17930281935639 : Int), 249999999999⟩ ⟨(71721127742557 : Int), 999999999999⟩ ⟨(57631866769303 : Int), 999999999999⟩ ⟨(208662530507 : Int), 2499999999⟩).map PNode6.src = C549NLI957.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI957.c549Cert C549NLI957.ctxC
      C549NLI957.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI957.c549Cert C549NLI957.ctxC
      C549NLI957.sStepC C549NLI957.preC C549NLI957.hstepC
      C549NLI957.c549Check
      (hpre610_of_preC C549NLI957.piLit C549NLI957.preC fun _ => rfl)
      C549NLI957.piSJet rfl (fun _ _ => rfl) ⟨(17930281935639 : Int), 249999999999⟩ ⟨(71721127742557 : Int), 999999999999⟩ ⟨(57631866769303 : Int), 999999999999⟩ ⟨(208662530507 : Int), 2499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI957.leaf_pos x hmem

/-- Leaf `958` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI958.ctxC.D := hx
  have hsrc : (pnodes ⟨(74178453261197 : Int), 999999999999⟩ ⟨(37089226630599 : Int), 499999999999⟩ ⟨(58285262243721 : Int), 999999999999⟩ ⟨(87222210827449 : Int), 999999999999⟩).map PNode6.src = C549NLI958.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI958.c549Cert C549NLI958.ctxC
      C549NLI958.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI958.c549Cert C549NLI958.ctxC
      C549NLI958.sStepC C549NLI958.preC C549NLI958.hstepC
      C549NLI958.c549Check
      (hpre610_of_preC C549NLI958.piLit C549NLI958.preC fun _ => rfl)
      C549NLI958.piSJet rfl (fun _ _ => rfl) ⟨(74178453261197 : Int), 999999999999⟩ ⟨(37089226630599 : Int), 499999999999⟩ ⟨(58285262243721 : Int), 999999999999⟩ ⟨(87222210827449 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI958.leaf_pos x hmem

/-- Leaf `959` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI959.ctxC.D := hx
  have hsrc : (pnodes ⟨(34987538285377 : Int), 499999999999⟩ ⟨(13995015314151 : Int), 199999999999⟩ ⟨(11199099002557 : Int), 199999999999⟩ ⟨(81593671448459 : Int), 999999999999⟩).map PNode6.src = C549NLI959.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI959.c549Cert C549NLI959.ctxC
      C549NLI959.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI959.c549Cert C549NLI959.ctxC
      C549NLI959.sStepC C549NLI959.preC C549NLI959.hstepC
      C549NLI959.c549Check
      (hpre610_of_preC C549NLI959.piLit C549NLI959.preC fun _ => rfl)
      C549NLI959.piSJet rfl (fun _ _ => rfl) ⟨(34987538285377 : Int), 499999999999⟩ ⟨(13995015314151 : Int), 199999999999⟩ ⟨(11199099002557 : Int), 199999999999⟩ ⟨(81593671448459 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI959.leaf_pos x hmem

/-- Leaf `960` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI960.ctxC.D := hx
  have hsrc : (pnodes ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩).map PNode6.src = C549NLI960.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI960.c549Cert C549NLI960.ctxC
      C549NLI960.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI960.c549Cert C549NLI960.ctxC
      C549NLI960.sStepC C549NLI960.preC C549NLI960.hstepC
      C549NLI960.c549Check
      (hpre610_of_preC C549NLI960.piLit C549NLI960.preC fun _ => rfl)
      C549NLI960.piSJet rfl (fun _ _ => rfl) ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI960.leaf_pos x hmem

/-- Leaf `961` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI961.ctxC.D := hx
  have hsrc : (pnodes ⟨(72237786136807 : Int), 999999999999⟩ ⟨(9029723267101 : Int), 124999999999⟩ ⟨(7589700458641 : Int), 124999999999⟩ ⟨(5134886841717 : Int), 62499999999⟩).map PNode6.src = C549NLI961.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI961.c549Cert C549NLI961.ctxC
      C549NLI961.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI961.c549Cert C549NLI961.ctxC
      C549NLI961.sStepC C549NLI961.preC C549NLI961.hstepC
      C549NLI961.c549Check
      (hpre610_of_preC C549NLI961.piLit C549NLI961.preC fun _ => rfl)
      C549NLI961.piSJet rfl (fun _ _ => rfl) ⟨(72237786136807 : Int), 999999999999⟩ ⟨(9029723267101 : Int), 124999999999⟩ ⟨(7589700458641 : Int), 124999999999⟩ ⟨(5134886841717 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI961.leaf_pos x hmem

/-- Leaf `962` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI962.ctxC.D := hx
  have hsrc : (pnodes ⟨(72924524189557 : Int), 999999999999⟩ ⟨(36462262094779 : Int), 499999999999⟩ ⟨(58902132358149 : Int), 999999999999⟩ ⟨(10581906181817 : Int), 124999999999⟩).map PNode6.src = C549NLI962.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI962.c549Cert C549NLI962.ctxC
      C549NLI962.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI962.c549Cert C549NLI962.ctxC
      C549NLI962.sStepC C549NLI962.preC C549NLI962.hstepC
      C549NLI962.c549Check
      (hpre610_of_preC C549NLI962.piLit C549NLI962.preC fun _ => rfl)
      C549NLI962.piSJet rfl (fun _ _ => rfl) ⟨(72924524189557 : Int), 999999999999⟩ ⟨(36462262094779 : Int), 499999999999⟩ ⟨(58902132358149 : Int), 999999999999⟩ ⟨(10581906181817 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI962.leaf_pos x hmem

/-- Leaf `963` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI963.ctxC.D := hx
  have hsrc : (pnodes ⟨(9246169779893 : Int), 124999999999⟩ ⟨(14793871647829 : Int), 199999999999⟩ ⟨(14897494971803 : Int), 249999999999⟩ ⟨(42988272277633 : Int), 499999999999⟩).map PNode6.src = C549NLI963.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI963.c549Cert C549NLI963.ctxC
      C549NLI963.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI963.c549Cert C549NLI963.ctxC
      C549NLI963.sStepC C549NLI963.preC C549NLI963.hstepC
      C549NLI963.c549Check
      (hpre610_of_preC C549NLI963.piLit C549NLI963.preC fun _ => rfl)
      C549NLI963.piSJet rfl (fun _ _ => rfl) ⟨(9246169779893 : Int), 124999999999⟩ ⟨(14793871647829 : Int), 199999999999⟩ ⟨(14897494971803 : Int), 249999999999⟩ ⟨(42988272277633 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI963.leaf_pos x hmem

/-- Leaf `964` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI964.ctxC.D := hx
  have hsrc : (pnodes ⟨(17947534107537 : Int), 249999999999⟩ ⟨(71790136430149 : Int), 999999999999⟩ ⟨(11546149904157 : Int), 199999999999⟩ ⟨(5219707223997 : Int), 62499999999⟩).map PNode6.src = C549NLI964.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI964.c549Cert C549NLI964.ctxC
      C549NLI964.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI964.c549Cert C549NLI964.ctxC
      C549NLI964.sStepC C549NLI964.preC C549NLI964.hstepC
      C549NLI964.c549Check
      (hpre610_of_preC C549NLI964.piLit C549NLI964.preC fun _ => rfl)
      C549NLI964.piSJet rfl (fun _ _ => rfl) ⟨(17947534107537 : Int), 249999999999⟩ ⟨(71790136430149 : Int), 999999999999⟩ ⟨(11546149904157 : Int), 199999999999⟩ ⟨(5219707223997 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI964.leaf_pos x hmem

/-- Leaf `965` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI965.ctxC.D := hx
  have hsrc : (pnodes ⟨(35604833986111 : Int), 499999999999⟩ ⟨(71209667972223 : Int), 999999999999⟩ ⟨(59635749916579 : Int), 999999999999⟩ ⟨(81149312734709 : Int), 999999999999⟩).map PNode6.src = C549NLI965.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI965.c549Cert C549NLI965.ctxC
      C549NLI965.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI965.c549Cert C549NLI965.ctxC
      C549NLI965.sStepC C549NLI965.preC C549NLI965.hstepC
      C549NLI965.c549Check
      (hpre610_of_preC C549NLI965.piLit C549NLI965.preC fun _ => rfl)
      C549NLI965.piSJet rfl (fun _ _ => rfl) ⟨(35604833986111 : Int), 499999999999⟩ ⟨(71209667972223 : Int), 999999999999⟩ ⟨(59635749916579 : Int), 999999999999⟩ ⟨(81149312734709 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI965.leaf_pos x hmem

/-- Leaf `966` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI966.ctxC.D := hx
  have hsrc : (pnodes ⟨(9283260627359 : Int), 124999999999⟩ ⟨(74266085018873 : Int), 999999999999⟩ ⟨(62669761491069 : Int), 999999999999⟩ ⟨(21070423231857 : Int), 249999999999⟩).map PNode6.src = C549NLI966.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI966.c549Cert C549NLI966.ctxC
      C549NLI966.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI966.c549Cert C549NLI966.ctxC
      C549NLI966.sStepC C549NLI966.preC C549NLI966.hstepC
      C549NLI966.c549Check
      (hpre610_of_preC C549NLI966.piLit C549NLI966.preC fun _ => rfl)
      C549NLI966.piSJet rfl (fun _ _ => rfl) ⟨(9283260627359 : Int), 124999999999⟩ ⟨(74266085018873 : Int), 999999999999⟩ ⟨(62669761491069 : Int), 999999999999⟩ ⟨(21070423231857 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI966.leaf_pos x hmem

/-- Leaf `967` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI967.ctxC.D := hx
  have hsrc : (pnodes ⟨(37410907084581 : Int), 499999999999⟩ ⟨(74821814169163 : Int), 999999999999⟩ ⟨(60736337521139 : Int), 999999999999⟩ ⟨(43323507059239 : Int), 499999999999⟩).map PNode6.src = C549NLI967.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI967.c549Cert C549NLI967.ctxC
      C549NLI967.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI967.c549Cert C549NLI967.ctxC
      C549NLI967.sStepC C549NLI967.preC C549NLI967.hstepC
      C549NLI967.c549Check
      (hpre610_of_preC C549NLI967.piLit C549NLI967.preC fun _ => rfl)
      C549NLI967.piSJet rfl (fun _ _ => rfl) ⟨(37410907084581 : Int), 499999999999⟩ ⟨(74821814169163 : Int), 999999999999⟩ ⟨(60736337521139 : Int), 999999999999⟩ ⟨(43323507059239 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI967.leaf_pos x hmem

/-- Leaf `968` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI968.ctxC.D := hx
  have hsrc : (pnodes ⟨(118900342163 : Int), 1562499999⟩ ⟨(76096218984321 : Int), 999999999999⟩ ⟨(15416549459847 : Int), 249999999999⟩ ⟨(88196083424677 : Int), 999999999999⟩).map PNode6.src = C549NLI968.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI968.c549Cert C549NLI968.ctxC
      C549NLI968.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI968.c549Cert C549NLI968.ctxC
      C549NLI968.sStepC C549NLI968.preC C549NLI968.hstepC
      C549NLI968.c549Check
      (hpre610_of_preC C549NLI968.piLit C549NLI968.preC fun _ => rfl)
      C549NLI968.piSJet rfl (fun _ _ => rfl) ⟨(118900342163 : Int), 1562499999⟩ ⟨(76096218984321 : Int), 999999999999⟩ ⟨(15416549459847 : Int), 249999999999⟩ ⟨(88196083424677 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI968.leaf_pos x hmem

/-- Leaf `969` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI969.ctxC.D := hx
  have hsrc : (pnodes ⟨(32759557392151 : Int), 499999999999⟩ ⟨(65519114784303 : Int), 999999999999⟩ ⟨(3302840838607 : Int), 62499999999⟩ ⟨(76110885274799 : Int), 999999999999⟩).map PNode6.src = C549NLI969.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI969.c549Cert C549NLI969.ctxC
      C549NLI969.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI969.c549Cert C549NLI969.ctxC
      C549NLI969.sStepC C549NLI969.preC C549NLI969.hstepC
      C549NLI969.c549Check
      (hpre610_of_preC C549NLI969.piLit C549NLI969.preC fun _ => rfl)
      C549NLI969.piSJet rfl (fun _ _ => rfl) ⟨(32759557392151 : Int), 499999999999⟩ ⟨(65519114784303 : Int), 999999999999⟩ ⟨(3302840838607 : Int), 62499999999⟩ ⟨(76110885274799 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI969.leaf_pos x hmem

/-- Leaf `970` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI970.ctxC.D := hx
  have hsrc : (pnodes ⟨(66041376934347 : Int), 999999999999⟩ ⟨(16510344233587 : Int), 249999999999⟩ ⟨(54922190051481 : Int), 999999999999⟩ ⟨(15108249368763 : Int), 199999999999⟩).map PNode6.src = C549NLI970.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI970.c549Cert C549NLI970.ctxC
      C549NLI970.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI970.c549Cert C549NLI970.ctxC
      C549NLI970.sStepC C549NLI970.preC C549NLI970.hstepC
      C549NLI970.c549Check
      (hpre610_of_preC C549NLI970.piLit C549NLI970.preC fun _ => rfl)
      C549NLI970.piSJet rfl (fun _ _ => rfl) ⟨(66041376934347 : Int), 999999999999⟩ ⟨(16510344233587 : Int), 249999999999⟩ ⟨(54922190051481 : Int), 999999999999⟩ ⟨(15108249368763 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI970.leaf_pos x hmem

/-- Leaf `971` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI971.ctxC.D := hx
  have hsrc : (pnodes ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩).map PNode6.src = C549NLI971.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI971.c549Cert C549NLI971.ctxC
      C549NLI971.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI971.c549Cert C549NLI971.ctxC
      C549NLI971.sStepC C549NLI971.preC C549NLI971.hstepC
      C549NLI971.c549Check
      (hpre610_of_preC C549NLI971.piLit C549NLI971.preC fun _ => rfl)
      C549NLI971.piSJet rfl (fun _ _ => rfl) ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI971.leaf_pos x hmem

/-- Leaf `972` (= `leafB 119`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf119 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 119).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI972.ctxC.D := hx
  have hsrc : (pnodes ⟨(69111703401821 : Int), 999999999999⟩ ⟨(34555851700911 : Int), 499999999999⟩ ⟨(1087063889439 : Int), 19999999999⟩ ⟨(81231676979471 : Int), 999999999999⟩).map PNode6.src = C549NLI972.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI972.c549Cert C549NLI972.ctxC
      C549NLI972.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI972.c549Cert C549NLI972.ctxC
      C549NLI972.sStepC C549NLI972.preC C549NLI972.hstepC
      C549NLI972.c549Check
      (hpre610_of_preC C549NLI972.piLit C549NLI972.preC fun _ => rfl)
      C549NLI972.piSJet rfl (fun _ _ => rfl) ⟨(69111703401821 : Int), 999999999999⟩ ⟨(34555851700911 : Int), 499999999999⟩ ⟨(1087063889439 : Int), 19999999999⟩ ⟨(81231676979471 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI972.leaf_pos x hmem

/-- Leaf `973` (= `leafB 120`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf120 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 120).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI973.ctxC.D := hx
  have hsrc : (pnodes ⟨(66041376934347 : Int), 999999999999⟩ ⟨(16510344233587 : Int), 249999999999⟩ ⟨(54922190051481 : Int), 999999999999⟩ ⟨(15108249368763 : Int), 199999999999⟩).map PNode6.src = C549NLI973.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI973.c549Cert C549NLI973.ctxC
      C549NLI973.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI973.c549Cert C549NLI973.ctxC
      C549NLI973.sStepC C549NLI973.preC C549NLI973.hstepC
      C549NLI973.c549Check
      (hpre610_of_preC C549NLI973.piLit C549NLI973.preC fun _ => rfl)
      C549NLI973.piSJet rfl (fun _ _ => rfl) ⟨(66041376934347 : Int), 999999999999⟩ ⟨(16510344233587 : Int), 249999999999⟩ ⟨(54922190051481 : Int), 999999999999⟩ ⟨(15108249368763 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI973.leaf_pos x hmem

/-- Leaf `974` (= `leafB 121`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf121 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 121).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI974.ctxC.D := hx
  have hsrc : (pnodes ⟨(67038722090361 : Int), 999999999999⟩ ⟨(33519361045181 : Int), 499999999999⟩ ⟨(55762878144931 : Int), 999999999999⟩ ⟨(19168466846639 : Int), 249999999999⟩).map PNode6.src = C549NLI974.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI974.c549Cert C549NLI974.ctxC
      C549NLI974.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI974.c549Cert C549NLI974.ctxC
      C549NLI974.sStepC C549NLI974.preC C549NLI974.hstepC
      C549NLI974.c549Check
      (hpre610_of_preC C549NLI974.piLit C549NLI974.preC fun _ => rfl)
      C549NLI974.piSJet rfl (fun _ _ => rfl) ⟨(67038722090361 : Int), 999999999999⟩ ⟨(33519361045181 : Int), 499999999999⟩ ⟨(55762878144931 : Int), 999999999999⟩ ⟨(19168466846639 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI974.leaf_pos x hmem

/-- Leaf `975` (= `leafB 122`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf122 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 122).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI975.ctxC.D := hx
  have hsrc : (pnodes ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩).map PNode6.src = C549NLI975.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI975.c549Cert C549NLI975.ctxC
      C549NLI975.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI975.c549Cert C549NLI975.ctxC
      C549NLI975.sStepC C549NLI975.preC C549NLI975.hstepC
      C549NLI975.c549Check
      (hpre610_of_preC C549NLI975.piLit C549NLI975.preC fun _ => rfl)
      C549NLI975.piSJet rfl (fun _ _ => rfl) ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI975.leaf_pos x hmem

/-- Leaf `976` (= `leafB 123`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf123 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 123).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI976.ctxC.D := hx
  have hsrc : (pnodes ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩).map PNode6.src = C549NLI976.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI976.c549Cert C549NLI976.ctxC
      C549NLI976.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI976.c549Cert C549NLI976.ctxC
      C549NLI976.sStepC C549NLI976.preC C549NLI976.hstepC
      C549NLI976.c549Check
      (hpre610_of_preC C549NLI976.piLit C549NLI976.preC fun _ => rfl)
      C549NLI976.piSJet rfl (fun _ _ => rfl) ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI976.leaf_pos x hmem

/-- Leaf `977` (= `leafB 124`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf124 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 124).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI977.ctxC.D := hx
  have hsrc : (pnodes ⟨(69577644874651 : Int), 999999999999⟩ ⟨(17394411218663 : Int), 249999999999⟩ ⟨(1134882511461 : Int), 19999999999⟩ ⟨(80387819634297 : Int), 999999999999⟩).map PNode6.src = C549NLI977.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI977.c549Cert C549NLI977.ctxC
      C549NLI977.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI977.c549Cert C549NLI977.ctxC
      C549NLI977.sStepC C549NLI977.preC C549NLI977.hstepC
      C549NLI977.c549Check
      (hpre610_of_preC C549NLI977.piLit C549NLI977.preC fun _ => rfl)
      C549NLI977.piSJet rfl (fun _ _ => rfl) ⟨(69577644874651 : Int), 999999999999⟩ ⟨(17394411218663 : Int), 249999999999⟩ ⟨(1134882511461 : Int), 19999999999⟩ ⟨(80387819634297 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI977.leaf_pos x hmem

/-- Leaf `978` (= `leafB 125`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf125 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 125).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI978.ctxC.D := hx
  have hsrc : (pnodes ⟨(71268837889039 : Int), 999999999999⟩ ⟨(890860473613 : Int), 12499999999⟩ ⟨(58194072503843 : Int), 999999999999⟩ ⟨(41145912414011 : Int), 499999999999⟩).map PNode6.src = C549NLI978.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI978.c549Cert C549NLI978.ctxC
      C549NLI978.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI978.c549Cert C549NLI978.ctxC
      C549NLI978.sStepC C549NLI978.preC C549NLI978.hstepC
      C549NLI978.c549Check
      (hpre610_of_preC C549NLI978.piLit C549NLI978.preC fun _ => rfl)
      C549NLI978.piSJet rfl (fun _ _ => rfl) ⟨(71268837889039 : Int), 999999999999⟩ ⟨(890860473613 : Int), 12499999999⟩ ⟨(58194072503843 : Int), 999999999999⟩ ⟨(41145912414011 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI978.leaf_pos x hmem

/-- Leaf `979` (= `leafB 126`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf126 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 126).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI979.ctxC.D := hx
  have hsrc : (pnodes ⟨(66041376934347 : Int), 999999999999⟩ ⟨(16510344233587 : Int), 249999999999⟩ ⟨(54922190051481 : Int), 999999999999⟩ ⟨(15108249368763 : Int), 199999999999⟩).map PNode6.src = C549NLI979.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI979.c549Cert C549NLI979.ctxC
      C549NLI979.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI979.c549Cert C549NLI979.ctxC
      C549NLI979.sStepC C549NLI979.preC C549NLI979.hstepC
      C549NLI979.c549Check
      (hpre610_of_preC C549NLI979.piLit C549NLI979.preC fun _ => rfl)
      C549NLI979.piSJet rfl (fun _ _ => rfl) ⟨(66041376934347 : Int), 999999999999⟩ ⟨(16510344233587 : Int), 249999999999⟩ ⟨(54922190051481 : Int), 999999999999⟩ ⟨(15108249368763 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI979.leaf_pos x hmem

/-- Leaf `980` (= `leafB 127`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf127 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 127).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI980.ctxC.D := hx
  have hsrc : (pnodes ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩).map PNode6.src = C549NLI980.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI980.c549Cert C549NLI980.ctxC
      C549NLI980.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI980.c549Cert C549NLI980.ctxC
      C549NLI980.sStepC C549NLI980.preC C549NLI980.hstepC
      C549NLI980.c549Check
      (hpre610_of_preC C549NLI980.piLit C549NLI980.preC fun _ => rfl)
      C549NLI980.piSJet rfl (fun _ _ => rfl) ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI980.leaf_pos x hmem

/-- Leaf `981` (= `leafB 128`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf128 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 128).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI981.ctxC.D := hx
  have hsrc : (pnodes ⟨(67038722090361 : Int), 999999999999⟩ ⟨(33519361045181 : Int), 499999999999⟩ ⟨(55762878144931 : Int), 999999999999⟩ ⟨(19168466846639 : Int), 249999999999⟩).map PNode6.src = C549NLI981.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI981.c549Cert C549NLI981.ctxC
      C549NLI981.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI981.c549Cert C549NLI981.ctxC
      C549NLI981.sStepC C549NLI981.preC C549NLI981.hstepC
      C549NLI981.c549Check
      (hpre610_of_preC C549NLI981.piLit C549NLI981.preC fun _ => rfl)
      C549NLI981.piSJet rfl (fun _ _ => rfl) ⟨(67038722090361 : Int), 999999999999⟩ ⟨(33519361045181 : Int), 499999999999⟩ ⟨(55762878144931 : Int), 999999999999⟩ ⟨(19168466846639 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI981.leaf_pos x hmem

/-- Leaf `982` (= `leafB 129`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf129 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 129).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI982.ctxC.D := hx
  have hsrc : (pnodes ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩).map PNode6.src = C549NLI982.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI982.c549Cert C549NLI982.ctxC
      C549NLI982.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI982.c549Cert C549NLI982.ctxC
      C549NLI982.sStepC C549NLI982.preC C549NLI982.hstepC
      C549NLI982.c549Check
      (hpre610_of_preC C549NLI982.piLit C549NLI982.preC fun _ => rfl)
      C549NLI982.piSJet rfl (fun _ _ => rfl) ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI982.leaf_pos x hmem

/-- Leaf `983` (= `leafB 130`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf130 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 130).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI983.ctxC.D := hx
  have hsrc : (pnodes ⟨(6977527821379 : Int), 99999999999⟩ ⟨(69775278213791 : Int), 999999999999⟩ ⟨(2271480565877 : Int), 39999999999⟩ ⟨(40349764323663 : Int), 499999999999⟩).map PNode6.src = C549NLI983.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI983.c549Cert C549NLI983.ctxC
      C549NLI983.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI983.c549Cert C549NLI983.ctxC
      C549NLI983.sStepC C549NLI983.preC C549NLI983.hstepC
      C549NLI983.c549Check
      (hpre610_of_preC C549NLI983.piLit C549NLI983.preC fun _ => rfl)
      C549NLI983.piSJet rfl (fun _ _ => rfl) ⟨(6977527821379 : Int), 99999999999⟩ ⟨(69775278213791 : Int), 999999999999⟩ ⟨(2271480565877 : Int), 39999999999⟩ ⟨(40349764323663 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI983.leaf_pos x hmem

/-- Leaf `984` (= `leafB 131`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf131 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 131).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI984.ctxC.D := hx
  have hsrc : (pnodes ⟨(444144375531 : Int), 6249999999⟩ ⟨(71063100084961 : Int), 999999999999⟩ ⟨(3612232385479 : Int), 62499999999⟩ ⟨(2569271416981 : Int), 31249999999⟩).map PNode6.src = C549NLI984.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI984.c549Cert C549NLI984.ctxC
      C549NLI984.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI984.c549Cert C549NLI984.ctxC
      C549NLI984.sStepC C549NLI984.preC C549NLI984.hstepC
      C549NLI984.c549Check
      (hpre610_of_preC C549NLI984.piLit C549NLI984.preC fun _ => rfl)
      C549NLI984.piSJet rfl (fun _ _ => rfl) ⟨(444144375531 : Int), 6249999999⟩ ⟨(71063100084961 : Int), 999999999999⟩ ⟨(3612232385479 : Int), 62499999999⟩ ⟨(2569271416981 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI984.leaf_pos x hmem

/-- Leaf `985` (= `leafB 132`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf132 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 132).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI985.ctxC.D := hx
  have hsrc : (pnodes ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩).map PNode6.src = C549NLI985.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI985.c549Cert C549NLI985.ctxC
      C549NLI985.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI985.c549Cert C549NLI985.ctxC
      C549NLI985.sStepC C549NLI985.preC C549NLI985.hstepC
      C549NLI985.c549Check
      (hpre610_of_preC C549NLI985.piLit C549NLI985.preC fun _ => rfl)
      C549NLI985.piSJet rfl (fun _ _ => rfl) ⟨(67487025842803 : Int), 999999999999⟩ ⟨(16871756460701 : Int), 249999999999⟩ ⟨(14061958721867 : Int), 249999999999⟩ ⟨(77104982878453 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI985.leaf_pos x hmem

/-- Leaf `986` (= `leafB 133`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf133 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 133).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI986.ctxC.D := hx
  have hsrc : (pnodes ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩).map PNode6.src = C549NLI986.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI986.c549Cert C549NLI986.ctxC
      C549NLI986.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI986.c549Cert C549NLI986.ctxC
      C549NLI986.sStepC C549NLI986.preC C549NLI986.hstepC
      C549NLI986.c549Check
      (hpre610_of_preC C549NLI986.piLit C549NLI986.preC fun _ => rfl)
      C549NLI986.piSJet rfl (fun _ _ => rfl) ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI986.leaf_pos x hmem

/-- Leaf `987` (= `leafB 134`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf134 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 134).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI987.ctxC.D := hx
  have hsrc : (pnodes ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩).map PNode6.src = C549NLI987.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI987.c549Cert C549NLI987.ctxC
      C549NLI987.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI987.c549Cert C549NLI987.ctxC
      C549NLI987.sStepC C549NLI987.preC C549NLI987.hstepC
      C549NLI987.c549Check
      (hpre610_of_preC C549NLI987.piLit C549NLI987.preC fun _ => rfl)
      C549NLI987.piSJet rfl (fun _ _ => rfl) ⟨(68775802999501 : Int), 999999999999⟩ ⟨(34387901499751 : Int), 499999999999⟩ ⟨(57401744486511 : Int), 999999999999⟩ ⟨(39259590823001 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI987.leaf_pos x hmem

/-- Leaf `988` (= `leafB 135`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf135 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 135).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI988.ctxC.D := hx
  have hsrc : (pnodes ⟨(35185556987423 : Int), 499999999999⟩ ⟨(70371113974847 : Int), 999999999999⟩ ⟨(58884951032117 : Int), 999999999999⟩ ⟨(40114679065359 : Int), 499999999999⟩).map PNode6.src = C549NLI988.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI988.c549Cert C549NLI988.ctxC
      C549NLI988.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI988.c549Cert C549NLI988.ctxC
      C549NLI988.sStepC C549NLI988.preC C549NLI988.hstepC
      C549NLI988.c549Check
      (hpre610_of_preC C549NLI988.piLit C549NLI988.preC fun _ => rfl)
      C549NLI988.piSJet rfl (fun _ _ => rfl) ⟨(35185556987423 : Int), 499999999999⟩ ⟨(70371113974847 : Int), 999999999999⟩ ⟨(58884951032117 : Int), 999999999999⟩ ⟨(40114679065359 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI988.leaf_pos x hmem

/-- Leaf `989` (= `leafB 136`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf136 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 136).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI989.ctxC.D := hx
  have hsrc : (pnodes ⟨(35628306784051 : Int), 499999999999⟩ ⟨(71256613568103 : Int), 999999999999⟩ ⟨(14541031430193 : Int), 249999999999⟩ ⟨(41145912414011 : Int), 499999999999⟩).map PNode6.src = C549NLI989.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI989.c549Cert C549NLI989.ctxC
      C549NLI989.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI989.c549Cert C549NLI989.ctxC
      C549NLI989.sStepC C549NLI989.preC C549NLI989.hstepC
      C549NLI989.c549Check
      (hpre610_of_preC C549NLI989.piLit C549NLI989.preC fun _ => rfl)
      C549NLI989.piSJet rfl (fun _ _ => rfl) ⟨(35628306784051 : Int), 499999999999⟩ ⟨(71256613568103 : Int), 999999999999⟩ ⟨(14541031430193 : Int), 249999999999⟩ ⟨(41145912414011 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI989.leaf_pos x hmem

/-- Leaf `990` (= `leafB 137`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf137 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 137).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI990.ctxC.D := hx
  have hsrc : (pnodes ⟨(72825185388863 : Int), 999999999999⟩ ⟨(1137893521701 : Int), 15624999999⟩ ⟨(11893690558153 : Int), 199999999999⟩ ⟨(84086374499781 : Int), 999999999999⟩).map PNode6.src = C549NLI990.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI990.c549Cert C549NLI990.ctxC
      C549NLI990.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI990.c549Cert C549NLI990.ctxC
      C549NLI990.sStepC C549NLI990.preC C549NLI990.hstepC
      C549NLI990.c549Check
      (hpre610_of_preC C549NLI990.piLit C549NLI990.preC fun _ => rfl)
      C549NLI990.piSJet rfl (fun _ _ => rfl) ⟨(72825185388863 : Int), 999999999999⟩ ⟨(1137893521701 : Int), 15624999999⟩ ⟨(11893690558153 : Int), 199999999999⟩ ⟨(84086374499781 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI990.leaf_pos x hmem

/-- Leaf `991` (= `leafB 138`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf138 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 138).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI991.ctxC.D := hx
  have hsrc : (pnodes ⟨(72861827194709 : Int), 999999999999⟩ ⟨(7286182719471 : Int), 99999999999⟩ ⟨(934053768213 : Int), 15624999999⟩ ⟨(41964598586869 : Int), 499999999999⟩).map PNode6.src = C549NLI991.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI991.c549Cert C549NLI991.ctxC
      C549NLI991.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI991.c549Cert C549NLI991.ctxC
      C549NLI991.sStepC C549NLI991.preC C549NLI991.hstepC
      C549NLI991.c549Check
      (hpre610_of_preC C549NLI991.piLit C549NLI991.preC fun _ => rfl)
      C549NLI991.piSJet rfl (fun _ _ => rfl) ⟨(72861827194709 : Int), 999999999999⟩ ⟨(7286182719471 : Int), 99999999999⟩ ⟨(934053768213 : Int), 15624999999⟩ ⟨(41964598586869 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI991.leaf_pos x hmem

/-- Leaf `992` (= `leafB 139`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf139 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 139).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI992.ctxC.D := hx
  have hsrc : (pnodes ⟨(74396562500429 : Int), 999999999999⟩ ⟨(7439656250043 : Int), 99999999999⟩ ⟨(61039501987217 : Int), 999999999999⟩ ⟨(17139283790069 : Int), 199999999999⟩).map PNode6.src = C549NLI992.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI992.c549Cert C549NLI992.ctxC
      C549NLI992.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI992.c549Cert C549NLI992.ctxC
      C549NLI992.sStepC C549NLI992.preC C549NLI992.hstepC
      C549NLI992.c549Check
      (hpre610_of_preC C549NLI992.piLit C549NLI992.preC fun _ => rfl)
      C549NLI992.piSJet rfl (fun _ _ => rfl) ⟨(74396562500429 : Int), 999999999999⟩ ⟨(7439656250043 : Int), 99999999999⟩ ⟨(61039501987217 : Int), 999999999999⟩ ⟨(17139283790069 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI992.leaf_pos x hmem

/-- Leaf `993` (= `leafB 140`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf140 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 140).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI993.ctxC.D := hx
  have hsrc : (pnodes ⟨(15363479444057 : Int), 199999999999⟩ ⟨(38408698610143 : Int), 499999999999⟩ ⟨(12306407677039 : Int), 199999999999⟩ ⟨(44765034579349 : Int), 499999999999⟩).map PNode6.src = C549NLI993.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI993.c549Cert C549NLI993.ctxC
      C549NLI993.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI993.c549Cert C549NLI993.ctxC
      C549NLI993.sStepC C549NLI993.preC C549NLI993.hstepC
      C549NLI993.c549Check
      (hpre610_of_preC C549NLI993.piLit C549NLI993.preC fun _ => rfl)
      C549NLI993.piSJet rfl (fun _ _ => rfl) ⟨(15363479444057 : Int), 199999999999⟩ ⟨(38408698610143 : Int), 499999999999⟩ ⟨(12306407677039 : Int), 199999999999⟩ ⟨(44765034579349 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI993.leaf_pos x hmem

/-- Leaf `994` (= `leafB 141`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf141 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 141).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI994.ctxC.D := hx
  have hsrc : (pnodes ⟨(74185839713737 : Int), 999999999999⟩ ⟨(37092919856869 : Int), 499999999999⟩ ⟨(60991785532313 : Int), 999999999999⟩ ⟨(42682196890639 : Int), 499999999999⟩).map PNode6.src = C549NLI994.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI994.c549Cert C549NLI994.ctxC
      C549NLI994.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI994.c549Cert C549NLI994.ctxC
      C549NLI994.sStepC C549NLI994.preC C549NLI994.hstepC
      C549NLI994.c549Check
      (hpre610_of_preC C549NLI994.piLit C549NLI994.preC fun _ => rfl)
      C549NLI994.piSJet rfl (fun _ _ => rfl) ⟨(74185839713737 : Int), 999999999999⟩ ⟨(37092919856869 : Int), 499999999999⟩ ⟨(60991785532313 : Int), 999999999999⟩ ⟨(42682196890639 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI994.leaf_pos x hmem

/-- Leaf `995` (= `leafB 142`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf142 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 142).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI995.ctxC.D := hx
  have hsrc : (pnodes ⟨(37988004065317 : Int), 499999999999⟩ ⟨(15195201626127 : Int), 199999999999⟩ ⟨(31258090371593 : Int), 499999999999⟩ ⟨(10923337093279 : Int), 124999999999⟩).map PNode6.src = C549NLI995.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI995.c549Cert C549NLI995.ctxC
      C549NLI995.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI995.c549Cert C549NLI995.ctxC
      C549NLI995.sStepC C549NLI995.preC C549NLI995.hstepC
      C549NLI995.c549Check
      (hpre610_of_preC C549NLI995.piLit C549NLI995.preC fun _ => rfl)
      C549NLI995.piSJet rfl (fun _ _ => rfl) ⟨(37988004065317 : Int), 499999999999⟩ ⟨(15195201626127 : Int), 199999999999⟩ ⟨(31258090371593 : Int), 499999999999⟩ ⟨(10923337093279 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI995.leaf_pos x hmem

/-- Leaf `996` (= `leafB 143`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf143 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 143).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI996.ctxC.D := hx
  have hsrc : (pnodes ⟨(3137362247479 : Int), 39999999999⟩ ⟨(2451064255843 : Int), 31249999999⟩ ⟨(31450441741617 : Int), 499999999999⟩ ⟨(45681728286351 : Int), 499999999999⟩).map PNode6.src = C549NLI996.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI996.c549Cert C549NLI996.ctxC
      C549NLI996.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI996.c549Cert C549NLI996.ctxC
      C549NLI996.sStepC C549NLI996.preC C549NLI996.hstepC
      C549NLI996.c549Check
      (hpre610_of_preC C549NLI996.piLit C549NLI996.preC fun _ => rfl)
      C549NLI996.piSJet rfl (fun _ _ => rfl) ⟨(3137362247479 : Int), 39999999999⟩ ⟨(2451064255843 : Int), 31249999999⟩ ⟨(31450441741617 : Int), 499999999999⟩ ⟨(45681728286351 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI996.leaf_pos x hmem

/-- Leaf `997` (= `leafB 144`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf144 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 144).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI997.ctxC.D := hx
  have hsrc : (pnodes ⟨(37191624753031 : Int), 499999999999⟩ ⟨(74383249506063 : Int), 999999999999⟩ ⟨(61041455018587 : Int), 999999999999⟩ ⟨(21417977821471 : Int), 249999999999⟩).map PNode6.src = C549NLI997.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI997.c549Cert C549NLI997.ctxC
      C549NLI997.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI997.c549Cert C549NLI997.ctxC
      C549NLI997.sStepC C549NLI997.preC C549NLI997.hstepC
      C549NLI997.c549Check
      (hpre610_of_preC C549NLI997.piLit C549NLI997.preC fun _ => rfl)
      C549NLI997.piSJet rfl (fun _ _ => rfl) ⟨(37191624753031 : Int), 499999999999⟩ ⟨(74383249506063 : Int), 999999999999⟩ ⟨(61041455018587 : Int), 999999999999⟩ ⟨(21417977821471 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI997.leaf_pos x hmem

/-- Leaf `998` (= `leafB 145`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf145 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 145).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI998.ctxC.D := hx
  have hsrc : (pnodes ⟨(15153935612399 : Int), 199999999999⟩ ⟨(18942419515499 : Int), 249999999999⟩ ⟨(31062216241451 : Int), 499999999999⟩ ⟨(3492309978433 : Int), 39999999999⟩).map PNode6.src = C549NLI998.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI998.c549Cert C549NLI998.ctxC
      C549NLI998.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI998.c549Cert C549NLI998.ctxC
      C549NLI998.sStepC C549NLI998.preC C549NLI998.hstepC
      C549NLI998.c549Check
      (hpre610_of_preC C549NLI998.piLit C549NLI998.preC fun _ => rfl)
      C549NLI998.piSJet rfl (fun _ _ => rfl) ⟨(15153935612399 : Int), 199999999999⟩ ⟨(18942419515499 : Int), 249999999999⟩ ⟨(31062216241451 : Int), 499999999999⟩ ⟨(3492309978433 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI998.leaf_pos x hmem

/-- Leaf `999` (= `leafB 146`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf146 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 146).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI999.ctxC.D := hx
  have hsrc : (pnodes ⟨(3137362247479 : Int), 39999999999⟩ ⟨(2451064255843 : Int), 31249999999⟩ ⟨(31450441741617 : Int), 499999999999⟩ ⟨(45681728286351 : Int), 499999999999⟩).map PNode6.src = C549NLI999.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI999.c549Cert C549NLI999.ctxC
      C549NLI999.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI999.c549Cert C549NLI999.ctxC
      C549NLI999.sStepC C549NLI999.preC C549NLI999.hstepC
      C549NLI999.c549Check
      (hpre610_of_preC C549NLI999.piLit C549NLI999.preC fun _ => rfl)
      C549NLI999.piSJet rfl (fun _ _ => rfl) ⟨(3137362247479 : Int), 39999999999⟩ ⟨(2451064255843 : Int), 31249999999⟩ ⟨(31450441741617 : Int), 499999999999⟩ ⟨(45681728286351 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI999.leaf_pos x hmem

/-- Leaf `1000` (= `leafB 147`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf147 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 147).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1000.ctxC.D := hx
  have hsrc : (pnodes ⟨(1187328782503 : Int), 15624999999⟩ ⟨(75989042080193 : Int), 999999999999⟩ ⟨(62547855793087 : Int), 999999999999⟩ ⟨(10923337093279 : Int), 124999999999⟩).map PNode6.src = C549NLI1000.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1000.c549Cert C549NLI1000.ctxC
      C549NLI1000.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1000.c549Cert C549NLI1000.ctxC
      C549NLI1000.sStepC C549NLI1000.preC C549NLI1000.hstepC
      C549NLI1000.c549Check
      (hpre610_of_preC C549NLI1000.piLit C549NLI1000.preC fun _ => rfl)
      C549NLI1000.piSJet rfl (fun _ _ => rfl) ⟨(1187328782503 : Int), 15624999999⟩ ⟨(75989042080193 : Int), 999999999999⟩ ⟨(62547855793087 : Int), 999999999999⟩ ⟨(10923337093279 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1000.leaf_pos x hmem

/-- Leaf `1001` (= `leafB 148`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf148 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 148).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1001.ctxC.D := hx
  have hsrc : (pnodes ⟨(77648467982993 : Int), 999999999999⟩ ⟨(38824233991497 : Int), 499999999999⟩ ⟨(3994810531153 : Int), 62499999999⟩ ⟨(4464636126881 : Int), 49999999999⟩).map PNode6.src = C549NLI1001.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1001.c549Cert C549NLI1001.ctxC
      C549NLI1001.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1001.c549Cert C549NLI1001.ctxC
      C549NLI1001.sStepC C549NLI1001.preC C549NLI1001.hstepC
      C549NLI1001.c549Check
      (hpre610_of_preC C549NLI1001.piLit C549NLI1001.preC fun _ => rfl)
      C549NLI1001.piSJet rfl (fun _ _ => rfl) ⟨(77648467982993 : Int), 999999999999⟩ ⟨(38824233991497 : Int), 499999999999⟩ ⟨(3994810531153 : Int), 62499999999⟩ ⟨(4464636126881 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1001.leaf_pos x hmem

/-- Leaf `1002` (= `leafB 149`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf149 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB 149).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1002.ctxC.D := hx
  have hsrc : (pnodes ⟨(10037183118199 : Int), 124999999999⟩ ⟨(80297464945593 : Int), 999999999999⟩ ⟨(64518585273469 : Int), 999999999999⟩ ⟨(46724506170979 : Int), 499999999999⟩).map PNode6.src = C549NLI1002.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1002.c549Cert C549NLI1002.ctxC
      C549NLI1002.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1002.c549Cert C549NLI1002.ctxC
      C549NLI1002.sStepC C549NLI1002.preC C549NLI1002.hstepC
      C549NLI1002.c549Check
      (hpre610_of_preC C549NLI1002.piLit C549NLI1002.preC fun _ => rfl)
      C549NLI1002.piSJet rfl (fun _ _ => rfl) ⟨(10037183118199 : Int), 124999999999⟩ ⟨(80297464945593 : Int), 999999999999⟩ ⟨(64518585273469 : Int), 999999999999⟩ ⟨(46724506170979 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1002.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 150-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 150) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0110.leafB j).mem x) :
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
  | ⟨106, _⟩, hx => exact lf106 x hx
  | ⟨107, _⟩, hx => exact lf107 x hx
  | ⟨108, _⟩, hx => exact lf108 x hx
  | ⟨109, _⟩, hx => exact lf109 x hx
  | ⟨110, _⟩, hx => exact lf110 x hx
  | ⟨111, _⟩, hx => exact lf111 x hx
  | ⟨112, _⟩, hx => exact lf112 x hx
  | ⟨113, _⟩, hx => exact lf113 x hx
  | ⟨114, _⟩, hx => exact lf114 x hx
  | ⟨115, _⟩, hx => exact lf115 x hx
  | ⟨116, _⟩, hx => exact lf116 x hx
  | ⟨117, _⟩, hx => exact lf117 x hx
  | ⟨118, _⟩, hx => exact lf118 x hx
  | ⟨119, _⟩, hx => exact lf119 x hx
  | ⟨120, _⟩, hx => exact lf120 x hx
  | ⟨121, _⟩, hx => exact lf121 x hx
  | ⟨122, _⟩, hx => exact lf122 x hx
  | ⟨123, _⟩, hx => exact lf123 x hx
  | ⟨124, _⟩, hx => exact lf124 x hx
  | ⟨125, _⟩, hx => exact lf125 x hx
  | ⟨126, _⟩, hx => exact lf126 x hx
  | ⟨127, _⟩, hx => exact lf127 x hx
  | ⟨128, _⟩, hx => exact lf128 x hx
  | ⟨129, _⟩, hx => exact lf129 x hx
  | ⟨130, _⟩, hx => exact lf130 x hx
  | ⟨131, _⟩, hx => exact lf131 x hx
  | ⟨132, _⟩, hx => exact lf132 x hx
  | ⟨133, _⟩, hx => exact lf133 x hx
  | ⟨134, _⟩, hx => exact lf134 x hx
  | ⟨135, _⟩, hx => exact lf135 x hx
  | ⟨136, _⟩, hx => exact lf136 x hx
  | ⟨137, _⟩, hx => exact lf137 x hx
  | ⟨138, _⟩, hx => exact lf138 x hx
  | ⟨139, _⟩, hx => exact lf139 x hx
  | ⟨140, _⟩, hx => exact lf140 x hx
  | ⟨141, _⟩, hx => exact lf141 x hx
  | ⟨142, _⟩, hx => exact lf142 x hx
  | ⟨143, _⟩, hx => exact lf143 x hx
  | ⟨144, _⟩, hx => exact lf144 x hx
  | ⟨145, _⟩, hx => exact lf145 x hx
  | ⟨146, _⟩, hx => exact lf146 x hx
  | ⟨147, _⟩, hx => exact lf147 x hx
  | ⟨148, _⟩, hx => exact lf148 x hx
  | ⟨149, _⟩, hx => exact lf149 x hx
  | ⟨j + 150, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0110
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
