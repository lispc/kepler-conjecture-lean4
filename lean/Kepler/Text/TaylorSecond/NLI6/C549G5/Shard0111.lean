/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0111 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 96 G4 fleet leaves (`C549NLI1003`..
`C549NLI1098`, in `CoverTree1983.Shard0111.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0111
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1003
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1004
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1005
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1006
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1007
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1008
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1009
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1010
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1011
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1012
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1013
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1014
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1015
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1016
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1017
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1018
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1019
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1020
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1021
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1022
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1023
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1024
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1025
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1026
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1027
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1028
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1029
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1030
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1031
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1032
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1033
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1034
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1035
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1036
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1037
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1038
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1039
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1040
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1041
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1042
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1043
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1044
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1045
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1046
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1047
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1048
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1049
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1050
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1051
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1052
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1053
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1054
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1055
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1056
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1057
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1058
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1059
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1060
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1061
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1062
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1063
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1064
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1065
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1066
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1067
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1068
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1069
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1070
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1071
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1072
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1073
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1074
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1075
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1076
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1077
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1078
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1079
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1080
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1081
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1082
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1083
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1084
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1085
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1086
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1087
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1088
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1089
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1090
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1091
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1092
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1093
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1094
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1095
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1096
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1097
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1098

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0111

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1003` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1003.ctxC.D := hx
  have hsrc : (pnodes ⟨(1964191308429 : Int), 31249999999⟩ ⟨(62854121869729 : Int), 999999999999⟩ ⟨(9984992034989 : Int), 199999999999⟩ ⟨(4596525362111 : Int), 62499999999⟩).map PNode6.src = C549NLI1003.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1003.c549Cert C549NLI1003.ctxC
      C549NLI1003.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1003.c549Cert C549NLI1003.ctxC
      C549NLI1003.sStepC C549NLI1003.preC C549NLI1003.hstepC
      C549NLI1003.c549Check
      (hpre610_of_preC C549NLI1003.piLit C549NLI1003.preC fun _ => rfl)
      C549NLI1003.piSJet rfl (fun _ _ => rfl) ⟨(1964191308429 : Int), 31249999999⟩ ⟨(62854121869729 : Int), 999999999999⟩ ⟨(9984992034989 : Int), 199999999999⟩ ⟨(4596525362111 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1003.leaf_pos x hmem

/-- Leaf `1004` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1004.ctxC.D := hx
  have hsrc : (pnodes ⟨(32543357197851 : Int), 499999999999⟩ ⟨(65086714395703 : Int), 999999999999⟩ ⟨(26001927508679 : Int), 499999999999⟩ ⟨(7594840251769 : Int), 99999999999⟩).map PNode6.src = C549NLI1004.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1004.c549Cert C549NLI1004.ctxC
      C549NLI1004.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1004.c549Cert C549NLI1004.ctxC
      C549NLI1004.sStepC C549NLI1004.preC C549NLI1004.hstepC
      C549NLI1004.c549Check
      (hpre610_of_preC C549NLI1004.piLit C549NLI1004.preC fun _ => rfl)
      C549NLI1004.piSJet rfl (fun _ _ => rfl) ⟨(32543357197851 : Int), 499999999999⟩ ⟨(65086714395703 : Int), 999999999999⟩ ⟨(26001927508679 : Int), 499999999999⟩ ⟨(7594840251769 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1004.leaf_pos x hmem

/-- Leaf `1005` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1005.ctxC.D := hx
  have hsrc : (pnodes ⟨(4008546351887 : Int), 62499999999⟩ ⟨(64136741630193 : Int), 999999999999⟩ ⟨(6376252725291 : Int), 124999999999⟩ ⟨(75000139530551 : Int), 999999999999⟩).map PNode6.src = C549NLI1005.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1005.c549Cert C549NLI1005.ctxC
      C549NLI1005.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1005.c549Cert C549NLI1005.ctxC
      C549NLI1005.sStepC C549NLI1005.preC C549NLI1005.hstepC
      C549NLI1005.c549Check
      (hpre610_of_preC C549NLI1005.piLit C549NLI1005.preC fun _ => rfl)
      C549NLI1005.piSJet rfl (fun _ _ => rfl) ⟨(4008546351887 : Int), 62499999999⟩ ⟨(64136741630193 : Int), 999999999999⟩ ⟨(6376252725291 : Int), 124999999999⟩ ⟨(75000139530551 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1005.leaf_pos x hmem

/-- Leaf `1006` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1006.ctxC.D := hx
  have hsrc : (pnodes ⟨(66557126385711 : Int), 999999999999⟩ ⟨(4159820399107 : Int), 62499999999⟩ ⟨(1065954950989 : Int), 19999999999⟩ ⟨(7758255120581 : Int), 99999999999⟩).map PNode6.src = C549NLI1006.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1006.c549Cert C549NLI1006.ctxC
      C549NLI1006.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1006.c549Cert C549NLI1006.ctxC
      C549NLI1006.sStepC C549NLI1006.preC C549NLI1006.hstepC
      C549NLI1006.c549Check
      (hpre610_of_preC C549NLI1006.piLit C549NLI1006.preC fun _ => rfl)
      C549NLI1006.piSJet rfl (fun _ _ => rfl) ⟨(66557126385711 : Int), 999999999999⟩ ⟨(4159820399107 : Int), 62499999999⟩ ⟨(1065954950989 : Int), 19999999999⟩ ⟨(7758255120581 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1006.leaf_pos x hmem

/-- Leaf `1007` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1007.ctxC.D := hx
  have hsrc : (pnodes ⟨(63989782213499 : Int), 999999999999⟩ ⟨(127979564427 : Int), 1999999999⟩ ⟨(25437553953997 : Int), 499999999999⟩ ⟨(74840549509021 : Int), 999999999999⟩).map PNode6.src = C549NLI1007.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1007.c549Cert C549NLI1007.ctxC
      C549NLI1007.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1007.c549Cert C549NLI1007.ctxC
      C549NLI1007.sStepC C549NLI1007.preC C549NLI1007.hstepC
      C549NLI1007.c549Check
      (hpre610_of_preC C549NLI1007.piLit C549NLI1007.preC fun _ => rfl)
      C549NLI1007.piSJet rfl (fun _ _ => rfl) ⟨(63989782213499 : Int), 999999999999⟩ ⟨(127979564427 : Int), 1999999999⟩ ⟨(25437553953997 : Int), 499999999999⟩ ⟨(74840549509021 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1007.leaf_pos x hmem

/-- Leaf `1008` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1008.ctxC.D := hx
  have hsrc : (pnodes ⟨(8305218829181 : Int), 124999999999⟩ ⟨(66441750633449 : Int), 999999999999⟩ ⟨(26600698900319 : Int), 499999999999⟩ ⟨(77450782607621 : Int), 999999999999⟩).map PNode6.src = C549NLI1008.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1008.c549Cert C549NLI1008.ctxC
      C549NLI1008.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1008.c549Cert C549NLI1008.ctxC
      C549NLI1008.sStepC C549NLI1008.preC C549NLI1008.hstepC
      C549NLI1008.c549Check
      (hpre610_of_preC C549NLI1008.piLit C549NLI1008.preC fun _ => rfl)
      C549NLI1008.piSJet rfl (fun _ _ => rfl) ⟨(8305218829181 : Int), 124999999999⟩ ⟨(66441750633449 : Int), 999999999999⟩ ⟨(26600698900319 : Int), 499999999999⟩ ⟨(77450782607621 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1008.leaf_pos x hmem

/-- Leaf `1009` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1009.ctxC.D := hx
  have hsrc : (pnodes ⟨(255488138613 : Int), 3906249999⟩ ⟨(65404963484929 : Int), 999999999999⟩ ⟨(6511005252637 : Int), 124999999999⟩ ⟨(7643594949589 : Int), 99999999999⟩).map PNode6.src = C549NLI1009.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1009.c549Cert C549NLI1009.ctxC
      C549NLI1009.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1009.c549Cert C549NLI1009.ctxC
      C549NLI1009.sStepC C549NLI1009.preC C549NLI1009.hstepC
      C549NLI1009.c549Check
      (hpre610_of_preC C549NLI1009.piLit C549NLI1009.preC fun _ => rfl)
      C549NLI1009.piSJet rfl (fun _ _ => rfl) ⟨(255488138613 : Int), 3906249999⟩ ⟨(65404963484929 : Int), 999999999999⟩ ⟨(6511005252637 : Int), 124999999999⟩ ⟨(7643594949589 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1009.leaf_pos x hmem

/-- Leaf `1010` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1010.ctxC.D := hx
  have hsrc : (pnodes ⟨(8503963174367 : Int), 124999999999⟩ ⟨(68031705394937 : Int), 999999999999⟩ ⟨(54635475567077 : Int), 999999999999⟩ ⟨(15838675054999 : Int), 199999999999⟩).map PNode6.src = C549NLI1010.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1010.c549Cert C549NLI1010.ctxC
      C549NLI1010.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1010.c549Cert C549NLI1010.ctxC
      C549NLI1010.sStepC C549NLI1010.preC C549NLI1010.hstepC
      C549NLI1010.c549Check
      (hpre610_of_preC C549NLI1010.piLit C549NLI1010.preC fun _ => rfl)
      C549NLI1010.piSJet rfl (fun _ _ => rfl) ⟨(8503963174367 : Int), 124999999999⟩ ⟨(68031705394937 : Int), 999999999999⟩ ⟨(54635475567077 : Int), 999999999999⟩ ⟨(15838675054999 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1010.leaf_pos x hmem

/-- Leaf `1011` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1011.ctxC.D := hx
  have hsrc : (pnodes ⟨(4008546351887 : Int), 62499999999⟩ ⟨(64136741630193 : Int), 999999999999⟩ ⟨(12741388786081 : Int), 249999999999⟩ ⟨(37515181735889 : Int), 499999999999⟩).map PNode6.src = C549NLI1011.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1011.c549Cert C549NLI1011.ctxC
      C549NLI1011.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1011.c549Cert C549NLI1011.ctxC
      C549NLI1011.sStepC C549NLI1011.preC C549NLI1011.hstepC
      C549NLI1011.c549Check
      (hpre610_of_preC C549NLI1011.piLit C549NLI1011.preC fun _ => rfl)
      C549NLI1011.piSJet rfl (fun _ _ => rfl) ⟨(4008546351887 : Int), 62499999999⟩ ⟨(64136741630193 : Int), 999999999999⟩ ⟨(12741388786081 : Int), 249999999999⟩ ⟨(37515181735889 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1011.leaf_pos x hmem

/-- Leaf `1012` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1012.ctxC.D := hx
  have hsrc : (pnodes ⟨(33143379999519 : Int), 499999999999⟩ ⟨(66286759999039 : Int), 999999999999⟩ ⟨(52890515434641 : Int), 999999999999⟩ ⟨(3095923120337 : Int), 39999999999⟩).map PNode6.src = C549NLI1012.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1012.c549Cert C549NLI1012.ctxC
      C549NLI1012.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1012.c549Cert C549NLI1012.ctxC
      C549NLI1012.sStepC C549NLI1012.preC C549NLI1012.hstepC
      C549NLI1012.c549Check
      (hpre610_of_preC C549NLI1012.piLit C549NLI1012.preC fun _ => rfl)
      C549NLI1012.piSJet rfl (fun _ _ => rfl) ⟨(33143379999519 : Int), 499999999999⟩ ⟨(66286759999039 : Int), 999999999999⟩ ⟨(52890515434641 : Int), 999999999999⟩ ⟨(3095923120337 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1012.leaf_pos x hmem

/-- Leaf `1013` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1013.ctxC.D := hx
  have hsrc : (pnodes ⟨(819193236019 : Int), 12499999999⟩ ⟨(65535458881521 : Int), 999999999999⟩ ⟨(10431709039809 : Int), 199999999999⟩ ⟨(76611219180627 : Int), 999999999999⟩).map PNode6.src = C549NLI1013.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1013.c549Cert C549NLI1013.ctxC
      C549NLI1013.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1013.c549Cert C549NLI1013.ctxC
      C549NLI1013.sStepC C549NLI1013.preC C549NLI1013.hstepC
      C549NLI1013.c549Check
      (hpre610_of_preC C549NLI1013.piLit C549NLI1013.preC fun _ => rfl)
      C549NLI1013.piSJet rfl (fun _ _ => rfl) ⟨(819193236019 : Int), 12499999999⟩ ⟨(65535458881521 : Int), 999999999999⟩ ⟨(10431709039809 : Int), 199999999999⟩ ⟨(76611219180627 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1013.leaf_pos x hmem

/-- Leaf `1014` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1014.ctxC.D := hx
  have hsrc : (pnodes ⟨(67893177416707 : Int), 999999999999⟩ ⟨(16973294354177 : Int), 249999999999⟩ ⟨(54335879131649 : Int), 999999999999⟩ ⟨(15832345774981 : Int), 199999999999⟩).map PNode6.src = C549NLI1014.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1014.c549Cert C549NLI1014.ctxC
      C549NLI1014.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1014.c549Cert C549NLI1014.ctxC
      C549NLI1014.sStepC C549NLI1014.preC C549NLI1014.hstepC
      C549NLI1014.c549Check
      (hpre610_of_preC C549NLI1014.piLit C549NLI1014.preC fun _ => rfl)
      C549NLI1014.piSJet rfl (fun _ _ => rfl) ⟨(67893177416707 : Int), 999999999999⟩ ⟨(16973294354177 : Int), 249999999999⟩ ⟨(54335879131649 : Int), 999999999999⟩ ⟨(15832345774981 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1014.leaf_pos x hmem

/-- Leaf `1015` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1015.ctxC.D := hx
  have hsrc : (pnodes ⟨(255488138613 : Int), 3906249999⟩ ⟨(65404963484929 : Int), 999999999999⟩ ⟨(52062377004093 : Int), 999999999999⟩ ⟨(38226716435019 : Int), 499999999999⟩).map PNode6.src = C549NLI1015.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1015.c549Cert C549NLI1015.ctxC
      C549NLI1015.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1015.c549Cert C549NLI1015.ctxC
      C549NLI1015.sStepC C549NLI1015.preC C549NLI1015.hstepC
      C549NLI1015.c549Check
      (hpre610_of_preC C549NLI1015.piLit C549NLI1015.preC fun _ => rfl)
      C549NLI1015.piSJet rfl (fun _ _ => rfl) ⟨(255488138613 : Int), 3906249999⟩ ⟨(65404963484929 : Int), 999999999999⟩ ⟨(52062377004093 : Int), 999999999999⟩ ⟨(38226716435019 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1015.leaf_pos x hmem

/-- Leaf `1016` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1016.ctxC.D := hx
  have hsrc : (pnodes ⟨(67792927146647 : Int), 999999999999⟩ ⟨(8474115893331 : Int), 124999999999⟩ ⟨(5427677948013 : Int), 99999999999⟩ ⟨(9878791322423 : Int), 124999999999⟩).map PNode6.src = C549NLI1016.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1016.c549Cert C549NLI1016.ctxC
      C549NLI1016.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1016.c549Cert C549NLI1016.ctxC
      C549NLI1016.sStepC C549NLI1016.preC C549NLI1016.hstepC
      C549NLI1016.c549Check
      (hpre610_of_preC C549NLI1016.piLit C549NLI1016.preC fun _ => rfl)
      C549NLI1016.piSJet rfl (fun _ _ => rfl) ⟨(67792927146647 : Int), 999999999999⟩ ⟨(8474115893331 : Int), 124999999999⟩ ⟨(5427677948013 : Int), 99999999999⟩ ⟨(9878791322423 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1016.leaf_pos x hmem

/-- Leaf `1017` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1017.ctxC.D := hx
  have hsrc : (pnodes ⟨(33451216227619 : Int), 499999999999⟩ ⟨(66902432455239 : Int), 999999999999⟩ ⟨(53372919209713 : Int), 999999999999⟩ ⟨(9765374442297 : Int), 124999999999⟩).map PNode6.src = C549NLI1017.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1017.c549Cert C549NLI1017.ctxC
      C549NLI1017.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1017.c549Cert C549NLI1017.ctxC
      C549NLI1017.sStepC C549NLI1017.preC C549NLI1017.hstepC
      C549NLI1017.c549Check
      (hpre610_of_preC C549NLI1017.piLit C549NLI1017.preC fun _ => rfl)
      C549NLI1017.piSJet rfl (fun _ _ => rfl) ⟨(33451216227619 : Int), 499999999999⟩ ⟨(66902432455239 : Int), 999999999999⟩ ⟨(53372919209713 : Int), 999999999999⟩ ⟨(9765374442297 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1017.leaf_pos x hmem

/-- Leaf `1018` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1018.ctxC.D := hx
  have hsrc : (pnodes ⟨(69485116649299 : Int), 999999999999⟩ ⟨(694851166493 : Int), 9999999999⟩ ⟨(27915193236637 : Int), 499999999999⟩ ⟨(40433064494849 : Int), 499999999999⟩).map PNode6.src = C549NLI1018.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1018.c549Cert C549NLI1018.ctxC
      C549NLI1018.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1018.c549Cert C549NLI1018.ctxC
      C549NLI1018.sStepC C549NLI1018.preC C549NLI1018.hstepC
      C549NLI1018.c549Check
      (hpre610_of_preC C549NLI1018.piLit C549NLI1018.preC fun _ => rfl)
      C549NLI1018.piSJet rfl (fun _ _ => rfl) ⟨(69485116649299 : Int), 999999999999⟩ ⟨(694851166493 : Int), 9999999999⟩ ⟨(27915193236637 : Int), 499999999999⟩ ⟨(40433064494849 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1018.leaf_pos x hmem

/-- Leaf `1019` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1019.ctxC.D := hx
  have hsrc : (pnodes ⟨(13879494111513 : Int), 199999999999⟩ ⟨(34698735278783 : Int), 499999999999⟩ ⟨(55958317058631 : Int), 999999999999⟩ ⟨(80626823027713 : Int), 999999999999⟩).map PNode6.src = C549NLI1019.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1019.c549Cert C549NLI1019.ctxC
      C549NLI1019.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1019.c549Cert C549NLI1019.ctxC
      C549NLI1019.sStepC C549NLI1019.preC C549NLI1019.hstepC
      C549NLI1019.c549Check
      (hpre610_of_preC C549NLI1019.piLit C549NLI1019.preC fun _ => rfl)
      C549NLI1019.piSJet rfl (fun _ _ => rfl) ⟨(13879494111513 : Int), 199999999999⟩ ⟨(34698735278783 : Int), 499999999999⟩ ⟨(55958317058631 : Int), 999999999999⟩ ⟨(80626823027713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1019.leaf_pos x hmem

/-- Leaf `1020` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1020.ctxC.D := hx
  have hsrc : (pnodes ⟨(35977799661581 : Int), 499999999999⟩ ⟨(71955599323163 : Int), 999999999999⟩ ⟨(14592477755063 : Int), 249999999999⟩ ⟨(83355683881777 : Int), 999999999999⟩).map PNode6.src = C549NLI1020.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1020.c549Cert C549NLI1020.ctxC
      C549NLI1020.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1020.c549Cert C549NLI1020.ctxC
      C549NLI1020.sStepC C549NLI1020.preC C549NLI1020.hstepC
      C549NLI1020.c549Check
      (hpre610_of_preC C549NLI1020.piLit C549NLI1020.preC fun _ => rfl)
      C549NLI1020.piSJet rfl (fun _ _ => rfl) ⟨(35977799661581 : Int), 499999999999⟩ ⟨(71955599323163 : Int), 999999999999⟩ ⟨(14592477755063 : Int), 249999999999⟩ ⟨(83355683881777 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1020.leaf_pos x hmem

/-- Leaf `1021` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1021.ctxC.D := hx
  have hsrc : (pnodes ⟨(2827079853761 : Int), 39999999999⟩ ⟨(35338498172013 : Int), 499999999999⟩ ⟨(56945068459877 : Int), 999999999999⟩ ⟨(8214459691621 : Int), 99999999999⟩).map PNode6.src = C549NLI1021.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1021.c549Cert C549NLI1021.ctxC
      C549NLI1021.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1021.c549Cert C549NLI1021.ctxC
      C549NLI1021.sStepC C549NLI1021.preC C549NLI1021.hstepC
      C549NLI1021.c549Check
      (hpre610_of_preC C549NLI1021.piLit C549NLI1021.preC fun _ => rfl)
      C549NLI1021.piSJet rfl (fun _ _ => rfl) ⟨(2827079853761 : Int), 39999999999⟩ ⟨(35338498172013 : Int), 499999999999⟩ ⟨(56945068459877 : Int), 999999999999⟩ ⟨(8214459691621 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1021.leaf_pos x hmem

/-- Leaf `1022` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1022.ctxC.D := hx
  have hsrc : (pnodes ⟨(73455347691559 : Int), 999999999999⟩ ⟨(1836383692289 : Int), 24999999999⟩ ⟨(59644146724173 : Int), 999999999999⟩ ⟨(5315790146803 : Int), 62499999999⟩).map PNode6.src = C549NLI1022.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1022.c549Cert C549NLI1022.ctxC
      C549NLI1022.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1022.c549Cert C549NLI1022.ctxC
      C549NLI1022.sStepC C549NLI1022.preC C549NLI1022.hstepC
      C549NLI1022.c549Check
      (hpre610_of_preC C549NLI1022.piLit C549NLI1022.preC fun _ => rfl)
      C549NLI1022.piSJet rfl (fun _ _ => rfl) ⟨(73455347691559 : Int), 999999999999⟩ ⟨(1836383692289 : Int), 24999999999⟩ ⟨(59644146724173 : Int), 999999999999⟩ ⟨(5315790146803 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1022.leaf_pos x hmem

/-- Leaf `1023` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1023.ctxC.D := hx
  have hsrc : (pnodes ⟨(35421126079167 : Int), 499999999999⟩ ⟨(14168450431667 : Int), 199999999999⟩ ⟨(1788599177781 : Int), 31249999999⟩ ⟨(82227636926529 : Int), 999999999999⟩).map PNode6.src = C549NLI1023.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1023.c549Cert C549NLI1023.ctxC
      C549NLI1023.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1023.c549Cert C549NLI1023.ctxC
      C549NLI1023.sStepC C549NLI1023.preC C549NLI1023.hstepC
      C549NLI1023.c549Check
      (hpre610_of_preC C549NLI1023.piLit C549NLI1023.preC fun _ => rfl)
      C549NLI1023.piSJet rfl (fun _ _ => rfl) ⟨(35421126079167 : Int), 499999999999⟩ ⟨(14168450431667 : Int), 199999999999⟩ ⟨(1788599177781 : Int), 31249999999⟩ ⟨(82227636926529 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1023.leaf_pos x hmem

/-- Leaf `1024` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1024.ctxC.D := hx
  have hsrc : (pnodes ⟨(73587455272903 : Int), 999999999999⟩ ⟨(9198431909113 : Int), 124999999999⟩ ⟨(29936289112613 : Int), 499999999999⟩ ⟨(85120511768593 : Int), 999999999999⟩).map PNode6.src = C549NLI1024.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1024.c549Cert C549NLI1024.ctxC
      C549NLI1024.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1024.c549Cert C549NLI1024.ctxC
      C549NLI1024.sStepC C549NLI1024.preC C549NLI1024.hstepC
      C549NLI1024.c549Check
      (hpre610_of_preC C549NLI1024.piLit C549NLI1024.preC fun _ => rfl)
      C549NLI1024.piSJet rfl (fun _ _ => rfl) ⟨(73587455272903 : Int), 999999999999⟩ ⟨(9198431909113 : Int), 124999999999⟩ ⟨(29936289112613 : Int), 499999999999⟩ ⟨(85120511768593 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1024.leaf_pos x hmem

/-- Leaf `1025` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1025.ctxC.D := hx
  have hsrc : (pnodes ⟨(3614145920063 : Int), 49999999999⟩ ⟨(72282918401261 : Int), 999999999999⟩ ⟨(2921686492707 : Int), 49999999999⟩ ⟨(41937870119201 : Int), 499999999999⟩).map PNode6.src = C549NLI1025.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1025.c549Cert C549NLI1025.ctxC
      C549NLI1025.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1025.c549Cert C549NLI1025.ctxC
      C549NLI1025.sStepC C549NLI1025.preC C549NLI1025.hstepC
      C549NLI1025.c549Check
      (hpre610_of_preC C549NLI1025.piLit C549NLI1025.preC fun _ => rfl)
      C549NLI1025.piSJet rfl (fun _ _ => rfl) ⟨(3614145920063 : Int), 49999999999⟩ ⟨(72282918401261 : Int), 999999999999⟩ ⟨(2921686492707 : Int), 49999999999⟩ ⟨(41937870119201 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1025.leaf_pos x hmem

/-- Leaf `1026` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1026.ctxC.D := hx
  have hsrc : (pnodes ⟨(75234035604817 : Int), 999999999999⟩ ⟨(37617017802409 : Int), 499999999999⟩ ⟨(61328315479201 : Int), 999999999999⟩ ⟨(86943418078987 : Int), 999999999999⟩).map PNode6.src = C549NLI1026.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1026.c549Cert C549NLI1026.ctxC
      C549NLI1026.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1026.c549Cert C549NLI1026.ctxC
      C549NLI1026.sStepC C549NLI1026.preC C549NLI1026.hstepC
      C549NLI1026.c549Check
      (hpre610_of_preC C549NLI1026.piLit C549NLI1026.preC fun _ => rfl)
      C549NLI1026.piSJet rfl (fun _ _ => rfl) ⟨(75234035604817 : Int), 999999999999⟩ ⟨(37617017802409 : Int), 499999999999⟩ ⟨(61328315479201 : Int), 999999999999⟩ ⟨(86943418078987 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1026.leaf_pos x hmem

/-- Leaf `1027` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1027.ctxC.D := hx
  have hsrc : (pnodes ⟨(35482634679233 : Int), 499999999999⟩ ⟨(70965269358467 : Int), 999999999999⟩ ⟨(57310785865849 : Int), 999999999999⟩ ⟨(20596742360259 : Int), 249999999999⟩).map PNode6.src = C549NLI1027.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1027.c549Cert C549NLI1027.ctxC
      C549NLI1027.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1027.c549Cert C549NLI1027.ctxC
      C549NLI1027.sStepC C549NLI1027.preC C549NLI1027.hstepC
      C549NLI1027.c549Check
      (hpre610_of_preC C549NLI1027.piLit C549NLI1027.preC fun _ => rfl)
      C549NLI1027.piSJet rfl (fun _ _ => rfl) ⟨(35482634679233 : Int), 499999999999⟩ ⟨(70965269358467 : Int), 999999999999⟩ ⟨(57310785865849 : Int), 999999999999⟩ ⟨(20596742360259 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1027.leaf_pos x hmem

/-- Leaf `1028` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1028.ctxC.D := hx
  have hsrc : (pnodes ⟨(73455347691559 : Int), 999999999999⟩ ⟨(1836383692289 : Int), 24999999999⟩ ⟨(59594312849949 : Int), 999999999999⟩ ⟨(850875671583 : Int), 9999999999⟩).map PNode6.src = C549NLI1028.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1028.c549Cert C549NLI1028.ctxC
      C549NLI1028.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1028.c549Cert C549NLI1028.ctxC
      C549NLI1028.sStepC C549NLI1028.preC C549NLI1028.hstepC
      C549NLI1028.c549Check
      (hpre610_of_preC C549NLI1028.piLit C549NLI1028.preC fun _ => rfl)
      C549NLI1028.piSJet rfl (fun _ _ => rfl) ⟨(73455347691559 : Int), 999999999999⟩ ⟨(1836383692289 : Int), 24999999999⟩ ⟨(59594312849949 : Int), 999999999999⟩ ⟨(850875671583 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1028.leaf_pos x hmem

/-- Leaf `1029` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1029.ctxC.D := hx
  have hsrc : (pnodes ⟨(36194904171923 : Int), 499999999999⟩ ⟨(72389808343847 : Int), 999999999999⟩ ⟨(58477810611873 : Int), 999999999999⟩ ⟨(42014623555851 : Int), 499999999999⟩).map PNode6.src = C549NLI1029.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1029.c549Cert C549NLI1029.ctxC
      C549NLI1029.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1029.c549Cert C549NLI1029.ctxC
      C549NLI1029.sStepC C549NLI1029.preC C549NLI1029.hstepC
      C549NLI1029.c549Check
      (hpre610_of_preC C549NLI1029.piLit C549NLI1029.preC fun _ => rfl)
      C549NLI1029.piSJet rfl (fun _ _ => rfl) ⟨(36194904171923 : Int), 499999999999⟩ ⟨(72389808343847 : Int), 999999999999⟩ ⟨(58477810611873 : Int), 999999999999⟩ ⟨(42014623555851 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1029.leaf_pos x hmem

/-- Leaf `1030` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1030.ctxC.D := hx
  have hsrc : (pnodes ⟨(75118009485957 : Int), 999999999999⟩ ⟨(37559004742979 : Int), 499999999999⟩ ⟨(61069974972397 : Int), 999999999999⟩ ⟨(86924615933207 : Int), 999999999999⟩).map PNode6.src = C549NLI1030.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1030.c549Cert C549NLI1030.ctxC
      C549NLI1030.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1030.c549Cert C549NLI1030.ctxC
      C549NLI1030.sStepC C549NLI1030.preC C549NLI1030.hstepC
      C549NLI1030.c549Check
      (hpre610_of_preC C549NLI1030.piLit C549NLI1030.preC fun _ => rfl)
      C549NLI1030.piSJet rfl (fun _ _ => rfl) ⟨(75118009485957 : Int), 999999999999⟩ ⟨(37559004742979 : Int), 499999999999⟩ ⟨(61069974972397 : Int), 999999999999⟩ ⟨(86924615933207 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1030.leaf_pos x hmem

/-- Leaf `1031` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1031.ctxC.D := hx
  have hsrc : (pnodes ⟨(72537511164303 : Int), 999999999999⟩ ⟨(4533594447769 : Int), 62499999999⟩ ⟨(3671595118273 : Int), 62499999999⟩ ⟨(84097233660901 : Int), 999999999999⟩).map PNode6.src = C549NLI1031.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1031.c549Cert C549NLI1031.ctxC
      C549NLI1031.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1031.c549Cert C549NLI1031.ctxC
      C549NLI1031.sStepC C549NLI1031.preC C549NLI1031.hstepC
      C549NLI1031.c549Check
      (hpre610_of_preC C549NLI1031.piLit C549NLI1031.preC fun _ => rfl)
      C549NLI1031.piSJet rfl (fun _ _ => rfl) ⟨(72537511164303 : Int), 999999999999⟩ ⟨(4533594447769 : Int), 62499999999⟩ ⟨(3671595118273 : Int), 62499999999⟩ ⟨(84097233660901 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1031.leaf_pos x hmem

/-- Leaf `1032` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1032.ctxC.D := hx
  have hsrc : (pnodes ⟨(75234035604817 : Int), 999999999999⟩ ⟨(37617017802409 : Int), 499999999999⟩ ⟨(1915202261819 : Int), 31249999999⟩ ⟨(43486459186191 : Int), 499999999999⟩).map PNode6.src = C549NLI1032.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1032.c549Cert C549NLI1032.ctxC
      C549NLI1032.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1032.c549Cert C549NLI1032.ctxC
      C549NLI1032.sStepC C549NLI1032.preC C549NLI1032.hstepC
      C549NLI1032.c549Check
      (hpre610_of_preC C549NLI1032.piLit C549NLI1032.preC fun _ => rfl)
      C549NLI1032.piSJet rfl (fun _ _ => rfl) ⟨(75234035604817 : Int), 999999999999⟩ ⟨(37617017802409 : Int), 499999999999⟩ ⟨(1915202261819 : Int), 31249999999⟩ ⟨(43486459186191 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1032.leaf_pos x hmem

/-- Leaf `1033` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1033.ctxC.D := hx
  have hsrc : (pnodes ⟨(37043591627181 : Int), 499999999999⟩ ⟨(74087183254363 : Int), 999999999999⟩ ⟨(15017946893533 : Int), 249999999999⟩ ⟨(5365253438933 : Int), 62499999999⟩).map PNode6.src = C549NLI1033.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1033.c549Cert C549NLI1033.ctxC
      C549NLI1033.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1033.c549Cert C549NLI1033.ctxC
      C549NLI1033.sStepC C549NLI1033.preC C549NLI1033.hstepC
      C549NLI1033.c549Check
      (hpre610_of_preC C549NLI1033.piLit C549NLI1033.preC fun _ => rfl)
      C549NLI1033.piSJet rfl (fun _ _ => rfl) ⟨(37043591627181 : Int), 499999999999⟩ ⟨(74087183254363 : Int), 999999999999⟩ ⟨(15017946893533 : Int), 249999999999⟩ ⟨(5365253438933 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1033.leaf_pos x hmem

/-- Leaf `1034` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1034.ctxC.D := hx
  have hsrc : (pnodes ⟨(77007744141393 : Int), 999999999999⟩ ⟨(38503872070697 : Int), 499999999999⟩ ⟨(62862951496099 : Int), 999999999999⟩ ⟨(88930504579091 : Int), 999999999999⟩).map PNode6.src = C549NLI1034.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1034.c549Cert C549NLI1034.ctxC
      C549NLI1034.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1034.c549Cert C549NLI1034.ctxC
      C549NLI1034.sStepC C549NLI1034.preC C549NLI1034.hstepC
      C549NLI1034.c549Check
      (hpre610_of_preC C549NLI1034.piLit C549NLI1034.preC fun _ => rfl)
      C549NLI1034.piSJet rfl (fun _ _ => rfl) ⟨(77007744141393 : Int), 999999999999⟩ ⟨(38503872070697 : Int), 499999999999⟩ ⟨(62862951496099 : Int), 999999999999⟩ ⟨(88930504579091 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1034.leaf_pos x hmem

/-- Leaf `1035` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1035.ctxC.D := hx
  have hsrc : (pnodes ⟨(66028481025061 : Int), 999999999999⟩ ⟨(33014240512531 : Int), 499999999999⟩ ⟨(53534075994991 : Int), 999999999999⟩ ⟨(9563621927907 : Int), 124999999999⟩).map PNode6.src = C549NLI1035.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1035.c549Cert C549NLI1035.ctxC
      C549NLI1035.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1035.c549Cert C549NLI1035.ctxC
      C549NLI1035.sStepC C549NLI1035.preC C549NLI1035.hstepC
      C549NLI1035.c549Check
      (hpre610_of_preC C549NLI1035.piLit C549NLI1035.preC fun _ => rfl)
      C549NLI1035.piSJet rfl (fun _ _ => rfl) ⟨(66028481025061 : Int), 999999999999⟩ ⟨(33014240512531 : Int), 499999999999⟩ ⟨(53534075994991 : Int), 999999999999⟩ ⟨(9563621927907 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1035.leaf_pos x hmem

/-- Leaf `1036` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1036.ctxC.D := hx
  have hsrc : (pnodes ⟨(17157840767699 : Int), 249999999999⟩ ⟨(68631363070797 : Int), 999999999999⟩ ⟨(28007361298047 : Int), 499999999999⟩ ⟨(79264612825609 : Int), 999999999999⟩).map PNode6.src = C549NLI1036.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1036.c549Cert C549NLI1036.ctxC
      C549NLI1036.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1036.c549Cert C549NLI1036.ctxC
      C549NLI1036.sStepC C549NLI1036.preC C549NLI1036.hstepC
      C549NLI1036.c549Check
      (hpre610_of_preC C549NLI1036.piLit C549NLI1036.preC fun _ => rfl)
      C549NLI1036.piSJet rfl (fun _ _ => rfl) ⟨(17157840767699 : Int), 249999999999⟩ ⟨(68631363070797 : Int), 999999999999⟩ ⟨(28007361298047 : Int), 499999999999⟩ ⟨(79264612825609 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1036.leaf_pos x hmem

/-- Leaf `1037` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1037.ctxC.D := hx
  have hsrc : (pnodes ⟨(33865562275953 : Int), 499999999999⟩ ⟨(67731124551907 : Int), 999999999999⟩ ⟨(55067942569887 : Int), 999999999999⟩ ⟨(19593577020371 : Int), 249999999999⟩).map PNode6.src = C549NLI1037.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1037.c549Cert C549NLI1037.ctxC
      C549NLI1037.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1037.c549Cert C549NLI1037.ctxC
      C549NLI1037.sStepC C549NLI1037.preC C549NLI1037.hstepC
      C549NLI1037.c549Check
      (hpre610_of_preC C549NLI1037.piLit C549NLI1037.preC fun _ => rfl)
      C549NLI1037.piSJet rfl (fun _ _ => rfl) ⟨(33865562275953 : Int), 499999999999⟩ ⟨(67731124551907 : Int), 999999999999⟩ ⟨(55067942569887 : Int), 999999999999⟩ ⟨(19593577020371 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1037.leaf_pos x hmem

/-- Leaf `1038` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1038.ctxC.D := hx
  have hsrc : (pnodes ⟨(70439545051593 : Int), 999999999999⟩ ⟨(35219772525797 : Int), 499999999999⟩ ⟨(14418581055361 : Int), 249999999999⟩ ⟨(649781813953 : Int), 7999999999⟩).map PNode6.src = C549NLI1038.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1038.c549Cert C549NLI1038.ctxC
      C549NLI1038.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1038.c549Cert C549NLI1038.ctxC
      C549NLI1038.sStepC C549NLI1038.preC C549NLI1038.hstepC
      C549NLI1038.c549Check
      (hpre610_of_preC C549NLI1038.piLit C549NLI1038.preC fun _ => rfl)
      C549NLI1038.piSJet rfl (fun _ _ => rfl) ⟨(70439545051593 : Int), 999999999999⟩ ⟨(35219772525797 : Int), 499999999999⟩ ⟨(14418581055361 : Int), 249999999999⟩ ⟨(649781813953 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1038.leaf_pos x hmem

/-- Leaf `1039` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1039.ctxC.D := hx
  have hsrc : (pnodes ⟨(33451216227619 : Int), 499999999999⟩ ⟨(66902432455239 : Int), 999999999999⟩ ⟨(13562699781663 : Int), 249999999999⟩ ⟨(77515945011173 : Int), 999999999999⟩).map PNode6.src = C549NLI1039.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1039.c549Cert C549NLI1039.ctxC
      C549NLI1039.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1039.c549Cert C549NLI1039.ctxC
      C549NLI1039.sStepC C549NLI1039.preC C549NLI1039.hstepC
      C549NLI1039.c549Check
      (hpre610_of_preC C549NLI1039.piLit C549NLI1039.preC fun _ => rfl)
      C549NLI1039.piSJet rfl (fun _ _ => rfl) ⟨(33451216227619 : Int), 499999999999⟩ ⟨(66902432455239 : Int), 999999999999⟩ ⟨(13562699781663 : Int), 249999999999⟩ ⟨(77515945011173 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1039.leaf_pos x hmem

/-- Leaf `1040` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1040.ctxC.D := hx
  have hsrc : (pnodes ⟨(348840311283 : Int), 4999999999⟩ ⟨(69768062256601 : Int), 999999999999⟩ ⟨(57004440429241 : Int), 999999999999⟩ ⟨(16106717596619 : Int), 199999999999⟩).map PNode6.src = C549NLI1040.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1040.c549Cert C549NLI1040.ctxC
      C549NLI1040.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1040.c549Cert C549NLI1040.ctxC
      C549NLI1040.sStepC C549NLI1040.preC C549NLI1040.hstepC
      C549NLI1040.c549Check
      (hpre610_of_preC C549NLI1040.piLit C549NLI1040.preC fun _ => rfl)
      C549NLI1040.piSJet rfl (fun _ _ => rfl) ⟨(348840311283 : Int), 4999999999⟩ ⟨(69768062256601 : Int), 999999999999⟩ ⟨(57004440429241 : Int), 999999999999⟩ ⟨(16106717596619 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1040.leaf_pos x hmem

/-- Leaf `1041` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1041.ctxC.D := hx
  have hsrc : (pnodes ⟨(68781433048959 : Int), 999999999999⟩ ⟨(107470989139 : Int), 1562499999⟩ ⟨(13989618644029 : Int), 249999999999⟩ ⟨(39781968866721 : Int), 499999999999⟩).map PNode6.src = C549NLI1041.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1041.c549Cert C549NLI1041.ctxC
      C549NLI1041.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1041.c549Cert C549NLI1041.ctxC
      C549NLI1041.sStepC C549NLI1041.preC C549NLI1041.hstepC
      C549NLI1041.c549Check
      (hpre610_of_preC C549NLI1041.piLit C549NLI1041.preC fun _ => rfl)
      C549NLI1041.piSJet rfl (fun _ _ => rfl) ⟨(68781433048959 : Int), 999999999999⟩ ⟨(107470989139 : Int), 1562499999⟩ ⟨(13989618644029 : Int), 249999999999⟩ ⟨(39781968866721 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1041.leaf_pos x hmem

/-- Leaf `1042` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1042.ctxC.D := hx
  have hsrc : (pnodes ⟨(35868695119883 : Int), 499999999999⟩ ⟨(71737390239767 : Int), 999999999999⟩ ⟨(3676256917441 : Int), 62499999999⟩ ⟨(20665038253849 : Int), 249999999999⟩).map PNode6.src = C549NLI1042.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1042.c549Cert C549NLI1042.ctxC
      C549NLI1042.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1042.c549Cert C549NLI1042.ctxC
      C549NLI1042.sStepC C549NLI1042.preC C549NLI1042.hstepC
      C549NLI1042.c549Check
      (hpre610_of_preC C549NLI1042.piLit C549NLI1042.preC fun _ => rfl)
      C549NLI1042.piSJet rfl (fun _ _ => rfl) ⟨(35868695119883 : Int), 499999999999⟩ ⟨(71737390239767 : Int), 999999999999⟩ ⟨(3676256917441 : Int), 62499999999⟩ ⟨(20665038253849 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1042.leaf_pos x hmem

/-- Leaf `1043` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1043.ctxC.D := hx
  have hsrc : (pnodes ⟨(33865562275953 : Int), 499999999999⟩ ⟨(67731124551907 : Int), 999999999999⟩ ⟨(3440757559901 : Int), 62499999999⟩ ⟨(78385422395441 : Int), 999999999999⟩).map PNode6.src = C549NLI1043.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1043.c549Cert C549NLI1043.ctxC
      C549NLI1043.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1043.c549Cert C549NLI1043.ctxC
      C549NLI1043.sStepC C549NLI1043.preC C549NLI1043.hstepC
      C549NLI1043.c549Check
      (hpre610_of_preC C549NLI1043.piLit C549NLI1043.preC fun _ => rfl)
      C549NLI1043.piSJet rfl (fun _ _ => rfl) ⟨(33865562275953 : Int), 499999999999⟩ ⟨(67731124551907 : Int), 999999999999⟩ ⟨(3440757559901 : Int), 62499999999⟩ ⟨(78385422395441 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1043.leaf_pos x hmem

/-- Leaf `1044` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1044.ctxC.D := hx
  have hsrc : (pnodes ⟨(70283363610493 : Int), 999999999999⟩ ⟨(35141681805247 : Int), 499999999999⟩ ⟨(28718894350273 : Int), 499999999999⟩ ⟨(40559841068479 : Int), 499999999999⟩).map PNode6.src = C549NLI1044.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1044.c549Cert C549NLI1044.ctxC
      C549NLI1044.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1044.c549Cert C549NLI1044.ctxC
      C549NLI1044.sStepC C549NLI1044.preC C549NLI1044.hstepC
      C549NLI1044.c549Check
      (hpre610_of_preC C549NLI1044.piLit C549NLI1044.preC fun _ => rfl)
      C549NLI1044.piSJet rfl (fun _ _ => rfl) ⟨(70283363610493 : Int), 999999999999⟩ ⟨(35141681805247 : Int), 499999999999⟩ ⟨(28718894350273 : Int), 499999999999⟩ ⟨(40559841068479 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1044.leaf_pos x hmem

/-- Leaf `1045` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1045.ctxC.D := hx
  have hsrc : (pnodes ⟨(17381282879517 : Int), 249999999999⟩ ⟨(69525131518069 : Int), 999999999999⟩ ⟨(56680542246879 : Int), 999999999999⟩ ⟨(80341794576729 : Int), 999999999999⟩).map PNode6.src = C549NLI1045.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1045.c549Cert C549NLI1045.ctxC
      C549NLI1045.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1045.c549Cert C549NLI1045.ctxC
      C549NLI1045.sStepC C549NLI1045.preC C549NLI1045.hstepC
      C549NLI1045.c549Check
      (hpre610_of_preC C549NLI1045.piLit C549NLI1045.preC fun _ => rfl)
      C549NLI1045.piSJet rfl (fun _ _ => rfl) ⟨(17381282879517 : Int), 249999999999⟩ ⟨(69525131518069 : Int), 999999999999⟩ ⟨(56680542246879 : Int), 999999999999⟩ ⟨(80341794576729 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1045.leaf_pos x hmem

/-- Leaf `1046` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1046.ctxC.D := hx
  have hsrc : (pnodes ⟨(72202458525977 : Int), 999999999999⟩ ⟨(36101229262989 : Int), 499999999999⟩ ⟨(7404064533437 : Int), 124999999999⟩ ⟨(5198369279689 : Int), 62499999999⟩).map PNode6.src = C549NLI1046.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1046.c549Cert C549NLI1046.ctxC
      C549NLI1046.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1046.c549Cert C549NLI1046.ctxC
      C549NLI1046.sStepC C549NLI1046.preC C549NLI1046.hstepC
      C549NLI1046.c549Check
      (hpre610_of_preC C549NLI1046.piLit C549NLI1046.preC fun _ => rfl)
      C549NLI1046.piSJet rfl (fun _ _ => rfl) ⟨(72202458525977 : Int), 999999999999⟩ ⟨(36101229262989 : Int), 499999999999⟩ ⟨(7404064533437 : Int), 124999999999⟩ ⟨(5198369279689 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1046.leaf_pos x hmem

/-- Leaf `1047` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1047.ctxC.D := hx
  have hsrc : (pnodes ⟨(68781433048959 : Int), 999999999999⟩ ⟨(107470989139 : Int), 1562499999⟩ ⟨(55942904822913 : Int), 999999999999⟩ ⟨(79574885890659 : Int), 999999999999⟩).map PNode6.src = C549NLI1047.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1047.c549Cert C549NLI1047.ctxC
      C549NLI1047.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1047.c549Cert C549NLI1047.ctxC
      C549NLI1047.sStepC C549NLI1047.preC C549NLI1047.hstepC
      C549NLI1047.c549Check
      (hpre610_of_preC C549NLI1047.piLit C549NLI1047.preC fun _ => rfl)
      C549NLI1047.piSJet rfl (fun _ _ => rfl) ⟨(68781433048959 : Int), 999999999999⟩ ⟨(107470989139 : Int), 1562499999⟩ ⟨(55942904822913 : Int), 999999999999⟩ ⟨(79574885890659 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1047.leaf_pos x hmem

/-- Leaf `1048` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1048.ctxC.D := hx
  have hsrc : (pnodes ⟨(71608375246633 : Int), 999999999999⟩ ⟨(35804187623317 : Int), 499999999999⟩ ⟨(1172676146471 : Int), 19999999999⟩ ⟨(8256873167047 : Int), 99999999999⟩).map PNode6.src = C549NLI1048.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1048.c549Cert C549NLI1048.ctxC
      C549NLI1048.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1048.c549Cert C549NLI1048.ctxC
      C549NLI1048.sStepC C549NLI1048.preC C549NLI1048.hstepC
      C549NLI1048.c549Check
      (hpre610_of_preC C549NLI1048.piLit C549NLI1048.preC fun _ => rfl)
      C549NLI1048.piSJet rfl (fun _ _ => rfl) ⟨(71608375246633 : Int), 999999999999⟩ ⟨(35804187623317 : Int), 499999999999⟩ ⟨(1172676146471 : Int), 19999999999⟩ ⟨(8256873167047 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1048.leaf_pos x hmem

/-- Leaf `1049` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1049.ctxC.D := hx
  have hsrc : (pnodes ⟨(17679162867869 : Int), 249999999999⟩ ⟨(70716651471477 : Int), 999999999999⟩ ⟨(57705554207427 : Int), 999999999999⟩ ⟨(40840416881719 : Int), 499999999999⟩).map PNode6.src = C549NLI1049.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1049.c549Cert C549NLI1049.ctxC
      C549NLI1049.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1049.c549Cert C549NLI1049.ctxC
      C549NLI1049.sStepC C549NLI1049.preC C549NLI1049.hstepC
      C549NLI1049.c549Check
      (hpre610_of_preC C549NLI1049.piLit C549NLI1049.preC fun _ => rfl)
      C549NLI1049.piSJet rfl (fun _ _ => rfl) ⟨(17679162867869 : Int), 249999999999⟩ ⟨(70716651471477 : Int), 999999999999⟩ ⟨(57705554207427 : Int), 999999999999⟩ ⟨(40840416881719 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1049.leaf_pos x hmem

/-- Leaf `1050` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1050.ctxC.D := hx
  have hsrc : (pnodes ⟨(2946163282857 : Int), 39999999999⟩ ⟨(36827041035713 : Int), 499999999999⟩ ⟨(60536264779239 : Int), 999999999999⟩ ⟨(84765607755423 : Int), 999999999999⟩).map PNode6.src = C549NLI1050.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1050.c549Cert C549NLI1050.ctxC
      C549NLI1050.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1050.c549Cert C549NLI1050.ctxC
      C549NLI1050.sStepC C549NLI1050.preC C549NLI1050.hstepC
      C549NLI1050.c549Check
      (hpre610_of_preC C549NLI1050.piLit C549NLI1050.preC fun _ => rfl)
      C549NLI1050.piSJet rfl (fun _ _ => rfl) ⟨(2946163282857 : Int), 39999999999⟩ ⟨(36827041035713 : Int), 499999999999⟩ ⟨(60536264779239 : Int), 999999999999⟩ ⟨(84765607755423 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1050.leaf_pos x hmem

/-- Leaf `1051` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1051.ctxC.D := hx
  have hsrc : (pnodes ⟨(74711069663741 : Int), 999999999999⟩ ⟨(37355534831871 : Int), 499999999999⟩ ⟨(29412324739403 : Int), 499999999999⟩ ⟨(21941895534423 : Int), 249999999999⟩).map PNode6.src = C549NLI1051.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1051.c549Cert C549NLI1051.ctxC
      C549NLI1051.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1051.c549Cert C549NLI1051.ctxC
      C549NLI1051.sStepC C549NLI1051.preC C549NLI1051.hstepC
      C549NLI1051.c549Check
      (hpre610_of_preC C549NLI1051.piLit C549NLI1051.preC fun _ => rfl)
      C549NLI1051.piSJet rfl (fun _ _ => rfl) ⟨(74711069663741 : Int), 999999999999⟩ ⟨(37355534831871 : Int), 499999999999⟩ ⟨(29412324739403 : Int), 499999999999⟩ ⟨(21941895534423 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1051.leaf_pos x hmem

/-- Leaf `1052` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1052.ctxC.D := hx
  have hsrc : (pnodes ⟨(9567278355149 : Int), 124999999999⟩ ⟨(76538226841193 : Int), 999999999999⟩ ⟨(60414614889629 : Int), 999999999999⟩ ⟨(4490622073757 : Int), 49999999999⟩).map PNode6.src = C549NLI1052.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1052.c549Cert C549NLI1052.ctxC
      C549NLI1052.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1052.c549Cert C549NLI1052.ctxC
      C549NLI1052.sStepC C549NLI1052.preC C549NLI1052.hstepC
      C549NLI1052.c549Check
      (hpre610_of_preC C549NLI1052.piLit C549NLI1052.preC fun _ => rfl)
      C549NLI1052.piSJet rfl (fun _ _ => rfl) ⟨(9567278355149 : Int), 124999999999⟩ ⟨(76538226841193 : Int), 999999999999⟩ ⟨(60414614889629 : Int), 999999999999⟩ ⟨(4490622073757 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1052.leaf_pos x hmem

/-- Leaf `1053` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1053.ctxC.D := hx
  have hsrc : (pnodes ⟨(2376232701813 : Int), 31249999999⟩ ⟨(76039446458017 : Int), 999999999999⟩ ⟨(29927037897121 : Int), 499999999999⟩ ⟨(22334788512123 : Int), 249999999999⟩).map PNode6.src = C549NLI1053.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1053.c549Cert C549NLI1053.ctxC
      C549NLI1053.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1053.c549Cert C549NLI1053.ctxC
      C549NLI1053.sStepC C549NLI1053.preC C549NLI1053.hstepC
      C549NLI1053.c549Check
      (hpre610_of_preC C549NLI1053.piLit C549NLI1053.preC fun _ => rfl)
      C549NLI1053.piSJet rfl (fun _ _ => rfl) ⟨(2376232701813 : Int), 31249999999⟩ ⟨(76039446458017 : Int), 999999999999⟩ ⟨(29927037897121 : Int), 499999999999⟩ ⟨(22334788512123 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1053.leaf_pos x hmem

/-- Leaf `1054` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1054.ctxC.D := hx
  have hsrc : (pnodes ⟨(15611845738213 : Int), 199999999999⟩ ⟨(39029614345533 : Int), 499999999999⟩ ⟨(61651641464631 : Int), 999999999999⟩ ⟨(91572711395943 : Int), 999999999999⟩).map PNode6.src = C549NLI1054.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1054.c549Cert C549NLI1054.ctxC
      C549NLI1054.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1054.c549Cert C549NLI1054.ctxC
      C549NLI1054.sStepC C549NLI1054.preC C549NLI1054.hstepC
      C549NLI1054.c549Check
      (hpre610_of_preC C549NLI1054.piLit C549NLI1054.preC fun _ => rfl)
      C549NLI1054.piSJet rfl (fun _ _ => rfl) ⟨(15611845738213 : Int), 199999999999⟩ ⟨(39029614345533 : Int), 499999999999⟩ ⟨(61651641464631 : Int), 999999999999⟩ ⟨(91572711395943 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1054.leaf_pos x hmem

/-- Leaf `1055` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1055.ctxC.D := hx
  have hsrc : (pnodes ⟨(38313129350949 : Int), 499999999999⟩ ⟨(76626258701899 : Int), 999999999999⟩ ⟨(60565130930211 : Int), 999999999999⟩ ⟨(22465295403003 : Int), 249999999999⟩).map PNode6.src = C549NLI1055.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1055.c549Cert C549NLI1055.ctxC
      C549NLI1055.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1055.c549Cert C549NLI1055.ctxC
      C549NLI1055.sStepC C549NLI1055.preC C549NLI1055.hstepC
      C549NLI1055.c549Check
      (hpre610_of_preC C549NLI1055.piLit C549NLI1055.preC fun _ => rfl)
      C549NLI1055.piSJet rfl (fun _ _ => rfl) ⟨(38313129350949 : Int), 499999999999⟩ ⟨(76626258701899 : Int), 999999999999⟩ ⟨(60565130930211 : Int), 999999999999⟩ ⟨(22465295403003 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1055.leaf_pos x hmem

/-- Leaf `1056` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1056.ctxC.D := hx
  have hsrc : (pnodes ⟨(78580573105931 : Int), 999999999999⟩ ⟨(19645143276483 : Int), 249999999999⟩ ⟨(62282450396363 : Int), 999999999999⟩ ⟨(5752278526789 : Int), 62499999999⟩).map PNode6.src = C549NLI1056.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1056.c549Cert C549NLI1056.ctxC
      C549NLI1056.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1056.c549Cert C549NLI1056.ctxC
      C549NLI1056.sStepC C549NLI1056.preC C549NLI1056.hstepC
      C549NLI1056.c549Check
      (hpre610_of_preC C549NLI1056.piLit C549NLI1056.preC fun _ => rfl)
      C549NLI1056.piSJet rfl (fun _ _ => rfl) ⟨(78580573105931 : Int), 999999999999⟩ ⟨(19645143276483 : Int), 249999999999⟩ ⟨(62282450396363 : Int), 999999999999⟩ ⟨(5752278526789 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1056.leaf_pos x hmem

/-- Leaf `1057` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1057.ctxC.D := hx
  have hsrc : (pnodes ⟨(78132872938997 : Int), 999999999999⟩ ⟨(39066436469499 : Int), 499999999999⟩ ⟨(7720644453831 : Int), 124999999999⟩ ⟨(91621816273881 : Int), 999999999999⟩).map PNode6.src = C549NLI1057.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1057.c549Cert C549NLI1057.ctxC
      C549NLI1057.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1057.c549Cert C549NLI1057.ctxC
      C549NLI1057.sStepC C549NLI1057.preC C549NLI1057.hstepC
      C549NLI1057.c549Check
      (hpre610_of_preC C549NLI1057.piLit C549NLI1057.preC fun _ => rfl)
      C549NLI1057.piSJet rfl (fun _ _ => rfl) ⟨(78132872938997 : Int), 999999999999⟩ ⟨(39066436469499 : Int), 499999999999⟩ ⟨(7720644453831 : Int), 124999999999⟩ ⟨(91621816273881 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1057.leaf_pos x hmem

/-- Leaf `1058` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1058.ctxC.D := hx
  have hsrc : (pnodes ⟨(40121680235313 : Int), 499999999999⟩ ⟨(80243360470627 : Int), 999999999999⟩ ⟨(63645658009047 : Int), 999999999999⟩ ⟨(93953307636471 : Int), 999999999999⟩).map PNode6.src = C549NLI1058.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1058.c549Cert C549NLI1058.ctxC
      C549NLI1058.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1058.c549Cert C549NLI1058.ctxC
      C549NLI1058.sStepC C549NLI1058.preC C549NLI1058.hstepC
      C549NLI1058.c549Check
      (hpre610_of_preC C549NLI1058.piLit C549NLI1058.preC fun _ => rfl)
      C549NLI1058.piSJet rfl (fun _ _ => rfl) ⟨(40121680235313 : Int), 499999999999⟩ ⟨(80243360470627 : Int), 999999999999⟩ ⟨(63645658009047 : Int), 999999999999⟩ ⟨(93953307636471 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1058.leaf_pos x hmem

/-- Leaf `1059` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1059.ctxC.D := hx
  have hsrc : (pnodes ⟨(66761187901169 : Int), 999999999999⟩ ⟨(6676118790117 : Int), 99999999999⟩ ⟨(6678262006563 : Int), 124999999999⟩ ⟨(15568898073453 : Int), 199999999999⟩).map PNode6.src = C549NLI1059.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1059.c549Cert C549NLI1059.ctxC
      C549NLI1059.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1059.c549Cert C549NLI1059.ctxC
      C549NLI1059.sStepC C549NLI1059.preC C549NLI1059.hstepC
      C549NLI1059.c549Check
      (hpre610_of_preC C549NLI1059.piLit C549NLI1059.preC fun _ => rfl)
      C549NLI1059.piSJet rfl (fun _ _ => rfl) ⟨(66761187901169 : Int), 999999999999⟩ ⟨(6676118790117 : Int), 99999999999⟩ ⟨(6678262006563 : Int), 124999999999⟩ ⟨(15568898073453 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1059.leaf_pos x hmem

/-- Leaf `1060` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1060.ctxC.D := hx
  have hsrc : (pnodes ⟨(33959417300129 : Int), 499999999999⟩ ⟨(67918834600259 : Int), 999999999999⟩ ⟨(54291729145659 : Int), 999999999999⟩ ⟨(3961800201073 : Int), 49999999999⟩).map PNode6.src = C549NLI1060.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1060.c549Cert C549NLI1060.ctxC
      C549NLI1060.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1060.c549Cert C549NLI1060.ctxC
      C549NLI1060.sStepC C549NLI1060.preC C549NLI1060.hstepC
      C549NLI1060.c549Check
      (hpre610_of_preC C549NLI1060.piLit C549NLI1060.preC fun _ => rfl)
      C549NLI1060.piSJet rfl (fun _ _ => rfl) ⟨(33959417300129 : Int), 499999999999⟩ ⟨(67918834600259 : Int), 999999999999⟩ ⟨(54291729145659 : Int), 999999999999⟩ ⟨(3961800201073 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1060.leaf_pos x hmem

/-- Leaf `1061` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1061.ctxC.D := hx
  have hsrc : (pnodes ⟨(1710503687303 : Int), 24999999999⟩ ⟨(68420147492121 : Int), 999999999999⟩ ⟨(2747410454757 : Int), 49999999999⟩ ⟨(39822504576319 : Int), 499999999999⟩).map PNode6.src = C549NLI1061.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1061.c549Cert C549NLI1061.ctxC
      C549NLI1061.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1061.c549Cert C549NLI1061.ctxC
      C549NLI1061.sStepC C549NLI1061.preC C549NLI1061.hstepC
      C549NLI1061.c549Check
      (hpre610_of_preC C549NLI1061.piLit C549NLI1061.preC fun _ => rfl)
      C549NLI1061.piSJet rfl (fun _ _ => rfl) ⟨(1710503687303 : Int), 24999999999⟩ ⟨(68420147492121 : Int), 999999999999⟩ ⟨(2747410454757 : Int), 49999999999⟩ ⟨(39822504576319 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1061.leaf_pos x hmem

/-- Leaf `1062` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1062.ctxC.D := hx
  have hsrc : (pnodes ⟨(34885233829293 : Int), 499999999999⟩ ⟨(69770467658587 : Int), 999999999999⟩ ⟨(3502866889009 : Int), 62499999999⟩ ⟨(40603869105709 : Int), 499999999999⟩).map PNode6.src = C549NLI1062.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1062.c549Cert C549NLI1062.ctxC
      C549NLI1062.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1062.c549Cert C549NLI1062.ctxC
      C549NLI1062.sStepC C549NLI1062.preC C549NLI1062.hstepC
      C549NLI1062.c549Check
      (hpre610_of_preC C549NLI1062.piLit C549NLI1062.preC fun _ => rfl)
      C549NLI1062.piSJet rfl (fun _ _ => rfl) ⟨(34885233829293 : Int), 499999999999⟩ ⟨(69770467658587 : Int), 999999999999⟩ ⟨(3502866889009 : Int), 62499999999⟩ ⟨(40603869105709 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1062.leaf_pos x hmem

/-- Leaf `1063` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1063.ctxC.D := hx
  have hsrc : (pnodes ⟨(34166710007981 : Int), 499999999999⟩ ⟨(68333420015963 : Int), 999999999999⟩ ⟨(54887596818863 : Int), 999999999999⟩ ⟨(79537816776713 : Int), 999999999999⟩).map PNode6.src = C549NLI1063.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1063.c549Cert C549NLI1063.ctxC
      C549NLI1063.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1063.c549Cert C549NLI1063.ctxC
      C549NLI1063.sStepC C549NLI1063.preC C549NLI1063.hstepC
      C549NLI1063.c549Check
      (hpre610_of_preC C549NLI1063.piLit C549NLI1063.preC fun _ => rfl)
      C549NLI1063.piSJet rfl (fun _ _ => rfl) ⟨(34166710007981 : Int), 499999999999⟩ ⟨(68333420015963 : Int), 999999999999⟩ ⟨(54887596818863 : Int), 999999999999⟩ ⟨(79537816776713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1063.leaf_pos x hmem

/-- Leaf `1064` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1064.ctxC.D := hx
  have hsrc : (pnodes ⟨(69710418297791 : Int), 999999999999⟩ ⟨(1089225285903 : Int), 15624999999⟩ ⟨(7002460675349 : Int), 124999999999⟩ ⟨(10140327661957 : Int), 124999999999⟩).map PNode6.src = C549NLI1064.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1064.c549Cert C549NLI1064.ctxC
      C549NLI1064.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1064.c549Cert C549NLI1064.ctxC
      C549NLI1064.sStepC C549NLI1064.preC C549NLI1064.hstepC
      C549NLI1064.c549Check
      (hpre610_of_preC C549NLI1064.piLit C549NLI1064.preC fun _ => rfl)
      C549NLI1064.piSJet rfl (fun _ _ => rfl) ⟨(69710418297791 : Int), 999999999999⟩ ⟨(1089225285903 : Int), 15624999999⟩ ⟨(7002460675349 : Int), 124999999999⟩ ⟨(10140327661957 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1064.leaf_pos x hmem

/-- Leaf `1065` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1065.ctxC.D := hx
  have hsrc : (pnodes ⟨(70099591252421 : Int), 999999999999⟩ ⟨(35049795626211 : Int), 499999999999⟩ ⟨(28270720182891 : Int), 499999999999⟩ ⟨(81430773721461 : Int), 999999999999⟩).map PNode6.src = C549NLI1065.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1065.c549Cert C549NLI1065.ctxC
      C549NLI1065.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1065.c549Cert C549NLI1065.ctxC
      C549NLI1065.sStepC C549NLI1065.preC C549NLI1065.hstepC
      C549NLI1065.c549Check
      (hpre610_of_preC C549NLI1065.piLit C549NLI1065.preC fun _ => rfl)
      C549NLI1065.piSJet rfl (fun _ _ => rfl) ⟨(70099591252421 : Int), 999999999999⟩ ⟨(35049795626211 : Int), 499999999999⟩ ⟨(28270720182891 : Int), 499999999999⟩ ⟨(81430773721461 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1065.leaf_pos x hmem

/-- Leaf `1066` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1066.ctxC.D := hx
  have hsrc : (pnodes ⟨(35828509991709 : Int), 499999999999⟩ ⟨(71657019983419 : Int), 999999999999⟩ ⟨(5785223661521 : Int), 99999999999⟩ ⟨(41601008835201 : Int), 499999999999⟩).map PNode6.src = C549NLI1066.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1066.c549Cert C549NLI1066.ctxC
      C549NLI1066.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1066.c549Cert C549NLI1066.ctxC
      C549NLI1066.sStepC C549NLI1066.preC C549NLI1066.hstepC
      C549NLI1066.c549Check
      (hpre610_of_preC C549NLI1066.piLit C549NLI1066.preC fun _ => rfl)
      C549NLI1066.piSJet rfl (fun _ _ => rfl) ⟨(35828509991709 : Int), 499999999999⟩ ⟨(71657019983419 : Int), 999999999999⟩ ⟨(5785223661521 : Int), 99999999999⟩ ⟨(41601008835201 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1066.leaf_pos x hmem

/-- Leaf `1067` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1067.ctxC.D := hx
  have hsrc : (pnodes ⟨(1356836678793 : Int), 19999999999⟩ ⟨(67841833939651 : Int), 999999999999⟩ ⟨(54167614813837 : Int), 999999999999⟩ ⟨(39594502048801 : Int), 499999999999⟩).map PNode6.src = C549NLI1067.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1067.c549Cert C549NLI1067.ctxC
      C549NLI1067.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1067.c549Cert C549NLI1067.ctxC
      C549NLI1067.sStepC C549NLI1067.preC C549NLI1067.hstepC
      C549NLI1067.c549Check
      (hpre610_of_preC C549NLI1067.piLit C549NLI1067.preC fun _ => rfl)
      C549NLI1067.piSJet rfl (fun _ _ => rfl) ⟨(1356836678793 : Int), 19999999999⟩ ⟨(67841833939651 : Int), 999999999999⟩ ⟨(54167614813837 : Int), 999999999999⟩ ⟨(39594502048801 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1067.leaf_pos x hmem

/-- Leaf `1068` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1068.ctxC.D := hx
  have hsrc : (pnodes ⟨(34421146372227 : Int), 499999999999⟩ ⟨(13768458548891 : Int), 199999999999⟩ ⟨(54842131853199 : Int), 999999999999⟩ ⟨(80441675233817 : Int), 999999999999⟩).map PNode6.src = C549NLI1068.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1068.c549Cert C549NLI1068.ctxC
      C549NLI1068.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1068.c549Cert C549NLI1068.ctxC
      C549NLI1068.sStepC C549NLI1068.preC C549NLI1068.hstepC
      C549NLI1068.c549Check
      (hpre610_of_preC C549NLI1068.piLit C549NLI1068.preC fun _ => rfl)
      C549NLI1068.piSJet rfl (fun _ _ => rfl) ⟨(34421146372227 : Int), 499999999999⟩ ⟨(13768458548891 : Int), 199999999999⟩ ⟨(54842131853199 : Int), 999999999999⟩ ⟨(80441675233817 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1068.leaf_pos x hmem

/-- Leaf `1069` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1069.ctxC.D := hx
  have hsrc : (pnodes ⟨(69658005035707 : Int), 999999999999⟩ ⟨(17414501258927 : Int), 249999999999⟩ ⟨(11173088258263 : Int), 199999999999⟩ ⟨(81138941331743 : Int), 999999999999⟩).map PNode6.src = C549NLI1069.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1069.c549Cert C549NLI1069.ctxC
      C549NLI1069.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1069.c549Cert C549NLI1069.ctxC
      C549NLI1069.sStepC C549NLI1069.preC C549NLI1069.hstepC
      C549NLI1069.c549Check
      (hpre610_of_preC C549NLI1069.piLit C549NLI1069.preC fun _ => rfl)
      C549NLI1069.piSJet rfl (fun _ _ => rfl) ⟨(69658005035707 : Int), 999999999999⟩ ⟨(17414501258927 : Int), 249999999999⟩ ⟨(11173088258263 : Int), 199999999999⟩ ⟨(81138941331743 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1069.leaf_pos x hmem

/-- Leaf `1070` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1070.ctxC.D := hx
  have hsrc : (pnodes ⟨(35437123007751 : Int), 499999999999⟩ ⟨(70874246015503 : Int), 999999999999⟩ ⟨(28400318485199 : Int), 499999999999⟩ ⟨(82583322385873 : Int), 999999999999⟩).map PNode6.src = C549NLI1070.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1070.c549Cert C549NLI1070.ctxC
      C549NLI1070.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1070.c549Cert C549NLI1070.ctxC
      C549NLI1070.sStepC C549NLI1070.preC C549NLI1070.hstepC
      C549NLI1070.c549Check
      (hpre610_of_preC C549NLI1070.piLit C549NLI1070.preC fun _ => rfl)
      C549NLI1070.piSJet rfl (fun _ _ => rfl) ⟨(35437123007751 : Int), 499999999999⟩ ⟨(70874246015503 : Int), 999999999999⟩ ⟨(28400318485199 : Int), 499999999999⟩ ⟨(82583322385873 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1070.leaf_pos x hmem

/-- Leaf `1071` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1071.ctxC.D := hx
  have hsrc : (pnodes ⟨(69585340774113 : Int), 999999999999⟩ ⟨(34792670387057 : Int), 499999999999⟩ ⟨(10906505229 : Int), 195312499⟩ ⟨(8103078278803 : Int), 99999999999⟩).map PNode6.src = C549NLI1071.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1071.c549Cert C549NLI1071.ctxC
      C549NLI1071.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1071.c549Cert C549NLI1071.ctxC
      C549NLI1071.sStepC C549NLI1071.preC C549NLI1071.hstepC
      C549NLI1071.c549Check
      (hpre610_of_preC C549NLI1071.piLit C549NLI1071.preC fun _ => rfl)
      C549NLI1071.piSJet rfl (fun _ _ => rfl) ⟨(69585340774113 : Int), 999999999999⟩ ⟨(34792670387057 : Int), 499999999999⟩ ⟨(10906505229 : Int), 195312499⟩ ⟨(8103078278803 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1071.leaf_pos x hmem

/-- Leaf `1072` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1072.ctxC.D := hx
  have hsrc : (pnodes ⟨(70827433153273 : Int), 999999999999⟩ ⟨(35413716576637 : Int), 499999999999⟩ ⟨(56772700444407 : Int), 999999999999⟩ ⟨(41261092624931 : Int), 499999999999⟩).map PNode6.src = C549NLI1072.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1072.c549Cert C549NLI1072.ctxC
      C549NLI1072.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1072.c549Cert C549NLI1072.ctxC
      C549NLI1072.sStepC C549NLI1072.preC C549NLI1072.hstepC
      C549NLI1072.c549Check
      (hpre610_of_preC C549NLI1072.piLit C549NLI1072.preC fun _ => rfl)
      C549NLI1072.piSJet rfl (fun _ _ => rfl) ⟨(70827433153273 : Int), 999999999999⟩ ⟨(35413716576637 : Int), 499999999999⟩ ⟨(56772700444407 : Int), 999999999999⟩ ⟨(41261092624931 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1072.leaf_pos x hmem

/-- Leaf `1073` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1073.ctxC.D := hx
  have hsrc : (pnodes ⟨(35737215756123 : Int), 499999999999⟩ ⟨(71474431512247 : Int), 999999999999⟩ ⟨(2303719033399 : Int), 39999999999⟩ ⟨(10383458791563 : Int), 124999999999⟩).map PNode6.src = C549NLI1073.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1073.c549Cert C549NLI1073.ctxC
      C549NLI1073.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1073.c549Cert C549NLI1073.ctxC
      C549NLI1073.sStepC C549NLI1073.preC C549NLI1073.hstepC
      C549NLI1073.c549Check
      (hpre610_of_preC C549NLI1073.piLit C549NLI1073.preC fun _ => rfl)
      C549NLI1073.piSJet rfl (fun _ _ => rfl) ⟨(35737215756123 : Int), 499999999999⟩ ⟨(71474431512247 : Int), 999999999999⟩ ⟨(2303719033399 : Int), 39999999999⟩ ⟨(10383458791563 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1073.leaf_pos x hmem

/-- Leaf `1074` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1074.ctxC.D := hx
  have hsrc : (pnodes ⟨(72918956665079 : Int), 999999999999⟩ ⟨(1822973916627 : Int), 24999999999⟩ ⟨(11753594747491 : Int), 199999999999⟩ ⟨(16947771234049 : Int), 199999999999⟩).map PNode6.src = C549NLI1074.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1074.c549Cert C549NLI1074.ctxC
      C549NLI1074.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1074.c549Cert C549NLI1074.ctxC
      C549NLI1074.sStepC C549NLI1074.preC C549NLI1074.hstepC
      C549NLI1074.c549Check
      (hpre610_of_preC C549NLI1074.piLit C549NLI1074.preC fun _ => rfl)
      C549NLI1074.piSJet rfl (fun _ _ => rfl) ⟨(72918956665079 : Int), 999999999999⟩ ⟨(1822973916627 : Int), 24999999999⟩ ⟨(11753594747491 : Int), 199999999999⟩ ⟨(16947771234049 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1074.leaf_pos x hmem

/-- Leaf `1075` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1075.ctxC.D := hx
  have hsrc : (pnodes ⟨(74711069663741 : Int), 999999999999⟩ ⟨(37355534831871 : Int), 499999999999⟩ ⟨(29412324739403 : Int), 499999999999⟩ ⟨(21941895534423 : Int), 249999999999⟩).map PNode6.src = C549NLI1075.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1075.c549Cert C549NLI1075.ctxC
      C549NLI1075.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1075.c549Cert C549NLI1075.ctxC
      C549NLI1075.sStepC C549NLI1075.preC C549NLI1075.hstepC
      C549NLI1075.c549Check
      (hpre610_of_preC C549NLI1075.piLit C549NLI1075.preC fun _ => rfl)
      C549NLI1075.piSJet rfl (fun _ _ => rfl) ⟨(74711069663741 : Int), 999999999999⟩ ⟨(37355534831871 : Int), 499999999999⟩ ⟨(29412324739403 : Int), 499999999999⟩ ⟨(21941895534423 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1075.leaf_pos x hmem

/-- Leaf `1076` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1076.ctxC.D := hx
  have hsrc : (pnodes ⟨(9567278355149 : Int), 124999999999⟩ ⟨(76538226841193 : Int), 999999999999⟩ ⟨(60414614889629 : Int), 999999999999⟩ ⟨(4490622073757 : Int), 49999999999⟩).map PNode6.src = C549NLI1076.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1076.c549Cert C549NLI1076.ctxC
      C549NLI1076.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1076.c549Cert C549NLI1076.ctxC
      C549NLI1076.sStepC C549NLI1076.preC C549NLI1076.hstepC
      C549NLI1076.c549Check
      (hpre610_of_preC C549NLI1076.piLit C549NLI1076.preC fun _ => rfl)
      C549NLI1076.piSJet rfl (fun _ _ => rfl) ⟨(9567278355149 : Int), 124999999999⟩ ⟨(76538226841193 : Int), 999999999999⟩ ⟨(60414614889629 : Int), 999999999999⟩ ⟨(4490622073757 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1076.leaf_pos x hmem

/-- Leaf `1077` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1077.ctxC.D := hx
  have hsrc : (pnodes ⟨(38313129350949 : Int), 499999999999⟩ ⟨(76626258701899 : Int), 999999999999⟩ ⟨(60565130930211 : Int), 999999999999⟩ ⟨(22465295403003 : Int), 249999999999⟩).map PNode6.src = C549NLI1077.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1077.c549Cert C549NLI1077.ctxC
      C549NLI1077.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1077.c549Cert C549NLI1077.ctxC
      C549NLI1077.sStepC C549NLI1077.preC C549NLI1077.hstepC
      C549NLI1077.c549Check
      (hpre610_of_preC C549NLI1077.piLit C549NLI1077.preC fun _ => rfl)
      C549NLI1077.piSJet rfl (fun _ _ => rfl) ⟨(38313129350949 : Int), 499999999999⟩ ⟨(76626258701899 : Int), 999999999999⟩ ⟨(60565130930211 : Int), 999999999999⟩ ⟨(22465295403003 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1077.leaf_pos x hmem

/-- Leaf `1078` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1078.ctxC.D := hx
  have hsrc : (pnodes ⟨(78580573105931 : Int), 999999999999⟩ ⟨(19645143276483 : Int), 249999999999⟩ ⟨(62282450396363 : Int), 999999999999⟩ ⟨(5752278526789 : Int), 62499999999⟩).map PNode6.src = C549NLI1078.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1078.c549Cert C549NLI1078.ctxC
      C549NLI1078.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1078.c549Cert C549NLI1078.ctxC
      C549NLI1078.sStepC C549NLI1078.preC C549NLI1078.hstepC
      C549NLI1078.c549Check
      (hpre610_of_preC C549NLI1078.piLit C549NLI1078.preC fun _ => rfl)
      C549NLI1078.piSJet rfl (fun _ _ => rfl) ⟨(78580573105931 : Int), 999999999999⟩ ⟨(19645143276483 : Int), 249999999999⟩ ⟨(62282450396363 : Int), 999999999999⟩ ⟨(5752278526789 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1078.leaf_pos x hmem

/-- Leaf `1079` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1079.ctxC.D := hx
  have hsrc : (pnodes ⟨(2376232701813 : Int), 31249999999⟩ ⟨(76039446458017 : Int), 999999999999⟩ ⟨(29927037897121 : Int), 499999999999⟩ ⟨(22334788512123 : Int), 249999999999⟩).map PNode6.src = C549NLI1079.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1079.c549Cert C549NLI1079.ctxC
      C549NLI1079.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1079.c549Cert C549NLI1079.ctxC
      C549NLI1079.sStepC C549NLI1079.preC C549NLI1079.hstepC
      C549NLI1079.c549Check
      (hpre610_of_preC C549NLI1079.piLit C549NLI1079.preC fun _ => rfl)
      C549NLI1079.piSJet rfl (fun _ _ => rfl) ⟨(2376232701813 : Int), 31249999999⟩ ⟨(76039446458017 : Int), 999999999999⟩ ⟨(29927037897121 : Int), 499999999999⟩ ⟨(22334788512123 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1079.leaf_pos x hmem

/-- Leaf `1080` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1080.ctxC.D := hx
  have hsrc : (pnodes ⟨(15611845738213 : Int), 199999999999⟩ ⟨(39029614345533 : Int), 499999999999⟩ ⟨(61651641464631 : Int), 999999999999⟩ ⟨(91572711395943 : Int), 999999999999⟩).map PNode6.src = C549NLI1080.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1080.c549Cert C549NLI1080.ctxC
      C549NLI1080.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1080.c549Cert C549NLI1080.ctxC
      C549NLI1080.sStepC C549NLI1080.preC C549NLI1080.hstepC
      C549NLI1080.c549Check
      (hpre610_of_preC C549NLI1080.piLit C549NLI1080.preC fun _ => rfl)
      C549NLI1080.piSJet rfl (fun _ _ => rfl) ⟨(15611845738213 : Int), 199999999999⟩ ⟨(39029614345533 : Int), 499999999999⟩ ⟨(61651641464631 : Int), 999999999999⟩ ⟨(91572711395943 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1080.leaf_pos x hmem

/-- Leaf `1081` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1081.ctxC.D := hx
  have hsrc : (pnodes ⟨(78132872938997 : Int), 999999999999⟩ ⟨(39066436469499 : Int), 499999999999⟩ ⟨(7720644453831 : Int), 124999999999⟩ ⟨(91621816273881 : Int), 999999999999⟩).map PNode6.src = C549NLI1081.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1081.c549Cert C549NLI1081.ctxC
      C549NLI1081.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1081.c549Cert C549NLI1081.ctxC
      C549NLI1081.sStepC C549NLI1081.preC C549NLI1081.hstepC
      C549NLI1081.c549Check
      (hpre610_of_preC C549NLI1081.piLit C549NLI1081.preC fun _ => rfl)
      C549NLI1081.piSJet rfl (fun _ _ => rfl) ⟨(78132872938997 : Int), 999999999999⟩ ⟨(39066436469499 : Int), 499999999999⟩ ⟨(7720644453831 : Int), 124999999999⟩ ⟨(91621816273881 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1081.leaf_pos x hmem

/-- Leaf `1082` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1082.ctxC.D := hx
  have hsrc : (pnodes ⟨(40121680235313 : Int), 499999999999⟩ ⟨(80243360470627 : Int), 999999999999⟩ ⟨(63645658009047 : Int), 999999999999⟩ ⟨(93953307636471 : Int), 999999999999⟩).map PNode6.src = C549NLI1082.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1082.c549Cert C549NLI1082.ctxC
      C549NLI1082.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1082.c549Cert C549NLI1082.ctxC
      C549NLI1082.sStepC C549NLI1082.preC C549NLI1082.hstepC
      C549NLI1082.c549Check
      (hpre610_of_preC C549NLI1082.piLit C549NLI1082.preC fun _ => rfl)
      C549NLI1082.piSJet rfl (fun _ _ => rfl) ⟨(40121680235313 : Int), 499999999999⟩ ⟨(80243360470627 : Int), 999999999999⟩ ⟨(63645658009047 : Int), 999999999999⟩ ⟨(93953307636471 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1082.leaf_pos x hmem

/-- Leaf `1083` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1083.ctxC.D := hx
  have hsrc : (pnodes ⟨(35757515480317 : Int), 499999999999⟩ ⟨(14303006192127 : Int), 199999999999⟩ ⟨(56668692916609 : Int), 999999999999⟩ ⟨(83770272470157 : Int), 999999999999⟩).map PNode6.src = C549NLI1083.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1083.c549Cert C549NLI1083.ctxC
      C549NLI1083.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1083.c549Cert C549NLI1083.ctxC
      C549NLI1083.sStepC C549NLI1083.preC C549NLI1083.hstepC
      C549NLI1083.c549Check
      (hpre610_of_preC C549NLI1083.piLit C549NLI1083.preC fun _ => rfl)
      C549NLI1083.piSJet rfl (fun _ _ => rfl) ⟨(35757515480317 : Int), 499999999999⟩ ⟨(14303006192127 : Int), 199999999999⟩ ⟨(56668692916609 : Int), 999999999999⟩ ⟨(83770272470157 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1083.leaf_pos x hmem

/-- Leaf `1084` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1084.ctxC.D := hx
  have hsrc : (pnodes ⟨(18373632668033 : Int), 249999999999⟩ ⟨(73494530672133 : Int), 999999999999⟩ ⟨(7315110195519 : Int), 124999999999⟩ ⟨(85896440545511 : Int), 999999999999⟩).map PNode6.src = C549NLI1084.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1084.c549Cert C549NLI1084.ctxC
      C549NLI1084.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1084.c549Cert C549NLI1084.ctxC
      C549NLI1084.sStepC C549NLI1084.preC C549NLI1084.hstepC
      C549NLI1084.c549Check
      (hpre610_of_preC C549NLI1084.piLit C549NLI1084.preC fun _ => rfl)
      C549NLI1084.piSJet rfl (fun _ _ => rfl) ⟨(18373632668033 : Int), 249999999999⟩ ⟨(73494530672133 : Int), 999999999999⟩ ⟨(7315110195519 : Int), 124999999999⟩ ⟨(85896440545511 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1084.leaf_pos x hmem

/-- Leaf `1085` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1085.ctxC.D := hx
  have hsrc : (pnodes ⟨(36515179020469 : Int), 499999999999⟩ ⟨(73030358040939 : Int), 999999999999⟩ ⟨(5792431468093 : Int), 99999999999⟩ ⟨(2137703230093 : Int), 24999999999⟩).map PNode6.src = C549NLI1085.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1085.c549Cert C549NLI1085.ctxC
      C549NLI1085.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1085.c549Cert C549NLI1085.ctxC
      C549NLI1085.sStepC C549NLI1085.preC C549NLI1085.hstepC
      C549NLI1085.c549Check
      (hpre610_of_preC C549NLI1085.piLit C549NLI1085.preC fun _ => rfl)
      C549NLI1085.piSJet rfl (fun _ _ => rfl) ⟨(36515179020469 : Int), 499999999999⟩ ⟨(73030358040939 : Int), 999999999999⟩ ⟨(5792431468093 : Int), 99999999999⟩ ⟨(2137703230093 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1085.leaf_pos x hmem

/-- Leaf `1086` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1086.ctxC.D := hx
  have hsrc : (pnodes ⟨(9393884911087 : Int), 124999999999⟩ ⟨(75151079288697 : Int), 999999999999⟩ ⟨(14979568831801 : Int), 249999999999⟩ ⟨(87779096135271 : Int), 999999999999⟩).map PNode6.src = C549NLI1086.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1086.c549Cert C549NLI1086.ctxC
      C549NLI1086.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1086.c549Cert C549NLI1086.ctxC
      C549NLI1086.sStepC C549NLI1086.preC C549NLI1086.hstepC
      C549NLI1086.c549Check
      (hpre610_of_preC C549NLI1086.piLit C549NLI1086.preC fun _ => rfl)
      C549NLI1086.piSJet rfl (fun _ _ => rfl) ⟨(9393884911087 : Int), 124999999999⟩ ⟨(75151079288697 : Int), 999999999999⟩ ⟨(14979568831801 : Int), 249999999999⟩ ⟨(87779096135271 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1086.leaf_pos x hmem

/-- Leaf `1087` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1087.ctxC.D := hx
  have hsrc : (pnodes ⟨(36515179020469 : Int), 499999999999⟩ ⟨(73030358040939 : Int), 999999999999⟩ ⟨(5792431468093 : Int), 99999999999⟩ ⟨(2137703230093 : Int), 24999999999⟩).map PNode6.src = C549NLI1087.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1087.c549Cert C549NLI1087.ctxC
      C549NLI1087.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1087.c549Cert C549NLI1087.ctxC
      C549NLI1087.sStepC C549NLI1087.preC C549NLI1087.hstepC
      C549NLI1087.c549Check
      (hpre610_of_preC C549NLI1087.piLit C549NLI1087.preC fun _ => rfl)
      C549NLI1087.piSJet rfl (fun _ _ => rfl) ⟨(36515179020469 : Int), 499999999999⟩ ⟨(73030358040939 : Int), 999999999999⟩ ⟨(5792431468093 : Int), 99999999999⟩ ⟨(2137703230093 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1087.leaf_pos x hmem

/-- Leaf `1088` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1088.ctxC.D := hx
  have hsrc : (pnodes ⟨(9393884911087 : Int), 124999999999⟩ ⟨(75151079288697 : Int), 999999999999⟩ ⟨(14979568831801 : Int), 249999999999⟩ ⟨(87779096135271 : Int), 999999999999⟩).map PNode6.src = C549NLI1088.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1088.c549Cert C549NLI1088.ctxC
      C549NLI1088.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1088.c549Cert C549NLI1088.ctxC
      C549NLI1088.sStepC C549NLI1088.preC C549NLI1088.hstepC
      C549NLI1088.c549Check
      (hpre610_of_preC C549NLI1088.piLit C549NLI1088.preC fun _ => rfl)
      C549NLI1088.piSJet rfl (fun _ _ => rfl) ⟨(9393884911087 : Int), 124999999999⟩ ⟨(75151079288697 : Int), 999999999999⟩ ⟨(14979568831801 : Int), 249999999999⟩ ⟨(87779096135271 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1088.leaf_pos x hmem

/-- Leaf `1089` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1089.ctxC.D := hx
  have hsrc : (pnodes ⟨(74755489828027 : Int), 999999999999⟩ ⟨(18688872457007 : Int), 249999999999⟩ ⟨(237553739403 : Int), 3999999999⟩ ⟨(87463022614331 : Int), 999999999999⟩).map PNode6.src = C549NLI1089.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1089.c549Cert C549NLI1089.ctxC
      C549NLI1089.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1089.c549Cert C549NLI1089.ctxC
      C549NLI1089.sStepC C549NLI1089.preC C549NLI1089.hstepC
      C549NLI1089.c549Check
      (hpre610_of_preC C549NLI1089.piLit C549NLI1089.preC fun _ => rfl)
      C549NLI1089.piSJet rfl (fun _ _ => rfl) ⟨(74755489828027 : Int), 999999999999⟩ ⟨(18688872457007 : Int), 249999999999⟩ ⟨(237553739403 : Int), 3999999999⟩ ⟨(87463022614331 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1089.leaf_pos x hmem

/-- Leaf `1090` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1090.ctxC.D := hx
  have hsrc : (pnodes ⟨(769828251341 : Int), 9999999999⟩ ⟨(76982825134101 : Int), 999999999999⟩ ⟨(61484422579493 : Int), 999999999999⟩ ⟨(8984640511073 : Int), 99999999999⟩).map PNode6.src = C549NLI1090.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1090.c549Cert C549NLI1090.ctxC
      C549NLI1090.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1090.c549Cert C549NLI1090.ctxC
      C549NLI1090.sStepC C549NLI1090.preC C549NLI1090.hstepC
      C549NLI1090.c549Check
      (hpre610_of_preC C549NLI1090.piLit C549NLI1090.preC fun _ => rfl)
      C549NLI1090.piSJet rfl (fun _ _ => rfl) ⟨(769828251341 : Int), 9999999999⟩ ⟨(76982825134101 : Int), 999999999999⟩ ⟨(61484422579493 : Int), 999999999999⟩ ⟨(8984640511073 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1090.leaf_pos x hmem

/-- Leaf `1091` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1091.ctxC.D := hx
  have hsrc : (pnodes ⟨(79403668924269 : Int), 999999999999⟩ ⟨(7940366892427 : Int), 99999999999⟩ ⟨(64003772010687 : Int), 999999999999⟩ ⟨(92268100910737 : Int), 999999999999⟩).map PNode6.src = C549NLI1091.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1091.c549Cert C549NLI1091.ctxC
      C549NLI1091.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1091.c549Cert C549NLI1091.ctxC
      C549NLI1091.sStepC C549NLI1091.preC C549NLI1091.hstepC
      C549NLI1091.c549Check
      (hpre610_of_preC C549NLI1091.piLit C549NLI1091.preC fun _ => rfl)
      C549NLI1091.piSJet rfl (fun _ _ => rfl) ⟨(79403668924269 : Int), 999999999999⟩ ⟨(7940366892427 : Int), 99999999999⟩ ⟨(64003772010687 : Int), 999999999999⟩ ⟨(92268100910737 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1091.leaf_pos x hmem

/-- Leaf `1092` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1092.ctxC.D := hx
  have hsrc : (pnodes ⟨(16301110531679 : Int), 199999999999⟩ ⟨(20376388164599 : Int), 249999999999⟩ ⟨(8243479918879 : Int), 124999999999⟩ ⟨(9453672679563 : Int), 99999999999⟩).map PNode6.src = C549NLI1092.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1092.c549Cert C549NLI1092.ctxC
      C549NLI1092.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1092.c549Cert C549NLI1092.ctxC
      C549NLI1092.sStepC C549NLI1092.preC C549NLI1092.hstepC
      C549NLI1092.c549Check
      (hpre610_of_preC C549NLI1092.piLit C549NLI1092.preC fun _ => rfl)
      C549NLI1092.piSJet rfl (fun _ _ => rfl) ⟨(16301110531679 : Int), 199999999999⟩ ⟨(20376388164599 : Int), 249999999999⟩ ⟨(8243479918879 : Int), 124999999999⟩ ⟨(9453672679563 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1092.leaf_pos x hmem

/-- Leaf `1093` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1093.ctxC.D := hx
  have hsrc : (pnodes ⟨(81183870450889 : Int), 999999999999⟩ ⟨(8118387045089 : Int), 99999999999⟩ ⟨(16384829109069 : Int), 249999999999⟩ ⟨(11783356670957 : Int), 124999999999⟩).map PNode6.src = C549NLI1093.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1093.c549Cert C549NLI1093.ctxC
      C549NLI1093.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1093.c549Cert C549NLI1093.ctxC
      C549NLI1093.sStepC C549NLI1093.preC C549NLI1093.hstepC
      C549NLI1093.c549Check
      (hpre610_of_preC C549NLI1093.piLit C549NLI1093.preC fun _ => rfl)
      C549NLI1093.piSJet rfl (fun _ _ => rfl) ⟨(81183870450889 : Int), 999999999999⟩ ⟨(8118387045089 : Int), 99999999999⟩ ⟨(16384829109069 : Int), 249999999999⟩ ⟨(11783356670957 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1093.leaf_pos x hmem

/-- Leaf `1094` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1094.ctxC.D := hx
  have hsrc : (pnodes ⟨(16690024356377 : Int), 199999999999⟩ ⟨(41725060890943 : Int), 499999999999⟩ ⟨(33816741814909 : Int), 499999999999⟩ ⟨(96713791896079 : Int), 999999999999⟩).map PNode6.src = C549NLI1094.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1094.c549Cert C549NLI1094.ctxC
      C549NLI1094.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1094.c549Cert C549NLI1094.ctxC
      C549NLI1094.sStepC C549NLI1094.preC C549NLI1094.hstepC
      C549NLI1094.c549Check
      (hpre610_of_preC C549NLI1094.piLit C549NLI1094.preC fun _ => rfl)
      C549NLI1094.piSJet rfl (fun _ _ => rfl) ⟨(16690024356377 : Int), 199999999999⟩ ⟨(41725060890943 : Int), 499999999999⟩ ⟨(33816741814909 : Int), 499999999999⟩ ⟨(96713791896079 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1094.leaf_pos x hmem

/-- Leaf `1095` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1095.ctxC.D := hx
  have hsrc : (pnodes ⟨(81183870450889 : Int), 999999999999⟩ ⟨(8118387045089 : Int), 99999999999⟩ ⟨(16384829109069 : Int), 249999999999⟩ ⟨(11783356670957 : Int), 124999999999⟩).map PNode6.src = C549NLI1095.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1095.c549Cert C549NLI1095.ctxC
      C549NLI1095.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1095.c549Cert C549NLI1095.ctxC
      C549NLI1095.sStepC C549NLI1095.preC C549NLI1095.hstepC
      C549NLI1095.c549Check
      (hpre610_of_preC C549NLI1095.piLit C549NLI1095.preC fun _ => rfl)
      C549NLI1095.piSJet rfl (fun _ _ => rfl) ⟨(81183870450889 : Int), 999999999999⟩ ⟨(8118387045089 : Int), 99999999999⟩ ⟨(16384829109069 : Int), 249999999999⟩ ⟨(11783356670957 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1095.leaf_pos x hmem

/-- Leaf `1096` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1096.ctxC.D := hx
  have hsrc : (pnodes ⟨(16690024356377 : Int), 199999999999⟩ ⟨(41725060890943 : Int), 499999999999⟩ ⟨(33816741814909 : Int), 499999999999⟩ ⟨(96713791896079 : Int), 999999999999⟩).map PNode6.src = C549NLI1096.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1096.c549Cert C549NLI1096.ctxC
      C549NLI1096.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1096.c549Cert C549NLI1096.ctxC
      C549NLI1096.sStepC C549NLI1096.preC C549NLI1096.hstepC
      C549NLI1096.c549Check
      (hpre610_of_preC C549NLI1096.piLit C549NLI1096.preC fun _ => rfl)
      C549NLI1096.piSJet rfl (fun _ _ => rfl) ⟨(16690024356377 : Int), 199999999999⟩ ⟨(41725060890943 : Int), 499999999999⟩ ⟨(33816741814909 : Int), 499999999999⟩ ⟨(96713791896079 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1096.leaf_pos x hmem

/-- Leaf `1097` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1097.ctxC.D := hx
  have hsrc : (pnodes ⟨(83171693784873 : Int), 999999999999⟩ ⟨(41585846892437 : Int), 499999999999⟩ ⟨(67278492047589 : Int), 999999999999⟩ ⟨(19296285447611 : Int), 199999999999⟩).map PNode6.src = C549NLI1097.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1097.c549Cert C549NLI1097.ctxC
      C549NLI1097.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1097.c549Cert C549NLI1097.ctxC
      C549NLI1097.sStepC C549NLI1097.preC C549NLI1097.hstepC
      C549NLI1097.c549Check
      (hpre610_of_preC C549NLI1097.piLit C549NLI1097.preC fun _ => rfl)
      C549NLI1097.piSJet rfl (fun _ _ => rfl) ⟨(83171693784873 : Int), 999999999999⟩ ⟨(41585846892437 : Int), 499999999999⟩ ⟨(67278492047589 : Int), 999999999999⟩ ⟨(19296285447611 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1097.leaf_pos x hmem

/-- Leaf `1098` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1098.ctxC.D := hx
  have hsrc : (pnodes ⟨(42783059643919 : Int), 499999999999⟩ ⟨(85566119287839 : Int), 999999999999⟩ ⟨(69516089780853 : Int), 999999999999⟩ ⟨(12381081082607 : Int), 124999999999⟩).map PNode6.src = C549NLI1098.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1098.c549Cert C549NLI1098.ctxC
      C549NLI1098.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1098.c549Cert C549NLI1098.ctxC
      C549NLI1098.sStepC C549NLI1098.preC C549NLI1098.hstepC
      C549NLI1098.c549Check
      (hpre610_of_preC C549NLI1098.piLit C549NLI1098.preC fun _ => rfl)
      C549NLI1098.piSJet rfl (fun _ _ => rfl) ⟨(42783059643919 : Int), 499999999999⟩ ⟨(85566119287839 : Int), 999999999999⟩ ⟨(69516089780853 : Int), 999999999999⟩ ⟨(12381081082607 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1098.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 96-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 96) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0111.leafB j).mem x) :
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
  | ⟨j + 96, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0111
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
