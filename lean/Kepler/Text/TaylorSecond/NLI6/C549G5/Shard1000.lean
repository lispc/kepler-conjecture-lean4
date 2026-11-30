/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1000 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 119 G4 fleet leaves (`C549NLI1099`..
`C549NLI1217`, in `CoverTree1983.Shard1000.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1000
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1099
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1100
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1101
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1102
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1103
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1104
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1105
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1106
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1107
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1108
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1109
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1110
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1111
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1112
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1113
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1114
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1115
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1116
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1117
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1118
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1119
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1120
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1121
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1122
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1123
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1124
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1125
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1126
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1127
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1128
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1129
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1130
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1131
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1132
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1133
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1134
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1135
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1136
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1137
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1138
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1139
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1140
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1141
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1142
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1143
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1144
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1145
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1146
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1147
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1148
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1149
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1150
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1151
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1152
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1153
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1154
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1155
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1156
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1157
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1158
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1159
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1160
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1161
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1162
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1163
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1164
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1165
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1166
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1167
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1168
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1169
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1170
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1171
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1172
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1173
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1174
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1175
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1176
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1177
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1178
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1179
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1180
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1181
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1182
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1183
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1184
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1185
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1186
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1187
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1188
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1189
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1190
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1191
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1192
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1193
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1194
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1195
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1196
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1197
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1198
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1199
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1200
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1201
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1202
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1203
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1204
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1205
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1206
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1207
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1208
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1209
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1210
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1211
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1212
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1213
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1214
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1215
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1216
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1217

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1000

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1099` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1099.ctxC.D := hx
  have hsrc : (pnodes ⟨(12341508430671 : Int), 199999999999⟩ ⟨(15426885538339 : Int), 249999999999⟩ ⟨(25397800266879 : Int), 499999999999⟩ ⟨(70960894044757 : Int), 999999999999⟩).map PNode6.src = C549NLI1099.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1099.c549Cert C549NLI1099.ctxC
      C549NLI1099.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1099.c549Cert C549NLI1099.ctxC
      C549NLI1099.sStepC C549NLI1099.preC C549NLI1099.hstepC
      C549NLI1099.c549Check
      (hpre610_of_preC C549NLI1099.piLit C549NLI1099.preC fun _ => rfl)
      C549NLI1099.piSJet rfl (fun _ _ => rfl) ⟨(12341508430671 : Int), 199999999999⟩ ⟨(15426885538339 : Int), 249999999999⟩ ⟨(25397800266879 : Int), 499999999999⟩ ⟨(70960894044757 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1099.leaf_pos x hmem

/-- Leaf `1100` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1100.ctxC.D := hx
  have hsrc : (pnodes ⟨(63853304765727 : Int), 999999999999⟩ ⟨(1995415773929 : Int), 31249999999⟩ ⟨(52884270334911 : Int), 999999999999⟩ ⟨(73196605181891 : Int), 999999999999⟩).map PNode6.src = C549NLI1100.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1100.c549Cert C549NLI1100.ctxC
      C549NLI1100.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1100.c549Cert C549NLI1100.ctxC
      C549NLI1100.sStepC C549NLI1100.preC C549NLI1100.hstepC
      C549NLI1100.c549Check
      (hpre610_of_preC C549NLI1100.piLit C549NLI1100.preC fun _ => rfl)
      C549NLI1100.piSJet rfl (fun _ _ => rfl) ⟨(63853304765727 : Int), 999999999999⟩ ⟨(1995415773929 : Int), 31249999999⟩ ⟨(52884270334911 : Int), 999999999999⟩ ⟨(73196605181891 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1100.leaf_pos x hmem

/-- Leaf `1101` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1101.ctxC.D := hx
  have hsrc : (pnodes ⟨(32543357197851 : Int), 499999999999⟩ ⟨(65086714395703 : Int), 999999999999⟩ ⟨(51726004675459 : Int), 999999999999⟩ ⟨(19034477307589 : Int), 249999999999⟩).map PNode6.src = C549NLI1101.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1101.c549Cert C549NLI1101.ctxC
      C549NLI1101.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1101.c549Cert C549NLI1101.ctxC
      C549NLI1101.sStepC C549NLI1101.preC C549NLI1101.hstepC
      C549NLI1101.c549Check
      (hpre610_of_preC C549NLI1101.piLit C549NLI1101.preC fun _ => rfl)
      C549NLI1101.piSJet rfl (fun _ _ => rfl) ⟨(32543357197851 : Int), 499999999999⟩ ⟨(65086714395703 : Int), 999999999999⟩ ⟨(51726004675459 : Int), 999999999999⟩ ⟨(19034477307589 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1101.leaf_pos x hmem

/-- Leaf `1102` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1102.ctxC.D := hx
  have hsrc : (pnodes ⟨(31566402237927 : Int), 499999999999⟩ ⟨(12626560895171 : Int), 199999999999⟩ ⟨(52004845999751 : Int), 999999999999⟩ ⟨(36287043123253 : Int), 499999999999⟩).map PNode6.src = C549NLI1102.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1102.c549Cert C549NLI1102.ctxC
      C549NLI1102.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1102.c549Cert C549NLI1102.ctxC
      C549NLI1102.sStepC C549NLI1102.preC C549NLI1102.hstepC
      C549NLI1102.c549Check
      (hpre610_of_preC C549NLI1102.piLit C549NLI1102.preC fun _ => rfl)
      C549NLI1102.piSJet rfl (fun _ _ => rfl) ⟨(31566402237927 : Int), 499999999999⟩ ⟨(12626560895171 : Int), 199999999999⟩ ⟨(52004845999751 : Int), 999999999999⟩ ⟨(36287043123253 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1102.leaf_pos x hmem

/-- Leaf `1103` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1103.ctxC.D := hx
  have hsrc : (pnodes ⟨(1024180702319 : Int), 15624999999⟩ ⟨(65547564948417 : Int), 999999999999⟩ ⟨(8504657429 : Int), 156249999⟩ ⟨(37517871047951 : Int), 499999999999⟩).map PNode6.src = C549NLI1103.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1103.c549Cert C549NLI1103.ctxC
      C549NLI1103.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1103.c549Cert C549NLI1103.ctxC
      C549NLI1103.sStepC C549NLI1103.preC C549NLI1103.hstepC
      C549NLI1103.c549Check
      (hpre610_of_preC C549NLI1103.piLit C549NLI1103.preC fun _ => rfl)
      C549NLI1103.piSJet rfl (fun _ _ => rfl) ⟨(1024180702319 : Int), 15624999999⟩ ⟨(65547564948417 : Int), 999999999999⟩ ⟨(8504657429 : Int), 156249999⟩ ⟨(37517871047951 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1103.leaf_pos x hmem

/-- Leaf `1104` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1104.ctxC.D := hx
  have hsrc : (pnodes ⟨(66887624031983 : Int), 999999999999⟩ ⟨(4180476501999 : Int), 62499999999⟩ ⟨(53284627770181 : Int), 999999999999⟩ ⟨(7815789749399 : Int), 99999999999⟩).map PNode6.src = C549NLI1104.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1104.c549Cert C549NLI1104.ctxC
      C549NLI1104.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1104.c549Cert C549NLI1104.ctxC
      C549NLI1104.sStepC C549NLI1104.preC C549NLI1104.hstepC
      C549NLI1104.c549Check
      (hpre610_of_preC C549NLI1104.piLit C549NLI1104.preC fun _ => rfl)
      C549NLI1104.piSJet rfl (fun _ _ => rfl) ⟨(66887624031983 : Int), 999999999999⟩ ⟨(4180476501999 : Int), 62499999999⟩ ⟨(53284627770181 : Int), 999999999999⟩ ⟨(7815789749399 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1104.leaf_pos x hmem

/-- Leaf `1105` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1105.ctxC.D := hx
  have hsrc : (pnodes ⟨(64970562359273 : Int), 999999999999⟩ ⟨(32485281179637 : Int), 499999999999⟩ ⟨(51665782532253 : Int), 999999999999⟩ ⟨(15196045356461 : Int), 199999999999⟩).map PNode6.src = C549NLI1105.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1105.c549Cert C549NLI1105.ctxC
      C549NLI1105.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1105.c549Cert C549NLI1105.ctxC
      C549NLI1105.sStepC C549NLI1105.preC C549NLI1105.hstepC
      C549NLI1105.c549Check
      (hpre610_of_preC C549NLI1105.piLit C549NLI1105.preC fun _ => rfl)
      C549NLI1105.piSJet rfl (fun _ _ => rfl) ⟨(64970562359273 : Int), 999999999999⟩ ⟨(32485281179637 : Int), 499999999999⟩ ⟨(51665782532253 : Int), 999999999999⟩ ⟨(15196045356461 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1105.leaf_pos x hmem

/-- Leaf `1106` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1106.ctxC.D := hx
  have hsrc : (pnodes ⟨(67324499981157 : Int), 999999999999⟩ ⟨(33662249990579 : Int), 499999999999⟩ ⟨(2695521575229 : Int), 49999999999⟩ ⟨(78478289803077 : Int), 999999999999⟩).map PNode6.src = C549NLI1106.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1106.c549Cert C549NLI1106.ctxC
      C549NLI1106.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1106.c549Cert C549NLI1106.ctxC
      C549NLI1106.sStepC C549NLI1106.preC C549NLI1106.hstepC
      C549NLI1106.c549Check
      (hpre610_of_preC C549NLI1106.piLit C549NLI1106.preC fun _ => rfl)
      C549NLI1106.piSJet rfl (fun _ _ => rfl) ⟨(67324499981157 : Int), 999999999999⟩ ⟨(33662249990579 : Int), 499999999999⟩ ⟨(2695521575229 : Int), 49999999999⟩ ⟨(78478289803077 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1106.leaf_pos x hmem

/-- Leaf `1107` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1107.ctxC.D := hx
  have hsrc : (pnodes ⟨(66807829605307 : Int), 999999999999⟩ ⟨(16701957401327 : Int), 249999999999⟩ ⟨(53270083302031 : Int), 999999999999⟩ ⟨(39015607191669 : Int), 499999999999⟩).map PNode6.src = C549NLI1107.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1107.c549Cert C549NLI1107.ctxC
      C549NLI1107.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1107.c549Cert C549NLI1107.ctxC
      C549NLI1107.sStepC C549NLI1107.preC C549NLI1107.hstepC
      C549NLI1107.c549Check
      (hpre610_of_preC C549NLI1107.piLit C549NLI1107.preC fun _ => rfl)
      C549NLI1107.piSJet rfl (fun _ _ => rfl) ⟨(66807829605307 : Int), 999999999999⟩ ⟨(16701957401327 : Int), 249999999999⟩ ⟨(53270083302031 : Int), 999999999999⟩ ⟨(39015607191669 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1107.leaf_pos x hmem

/-- Leaf `1108` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1108.ctxC.D := hx
  have hsrc : (pnodes ⟨(69381480144563 : Int), 999999999999⟩ ⟨(17345370036141 : Int), 249999999999⟩ ⟨(55738296002569 : Int), 999999999999⟩ ⟨(4037580318963 : Int), 49999999999⟩).map PNode6.src = C549NLI1108.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1108.c549Cert C549NLI1108.ctxC
      C549NLI1108.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1108.c549Cert C549NLI1108.ctxC
      C549NLI1108.sStepC C549NLI1108.preC C549NLI1108.hstepC
      C549NLI1108.c549Check
      (hpre610_of_preC C549NLI1108.piLit C549NLI1108.preC fun _ => rfl)
      C549NLI1108.piSJet rfl (fun _ _ => rfl) ⟨(69381480144563 : Int), 999999999999⟩ ⟨(17345370036141 : Int), 249999999999⟩ ⟨(55738296002569 : Int), 999999999999⟩ ⟨(4037580318963 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1108.leaf_pos x hmem

/-- Leaf `1109` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1109.ctxC.D := hx
  have hsrc : (pnodes ⟨(32526305221129 : Int), 499999999999⟩ ⟨(65052610442259 : Int), 999999999999⟩ ⟨(10345892328057 : Int), 199999999999⟩ ⟨(76077243963691 : Int), 999999999999⟩).map PNode6.src = C549NLI1109.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1109.c549Cert C549NLI1109.ctxC
      C549NLI1109.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1109.c549Cert C549NLI1109.ctxC
      C549NLI1109.sStepC C549NLI1109.preC C549NLI1109.hstepC
      C549NLI1109.c549Check
      (hpre610_of_preC C549NLI1109.piLit C549NLI1109.preC fun _ => rfl)
      C549NLI1109.piSJet rfl (fun _ _ => rfl) ⟨(32526305221129 : Int), 499999999999⟩ ⟨(65052610442259 : Int), 999999999999⟩ ⟨(10345892328057 : Int), 199999999999⟩ ⟨(76077243963691 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1109.leaf_pos x hmem

/-- Leaf `1110` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1110.ctxC.D := hx
  have hsrc : (pnodes ⟨(33614360818343 : Int), 499999999999⟩ ⟨(67228721636687 : Int), 999999999999⟩ ⟨(53706845162969 : Int), 999999999999⟩ ⟨(78453660261629 : Int), 999999999999⟩).map PNode6.src = C549NLI1110.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1110.c549Cert C549NLI1110.ctxC
      C549NLI1110.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1110.c549Cert C549NLI1110.ctxC
      C549NLI1110.sStepC C549NLI1110.preC C549NLI1110.hstepC
      C549NLI1110.c549Check
      (hpre610_of_preC C549NLI1110.piLit C549NLI1110.preC fun _ => rfl)
      C549NLI1110.piSJet rfl (fun _ _ => rfl) ⟨(33614360818343 : Int), 499999999999⟩ ⟨(67228721636687 : Int), 999999999999⟩ ⟨(53706845162969 : Int), 999999999999⟩ ⟨(78453660261629 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1110.leaf_pos x hmem

/-- Leaf `1111` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1111.ctxC.D := hx
  have hsrc : (pnodes ⟨(13374206691847 : Int), 199999999999⟩ ⟨(16717758364809 : Int), 249999999999⟩ ⟨(13321436602747 : Int), 249999999999⟩ ⟨(78128736462561 : Int), 999999999999⟩).map PNode6.src = C549NLI1111.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1111.c549Cert C549NLI1111.ctxC
      C549NLI1111.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1111.c549Cert C549NLI1111.ctxC
      C549NLI1111.sStepC C549NLI1111.preC C549NLI1111.hstepC
      C549NLI1111.c549Check
      (hpre610_of_preC C549NLI1111.piLit C549NLI1111.preC fun _ => rfl)
      C549NLI1111.piSJet rfl (fun _ _ => rfl) ⟨(13374206691847 : Int), 199999999999⟩ ⟨(16717758364809 : Int), 249999999999⟩ ⟨(13321436602747 : Int), 249999999999⟩ ⟨(78128736462561 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1111.leaf_pos x hmem

/-- Leaf `1112` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1112.ctxC.D := hx
  have hsrc : (pnodes ⟨(69304557101091 : Int), 999999999999⟩ ⟨(17326139275273 : Int), 249999999999⟩ ⟨(27802262829401 : Int), 499999999999⟩ ⟨(80711709164263 : Int), 999999999999⟩).map PNode6.src = C549NLI1112.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1112.c549Cert C549NLI1112.ctxC
      C549NLI1112.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1112.c549Cert C549NLI1112.ctxC
      C549NLI1112.sStepC C549NLI1112.preC C549NLI1112.hstepC
      C549NLI1112.c549Check
      (hpre610_of_preC C549NLI1112.piLit C549NLI1112.preC fun _ => rfl)
      C549NLI1112.piSJet rfl (fun _ _ => rfl) ⟨(69304557101091 : Int), 999999999999⟩ ⟨(17326139275273 : Int), 249999999999⟩ ⟨(27802262829401 : Int), 499999999999⟩ ⟨(80711709164263 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1112.leaf_pos x hmem

/-- Leaf `1113` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1113.ctxC.D := hx
  have hsrc : (pnodes ⟨(2104920426789 : Int), 31249999999⟩ ⟨(67357453657249 : Int), 999999999999⟩ ⟨(26996899682789 : Int), 499999999999⟩ ⟨(78477530264697 : Int), 999999999999⟩).map PNode6.src = C549NLI1113.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1113.c549Cert C549NLI1113.ctxC
      C549NLI1113.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1113.c549Cert C549NLI1113.ctxC
      C549NLI1113.sStepC C549NLI1113.preC C549NLI1113.hstepC
      C549NLI1113.c549Check
      (hpre610_of_preC C549NLI1113.piLit C549NLI1113.preC fun _ => rfl)
      C549NLI1113.piSJet rfl (fun _ _ => rfl) ⟨(2104920426789 : Int), 31249999999⟩ ⟨(67357453657249 : Int), 999999999999⟩ ⟨(26996899682789 : Int), 499999999999⟩ ⟨(78477530264697 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1113.leaf_pos x hmem

/-- Leaf `1114` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1114.ctxC.D := hx
  have hsrc : (pnodes ⟨(34839267665359 : Int), 499999999999⟩ ⟨(69678535330719 : Int), 999999999999⟩ ⟨(56125482725699 : Int), 999999999999⟩ ⟨(16198921890639 : Int), 199999999999⟩).map PNode6.src = C549NLI1114.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1114.c549Cert C549NLI1114.ctxC
      C549NLI1114.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1114.c549Cert C549NLI1114.ctxC
      C549NLI1114.sStepC C549NLI1114.preC C549NLI1114.hstepC
      C549NLI1114.c549Check
      (hpre610_of_preC C549NLI1114.piLit C549NLI1114.preC fun _ => rfl)
      C549NLI1114.piSJet rfl (fun _ _ => rfl) ⟨(34839267665359 : Int), 499999999999⟩ ⟨(69678535330719 : Int), 999999999999⟩ ⟨(56125482725699 : Int), 999999999999⟩ ⟨(16198921890639 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1114.leaf_pos x hmem

/-- Leaf `1115` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1115.ctxC.D := hx
  have hsrc : (pnodes ⟨(13879494111513 : Int), 199999999999⟩ ⟨(34698735278783 : Int), 499999999999⟩ ⟨(27889581929077 : Int), 499999999999⟩ ⟨(80750868223577 : Int), 999999999999⟩).map PNode6.src = C549NLI1115.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1115.c549Cert C549NLI1115.ctxC
      C549NLI1115.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1115.c549Cert C549NLI1115.ctxC
      C549NLI1115.sStepC C549NLI1115.preC C549NLI1115.hstepC
      C549NLI1115.c549Check
      (hpre610_of_preC C549NLI1115.piLit C549NLI1115.preC fun _ => rfl)
      C549NLI1115.piSJet rfl (fun _ _ => rfl) ⟨(13879494111513 : Int), 199999999999⟩ ⟨(34698735278783 : Int), 499999999999⟩ ⟨(27889581929077 : Int), 499999999999⟩ ⟨(80750868223577 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1115.leaf_pos x hmem

/-- Leaf `1116` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1116.ctxC.D := hx
  have hsrc : (pnodes ⟨(35977799661581 : Int), 499999999999⟩ ⟨(71955599323163 : Int), 999999999999⟩ ⟨(29106574266191 : Int), 499999999999⟩ ⟨(83465237589417 : Int), 999999999999⟩).map PNode6.src = C549NLI1116.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1116.c549Cert C549NLI1116.ctxC
      C549NLI1116.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1116.c549Cert C549NLI1116.ctxC
      C549NLI1116.sStepC C549NLI1116.preC C549NLI1116.hstepC
      C549NLI1116.c549Check
      (hpre610_of_preC C549NLI1116.piLit C549NLI1116.preC fun _ => rfl)
      C549NLI1116.piSJet rfl (fun _ _ => rfl) ⟨(35977799661581 : Int), 499999999999⟩ ⟨(71955599323163 : Int), 999999999999⟩ ⟨(29106574266191 : Int), 499999999999⟩ ⟨(83465237589417 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1116.leaf_pos x hmem

/-- Leaf `1117` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1117.ctxC.D := hx
  have hsrc : (pnodes ⟨(32786477718559 : Int), 499999999999⟩ ⟨(65572955437119 : Int), 999999999999⟩ ⟨(54107270238353 : Int), 999999999999⟩ ⟨(602502954117 : Int), 7999999999⟩).map PNode6.src = C549NLI1117.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1117.c549Cert C549NLI1117.ctxC
      C549NLI1117.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1117.c549Cert C549NLI1117.ctxC
      C549NLI1117.sStepC C549NLI1117.preC C549NLI1117.hstepC
      C549NLI1117.c549Check
      (hpre610_of_preC C549NLI1117.piLit C549NLI1117.preC fun _ => rfl)
      C549NLI1117.piSJet rfl (fun _ _ => rfl) ⟨(32786477718559 : Int), 499999999999⟩ ⟨(65572955437119 : Int), 999999999999⟩ ⟨(54107270238353 : Int), 999999999999⟩ ⟨(602502954117 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1117.leaf_pos x hmem

/-- Leaf `1118` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1118.ctxC.D := hx
  have hsrc : (pnodes ⟨(34037112801031 : Int), 499999999999⟩ ⟨(68074225602063 : Int), 999999999999⟩ ⟨(7076998198021 : Int), 124999999999⟩ ⟨(9733022525607 : Int), 124999999999⟩).map PNode6.src = C549NLI1118.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1118.c549Cert C549NLI1118.ctxC
      C549NLI1118.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1118.c549Cert C549NLI1118.ctxC
      C549NLI1118.sStepC C549NLI1118.preC C549NLI1118.hstepC
      C549NLI1118.c549Check
      (hpre610_of_preC C549NLI1118.piLit C549NLI1118.preC fun _ => rfl)
      C549NLI1118.piSJet rfl (fun _ _ => rfl) ⟨(34037112801031 : Int), 499999999999⟩ ⟨(68074225602063 : Int), 999999999999⟩ ⟨(7076998198021 : Int), 124999999999⟩ ⟨(9733022525607 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1118.leaf_pos x hmem

/-- Leaf `1119` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1119.ctxC.D := hx
  have hsrc : (pnodes ⟨(69485116649299 : Int), 999999999999⟩ ⟨(694851166493 : Int), 9999999999⟩ ⟨(11081613673621 : Int), 199999999999⟩ ⟨(40578038491433 : Int), 499999999999⟩).map PNode6.src = C549NLI1119.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1119.c549Cert C549NLI1119.ctxC
      C549NLI1119.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1119.c549Cert C549NLI1119.ctxC
      C549NLI1119.sStepC C549NLI1119.preC C549NLI1119.hstepC
      C549NLI1119.c549Check
      (hpre610_of_preC C549NLI1119.piLit C549NLI1119.preC fun _ => rfl)
      C549NLI1119.piSJet rfl (fun _ _ => rfl) ⟨(69485116649299 : Int), 999999999999⟩ ⟨(694851166493 : Int), 9999999999⟩ ⟨(11081613673621 : Int), 199999999999⟩ ⟨(40578038491433 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1119.leaf_pos x hmem

/-- Leaf `1120` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1120.ctxC.D := hx
  have hsrc : (pnodes ⟨(33419190484009 : Int), 499999999999⟩ ⟨(66838380968019 : Int), 999999999999⟩ ⟨(6886928300349 : Int), 124999999999⟩ ⟨(76806460212319 : Int), 999999999999⟩).map PNode6.src = C549NLI1120.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1120.c549Cert C549NLI1120.ctxC
      C549NLI1120.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1120.c549Cert C549NLI1120.ctxC
      C549NLI1120.sStepC C549NLI1120.preC C549NLI1120.hstepC
      C549NLI1120.c549Check
      (hpre610_of_preC C549NLI1120.piLit C549NLI1120.preC fun _ => rfl)
      C549NLI1120.piSJet rfl (fun _ _ => rfl) ⟨(33419190484009 : Int), 499999999999⟩ ⟨(66838380968019 : Int), 999999999999⟩ ⟨(6886928300349 : Int), 124999999999⟩ ⟨(76806460212319 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1120.leaf_pos x hmem

/-- Leaf `1121` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1121.ctxC.D := hx
  have hsrc : (pnodes ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩).map PNode6.src = C549NLI1121.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1121.c549Cert C549NLI1121.ctxC
      C549NLI1121.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1121.c549Cert C549NLI1121.ctxC
      C549NLI1121.sStepC C549NLI1121.preC C549NLI1121.hstepC
      C549NLI1121.c549Check
      (hpre610_of_preC C549NLI1121.piLit C549NLI1121.preC fun _ => rfl)
      C549NLI1121.piSJet rfl (fun _ _ => rfl) ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1121.leaf_pos x hmem

/-- Leaf `1122` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1122.ctxC.D := hx
  have hsrc : (pnodes ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩).map PNode6.src = C549NLI1122.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1122.c549Cert C549NLI1122.ctxC
      C549NLI1122.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1122.c549Cert C549NLI1122.ctxC
      C549NLI1122.sStepC C549NLI1122.preC C549NLI1122.hstepC
      C549NLI1122.c549Check
      (hpre610_of_preC C549NLI1122.piLit C549NLI1122.preC fun _ => rfl)
      C549NLI1122.piSJet rfl (fun _ _ => rfl) ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1122.leaf_pos x hmem

/-- Leaf `1123` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1123.ctxC.D := hx
  have hsrc : (pnodes ⟨(18145711881487 : Int), 249999999999⟩ ⟨(72582847525949 : Int), 999999999999⟩ ⟨(15227490637879 : Int), 249999999999⟩ ⟨(82622732779321 : Int), 999999999999⟩).map PNode6.src = C549NLI1123.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1123.c549Cert C549NLI1123.ctxC
      C549NLI1123.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1123.c549Cert C549NLI1123.ctxC
      C549NLI1123.sStepC C549NLI1123.preC C549NLI1123.hstepC
      C549NLI1123.c549Check
      (hpre610_of_preC C549NLI1123.piLit C549NLI1123.preC fun _ => rfl)
      C549NLI1123.piSJet rfl (fun _ _ => rfl) ⟨(18145711881487 : Int), 249999999999⟩ ⟨(72582847525949 : Int), 999999999999⟩ ⟨(15227490637879 : Int), 249999999999⟩ ⟨(82622732779321 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1123.leaf_pos x hmem

/-- Leaf `1124` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1124.ctxC.D := hx
  have hsrc : (pnodes ⟨(13876468593997 : Int), 199999999999⟩ ⟨(34691171484993 : Int), 499999999999⟩ ⟨(55394081440919 : Int), 999999999999⟩ ⟨(20247399174533 : Int), 249999999999⟩).map PNode6.src = C549NLI1124.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1124.c549Cert C549NLI1124.ctxC
      C549NLI1124.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1124.c549Cert C549NLI1124.ctxC
      C549NLI1124.sStepC C549NLI1124.preC C549NLI1124.hstepC
      C549NLI1124.c549Check
      (hpre610_of_preC C549NLI1124.piLit C549NLI1124.preC fun _ => rfl)
      C549NLI1124.piSJet rfl (fun _ _ => rfl) ⟨(13876468593997 : Int), 199999999999⟩ ⟨(34691171484993 : Int), 499999999999⟩ ⟨(55394081440919 : Int), 999999999999⟩ ⟨(20247399174533 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1124.leaf_pos x hmem

/-- Leaf `1125` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1125.ctxC.D := hx
  have hsrc : (pnodes ⟨(14408031373529 : Int), 199999999999⟩ ⟨(36020078433823 : Int), 499999999999⟩ ⟨(57915229456491 : Int), 999999999999⟩ ⟨(41908813512291 : Int), 499999999999⟩).map PNode6.src = C549NLI1125.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1125.c549Cert C549NLI1125.ctxC
      C549NLI1125.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1125.c549Cert C549NLI1125.ctxC
      C549NLI1125.sStepC C549NLI1125.preC C549NLI1125.hstepC
      C549NLI1125.c549Check
      (hpre610_of_preC C549NLI1125.piLit C549NLI1125.preC fun _ => rfl)
      C549NLI1125.piSJet rfl (fun _ _ => rfl) ⟨(14408031373529 : Int), 199999999999⟩ ⟨(36020078433823 : Int), 499999999999⟩ ⟨(57915229456491 : Int), 999999999999⟩ ⟨(41908813512291 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1125.leaf_pos x hmem

/-- Leaf `1126` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1126.ctxC.D := hx
  have hsrc : (pnodes ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩).map PNode6.src = C549NLI1126.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1126.c549Cert C549NLI1126.ctxC
      C549NLI1126.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1126.c549Cert C549NLI1126.ctxC
      C549NLI1126.sStepC C549NLI1126.preC C549NLI1126.hstepC
      C549NLI1126.c549Check
      (hpre610_of_preC C549NLI1126.piLit C549NLI1126.preC fun _ => rfl)
      C549NLI1126.piSJet rfl (fun _ _ => rfl) ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1126.leaf_pos x hmem

/-- Leaf `1127` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1127.ctxC.D := hx
  have hsrc : (pnodes ⟨(72436859384433 : Int), 999999999999⟩ ⟨(36218429692217 : Int), 499999999999⟩ ⟨(12154293779629 : Int), 199999999999⟩ ⟨(1288567685611 : Int), 15624999999⟩).map PNode6.src = C549NLI1127.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1127.c549Cert C549NLI1127.ctxC
      C549NLI1127.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1127.c549Cert C549NLI1127.ctxC
      C549NLI1127.sStepC C549NLI1127.preC C549NLI1127.hstepC
      C549NLI1127.c549Check
      (hpre610_of_preC C549NLI1127.piLit C549NLI1127.preC fun _ => rfl)
      C549NLI1127.piSJet rfl (fun _ _ => rfl) ⟨(72436859384433 : Int), 999999999999⟩ ⟨(36218429692217 : Int), 499999999999⟩ ⟨(12154293779629 : Int), 199999999999⟩ ⟨(1288567685611 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1127.leaf_pos x hmem

/-- Leaf `1128` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1128.ctxC.D := hx
  have hsrc : (pnodes ⟨(74054004626439 : Int), 999999999999⟩ ⟨(1851350115661 : Int), 24999999999⟩ ⟨(59636327109997 : Int), 999999999999⟩ ⟨(43045033660269 : Int), 499999999999⟩).map PNode6.src = C549NLI1128.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1128.c549Cert C549NLI1128.ctxC
      C549NLI1128.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1128.c549Cert C549NLI1128.ctxC
      C549NLI1128.sStepC C549NLI1128.preC C549NLI1128.hstepC
      C549NLI1128.c549Check
      (hpre610_of_preC C549NLI1128.piLit C549NLI1128.preC fun _ => rfl)
      C549NLI1128.piSJet rfl (fun _ _ => rfl) ⟨(74054004626439 : Int), 999999999999⟩ ⟨(1851350115661 : Int), 24999999999⟩ ⟨(59636327109997 : Int), 999999999999⟩ ⟨(43045033660269 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1128.leaf_pos x hmem

/-- Leaf `1129` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1129.ctxC.D := hx
  have hsrc : (pnodes ⟨(34716022071003 : Int), 499999999999⟩ ⟨(69432044142007 : Int), 999999999999⟩ ⟨(2216537880617 : Int), 39999999999⟩ ⟨(40530751896997 : Int), 499999999999⟩).map PNode6.src = C549NLI1129.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1129.c549Cert C549NLI1129.ctxC
      C549NLI1129.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1129.c549Cert C549NLI1129.ctxC
      C549NLI1129.sStepC C549NLI1129.preC C549NLI1129.hstepC
      C549NLI1129.c549Check
      (hpre610_of_preC C549NLI1129.piLit C549NLI1129.preC fun _ => rfl)
      C549NLI1129.piSJet rfl (fun _ _ => rfl) ⟨(34716022071003 : Int), 499999999999⟩ ⟨(69432044142007 : Int), 999999999999⟩ ⟨(2216537880617 : Int), 39999999999⟩ ⟨(40530751896997 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1129.leaf_pos x hmem

/-- Leaf `1130` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1130.ctxC.D := hx
  have hsrc : (pnodes ⟨(35987593011709 : Int), 499999999999⟩ ⟨(71975186023419 : Int), 999999999999⟩ ⟨(57814342620501 : Int), 999999999999⟩ ⟨(41887816228501 : Int), 499999999999⟩).map PNode6.src = C549NLI1130.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1130.c549Cert C549NLI1130.ctxC
      C549NLI1130.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1130.c549Cert C549NLI1130.ctxC
      C549NLI1130.sStepC C549NLI1130.preC C549NLI1130.hstepC
      C549NLI1130.c549Check
      (hpre610_of_preC C549NLI1130.piLit C549NLI1130.preC fun _ => rfl)
      C549NLI1130.piSJet rfl (fun _ _ => rfl) ⟨(35987593011709 : Int), 499999999999⟩ ⟨(71975186023419 : Int), 999999999999⟩ ⟨(57814342620501 : Int), 999999999999⟩ ⟨(41887816228501 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1130.leaf_pos x hmem

/-- Leaf `1131` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1131.ctxC.D := hx
  have hsrc : (pnodes ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩).map PNode6.src = C549NLI1131.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1131.c549Cert C549NLI1131.ctxC
      C549NLI1131.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1131.c549Cert C549NLI1131.ctxC
      C549NLI1131.sStepC C549NLI1131.preC C549NLI1131.hstepC
      C549NLI1131.c549Check
      (hpre610_of_preC C549NLI1131.piLit C549NLI1131.preC fun _ => rfl)
      C549NLI1131.piSJet rfl (fun _ _ => rfl) ⟨(3482929357093 : Int), 49999999999⟩ ⟨(69658587141861 : Int), 999999999999⟩ ⟨(11592106969691 : Int), 199999999999⟩ ⟨(79656851088161 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1131.leaf_pos x hmem

/-- Leaf `1132` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1132.ctxC.D := hx
  have hsrc : (pnodes ⟨(72515098512443 : Int), 999999999999⟩ ⟨(18128774628111 : Int), 249999999999⟩ ⟨(60833133662493 : Int), 999999999999⟩ ⟨(82560334745809 : Int), 999999999999⟩).map PNode6.src = C549NLI1132.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1132.c549Cert C549NLI1132.ctxC
      C549NLI1132.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1132.c549Cert C549NLI1132.ctxC
      C549NLI1132.sStepC C549NLI1132.preC C549NLI1132.hstepC
      C549NLI1132.c549Check
      (hpre610_of_preC C549NLI1132.piLit C549NLI1132.preC fun _ => rfl)
      C549NLI1132.piSJet rfl (fun _ _ => rfl) ⟨(72515098512443 : Int), 999999999999⟩ ⟨(18128774628111 : Int), 249999999999⟩ ⟨(60833133662493 : Int), 999999999999⟩ ⟨(82560334745809 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1132.leaf_pos x hmem

/-- Leaf `1133` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1133.ctxC.D := hx
  have hsrc : (pnodes ⟨(370037037453 : Int), 4999999999⟩ ⟨(74007407490601 : Int), 999999999999⟩ ⟨(14898107802309 : Int), 249999999999⟩ ⟨(43020154781021 : Int), 499999999999⟩).map PNode6.src = C549NLI1133.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1133.c549Cert C549NLI1133.ctxC
      C549NLI1133.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1133.c549Cert C549NLI1133.ctxC
      C549NLI1133.sStepC C549NLI1133.preC C549NLI1133.hstepC
      C549NLI1133.c549Check
      (hpre610_of_preC C549NLI1133.piLit C549NLI1133.preC fun _ => rfl)
      C549NLI1133.piSJet rfl (fun _ _ => rfl) ⟨(370037037453 : Int), 4999999999⟩ ⟨(74007407490601 : Int), 999999999999⟩ ⟨(14898107802309 : Int), 249999999999⟩ ⟨(43020154781021 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1133.leaf_pos x hmem

/-- Leaf `1134` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1134.ctxC.D := hx
  have hsrc : (pnodes ⟨(18022827337061 : Int), 249999999999⟩ ⟨(14418261869649 : Int), 199999999999⟩ ⟨(725542725851 : Int), 12499999999⟩ ⟨(4190845793531 : Int), 49999999999⟩).map PNode6.src = C549NLI1134.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1134.c549Cert C549NLI1134.ctxC
      C549NLI1134.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1134.c549Cert C549NLI1134.ctxC
      C549NLI1134.sStepC C549NLI1134.preC C549NLI1134.hstepC
      C549NLI1134.c549Check
      (hpre610_of_preC C549NLI1134.piLit C549NLI1134.preC fun _ => rfl)
      C549NLI1134.piSJet rfl (fun _ _ => rfl) ⟨(18022827337061 : Int), 249999999999⟩ ⟨(14418261869649 : Int), 199999999999⟩ ⟨(725542725851 : Int), 12499999999⟩ ⟨(4190845793531 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1134.leaf_pos x hmem

/-- Leaf `1135` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1135.ctxC.D := hx
  have hsrc : (pnodes ⟨(7473499429609 : Int), 99999999999⟩ ⟨(74734994296091 : Int), 999999999999⟩ ⟨(3026574512617 : Int), 49999999999⟩ ⟨(86640506881621 : Int), 999999999999⟩).map PNode6.src = C549NLI1135.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1135.c549Cert C549NLI1135.ctxC
      C549NLI1135.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1135.c549Cert C549NLI1135.ctxC
      C549NLI1135.sStepC C549NLI1135.preC C549NLI1135.hstepC
      C549NLI1135.c549Check
      (hpre610_of_preC C549NLI1135.piLit C549NLI1135.preC fun _ => rfl)
      C549NLI1135.piSJet rfl (fun _ _ => rfl) ⟨(7473499429609 : Int), 99999999999⟩ ⟨(74734994296091 : Int), 999999999999⟩ ⟨(3026574512617 : Int), 49999999999⟩ ⟨(86640506881621 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1135.leaf_pos x hmem

/-- Leaf `1136` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1136.ctxC.D := hx
  have hsrc : (pnodes ⟨(37043591627181 : Int), 499999999999⟩ ⟨(74087183254363 : Int), 999999999999⟩ ⟨(59718688480879 : Int), 999999999999⟩ ⟨(43045033660269 : Int), 499999999999⟩).map PNode6.src = C549NLI1136.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1136.c549Cert C549NLI1136.ctxC
      C549NLI1136.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1136.c549Cert C549NLI1136.ctxC
      C549NLI1136.sStepC C549NLI1136.preC C549NLI1136.hstepC
      C549NLI1136.c549Check
      (hpre610_of_preC C549NLI1136.piLit C549NLI1136.preC fun _ => rfl)
      C549NLI1136.piSJet rfl (fun _ _ => rfl) ⟨(37043591627181 : Int), 499999999999⟩ ⟨(74087183254363 : Int), 999999999999⟩ ⟨(59718688480879 : Int), 999999999999⟩ ⟨(43045033660269 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1136.leaf_pos x hmem

/-- Leaf `1137` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1137.ctxC.D := hx
  have hsrc : (pnodes ⟨(77007744141393 : Int), 999999999999⟩ ⟨(38503872070697 : Int), 499999999999⟩ ⟨(62566787515711 : Int), 999999999999⟩ ⟨(89139118323307 : Int), 999999999999⟩).map PNode6.src = C549NLI1137.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1137.c549Cert C549NLI1137.ctxC
      C549NLI1137.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1137.c549Cert C549NLI1137.ctxC
      C549NLI1137.sStepC C549NLI1137.preC C549NLI1137.hstepC
      C549NLI1137.c549Check
      (hpre610_of_preC C549NLI1137.piLit C549NLI1137.preC fun _ => rfl)
      C549NLI1137.piSJet rfl (fun _ _ => rfl) ⟨(77007744141393 : Int), 999999999999⟩ ⟨(38503872070697 : Int), 499999999999⟩ ⟨(62566787515711 : Int), 999999999999⟩ ⟨(89139118323307 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1137.leaf_pos x hmem

/-- Leaf `1138` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1138.ctxC.D := hx
  have hsrc : (pnodes ⟨(66028481025061 : Int), 999999999999⟩ ⟨(33014240512531 : Int), 499999999999⟩ ⟨(53300735700693 : Int), 999999999999⟩ ⟨(38335858496709 : Int), 499999999999⟩).map PNode6.src = C549NLI1138.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1138.c549Cert C549NLI1138.ctxC
      C549NLI1138.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1138.c549Cert C549NLI1138.ctxC
      C549NLI1138.sStepC C549NLI1138.preC C549NLI1138.hstepC
      C549NLI1138.c549Check
      (hpre610_of_preC C549NLI1138.piLit C549NLI1138.preC fun _ => rfl)
      C549NLI1138.piSJet rfl (fun _ _ => rfl) ⟨(66028481025061 : Int), 999999999999⟩ ⟨(33014240512531 : Int), 499999999999⟩ ⟨(53300735700693 : Int), 999999999999⟩ ⟨(38335858496709 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1138.leaf_pos x hmem

/-- Leaf `1139` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1139.ctxC.D := hx
  have hsrc : (pnodes ⟨(17157840767699 : Int), 249999999999⟩ ⟨(68631363070797 : Int), 999999999999⟩ ⟨(13953444560823 : Int), 249999999999⟩ ⟨(9925779371257 : Int), 124999999999⟩).map PNode6.src = C549NLI1139.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1139.c549Cert C549NLI1139.ctxC
      C549NLI1139.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1139.c549Cert C549NLI1139.ctxC
      C549NLI1139.sStepC C549NLI1139.preC C549NLI1139.hstepC
      C549NLI1139.c549Check
      (hpre610_of_preC C549NLI1139.piLit C549NLI1139.preC fun _ => rfl)
      C549NLI1139.piSJet rfl (fun _ _ => rfl) ⟨(17157840767699 : Int), 249999999999⟩ ⟨(68631363070797 : Int), 999999999999⟩ ⟨(13953444560823 : Int), 249999999999⟩ ⟨(9925779371257 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1139.leaf_pos x hmem

/-- Leaf `1140` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1140.ctxC.D := hx
  have hsrc : (pnodes ⟨(68124604922263 : Int), 999999999999⟩ ⟨(8515575615283 : Int), 124999999999⟩ ⟨(55195516047833 : Int), 999999999999⟩ ⟨(9870551687851 : Int), 124999999999⟩).map PNode6.src = C549NLI1140.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1140.c549Cert C549NLI1140.ctxC
      C549NLI1140.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1140.c549Cert C549NLI1140.ctxC
      C549NLI1140.sStepC C549NLI1140.preC C549NLI1140.hstepC
      C549NLI1140.c549Check
      (hpre610_of_preC C549NLI1140.piLit C549NLI1140.preC fun _ => rfl)
      C549NLI1140.piSJet rfl (fun _ _ => rfl) ⟨(68124604922263 : Int), 999999999999⟩ ⟨(8515575615283 : Int), 124999999999⟩ ⟨(55195516047833 : Int), 999999999999⟩ ⟨(9870551687851 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1140.leaf_pos x hmem

/-- Leaf `1141` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1141.ctxC.D := hx
  have hsrc : (pnodes ⟨(35431900603087 : Int), 499999999999⟩ ⟨(2834552048247 : Int), 39999999999⟩ ⟨(904305916867 : Int), 15624999999⟩ ⟨(81815487747069 : Int), 999999999999⟩).map PNode6.src = C549NLI1141.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1141.c549Cert C549NLI1141.ctxC
      C549NLI1141.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1141.c549Cert C549NLI1141.ctxC
      C549NLI1141.sStepC C549NLI1141.preC C549NLI1141.hstepC
      C549NLI1141.c549Check
      (hpre610_of_preC C549NLI1141.piLit C549NLI1141.preC fun _ => rfl)
      C549NLI1141.piSJet rfl (fun _ _ => rfl) ⟨(35431900603087 : Int), 499999999999⟩ ⟨(2834552048247 : Int), 39999999999⟩ ⟨(904305916867 : Int), 15624999999⟩ ⟨(81815487747069 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1141.leaf_pos x hmem

/-- Leaf `1142` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1142.ctxC.D := hx
  have hsrc : (pnodes ⟨(67915687303013 : Int), 999999999999⟩ ⟨(33957843651507 : Int), 499999999999⟩ ⟨(13772646060717 : Int), 249999999999⟩ ⟨(39338621898399 : Int), 499999999999⟩).map PNode6.src = C549NLI1142.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1142.c549Cert C549NLI1142.ctxC
      C549NLI1142.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1142.c549Cert C549NLI1142.ctxC
      C549NLI1142.sStepC C549NLI1142.preC C549NLI1142.hstepC
      C549NLI1142.c549Check
      (hpre610_of_preC C549NLI1142.piLit C549NLI1142.preC fun _ => rfl)
      C549NLI1142.piSJet rfl (fun _ _ => rfl) ⟨(67915687303013 : Int), 999999999999⟩ ⟨(33957843651507 : Int), 499999999999⟩ ⟨(13772646060717 : Int), 249999999999⟩ ⟨(39338621898399 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1142.leaf_pos x hmem

/-- Leaf `1143` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1143.ctxC.D := hx
  have hsrc : (pnodes ⟨(70694380065813 : Int), 999999999999⟩ ⟨(35347190032907 : Int), 499999999999⟩ ⟨(14441557140323 : Int), 249999999999⟩ ⟨(40799673968011 : Int), 499999999999⟩).map PNode6.src = C549NLI1143.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1143.c549Cert C549NLI1143.ctxC
      C549NLI1143.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1143.c549Cert C549NLI1143.ctxC
      C549NLI1143.sStepC C549NLI1143.preC C549NLI1143.hstepC
      C549NLI1143.c549Check
      (hpre610_of_preC C549NLI1143.piLit C549NLI1143.preC fun _ => rfl)
      C549NLI1143.piSJet rfl (fun _ _ => rfl) ⟨(70694380065813 : Int), 999999999999⟩ ⟨(35347190032907 : Int), 499999999999⟩ ⟨(14441557140323 : Int), 249999999999⟩ ⟨(40799673968011 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1143.leaf_pos x hmem

/-- Leaf `1144` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1144.ctxC.D := hx
  have hsrc : (pnodes ⟨(14065768707967 : Int), 199999999999⟩ ⟨(17582210884959 : Int), 249999999999⟩ ⟨(28660511737339 : Int), 499999999999⟩ ⟨(8128094939847 : Int), 99999999999⟩).map PNode6.src = C549NLI1144.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1144.c549Cert C549NLI1144.ctxC
      C549NLI1144.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1144.c549Cert C549NLI1144.ctxC
      C549NLI1144.sStepC C549NLI1144.preC C549NLI1144.hstepC
      C549NLI1144.c549Check
      (hpre610_of_preC C549NLI1144.piLit C549NLI1144.preC fun _ => rfl)
      C549NLI1144.piSJet rfl (fun _ _ => rfl) ⟨(14065768707967 : Int), 199999999999⟩ ⟨(17582210884959 : Int), 249999999999⟩ ⟨(28660511737339 : Int), 499999999999⟩ ⟨(8128094939847 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1144.leaf_pos x hmem

/-- Leaf `1145` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1145.ctxC.D := hx
  have hsrc : (pnodes ⟨(73222359015499 : Int), 999999999999⟩ ⟨(146444718031 : Int), 1999999999⟩ ⟨(12027654528247 : Int), 199999999999⟩ ⟨(8429956039813 : Int), 99999999999⟩).map PNode6.src = C549NLI1145.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1145.c549Cert C549NLI1145.ctxC
      C549NLI1145.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1145.c549Cert C549NLI1145.ctxC
      C549NLI1145.sStepC C549NLI1145.preC C549NLI1145.hstepC
      C549NLI1145.c549Check
      (hpre610_of_preC C549NLI1145.piLit C549NLI1145.preC fun _ => rfl)
      C549NLI1145.piSJet rfl (fun _ _ => rfl) ⟨(73222359015499 : Int), 999999999999⟩ ⟨(146444718031 : Int), 1999999999⟩ ⟨(12027654528247 : Int), 199999999999⟩ ⟨(8429956039813 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1145.leaf_pos x hmem

/-- Leaf `1146` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1146.ctxC.D := hx
  have hsrc : (pnodes ⟨(68469501747699 : Int), 999999999999⟩ ⟨(684695017477 : Int), 9999999999⟩ ⟨(55662009285283 : Int), 999999999999⟩ ⟨(198082780383 : Int), 2499999999⟩).map PNode6.src = C549NLI1146.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1146.c549Cert C549NLI1146.ctxC
      C549NLI1146.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1146.c549Cert C549NLI1146.ctxC
      C549NLI1146.sStepC C549NLI1146.preC C549NLI1146.hstepC
      C549NLI1146.c549Check
      (hpre610_of_preC C549NLI1146.piLit C549NLI1146.preC fun _ => rfl)
      C549NLI1146.piSJet rfl (fun _ _ => rfl) ⟨(68469501747699 : Int), 999999999999⟩ ⟨(684695017477 : Int), 9999999999⟩ ⟨(55662009285283 : Int), 999999999999⟩ ⟨(198082780383 : Int), 2499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1146.leaf_pos x hmem

/-- Leaf `1147` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1147.ctxC.D := hx
  have hsrc : (pnodes ⟨(8882630543427 : Int), 124999999999⟩ ⟨(71061044347417 : Int), 999999999999⟩ ⟨(58144209981179 : Int), 999999999999⟩ ⟨(40983517702717 : Int), 499999999999⟩).map PNode6.src = C549NLI1147.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1147.c549Cert C549NLI1147.ctxC
      C549NLI1147.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1147.c549Cert C549NLI1147.ctxC
      C549NLI1147.sStepC C549NLI1147.preC C549NLI1147.hstepC
      C549NLI1147.c549Check
      (hpre610_of_preC C549NLI1147.piLit C549NLI1147.preC fun _ => rfl)
      C549NLI1147.piSJet rfl (fun _ _ => rfl) ⟨(8882630543427 : Int), 124999999999⟩ ⟨(71061044347417 : Int), 999999999999⟩ ⟨(58144209981179 : Int), 999999999999⟩ ⟨(40983517702717 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1147.leaf_pos x hmem

/-- Leaf `1148` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1148.ctxC.D := hx
  have hsrc : (pnodes ⟨(35392734627673 : Int), 499999999999⟩ ⟨(70785469255347 : Int), 999999999999⟩ ⟨(11559974551017 : Int), 199999999999⟩ ⟨(81733347079971 : Int), 999999999999⟩).map PNode6.src = C549NLI1148.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1148.c549Cert C549NLI1148.ctxC
      C549NLI1148.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1148.c549Cert C549NLI1148.ctxC
      C549NLI1148.sStepC C549NLI1148.preC C549NLI1148.hstepC
      C549NLI1148.c549Check
      (hpre610_of_preC C549NLI1148.piLit C549NLI1148.preC fun _ => rfl)
      C549NLI1148.piSJet rfl (fun _ _ => rfl) ⟨(35392734627673 : Int), 499999999999⟩ ⟨(70785469255347 : Int), 999999999999⟩ ⟨(11559974551017 : Int), 199999999999⟩ ⟨(81733347079971 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1148.leaf_pos x hmem

/-- Leaf `1149` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1149.ctxC.D := hx
  have hsrc : (pnodes ⟨(1838279275647 : Int), 24999999999⟩ ⟨(73531171025881 : Int), 999999999999⟩ ⟨(60468689574137 : Int), 999999999999⟩ ⟨(3384010356027 : Int), 39999999999⟩).map PNode6.src = C549NLI1149.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1149.c549Cert C549NLI1149.ctxC
      C549NLI1149.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1149.c549Cert C549NLI1149.ctxC
      C549NLI1149.sStepC C549NLI1149.preC C549NLI1149.hstepC
      C549NLI1149.c549Check
      (hpre610_of_preC C549NLI1149.piLit C549NLI1149.preC fun _ => rfl)
      C549NLI1149.piSJet rfl (fun _ _ => rfl) ⟨(1838279275647 : Int), 24999999999⟩ ⟨(73531171025881 : Int), 999999999999⟩ ⟨(60468689574137 : Int), 999999999999⟩ ⟨(3384010356027 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1149.leaf_pos x hmem

/-- Leaf `1150` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1150.ctxC.D := hx
  have hsrc : (pnodes ⟨(7060014572551 : Int), 99999999999⟩ ⟨(70600145725511 : Int), 999999999999⟩ ⟨(14423627970043 : Int), 249999999999⟩ ⟨(81486836064701 : Int), 999999999999⟩).map PNode6.src = C549NLI1150.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1150.c549Cert C549NLI1150.ctxC
      C549NLI1150.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1150.c549Cert C549NLI1150.ctxC
      C549NLI1150.sStepC C549NLI1150.preC C549NLI1150.hstepC
      C549NLI1150.c549Check
      (hpre610_of_preC C549NLI1150.piLit C549NLI1150.preC fun _ => rfl)
      C549NLI1150.piSJet rfl (fun _ _ => rfl) ⟨(7060014572551 : Int), 99999999999⟩ ⟨(70600145725511 : Int), 999999999999⟩ ⟨(14423627970043 : Int), 249999999999⟩ ⟨(81486836064701 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1150.leaf_pos x hmem

/-- Leaf `1151` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1151.ctxC.D := hx
  have hsrc : (pnodes ⟨(73383031394707 : Int), 999999999999⟩ ⟨(18345757848677 : Int), 249999999999⟩ ⟨(60358112045583 : Int), 999999999999⟩ ⟨(5276361237147 : Int), 62499999999⟩).map PNode6.src = C549NLI1151.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1151.c549Cert C549NLI1151.ctxC
      C549NLI1151.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1151.c549Cert C549NLI1151.ctxC
      C549NLI1151.sStepC C549NLI1151.preC C549NLI1151.hstepC
      C549NLI1151.c549Check
      (hpre610_of_preC C549NLI1151.piLit C549NLI1151.preC fun _ => rfl)
      C549NLI1151.piSJet rfl (fun _ _ => rfl) ⟨(73383031394707 : Int), 999999999999⟩ ⟨(18345757848677 : Int), 249999999999⟩ ⟨(60358112045583 : Int), 999999999999⟩ ⟨(5276361237147 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1151.leaf_pos x hmem

/-- Leaf `1152` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1152.ctxC.D := hx
  have hsrc : (pnodes ⟨(73176884749089 : Int), 999999999999⟩ ⟨(7317688474909 : Int), 99999999999⟩ ⟨(15025588143159 : Int), 249999999999⟩ ⟨(42123093839359 : Int), 499999999999⟩).map PNode6.src = C549NLI1152.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1152.c549Cert C549NLI1152.ctxC
      C549NLI1152.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1152.c549Cert C549NLI1152.ctxC
      C549NLI1152.sStepC C549NLI1152.preC C549NLI1152.hstepC
      C549NLI1152.c549Check
      (hpre610_of_preC C549NLI1152.piLit C549NLI1152.preC fun _ => rfl)
      C549NLI1152.piSJet rfl (fun _ _ => rfl) ⟨(73176884749089 : Int), 999999999999⟩ ⟨(7317688474909 : Int), 99999999999⟩ ⟨(15025588143159 : Int), 249999999999⟩ ⟨(42123093839359 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1152.leaf_pos x hmem

/-- Leaf `1153` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1153.ctxC.D := hx
  have hsrc : (pnodes ⟨(76093339277267 : Int), 999999999999⟩ ⟨(19023334819317 : Int), 249999999999⟩ ⟨(31464282285631 : Int), 499999999999⟩ ⟨(43647417809451 : Int), 499999999999⟩).map PNode6.src = C549NLI1153.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1153.c549Cert C549NLI1153.ctxC
      C549NLI1153.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1153.c549Cert C549NLI1153.ctxC
      C549NLI1153.sStepC C549NLI1153.preC C549NLI1153.hstepC
      C549NLI1153.c549Check
      (hpre610_of_preC C549NLI1153.piLit C549NLI1153.preC fun _ => rfl)
      C549NLI1153.piSJet rfl (fun _ _ => rfl) ⟨(76093339277267 : Int), 999999999999⟩ ⟨(19023334819317 : Int), 249999999999⟩ ⟨(31464282285631 : Int), 499999999999⟩ ⟨(43647417809451 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1153.leaf_pos x hmem

/-- Leaf `1154` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1154.ctxC.D := hx
  have hsrc : (pnodes ⟨(17679162867869 : Int), 249999999999⟩ ⟨(70716651471477 : Int), 999999999999⟩ ⟨(286827774679 : Int), 4999999999⟩ ⟨(40959988701123 : Int), 499999999999⟩).map PNode6.src = C549NLI1154.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1154.c549Cert C549NLI1154.ctxC
      C549NLI1154.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1154.c549Cert C549NLI1154.ctxC
      C549NLI1154.sStepC C549NLI1154.preC C549NLI1154.hstepC
      C549NLI1154.c549Check
      (hpre610_of_preC C549NLI1154.piLit C549NLI1154.preC fun _ => rfl)
      C549NLI1154.piSJet rfl (fun _ _ => rfl) ⟨(17679162867869 : Int), 249999999999⟩ ⟨(70716651471477 : Int), 999999999999⟩ ⟨(286827774679 : Int), 4999999999⟩ ⟨(40959988701123 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1154.leaf_pos x hmem

/-- Leaf `1155` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1155.ctxC.D := hx
  have hsrc : (pnodes ⟨(2946163282857 : Int), 39999999999⟩ ⟨(36827041035713 : Int), 499999999999⟩ ⟨(3764664684989 : Int), 62499999999⟩ ⟨(16996042319111 : Int), 199999999999⟩).map PNode6.src = C549NLI1155.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1155.c549Cert C549NLI1155.ctxC
      C549NLI1155.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1155.c549Cert C549NLI1155.ctxC
      C549NLI1155.sStepC C549NLI1155.preC C549NLI1155.hstepC
      C549NLI1155.c549Check
      (hpre610_of_preC C549NLI1155.piLit C549NLI1155.preC fun _ => rfl)
      C549NLI1155.piSJet rfl (fun _ _ => rfl) ⟨(2946163282857 : Int), 39999999999⟩ ⟨(36827041035713 : Int), 499999999999⟩ ⟨(3764664684989 : Int), 62499999999⟩ ⟨(16996042319111 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1155.leaf_pos x hmem

/-- Leaf `1156` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1156.ctxC.D := hx
  have hsrc : (pnodes ⟨(72767136779153 : Int), 999999999999⟩ ⟨(36383568389577 : Int), 499999999999⟩ ⟨(59150274779021 : Int), 999999999999⟩ ⟨(42105098811303 : Int), 499999999999⟩).map PNode6.src = C549NLI1156.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1156.c549Cert C549NLI1156.ctxC
      C549NLI1156.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1156.c549Cert C549NLI1156.ctxC
      C549NLI1156.sStepC C549NLI1156.preC C549NLI1156.hstepC
      C549NLI1156.c549Check
      (hpre610_of_preC C549NLI1156.piLit C549NLI1156.preC fun _ => rfl)
      C549NLI1156.piSJet rfl (fun _ _ => rfl) ⟨(72767136779153 : Int), 999999999999⟩ ⟨(36383568389577 : Int), 499999999999⟩ ⟨(59150274779021 : Int), 999999999999⟩ ⟨(42105098811303 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1156.leaf_pos x hmem

/-- Leaf `1157` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1157.ctxC.D := hx
  have hsrc : (pnodes ⟨(4742390816363 : Int), 62499999999⟩ ⟨(75878253061809 : Int), 999999999999⟩ ⟨(972682075823 : Int), 15624999999⟩ ⟨(10925708138187 : Int), 124999999999⟩).map PNode6.src = C549NLI1157.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1157.c549Cert C549NLI1157.ctxC
      C549NLI1157.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1157.c549Cert C549NLI1157.ctxC
      C549NLI1157.sStepC C549NLI1157.preC C549NLI1157.hstepC
      C549NLI1157.c549Check
      (hpre610_of_preC C549NLI1157.piLit C549NLI1157.preC fun _ => rfl)
      C549NLI1157.piSJet rfl (fun _ _ => rfl) ⟨(4742390816363 : Int), 62499999999⟩ ⟨(75878253061809 : Int), 999999999999⟩ ⟨(972682075823 : Int), 15624999999⟩ ⟨(10925708138187 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1157.leaf_pos x hmem

/-- Leaf `1158` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1158.ctxC.D := hx
  have hsrc : (pnodes ⟨(72999921919201 : Int), 999999999999⟩ ⟨(36499960959601 : Int), 499999999999⟩ ⟨(465352654673 : Int), 7812499999⟩ ⟨(84320645877783 : Int), 999999999999⟩).map PNode6.src = C549NLI1158.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1158.c549Cert C549NLI1158.ctxC
      C549NLI1158.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1158.c549Cert C549NLI1158.ctxC
      C549NLI1158.sStepC C549NLI1158.preC C549NLI1158.hstepC
      C549NLI1158.c549Check
      (hpre610_of_preC C549NLI1158.piLit C549NLI1158.preC fun _ => rfl)
      C549NLI1158.piSJet rfl (fun _ _ => rfl) ⟨(72999921919201 : Int), 999999999999⟩ ⟨(36499960959601 : Int), 499999999999⟩ ⟨(465352654673 : Int), 7812499999⟩ ⟨(84320645877783 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1158.leaf_pos x hmem

/-- Leaf `1159` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1159.ctxC.D := hx
  have hsrc : (pnodes ⟨(38034611117811 : Int), 499999999999⟩ ⟨(76069222235623 : Int), 999999999999⟩ ⟨(7818102147 : Int), 124999999⟩ ⟨(87528275359941 : Int), 999999999999⟩).map PNode6.src = C549NLI1159.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1159.c549Cert C549NLI1159.ctxC
      C549NLI1159.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1159.c549Cert C549NLI1159.ctxC
      C549NLI1159.sStepC C549NLI1159.preC C549NLI1159.hstepC
      C549NLI1159.c549Check
      (hpre610_of_preC C549NLI1159.piLit C549NLI1159.preC fun _ => rfl)
      C549NLI1159.piSJet rfl (fun _ _ => rfl) ⟨(38034611117811 : Int), 499999999999⟩ ⟨(76069222235623 : Int), 999999999999⟩ ⟨(7818102147 : Int), 124999999⟩ ⟨(87528275359941 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1159.leaf_pos x hmem

/-- Leaf `1160` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1160.ctxC.D := hx
  have hsrc : (pnodes ⟨(1508131252763 : Int), 19999999999⟩ ⟨(75406562638151 : Int), 999999999999⟩ ⟨(6175186500097 : Int), 99999999999⟩ ⟨(86942547390243 : Int), 999999999999⟩).map PNode6.src = C549NLI1160.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1160.c549Cert C549NLI1160.ctxC
      C549NLI1160.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1160.c549Cert C549NLI1160.ctxC
      C549NLI1160.sStepC C549NLI1160.preC C549NLI1160.hstepC
      C549NLI1160.c549Check
      (hpre610_of_preC C549NLI1160.piLit C549NLI1160.preC fun _ => rfl)
      C549NLI1160.piSJet rfl (fun _ _ => rfl) ⟨(1508131252763 : Int), 19999999999⟩ ⟨(75406562638151 : Int), 999999999999⟩ ⟨(6175186500097 : Int), 99999999999⟩ ⟨(86942547390243 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1160.leaf_pos x hmem

/-- Leaf `1161` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1161.ctxC.D := hx
  have hsrc : (pnodes ⟨(78626088179777 : Int), 999999999999⟩ ⟨(39313044089889 : Int), 499999999999⟩ ⟨(16228624646831 : Int), 249999999999⟩ ⟨(90278631791053 : Int), 999999999999⟩).map PNode6.src = C549NLI1161.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1161.c549Cert C549NLI1161.ctxC
      C549NLI1161.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1161.c549Cert C549NLI1161.ctxC
      C549NLI1161.sStepC C549NLI1161.preC C549NLI1161.hstepC
      C549NLI1161.c549Check
      (hpre610_of_preC C549NLI1161.piLit C549NLI1161.preC fun _ => rfl)
      C549NLI1161.piSJet rfl (fun _ _ => rfl) ⟨(78626088179777 : Int), 999999999999⟩ ⟨(39313044089889 : Int), 499999999999⟩ ⟨(16228624646831 : Int), 249999999999⟩ ⟨(90278631791053 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1161.leaf_pos x hmem

/-- Leaf `1162` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1162.ctxC.D := hx
  have hsrc : (pnodes ⟨(14680681722097 : Int), 199999999999⟩ ⟨(36701704305243 : Int), 499999999999⟩ ⟨(15000563119071 : Int), 249999999999⟩ ⟨(84710391859843 : Int), 999999999999⟩).map PNode6.src = C549NLI1162.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1162.c549Cert C549NLI1162.ctxC
      C549NLI1162.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1162.c549Cert C549NLI1162.ctxC
      C549NLI1162.sStepC C549NLI1162.preC C549NLI1162.hstepC
      C549NLI1162.c549Check
      (hpre610_of_preC C549NLI1162.piLit C549NLI1162.preC fun _ => rfl)
      C549NLI1162.piSJet rfl (fun _ _ => rfl) ⟨(14680681722097 : Int), 199999999999⟩ ⟨(36701704305243 : Int), 499999999999⟩ ⟨(15000563119071 : Int), 249999999999⟩ ⟨(84710391859843 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1162.leaf_pos x hmem

/-- Leaf `1163` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1163.ctxC.D := hx
  have hsrc : (pnodes ⟨(38175064933863 : Int), 499999999999⟩ ⟨(76350129867727 : Int), 999999999999⟩ ⟨(62862586155209 : Int), 999999999999⟩ ⟨(87789406670261 : Int), 999999999999⟩).map PNode6.src = C549NLI1163.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1163.c549Cert C549NLI1163.ctxC
      C549NLI1163.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1163.c549Cert C549NLI1163.ctxC
      C549NLI1163.sStepC C549NLI1163.preC C549NLI1163.hstepC
      C549NLI1163.c549Check
      (hpre610_of_preC C549NLI1163.piLit C549NLI1163.preC fun _ => rfl)
      C549NLI1163.piSJet rfl (fun _ _ => rfl) ⟨(38175064933863 : Int), 499999999999⟩ ⟨(76350129867727 : Int), 999999999999⟩ ⟨(62862586155209 : Int), 999999999999⟩ ⟨(87789406670261 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1163.leaf_pos x hmem

/-- Leaf `1164` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1164.ctxC.D := hx
  have hsrc : (pnodes ⟨(37858069420361 : Int), 499999999999⟩ ⟨(75716138840723 : Int), 999999999999⟩ ⟨(62100260025733 : Int), 999999999999⟩ ⟨(87232018586249 : Int), 999999999999⟩).map PNode6.src = C549NLI1164.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1164.c549Cert C549NLI1164.ctxC
      C549NLI1164.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1164.c549Cert C549NLI1164.ctxC
      C549NLI1164.sStepC C549NLI1164.preC C549NLI1164.hstepC
      C549NLI1164.c549Check
      (hpre610_of_preC C549NLI1164.piLit C549NLI1164.preC fun _ => rfl)
      C549NLI1164.piSJet rfl (fun _ _ => rfl) ⟨(37858069420361 : Int), 499999999999⟩ ⟨(75716138840723 : Int), 999999999999⟩ ⟨(62100260025733 : Int), 999999999999⟩ ⟨(87232018586249 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1164.leaf_pos x hmem

/-- Leaf `1165` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1165.ctxC.D := hx
  have hsrc : (pnodes ⟨(39425578054453 : Int), 499999999999⟩ ⟨(78851156108907 : Int), 999999999999⟩ ⟨(13028697615251 : Int), 199999999999⟩ ⟨(90505997595083 : Int), 999999999999⟩).map PNode6.src = C549NLI1165.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1165.c549Cert C549NLI1165.ctxC
      C549NLI1165.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1165.c549Cert C549NLI1165.ctxC
      C549NLI1165.sStepC C549NLI1165.preC C549NLI1165.hstepC
      C549NLI1165.c549Check
      (hpre610_of_preC C549NLI1165.piLit C549NLI1165.preC fun _ => rfl)
      C549NLI1165.piSJet rfl (fun _ _ => rfl) ⟨(39425578054453 : Int), 499999999999⟩ ⟨(78851156108907 : Int), 999999999999⟩ ⟨(13028697615251 : Int), 199999999999⟩ ⟨(90505997595083 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1165.leaf_pos x hmem

/-- Leaf `1166` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1166.ctxC.D := hx
  have hsrc : (pnodes ⟨(37961851000197 : Int), 499999999999⟩ ⟨(15184740400079 : Int), 199999999999⟩ ⟨(31217710186867 : Int), 499999999999⟩ ⟨(43676753924841 : Int), 499999999999⟩).map PNode6.src = C549NLI1166.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1166.c549Cert C549NLI1166.ctxC
      C549NLI1166.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1166.c549Cert C549NLI1166.ctxC
      C549NLI1166.sStepC C549NLI1166.preC C549NLI1166.hstepC
      C549NLI1166.c549Check
      (hpre610_of_preC C549NLI1166.piLit C549NLI1166.preC fun _ => rfl)
      C549NLI1166.piSJet rfl (fun _ _ => rfl) ⟨(37961851000197 : Int), 499999999999⟩ ⟨(15184740400079 : Int), 199999999999⟩ ⟨(31217710186867 : Int), 499999999999⟩ ⟨(43676753924841 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1166.leaf_pos x hmem

/-- Leaf `1167` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1167.ctxC.D := hx
  have hsrc : (pnodes ⟨(79019393460437 : Int), 999999999999⟩ ⟨(39509696730219 : Int), 499999999999⟩ ⟨(32713669800667 : Int), 499999999999⟩ ⟨(90594659436429 : Int), 999999999999⟩).map PNode6.src = C549NLI1167.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1167.c549Cert C549NLI1167.ctxC
      C549NLI1167.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1167.c549Cert C549NLI1167.ctxC
      C549NLI1167.sStepC C549NLI1167.preC C549NLI1167.hstepC
      C549NLI1167.c549Check
      (hpre610_of_preC C549NLI1167.piLit C549NLI1167.preC fun _ => rfl)
      C549NLI1167.piSJet rfl (fun _ _ => rfl) ⟨(79019393460437 : Int), 999999999999⟩ ⟨(39509696730219 : Int), 499999999999⟩ ⟨(32713669800667 : Int), 499999999999⟩ ⟨(90594659436429 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1167.leaf_pos x hmem

/-- Leaf `1168` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1168.ctxC.D := hx
  have hsrc : (pnodes ⟨(78532263296021 : Int), 999999999999⟩ ⟨(39266131648011 : Int), 499999999999⟩ ⟨(64843333920957 : Int), 999999999999⟩ ⟨(18033274580959 : Int), 199999999999⟩).map PNode6.src = C549NLI1168.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1168.c549Cert C549NLI1168.ctxC
      C549NLI1168.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1168.c549Cert C549NLI1168.ctxC
      C549NLI1168.sStepC C549NLI1168.preC C549NLI1168.hstepC
      C549NLI1168.c549Check
      (hpre610_of_preC C549NLI1168.piLit C549NLI1168.preC fun _ => rfl)
      C549NLI1168.piSJet rfl (fun _ _ => rfl) ⟨(78532263296021 : Int), 999999999999⟩ ⟨(39266131648011 : Int), 499999999999⟩ ⟨(64843333920957 : Int), 999999999999⟩ ⟨(18033274580959 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1168.leaf_pos x hmem

/-- Leaf `1169` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1169.ctxC.D := hx
  have hsrc : (pnodes ⟨(16358803867507 : Int), 199999999999⟩ ⟨(1278031552149 : Int), 15624999999⟩ ⟨(3401705718019 : Int), 49999999999⟩ ⟨(748411971341 : Int), 7999999999⟩).map PNode6.src = C549NLI1169.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1169.c549Cert C549NLI1169.ctxC
      C549NLI1169.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1169.c549Cert C549NLI1169.ctxC
      C549NLI1169.sStepC C549NLI1169.preC C549NLI1169.hstepC
      C549NLI1169.c549Check
      (hpre610_of_preC C549NLI1169.piLit C549NLI1169.preC fun _ => rfl)
      C549NLI1169.piSJet rfl (fun _ _ => rfl) ⟨(16358803867507 : Int), 199999999999⟩ ⟨(1278031552149 : Int), 15624999999⟩ ⟨(3401705718019 : Int), 49999999999⟩ ⟨(748411971341 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1169.leaf_pos x hmem

/-- Leaf `1170` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1170.ctxC.D := hx
  have hsrc : (pnodes ⟨(66761187901169 : Int), 999999999999⟩ ⟨(6676118790117 : Int), 99999999999⟩ ⟨(53172971394501 : Int), 999999999999⟩ ⟨(7801761040323 : Int), 99999999999⟩).map PNode6.src = C549NLI1170.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1170.c549Cert C549NLI1170.ctxC
      C549NLI1170.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1170.c549Cert C549NLI1170.ctxC
      C549NLI1170.sStepC C549NLI1170.preC C549NLI1170.hstepC
      C549NLI1170.c549Check
      (hpre610_of_preC C549NLI1170.piLit C549NLI1170.preC fun _ => rfl)
      C549NLI1170.piSJet rfl (fun _ _ => rfl) ⟨(66761187901169 : Int), 999999999999⟩ ⟨(6676118790117 : Int), 99999999999⟩ ⟨(53172971394501 : Int), 999999999999⟩ ⟨(7801761040323 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1170.leaf_pos x hmem

/-- Leaf `1171` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1171.ctxC.D := hx
  have hsrc : (pnodes ⟨(33959417300129 : Int), 499999999999⟩ ⟨(67918834600259 : Int), 999999999999⟩ ⟨(27023874344279 : Int), 499999999999⟩ ⟨(992532827591 : Int), 12499999999⟩).map PNode6.src = C549NLI1171.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1171.c549Cert C549NLI1171.ctxC
      C549NLI1171.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1171.c549Cert C549NLI1171.ctxC
      C549NLI1171.sStepC C549NLI1171.preC C549NLI1171.hstepC
      C549NLI1171.c549Check
      (hpre610_of_preC C549NLI1171.piLit C549NLI1171.preC fun _ => rfl)
      C549NLI1171.piSJet rfl (fun _ _ => rfl) ⟨(33959417300129 : Int), 499999999999⟩ ⟨(67918834600259 : Int), 999999999999⟩ ⟨(27023874344279 : Int), 499999999999⟩ ⟨(992532827591 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1171.leaf_pos x hmem

/-- Leaf `1172` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1172.ctxC.D := hx
  have hsrc : (pnodes ⟨(34401378729047 : Int), 499999999999⟩ ⟨(13760551491619 : Int), 199999999999⟩ ⟨(1720408726221 : Int), 31249999999⟩ ⟨(80229653707163 : Int), 999999999999⟩).map PNode6.src = C549NLI1172.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1172.c549Cert C549NLI1172.ctxC
      C549NLI1172.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1172.c549Cert C549NLI1172.ctxC
      C549NLI1172.sStepC C549NLI1172.preC C549NLI1172.hstepC
      C549NLI1172.c549Check
      (hpre610_of_preC C549NLI1172.piLit C549NLI1172.preC fun _ => rfl)
      C549NLI1172.piSJet rfl (fun _ _ => rfl) ⟨(34401378729047 : Int), 499999999999⟩ ⟨(13760551491619 : Int), 199999999999⟩ ⟨(1720408726221 : Int), 31249999999⟩ ⟨(80229653707163 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1172.leaf_pos x hmem

/-- Leaf `1173` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1173.ctxC.D := hx
  have hsrc : (pnodes ⟨(70205560202631 : Int), 999999999999⟩ ⟨(8775695025329 : Int), 124999999999⟩ ⟨(14057612840337 : Int), 249999999999⟩ ⟨(81827731891027 : Int), 999999999999⟩).map PNode6.src = C549NLI1173.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1173.c549Cert C549NLI1173.ctxC
      C549NLI1173.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1173.c549Cert C549NLI1173.ctxC
      C549NLI1173.sStepC C549NLI1173.preC C549NLI1173.hstepC
      C549NLI1173.c549Check
      (hpre610_of_preC C549NLI1173.piLit C549NLI1173.preC fun _ => rfl)
      C549NLI1173.piSJet rfl (fun _ _ => rfl) ⟨(70205560202631 : Int), 999999999999⟩ ⟨(8775695025329 : Int), 124999999999⟩ ⟨(14057612840337 : Int), 249999999999⟩ ⟨(81827731891027 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1173.leaf_pos x hmem

/-- Leaf `1174` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1174.ctxC.D := hx
  have hsrc : (pnodes ⟨(69131314803639 : Int), 999999999999⟩ ⟨(1728282870091 : Int), 24999999999⟩ ⟨(27749646575249 : Int), 499999999999⟩ ⟨(80486681089203 : Int), 999999999999⟩).map PNode6.src = C549NLI1174.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1174.c549Cert C549NLI1174.ctxC
      C549NLI1174.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1174.c549Cert C549NLI1174.ctxC
      C549NLI1174.sStepC C549NLI1174.preC C549NLI1174.hstepC
      C549NLI1174.c549Check
      (hpre610_of_preC C549NLI1174.piLit C549NLI1174.preC fun _ => rfl)
      C549NLI1174.piSJet rfl (fun _ _ => rfl) ⟨(69131314803639 : Int), 999999999999⟩ ⟨(1728282870091 : Int), 24999999999⟩ ⟨(27749646575249 : Int), 499999999999⟩ ⟨(80486681089203 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1174.leaf_pos x hmem

/-- Leaf `1175` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1175.ctxC.D := hx
  have hsrc : (pnodes ⟨(70433125300397 : Int), 999999999999⟩ ⟨(35216562650199 : Int), 499999999999⟩ ⟨(5650948054027 : Int), 99999999999⟩ ⟨(41013195706479 : Int), 499999999999⟩).map PNode6.src = C549NLI1175.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1175.c549Cert C549NLI1175.ctxC
      C549NLI1175.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1175.c549Cert C549NLI1175.ctxC
      C549NLI1175.sStepC C549NLI1175.preC C549NLI1175.hstepC
      C549NLI1175.c549Check
      (hpre610_of_preC C549NLI1175.piLit C549NLI1175.preC fun _ => rfl)
      C549NLI1175.piSJet rfl (fun _ _ => rfl) ⟨(70433125300397 : Int), 999999999999⟩ ⟨(35216562650199 : Int), 499999999999⟩ ⟨(5650948054027 : Int), 99999999999⟩ ⟨(41013195706479 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1175.leaf_pos x hmem

/-- Leaf `1176` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1176.ctxC.D := hx
  have hsrc : (pnodes ⟨(35705145083949 : Int), 499999999999⟩ ⟨(71410290167899 : Int), 999999999999⟩ ⟨(28805862333057 : Int), 499999999999⟩ ⟨(82944247930299 : Int), 999999999999⟩).map PNode6.src = C549NLI1176.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1176.c549Cert C549NLI1176.ctxC
      C549NLI1176.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1176.c549Cert C549NLI1176.ctxC
      C549NLI1176.sStepC C549NLI1176.preC C549NLI1176.hstepC
      C549NLI1176.c549Check
      (hpre610_of_preC C549NLI1176.piLit C549NLI1176.preC fun _ => rfl)
      C549NLI1176.piSJet rfl (fun _ _ => rfl) ⟨(35705145083949 : Int), 499999999999⟩ ⟨(71410290167899 : Int), 999999999999⟩ ⟨(28805862333057 : Int), 499999999999⟩ ⟨(82944247930299 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1176.leaf_pos x hmem

/-- Leaf `1177` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1177.ctxC.D := hx
  have hsrc : (pnodes ⟨(72939737873199 : Int), 999999999999⟩ ⟨(182349344683 : Int), 2499999999⟩ ⟨(29457155948253 : Int), 499999999999⟩ ⟨(84672986104089 : Int), 999999999999⟩).map PNode6.src = C549NLI1177.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1177.c549Cert C549NLI1177.ctxC
      C549NLI1177.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1177.c549Cert C549NLI1177.ctxC
      C549NLI1177.sStepC C549NLI1177.preC C549NLI1177.hstepC
      C549NLI1177.c549Check
      (hpre610_of_preC C549NLI1177.piLit C549NLI1177.preC fun _ => rfl)
      C549NLI1177.piSJet rfl (fun _ _ => rfl) ⟨(72939737873199 : Int), 999999999999⟩ ⟨(182349344683 : Int), 2499999999⟩ ⟨(29457155948253 : Int), 499999999999⟩ ⟨(84672986104089 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1177.leaf_pos x hmem

/-- Leaf `1178` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1178.ctxC.D := hx
  have hsrc : (pnodes ⟨(34401378729047 : Int), 499999999999⟩ ⟨(13760551491619 : Int), 199999999999⟩ ⟨(1719182468943 : Int), 31249999999⟩ ⟨(20064141499011 : Int), 249999999999⟩).map PNode6.src = C549NLI1178.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1178.c549Cert C549NLI1178.ctxC
      C549NLI1178.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1178.c549Cert C549NLI1178.ctxC
      C549NLI1178.sStepC C549NLI1178.preC C549NLI1178.hstepC
      C549NLI1178.c549Check
      (hpre610_of_preC C549NLI1178.piLit C549NLI1178.preC fun _ => rfl)
      C549NLI1178.piSJet rfl (fun _ _ => rfl) ⟨(34401378729047 : Int), 499999999999⟩ ⟨(13760551491619 : Int), 199999999999⟩ ⟨(1719182468943 : Int), 31249999999⟩ ⟨(20064141499011 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1178.leaf_pos x hmem

/-- Leaf `1179` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1179.ctxC.D := hx
  have hsrc : (pnodes ⟨(34907726179727 : Int), 499999999999⟩ ⟨(13963090471891 : Int), 199999999999⟩ ⟨(27854075866299 : Int), 499999999999⟩ ⟨(16303369721439 : Int), 199999999999⟩).map PNode6.src = C549NLI1179.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1179.c549Cert C549NLI1179.ctxC
      C549NLI1179.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1179.c549Cert C549NLI1179.ctxC
      C549NLI1179.sStepC C549NLI1179.preC C549NLI1179.hstepC
      C549NLI1179.c549Check
      (hpre610_of_preC C549NLI1179.piLit C549NLI1179.preC fun _ => rfl)
      C549NLI1179.piSJet rfl (fun _ _ => rfl) ⟨(34907726179727 : Int), 499999999999⟩ ⟨(13963090471891 : Int), 199999999999⟩ ⟨(27854075866299 : Int), 499999999999⟩ ⟨(16303369721439 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1179.leaf_pos x hmem

/-- Leaf `1180` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1180.ctxC.D := hx
  have hsrc : (pnodes ⟨(71139072860377 : Int), 999999999999⟩ ⟨(35569536430189 : Int), 499999999999⟩ ⟨(57231007778403 : Int), 999999999999⟩ ⟨(41370723717191 : Int), 499999999999⟩).map PNode6.src = C549NLI1180.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1180.c549Cert C549NLI1180.ctxC
      C549NLI1180.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1180.c549Cert C549NLI1180.ctxC
      C549NLI1180.sStepC C549NLI1180.preC C549NLI1180.hstepC
      C549NLI1180.c549Check
      (hpre610_of_preC C549NLI1180.piLit C549NLI1180.preC fun _ => rfl)
      C549NLI1180.piSJet rfl (fun _ _ => rfl) ⟨(71139072860377 : Int), 999999999999⟩ ⟨(35569536430189 : Int), 499999999999⟩ ⟨(57231007778403 : Int), 999999999999⟩ ⟨(41370723717191 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1180.leaf_pos x hmem

/-- Leaf `1181` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1181.ctxC.D := hx
  have hsrc : (pnodes ⟨(4526257280991 : Int), 62499999999⟩ ⟨(72420116495857 : Int), 999999999999⟩ ⟨(728205292281 : Int), 12499999999⟩ ⟨(84235002708067 : Int), 999999999999⟩).map PNode6.src = C549NLI1181.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1181.c549Cert C549NLI1181.ctxC
      C549NLI1181.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1181.c549Cert C549NLI1181.ctxC
      C549NLI1181.sStepC C549NLI1181.preC C549NLI1181.hstepC
      C549NLI1181.c549Check
      (hpre610_of_preC C549NLI1181.piLit C549NLI1181.preC fun _ => rfl)
      C549NLI1181.piSJet rfl (fun _ _ => rfl) ⟨(4526257280991 : Int), 62499999999⟩ ⟨(72420116495857 : Int), 999999999999⟩ ⟨(728205292281 : Int), 12499999999⟩ ⟨(84235002708067 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1181.leaf_pos x hmem

/-- Leaf `1182` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1182.ctxC.D := hx
  have hsrc : (pnodes ⟨(35705145083949 : Int), 499999999999⟩ ⟨(71410290167899 : Int), 999999999999⟩ ⟨(28791155381961 : Int), 499999999999⟩ ⟨(324080744603 : Int), 3906249999⟩).map PNode6.src = C549NLI1182.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1182.c549Cert C549NLI1182.ctxC
      C549NLI1182.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1182.c549Cert C549NLI1182.ctxC
      C549NLI1182.sStepC C549NLI1182.preC C549NLI1182.hstepC
      C549NLI1182.c549Check
      (hpre610_of_preC C549NLI1182.piLit C549NLI1182.preC fun _ => rfl)
      C549NLI1182.piSJet rfl (fun _ _ => rfl) ⟨(35705145083949 : Int), 499999999999⟩ ⟨(71410290167899 : Int), 999999999999⟩ ⟨(28791155381961 : Int), 499999999999⟩ ⟨(324080744603 : Int), 3906249999⟩ hsrc
  rw [← hgen]
  exact C549NLI1182.leaf_pos x hmem

/-- Leaf `1183` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1183.ctxC.D := hx
  have hsrc : (pnodes ⟨(18148726421013 : Int), 249999999999⟩ ⟨(72594905684053 : Int), 999999999999⟩ ⟨(58447871108017 : Int), 999999999999⟩ ⟨(16880624426239 : Int), 199999999999⟩).map PNode6.src = C549NLI1183.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1183.c549Cert C549NLI1183.ctxC
      C549NLI1183.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1183.c549Cert C549NLI1183.ctxC
      C549NLI1183.sStepC C549NLI1183.preC C549NLI1183.hstepC
      C549NLI1183.c549Check
      (hpre610_of_preC C549NLI1183.piLit C549NLI1183.preC fun _ => rfl)
      C549NLI1183.piSJet rfl (fun _ _ => rfl) ⟨(18148726421013 : Int), 249999999999⟩ ⟨(72594905684053 : Int), 999999999999⟩ ⟨(58447871108017 : Int), 999999999999⟩ ⟨(16880624426239 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1183.leaf_pos x hmem

/-- Leaf `1184` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1184.ctxC.D := hx
  have hsrc : (pnodes ⟨(36964398958681 : Int), 499999999999⟩ ⟨(73928797917363 : Int), 999999999999⟩ ⟨(59977151297961 : Int), 999999999999⟩ ⟨(8563688250511 : Int), 99999999999⟩).map PNode6.src = C549NLI1184.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1184.c549Cert C549NLI1184.ctxC
      C549NLI1184.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1184.c549Cert C549NLI1184.ctxC
      C549NLI1184.sStepC C549NLI1184.preC C549NLI1184.hstepC
      C549NLI1184.c549Check
      (hpre610_of_preC C549NLI1184.piLit C549NLI1184.preC fun _ => rfl)
      C549NLI1184.piSJet rfl (fun _ _ => rfl) ⟨(36964398958681 : Int), 499999999999⟩ ⟨(73928797917363 : Int), 999999999999⟩ ⟨(59977151297961 : Int), 999999999999⟩ ⟨(8563688250511 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1184.leaf_pos x hmem

/-- Leaf `1185` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1185.ctxC.D := hx
  have hsrc : (pnodes ⟨(37681512650239 : Int), 499999999999⟩ ⟨(75363025300479 : Int), 999999999999⟩ ⟨(30575136723557 : Int), 499999999999⟩ ⟨(87291552983231 : Int), 999999999999⟩).map PNode6.src = C549NLI1185.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1185.c549Cert C549NLI1185.ctxC
      C549NLI1185.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1185.c549Cert C549NLI1185.ctxC
      C549NLI1185.sStepC C549NLI1185.preC C549NLI1185.hstepC
      C549NLI1185.c549Check
      (hpre610_of_preC C549NLI1185.piLit C549NLI1185.preC fun _ => rfl)
      C549NLI1185.piSJet rfl (fun _ _ => rfl) ⟨(37681512650239 : Int), 499999999999⟩ ⟨(75363025300479 : Int), 999999999999⟩ ⟨(30575136723557 : Int), 499999999999⟩ ⟨(87291552983231 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1185.leaf_pos x hmem

/-- Leaf `1186` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1186.ctxC.D := hx
  have hsrc : (pnodes ⟨(35737215756123 : Int), 499999999999⟩ ⟨(71474431512247 : Int), 999999999999⟩ ⟨(28609572302313 : Int), 499999999999⟩ ⟨(83325615573559 : Int), 999999999999⟩).map PNode6.src = C549NLI1186.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1186.c549Cert C549NLI1186.ctxC
      C549NLI1186.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1186.c549Cert C549NLI1186.ctxC
      C549NLI1186.sStepC C549NLI1186.preC C549NLI1186.hstepC
      C549NLI1186.c549Check
      (hpre610_of_preC C549NLI1186.piLit C549NLI1186.preC fun _ => rfl)
      C549NLI1186.piSJet rfl (fun _ _ => rfl) ⟨(35737215756123 : Int), 499999999999⟩ ⟨(71474431512247 : Int), 999999999999⟩ ⟨(28609572302313 : Int), 499999999999⟩ ⟨(83325615573559 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1186.leaf_pos x hmem

/-- Leaf `1187` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1187.ctxC.D := hx
  have hsrc : (pnodes ⟨(72918956665079 : Int), 999999999999⟩ ⟨(1822973916627 : Int), 24999999999⟩ ⟨(58400250293249 : Int), 999999999999⟩ ⟨(4249635057253 : Int), 49999999999⟩).map PNode6.src = C549NLI1187.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1187.c549Cert C549NLI1187.ctxC
      C549NLI1187.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1187.c549Cert C549NLI1187.ctxC
      C549NLI1187.sStepC C549NLI1187.preC C549NLI1187.hstepC
      C549NLI1187.c549Check
      (hpre610_of_preC C549NLI1187.piLit C549NLI1187.preC fun _ => rfl)
      C549NLI1187.piSJet rfl (fun _ _ => rfl) ⟨(72918956665079 : Int), 999999999999⟩ ⟨(1822973916627 : Int), 24999999999⟩ ⟨(58400250293249 : Int), 999999999999⟩ ⟨(4249635057253 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1187.leaf_pos x hmem

/-- Leaf `1188` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1188.ctxC.D := hx
  have hsrc : (pnodes ⟨(3673516924673 : Int), 49999999999⟩ ⟨(73470338493461 : Int), 999999999999⟩ ⟨(29487261006613 : Int), 499999999999⟩ ⟨(85544064843791 : Int), 999999999999⟩).map PNode6.src = C549NLI1188.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1188.c549Cert C549NLI1188.ctxC
      C549NLI1188.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1188.c549Cert C549NLI1188.ctxC
      C549NLI1188.sStepC C549NLI1188.preC C549NLI1188.hstepC
      C549NLI1188.c549Check
      (hpre610_of_preC C549NLI1188.piLit C549NLI1188.preC fun _ => rfl)
      C549NLI1188.piSJet rfl (fun _ _ => rfl) ⟨(3673516924673 : Int), 49999999999⟩ ⟨(73470338493461 : Int), 999999999999⟩ ⟨(29487261006613 : Int), 499999999999⟩ ⟨(85544064843791 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1188.leaf_pos x hmem

/-- Leaf `1189` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1189.ctxC.D := hx
  have hsrc : (pnodes ⟨(18799393016139 : Int), 249999999999⟩ ⟨(75197572064557 : Int), 999999999999⟩ ⟨(60536446117869 : Int), 999999999999⟩ ⟨(87433908640909 : Int), 999999999999⟩).map PNode6.src = C549NLI1189.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1189.c549Cert C549NLI1189.ctxC
      C549NLI1189.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1189.c549Cert C549NLI1189.ctxC
      C549NLI1189.sStepC C549NLI1189.preC C549NLI1189.hstepC
      C549NLI1189.c549Check
      (hpre610_of_preC C549NLI1189.piLit C549NLI1189.preC fun _ => rfl)
      C549NLI1189.piSJet rfl (fun _ _ => rfl) ⟨(18799393016139 : Int), 249999999999⟩ ⟨(75197572064557 : Int), 999999999999⟩ ⟨(60536446117869 : Int), 999999999999⟩ ⟨(87433908640909 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1189.leaf_pos x hmem

/-- Leaf `1190` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1190.ctxC.D := hx
  have hsrc : (pnodes ⟨(74120347030477 : Int), 999999999999⟩ ⟨(37060173515239 : Int), 499999999999⟩ ⟨(14951271700131 : Int), 249999999999⟩ ⟨(86087184183353 : Int), 999999999999⟩).map PNode6.src = C549NLI1190.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1190.c549Cert C549NLI1190.ctxC
      C549NLI1190.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1190.c549Cert C549NLI1190.ctxC
      C549NLI1190.sStepC C549NLI1190.preC C549NLI1190.hstepC
      C549NLI1190.c549Check
      (hpre610_of_preC C549NLI1190.piLit C549NLI1190.preC fun _ => rfl)
      C549NLI1190.piSJet rfl (fun _ _ => rfl) ⟨(74120347030477 : Int), 999999999999⟩ ⟨(37060173515239 : Int), 499999999999⟩ ⟨(14951271700131 : Int), 249999999999⟩ ⟨(86087184183353 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1190.leaf_pos x hmem

/-- Leaf `1191` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1191.ctxC.D := hx
  have hsrc : (pnodes ⟨(37835282618261 : Int), 499999999999⟩ ⟨(75670565236523 : Int), 999999999999⟩ ⟨(61087685072091 : Int), 999999999999⟩ ⟨(21966399936839 : Int), 249999999999⟩).map PNode6.src = C549NLI1191.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1191.c549Cert C549NLI1191.ctxC
      C549NLI1191.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1191.c549Cert C549NLI1191.ctxC
      C549NLI1191.sStepC C549NLI1191.preC C549NLI1191.hstepC
      C549NLI1191.c549Check
      (hpre610_of_preC C549NLI1191.piLit C549NLI1191.preC fun _ => rfl)
      C549NLI1191.piSJet rfl (fun _ _ => rfl) ⟨(37835282618261 : Int), 499999999999⟩ ⟨(75670565236523 : Int), 999999999999⟩ ⟨(61087685072091 : Int), 999999999999⟩ ⟨(21966399936839 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1191.leaf_pos x hmem

/-- Leaf `1192` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1192.ctxC.D := hx
  have hsrc : (pnodes ⟨(76395298078819 : Int), 999999999999⟩ ⟨(3819764903941 : Int), 49999999999⟩ ⟨(12373242781137 : Int), 199999999999⟩ ⟨(88572313473677 : Int), 999999999999⟩).map PNode6.src = C549NLI1192.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1192.c549Cert C549NLI1192.ctxC
      C549NLI1192.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1192.c549Cert C549NLI1192.ctxC
      C549NLI1192.sStepC C549NLI1192.preC C549NLI1192.hstepC
      C549NLI1192.c549Check
      (hpre610_of_preC C549NLI1192.piLit C549NLI1192.preC fun _ => rfl)
      C549NLI1192.piSJet rfl (fun _ _ => rfl) ⟨(76395298078819 : Int), 999999999999⟩ ⟨(3819764903941 : Int), 49999999999⟩ ⟨(12373242781137 : Int), 199999999999⟩ ⟨(88572313473677 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1192.leaf_pos x hmem

/-- Leaf `1193` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1193.ctxC.D := hx
  have hsrc : (pnodes ⟨(78209043548579 : Int), 999999999999⟩ ⟨(3910452177429 : Int), 49999999999⟩ ⟨(31746672628893 : Int), 499999999999⟩ ⟨(905643643689 : Int), 9999999999⟩).map PNode6.src = C549NLI1193.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1193.c549Cert C549NLI1193.ctxC
      C549NLI1193.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1193.c549Cert C549NLI1193.ctxC
      C549NLI1193.sStepC C549NLI1193.preC C549NLI1193.hstepC
      C549NLI1193.c549Check
      (hpre610_of_preC C549NLI1193.piLit C549NLI1193.preC fun _ => rfl)
      C549NLI1193.piSJet rfl (fun _ _ => rfl) ⟨(78209043548579 : Int), 999999999999⟩ ⟨(3910452177429 : Int), 49999999999⟩ ⟨(31746672628893 : Int), 499999999999⟩ ⟨(905643643689 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1193.leaf_pos x hmem

/-- Leaf `1194` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1194.ctxC.D := hx
  have hsrc : (pnodes ⟨(73880868745983 : Int), 999999999999⟩ ⟨(288597143539 : Int), 3906249999⟩ ⟨(11895503662057 : Int), 199999999999⟩ ⟨(42951106938507 : Int), 499999999999⟩).map PNode6.src = C549NLI1194.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1194.c549Cert C549NLI1194.ctxC
      C549NLI1194.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1194.c549Cert C549NLI1194.ctxC
      C549NLI1194.sStepC C549NLI1194.preC C549NLI1194.hstepC
      C549NLI1194.c549Check
      (hpre610_of_preC C549NLI1194.piLit C549NLI1194.preC fun _ => rfl)
      C549NLI1194.piSJet rfl (fun _ _ => rfl) ⟨(73880868745983 : Int), 999999999999⟩ ⟨(288597143539 : Int), 3906249999⟩ ⟨(11895503662057 : Int), 199999999999⟩ ⟨(42951106938507 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1194.leaf_pos x hmem

/-- Leaf `1195` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1195.ctxC.D := hx
  have hsrc : (pnodes ⟨(18799393016139 : Int), 249999999999⟩ ⟨(75197572064557 : Int), 999999999999⟩ ⟨(60498791964277 : Int), 999999999999⟩ ⟨(21864991795779 : Int), 249999999999⟩).map PNode6.src = C549NLI1195.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1195.c549Cert C549NLI1195.ctxC
      C549NLI1195.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1195.c549Cert C549NLI1195.ctxC
      C549NLI1195.sStepC C549NLI1195.preC C549NLI1195.hstepC
      C549NLI1195.c549Check
      (hpre610_of_preC C549NLI1195.piLit C549NLI1195.preC fun _ => rfl)
      C549NLI1195.piSJet rfl (fun _ _ => rfl) ⟨(18799393016139 : Int), 249999999999⟩ ⟨(75197572064557 : Int), 999999999999⟩ ⟨(60498791964277 : Int), 999999999999⟩ ⟨(21864991795779 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1195.leaf_pos x hmem

/-- Leaf `1196` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1196.ctxC.D := hx
  have hsrc : (pnodes ⟨(19052839639611 : Int), 249999999999⟩ ⟨(15242271711689 : Int), 199999999999⟩ ⟨(30825161060031 : Int), 499999999999⟩ ⟨(88405769772907 : Int), 999999999999⟩).map PNode6.src = C549NLI1196.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1196.c549Cert C549NLI1196.ctxC
      C549NLI1196.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1196.c549Cert C549NLI1196.ctxC
      C549NLI1196.sStepC C549NLI1196.preC C549NLI1196.hstepC
      C549NLI1196.c549Check
      (hpre610_of_preC C549NLI1196.piLit C549NLI1196.preC fun _ => rfl)
      C549NLI1196.piSJet rfl (fun _ _ => rfl) ⟨(19052839639611 : Int), 249999999999⟩ ⟨(15242271711689 : Int), 199999999999⟩ ⟨(30825161060031 : Int), 499999999999⟩ ⟨(88405769772907 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1196.leaf_pos x hmem

/-- Leaf `1197` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1197.ctxC.D := hx
  have hsrc : (pnodes ⟨(15566094818361 : Int), 199999999999⟩ ⟨(38915237045903 : Int), 499999999999⟩ ⟨(63040240813907 : Int), 999999999999⟩ ⟨(11278501003593 : Int), 124999999999⟩).map PNode6.src = C549NLI1197.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1197.c549Cert C549NLI1197.ctxC
      C549NLI1197.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1197.c549Cert C549NLI1197.ctxC
      C549NLI1197.sStepC C549NLI1197.preC C549NLI1197.hstepC
      C549NLI1197.c549Check
      (hpre610_of_preC C549NLI1197.piLit C549NLI1197.preC fun _ => rfl)
      C549NLI1197.piSJet rfl (fun _ _ => rfl) ⟨(15566094818361 : Int), 199999999999⟩ ⟨(38915237045903 : Int), 499999999999⟩ ⟨(63040240813907 : Int), 999999999999⟩ ⟨(11278501003593 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1197.leaf_pos x hmem

/-- Leaf `1198` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1198.ctxC.D := hx
  have hsrc : (pnodes ⟨(76758182466213 : Int), 999999999999⟩ ⟨(38379091233107 : Int), 499999999999⟩ ⟨(973565791169 : Int), 15624999999⟩ ⟨(88889392159697 : Int), 999999999999⟩).map PNode6.src = C549NLI1198.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1198.c549Cert C549NLI1198.ctxC
      C549NLI1198.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1198.c549Cert C549NLI1198.ctxC
      C549NLI1198.sStepC C549NLI1198.preC C549NLI1198.hstepC
      C549NLI1198.c549Check
      (hpre610_of_preC C549NLI1198.piLit C549NLI1198.preC fun _ => rfl)
      C549NLI1198.piSJet rfl (fun _ _ => rfl) ⟨(76758182466213 : Int), 999999999999⟩ ⟨(38379091233107 : Int), 499999999999⟩ ⟨(973565791169 : Int), 15624999999⟩ ⟨(88889392159697 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1198.leaf_pos x hmem

/-- Leaf `1199` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1199.ctxC.D := hx
  have hsrc : (pnodes ⟨(78209043548579 : Int), 999999999999⟩ ⟨(3910452177429 : Int), 49999999999⟩ ⟨(63455567010633 : Int), 999999999999⟩ ⟨(11323854799249 : Int), 124999999999⟩).map PNode6.src = C549NLI1199.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1199.c549Cert C549NLI1199.ctxC
      C549NLI1199.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1199.c549Cert C549NLI1199.ctxC
      C549NLI1199.sStepC C549NLI1199.preC C549NLI1199.hstepC
      C549NLI1199.c549Check
      (hpre610_of_preC C549NLI1199.piLit C549NLI1199.preC fun _ => rfl)
      C549NLI1199.piSJet rfl (fun _ _ => rfl) ⟨(78209043548579 : Int), 999999999999⟩ ⟨(3910452177429 : Int), 49999999999⟩ ⟨(63455567010633 : Int), 999999999999⟩ ⟨(11323854799249 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1199.leaf_pos x hmem

/-- Leaf `1200` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1200.ctxC.D := hx
  have hsrc : (pnodes ⟨(79308330628721 : Int), 999999999999⟩ ⟨(39654165314361 : Int), 499999999999⟩ ⟨(64702789758599 : Int), 999999999999⟩ ⟨(18322850882637 : Int), 199999999999⟩).map PNode6.src = C549NLI1200.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1200.c549Cert C549NLI1200.ctxC
      C549NLI1200.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1200.c549Cert C549NLI1200.ctxC
      C549NLI1200.sStepC C549NLI1200.preC C549NLI1200.hstepC
      C549NLI1200.c549Check
      (hpre610_of_preC C549NLI1200.piLit C549NLI1200.preC fun _ => rfl)
      C549NLI1200.piSJet rfl (fun _ _ => rfl) ⟨(79308330628721 : Int), 999999999999⟩ ⟨(39654165314361 : Int), 499999999999⟩ ⟨(64702789758599 : Int), 999999999999⟩ ⟨(18322850882637 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1200.leaf_pos x hmem

/-- Leaf `1201` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1201.ctxC.D := hx
  have hsrc : (pnodes ⟨(20260439701963 : Int), 249999999999⟩ ⟨(81041758807853 : Int), 999999999999⟩ ⟨(33096555614803 : Int), 499999999999⟩ ⟨(93562841807447 : Int), 999999999999⟩).map PNode6.src = C549NLI1201.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1201.c549Cert C549NLI1201.ctxC
      C549NLI1201.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1201.c549Cert C549NLI1201.ctxC
      C549NLI1201.sStepC C549NLI1201.preC C549NLI1201.hstepC
      C549NLI1201.c549Check
      (hpre610_of_preC C549NLI1201.piLit C549NLI1201.preC fun _ => rfl)
      C549NLI1201.piSJet rfl (fun _ _ => rfl) ⟨(20260439701963 : Int), 249999999999⟩ ⟨(81041758807853 : Int), 999999999999⟩ ⟨(33096555614803 : Int), 499999999999⟩ ⟨(93562841807447 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1201.leaf_pos x hmem

/-- Leaf `1202` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1202.ctxC.D := hx
  have hsrc : (pnodes ⟨(35757515480317 : Int), 499999999999⟩ ⟨(14303006192127 : Int), 199999999999⟩ ⟨(28272685794591 : Int), 499999999999⟩ ⟨(83853564375299 : Int), 999999999999⟩).map PNode6.src = C549NLI1202.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1202.c549Cert C549NLI1202.ctxC
      C549NLI1202.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1202.c549Cert C549NLI1202.ctxC
      C549NLI1202.sStepC C549NLI1202.preC C549NLI1202.hstepC
      C549NLI1202.c549Check
      (hpre610_of_preC C549NLI1202.piLit C549NLI1202.preC fun _ => rfl)
      C549NLI1202.piSJet rfl (fun _ _ => rfl) ⟨(35757515480317 : Int), 499999999999⟩ ⟨(14303006192127 : Int), 199999999999⟩ ⟨(28272685794591 : Int), 499999999999⟩ ⟨(83853564375299 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1202.leaf_pos x hmem

/-- Leaf `1203` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1203.ctxC.D := hx
  have hsrc : (pnodes ⟨(73967109111927 : Int), 999999999999⟩ ⟨(9245888638991 : Int), 124999999999⟩ ⟨(58816210291149 : Int), 999999999999⟩ ⟨(43251935990597 : Int), 499999999999⟩).map PNode6.src = C549NLI1203.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1203.c549Cert C549NLI1203.ctxC
      C549NLI1203.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1203.c549Cert C549NLI1203.ctxC
      C549NLI1203.sStepC C549NLI1203.preC C549NLI1203.hstepC
      C549NLI1203.c549Check
      (hpre610_of_preC C549NLI1203.piLit C549NLI1203.preC fun _ => rfl)
      C549NLI1203.piSJet rfl (fun _ _ => rfl) ⟨(73967109111927 : Int), 999999999999⟩ ⟨(9245888638991 : Int), 124999999999⟩ ⟨(58816210291149 : Int), 999999999999⟩ ⟨(43251935990597 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1203.leaf_pos x hmem

/-- Leaf `1204` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1204.ctxC.D := hx
  have hsrc : (pnodes ⟨(3692494983101 : Int), 49999999999⟩ ⟨(73849899662021 : Int), 999999999999⟩ ⟨(14668364324873 : Int), 249999999999⟩ ⟨(86400467410227 : Int), 999999999999⟩).map PNode6.src = C549NLI1204.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1204.c549Cert C549NLI1204.ctxC
      C549NLI1204.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1204.c549Cert C549NLI1204.ctxC
      C549NLI1204.sStepC C549NLI1204.preC C549NLI1204.hstepC
      C549NLI1204.c549Check
      (hpre610_of_preC C549NLI1204.piLit C549NLI1204.preC fun _ => rfl)
      C549NLI1204.piSJet rfl (fun _ _ => rfl) ⟨(3692494983101 : Int), 49999999999⟩ ⟨(73849899662021 : Int), 999999999999⟩ ⟨(14668364324873 : Int), 249999999999⟩ ⟨(86400467410227 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1204.leaf_pos x hmem

/-- Leaf `1205` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1205.ctxC.D := hx
  have hsrc : (pnodes ⟨(15313974558733 : Int), 199999999999⟩ ⟨(38284936396833 : Int), 499999999999⟩ ⟨(15309170574121 : Int), 249999999999⟩ ⟨(89308227955747 : Int), 999999999999⟩).map PNode6.src = C549NLI1205.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1205.c549Cert C549NLI1205.ctxC
      C549NLI1205.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1205.c549Cert C549NLI1205.ctxC
      C549NLI1205.sStepC C549NLI1205.preC C549NLI1205.hstepC
      C549NLI1205.c549Check
      (hpre610_of_preC C549NLI1205.piLit C549NLI1205.preC fun _ => rfl)
      C549NLI1205.piSJet rfl (fun _ _ => rfl) ⟨(15313974558733 : Int), 199999999999⟩ ⟨(38284936396833 : Int), 499999999999⟩ ⟨(15309170574121 : Int), 249999999999⟩ ⟨(89308227955747 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1205.leaf_pos x hmem

/-- Leaf `1206` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1206.ctxC.D := hx
  have hsrc : (pnodes ⟨(3692494983101 : Int), 49999999999⟩ ⟨(73849899662021 : Int), 999999999999⟩ ⟨(14668364324873 : Int), 249999999999⟩ ⟨(86400467410227 : Int), 999999999999⟩).map PNode6.src = C549NLI1206.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1206.c549Cert C549NLI1206.ctxC
      C549NLI1206.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1206.c549Cert C549NLI1206.ctxC
      C549NLI1206.sStepC C549NLI1206.preC C549NLI1206.hstepC
      C549NLI1206.c549Check
      (hpre610_of_preC C549NLI1206.piLit C549NLI1206.preC fun _ => rfl)
      C549NLI1206.piSJet rfl (fun _ _ => rfl) ⟨(3692494983101 : Int), 49999999999⟩ ⟨(73849899662021 : Int), 999999999999⟩ ⟨(14668364324873 : Int), 249999999999⟩ ⟨(86400467410227 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1206.leaf_pos x hmem

/-- Leaf `1207` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1207.ctxC.D := hx
  have hsrc : (pnodes ⟨(15313974558733 : Int), 199999999999⟩ ⟨(38284936396833 : Int), 499999999999⟩ ⟨(15309170574121 : Int), 249999999999⟩ ⟨(89308227955747 : Int), 999999999999⟩).map PNode6.src = C549NLI1207.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1207.c549Cert C549NLI1207.ctxC
      C549NLI1207.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1207.c549Cert C549NLI1207.ctxC
      C549NLI1207.sStepC C549NLI1207.preC C549NLI1207.hstepC
      C549NLI1207.c549Check
      (hpre610_of_preC C549NLI1207.piLit C549NLI1207.preC fun _ => rfl)
      C549NLI1207.piSJet rfl (fun _ _ => rfl) ⟨(15313974558733 : Int), 199999999999⟩ ⟨(38284936396833 : Int), 499999999999⟩ ⟨(15309170574121 : Int), 249999999999⟩ ⟨(89308227955747 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1207.leaf_pos x hmem

/-- Leaf `1208` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1208.ctxC.D := hx
  have hsrc : (pnodes ⟨(76471164513759 : Int), 999999999999⟩ ⟨(477944778211 : Int), 6249999999⟩ ⟨(12224426125987 : Int), 199999999999⟩ ⟨(89217504736673 : Int), 999999999999⟩).map PNode6.src = C549NLI1208.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1208.c549Cert C549NLI1208.ctxC
      C549NLI1208.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1208.c549Cert C549NLI1208.ctxC
      C549NLI1208.sStepC C549NLI1208.preC C549NLI1208.hstepC
      C549NLI1208.c549Check
      (hpre610_of_preC C549NLI1208.piLit C549NLI1208.preC fun _ => rfl)
      C549NLI1208.piSJet rfl (fun _ _ => rfl) ⟨(76471164513759 : Int), 999999999999⟩ ⟨(477944778211 : Int), 6249999999⟩ ⟨(12224426125987 : Int), 199999999999⟩ ⟨(89217504736673 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1208.leaf_pos x hmem

/-- Leaf `1209` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1209.ctxC.D := hx
  have hsrc : (pnodes ⟨(79403668924269 : Int), 999999999999⟩ ⟨(7940366892427 : Int), 99999999999⟩ ⟨(63961383630991 : Int), 999999999999⟩ ⟨(92297490113649 : Int), 999999999999⟩).map PNode6.src = C549NLI1209.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1209.c549Cert C549NLI1209.ctxC
      C549NLI1209.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1209.c549Cert C549NLI1209.ctxC
      C549NLI1209.sStepC C549NLI1209.preC C549NLI1209.hstepC
      C549NLI1209.c549Check
      (hpre610_of_preC C549NLI1209.piLit C549NLI1209.preC fun _ => rfl)
      C549NLI1209.piSJet rfl (fun _ _ => rfl) ⟨(79403668924269 : Int), 999999999999⟩ ⟨(7940366892427 : Int), 99999999999⟩ ⟨(63961383630991 : Int), 999999999999⟩ ⟨(92297490113649 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1209.leaf_pos x hmem

/-- Leaf `1210` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1210.ctxC.D := hx
  have hsrc : (pnodes ⟨(769828251341 : Int), 9999999999⟩ ⟨(76982825134101 : Int), 999999999999⟩ ⟨(61248206394461 : Int), 999999999999⟩ ⟨(45003799686017 : Int), 499999999999⟩).map PNode6.src = C549NLI1210.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1210.c549Cert C549NLI1210.ctxC
      C549NLI1210.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1210.c549Cert C549NLI1210.ctxC
      C549NLI1210.sStepC C549NLI1210.preC C549NLI1210.hstepC
      C549NLI1210.c549Check
      (hpre610_of_preC C549NLI1210.piLit C549NLI1210.preC fun _ => rfl)
      C549NLI1210.piSJet rfl (fun _ _ => rfl) ⟨(769828251341 : Int), 9999999999⟩ ⟨(76982825134101 : Int), 999999999999⟩ ⟨(61248206394461 : Int), 999999999999⟩ ⟨(45003799686017 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1210.leaf_pos x hmem

/-- Leaf `1211` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1211.ctxC.D := hx
  have hsrc : (pnodes ⟨(79476423994163 : Int), 999999999999⟩ ⟨(19869105998541 : Int), 249999999999⟩ ⟨(63464778877693 : Int), 999999999999⟩ ⟨(46382178107021 : Int), 499999999999⟩).map PNode6.src = C549NLI1211.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1211.c549Cert C549NLI1211.ctxC
      C549NLI1211.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1211.c549Cert C549NLI1211.ctxC
      C549NLI1211.sStepC C549NLI1211.preC C549NLI1211.hstepC
      C549NLI1211.c549Check
      (hpre610_of_preC C549NLI1211.piLit C549NLI1211.preC fun _ => rfl)
      C549NLI1211.piSJet rfl (fun _ _ => rfl) ⟨(79476423994163 : Int), 999999999999⟩ ⟨(19869105998541 : Int), 249999999999⟩ ⟨(63464778877693 : Int), 999999999999⟩ ⟨(46382178107021 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1211.leaf_pos x hmem

/-- Leaf `1212` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1212.ctxC.D := hx
  have hsrc : (pnodes ⟨(3980623874687 : Int), 49999999999⟩ ⟨(79612477493741 : Int), 999999999999⟩ ⟨(12739090332711 : Int), 199999999999⟩ ⟨(46419776450233 : Int), 499999999999⟩).map PNode6.src = C549NLI1212.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1212.c549Cert C549NLI1212.ctxC
      C549NLI1212.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1212.c549Cert C549NLI1212.ctxC
      C549NLI1212.sStepC C549NLI1212.preC C549NLI1212.hstepC
      C549NLI1212.c549Check
      (hpre610_of_preC C549NLI1212.piLit C549NLI1212.preC fun _ => rfl)
      C549NLI1212.piSJet rfl (fun _ _ => rfl) ⟨(3980623874687 : Int), 49999999999⟩ ⟨(79612477493741 : Int), 999999999999⟩ ⟨(12739090332711 : Int), 199999999999⟩ ⟨(46419776450233 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1212.leaf_pos x hmem

/-- Leaf `1213` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1213.ctxC.D := hx
  have hsrc : (pnodes ⟨(41204498743941 : Int), 499999999999⟩ ⟨(82408997487883 : Int), 999999999999⟩ ⟨(4143027499403 : Int), 62499999999⟩ ⟨(47927884518171 : Int), 499999999999⟩).map PNode6.src = C549NLI1213.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1213.c549Cert C549NLI1213.ctxC
      C549NLI1213.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1213.c549Cert C549NLI1213.ctxC
      C549NLI1213.sStepC C549NLI1213.preC C549NLI1213.hstepC
      C549NLI1213.c549Check
      (hpre610_of_preC C549NLI1213.piLit C549NLI1213.preC fun _ => rfl)
      C549NLI1213.piSJet rfl (fun _ _ => rfl) ⟨(41204498743941 : Int), 499999999999⟩ ⟨(82408997487883 : Int), 999999999999⟩ ⟨(4143027499403 : Int), 62499999999⟩ ⟨(47927884518171 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1213.leaf_pos x hmem

/-- Leaf `1214` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1214.ctxC.D := hx
  have hsrc : (pnodes ⟨(3980623874687 : Int), 49999999999⟩ ⟨(79612477493741 : Int), 999999999999⟩ ⟨(12739090332711 : Int), 199999999999⟩ ⟨(46419776450233 : Int), 499999999999⟩).map PNode6.src = C549NLI1214.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1214.c549Cert C549NLI1214.ctxC
      C549NLI1214.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1214.c549Cert C549NLI1214.ctxC
      C549NLI1214.sStepC C549NLI1214.preC C549NLI1214.hstepC
      C549NLI1214.c549Check
      (hpre610_of_preC C549NLI1214.piLit C549NLI1214.preC fun _ => rfl)
      C549NLI1214.piSJet rfl (fun _ _ => rfl) ⟨(3980623874687 : Int), 49999999999⟩ ⟨(79612477493741 : Int), 999999999999⟩ ⟨(12739090332711 : Int), 199999999999⟩ ⟨(46419776450233 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1214.leaf_pos x hmem

/-- Leaf `1215` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1215.ctxC.D := hx
  have hsrc : (pnodes ⟨(41204498743941 : Int), 499999999999⟩ ⟨(82408997487883 : Int), 999999999999⟩ ⟨(4143027499403 : Int), 62499999999⟩ ⟨(47927884518171 : Int), 499999999999⟩).map PNode6.src = C549NLI1215.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1215.c549Cert C549NLI1215.ctxC
      C549NLI1215.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1215.c549Cert C549NLI1215.ctxC
      C549NLI1215.sStepC C549NLI1215.preC C549NLI1215.hstepC
      C549NLI1215.c549Check
      (hpre610_of_preC C549NLI1215.piLit C549NLI1215.preC fun _ => rfl)
      C549NLI1215.piSJet rfl (fun _ _ => rfl) ⟨(41204498743941 : Int), 499999999999⟩ ⟨(82408997487883 : Int), 999999999999⟩ ⟨(4143027499403 : Int), 62499999999⟩ ⟨(47927884518171 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1215.leaf_pos x hmem

/-- Leaf `1216` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1216.ctxC.D := hx
  have hsrc : (pnodes ⟨(82525328888001 : Int), 999999999999⟩ ⟨(41262664444001 : Int), 499999999999⟩ ⟨(66511112672513 : Int), 999999999999⟩ ⟨(95901677290911 : Int), 999999999999⟩).map PNode6.src = C549NLI1216.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1216.c549Cert C549NLI1216.ctxC
      C549NLI1216.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1216.c549Cert C549NLI1216.ctxC
      C549NLI1216.sStepC C549NLI1216.preC C549NLI1216.hstepC
      C549NLI1216.c549Check
      (hpre610_of_preC C549NLI1216.piLit C549NLI1216.preC fun _ => rfl)
      C549NLI1216.piSJet rfl (fun _ _ => rfl) ⟨(82525328888001 : Int), 999999999999⟩ ⟨(41262664444001 : Int), 499999999999⟩ ⟨(66511112672513 : Int), 999999999999⟩ ⟨(95901677290911 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1216.leaf_pos x hmem

/-- Leaf `1217` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1217.ctxC.D := hx
  have hsrc : (pnodes ⟨(42783059643919 : Int), 499999999999⟩ ⟨(85566119287839 : Int), 999999999999⟩ ⟨(13872732238923 : Int), 199999999999⟩ ⟨(19831090787589 : Int), 199999999999⟩).map PNode6.src = C549NLI1217.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1217.c549Cert C549NLI1217.ctxC
      C549NLI1217.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1217.c549Cert C549NLI1217.ctxC
      C549NLI1217.sStepC C549NLI1217.preC C549NLI1217.hstepC
      C549NLI1217.c549Check
      (hpre610_of_preC C549NLI1217.piLit C549NLI1217.preC fun _ => rfl)
      C549NLI1217.piSJet rfl (fun _ _ => rfl) ⟨(42783059643919 : Int), 499999999999⟩ ⟨(85566119287839 : Int), 999999999999⟩ ⟨(13872732238923 : Int), 199999999999⟩ ⟨(19831090787589 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1217.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 119-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 119) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1000.leafB j).mem x) :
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
  | ⟨j + 119, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard1000
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
