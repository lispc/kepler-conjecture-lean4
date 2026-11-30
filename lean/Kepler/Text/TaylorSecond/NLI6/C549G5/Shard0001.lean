/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0001 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 138 G4 fleet leaves (`C549NLI147`..
`C549NLI284`, in `CoverTree1983.Shard0001.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0001
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI147
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI148
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI149
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI150
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI151
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI152
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI153
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI154
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI155
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI156
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI157
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI158
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI159
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI160
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI161
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI162
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI163
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI164
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI165
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI166
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI167
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI168
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI169
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI170
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI171
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI172
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI173
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI174
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI175
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI176
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI177
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI178
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI179
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI180
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI181
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI182
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI183
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI184
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI185
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI186
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI187
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI188
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI189
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI190
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI191
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI192
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI193
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI194
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI195
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI196
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI197
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI198
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI199
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI200
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI201
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI202
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI203
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI204
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI205
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI206
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI207
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI208
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI209
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI210
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI211
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI212
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI213
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI214
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI215
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI216
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI217
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI218
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI219
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI220
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI221
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI222
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI223
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI224
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI225
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI226
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI227
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI228
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI229
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI230
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI231
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI232
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI233
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI234
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI235
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI236
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI237
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI238
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI239
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI240
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI241
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI242
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI243
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI244
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI245
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI246
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI247
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI248
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI249
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI250
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI251
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI252
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI253
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI254
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI255
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI256
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI257
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI258
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI259
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI260
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI261
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI262
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI263
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI264
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI265
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI266
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI267
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI268
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI269
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI270
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI271
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI272
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI273
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI274
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI275
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI276
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI277
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI278
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI279
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI280
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI281
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI282
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI283
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI284

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0001

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `147` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI147.ctxC.D := hx
  have hsrc : (pnodes ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(5550553286891 : Int), 124999999999⟩ ⟨(791301317527 : Int), 12499999999⟩).map PNode6.src = C549NLI147.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI147.c549Cert C549NLI147.ctxC
      C549NLI147.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI147.c549Cert C549NLI147.ctxC
      C549NLI147.sStepC C549NLI147.preC C549NLI147.hstepC
      C549NLI147.c549Check
      (hpre610_of_preC C549NLI147.piLit C549NLI147.preC fun _ => rfl)
      C549NLI147.piSJet rfl (fun _ _ => rfl) ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(5550553286891 : Int), 124999999999⟩ ⟨(791301317527 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI147.leaf_pos x hmem

/-- Leaf `148` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI148.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩).map PNode6.src = C549NLI148.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI148.c549Cert C549NLI148.ctxC
      C549NLI148.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI148.c549Cert C549NLI148.ctxC
      C549NLI148.sStepC C549NLI148.preC C549NLI148.hstepC
      C549NLI148.c549Check
      (hpre610_of_preC C549NLI148.piLit C549NLI148.preC fun _ => rfl)
      C549NLI148.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI148.leaf_pos x hmem

/-- Leaf `149` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI149.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩).map PNode6.src = C549NLI149.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI149.c549Cert C549NLI149.ctxC
      C549NLI149.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI149.c549Cert C549NLI149.ctxC
      C549NLI149.sStepC C549NLI149.preC C549NLI149.hstepC
      C549NLI149.c549Check
      (hpre610_of_preC C549NLI149.piLit C549NLI149.preC fun _ => rfl)
      C549NLI149.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI149.leaf_pos x hmem

/-- Leaf `150` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI150.ctxC.D := hx
  have hsrc : (pnodes ⟨(58575874350953 : Int), 999999999999⟩ ⟨(29287937175477 : Int), 499999999999⟩ ⟨(9640323929037 : Int), 199999999999⟩ ⟨(8421392008913 : Int), 124999999999⟩).map PNode6.src = C549NLI150.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI150.c549Cert C549NLI150.ctxC
      C549NLI150.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI150.c549Cert C549NLI150.ctxC
      C549NLI150.sStepC C549NLI150.preC C549NLI150.hstepC
      C549NLI150.c549Check
      (hpre610_of_preC C549NLI150.piLit C549NLI150.preC fun _ => rfl)
      C549NLI150.piSJet rfl (fun _ _ => rfl) ⟨(58575874350953 : Int), 999999999999⟩ ⟨(29287937175477 : Int), 499999999999⟩ ⟨(9640323929037 : Int), 199999999999⟩ ⟨(8421392008913 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI150.leaf_pos x hmem

/-- Leaf `151` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI151.ctxC.D := hx
  have hsrc : (pnodes ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(44682890649813 : Int), 999999999999⟩ ⟨(32016033792433 : Int), 499999999999⟩).map PNode6.src = C549NLI151.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI151.c549Cert C549NLI151.ctxC
      C549NLI151.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI151.c549Cert C549NLI151.ctxC
      C549NLI151.sStepC C549NLI151.preC C549NLI151.hstepC
      C549NLI151.c549Check
      (hpre610_of_preC C549NLI151.piLit C549NLI151.preC fun _ => rfl)
      C549NLI151.piSJet rfl (fun _ _ => rfl) ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(44682890649813 : Int), 999999999999⟩ ⟨(32016033792433 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI151.leaf_pos x hmem

/-- Leaf `152` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI152.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩).map PNode6.src = C549NLI152.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI152.c549Cert C549NLI152.ctxC
      C549NLI152.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI152.c549Cert C549NLI152.ctxC
      C549NLI152.sStepC C549NLI152.preC C549NLI152.hstepC
      C549NLI152.c549Check
      (hpre610_of_preC C549NLI152.piLit C549NLI152.preC fun _ => rfl)
      C549NLI152.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI152.leaf_pos x hmem

/-- Leaf `153` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI153.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩).map PNode6.src = C549NLI153.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI153.c549Cert C549NLI153.ctxC
      C549NLI153.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI153.c549Cert C549NLI153.ctxC
      C549NLI153.sStepC C549NLI153.preC C549NLI153.hstepC
      C549NLI153.c549Check
      (hpre610_of_preC C549NLI153.piLit C549NLI153.preC fun _ => rfl)
      C549NLI153.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI153.leaf_pos x hmem

/-- Leaf `154` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI154.ctxC.D := hx
  have hsrc : (pnodes ⟨(59475423524049 : Int), 999999999999⟩ ⟨(1189508470481 : Int), 19999999999⟩ ⟨(2446649832433 : Int), 49999999999⟩ ⟨(17103022111809 : Int), 249999999999⟩).map PNode6.src = C549NLI154.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI154.c549Cert C549NLI154.ctxC
      C549NLI154.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI154.c549Cert C549NLI154.ctxC
      C549NLI154.sStepC C549NLI154.preC C549NLI154.hstepC
      C549NLI154.c549Check
      (hpre610_of_preC C549NLI154.piLit C549NLI154.preC fun _ => rfl)
      C549NLI154.piSJet rfl (fun _ _ => rfl) ⟨(59475423524049 : Int), 999999999999⟩ ⟨(1189508470481 : Int), 19999999999⟩ ⟨(2446649832433 : Int), 49999999999⟩ ⟨(17103022111809 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI154.leaf_pos x hmem

/-- Leaf `155` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI155.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩).map PNode6.src = C549NLI155.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI155.c549Cert C549NLI155.ctxC
      C549NLI155.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI155.c549Cert C549NLI155.ctxC
      C549NLI155.sStepC C549NLI155.preC C549NLI155.hstepC
      C549NLI155.c549Check
      (hpre610_of_preC C549NLI155.piLit C549NLI155.preC fun _ => rfl)
      C549NLI155.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI155.leaf_pos x hmem

/-- Leaf `156` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI156.ctxC.D := hx
  have hsrc : (pnodes ⟨(58417799539427 : Int), 999999999999⟩ ⟨(14604449884857 : Int), 249999999999⟩ ⟨(23999422205179 : Int), 499999999999⟩ ⟨(67241278552149 : Int), 999999999999⟩).map PNode6.src = C549NLI156.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI156.c549Cert C549NLI156.ctxC
      C549NLI156.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI156.c549Cert C549NLI156.ctxC
      C549NLI156.sStepC C549NLI156.preC C549NLI156.hstepC
      C549NLI156.c549Check
      (hpre610_of_preC C549NLI156.piLit C549NLI156.preC fun _ => rfl)
      C549NLI156.piSJet rfl (fun _ _ => rfl) ⟨(58417799539427 : Int), 999999999999⟩ ⟨(14604449884857 : Int), 249999999999⟩ ⟨(23999422205179 : Int), 499999999999⟩ ⟨(67241278552149 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI156.leaf_pos x hmem

/-- Leaf `157` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI157.ctxC.D := hx
  have hsrc : (pnodes ⟨(7460408670127 : Int), 124999999999⟩ ⟨(59683269361017 : Int), 999999999999⟩ ⟨(47152635294773 : Int), 999999999999⟩ ⟨(17501453989593 : Int), 249999999999⟩).map PNode6.src = C549NLI157.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI157.c549Cert C549NLI157.ctxC
      C549NLI157.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI157.c549Cert C549NLI157.ctxC
      C549NLI157.sStepC C549NLI157.preC C549NLI157.hstepC
      C549NLI157.c549Check
      (hpre610_of_preC C549NLI157.piLit C549NLI157.preC fun _ => rfl)
      C549NLI157.piSJet rfl (fun _ _ => rfl) ⟨(7460408670127 : Int), 124999999999⟩ ⟨(59683269361017 : Int), 999999999999⟩ ⟨(47152635294773 : Int), 999999999999⟩ ⟨(17501453989593 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI157.leaf_pos x hmem

/-- Leaf `158` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI158.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩).map PNode6.src = C549NLI158.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI158.c549Cert C549NLI158.ctxC
      C549NLI158.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI158.c549Cert C549NLI158.ctxC
      C549NLI158.sStepC C549NLI158.preC C549NLI158.hstepC
      C549NLI158.c549Check
      (hpre610_of_preC C549NLI158.piLit C549NLI158.preC fun _ => rfl)
      C549NLI158.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI158.leaf_pos x hmem

/-- Leaf `159` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI159.ctxC.D := hx
  have hsrc : (pnodes ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48828054809629 : Int), 999999999999⟩ ⟨(68318546378131 : Int), 999999999999⟩).map PNode6.src = C549NLI159.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI159.c549Cert C549NLI159.ctxC
      C549NLI159.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI159.c549Cert C549NLI159.ctxC
      C549NLI159.sStepC C549NLI159.preC C549NLI159.hstepC
      C549NLI159.c549Check
      (hpre610_of_preC C549NLI159.piLit C549NLI159.preC fun _ => rfl)
      C549NLI159.piSJet rfl (fun _ _ => rfl) ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48828054809629 : Int), 999999999999⟩ ⟨(68318546378131 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI159.leaf_pos x hmem

/-- Leaf `160` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI160.ctxC.D := hx
  have hsrc : (pnodes ⟨(2428003813151 : Int), 39999999999⟩ ⟨(7587511916097 : Int), 124999999999⟩ ⟨(11981517568349 : Int), 249999999999⟩ ⟨(71218641758983 : Int), 999999999999⟩).map PNode6.src = C549NLI160.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI160.c549Cert C549NLI160.ctxC
      C549NLI160.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI160.c549Cert C549NLI160.ctxC
      C549NLI160.sStepC C549NLI160.preC C549NLI160.hstepC
      C549NLI160.c549Check
      (hpre610_of_preC C549NLI160.piLit C549NLI160.preC fun _ => rfl)
      C549NLI160.piSJet rfl (fun _ _ => rfl) ⟨(2428003813151 : Int), 39999999999⟩ ⟨(7587511916097 : Int), 124999999999⟩ ⟨(11981517568349 : Int), 249999999999⟩ ⟨(71218641758983 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI160.leaf_pos x hmem

/-- Leaf `161` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI161.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩).map PNode6.src = C549NLI161.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI161.c549Cert C549NLI161.ctxC
      C549NLI161.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI161.c549Cert C549NLI161.ctxC
      C549NLI161.sStepC C549NLI161.preC C549NLI161.hstepC
      C549NLI161.c549Check
      (hpre610_of_preC C549NLI161.piLit C549NLI161.preC fun _ => rfl)
      C549NLI161.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(9253611198279 : Int), 199999999999⟩ ⟨(65280071350217 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI161.leaf_pos x hmem

/-- Leaf `162` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI162.ctxC.D := hx
  have hsrc : (pnodes ⟨(58635332039821 : Int), 999999999999⟩ ⟨(29317666019911 : Int), 499999999999⟩ ⟨(6033305944977 : Int), 124999999999⟩ ⟨(33714071123181 : Int), 499999999999⟩).map PNode6.src = C549NLI162.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI162.c549Cert C549NLI162.ctxC
      C549NLI162.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI162.c549Cert C549NLI162.ctxC
      C549NLI162.sStepC C549NLI162.preC C549NLI162.hstepC
      C549NLI162.c549Check
      (hpre610_of_preC C549NLI162.piLit C549NLI162.preC fun _ => rfl)
      C549NLI162.piSJet rfl (fun _ _ => rfl) ⟨(58635332039821 : Int), 999999999999⟩ ⟨(29317666019911 : Int), 499999999999⟩ ⟨(6033305944977 : Int), 124999999999⟩ ⟨(33714071123181 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI162.leaf_pos x hmem

/-- Leaf `163` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI163.ctxC.D := hx
  have hsrc : (pnodes ⟨(59569204065471 : Int), 999999999999⟩ ⟨(930768813523 : Int), 15624999999⟩ ⟨(1172358021309 : Int), 24999999999⟩ ⟨(1399700370477 : Int), 19999999999⟩).map PNode6.src = C549NLI163.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI163.c549Cert C549NLI163.ctxC
      C549NLI163.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI163.c549Cert C549NLI163.ctxC
      C549NLI163.sStepC C549NLI163.preC C549NLI163.hstepC
      C549NLI163.c549Check
      (hpre610_of_preC C549NLI163.piLit C549NLI163.preC fun _ => rfl)
      C549NLI163.piSJet rfl (fun _ _ => rfl) ⟨(59569204065471 : Int), 999999999999⟩ ⟨(930768813523 : Int), 15624999999⟩ ⟨(1172358021309 : Int), 24999999999⟩ ⟨(1399700370477 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI163.leaf_pos x hmem

/-- Leaf `164` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI164.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩).map PNode6.src = C549NLI164.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI164.c549Cert C549NLI164.ctxC
      C549NLI164.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI164.c549Cert C549NLI164.ctxC
      C549NLI164.sStepC C549NLI164.preC C549NLI164.hstepC
      C549NLI164.c549Check
      (hpre610_of_preC C549NLI164.piLit C549NLI164.preC fun _ => rfl)
      C549NLI164.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(23396358131193 : Int), 499999999999⟩ ⟨(66189815734233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI164.leaf_pos x hmem

/-- Leaf `165` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI165.ctxC.D := hx
  have hsrc : (pnodes ⟨(59563240883343 : Int), 999999999999⟩ ⟨(3722702555209 : Int), 62499999999⟩ ⟨(4903240294299 : Int), 99999999999⟩ ⟨(3424683485627 : Int), 49999999999⟩).map PNode6.src = C549NLI165.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI165.c549Cert C549NLI165.ctxC
      C549NLI165.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI165.c549Cert C549NLI165.ctxC
      C549NLI165.sStepC C549NLI165.preC C549NLI165.hstepC
      C549NLI165.c549Check
      (hpre610_of_preC C549NLI165.piLit C549NLI165.preC fun _ => rfl)
      C549NLI165.piSJet rfl (fun _ _ => rfl) ⟨(59563240883343 : Int), 999999999999⟩ ⟨(3722702555209 : Int), 62499999999⟩ ⟨(4903240294299 : Int), 99999999999⟩ ⟨(3424683485627 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI165.leaf_pos x hmem

/-- Leaf `166` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI166.ctxC.D := hx
  have hsrc : (pnodes ⟨(30301160378593 : Int), 499999999999⟩ ⟨(60602320757187 : Int), 999999999999⟩ ⟨(47732980477239 : Int), 999999999999⟩ ⟨(1423635506311 : Int), 19999999999⟩).map PNode6.src = C549NLI166.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI166.c549Cert C549NLI166.ctxC
      C549NLI166.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI166.c549Cert C549NLI166.ctxC
      C549NLI166.sStepC C549NLI166.preC C549NLI166.hstepC
      C549NLI166.c549Check
      (hpre610_of_preC C549NLI166.piLit C549NLI166.preC fun _ => rfl)
      C549NLI166.piSJet rfl (fun _ _ => rfl) ⟨(30301160378593 : Int), 499999999999⟩ ⟨(60602320757187 : Int), 999999999999⟩ ⟨(47732980477239 : Int), 999999999999⟩ ⟨(1423635506311 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI166.leaf_pos x hmem

/-- Leaf `167` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI167.ctxC.D := hx
  have hsrc : (pnodes ⟨(59654070170433 : Int), 999999999999⟩ ⟨(29827035085217 : Int), 499999999999⟩ ⟨(5884834730847 : Int), 124999999999⟩ ⟨(17501453989593 : Int), 249999999999⟩).map PNode6.src = C549NLI167.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI167.c549Cert C549NLI167.ctxC
      C549NLI167.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI167.c549Cert C549NLI167.ctxC
      C549NLI167.sStepC C549NLI167.preC C549NLI167.hstepC
      C549NLI167.c549Check
      (hpre610_of_preC C549NLI167.piLit C549NLI167.preC fun _ => rfl)
      C549NLI167.piSJet rfl (fun _ _ => rfl) ⟨(59654070170433 : Int), 999999999999⟩ ⟨(29827035085217 : Int), 499999999999⟩ ⟨(5884834730847 : Int), 124999999999⟩ ⟨(17501453989593 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI167.leaf_pos x hmem

/-- Leaf `168` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI168.ctxC.D := hx
  have hsrc : (pnodes ⟨(617399050443 : Int), 9999999999⟩ ⟨(61739905044301 : Int), 999999999999⟩ ⟨(1225206957661 : Int), 24999999999⟩ ⟨(14452432884739 : Int), 199999999999⟩).map PNode6.src = C549NLI168.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI168.c549Cert C549NLI168.ctxC
      C549NLI168.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI168.c549Cert C549NLI168.ctxC
      C549NLI168.sStepC C549NLI168.preC C549NLI168.hstepC
      C549NLI168.c549Check
      (hpre610_of_preC C549NLI168.piLit C549NLI168.preC fun _ => rfl)
      C549NLI168.piSJet rfl (fun _ _ => rfl) ⟨(617399050443 : Int), 9999999999⟩ ⟨(61739905044301 : Int), 999999999999⟩ ⟨(1225206957661 : Int), 24999999999⟩ ⟨(14452432884739 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI168.leaf_pos x hmem

/-- Leaf `169` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI169.ctxC.D := hx
  have hsrc : (pnodes ⟨(59475423524049 : Int), 999999999999⟩ ⟨(1189508470481 : Int), 19999999999⟩ ⟨(2446649832433 : Int), 49999999999⟩ ⟨(17103022111809 : Int), 249999999999⟩).map PNode6.src = C549NLI169.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI169.c549Cert C549NLI169.ctxC
      C549NLI169.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI169.c549Cert C549NLI169.ctxC
      C549NLI169.sStepC C549NLI169.preC C549NLI169.hstepC
      C549NLI169.c549Check
      (hpre610_of_preC C549NLI169.piLit C549NLI169.preC fun _ => rfl)
      C549NLI169.piSJet rfl (fun _ _ => rfl) ⟨(59475423524049 : Int), 999999999999⟩ ⟨(1189508470481 : Int), 19999999999⟩ ⟨(2446649832433 : Int), 49999999999⟩ ⟨(17103022111809 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI169.leaf_pos x hmem

/-- Leaf `170` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI170.ctxC.D := hx
  have hsrc : (pnodes ⟨(61698863638333 : Int), 999999999999⟩ ⟨(30849431819167 : Int), 499999999999⟩ ⟨(6391040340397 : Int), 124999999999⟩ ⟨(70706394081711 : Int), 999999999999⟩).map PNode6.src = C549NLI170.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI170.c549Cert C549NLI170.ctxC
      C549NLI170.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI170.c549Cert C549NLI170.ctxC
      C549NLI170.sStepC C549NLI170.preC C549NLI170.hstepC
      C549NLI170.c549Check
      (hpre610_of_preC C549NLI170.piLit C549NLI170.preC fun _ => rfl)
      C549NLI170.piSJet rfl (fun _ _ => rfl) ⟨(61698863638333 : Int), 999999999999⟩ ⟨(30849431819167 : Int), 499999999999⟩ ⟨(6391040340397 : Int), 124999999999⟩ ⟨(70706394081711 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI170.leaf_pos x hmem

/-- Leaf `171` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI171.ctxC.D := hx
  have hsrc : (pnodes ⟨(62926049189293 : Int), 999999999999⟩ ⟨(31463024594647 : Int), 499999999999⟩ ⟨(399973214507 : Int), 7999999999⟩ ⟨(18404670162419 : Int), 249999999999⟩).map PNode6.src = C549NLI171.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI171.c549Cert C549NLI171.ctxC
      C549NLI171.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI171.c549Cert C549NLI171.ctxC
      C549NLI171.sStepC C549NLI171.preC C549NLI171.hstepC
      C549NLI171.c549Check
      (hpre610_of_preC C549NLI171.piLit C549NLI171.preC fun _ => rfl)
      C549NLI171.piSJet rfl (fun _ _ => rfl) ⟨(62926049189293 : Int), 999999999999⟩ ⟨(31463024594647 : Int), 499999999999⟩ ⟨(399973214507 : Int), 7999999999⟩ ⟨(18404670162419 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI171.leaf_pos x hmem

/-- Leaf `172` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI172.ctxC.D := hx
  have hsrc : (pnodes ⟨(59644900529029 : Int), 999999999999⟩ ⟨(5964490052903 : Int), 99999999999⟩ ⟨(610332301179 : Int), 12499999999⟩ ⟨(68782214299309 : Int), 999999999999⟩).map PNode6.src = C549NLI172.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI172.c549Cert C549NLI172.ctxC
      C549NLI172.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI172.c549Cert C549NLI172.ctxC
      C549NLI172.sStepC C549NLI172.preC C549NLI172.hstepC
      C549NLI172.c549Check
      (hpre610_of_preC C549NLI172.piLit C549NLI172.preC fun _ => rfl)
      C549NLI172.piSJet rfl (fun _ _ => rfl) ⟨(59644900529029 : Int), 999999999999⟩ ⟨(5964490052903 : Int), 99999999999⟩ ⟨(610332301179 : Int), 12499999999⟩ ⟨(68782214299309 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI172.leaf_pos x hmem

/-- Leaf `173` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI173.ctxC.D := hx
  have hsrc : (pnodes ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩).map PNode6.src = C549NLI173.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI173.c549Cert C549NLI173.ctxC
      C549NLI173.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI173.c549Cert C549NLI173.ctxC
      C549NLI173.sStepC C549NLI173.preC C549NLI173.hstepC
      C549NLI173.c549Check
      (hpre610_of_preC C549NLI173.piLit C549NLI173.preC fun _ => rfl)
      C549NLI173.piSJet rfl (fun _ _ => rfl) ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI173.leaf_pos x hmem

/-- Leaf `174` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI174.ctxC.D := hx
  have hsrc : (pnodes ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩).map PNode6.src = C549NLI174.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI174.c549Cert C549NLI174.ctxC
      C549NLI174.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI174.c549Cert C549NLI174.ctxC
      C549NLI174.sStepC C549NLI174.preC C549NLI174.hstepC
      C549NLI174.c549Check
      (hpre610_of_preC C549NLI174.piLit C549NLI174.preC fun _ => rfl)
      C549NLI174.piSJet rfl (fun _ _ => rfl) ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI174.leaf_pos x hmem

/-- Leaf `175` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI175.ctxC.D := hx
  have hsrc : (pnodes ⟨(64290216473577 : Int), 999999999999⟩ ⟨(32145108236789 : Int), 499999999999⟩ ⟨(53470046881331 : Int), 999999999999⟩ ⟨(73535147752263 : Int), 999999999999⟩).map PNode6.src = C549NLI175.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI175.c549Cert C549NLI175.ctxC
      C549NLI175.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI175.c549Cert C549NLI175.ctxC
      C549NLI175.sStepC C549NLI175.preC C549NLI175.hstepC
      C549NLI175.c549Check
      (hpre610_of_preC C549NLI175.piLit C549NLI175.preC fun _ => rfl)
      C549NLI175.piSJet rfl (fun _ _ => rfl) ⟨(64290216473577 : Int), 999999999999⟩ ⟨(32145108236789 : Int), 499999999999⟩ ⟨(53470046881331 : Int), 999999999999⟩ ⟨(73535147752263 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI175.leaf_pos x hmem

/-- Leaf `176` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI176.ctxC.D := hx
  have hsrc : (pnodes ⟨(3680005100247 : Int), 62499999999⟩ ⟨(58880081603953 : Int), 999999999999⟩ ⟨(25038307143087 : Int), 499999999999⟩ ⟨(66528645867851 : Int), 999999999999⟩).map PNode6.src = C549NLI176.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI176.c549Cert C549NLI176.ctxC
      C549NLI176.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI176.c549Cert C549NLI176.ctxC
      C549NLI176.sStepC C549NLI176.preC C549NLI176.hstepC
      C549NLI176.c549Check
      (hpre610_of_preC C549NLI176.piLit C549NLI176.preC fun _ => rfl)
      C549NLI176.piSJet rfl (fun _ _ => rfl) ⟨(3680005100247 : Int), 62499999999⟩ ⟨(58880081603953 : Int), 999999999999⟩ ⟨(25038307143087 : Int), 499999999999⟩ ⟨(66528645867851 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI176.leaf_pos x hmem

/-- Leaf `177` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI177.ctxC.D := hx
  have hsrc : (pnodes ⟨(61078022205867 : Int), 999999999999⟩ ⟨(15269505551467 : Int), 249999999999⟩ ⟨(51870712418411 : Int), 999999999999⟩ ⟨(69068652704157 : Int), 999999999999⟩).map PNode6.src = C549NLI177.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI177.c549Cert C549NLI177.ctxC
      C549NLI177.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI177.c549Cert C549NLI177.ctxC
      C549NLI177.sStepC C549NLI177.preC C549NLI177.hstepC
      C549NLI177.c549Check
      (hpre610_of_preC C549NLI177.piLit C549NLI177.preC fun _ => rfl)
      C549NLI177.piSJet rfl (fun _ _ => rfl) ⟨(61078022205867 : Int), 999999999999⟩ ⟨(15269505551467 : Int), 249999999999⟩ ⟨(51870712418411 : Int), 999999999999⟩ ⟨(69068652704157 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI177.leaf_pos x hmem

/-- Leaf `178` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI178.ctxC.D := hx
  have hsrc : (pnodes ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩).map PNode6.src = C549NLI178.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI178.c549Cert C549NLI178.ctxC
      C549NLI178.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI178.c549Cert C549NLI178.ctxC
      C549NLI178.sStepC C549NLI178.preC C549NLI178.hstepC
      C549NLI178.c549Check
      (hpre610_of_preC C549NLI178.piLit C549NLI178.preC fun _ => rfl)
      C549NLI178.piSJet rfl (fun _ _ => rfl) ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI178.leaf_pos x hmem

/-- Leaf `179` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI179.ctxC.D := hx
  have hsrc : (pnodes ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩).map PNode6.src = C549NLI179.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI179.c549Cert C549NLI179.ctxC
      C549NLI179.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI179.c549Cert C549NLI179.ctxC
      C549NLI179.sStepC C549NLI179.preC C549NLI179.hstepC
      C549NLI179.c549Check
      (hpre610_of_preC C549NLI179.piLit C549NLI179.preC fun _ => rfl)
      C549NLI179.piSJet rfl (fun _ _ => rfl) ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI179.leaf_pos x hmem

/-- Leaf `180` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI180.ctxC.D := hx
  have hsrc : (pnodes ⟨(65100780230081 : Int), 999999999999⟩ ⟨(32550390115041 : Int), 499999999999⟩ ⟨(54035964028441 : Int), 999999999999⟩ ⟨(9317605785427 : Int), 124999999999⟩).map PNode6.src = C549NLI180.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI180.c549Cert C549NLI180.ctxC
      C549NLI180.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI180.c549Cert C549NLI180.ctxC
      C549NLI180.sStepC C549NLI180.preC C549NLI180.hstepC
      C549NLI180.c549Check
      (hpre610_of_preC C549NLI180.piLit C549NLI180.preC fun _ => rfl)
      C549NLI180.piSJet rfl (fun _ _ => rfl) ⟨(65100780230081 : Int), 999999999999⟩ ⟨(32550390115041 : Int), 499999999999⟩ ⟨(54035964028441 : Int), 999999999999⟩ ⟨(9317605785427 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI180.leaf_pos x hmem

/-- Leaf `181` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI181.ctxC.D := hx
  have hsrc : (pnodes ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩).map PNode6.src = C549NLI181.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI181.c549Cert C549NLI181.ctxC
      C549NLI181.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI181.c549Cert C549NLI181.ctxC
      C549NLI181.sStepC C549NLI181.preC C549NLI181.hstepC
      C549NLI181.c549Check
      (hpre610_of_preC C549NLI181.piLit C549NLI181.preC fun _ => rfl)
      C549NLI181.piSJet rfl (fun _ _ => rfl) ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI181.leaf_pos x hmem

/-- Leaf `182` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI182.ctxC.D := hx
  have hsrc : (pnodes ⟨(12831474971961 : Int), 199999999999⟩ ⟨(32078687429903 : Int), 499999999999⟩ ⟨(3332554992731 : Int), 62499999999⟩ ⟨(73411315655229 : Int), 999999999999⟩).map PNode6.src = C549NLI182.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI182.c549Cert C549NLI182.ctxC
      C549NLI182.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI182.c549Cert C549NLI182.ctxC
      C549NLI182.sStepC C549NLI182.preC C549NLI182.hstepC
      C549NLI182.c549Check
      (hpre610_of_preC C549NLI182.piLit C549NLI182.preC fun _ => rfl)
      C549NLI182.piSJet rfl (fun _ _ => rfl) ⟨(12831474971961 : Int), 199999999999⟩ ⟨(32078687429903 : Int), 499999999999⟩ ⟨(3332554992731 : Int), 62499999999⟩ ⟨(73411315655229 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI182.leaf_pos x hmem

/-- Leaf `183` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI183.ctxC.D := hx
  have hsrc : (pnodes ⟨(65563462018471 : Int), 999999999999⟩ ⟨(8195432752309 : Int), 124999999999⟩ ⟨(52367021933473 : Int), 999999999999⟩ ⟨(38258430827447 : Int), 499999999999⟩).map PNode6.src = C549NLI183.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI183.c549Cert C549NLI183.ctxC
      C549NLI183.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI183.c549Cert C549NLI183.ctxC
      C549NLI183.sStepC C549NLI183.preC C549NLI183.hstepC
      C549NLI183.c549Check
      (hpre610_of_preC C549NLI183.piLit C549NLI183.preC fun _ => rfl)
      C549NLI183.piSJet rfl (fun _ _ => rfl) ⟨(65563462018471 : Int), 999999999999⟩ ⟨(8195432752309 : Int), 124999999999⟩ ⟨(52367021933473 : Int), 999999999999⟩ ⟨(38258430827447 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI183.leaf_pos x hmem

/-- Leaf `184` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI184.ctxC.D := hx
  have hsrc : (pnodes ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩).map PNode6.src = C549NLI184.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI184.c549Cert C549NLI184.ctxC
      C549NLI184.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI184.c549Cert C549NLI184.ctxC
      C549NLI184.sStepC C549NLI184.preC C549NLI184.hstepC
      C549NLI184.c549Check
      (hpre610_of_preC C549NLI184.piLit C549NLI184.preC fun _ => rfl)
      C549NLI184.piSJet rfl (fun _ _ => rfl) ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI184.leaf_pos x hmem

/-- Leaf `185` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI185.ctxC.D := hx
  have hsrc : (pnodes ⟨(65030540674699 : Int), 999999999999⟩ ⟨(650305406747 : Int), 9999999999⟩ ⟨(2699125035133 : Int), 49999999999⟩ ⟨(74456914109939 : Int), 999999999999⟩).map PNode6.src = C549NLI185.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI185.c549Cert C549NLI185.ctxC
      C549NLI185.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI185.c549Cert C549NLI185.ctxC
      C549NLI185.sStepC C549NLI185.preC C549NLI185.hstepC
      C549NLI185.c549Check
      (hpre610_of_preC C549NLI185.piLit C549NLI185.preC fun _ => rfl)
      C549NLI185.piSJet rfl (fun _ _ => rfl) ⟨(65030540674699 : Int), 999999999999⟩ ⟨(650305406747 : Int), 9999999999⟩ ⟨(2699125035133 : Int), 49999999999⟩ ⟨(74456914109939 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI185.leaf_pos x hmem

/-- Leaf `186` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI186.ctxC.D := hx
  have hsrc : (pnodes ⟨(16628031726663 : Int), 249999999999⟩ ⟨(66512126906653 : Int), 999999999999⟩ ⟨(52961864285853 : Int), 999999999999⟩ ⟨(1943380910723 : Int), 24999999999⟩).map PNode6.src = C549NLI186.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI186.c549Cert C549NLI186.ctxC
      C549NLI186.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI186.c549Cert C549NLI186.ctxC
      C549NLI186.sStepC C549NLI186.preC C549NLI186.hstepC
      C549NLI186.c549Check
      (hpre610_of_preC C549NLI186.piLit C549NLI186.preC fun _ => rfl)
      C549NLI186.piSJet rfl (fun _ _ => rfl) ⟨(16628031726663 : Int), 249999999999⟩ ⟨(66512126906653 : Int), 999999999999⟩ ⟨(52961864285853 : Int), 999999999999⟩ ⟨(1943380910723 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI186.leaf_pos x hmem

/-- Leaf `187` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI187.ctxC.D := hx
  have hsrc : (pnodes ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩).map PNode6.src = C549NLI187.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI187.c549Cert C549NLI187.ctxC
      C549NLI187.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI187.c549Cert C549NLI187.ctxC
      C549NLI187.sStepC C549NLI187.preC C549NLI187.hstepC
      C549NLI187.c549Check
      (hpre610_of_preC C549NLI187.piLit C549NLI187.preC fun _ => rfl)
      C549NLI187.piSJet rfl (fun _ _ => rfl) ⟨(61926252504173 : Int), 999999999999⟩ ⟨(30963126252087 : Int), 499999999999⟩ ⟨(25557925386721 : Int), 499999999999⟩ ⟨(17777955622991 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI187.leaf_pos x hmem

/-- Leaf `188` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI188.ctxC.D := hx
  have hsrc : (pnodes ⟨(32160508950487 : Int), 499999999999⟩ ⟨(2572840716039 : Int), 39999999999⟩ ⟨(53503616490531 : Int), 999999999999⟩ ⟨(3678229774657 : Int), 49999999999⟩).map PNode6.src = C549NLI188.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI188.c549Cert C549NLI188.ctxC
      C549NLI188.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI188.c549Cert C549NLI188.ctxC
      C549NLI188.sStepC C549NLI188.preC C549NLI188.hstepC
      C549NLI188.c549Check
      (hpre610_of_preC C549NLI188.piLit C549NLI188.preC fun _ => rfl)
      C549NLI188.piSJet rfl (fun _ _ => rfl) ⟨(32160508950487 : Int), 499999999999⟩ ⟨(2572840716039 : Int), 39999999999⟩ ⟨(53503616490531 : Int), 999999999999⟩ ⟨(3678229774657 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI188.leaf_pos x hmem

/-- Leaf `189` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI189.ctxC.D := hx
  have hsrc : (pnodes ⟨(32737840880203 : Int), 499999999999⟩ ⟨(65475681760407 : Int), 999999999999⟩ ⟨(52202926673067 : Int), 999999999999⟩ ⟨(38239326127517 : Int), 499999999999⟩).map PNode6.src = C549NLI189.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI189.c549Cert C549NLI189.ctxC
      C549NLI189.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI189.c549Cert C549NLI189.ctxC
      C549NLI189.sStepC C549NLI189.preC C549NLI189.hstepC
      C549NLI189.c549Check
      (hpre610_of_preC C549NLI189.piLit C549NLI189.preC fun _ => rfl)
      C549NLI189.piSJet rfl (fun _ _ => rfl) ⟨(32737840880203 : Int), 499999999999⟩ ⟨(65475681760407 : Int), 999999999999⟩ ⟨(52202926673067 : Int), 999999999999⟩ ⟨(38239326127517 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI189.leaf_pos x hmem

/-- Leaf `190` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI190.ctxC.D := hx
  have hsrc : (pnodes ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩).map PNode6.src = C549NLI190.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI190.c549Cert C549NLI190.ctxC
      C549NLI190.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI190.c549Cert C549NLI190.ctxC
      C549NLI190.sStepC C549NLI190.preC C549NLI190.hstepC
      C549NLI190.c549Check
      (hpre610_of_preC C549NLI190.piLit C549NLI190.preC fun _ => rfl)
      C549NLI190.piSJet rfl (fun _ _ => rfl) ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(51461889285781 : Int), 999999999999⟩ ⟨(1123834023167 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI190.leaf_pos x hmem

/-- Leaf `191` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI191.ctxC.D := hx
  have hsrc : (pnodes ⟨(8145200279307 : Int), 124999999999⟩ ⟨(65161602234457 : Int), 999999999999⟩ ⟨(54104818378789 : Int), 999999999999⟩ ⟨(74597167772787 : Int), 999999999999⟩).map PNode6.src = C549NLI191.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI191.c549Cert C549NLI191.ctxC
      C549NLI191.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI191.c549Cert C549NLI191.ctxC
      C549NLI191.sStepC C549NLI191.preC C549NLI191.hstepC
      C549NLI191.c549Check
      (hpre610_of_preC C549NLI191.piLit C549NLI191.preC fun _ => rfl)
      C549NLI191.piSJet rfl (fun _ _ => rfl) ⟨(8145200279307 : Int), 124999999999⟩ ⟨(65161602234457 : Int), 999999999999⟩ ⟨(54104818378789 : Int), 999999999999⟩ ⟨(74597167772787 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI191.leaf_pos x hmem

/-- Leaf `192` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI192.ctxC.D := hx
  have hsrc : (pnodes ⟨(8305063478637 : Int), 124999999999⟩ ⟨(66440507829097 : Int), 999999999999⟩ ⟨(52849308724021 : Int), 999999999999⟩ ⟨(77689334715709 : Int), 999999999999⟩).map PNode6.src = C549NLI192.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI192.c549Cert C549NLI192.ctxC
      C549NLI192.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI192.c549Cert C549NLI192.ctxC
      C549NLI192.sStepC C549NLI192.preC C549NLI192.hstepC
      C549NLI192.c549Check
      (hpre610_of_preC C549NLI192.piLit C549NLI192.preC fun _ => rfl)
      C549NLI192.piSJet rfl (fun _ _ => rfl) ⟨(8305063478637 : Int), 124999999999⟩ ⟨(66440507829097 : Int), 999999999999⟩ ⟨(52849308724021 : Int), 999999999999⟩ ⟨(77689334715709 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI192.leaf_pos x hmem

/-- Leaf `193` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI193.ctxC.D := hx
  have hsrc : (pnodes ⟨(6554835502931 : Int), 99999999999⟩ ⟨(65548355029311 : Int), 999999999999⟩ ⟨(13082580953677 : Int), 249999999999⟩ ⟨(38258041323181 : Int), 499999999999⟩).map PNode6.src = C549NLI193.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI193.c549Cert C549NLI193.ctxC
      C549NLI193.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI193.c549Cert C549NLI193.ctxC
      C549NLI193.sStepC C549NLI193.preC C549NLI193.hstepC
      C549NLI193.c549Check
      (hpre610_of_preC C549NLI193.piLit C549NLI193.preC fun _ => rfl)
      C549NLI193.piSJet rfl (fun _ _ => rfl) ⟨(6554835502931 : Int), 99999999999⟩ ⟨(65548355029311 : Int), 999999999999⟩ ⟨(13082580953677 : Int), 249999999999⟩ ⟨(38258041323181 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI193.leaf_pos x hmem

/-- Leaf `194` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI194.ctxC.D := hx
  have hsrc : (pnodes ⟨(67980261605171 : Int), 999999999999⟩ ⟨(16995065401293 : Int), 249999999999⟩ ⟨(27331501255431 : Int), 499999999999⟩ ⟨(617859014253 : Int), 7812499999⟩).map PNode6.src = C549NLI194.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI194.c549Cert C549NLI194.ctxC
      C549NLI194.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI194.c549Cert C549NLI194.ctxC
      C549NLI194.sStepC C549NLI194.preC C549NLI194.hstepC
      C549NLI194.c549Check
      (hpre610_of_preC C549NLI194.piLit C549NLI194.preC fun _ => rfl)
      C549NLI194.piSJet rfl (fun _ _ => rfl) ⟨(67980261605171 : Int), 999999999999⟩ ⟨(16995065401293 : Int), 249999999999⟩ ⟨(27331501255431 : Int), 499999999999⟩ ⟨(617859014253 : Int), 7812499999⟩ hsrc
  rw [← hgen]
  exact C549NLI194.leaf_pos x hmem

/-- Leaf `195` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI195.ctxC.D := hx
  have hsrc : (pnodes ⟨(65100780230081 : Int), 999999999999⟩ ⟨(32550390115041 : Int), 499999999999⟩ ⟨(54035964028441 : Int), 999999999999⟩ ⟨(9317605785427 : Int), 124999999999⟩).map PNode6.src = C549NLI195.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI195.c549Cert C549NLI195.ctxC
      C549NLI195.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI195.c549Cert C549NLI195.ctxC
      C549NLI195.sStepC C549NLI195.preC C549NLI195.hstepC
      C549NLI195.c549Check
      (hpre610_of_preC C549NLI195.piLit C549NLI195.preC fun _ => rfl)
      C549NLI195.piSJet rfl (fun _ _ => rfl) ⟨(65100780230081 : Int), 999999999999⟩ ⟨(32550390115041 : Int), 499999999999⟩ ⟨(54035964028441 : Int), 999999999999⟩ ⟨(9317605785427 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI195.leaf_pos x hmem

/-- Leaf `196` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI196.ctxC.D := hx
  have hsrc : (pnodes ⟨(13542875962921 : Int), 199999999999⟩ ⟨(33857189907303 : Int), 499999999999⟩ ⟨(453292773013 : Int), 7999999999⟩ ⟨(77200634291921 : Int), 999999999999⟩).map PNode6.src = C549NLI196.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI196.c549Cert C549NLI196.ctxC
      C549NLI196.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI196.c549Cert C549NLI196.ctxC
      C549NLI196.sStepC C549NLI196.preC C549NLI196.hstepC
      C549NLI196.c549Check
      (hpre610_of_preC C549NLI196.piLit C549NLI196.preC fun _ => rfl)
      C549NLI196.piSJet rfl (fun _ _ => rfl) ⟨(13542875962921 : Int), 199999999999⟩ ⟨(33857189907303 : Int), 499999999999⟩ ⟨(453292773013 : Int), 7999999999⟩ ⟨(77200634291921 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI196.leaf_pos x hmem

/-- Leaf `197` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI197.ctxC.D := hx
  have hsrc : (pnodes ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(55532379542061 : Int), 999999999999⟩ ⟨(20117149638477 : Int), 249999999999⟩).map PNode6.src = C549NLI197.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI197.c549Cert C549NLI197.ctxC
      C549NLI197.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI197.c549Cert C549NLI197.ctxC
      C549NLI197.sStepC C549NLI197.preC C549NLI197.hstepC
      C549NLI197.c549Check
      (hpre610_of_preC C549NLI197.piLit C549NLI197.preC fun _ => rfl)
      C549NLI197.piSJet rfl (fun _ _ => rfl) ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(55532379542061 : Int), 999999999999⟩ ⟨(20117149638477 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI197.leaf_pos x hmem

/-- Leaf `198` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI198.ctxC.D := hx
  have hsrc : (pnodes ⟨(29252854766233 : Int), 499999999999⟩ ⟨(58505709532467 : Int), 999999999999⟩ ⟨(9312376646939 : Int), 199999999999⟩ ⟨(34197321259981 : Int), 499999999999⟩).map PNode6.src = C549NLI198.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI198.c549Cert C549NLI198.ctxC
      C549NLI198.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI198.c549Cert C549NLI198.ctxC
      C549NLI198.sStepC C549NLI198.preC C549NLI198.hstepC
      C549NLI198.c549Check
      (hpre610_of_preC C549NLI198.piLit C549NLI198.preC fun _ => rfl)
      C549NLI198.piSJet rfl (fun _ _ => rfl) ⟨(29252854766233 : Int), 499999999999⟩ ⟨(58505709532467 : Int), 999999999999⟩ ⟨(9312376646939 : Int), 199999999999⟩ ⟨(34197321259981 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI198.leaf_pos x hmem

/-- Leaf `199` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI199.ctxC.D := hx
  have hsrc : (pnodes ⟨(60668619342661 : Int), 999999999999⟩ ⟨(30334309671331 : Int), 499999999999⟩ ⟨(6078617135233 : Int), 124999999999⟩ ⟨(8835819522137 : Int), 124999999999⟩).map PNode6.src = C549NLI199.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI199.c549Cert C549NLI199.ctxC
      C549NLI199.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI199.c549Cert C549NLI199.ctxC
      C549NLI199.sStepC C549NLI199.preC C549NLI199.hstepC
      C549NLI199.c549Check
      (hpre610_of_preC C549NLI199.piLit C549NLI199.preC fun _ => rfl)
      C549NLI199.piSJet rfl (fun _ _ => rfl) ⟨(60668619342661 : Int), 999999999999⟩ ⟨(30334309671331 : Int), 499999999999⟩ ⟨(6078617135233 : Int), 124999999999⟩ ⟨(8835819522137 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI199.leaf_pos x hmem

/-- Leaf `200` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI200.ctxC.D := hx
  have hsrc : (pnodes ⟨(14885662101499 : Int), 249999999999⟩ ⟨(59542648405997 : Int), 999999999999⟩ ⟨(47390560436401 : Int), 999999999999⟩ ⟨(69604516663247 : Int), 999999999999⟩).map PNode6.src = C549NLI200.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI200.c549Cert C549NLI200.ctxC
      C549NLI200.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI200.c549Cert C549NLI200.ctxC
      C549NLI200.sStepC C549NLI200.preC C549NLI200.hstepC
      C549NLI200.c549Check
      (hpre610_of_preC C549NLI200.piLit C549NLI200.preC fun _ => rfl)
      C549NLI200.piSJet rfl (fun _ _ => rfl) ⟨(14885662101499 : Int), 249999999999⟩ ⟨(59542648405997 : Int), 999999999999⟩ ⟨(47390560436401 : Int), 999999999999⟩ ⟨(69604516663247 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI200.leaf_pos x hmem

/-- Leaf `201` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI201.ctxC.D := hx
  have hsrc : (pnodes ⟨(61804868581181 : Int), 999999999999⟩ ⟨(30902434290591 : Int), 499999999999⟩ ⟨(49593582510497 : Int), 999999999999⟩ ⟨(287893317309 : Int), 3999999999⟩).map PNode6.src = C549NLI201.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI201.c549Cert C549NLI201.ctxC
      C549NLI201.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI201.c549Cert C549NLI201.ctxC
      C549NLI201.sStepC C549NLI201.preC C549NLI201.hstepC
      C549NLI201.c549Check
      (hpre610_of_preC C549NLI201.piLit C549NLI201.preC fun _ => rfl)
      C549NLI201.piSJet rfl (fun _ _ => rfl) ⟨(61804868581181 : Int), 999999999999⟩ ⟨(30902434290591 : Int), 499999999999⟩ ⟨(49593582510497 : Int), 999999999999⟩ ⟨(287893317309 : Int), 3999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI201.leaf_pos x hmem

/-- Leaf `202` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI202.ctxC.D := hx
  have hsrc : (pnodes ⟨(60177902207681 : Int), 999999999999⟩ ⟨(30088951103841 : Int), 499999999999⟩ ⟨(24055714743717 : Int), 499999999999⟩ ⟨(2193752266049 : Int), 31249999999⟩).map PNode6.src = C549NLI202.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI202.c549Cert C549NLI202.ctxC
      C549NLI202.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI202.c549Cert C549NLI202.ctxC
      C549NLI202.sStepC C549NLI202.preC C549NLI202.hstepC
      C549NLI202.c549Check
      (hpre610_of_preC C549NLI202.piLit C549NLI202.preC fun _ => rfl)
      C549NLI202.piSJet rfl (fun _ _ => rfl) ⟨(60177902207681 : Int), 999999999999⟩ ⟨(30088951103841 : Int), 499999999999⟩ ⟨(24055714743717 : Int), 499999999999⟩ ⟨(2193752266049 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI202.leaf_pos x hmem

/-- Leaf `203` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI203.ctxC.D := hx
  have hsrc : (pnodes ⟨(12511302863983 : Int), 199999999999⟩ ⟨(15639128579979 : Int), 249999999999⟩ ⟨(50393133471061 : Int), 999999999999⟩ ⟨(14542581705713 : Int), 199999999999⟩).map PNode6.src = C549NLI203.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI203.c549Cert C549NLI203.ctxC
      C549NLI203.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI203.c549Cert C549NLI203.ctxC
      C549NLI203.sStepC C549NLI203.preC C549NLI203.hstepC
      C549NLI203.c549Check
      (hpre610_of_preC C549NLI203.piLit C549NLI203.preC fun _ => rfl)
      C549NLI203.piSJet rfl (fun _ _ => rfl) ⟨(12511302863983 : Int), 199999999999⟩ ⟨(15639128579979 : Int), 249999999999⟩ ⟨(50393133471061 : Int), 999999999999⟩ ⟨(14542581705713 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI203.leaf_pos x hmem

/-- Leaf `204` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI204.ctxC.D := hx
  have hsrc : (pnodes ⟨(12293027438533 : Int), 199999999999⟩ ⟨(30732568596333 : Int), 499999999999⟩ ⟨(6151685743417 : Int), 124999999999⟩ ⟨(71651650233179 : Int), 999999999999⟩).map PNode6.src = C549NLI204.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI204.c549Cert C549NLI204.ctxC
      C549NLI204.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI204.c549Cert C549NLI204.ctxC
      C549NLI204.sStepC C549NLI204.preC C549NLI204.hstepC
      C549NLI204.c549Check
      (hpre610_of_preC C549NLI204.piLit C549NLI204.preC fun _ => rfl)
      C549NLI204.piSJet rfl (fun _ _ => rfl) ⟨(12293027438533 : Int), 199999999999⟩ ⟨(30732568596333 : Int), 499999999999⟩ ⟨(6151685743417 : Int), 124999999999⟩ ⟨(71651650233179 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI204.leaf_pos x hmem

/-- Leaf `205` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI205.ctxC.D := hx
  have hsrc : (pnodes ⟨(6392692809719 : Int), 99999999999⟩ ⟨(63926928097191 : Int), 999999999999⟩ ⟨(51598933475817 : Int), 999999999999⟩ ⟨(37117564359899 : Int), 499999999999⟩).map PNode6.src = C549NLI205.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI205.c549Cert C549NLI205.ctxC
      C549NLI205.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI205.c549Cert C549NLI205.ctxC
      C549NLI205.sStepC C549NLI205.preC C549NLI205.hstepC
      C549NLI205.c549Check
      (hpre610_of_preC C549NLI205.piLit C549NLI205.preC fun _ => rfl)
      C549NLI205.piSJet rfl (fun _ _ => rfl) ⟨(6392692809719 : Int), 99999999999⟩ ⟨(63926928097191 : Int), 999999999999⟩ ⟨(51598933475817 : Int), 999999999999⟩ ⟨(37117564359899 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI205.leaf_pos x hmem

/-- Leaf `206` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI206.ctxC.D := hx
  have hsrc : (pnodes ⟨(15203009861431 : Int), 249999999999⟩ ⟨(2432481577829 : Int), 39999999999⟩ ⟨(48757370406561 : Int), 999999999999⟩ ⟨(17711096652477 : Int), 249999999999⟩).map PNode6.src = C549NLI206.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI206.c549Cert C549NLI206.ctxC
      C549NLI206.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI206.c549Cert C549NLI206.ctxC
      C549NLI206.sStepC C549NLI206.preC C549NLI206.hstepC
      C549NLI206.c549Check
      (hpre610_of_preC C549NLI206.piLit C549NLI206.preC fun _ => rfl)
      C549NLI206.piSJet rfl (fun _ _ => rfl) ⟨(15203009861431 : Int), 249999999999⟩ ⟨(2432481577829 : Int), 39999999999⟩ ⟨(48757370406561 : Int), 999999999999⟩ ⟨(17711096652477 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI206.leaf_pos x hmem

/-- Leaf `207` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI207.ctxC.D := hx
  have hsrc : (pnodes ⟨(6296490173817 : Int), 99999999999⟩ ⟨(62964901738171 : Int), 999999999999⟩ ⟨(3174717217949 : Int), 62499999999⟩ ⟨(73136703315271 : Int), 999999999999⟩).map PNode6.src = C549NLI207.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI207.c549Cert C549NLI207.ctxC
      C549NLI207.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI207.c549Cert C549NLI207.ctxC
      C549NLI207.sStepC C549NLI207.preC C549NLI207.hstepC
      C549NLI207.c549Check
      (hpre610_of_preC C549NLI207.piLit C549NLI207.preC fun _ => rfl)
      C549NLI207.piSJet rfl (fun _ _ => rfl) ⟨(6296490173817 : Int), 99999999999⟩ ⟨(62964901738171 : Int), 999999999999⟩ ⟨(3174717217949 : Int), 62499999999⟩ ⟨(73136703315271 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI207.leaf_pos x hmem

/-- Leaf `208` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI208.ctxC.D := hx
  have hsrc : (pnodes ⟨(62015932898267 : Int), 999999999999⟩ ⟨(15503983224567 : Int), 249999999999⟩ ⟨(49782375366203 : Int), 999999999999⟩ ⟨(2888229068307 : Int), 39999999999⟩).map PNode6.src = C549NLI208.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI208.c549Cert C549NLI208.ctxC
      C549NLI208.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI208.c549Cert C549NLI208.ctxC
      C549NLI208.sStepC C549NLI208.preC C549NLI208.hstepC
      C549NLI208.c549Check
      (hpre610_of_preC C549NLI208.piLit C549NLI208.preC fun _ => rfl)
      C549NLI208.piSJet rfl (fun _ _ => rfl) ⟨(62015932898267 : Int), 999999999999⟩ ⟨(15503983224567 : Int), 249999999999⟩ ⟨(49782375366203 : Int), 999999999999⟩ ⟨(2888229068307 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI208.leaf_pos x hmem

/-- Leaf `209` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI209.ctxC.D := hx
  have hsrc : (pnodes ⟨(64285975705451 : Int), 999999999999⟩ ⟨(16071493926363 : Int), 249999999999⟩ ⟨(51963012489033 : Int), 999999999999⟩ ⟨(9325049160283 : Int), 124999999999⟩).map PNode6.src = C549NLI209.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI209.c549Cert C549NLI209.ctxC
      C549NLI209.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI209.c549Cert C549NLI209.ctxC
      C549NLI209.sStepC C549NLI209.preC C549NLI209.hstepC
      C549NLI209.c549Check
      (hpre610_of_preC C549NLI209.piLit C549NLI209.preC fun _ => rfl)
      C549NLI209.piSJet rfl (fun _ _ => rfl) ⟨(64285975705451 : Int), 999999999999⟩ ⟨(16071493926363 : Int), 249999999999⟩ ⟨(51963012489033 : Int), 999999999999⟩ ⟨(9325049160283 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI209.leaf_pos x hmem

/-- Leaf `210` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI210.ctxC.D := hx
  have hsrc : (pnodes ⟨(62640012332533 : Int), 999999999999⟩ ⟨(31320006166267 : Int), 499999999999⟩ ⟨(50452782844149 : Int), 999999999999⟩ ⟨(72815238743831 : Int), 999999999999⟩).map PNode6.src = C549NLI210.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI210.c549Cert C549NLI210.ctxC
      C549NLI210.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI210.c549Cert C549NLI210.ctxC
      C549NLI210.sStepC C549NLI210.preC C549NLI210.hstepC
      C549NLI210.c549Check
      (hpre610_of_preC C549NLI210.piLit C549NLI210.preC fun _ => rfl)
      C549NLI210.piSJet rfl (fun _ _ => rfl) ⟨(62640012332533 : Int), 999999999999⟩ ⟨(31320006166267 : Int), 499999999999⟩ ⟨(50452782844149 : Int), 999999999999⟩ ⟨(72815238743831 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI210.leaf_pos x hmem

/-- Leaf `211` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI211.ctxC.D := hx
  have hsrc : (pnodes ⟨(2600893585761 : Int), 39999999999⟩ ⟨(32511169822013 : Int), 499999999999⟩ ⟨(52722123305731 : Int), 999999999999⟩ ⟨(7534047398113 : Int), 99999999999⟩).map PNode6.src = C549NLI211.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI211.c549Cert C549NLI211.ctxC
      C549NLI211.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI211.c549Cert C549NLI211.ctxC
      C549NLI211.sStepC C549NLI211.preC C549NLI211.hstepC
      C549NLI211.c549Check
      (hpre610_of_preC C549NLI211.piLit C549NLI211.preC fun _ => rfl)
      C549NLI211.piSJet rfl (fun _ _ => rfl) ⟨(2600893585761 : Int), 39999999999⟩ ⟨(32511169822013 : Int), 499999999999⟩ ⟨(52722123305731 : Int), 999999999999⟩ ⟨(7534047398113 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI211.leaf_pos x hmem

/-- Leaf `212` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI212.ctxC.D := hx
  have hsrc : (pnodes ⟨(32024727273181 : Int), 499999999999⟩ ⟨(64049454546363 : Int), 999999999999⟩ ⟨(51686294405497 : Int), 999999999999⟩ ⟨(37192715099873 : Int), 499999999999⟩).map PNode6.src = C549NLI212.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI212.c549Cert C549NLI212.ctxC
      C549NLI212.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI212.c549Cert C549NLI212.ctxC
      C549NLI212.sStepC C549NLI212.preC C549NLI212.hstepC
      C549NLI212.c549Check
      (hpre610_of_preC C549NLI212.piLit C549NLI212.preC fun _ => rfl)
      C549NLI212.piSJet rfl (fun _ _ => rfl) ⟨(32024727273181 : Int), 499999999999⟩ ⟨(64049454546363 : Int), 999999999999⟩ ⟨(51686294405497 : Int), 999999999999⟩ ⟨(37192715099873 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI212.leaf_pos x hmem

/-- Leaf `213` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI213.ctxC.D := hx
  have hsrc : (pnodes ⟨(3326673325283 : Int), 49999999999⟩ ⟨(66533466505661 : Int), 999999999999⟩ ⟨(27040256291843 : Int), 499999999999⟩ ⟨(1203094813867 : Int), 15624999999⟩).map PNode6.src = C549NLI213.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI213.c549Cert C549NLI213.ctxC
      C549NLI213.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI213.c549Cert C549NLI213.ctxC
      C549NLI213.sStepC C549NLI213.preC C549NLI213.hstepC
      C549NLI213.c549Check
      (hpre610_of_preC C549NLI213.piLit C549NLI213.preC fun _ => rfl)
      C549NLI213.piSJet rfl (fun _ _ => rfl) ⟨(3326673325283 : Int), 49999999999⟩ ⟨(66533466505661 : Int), 999999999999⟩ ⟨(27040256291843 : Int), 499999999999⟩ ⟨(1203094813867 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI213.leaf_pos x hmem

/-- Leaf `214` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI214.ctxC.D := hx
  have hsrc : (pnodes ⟨(12872183701967 : Int), 199999999999⟩ ⟨(16090229627459 : Int), 249999999999⟩ ⟨(51828566533087 : Int), 999999999999⟩ ⟨(74822826423391 : Int), 999999999999⟩).map PNode6.src = C549NLI214.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI214.c549Cert C549NLI214.ctxC
      C549NLI214.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI214.c549Cert C549NLI214.ctxC
      C549NLI214.sStepC C549NLI214.preC C549NLI214.hstepC
      C549NLI214.c549Check
      (hpre610_of_preC C549NLI214.piLit C549NLI214.preC fun _ => rfl)
      C549NLI214.piSJet rfl (fun _ _ => rfl) ⟨(12872183701967 : Int), 199999999999⟩ ⟨(16090229627459 : Int), 249999999999⟩ ⟨(51828566533087 : Int), 999999999999⟩ ⟨(74822826423391 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI214.leaf_pos x hmem

/-- Leaf `215` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI215.ctxC.D := hx
  have hsrc : (pnodes ⟨(33437388911263 : Int), 499999999999⟩ ⟨(66874777822527 : Int), 999999999999⟩ ⟨(5429019452261 : Int), 99999999999⟩ ⟨(193601501097 : Int), 2499999999⟩).map PNode6.src = C549NLI215.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI215.c549Cert C549NLI215.ctxC
      C549NLI215.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI215.c549Cert C549NLI215.ctxC
      C549NLI215.sStepC C549NLI215.preC C549NLI215.hstepC
      C549NLI215.c549Check
      (hpre610_of_preC C549NLI215.piLit C549NLI215.preC fun _ => rfl)
      C549NLI215.piSJet rfl (fun _ _ => rfl) ⟨(33437388911263 : Int), 499999999999⟩ ⟨(66874777822527 : Int), 999999999999⟩ ⟨(5429019452261 : Int), 99999999999⟩ ⟨(193601501097 : Int), 2499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI215.leaf_pos x hmem

/-- Leaf `216` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI216.ctxC.D := hx
  have hsrc : (pnodes ⟨(32663524401191 : Int), 499999999999⟩ ⟨(65327048802383 : Int), 999999999999⟩ ⟨(52474099179891 : Int), 999999999999⟩ ⟨(76037592845359 : Int), 999999999999⟩).map PNode6.src = C549NLI216.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI216.c549Cert C549NLI216.ctxC
      C549NLI216.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI216.c549Cert C549NLI216.ctxC
      C549NLI216.sStepC C549NLI216.preC C549NLI216.hstepC
      C549NLI216.c549Check
      (hpre610_of_preC C549NLI216.piLit C549NLI216.preC fun _ => rfl)
      C549NLI216.piSJet rfl (fun _ _ => rfl) ⟨(32663524401191 : Int), 499999999999⟩ ⟨(65327048802383 : Int), 999999999999⟩ ⟨(52474099179891 : Int), 999999999999⟩ ⟨(76037592845359 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI216.leaf_pos x hmem

/-- Leaf `217` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI217.ctxC.D := hx
  have hsrc : (pnodes ⟨(13594905931747 : Int), 199999999999⟩ ⟨(4248408103671 : Int), 62499999999⟩ ⟨(55137098614193 : Int), 999999999999⟩ ⟨(78746261632293 : Int), 999999999999⟩).map PNode6.src = C549NLI217.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI217.c549Cert C549NLI217.ctxC
      C549NLI217.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI217.c549Cert C549NLI217.ctxC
      C549NLI217.sStepC C549NLI217.preC C549NLI217.hstepC
      C549NLI217.c549Check
      (hpre610_of_preC C549NLI217.piLit C549NLI217.preC fun _ => rfl)
      C549NLI217.piSJet rfl (fun _ _ => rfl) ⟨(13594905931747 : Int), 199999999999⟩ ⟨(4248408103671 : Int), 62499999999⟩ ⟨(55137098614193 : Int), 999999999999⟩ ⟨(78746261632293 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI217.leaf_pos x hmem

/-- Leaf `218` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI218.ctxC.D := hx
  have hsrc : (pnodes ⟨(66443379350579 : Int), 999999999999⟩ ⟨(3322168967529 : Int), 49999999999⟩ ⟨(1345816995537 : Int), 24999999999⟩ ⟨(9627019189409 : Int), 124999999999⟩).map PNode6.src = C549NLI218.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI218.c549Cert C549NLI218.ctxC
      C549NLI218.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI218.c549Cert C549NLI218.ctxC
      C549NLI218.sStepC C549NLI218.preC C549NLI218.hstepC
      C549NLI218.c549Check
      (hpre610_of_preC C549NLI218.piLit C549NLI218.preC fun _ => rfl)
      C549NLI218.piSJet rfl (fun _ _ => rfl) ⟨(66443379350579 : Int), 999999999999⟩ ⟨(3322168967529 : Int), 49999999999⟩ ⟨(1345816995537 : Int), 24999999999⟩ ⟨(9627019189409 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI218.leaf_pos x hmem

/-- Leaf `219` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI219.ctxC.D := hx
  have hsrc : (pnodes ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(7057280896191 : Int), 124999999999⟩ ⟨(39910859604179 : Int), 499999999999⟩).map PNode6.src = C549NLI219.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI219.c549Cert C549NLI219.ctxC
      C549NLI219.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI219.c549Cert C549NLI219.ctxC
      C549NLI219.sStepC C549NLI219.preC C549NLI219.hstepC
      C549NLI219.c549Check
      (hpre610_of_preC C549NLI219.piLit C549NLI219.preC fun _ => rfl)
      C549NLI219.piSJet rfl (fun _ _ => rfl) ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(7057280896191 : Int), 124999999999⟩ ⟨(39910859604179 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI219.leaf_pos x hmem

/-- Leaf `220` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI220.ctxC.D := hx
  have hsrc : (pnodes ⟨(67696606126373 : Int), 999999999999⟩ ⟨(33848303063187 : Int), 499999999999⟩ ⟨(27414590319317 : Int), 499999999999⟩ ⟨(9810248079619 : Int), 124999999999⟩).map PNode6.src = C549NLI220.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI220.c549Cert C549NLI220.ctxC
      C549NLI220.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI220.c549Cert C549NLI220.ctxC
      C549NLI220.sStepC C549NLI220.preC C549NLI220.hstepC
      C549NLI220.c549Check
      (hpre610_of_preC C549NLI220.piLit C549NLI220.preC fun _ => rfl)
      C549NLI220.piSJet rfl (fun _ _ => rfl) ⟨(67696606126373 : Int), 999999999999⟩ ⟨(33848303063187 : Int), 499999999999⟩ ⟨(27414590319317 : Int), 499999999999⟩ ⟨(9810248079619 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI220.leaf_pos x hmem

/-- Leaf `221` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI221.ctxC.D := hx
  have hsrc : (pnodes ⟨(17625679750431 : Int), 249999999999⟩ ⟨(2820108760069 : Int), 39999999999⟩ ⟨(5761064765519 : Int), 99999999999⟩ ⟨(40688696372647 : Int), 499999999999⟩).map PNode6.src = C549NLI221.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI221.c549Cert C549NLI221.ctxC
      C549NLI221.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI221.c549Cert C549NLI221.ctxC
      C549NLI221.sStepC C549NLI221.preC C549NLI221.hstepC
      C549NLI221.c549Check
      (hpre610_of_preC C549NLI221.piLit C549NLI221.preC fun _ => rfl)
      C549NLI221.piSJet rfl (fun _ _ => rfl) ⟨(17625679750431 : Int), 249999999999⟩ ⟨(2820108760069 : Int), 39999999999⟩ ⟨(5761064765519 : Int), 99999999999⟩ ⟨(40688696372647 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI221.leaf_pos x hmem

/-- Leaf `222` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI222.ctxC.D := hx
  have hsrc : (pnodes ⟨(66948782160749 : Int), 999999999999⟩ ⟨(267795128643 : Int), 3999999999⟩ ⟨(27175525233361 : Int), 499999999999⟩ ⟨(7752575171373 : Int), 99999999999⟩).map PNode6.src = C549NLI222.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI222.c549Cert C549NLI222.ctxC
      C549NLI222.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI222.c549Cert C549NLI222.ctxC
      C549NLI222.sStepC C549NLI222.preC C549NLI222.hstepC
      C549NLI222.c549Check
      (hpre610_of_preC C549NLI222.piLit C549NLI222.preC fun _ => rfl)
      C549NLI222.piSJet rfl (fun _ _ => rfl) ⟨(66948782160749 : Int), 999999999999⟩ ⟨(267795128643 : Int), 3999999999⟩ ⟨(27175525233361 : Int), 499999999999⟩ ⟨(7752575171373 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI222.leaf_pos x hmem

/-- Leaf `223` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI223.ctxC.D := hx
  have hsrc : (pnodes ⟨(69468787550837 : Int), 999999999999⟩ ⟨(34734393775419 : Int), 499999999999⟩ ⟨(28400838650657 : Int), 499999999999⟩ ⟨(10019819689717 : Int), 124999999999⟩).map PNode6.src = C549NLI223.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI223.c549Cert C549NLI223.ctxC
      C549NLI223.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI223.c549Cert C549NLI223.ctxC
      C549NLI223.sStepC C549NLI223.preC C549NLI223.hstepC
      C549NLI223.c549Check
      (hpre610_of_preC C549NLI223.piLit C549NLI223.preC fun _ => rfl)
      C549NLI223.piSJet rfl (fun _ _ => rfl) ⟨(69468787550837 : Int), 999999999999⟩ ⟨(34734393775419 : Int), 499999999999⟩ ⟨(28400838650657 : Int), 499999999999⟩ ⟨(10019819689717 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI223.leaf_pos x hmem

/-- Leaf `224` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI224.ctxC.D := hx
  have hsrc : (pnodes ⟨(68120068484381 : Int), 999999999999⟩ ⟨(34060034242191 : Int), 499999999999⟩ ⟨(55267664274433 : Int), 999999999999⟩ ⟨(19726525204471 : Int), 249999999999⟩).map PNode6.src = C549NLI224.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI224.c549Cert C549NLI224.ctxC
      C549NLI224.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI224.c549Cert C549NLI224.ctxC
      C549NLI224.sStepC C549NLI224.preC C549NLI224.hstepC
      C549NLI224.c549Check
      (hpre610_of_preC C549NLI224.piLit C549NLI224.preC fun _ => rfl)
      C549NLI224.piSJet rfl (fun _ _ => rfl) ⟨(68120068484381 : Int), 999999999999⟩ ⟨(34060034242191 : Int), 499999999999⟩ ⟨(55267664274433 : Int), 999999999999⟩ ⟨(19726525204471 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI224.leaf_pos x hmem

/-- Leaf `225` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI225.ctxC.D := hx
  have hsrc : (pnodes ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(5787678590681 : Int), 99999999999⟩ ⟨(81685032621091 : Int), 999999999999⟩).map PNode6.src = C549NLI225.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI225.c549Cert C549NLI225.ctxC
      C549NLI225.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI225.c549Cert C549NLI225.ctxC
      C549NLI225.sStepC C549NLI225.preC C549NLI225.hstepC
      C549NLI225.c549Check
      (hpre610_of_preC C549NLI225.piLit C549NLI225.preC fun _ => rfl)
      C549NLI225.piSJet rfl (fun _ _ => rfl) ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(5787678590681 : Int), 99999999999⟩ ⟨(81685032621091 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI225.leaf_pos x hmem

/-- Leaf `226` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI226.ctxC.D := hx
  have hsrc : (pnodes ⟨(69177036506443 : Int), 999999999999⟩ ⟨(17294259126611 : Int), 249999999999⟩ ⟨(28242966315829 : Int), 499999999999⟩ ⟨(79876555849383 : Int), 999999999999⟩).map PNode6.src = C549NLI226.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI226.c549Cert C549NLI226.ctxC
      C549NLI226.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI226.c549Cert C549NLI226.ctxC
      C549NLI226.sStepC C549NLI226.preC C549NLI226.hstepC
      C549NLI226.c549Check
      (hpre610_of_preC C549NLI226.piLit C549NLI226.preC fun _ => rfl)
      C549NLI226.piSJet rfl (fun _ _ => rfl) ⟨(69177036506443 : Int), 999999999999⟩ ⟨(17294259126611 : Int), 249999999999⟩ ⟨(28242966315829 : Int), 499999999999⟩ ⟨(79876555849383 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI226.leaf_pos x hmem

/-- Leaf `227` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI227.ctxC.D := hx
  have hsrc : (pnodes ⟨(35944701726739 : Int), 499999999999⟩ ⟨(71889403453479 : Int), 999999999999⟩ ⟨(11822146690369 : Int), 199999999999⟩ ⟨(82716950189057 : Int), 999999999999⟩).map PNode6.src = C549NLI227.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI227.c549Cert C549NLI227.ctxC
      C549NLI227.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI227.c549Cert C549NLI227.ctxC
      C549NLI227.sStepC C549NLI227.preC C549NLI227.hstepC
      C549NLI227.c549Check
      (hpre610_of_preC C549NLI227.piLit C549NLI227.preC fun _ => rfl)
      C549NLI227.piSJet rfl (fun _ _ => rfl) ⟨(35944701726739 : Int), 499999999999⟩ ⟨(71889403453479 : Int), 999999999999⟩ ⟨(11822146690369 : Int), 199999999999⟩ ⟨(82716950189057 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI227.leaf_pos x hmem

/-- Leaf `228` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI228.ctxC.D := hx
  have hsrc : (pnodes ⟨(70586950744669 : Int), 999999999999⟩ ⟨(7058695074467 : Int), 99999999999⟩ ⟨(11533599938933 : Int), 199999999999⟩ ⟨(5092671297621 : Int), 62499999999⟩).map PNode6.src = C549NLI228.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI228.c549Cert C549NLI228.ctxC
      C549NLI228.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI228.c549Cert C549NLI228.ctxC
      C549NLI228.sStepC C549NLI228.preC C549NLI228.hstepC
      C549NLI228.c549Check
      (hpre610_of_preC C549NLI228.piLit C549NLI228.preC fun _ => rfl)
      C549NLI228.piSJet rfl (fun _ _ => rfl) ⟨(70586950744669 : Int), 999999999999⟩ ⟨(7058695074467 : Int), 99999999999⟩ ⟨(11533599938933 : Int), 199999999999⟩ ⟨(5092671297621 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI228.leaf_pos x hmem

/-- Leaf `229` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI229.ctxC.D := hx
  have hsrc : (pnodes ⟨(73430976255437 : Int), 999999999999⟩ ⟨(36715488127719 : Int), 499999999999⟩ ⟨(30230979336087 : Int), 499999999999⟩ ⟨(8443084804251 : Int), 99999999999⟩).map PNode6.src = C549NLI229.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI229.c549Cert C549NLI229.ctxC
      C549NLI229.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI229.c549Cert C549NLI229.ctxC
      C549NLI229.sStepC C549NLI229.preC C549NLI229.hstepC
      C549NLI229.c549Check
      (hpre610_of_preC C549NLI229.piLit C549NLI229.preC fun _ => rfl)
      C549NLI229.piSJet rfl (fun _ _ => rfl) ⟨(73430976255437 : Int), 999999999999⟩ ⟨(36715488127719 : Int), 499999999999⟩ ⟨(30230979336087 : Int), 499999999999⟩ ⟨(8443084804251 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI229.leaf_pos x hmem

/-- Leaf `230` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI230.ctxC.D := hx
  have hsrc : (pnodes ⟨(59096002585877 : Int), 999999999999⟩ ⟨(29548001292939 : Int), 499999999999⟩ ⟨(46433548503399 : Int), 999999999999⟩ ⟨(17372033229883 : Int), 249999999999⟩).map PNode6.src = C549NLI230.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI230.c549Cert C549NLI230.ctxC
      C549NLI230.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI230.c549Cert C549NLI230.ctxC
      C549NLI230.sStepC C549NLI230.preC C549NLI230.hstepC
      C549NLI230.c549Check
      (hpre610_of_preC C549NLI230.piLit C549NLI230.preC fun _ => rfl)
      C549NLI230.piSJet rfl (fun _ _ => rfl) ⟨(59096002585877 : Int), 999999999999⟩ ⟨(29548001292939 : Int), 499999999999⟩ ⟨(46433548503399 : Int), 999999999999⟩ ⟨(17372033229883 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI230.leaf_pos x hmem

/-- Leaf `231` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI231.ctxC.D := hx
  have hsrc : (pnodes ⟨(30046887938737 : Int), 499999999999⟩ ⟨(2403751035099 : Int), 39999999999⟩ ⟨(47183357763249 : Int), 999999999999⟩ ⟨(35342094408119 : Int), 499999999999⟩).map PNode6.src = C549NLI231.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI231.c549Cert C549NLI231.ctxC
      C549NLI231.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI231.c549Cert C549NLI231.ctxC
      C549NLI231.sStepC C549NLI231.preC C549NLI231.hstepC
      C549NLI231.c549Check
      (hpre610_of_preC C549NLI231.piLit C549NLI231.preC fun _ => rfl)
      C549NLI231.piSJet rfl (fun _ _ => rfl) ⟨(30046887938737 : Int), 499999999999⟩ ⟨(2403751035099 : Int), 39999999999⟩ ⟨(47183357763249 : Int), 999999999999⟩ ⟨(35342094408119 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI231.leaf_pos x hmem

/-- Leaf `232` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI232.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(12084953892729 : Int), 249999999999⟩ ⟨(67867845090853 : Int), 999999999999⟩).map PNode6.src = C549NLI232.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI232.c549Cert C549NLI232.ctxC
      C549NLI232.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI232.c549Cert C549NLI232.ctxC
      C549NLI232.sStepC C549NLI232.preC C549NLI232.hstepC
      C549NLI232.c549Check
      (hpre610_of_preC C549NLI232.piLit C549NLI232.preC fun _ => rfl)
      C549NLI232.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(12084953892729 : Int), 249999999999⟩ ⟨(67867845090853 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI232.leaf_pos x hmem

/-- Leaf `233` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI233.ctxC.D := hx
  have hsrc : (pnodes ⟨(61142467114727 : Int), 999999999999⟩ ⟨(7642808389341 : Int), 124999999999⟩ ⟨(2021546564459 : Int), 39999999999⟩ ⟨(8770196334371 : Int), 124999999999⟩).map PNode6.src = C549NLI233.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI233.c549Cert C549NLI233.ctxC
      C549NLI233.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI233.c549Cert C549NLI233.ctxC
      C549NLI233.sStepC C549NLI233.preC C549NLI233.hstepC
      C549NLI233.c549Check
      (hpre610_of_preC C549NLI233.piLit C549NLI233.preC fun _ => rfl)
      C549NLI233.piSJet rfl (fun _ _ => rfl) ⟨(61142467114727 : Int), 999999999999⟩ ⟨(7642808389341 : Int), 124999999999⟩ ⟨(2021546564459 : Int), 39999999999⟩ ⟨(8770196334371 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI233.leaf_pos x hmem

/-- Leaf `234` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI234.ctxC.D := hx
  have hsrc : (pnodes ⟨(61269134646453 : Int), 999999999999⟩ ⟨(30634567323227 : Int), 499999999999⟩ ⟨(48227464613033 : Int), 999999999999⟩ ⟨(8998198932329 : Int), 124999999999⟩).map PNode6.src = C549NLI234.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI234.c549Cert C549NLI234.ctxC
      C549NLI234.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI234.c549Cert C549NLI234.ctxC
      C549NLI234.sStepC C549NLI234.preC C549NLI234.hstepC
      C549NLI234.c549Check
      (hpre610_of_preC C549NLI234.piLit C549NLI234.preC fun _ => rfl)
      C549NLI234.piSJet rfl (fun _ _ => rfl) ⟨(61269134646453 : Int), 999999999999⟩ ⟨(30634567323227 : Int), 499999999999⟩ ⟨(48227464613033 : Int), 999999999999⟩ ⟨(8998198932329 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI234.leaf_pos x hmem

/-- Leaf `235` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI235.ctxC.D := hx
  have hsrc : (pnodes ⟨(30655945089151 : Int), 499999999999⟩ ⟨(61311890178303 : Int), 999999999999⟩ ⟨(12150243224821 : Int), 249999999999⟩ ⟨(35903485860413 : Int), 499999999999⟩).map PNode6.src = C549NLI235.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI235.c549Cert C549NLI235.ctxC
      C549NLI235.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI235.c549Cert C549NLI235.ctxC
      C549NLI235.sStepC C549NLI235.preC C549NLI235.hstepC
      C549NLI235.c549Check
      (hpre610_of_preC C549NLI235.piLit C549NLI235.preC fun _ => rfl)
      C549NLI235.piSJet rfl (fun _ _ => rfl) ⟨(30655945089151 : Int), 499999999999⟩ ⟨(61311890178303 : Int), 999999999999⟩ ⟨(12150243224821 : Int), 249999999999⟩ ⟨(35903485860413 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI235.leaf_pos x hmem

/-- Leaf `236` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI236.ctxC.D := hx
  have hsrc : (pnodes ⟨(15623054663041 : Int), 249999999999⟩ ⟨(12498443730433 : Int), 199999999999⟩ ⟨(24767674702863 : Int), 499999999999⟩ ⟨(36595095106423 : Int), 499999999999⟩).map PNode6.src = C549NLI236.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI236.c549Cert C549NLI236.ctxC
      C549NLI236.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI236.c549Cert C549NLI236.ctxC
      C549NLI236.sStepC C549NLI236.preC C549NLI236.hstepC
      C549NLI236.c549Check
      (hpre610_of_preC C549NLI236.piLit C549NLI236.preC fun _ => rfl)
      C549NLI236.piSJet rfl (fun _ _ => rfl) ⟨(15623054663041 : Int), 249999999999⟩ ⟨(12498443730433 : Int), 199999999999⟩ ⟨(24767674702863 : Int), 499999999999⟩ ⟨(36595095106423 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI236.leaf_pos x hmem

/-- Leaf `237` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI237.ctxC.D := hx
  have hsrc : (pnodes ⟨(15623054663041 : Int), 249999999999⟩ ⟨(12498443730433 : Int), 199999999999⟩ ⟨(4959986738573 : Int), 99999999999⟩ ⟨(73146482755209 : Int), 999999999999⟩).map PNode6.src = C549NLI237.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI237.c549Cert C549NLI237.ctxC
      C549NLI237.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI237.c549Cert C549NLI237.ctxC
      C549NLI237.sStepC C549NLI237.preC C549NLI237.hstepC
      C549NLI237.c549Check
      (hpre610_of_preC C549NLI237.piLit C549NLI237.preC fun _ => rfl)
      C549NLI237.piSJet rfl (fun _ _ => rfl) ⟨(15623054663041 : Int), 249999999999⟩ ⟨(12498443730433 : Int), 199999999999⟩ ⟨(4959986738573 : Int), 99999999999⟩ ⟨(73146482755209 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI237.leaf_pos x hmem

/-- Leaf `238` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI238.ctxC.D := hx
  have hsrc : (pnodes ⟨(63836725248361 : Int), 999999999999⟩ ⟨(31918362624181 : Int), 499999999999⟩ ⟨(25372769915137 : Int), 499999999999⟩ ⟨(37333447363603 : Int), 499999999999⟩).map PNode6.src = C549NLI238.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI238.c549Cert C549NLI238.ctxC
      C549NLI238.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI238.c549Cert C549NLI238.ctxC
      C549NLI238.sStepC C549NLI238.preC C549NLI238.hstepC
      C549NLI238.c549Check
      (hpre610_of_preC C549NLI238.piLit C549NLI238.preC fun _ => rfl)
      C549NLI238.piSJet rfl (fun _ _ => rfl) ⟨(63836725248361 : Int), 999999999999⟩ ⟨(31918362624181 : Int), 499999999999⟩ ⟨(25372769915137 : Int), 499999999999⟩ ⟨(37333447363603 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI238.leaf_pos x hmem

/-- Leaf `239` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI239.ctxC.D := hx
  have hsrc : (pnodes ⟨(15233830240573 : Int), 249999999999⟩ ⟨(60935320962293 : Int), 999999999999⟩ ⟨(9604706465689 : Int), 199999999999⟩ ⟨(1118030388353 : Int), 15624999999⟩).map PNode6.src = C549NLI239.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI239.c549Cert C549NLI239.ctxC
      C549NLI239.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI239.c549Cert C549NLI239.ctxC
      C549NLI239.sStepC C549NLI239.preC C549NLI239.hstepC
      C549NLI239.c549Check
      (hpre610_of_preC C549NLI239.piLit C549NLI239.preC fun _ => rfl)
      C549NLI239.piSJet rfl (fun _ _ => rfl) ⟨(15233830240573 : Int), 249999999999⟩ ⟨(60935320962293 : Int), 999999999999⟩ ⟨(9604706465689 : Int), 199999999999⟩ ⟨(1118030388353 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI239.leaf_pos x hmem

/-- Leaf `240` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI240.ctxC.D := hx
  have hsrc : (pnodes ⟨(61804868581181 : Int), 999999999999⟩ ⟨(30902434290591 : Int), 499999999999⟩ ⟨(48611853857493 : Int), 999999999999⟩ ⟨(72640011186757 : Int), 999999999999⟩).map PNode6.src = C549NLI240.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI240.c549Cert C549NLI240.ctxC
      C549NLI240.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI240.c549Cert C549NLI240.ctxC
      C549NLI240.sStepC C549NLI240.preC C549NLI240.hstepC
      C549NLI240.c549Check
      (hpre610_of_preC C549NLI240.piLit C549NLI240.preC fun _ => rfl)
      C549NLI240.piSJet rfl (fun _ _ => rfl) ⟨(61804868581181 : Int), 999999999999⟩ ⟨(30902434290591 : Int), 499999999999⟩ ⟨(48611853857493 : Int), 999999999999⟩ ⟨(72640011186757 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI240.leaf_pos x hmem

/-- Leaf `241` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI241.ctxC.D := hx
  have hsrc : (pnodes ⟨(31082429466631 : Int), 499999999999⟩ ⟨(62164858933263 : Int), 999999999999⟩ ⟨(98226932643 : Int), 1999999999⟩ ⟨(72916437092549 : Int), 999999999999⟩).map PNode6.src = C549NLI241.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI241.c549Cert C549NLI241.ctxC
      C549NLI241.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI241.c549Cert C549NLI241.ctxC
      C549NLI241.sStepC C549NLI241.preC C549NLI241.hstepC
      C549NLI241.c549Check
      (hpre610_of_preC C549NLI241.piLit C549NLI241.preC fun _ => rfl)
      C549NLI241.piSJet rfl (fun _ _ => rfl) ⟨(31082429466631 : Int), 499999999999⟩ ⟨(62164858933263 : Int), 999999999999⟩ ⟨(98226932643 : Int), 1999999999⟩ ⟨(72916437092549 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI241.leaf_pos x hmem

/-- Leaf `242` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI242.ctxC.D := hx
  have hsrc : (pnodes ⟨(63232928629027 : Int), 999999999999⟩ ⟨(15808232157257 : Int), 249999999999⟩ ⟨(49944450268929 : Int), 999999999999⟩ ⟨(14835576717259 : Int), 199999999999⟩).map PNode6.src = C549NLI242.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI242.c549Cert C549NLI242.ctxC
      C549NLI242.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI242.c549Cert C549NLI242.ctxC
      C549NLI242.sStepC C549NLI242.preC C549NLI242.hstepC
      C549NLI242.c549Check
      (hpre610_of_preC C549NLI242.piLit C549NLI242.preC fun _ => rfl)
      C549NLI242.piSJet rfl (fun _ _ => rfl) ⟨(63232928629027 : Int), 999999999999⟩ ⟨(15808232157257 : Int), 249999999999⟩ ⟨(49944450268929 : Int), 999999999999⟩ ⟨(14835576717259 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI242.leaf_pos x hmem

/-- Leaf `243` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI243.ctxC.D := hx
  have hsrc : (pnodes ⟨(12660377298699 : Int), 199999999999⟩ ⟨(7912735811687 : Int), 124999999999⟩ ⟨(25168140814499 : Int), 499999999999⟩ ⟨(74030510055227 : Int), 999999999999⟩).map PNode6.src = C549NLI243.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI243.c549Cert C549NLI243.ctxC
      C549NLI243.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI243.c549Cert C549NLI243.ctxC
      C549NLI243.sStepC C549NLI243.preC C549NLI243.hstepC
      C549NLI243.c549Check
      (hpre610_of_preC C549NLI243.piLit C549NLI243.preC fun _ => rfl)
      C549NLI243.piSJet rfl (fun _ _ => rfl) ⟨(12660377298699 : Int), 199999999999⟩ ⟨(7912735811687 : Int), 124999999999⟩ ⟨(25168140814499 : Int), 499999999999⟩ ⟨(74030510055227 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI243.leaf_pos x hmem

/-- Leaf `244` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI244.ctxC.D := hx
  have hsrc : (pnodes ⟨(1005908686797 : Int), 15624999999⟩ ⟨(64378155955009 : Int), 999999999999⟩ ⟨(12785102421789 : Int), 249999999999⟩ ⟨(2353884842743 : Int), 31249999999⟩).map PNode6.src = C549NLI244.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI244.c549Cert C549NLI244.ctxC
      C549NLI244.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI244.c549Cert C549NLI244.ctxC
      C549NLI244.sStepC C549NLI244.preC C549NLI244.hstepC
      C549NLI244.c549Check
      (hpre610_of_preC C549NLI244.piLit C549NLI244.preC fun _ => rfl)
      C549NLI244.piSJet rfl (fun _ _ => rfl) ⟨(1005908686797 : Int), 15624999999⟩ ⟨(64378155955009 : Int), 999999999999⟩ ⟨(12785102421789 : Int), 249999999999⟩ ⟨(2353884842743 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI244.leaf_pos x hmem

/-- Leaf `245` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI245.ctxC.D := hx
  have hsrc : (pnodes ⟨(64669975742853 : Int), 999999999999⟩ ⟨(32334987871427 : Int), 499999999999⟩ ⟨(5155684162161 : Int), 99999999999⟩ ⟨(75540079475513 : Int), 999999999999⟩).map PNode6.src = C549NLI245.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI245.c549Cert C549NLI245.ctxC
      C549NLI245.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI245.c549Cert C549NLI245.ctxC
      C549NLI245.sStepC C549NLI245.preC C549NLI245.hstepC
      C549NLI245.c549Check
      (hpre610_of_preC C549NLI245.piLit C549NLI245.preC fun _ => rfl)
      C549NLI245.piSJet rfl (fun _ _ => rfl) ⟨(64669975742853 : Int), 999999999999⟩ ⟨(32334987871427 : Int), 499999999999⟩ ⟨(5155684162161 : Int), 99999999999⟩ ⟨(75540079475513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI245.leaf_pos x hmem

/-- Leaf `246` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI246.ctxC.D := hx
  have hsrc : (pnodes ⟨(16482621587533 : Int), 249999999999⟩ ⟨(65930486350133 : Int), 999999999999⟩ ⟨(52586027108851 : Int), 999999999999⟩ ⟨(15399178956863 : Int), 199999999999⟩).map PNode6.src = C549NLI246.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI246.c549Cert C549NLI246.ctxC
      C549NLI246.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI246.c549Cert C549NLI246.ctxC
      C549NLI246.sStepC C549NLI246.preC C549NLI246.hstepC
      C549NLI246.c549Check
      (hpre610_of_preC C549NLI246.piLit C549NLI246.preC fun _ => rfl)
      C549NLI246.piSJet rfl (fun _ _ => rfl) ⟨(16482621587533 : Int), 249999999999⟩ ⟨(65930486350133 : Int), 999999999999⟩ ⟨(52586027108851 : Int), 999999999999⟩ ⟨(15399178956863 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI246.leaf_pos x hmem

/-- Leaf `247` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI247.ctxC.D := hx
  have hsrc : (pnodes ⟨(64971126314461 : Int), 999999999999⟩ ⟨(32485563157231 : Int), 499999999999⟩ ⟨(51687230304163 : Int), 999999999999⟩ ⟨(9495825343131 : Int), 124999999999⟩).map PNode6.src = C549NLI247.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI247.c549Cert C549NLI247.ctxC
      C549NLI247.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI247.c549Cert C549NLI247.ctxC
      C549NLI247.sStepC C549NLI247.preC C549NLI247.hstepC
      C549NLI247.c549Check
      (hpre610_of_preC C549NLI247.piLit C549NLI247.preC fun _ => rfl)
      C549NLI247.piSJet rfl (fun _ _ => rfl) ⟨(64971126314461 : Int), 999999999999⟩ ⟨(32485563157231 : Int), 499999999999⟩ ⟨(51687230304163 : Int), 999999999999⟩ ⟨(9495825343131 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI247.leaf_pos x hmem

/-- Leaf `248` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI248.ctxC.D := hx
  have hsrc : (pnodes ⟨(66282097776641 : Int), 999999999999⟩ ⟨(33141048888321 : Int), 499999999999⟩ ⟨(52798692387721 : Int), 999999999999⟩ ⟨(15490553319351 : Int), 199999999999⟩).map PNode6.src = C549NLI248.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI248.c549Cert C549NLI248.ctxC
      C549NLI248.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI248.c549Cert C549NLI248.ctxC
      C549NLI248.sStepC C549NLI248.preC C549NLI248.hstepC
      C549NLI248.c549Check
      (hpre610_of_preC C549NLI248.piLit C549NLI248.preC fun _ => rfl)
      C549NLI248.piSJet rfl (fun _ _ => rfl) ⟨(66282097776641 : Int), 999999999999⟩ ⟨(33141048888321 : Int), 499999999999⟩ ⟨(52798692387721 : Int), 999999999999⟩ ⟨(15490553319351 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI248.leaf_pos x hmem

/-- Leaf `249` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI249.ctxC.D := hx
  have hsrc : (pnodes ⟨(3226125219603 : Int), 49999999999⟩ ⟨(64522504392061 : Int), 999999999999⟩ ⟨(3340083928323 : Int), 62499999999⟩ ⟨(36980839701449 : Int), 499999999999⟩).map PNode6.src = C549NLI249.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI249.c549Cert C549NLI249.ctxC
      C549NLI249.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI249.c549Cert C549NLI249.ctxC
      C549NLI249.sStepC C549NLI249.preC C549NLI249.hstepC
      C549NLI249.c549Check
      (hpre610_of_preC C549NLI249.piLit C549NLI249.preC fun _ => rfl)
      C549NLI249.piSJet rfl (fun _ _ => rfl) ⟨(3226125219603 : Int), 49999999999⟩ ⟨(64522504392061 : Int), 999999999999⟩ ⟨(3340083928323 : Int), 62499999999⟩ ⟨(36980839701449 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI249.leaf_pos x hmem

/-- Leaf `250` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI250.ctxC.D := hx
  have hsrc : (pnodes ⟨(1342763621411 : Int), 19999999999⟩ ⟨(67138181070551 : Int), 999999999999⟩ ⟨(11209343122837 : Int), 199999999999⟩ ⟨(19160239403167 : Int), 249999999999⟩).map PNode6.src = C549NLI250.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI250.c549Cert C549NLI250.ctxC
      C549NLI250.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI250.c549Cert C549NLI250.ctxC
      C549NLI250.sStepC C549NLI250.preC C549NLI250.hstepC
      C549NLI250.c549Check
      (hpre610_of_preC C549NLI250.piLit C549NLI250.preC fun _ => rfl)
      C549NLI250.piSJet rfl (fun _ _ => rfl) ⟨(1342763621411 : Int), 19999999999⟩ ⟨(67138181070551 : Int), 999999999999⟩ ⟨(11209343122837 : Int), 199999999999⟩ ⟨(19160239403167 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI250.leaf_pos x hmem

/-- Leaf `251` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI251.ctxC.D := hx
  have hsrc : (pnodes ⟨(67420906763291 : Int), 999999999999⟩ ⟨(16855226690823 : Int), 249999999999⟩ ⟨(6715419803251 : Int), 124999999999⟩ ⟨(78771556395691 : Int), 999999999999⟩).map PNode6.src = C549NLI251.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI251.c549Cert C549NLI251.ctxC
      C549NLI251.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI251.c549Cert C549NLI251.ctxC
      C549NLI251.sStepC C549NLI251.preC C549NLI251.hstepC
      C549NLI251.c549Check
      (hpre610_of_preC C549NLI251.piLit C549NLI251.preC fun _ => rfl)
      C549NLI251.piSJet rfl (fun _ _ => rfl) ⟨(67420906763291 : Int), 999999999999⟩ ⟨(16855226690823 : Int), 249999999999⟩ ⟨(6715419803251 : Int), 124999999999⟩ ⟨(78771556395691 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI251.leaf_pos x hmem

/-- Leaf `252` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI252.ctxC.D := hx
  have hsrc : (pnodes ⟨(67494431773941 : Int), 999999999999⟩ ⟨(33747215886971 : Int), 499999999999⟩ ⟨(27084264983777 : Int), 499999999999⟩ ⟨(7859241058861 : Int), 99999999999⟩).map PNode6.src = C549NLI252.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI252.c549Cert C549NLI252.ctxC
      C549NLI252.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI252.c549Cert C549NLI252.ctxC
      C549NLI252.sStepC C549NLI252.preC C549NLI252.hstepC
      C549NLI252.c549Check
      (hpre610_of_preC C549NLI252.piLit C549NLI252.preC fun _ => rfl)
      C549NLI252.piSJet rfl (fun _ _ => rfl) ⟨(67494431773941 : Int), 999999999999⟩ ⟨(33747215886971 : Int), 499999999999⟩ ⟨(27084264983777 : Int), 499999999999⟩ ⟨(7859241058861 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI252.leaf_pos x hmem

/-- Leaf `253` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI253.ctxC.D := hx
  have hsrc : (pnodes ⟨(68953130899929 : Int), 999999999999⟩ ⟨(6895313089993 : Int), 99999999999⟩ ⟨(55429561918559 : Int), 999999999999⟩ ⟨(40114312244267 : Int), 499999999999⟩).map PNode6.src = C549NLI253.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI253.c549Cert C549NLI253.ctxC
      C549NLI253.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI253.c549Cert C549NLI253.ctxC
      C549NLI253.sStepC C549NLI253.preC C549NLI253.hstepC
      C549NLI253.c549Check
      (hpre610_of_preC C549NLI253.piLit C549NLI253.preC fun _ => rfl)
      C549NLI253.piSJet rfl (fun _ _ => rfl) ⟨(68953130899929 : Int), 999999999999⟩ ⟨(6895313089993 : Int), 99999999999⟩ ⟨(55429561918559 : Int), 999999999999⟩ ⟨(40114312244267 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI253.leaf_pos x hmem

/-- Leaf `254` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI254.ctxC.D := hx
  have hsrc : (pnodes ⟨(68641983604769 : Int), 999999999999⟩ ⟨(6864198360477 : Int), 99999999999⟩ ⟨(55046799969809 : Int), 999999999999⟩ ⟨(39979037130347 : Int), 499999999999⟩).map PNode6.src = C549NLI254.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI254.c549Cert C549NLI254.ctxC
      C549NLI254.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI254.c549Cert C549NLI254.ctxC
      C549NLI254.sStepC C549NLI254.preC C549NLI254.hstepC
      C549NLI254.c549Check
      (hpre610_of_preC C549NLI254.piLit C549NLI254.preC fun _ => rfl)
      C549NLI254.piSJet rfl (fun _ _ => rfl) ⟨(68641983604769 : Int), 999999999999⟩ ⟨(6864198360477 : Int), 99999999999⟩ ⟨(55046799969809 : Int), 999999999999⟩ ⟨(39979037130347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI254.leaf_pos x hmem

/-- Leaf `255` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI255.ctxC.D := hx
  have hsrc : (pnodes ⟨(17574281586533 : Int), 249999999999⟩ ⟨(70297126346133 : Int), 999999999999⟩ ⟨(28293231935609 : Int), 499999999999⟩ ⟨(16347897787299 : Int), 199999999999⟩).map PNode6.src = C549NLI255.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI255.c549Cert C549NLI255.ctxC
      C549NLI255.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI255.c549Cert C549NLI255.ctxC
      C549NLI255.sStepC C549NLI255.preC C549NLI255.hstepC
      C549NLI255.c549Check
      (hpre610_of_preC C549NLI255.piLit C549NLI255.preC fun _ => rfl)
      C549NLI255.piSJet rfl (fun _ _ => rfl) ⟨(17574281586533 : Int), 249999999999⟩ ⟨(70297126346133 : Int), 999999999999⟩ ⟨(28293231935609 : Int), 499999999999⟩ ⟨(16347897787299 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI255.leaf_pos x hmem

/-- Leaf `256` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI256.ctxC.D := hx
  have hsrc : (pnodes ⟨(67194108793239 : Int), 999999999999⟩ ⟨(1679852719831 : Int), 24999999999⟩ ⟨(53737930271629 : Int), 999999999999⟩ ⟨(1567460540257 : Int), 19999999999⟩).map PNode6.src = C549NLI256.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI256.c549Cert C549NLI256.ctxC
      C549NLI256.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI256.c549Cert C549NLI256.ctxC
      C549NLI256.sStepC C549NLI256.preC C549NLI256.hstepC
      C549NLI256.c549Check
      (hpre610_of_preC C549NLI256.piLit C549NLI256.preC fun _ => rfl)
      C549NLI256.piSJet rfl (fun _ _ => rfl) ⟨(67194108793239 : Int), 999999999999⟩ ⟨(1679852719831 : Int), 24999999999⟩ ⟨(53737930271629 : Int), 999999999999⟩ ⟨(1567460540257 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI256.leaf_pos x hmem

/-- Leaf `257` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI257.ctxC.D := hx
  have hsrc : (pnodes ⟨(34195079922501 : Int), 499999999999⟩ ⟨(68390159845003 : Int), 999999999999⟩ ⟨(54705834663569 : Int), 999999999999⟩ ⟨(15952052634081 : Int), 199999999999⟩).map PNode6.src = C549NLI257.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI257.c549Cert C549NLI257.ctxC
      C549NLI257.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI257.c549Cert C549NLI257.ctxC
      C549NLI257.sStepC C549NLI257.preC C549NLI257.hstepC
      C549NLI257.c549Check
      (hpre610_of_preC C549NLI257.piLit C549NLI257.preC fun _ => rfl)
      C549NLI257.piSJet rfl (fun _ _ => rfl) ⟨(34195079922501 : Int), 499999999999⟩ ⟨(68390159845003 : Int), 999999999999⟩ ⟨(54705834663569 : Int), 999999999999⟩ ⟨(15952052634081 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI257.leaf_pos x hmem

/-- Leaf `258` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI258.ctxC.D := hx
  have hsrc : (pnodes ⟨(34195079922501 : Int), 499999999999⟩ ⟨(68390159845003 : Int), 999999999999⟩ ⟨(2735902994361 : Int), 49999999999⟩ ⟨(39875938388421 : Int), 499999999999⟩).map PNode6.src = C549NLI258.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI258.c549Cert C549NLI258.ctxC
      C549NLI258.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI258.c549Cert C549NLI258.ctxC
      C549NLI258.sStepC C549NLI258.preC C549NLI258.hstepC
      C549NLI258.c549Check
      (hpre610_of_preC C549NLI258.piLit C549NLI258.preC fun _ => rfl)
      C549NLI258.piSJet rfl (fun _ _ => rfl) ⟨(34195079922501 : Int), 499999999999⟩ ⟨(68390159845003 : Int), 999999999999⟩ ⟨(2735902994361 : Int), 49999999999⟩ ⟨(39875938388421 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI258.leaf_pos x hmem

/-- Leaf `259` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI259.ctxC.D := hx
  have hsrc : (pnodes ⟨(69815966649767 : Int), 999999999999⟩ ⟨(8726995831221 : Int), 124999999999⟩ ⟨(5597970416249 : Int), 99999999999⟩ ⟨(40665744553503 : Int), 499999999999⟩).map PNode6.src = C549NLI259.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI259.c549Cert C549NLI259.ctxC
      C549NLI259.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI259.c549Cert C549NLI259.ctxC
      C549NLI259.sStepC C549NLI259.preC C549NLI259.hstepC
      C549NLI259.c549Check
      (hpre610_of_preC C549NLI259.piLit C549NLI259.preC fun _ => rfl)
      C549NLI259.piSJet rfl (fun _ _ => rfl) ⟨(69815966649767 : Int), 999999999999⟩ ⟨(8726995831221 : Int), 124999999999⟩ ⟨(5597970416249 : Int), 99999999999⟩ ⟨(40665744553503 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI259.leaf_pos x hmem

/-- Leaf `260` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI260.ctxC.D := hx
  have hsrc : (pnodes ⟨(8732328084253 : Int), 124999999999⟩ ⟨(2794344986961 : Int), 39999999999⟩ ⟨(56360100923497 : Int), 999999999999⟩ ⟨(40570906776241 : Int), 499999999999⟩).map PNode6.src = C549NLI260.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI260.c549Cert C549NLI260.ctxC
      C549NLI260.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI260.c549Cert C549NLI260.ctxC
      C549NLI260.sStepC C549NLI260.preC C549NLI260.hstepC
      C549NLI260.c549Check
      (hpre610_of_preC C549NLI260.piLit C549NLI260.preC fun _ => rfl)
      C549NLI260.piSJet rfl (fun _ _ => rfl) ⟨(8732328084253 : Int), 124999999999⟩ ⟨(2794344986961 : Int), 39999999999⟩ ⟨(56360100923497 : Int), 999999999999⟩ ⟨(40570906776241 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI260.leaf_pos x hmem

/-- Leaf `261` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI261.ctxC.D := hx
  have hsrc : (pnodes ⟨(17806812719021 : Int), 249999999999⟩ ⟨(14245450175217 : Int), 199999999999⟩ ⟨(1796535994023 : Int), 31249999999⟩ ⟨(20678551628199 : Int), 249999999999⟩).map PNode6.src = C549NLI261.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI261.c549Cert C549NLI261.ctxC
      C549NLI261.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI261.c549Cert C549NLI261.ctxC
      C549NLI261.sStepC C549NLI261.preC C549NLI261.hstepC
      C549NLI261.c549Check
      (hpre610_of_preC C549NLI261.piLit C549NLI261.preC fun _ => rfl)
      C549NLI261.piSJet rfl (fun _ _ => rfl) ⟨(17806812719021 : Int), 249999999999⟩ ⟨(14245450175217 : Int), 199999999999⟩ ⟨(1796535994023 : Int), 31249999999⟩ ⟨(20678551628199 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI261.leaf_pos x hmem

/-- Leaf `262` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI262.ctxC.D := hx
  have hsrc : (pnodes ⟨(17806812719021 : Int), 249999999999⟩ ⟨(14245450175217 : Int), 199999999999⟩ ⟨(1797768008747 : Int), 31249999999⟩ ⟨(82686791242233 : Int), 999999999999⟩).map PNode6.src = C549NLI262.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI262.c549Cert C549NLI262.ctxC
      C549NLI262.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI262.c549Cert C549NLI262.ctxC
      C549NLI262.sStepC C549NLI262.preC C549NLI262.hstepC
      C549NLI262.c549Check
      (hpre610_of_preC C549NLI262.piLit C549NLI262.preC fun _ => rfl)
      C549NLI262.piSJet rfl (fun _ _ => rfl) ⟨(17806812719021 : Int), 249999999999⟩ ⟨(14245450175217 : Int), 199999999999⟩ ⟨(1797768008747 : Int), 31249999999⟩ ⟨(82686791242233 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI262.leaf_pos x hmem

/-- Leaf `263` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI263.ctxC.D := hx
  have hsrc : (pnodes ⟨(72810058521417 : Int), 999999999999⟩ ⟨(36405029260709 : Int), 499999999999⟩ ⟨(58925008998197 : Int), 999999999999⟩ ⟨(21110501767999 : Int), 249999999999⟩).map PNode6.src = C549NLI263.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI263.c549Cert C549NLI263.ctxC
      C549NLI263.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI263.c549Cert C549NLI263.ctxC
      C549NLI263.sStepC C549NLI263.preC C549NLI263.hstepC
      C549NLI263.c549Check
      (hpre610_of_preC C549NLI263.piLit C549NLI263.preC fun _ => rfl)
      C549NLI263.piSJet rfl (fun _ _ => rfl) ⟨(72810058521417 : Int), 999999999999⟩ ⟨(36405029260709 : Int), 499999999999⟩ ⟨(58925008998197 : Int), 999999999999⟩ ⟨(21110501767999 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI263.leaf_pos x hmem

/-- Leaf `264` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI264.ctxC.D := hx
  have hsrc : (pnodes ⟨(62349971749869 : Int), 999999999999⟩ ⟨(6234997174987 : Int), 99999999999⟩ ⟨(10035338905469 : Int), 199999999999⟩ ⟨(4531718631253 : Int), 62499999999⟩).map PNode6.src = C549NLI264.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI264.c549Cert C549NLI264.ctxC
      C549NLI264.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI264.c549Cert C549NLI264.ctxC
      C549NLI264.sStepC C549NLI264.preC C549NLI264.hstepC
      C549NLI264.c549Check
      (hpre610_of_preC C549NLI264.piLit C549NLI264.preC fun _ => rfl)
      C549NLI264.piSJet rfl (fun _ _ => rfl) ⟨(62349971749869 : Int), 999999999999⟩ ⟨(6234997174987 : Int), 99999999999⟩ ⟨(10035338905469 : Int), 199999999999⟩ ⟨(4531718631253 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI264.leaf_pos x hmem

/-- Leaf `265` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI265.ctxC.D := hx
  have hsrc : (pnodes ⟨(31793988664099 : Int), 499999999999⟩ ⟨(63587977328199 : Int), 999999999999⟩ ⟨(25610742610009 : Int), 499999999999⟩ ⟨(7391360614419 : Int), 99999999999⟩).map PNode6.src = C549NLI265.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI265.c549Cert C549NLI265.ctxC
      C549NLI265.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI265.c549Cert C549NLI265.ctxC
      C549NLI265.sStepC C549NLI265.preC C549NLI265.hstepC
      C549NLI265.c549Check
      (hpre610_of_preC C549NLI265.piLit C549NLI265.preC fun _ => rfl)
      C549NLI265.piSJet rfl (fun _ _ => rfl) ⟨(31793988664099 : Int), 499999999999⟩ ⟨(63587977328199 : Int), 999999999999⟩ ⟨(25610742610009 : Int), 499999999999⟩ ⟨(7391360614419 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI265.leaf_pos x hmem

/-- Leaf `266` (= `leafB 119`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf119 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 119).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI266.ctxC.D := hx
  have hsrc : (pnodes ⟨(31793988664099 : Int), 499999999999⟩ ⟨(63587977328199 : Int), 999999999999⟩ ⟨(25632864945463 : Int), 499999999999⟩ ⟨(73882925362587 : Int), 999999999999⟩).map PNode6.src = C549NLI266.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI266.c549Cert C549NLI266.ctxC
      C549NLI266.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI266.c549Cert C549NLI266.ctxC
      C549NLI266.sStepC C549NLI266.preC C549NLI266.hstepC
      C549NLI266.c549Check
      (hpre610_of_preC C549NLI266.piLit C549NLI266.preC fun _ => rfl)
      C549NLI266.piSJet rfl (fun _ _ => rfl) ⟨(31793988664099 : Int), 499999999999⟩ ⟨(63587977328199 : Int), 999999999999⟩ ⟨(25632864945463 : Int), 499999999999⟩ ⟨(73882925362587 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI266.leaf_pos x hmem

/-- Leaf `267` (= `leafB 120`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf120 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 120).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI267.ctxC.D := hx
  have hsrc : (pnodes ⟨(64931457863373 : Int), 999999999999⟩ ⟨(32465728931687 : Int), 499999999999⟩ ⟨(13105005517811 : Int), 249999999999⟩ ⟨(9424311750879 : Int), 124999999999⟩).map PNode6.src = C549NLI267.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI267.c549Cert C549NLI267.ctxC
      C549NLI267.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI267.c549Cert C549NLI267.ctxC
      C549NLI267.sStepC C549NLI267.preC C549NLI267.hstepC
      C549NLI267.c549Check
      (hpre610_of_preC C549NLI267.piLit C549NLI267.preC fun _ => rfl)
      C549NLI267.piSJet rfl (fun _ _ => rfl) ⟨(64931457863373 : Int), 999999999999⟩ ⟨(32465728931687 : Int), 499999999999⟩ ⟨(13105005517811 : Int), 249999999999⟩ ⟨(9424311750879 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI267.leaf_pos x hmem

/-- Leaf `268` (= `leafB 121`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf121 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 121).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI268.ctxC.D := hx
  have hsrc : (pnodes ⟨(64454087014057 : Int), 999999999999⟩ ⟨(32227043507029 : Int), 499999999999⟩ ⟨(3259834133151 : Int), 62499999999⟩ ⟨(74754731691467 : Int), 999999999999⟩).map PNode6.src = C549NLI268.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI268.c549Cert C549NLI268.ctxC
      C549NLI268.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI268.c549Cert C549NLI268.ctxC
      C549NLI268.sStepC C549NLI268.preC C549NLI268.hstepC
      C549NLI268.c549Check
      (hpre610_of_preC C549NLI268.piLit C549NLI268.preC fun _ => rfl)
      C549NLI268.piSJet rfl (fun _ _ => rfl) ⟨(64454087014057 : Int), 999999999999⟩ ⟨(32227043507029 : Int), 499999999999⟩ ⟨(3259834133151 : Int), 62499999999⟩ ⟨(74754731691467 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI268.leaf_pos x hmem

/-- Leaf `269` (= `leafB 122`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf122 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 122).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI269.ctxC.D := hx
  have hsrc : (pnodes ⟨(16478044978453 : Int), 249999999999⟩ ⟨(65912179913813 : Int), 999999999999⟩ ⟨(53446622577269 : Int), 999999999999⟩ ⟨(19092356875633 : Int), 249999999999⟩).map PNode6.src = C549NLI269.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI269.c549Cert C549NLI269.ctxC
      C549NLI269.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI269.c549Cert C549NLI269.ctxC
      C549NLI269.sStepC C549NLI269.preC C549NLI269.hstepC
      C549NLI269.c549Check
      (hpre610_of_preC C549NLI269.piLit C549NLI269.preC fun _ => rfl)
      C549NLI269.piSJet rfl (fun _ _ => rfl) ⟨(16478044978453 : Int), 249999999999⟩ ⟨(65912179913813 : Int), 999999999999⟩ ⟨(53446622577269 : Int), 999999999999⟩ ⟨(19092356875633 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI269.leaf_pos x hmem

/-- Leaf `270` (= `leafB 123`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf123 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 123).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI270.ctxC.D := hx
  have hsrc : (pnodes ⟨(13347958612793 : Int), 199999999999⟩ ⟨(33369896531983 : Int), 499999999999⟩ ⟨(26202236545359 : Int), 499999999999⟩ ⟨(39249748905331 : Int), 499999999999⟩).map PNode6.src = C549NLI270.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI270.c549Cert C549NLI270.ctxC
      C549NLI270.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI270.c549Cert C549NLI270.ctxC
      C549NLI270.sStepC C549NLI270.preC C549NLI270.hstepC
      C549NLI270.c549Check
      (hpre610_of_preC C549NLI270.piLit C549NLI270.preC fun _ => rfl)
      C549NLI270.piSJet rfl (fun _ _ => rfl) ⟨(13347958612793 : Int), 199999999999⟩ ⟨(33369896531983 : Int), 499999999999⟩ ⟨(26202236545359 : Int), 499999999999⟩ ⟨(39249748905331 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI270.leaf_pos x hmem

/-- Leaf `271` (= `leafB 124`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf124 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 124).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI271.ctxC.D := hx
  have hsrc : (pnodes ⟨(16149997546483 : Int), 249999999999⟩ ⟨(64599990185933 : Int), 999999999999⟩ ⟨(5224557361047 : Int), 99999999999⟩ ⟨(18736190751721 : Int), 249999999999⟩).map PNode6.src = C549NLI271.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI271.c549Cert C549NLI271.ctxC
      C549NLI271.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI271.c549Cert C549NLI271.ctxC
      C549NLI271.sStepC C549NLI271.preC C549NLI271.hstepC
      C549NLI271.c549Check
      (hpre610_of_preC C549NLI271.piLit C549NLI271.preC fun _ => rfl)
      C549NLI271.piSJet rfl (fun _ _ => rfl) ⟨(16149997546483 : Int), 249999999999⟩ ⟨(64599990185933 : Int), 999999999999⟩ ⟨(5224557361047 : Int), 99999999999⟩ ⟨(18736190751721 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI271.leaf_pos x hmem

/-- Leaf `272` (= `leafB 125`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf125 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 125).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI272.ctxC.D := hx
  have hsrc : (pnodes ⟨(16438985265451 : Int), 249999999999⟩ ⟨(13151188212361 : Int), 199999999999⟩ ⟨(26568587466769 : Int), 499999999999⟩ ⟨(15263195222403 : Int), 199999999999⟩).map PNode6.src = C549NLI272.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI272.c549Cert C549NLI272.ctxC
      C549NLI272.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI272.c549Cert C549NLI272.ctxC
      C549NLI272.sStepC C549NLI272.preC C549NLI272.hstepC
      C549NLI272.c549Check
      (hpre610_of_preC C549NLI272.piLit C549NLI272.preC fun _ => rfl)
      C549NLI272.piSJet rfl (fun _ _ => rfl) ⟨(16438985265451 : Int), 249999999999⟩ ⟨(13151188212361 : Int), 199999999999⟩ ⟨(26568587466769 : Int), 499999999999⟩ ⟨(15263195222403 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI272.leaf_pos x hmem

/-- Leaf `273` (= `leafB 126`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf126 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 126).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI273.ctxC.D := hx
  have hsrc : (pnodes ⟨(13347958612793 : Int), 199999999999⟩ ⟨(33369896531983 : Int), 499999999999⟩ ⟨(26202236545359 : Int), 499999999999⟩ ⟨(39249748905331 : Int), 499999999999⟩).map PNode6.src = C549NLI273.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI273.c549Cert C549NLI273.ctxC
      C549NLI273.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI273.c549Cert C549NLI273.ctxC
      C549NLI273.sStepC C549NLI273.preC C549NLI273.hstepC
      C549NLI273.c549Check
      (hpre610_of_preC C549NLI273.piLit C549NLI273.preC fun _ => rfl)
      C549NLI273.piSJet rfl (fun _ _ => rfl) ⟨(13347958612793 : Int), 199999999999⟩ ⟨(33369896531983 : Int), 499999999999⟩ ⟨(26202236545359 : Int), 499999999999⟩ ⟨(39249748905331 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI273.leaf_pos x hmem

/-- Leaf `274` (= `leafB 127`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf127 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 127).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI274.ctxC.D := hx
  have hsrc : (pnodes ⟨(67642827494917 : Int), 999999999999⟩ ⟨(33821413747459 : Int), 499999999999⟩ ⟨(53282198070287 : Int), 999999999999⟩ ⟨(635590388439 : Int), 7999999999⟩).map PNode6.src = C549NLI274.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI274.c549Cert C549NLI274.ctxC
      C549NLI274.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI274.c549Cert C549NLI274.ctxC
      C549NLI274.sStepC C549NLI274.preC C549NLI274.hstepC
      C549NLI274.c549Check
      (hpre610_of_preC C549NLI274.piLit C549NLI274.preC fun _ => rfl)
      C549NLI274.piSJet rfl (fun _ _ => rfl) ⟨(67642827494917 : Int), 999999999999⟩ ⟨(33821413747459 : Int), 499999999999⟩ ⟨(53282198070287 : Int), 999999999999⟩ ⟨(635590388439 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI274.leaf_pos x hmem

/-- Leaf `275` (= `leafB 128`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf128 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 128).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI275.ctxC.D := hx
  have hsrc : (pnodes ⟨(69315969795563 : Int), 999999999999⟩ ⟨(17328992448891 : Int), 249999999999⟩ ⟨(10965141126429 : Int), 199999999999⟩ ⟨(16252445156759 : Int), 199999999999⟩).map PNode6.src = C549NLI275.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI275.c549Cert C549NLI275.ctxC
      C549NLI275.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI275.c549Cert C549NLI275.ctxC
      C549NLI275.sStepC C549NLI275.preC C549NLI275.hstepC
      C549NLI275.c549Check
      (hpre610_of_preC C549NLI275.piLit C549NLI275.preC fun _ => rfl)
      C549NLI275.piSJet rfl (fun _ _ => rfl) ⟨(69315969795563 : Int), 999999999999⟩ ⟨(17328992448891 : Int), 249999999999⟩ ⟨(10965141126429 : Int), 199999999999⟩ ⟨(16252445156759 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI275.leaf_pos x hmem

/-- Leaf `276` (= `leafB 129`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf129 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 129).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI276.ctxC.D := hx
  have hsrc : (pnodes ⟨(69703265504321 : Int), 999999999999⟩ ⟨(34851632752161 : Int), 499999999999⟩ ⟨(55103318332411 : Int), 999999999999⟩ ⟨(20433909856977 : Int), 249999999999⟩).map PNode6.src = C549NLI276.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI276.c549Cert C549NLI276.ctxC
      C549NLI276.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI276.c549Cert C549NLI276.ctxC
      C549NLI276.sStepC C549NLI276.preC C549NLI276.hstepC
      C549NLI276.c549Check
      (hpre610_of_preC C549NLI276.piLit C549NLI276.preC fun _ => rfl)
      C549NLI276.piSJet rfl (fun _ _ => rfl) ⟨(69703265504321 : Int), 999999999999⟩ ⟨(34851632752161 : Int), 499999999999⟩ ⟨(55103318332411 : Int), 999999999999⟩ ⟨(20433909856977 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI276.leaf_pos x hmem

/-- Leaf `277` (= `leafB 130`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf130 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 130).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI277.ctxC.D := hx
  have hsrc : (pnodes ⟨(70111020754227 : Int), 999999999999⟩ ⟨(17527755188557 : Int), 249999999999⟩ ⟨(28595458478511 : Int), 499999999999⟩ ⟨(20248934354699 : Int), 249999999999⟩).map PNode6.src = C549NLI277.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI277.c549Cert C549NLI277.ctxC
      C549NLI277.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI277.c549Cert C549NLI277.ctxC
      C549NLI277.sStepC C549NLI277.preC C549NLI277.hstepC
      C549NLI277.c549Check
      (hpre610_of_preC C549NLI277.piLit C549NLI277.preC fun _ => rfl)
      C549NLI277.piSJet rfl (fun _ _ => rfl) ⟨(70111020754227 : Int), 999999999999⟩ ⟨(17527755188557 : Int), 249999999999⟩ ⟨(28595458478511 : Int), 499999999999⟩ ⟨(20248934354699 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI277.leaf_pos x hmem

/-- Leaf `278` (= `leafB 131`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf131 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 131).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI278.ctxC.D := hx
  have hsrc : (pnodes ⟨(14356432637461 : Int), 199999999999⟩ ⟨(35891081593653 : Int), 499999999999⟩ ⟨(58726377550187 : Int), 999999999999⟩ ⟨(82804411014939 : Int), 999999999999⟩).map PNode6.src = C549NLI278.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI278.c549Cert C549NLI278.ctxC
      C549NLI278.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI278.c549Cert C549NLI278.ctxC
      C549NLI278.sStepC C549NLI278.preC C549NLI278.hstepC
      C549NLI278.c549Check
      (hpre610_of_preC C549NLI278.piLit C549NLI278.preC fun _ => rfl)
      C549NLI278.piSJet rfl (fun _ _ => rfl) ⟨(14356432637461 : Int), 199999999999⟩ ⟨(35891081593653 : Int), 499999999999⟩ ⟨(58726377550187 : Int), 999999999999⟩ ⟨(82804411014939 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI278.leaf_pos x hmem

/-- Leaf `279` (= `leafB 132`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf132 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 132).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI279.ctxC.D := hx
  have hsrc : (pnodes ⟨(18059214876577 : Int), 249999999999⟩ ⟨(72236859506309 : Int), 999999999999⟩ ⟨(28715661712739 : Int), 499999999999⟩ ⟨(84486512724023 : Int), 999999999999⟩).map PNode6.src = C549NLI279.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI279.c549Cert C549NLI279.ctxC
      C549NLI279.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI279.c549Cert C549NLI279.ctxC
      C549NLI279.sStepC C549NLI279.preC C549NLI279.hstepC
      C549NLI279.c549Check
      (hpre610_of_preC C549NLI279.piLit C549NLI279.preC fun _ => rfl)
      C549NLI279.piSJet rfl (fun _ _ => rfl) ⟨(18059214876577 : Int), 249999999999⟩ ⟨(72236859506309 : Int), 999999999999⟩ ⟨(28715661712739 : Int), 499999999999⟩ ⟨(84486512724023 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI279.leaf_pos x hmem

/-- Leaf `280` (= `leafB 133`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf133 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 133).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI280.ctxC.D := hx
  have hsrc : (pnodes ⟨(36891004805121 : Int), 499999999999⟩ ⟨(73782009610243 : Int), 999999999999⟩ ⟨(58758515618319 : Int), 999999999999⟩ ⟨(86226485064531 : Int), 999999999999⟩).map PNode6.src = C549NLI280.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI280.c549Cert C549NLI280.ctxC
      C549NLI280.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI280.c549Cert C549NLI280.ctxC
      C549NLI280.sStepC C549NLI280.preC C549NLI280.hstepC
      C549NLI280.c549Check
      (hpre610_of_preC C549NLI280.piLit C549NLI280.preC fun _ => rfl)
      C549NLI280.piSJet rfl (fun _ _ => rfl) ⟨(36891004805121 : Int), 499999999999⟩ ⟨(73782009610243 : Int), 999999999999⟩ ⟨(58758515618319 : Int), 999999999999⟩ ⟨(86226485064531 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI280.leaf_pos x hmem

/-- Leaf `281` (= `leafB 134`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf134 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 134).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI281.ctxC.D := hx
  have hsrc : (pnodes ⟨(18059214876577 : Int), 249999999999⟩ ⟨(72236859506309 : Int), 999999999999⟩ ⟨(28715661712739 : Int), 499999999999⟩ ⟨(84486512724023 : Int), 999999999999⟩).map PNode6.src = C549NLI281.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI281.c549Cert C549NLI281.ctxC
      C549NLI281.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI281.c549Cert C549NLI281.ctxC
      C549NLI281.sStepC C549NLI281.preC C549NLI281.hstepC
      C549NLI281.c549Check
      (hpre610_of_preC C549NLI281.piLit C549NLI281.preC fun _ => rfl)
      C549NLI281.piSJet rfl (fun _ _ => rfl) ⟨(18059214876577 : Int), 249999999999⟩ ⟨(72236859506309 : Int), 999999999999⟩ ⟨(28715661712739 : Int), 499999999999⟩ ⟨(84486512724023 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI281.leaf_pos x hmem

/-- Leaf `282` (= `leafB 135`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf135 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 135).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI282.ctxC.D := hx
  have hsrc : (pnodes ⟨(36891004805121 : Int), 499999999999⟩ ⟨(73782009610243 : Int), 999999999999⟩ ⟨(58758515618319 : Int), 999999999999⟩ ⟨(86226485064531 : Int), 999999999999⟩).map PNode6.src = C549NLI282.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI282.c549Cert C549NLI282.ctxC
      C549NLI282.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI282.c549Cert C549NLI282.ctxC
      C549NLI282.sStepC C549NLI282.preC C549NLI282.hstepC
      C549NLI282.c549Check
      (hpre610_of_preC C549NLI282.piLit C549NLI282.preC fun _ => rfl)
      C549NLI282.piSJet rfl (fun _ _ => rfl) ⟨(36891004805121 : Int), 499999999999⟩ ⟨(73782009610243 : Int), 999999999999⟩ ⟨(58758515618319 : Int), 999999999999⟩ ⟨(86226485064531 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI282.leaf_pos x hmem

/-- Leaf `283` (= `leafB 136`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf136 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 136).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI283.ctxC.D := hx
  have hsrc : (pnodes ⟨(74957415667889 : Int), 999999999999⟩ ⟨(7495741566789 : Int), 99999999999⟩ ⟨(30006115240857 : Int), 499999999999⟩ ⟨(699062710541 : Int), 7999999999⟩).map PNode6.src = C549NLI283.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI283.c549Cert C549NLI283.ctxC
      C549NLI283.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI283.c549Cert C549NLI283.ctxC
      C549NLI283.sStepC C549NLI283.preC C549NLI283.hstepC
      C549NLI283.c549Check
      (hpre610_of_preC C549NLI283.piLit C549NLI283.preC fun _ => rfl)
      C549NLI283.piSJet rfl (fun _ _ => rfl) ⟨(74957415667889 : Int), 999999999999⟩ ⟨(7495741566789 : Int), 99999999999⟩ ⟨(30006115240857 : Int), 499999999999⟩ ⟨(699062710541 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI283.leaf_pos x hmem

/-- Leaf `284` (= `leafB 137`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf137 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB 137).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI284.ctxC.D := hx
  have hsrc : (pnodes ⟨(38350639409623 : Int), 499999999999⟩ ⟨(76701278819247 : Int), 999999999999⟩ ⟨(61549044212267 : Int), 999999999999⟩ ⟨(17863804187879 : Int), 199999999999⟩).map PNode6.src = C549NLI284.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI284.c549Cert C549NLI284.ctxC
      C549NLI284.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI284.c549Cert C549NLI284.ctxC
      C549NLI284.sStepC C549NLI284.preC C549NLI284.hstepC
      C549NLI284.c549Check
      (hpre610_of_preC C549NLI284.piLit C549NLI284.preC fun _ => rfl)
      C549NLI284.piSJet rfl (fun _ _ => rfl) ⟨(38350639409623 : Int), 499999999999⟩ ⟨(76701278819247 : Int), 999999999999⟩ ⟨(61549044212267 : Int), 999999999999⟩ ⟨(17863804187879 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI284.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 138-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 138) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0001.leafB j).mem x) :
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
  | ⟨j + 138, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0001
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
