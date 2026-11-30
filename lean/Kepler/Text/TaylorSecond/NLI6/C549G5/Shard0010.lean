/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0010 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 171 G4 fleet leaves (`C549NLI285`..
`C549NLI455`, in `CoverTree1983.Shard0010.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0010
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI285
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI286
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI287
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI288
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI289
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI290
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI291
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI292
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI293
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI294
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI295
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI296
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI297
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI298
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI299
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI300
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI301
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI302
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI303
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI304
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI305
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI306
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI307
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI308
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI309
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI310
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI311
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI312
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI313
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI314
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI315
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI316
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI317
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI318
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI319
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI320
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI321
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI322
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI323
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI324
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI325
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI326
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI327
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI328
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI329
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI330
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI331
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI332
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI333
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI334
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI335
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI336
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI337
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI338
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI339
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI340
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI341
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI342
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI343
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI344
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI345
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI346
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI347
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI348
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI349
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI350
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI351
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI352
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI353
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI354
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI355
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI356
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI357
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI358
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI359
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI360
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI361
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI362
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI363
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI364
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI365
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI366
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI367
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI368
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI369
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI370
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI371
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI372
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI373
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI374
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI375
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI376
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI377
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI378
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI379
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI380
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI381
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI382
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI383
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI384
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI385
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI386
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI387
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI388
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI389
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI390
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI391
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI392
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI393
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI394
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI395
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI396
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI397
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI398
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI399
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI400
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI401
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI402
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI403
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI404
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI405
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI406
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI407
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI408
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI409
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI410
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI411
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI412
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI413
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI414
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI415
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI416
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI417
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI418
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI419
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI420
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI421
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI422
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI423
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI424
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI425
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI426
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI427
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI428
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI429
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI430
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI431
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI432
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI433
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI434
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI435
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI436
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI437
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI438
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI439
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI440
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI441
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI442
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI443
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI444
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI445
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI446
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI447
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI448
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI449
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI450
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI451
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI452
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI453
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI454
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI455

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0010

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `285` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI285.ctxC.D := hx
  have hsrc : (pnodes ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩).map PNode6.src = C549NLI285.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI285.c549Cert C549NLI285.ctxC
      C549NLI285.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI285.c549Cert C549NLI285.ctxC
      C549NLI285.sStepC C549NLI285.preC C549NLI285.hstepC
      C549NLI285.c549Check
      (hpre610_of_preC C549NLI285.piLit C549NLI285.preC fun _ => rfl)
      C549NLI285.piSJet rfl (fun _ _ => rfl) ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI285.leaf_pos x hmem

/-- Leaf `286` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI286.ctxC.D := hx
  have hsrc : (pnodes ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩).map PNode6.src = C549NLI286.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI286.c549Cert C549NLI286.ctxC
      C549NLI286.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI286.c549Cert C549NLI286.ctxC
      C549NLI286.sStepC C549NLI286.preC C549NLI286.hstepC
      C549NLI286.c549Check
      (hpre610_of_preC C549NLI286.piLit C549NLI286.preC fun _ => rfl)
      C549NLI286.piSJet rfl (fun _ _ => rfl) ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI286.leaf_pos x hmem

/-- Leaf `287` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI287.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩).map PNode6.src = C549NLI287.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI287.c549Cert C549NLI287.ctxC
      C549NLI287.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI287.c549Cert C549NLI287.ctxC
      C549NLI287.sStepC C549NLI287.preC C549NLI287.hstepC
      C549NLI287.c549Check
      (hpre610_of_preC C549NLI287.piLit C549NLI287.preC fun _ => rfl)
      C549NLI287.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI287.leaf_pos x hmem

/-- Leaf `288` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI288.ctxC.D := hx
  have hsrc : (pnodes ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩).map PNode6.src = C549NLI288.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI288.c549Cert C549NLI288.ctxC
      C549NLI288.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI288.c549Cert C549NLI288.ctxC
      C549NLI288.sStepC C549NLI288.preC C549NLI288.hstepC
      C549NLI288.c549Check
      (hpre610_of_preC C549NLI288.piLit C549NLI288.preC fun _ => rfl)
      C549NLI288.piSJet rfl (fun _ _ => rfl) ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI288.leaf_pos x hmem

/-- Leaf `289` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI289.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(46213472014077 : Int), 999999999999⟩ ⟨(32659362077039 : Int), 499999999999⟩).map PNode6.src = C549NLI289.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI289.c549Cert C549NLI289.ctxC
      C549NLI289.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI289.c549Cert C549NLI289.ctxC
      C549NLI289.sStepC C549NLI289.preC C549NLI289.hstepC
      C549NLI289.c549Check
      (hpre610_of_preC C549NLI289.piLit C549NLI289.preC fun _ => rfl)
      C549NLI289.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(46213472014077 : Int), 999999999999⟩ ⟨(32659362077039 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI289.leaf_pos x hmem

/-- Leaf `290` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI290.ctxC.D := hx
  have hsrc : (pnodes ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(11888755957869 : Int), 249999999999⟩ ⟨(2092816061269 : Int), 31249999999⟩).map PNode6.src = C549NLI290.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI290.c549Cert C549NLI290.ctxC
      C549NLI290.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI290.c549Cert C549NLI290.ctxC
      C549NLI290.sStepC C549NLI290.preC C549NLI290.hstepC
      C549NLI290.c549Check
      (hpre610_of_preC C549NLI290.piLit C549NLI290.preC fun _ => rfl)
      C549NLI290.piSJet rfl (fun _ _ => rfl) ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(11888755957869 : Int), 249999999999⟩ ⟨(2092816061269 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI290.leaf_pos x hmem

/-- Leaf `291` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI291.ctxC.D := hx
  have hsrc : (pnodes ⟨(59554578296999 : Int), 999999999999⟩ ⟨(59554578297 : Int), 999999999⟩ ⟨(47001579119649 : Int), 999999999999⟩ ⟨(69888104513761 : Int), 999999999999⟩).map PNode6.src = C549NLI291.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI291.c549Cert C549NLI291.ctxC
      C549NLI291.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI291.c549Cert C549NLI291.ctxC
      C549NLI291.sStepC C549NLI291.preC C549NLI291.hstepC
      C549NLI291.c549Check
      (hpre610_of_preC C549NLI291.piLit C549NLI291.preC fun _ => rfl)
      C549NLI291.piSJet rfl (fun _ _ => rfl) ⟨(59554578296999 : Int), 999999999999⟩ ⟨(59554578297 : Int), 999999999⟩ ⟨(47001579119649 : Int), 999999999999⟩ ⟨(69888104513761 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI291.leaf_pos x hmem

/-- Leaf `292` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI292.ctxC.D := hx
  have hsrc : (pnodes ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩).map PNode6.src = C549NLI292.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI292.c549Cert C549NLI292.ctxC
      C549NLI292.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI292.c549Cert C549NLI292.ctxC
      C549NLI292.sStepC C549NLI292.preC C549NLI292.hstepC
      C549NLI292.c549Check
      (hpre610_of_preC C549NLI292.piLit C549NLI292.preC fun _ => rfl)
      C549NLI292.piSJet rfl (fun _ _ => rfl) ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI292.leaf_pos x hmem

/-- Leaf `293` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI293.ctxC.D := hx
  have hsrc : (pnodes ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩).map PNode6.src = C549NLI293.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI293.c549Cert C549NLI293.ctxC
      C549NLI293.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI293.c549Cert C549NLI293.ctxC
      C549NLI293.sStepC C549NLI293.preC C549NLI293.hstepC
      C549NLI293.c549Check
      (hpre610_of_preC C549NLI293.piLit C549NLI293.preC fun _ => rfl)
      C549NLI293.piSJet rfl (fun _ _ => rfl) ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI293.leaf_pos x hmem

/-- Leaf `294` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI294.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩).map PNode6.src = C549NLI294.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI294.c549Cert C549NLI294.ctxC
      C549NLI294.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI294.c549Cert C549NLI294.ctxC
      C549NLI294.sStepC C549NLI294.preC C549NLI294.hstepC
      C549NLI294.c549Check
      (hpre610_of_preC C549NLI294.piLit C549NLI294.preC fun _ => rfl)
      C549NLI294.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI294.leaf_pos x hmem

/-- Leaf `295` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI295.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩).map PNode6.src = C549NLI295.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI295.c549Cert C549NLI295.ctxC
      C549NLI295.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI295.c549Cert C549NLI295.ctxC
      C549NLI295.sStepC C549NLI295.preC C549NLI295.hstepC
      C549NLI295.c549Check
      (hpre610_of_preC C549NLI295.piLit C549NLI295.preC fun _ => rfl)
      C549NLI295.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI295.leaf_pos x hmem

/-- Leaf `296` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI296.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46765675702753 : Int), 999999999999⟩ ⟨(66208923705259 : Int), 999999999999⟩).map PNode6.src = C549NLI296.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI296.c549Cert C549NLI296.ctxC
      C549NLI296.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI296.c549Cert C549NLI296.ctxC
      C549NLI296.sStepC C549NLI296.preC C549NLI296.hstepC
      C549NLI296.c549Check
      (hpre610_of_preC C549NLI296.piLit C549NLI296.preC fun _ => rfl)
      C549NLI296.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46765675702753 : Int), 999999999999⟩ ⟨(66208923705259 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI296.leaf_pos x hmem

/-- Leaf `297` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI297.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(23961391294337 : Int), 499999999999⟩ ⟨(33850654013963 : Int), 499999999999⟩).map PNode6.src = C549NLI297.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI297.c549Cert C549NLI297.ctxC
      C549NLI297.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI297.c549Cert C549NLI297.ctxC
      C549NLI297.sStepC C549NLI297.preC C549NLI297.hstepC
      C549NLI297.c549Check
      (hpre610_of_preC C549NLI297.piLit C549NLI297.preC fun _ => rfl)
      C549NLI297.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(23961391294337 : Int), 499999999999⟩ ⟨(33850654013963 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI297.leaf_pos x hmem

/-- Leaf `298` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI298.ctxC.D := hx
  have hsrc : (pnodes ⟨(60417938794941 : Int), 999999999999⟩ ⟨(30208969397471 : Int), 499999999999⟩ ⟨(47693464641643 : Int), 999999999999⟩ ⟨(70894203479093 : Int), 999999999999⟩).map PNode6.src = C549NLI298.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI298.c549Cert C549NLI298.ctxC
      C549NLI298.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI298.c549Cert C549NLI298.ctxC
      C549NLI298.sStepC C549NLI298.preC C549NLI298.hstepC
      C549NLI298.c549Check
      (hpre610_of_preC C549NLI298.piLit C549NLI298.preC fun _ => rfl)
      C549NLI298.piSJet rfl (fun _ _ => rfl) ⟨(60417938794941 : Int), 999999999999⟩ ⟨(30208969397471 : Int), 499999999999⟩ ⟨(47693464641643 : Int), 999999999999⟩ ⟨(70894203479093 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI298.leaf_pos x hmem

/-- Leaf `299` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI299.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩).map PNode6.src = C549NLI299.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI299.c549Cert C549NLI299.ctxC
      C549NLI299.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI299.c549Cert C549NLI299.ctxC
      C549NLI299.sStepC C549NLI299.preC C549NLI299.hstepC
      C549NLI299.c549Check
      (hpre610_of_preC C549NLI299.piLit C549NLI299.preC fun _ => rfl)
      C549NLI299.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI299.leaf_pos x hmem

/-- Leaf `300` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI300.ctxC.D := hx
  have hsrc : (pnodes ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩).map PNode6.src = C549NLI300.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI300.c549Cert C549NLI300.ctxC
      C549NLI300.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI300.c549Cert C549NLI300.ctxC
      C549NLI300.sStepC C549NLI300.preC C549NLI300.hstepC
      C549NLI300.c549Check
      (hpre610_of_preC C549NLI300.piLit C549NLI300.preC fun _ => rfl)
      C549NLI300.piSJet rfl (fun _ _ => rfl) ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI300.leaf_pos x hmem

/-- Leaf `301` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI301.ctxC.D := hx
  have hsrc : (pnodes ⟨(11873953830907 : Int), 199999999999⟩ ⟨(7421221144317 : Int), 124999999999⟩ ⟨(23355515066837 : Int), 499999999999⟩ ⟨(17442080299481 : Int), 249999999999⟩).map PNode6.src = C549NLI301.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI301.c549Cert C549NLI301.ctxC
      C549NLI301.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI301.c549Cert C549NLI301.ctxC
      C549NLI301.sStepC C549NLI301.preC C549NLI301.hstepC
      C549NLI301.c549Check
      (hpre610_of_preC C549NLI301.piLit C549NLI301.preC fun _ => rfl)
      C549NLI301.piSJet rfl (fun _ _ => rfl) ⟨(11873953830907 : Int), 199999999999⟩ ⟨(7421221144317 : Int), 124999999999⟩ ⟨(23355515066837 : Int), 499999999999⟩ ⟨(17442080299481 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI301.leaf_pos x hmem

/-- Leaf `302` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI302.ctxC.D := hx
  have hsrc : (pnodes ⟨(59510679424389 : Int), 999999999999⟩ ⟨(5951067942439 : Int), 99999999999⟩ ⟨(46929923931729 : Int), 999999999999⟩ ⟨(69861464133433 : Int), 999999999999⟩).map PNode6.src = C549NLI302.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI302.c549Cert C549NLI302.ctxC
      C549NLI302.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI302.c549Cert C549NLI302.ctxC
      C549NLI302.sStepC C549NLI302.preC C549NLI302.hstepC
      C549NLI302.c549Check
      (hpre610_of_preC C549NLI302.piLit C549NLI302.preC fun _ => rfl)
      C549NLI302.piSJet rfl (fun _ _ => rfl) ⟨(59510679424389 : Int), 999999999999⟩ ⟨(5951067942439 : Int), 99999999999⟩ ⟨(46929923931729 : Int), 999999999999⟩ ⟨(69861464133433 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI302.leaf_pos x hmem

/-- Leaf `303` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI303.ctxC.D := hx
  have hsrc : (pnodes ⟨(30814823162941 : Int), 499999999999⟩ ⟨(61629646325883 : Int), 999999999999⟩ ⟨(12225260091097 : Int), 249999999999⟩ ⟨(901831024897 : Int), 12499999999⟩).map PNode6.src = C549NLI303.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI303.c549Cert C549NLI303.ctxC
      C549NLI303.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI303.c549Cert C549NLI303.ctxC
      C549NLI303.sStepC C549NLI303.preC C549NLI303.hstepC
      C549NLI303.c549Check
      (hpre610_of_preC C549NLI303.piLit C549NLI303.preC fun _ => rfl)
      C549NLI303.piSJet rfl (fun _ _ => rfl) ⟨(30814823162941 : Int), 499999999999⟩ ⟨(61629646325883 : Int), 999999999999⟩ ⟨(12225260091097 : Int), 249999999999⟩ ⟨(901831024897 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI303.leaf_pos x hmem

/-- Leaf `304` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI304.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩).map PNode6.src = C549NLI304.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI304.c549Cert C549NLI304.ctxC
      C549NLI304.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI304.c549Cert C549NLI304.ctxC
      C549NLI304.sStepC C549NLI304.preC C549NLI304.hstepC
      C549NLI304.c549Check
      (hpre610_of_preC C549NLI304.piLit C549NLI304.preC fun _ => rfl)
      C549NLI304.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI304.leaf_pos x hmem

/-- Leaf `305` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI305.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩).map PNode6.src = C549NLI305.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI305.c549Cert C549NLI305.ctxC
      C549NLI305.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI305.c549Cert C549NLI305.ctxC
      C549NLI305.sStepC C549NLI305.preC C549NLI305.hstepC
      C549NLI305.c549Check
      (hpre610_of_preC C549NLI305.piLit C549NLI305.preC fun _ => rfl)
      C549NLI305.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI305.leaf_pos x hmem

/-- Leaf `306` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI306.ctxC.D := hx
  have hsrc : (pnodes ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48736332391149 : Int), 999999999999⟩ ⟨(6838400851641 : Int), 99999999999⟩).map PNode6.src = C549NLI306.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI306.c549Cert C549NLI306.ctxC
      C549NLI306.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI306.c549Cert C549NLI306.ctxC
      C549NLI306.sStepC C549NLI306.preC C549NLI306.hstepC
      C549NLI306.c549Check
      (hpre610_of_preC C549NLI306.piLit C549NLI306.preC fun _ => rfl)
      C549NLI306.piSJet rfl (fun _ _ => rfl) ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48736332391149 : Int), 999999999999⟩ ⟨(6838400851641 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI306.leaf_pos x hmem

/-- Leaf `307` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI307.ctxC.D := hx
  have hsrc : (pnodes ⟨(30495522343147 : Int), 499999999999⟩ ⟨(12198208937259 : Int), 199999999999⟩ ⟨(50216912257173 : Int), 999999999999⟩ ⟨(70129001042411 : Int), 999999999999⟩).map PNode6.src = C549NLI307.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI307.c549Cert C549NLI307.ctxC
      C549NLI307.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI307.c549Cert C549NLI307.ctxC
      C549NLI307.sStepC C549NLI307.preC C549NLI307.hstepC
      C549NLI307.c549Check
      (hpre610_of_preC C549NLI307.piLit C549NLI307.preC fun _ => rfl)
      C549NLI307.piSJet rfl (fun _ _ => rfl) ⟨(30495522343147 : Int), 499999999999⟩ ⟨(12198208937259 : Int), 199999999999⟩ ⟨(50216912257173 : Int), 999999999999⟩ ⟨(70129001042411 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI307.leaf_pos x hmem

/-- Leaf `308` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI308.ctxC.D := hx
  have hsrc : (pnodes ⟨(12069160606981 : Int), 199999999999⟩ ⟨(30172901517453 : Int), 499999999999⟩ ⟨(5948594587483 : Int), 124999999999⟩ ⟨(17710417350419 : Int), 249999999999⟩).map PNode6.src = C549NLI308.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI308.c549Cert C549NLI308.ctxC
      C549NLI308.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI308.c549Cert C549NLI308.ctxC
      C549NLI308.sStepC C549NLI308.preC C549NLI308.hstepC
      C549NLI308.c549Check
      (hpre610_of_preC C549NLI308.piLit C549NLI308.preC fun _ => rfl)
      C549NLI308.piSJet rfl (fun _ _ => rfl) ⟨(12069160606981 : Int), 199999999999⟩ ⟨(30172901517453 : Int), 499999999999⟩ ⟨(5948594587483 : Int), 124999999999⟩ ⟨(17710417350419 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI308.leaf_pos x hmem

/-- Leaf `309` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI309.ctxC.D := hx
  have hsrc : (pnodes ⟨(3134085981431 : Int), 49999999999⟩ ⟨(62681719628621 : Int), 999999999999⟩ ⟨(49794583065323 : Int), 999999999999⟩ ⟨(36669113189961 : Int), 499999999999⟩).map PNode6.src = C549NLI309.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI309.c549Cert C549NLI309.ctxC
      C549NLI309.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI309.c549Cert C549NLI309.ctxC
      C549NLI309.sStepC C549NLI309.preC C549NLI309.hstepC
      C549NLI309.c549Check
      (hpre610_of_preC C549NLI309.piLit C549NLI309.preC fun _ => rfl)
      C549NLI309.piSJet rfl (fun _ _ => rfl) ⟨(3134085981431 : Int), 49999999999⟩ ⟨(62681719628621 : Int), 999999999999⟩ ⟨(49794583065323 : Int), 999999999999⟩ ⟨(36669113189961 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI309.leaf_pos x hmem

/-- Leaf `310` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI310.ctxC.D := hx
  have hsrc : (pnodes ⟨(6120650827647 : Int), 99999999999⟩ ⟨(61206508276471 : Int), 999999999999⟩ ⟨(48379313737877 : Int), 999999999999⟩ ⟨(35888421924931 : Int), 499999999999⟩).map PNode6.src = C549NLI310.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI310.c549Cert C549NLI310.ctxC
      C549NLI310.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI310.c549Cert C549NLI310.ctxC
      C549NLI310.sStepC C549NLI310.preC C549NLI310.hstepC
      C549NLI310.c549Check
      (hpre610_of_preC C549NLI310.piLit C549NLI310.preC fun _ => rfl)
      C549NLI310.piSJet rfl (fun _ _ => rfl) ⟨(6120650827647 : Int), 99999999999⟩ ⟨(61206508276471 : Int), 999999999999⟩ ⟨(48379313737877 : Int), 999999999999⟩ ⟨(35888421924931 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI310.leaf_pos x hmem

/-- Leaf `311` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI311.ctxC.D := hx
  have hsrc : (pnodes ⟨(3172606469353 : Int), 49999999999⟩ ⟨(63452129387061 : Int), 999999999999⟩ ⟨(25243085777369 : Int), 499999999999⟩ ⟨(7418552371757 : Int), 99999999999⟩).map PNode6.src = C549NLI311.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI311.c549Cert C549NLI311.ctxC
      C549NLI311.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI311.c549Cert C549NLI311.ctxC
      C549NLI311.sStepC C549NLI311.preC C549NLI311.hstepC
      C549NLI311.c549Check
      (hpre610_of_preC C549NLI311.piLit C549NLI311.preC fun _ => rfl)
      C549NLI311.piSJet rfl (fun _ _ => rfl) ⟨(3172606469353 : Int), 49999999999⟩ ⟨(63452129387061 : Int), 999999999999⟩ ⟨(25243085777369 : Int), 499999999999⟩ ⟨(7418552371757 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI311.leaf_pos x hmem

/-- Leaf `312` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI312.ctxC.D := hx
  have hsrc : (pnodes ⟨(12660377298699 : Int), 199999999999⟩ ⟨(7912735811687 : Int), 124999999999⟩ ⟨(10059396923867 : Int), 199999999999⟩ ⟨(9257151800663 : Int), 124999999999⟩).map PNode6.src = C549NLI312.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI312.c549Cert C549NLI312.ctxC
      C549NLI312.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI312.c549Cert C549NLI312.ctxC
      C549NLI312.sStepC C549NLI312.preC C549NLI312.hstepC
      C549NLI312.c549Check
      (hpre610_of_preC C549NLI312.piLit C549NLI312.preC fun _ => rfl)
      C549NLI312.piSJet rfl (fun _ _ => rfl) ⟨(12660377298699 : Int), 199999999999⟩ ⟨(7912735811687 : Int), 124999999999⟩ ⟨(10059396923867 : Int), 199999999999⟩ ⟨(9257151800663 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI312.leaf_pos x hmem

/-- Leaf `313` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI313.ctxC.D := hx
  have hsrc : (pnodes ⟨(65711437519667 : Int), 999999999999⟩ ⟨(16427859379917 : Int), 249999999999⟩ ⟨(13153418685293 : Int), 249999999999⟩ ⟨(38300741742271 : Int), 499999999999⟩).map PNode6.src = C549NLI313.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI313.c549Cert C549NLI313.ctxC
      C549NLI313.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI313.c549Cert C549NLI313.ctxC
      C549NLI313.sStepC C549NLI313.preC C549NLI313.hstepC
      C549NLI313.c549Check
      (hpre610_of_preC C549NLI313.piLit C549NLI313.preC fun _ => rfl)
      C549NLI313.piSJet rfl (fun _ _ => rfl) ⟨(65711437519667 : Int), 999999999999⟩ ⟨(16427859379917 : Int), 249999999999⟩ ⟨(13153418685293 : Int), 249999999999⟩ ⟨(38300741742271 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI313.leaf_pos x hmem

/-- Leaf `314` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI314.ctxC.D := hx
  have hsrc : (pnodes ⟨(61113965107451 : Int), 999999999999⟩ ⟨(15278491276863 : Int), 249999999999⟩ ⟨(50255999507423 : Int), 999999999999⟩ ⟨(14062955558231 : Int), 199999999999⟩).map PNode6.src = C549NLI314.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI314.c549Cert C549NLI314.ctxC
      C549NLI314.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI314.c549Cert C549NLI314.ctxC
      C549NLI314.sStepC C549NLI314.preC C549NLI314.hstepC
      C549NLI314.c549Check
      (hpre610_of_preC C549NLI314.piLit C549NLI314.preC fun _ => rfl)
      C549NLI314.piSJet rfl (fun _ _ => rfl) ⟨(61113965107451 : Int), 999999999999⟩ ⟨(15278491276863 : Int), 249999999999⟩ ⟨(50255999507423 : Int), 999999999999⟩ ⟨(14062955558231 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI314.leaf_pos x hmem

/-- Leaf `315` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI315.ctxC.D := hx
  have hsrc : (pnodes ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(12874737537543 : Int), 249999999999⟩ ⟨(17974711590731 : Int), 249999999999⟩).map PNode6.src = C549NLI315.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI315.c549Cert C549NLI315.ctxC
      C549NLI315.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI315.c549Cert C549NLI315.ctxC
      C549NLI315.sStepC C549NLI315.preC C549NLI315.hstepC
      C549NLI315.c549Check
      (hpre610_of_preC C549NLI315.piLit C549NLI315.preC fun _ => rfl)
      C549NLI315.piSJet rfl (fun _ _ => rfl) ⟨(7817041667333 : Int), 124999999999⟩ ⟨(12507266667733 : Int), 199999999999⟩ ⟨(12874737537543 : Int), 249999999999⟩ ⟨(17974711590731 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI315.leaf_pos x hmem

/-- Leaf `316` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI316.ctxC.D := hx
  have hsrc : (pnodes ⟨(12868512808703 : Int), 199999999999⟩ ⟨(16085641010879 : Int), 249999999999⟩ ⟨(10239336670239 : Int), 199999999999⟩ ⟨(9403149995169 : Int), 124999999999⟩).map PNode6.src = C549NLI316.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI316.c549Cert C549NLI316.ctxC
      C549NLI316.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI316.c549Cert C549NLI316.ctxC
      C549NLI316.sStepC C549NLI316.preC C549NLI316.hstepC
      C549NLI316.c549Check
      (hpre610_of_preC C549NLI316.piLit C549NLI316.preC fun _ => rfl)
      C549NLI316.piSJet rfl (fun _ _ => rfl) ⟨(12868512808703 : Int), 199999999999⟩ ⟨(16085641010879 : Int), 249999999999⟩ ⟨(10239336670239 : Int), 199999999999⟩ ⟨(9403149995169 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI316.leaf_pos x hmem

/-- Leaf `317` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI317.ctxC.D := hx
  have hsrc : (pnodes ⟨(64256085134197 : Int), 999999999999⟩ ⟨(32128042567099 : Int), 499999999999⟩ ⟨(51105947205111 : Int), 999999999999⟩ ⟨(18784752982497 : Int), 249999999999⟩).map PNode6.src = C549NLI317.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI317.c549Cert C549NLI317.ctxC
      C549NLI317.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI317.c549Cert C549NLI317.ctxC
      C549NLI317.sStepC C549NLI317.preC C549NLI317.hstepC
      C549NLI317.c549Check
      (hpre610_of_preC C549NLI317.piLit C549NLI317.preC fun _ => rfl)
      C549NLI317.piSJet rfl (fun _ _ => rfl) ⟨(64256085134197 : Int), 999999999999⟩ ⟨(32128042567099 : Int), 499999999999⟩ ⟨(51105947205111 : Int), 999999999999⟩ ⟨(18784752982497 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI317.leaf_pos x hmem

/-- Leaf `318` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI318.ctxC.D := hx
  have hsrc : (pnodes ⟨(33416595328339 : Int), 499999999999⟩ ⟨(66833190656679 : Int), 999999999999⟩ ⟨(1674266108807 : Int), 31249999999⟩ ⟨(3893233789387 : Int), 49999999999⟩).map PNode6.src = C549NLI318.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI318.c549Cert C549NLI318.ctxC
      C549NLI318.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI318.c549Cert C549NLI318.ctxC
      C549NLI318.sStepC C549NLI318.preC C549NLI318.hstepC
      C549NLI318.c549Check
      (hpre610_of_preC C549NLI318.piLit C549NLI318.preC fun _ => rfl)
      C549NLI318.piSJet rfl (fun _ _ => rfl) ⟨(33416595328339 : Int), 499999999999⟩ ⟨(66833190656679 : Int), 999999999999⟩ ⟨(1674266108807 : Int), 31249999999⟩ ⟨(3893233789387 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI318.leaf_pos x hmem

/-- Leaf `319` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI319.ctxC.D := hx
  have hsrc : (pnodes ⟨(63498935724541 : Int), 999999999999⟩ ⟨(31749467862271 : Int), 499999999999⟩ ⟨(12640554550513 : Int), 249999999999⟩ ⟨(74213824633871 : Int), 999999999999⟩).map PNode6.src = C549NLI319.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI319.c549Cert C549NLI319.ctxC
      C549NLI319.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI319.c549Cert C549NLI319.ctxC
      C549NLI319.sStepC C549NLI319.preC C549NLI319.hstepC
      C549NLI319.c549Check
      (hpre610_of_preC C549NLI319.piLit C549NLI319.preC fun _ => rfl)
      C549NLI319.piSJet rfl (fun _ _ => rfl) ⟨(63498935724541 : Int), 999999999999⟩ ⟨(31749467862271 : Int), 499999999999⟩ ⟨(12640554550513 : Int), 249999999999⟩ ⟨(74213824633871 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI319.leaf_pos x hmem

/-- Leaf `320` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI320.ctxC.D := hx
  have hsrc : (pnodes ⟨(65711437519667 : Int), 999999999999⟩ ⟨(16427859379917 : Int), 249999999999⟩ ⟨(26298557436243 : Int), 499999999999⟩ ⟨(7661285498461 : Int), 99999999999⟩).map PNode6.src = C549NLI320.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI320.c549Cert C549NLI320.ctxC
      C549NLI320.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI320.c549Cert C549NLI320.ctxC
      C549NLI320.sStepC C549NLI320.preC C549NLI320.hstepC
      C549NLI320.c549Check
      (hpre610_of_preC C549NLI320.piLit C549NLI320.preC fun _ => rfl)
      C549NLI320.piSJet rfl (fun _ _ => rfl) ⟨(65711437519667 : Int), 999999999999⟩ ⟨(16427859379917 : Int), 249999999999⟩ ⟨(26298557436243 : Int), 499999999999⟩ ⟨(7661285498461 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI320.leaf_pos x hmem

/-- Leaf `321` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI321.ctxC.D := hx
  have hsrc : (pnodes ⟨(65711437519667 : Int), 999999999999⟩ ⟨(16427859379917 : Int), 249999999999⟩ ⟨(13154268346429 : Int), 249999999999⟩ ⟨(76599149016973 : Int), 999999999999⟩).map PNode6.src = C549NLI321.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI321.c549Cert C549NLI321.ctxC
      C549NLI321.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI321.c549Cert C549NLI321.ctxC
      C549NLI321.sStepC C549NLI321.preC C549NLI321.hstepC
      C549NLI321.c549Check
      (hpre610_of_preC C549NLI321.piLit C549NLI321.preC fun _ => rfl)
      C549NLI321.piSJet rfl (fun _ _ => rfl) ⟨(65711437519667 : Int), 999999999999⟩ ⟨(16427859379917 : Int), 249999999999⟩ ⟨(13154268346429 : Int), 249999999999⟩ ⟨(76599149016973 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI321.leaf_pos x hmem

/-- Leaf `322` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI322.ctxC.D := hx
  have hsrc : (pnodes ⟨(17027112079273 : Int), 249999999999⟩ ⟨(68108448317093 : Int), 999999999999⟩ ⟨(6861900859039 : Int), 124999999999⟩ ⟨(15829134817507 : Int), 199999999999⟩).map PNode6.src = C549NLI322.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI322.c549Cert C549NLI322.ctxC
      C549NLI322.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI322.c549Cert C549NLI322.ctxC
      C549NLI322.sStepC C549NLI322.preC C549NLI322.hstepC
      C549NLI322.c549Check
      (hpre610_of_preC C549NLI322.piLit C549NLI322.preC fun _ => rfl)
      C549NLI322.piSJet rfl (fun _ _ => rfl) ⟨(17027112079273 : Int), 249999999999⟩ ⟨(68108448317093 : Int), 999999999999⟩ ⟨(6861900859039 : Int), 124999999999⟩ ⟨(15829134817507 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI322.leaf_pos x hmem

/-- Leaf `323` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI323.ctxC.D := hx
  have hsrc : (pnodes ⟨(64419477424837 : Int), 999999999999⟩ ⟨(32209738712419 : Int), 499999999999⟩ ⟨(2052318789693 : Int), 39999999999⟩ ⟨(1882025236331 : Int), 24999999999⟩).map PNode6.src = C549NLI323.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI323.c549Cert C549NLI323.ctxC
      C549NLI323.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI323.c549Cert C549NLI323.ctxC
      C549NLI323.sStepC C549NLI323.preC C549NLI323.hstepC
      C549NLI323.c549Check
      (hpre610_of_preC C549NLI323.piLit C549NLI323.preC fun _ => rfl)
      C549NLI323.piSJet rfl (fun _ _ => rfl) ⟨(64419477424837 : Int), 999999999999⟩ ⟨(32209738712419 : Int), 499999999999⟩ ⟨(2052318789693 : Int), 39999999999⟩ ⟨(1882025236331 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI323.leaf_pos x hmem

/-- Leaf `324` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI324.ctxC.D := hx
  have hsrc : (pnodes ⟨(33416595328339 : Int), 499999999999⟩ ⟨(66833190656679 : Int), 999999999999⟩ ⟨(26779013734523 : Int), 499999999999⟩ ⟨(77877393641087 : Int), 999999999999⟩).map PNode6.src = C549NLI324.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI324.c549Cert C549NLI324.ctxC
      C549NLI324.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI324.c549Cert C549NLI324.ctxC
      C549NLI324.sStepC C549NLI324.preC C549NLI324.hstepC
      C549NLI324.c549Check
      (hpre610_of_preC C549NLI324.piLit C549NLI324.preC fun _ => rfl)
      C549NLI324.piSJet rfl (fun _ _ => rfl) ⟨(33416595328339 : Int), 499999999999⟩ ⟨(66833190656679 : Int), 999999999999⟩ ⟨(26779013734523 : Int), 499999999999⟩ ⟨(77877393641087 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI324.leaf_pos x hmem

/-- Leaf `325` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI325.ctxC.D := hx
  have hsrc : (pnodes ⟨(33416595328339 : Int), 499999999999⟩ ⟨(66833190656679 : Int), 999999999999⟩ ⟨(1674266108807 : Int), 31249999999⟩ ⟨(3893233789387 : Int), 49999999999⟩).map PNode6.src = C549NLI325.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI325.c549Cert C549NLI325.ctxC
      C549NLI325.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI325.c549Cert C549NLI325.ctxC
      C549NLI325.sStepC C549NLI325.preC C549NLI325.hstepC
      C549NLI325.c549Check
      (hpre610_of_preC C549NLI325.piLit C549NLI325.preC fun _ => rfl)
      C549NLI325.piSJet rfl (fun _ _ => rfl) ⟨(33416595328339 : Int), 499999999999⟩ ⟨(66833190656679 : Int), 999999999999⟩ ⟨(1674266108807 : Int), 31249999999⟩ ⟨(3893233789387 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI325.leaf_pos x hmem

/-- Leaf `326` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI326.ctxC.D := hx
  have hsrc : (pnodes ⟨(69414488426581 : Int), 999999999999⟩ ⟨(34707244213291 : Int), 499999999999⟩ ⟨(56028449632403 : Int), 999999999999⟩ ⟨(80607414291971 : Int), 999999999999⟩).map PNode6.src = C549NLI326.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI326.c549Cert C549NLI326.ctxC
      C549NLI326.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI326.c549Cert C549NLI326.ctxC
      C549NLI326.sStepC C549NLI326.preC C549NLI326.hstepC
      C549NLI326.c549Check
      (hpre610_of_preC C549NLI326.piLit C549NLI326.preC fun _ => rfl)
      C549NLI326.piSJet rfl (fun _ _ => rfl) ⟨(69414488426581 : Int), 999999999999⟩ ⟨(34707244213291 : Int), 499999999999⟩ ⟨(56028449632403 : Int), 999999999999⟩ ⟨(80607414291971 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI326.leaf_pos x hmem

/-- Leaf `327` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI327.ctxC.D := hx
  have hsrc : (pnodes ⟨(14151213024749 : Int), 249999999999⟩ ⟨(56604852098997 : Int), 999999999999⟩ ⟨(22941170880951 : Int), 499999999999⟩ ⟨(65597479195031 : Int), 999999999999⟩).map PNode6.src = C549NLI327.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI327.c549Cert C549NLI327.ctxC
      C549NLI327.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI327.c549Cert C549NLI327.ctxC
      C549NLI327.sStepC C549NLI327.preC C549NLI327.hstepC
      C549NLI327.c549Check
      (hpre610_of_preC C549NLI327.piLit C549NLI327.preC fun _ => rfl)
      C549NLI327.piSJet rfl (fun _ _ => rfl) ⟨(14151213024749 : Int), 249999999999⟩ ⟨(56604852098997 : Int), 999999999999⟩ ⟨(22941170880951 : Int), 499999999999⟩ ⟨(65597479195031 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI327.leaf_pos x hmem

/-- Leaf `328` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI328.ctxC.D := hx
  have hsrc : (pnodes ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩).map PNode6.src = C549NLI328.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI328.c549Cert C549NLI328.ctxC
      C549NLI328.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI328.c549Cert C549NLI328.ctxC
      C549NLI328.sStepC C549NLI328.preC C549NLI328.hstepC
      C549NLI328.c549Check
      (hpre610_of_preC C549NLI328.piLit C549NLI328.preC fun _ => rfl)
      C549NLI328.piSJet rfl (fun _ _ => rfl) ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI328.leaf_pos x hmem

/-- Leaf `329` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI329.ctxC.D := hx
  have hsrc : (pnodes ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩).map PNode6.src = C549NLI329.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI329.c549Cert C549NLI329.ctxC
      C549NLI329.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI329.c549Cert C549NLI329.ctxC
      C549NLI329.sStepC C549NLI329.preC C549NLI329.hstepC
      C549NLI329.c549Check
      (hpre610_of_preC C549NLI329.piLit C549NLI329.preC fun _ => rfl)
      C549NLI329.piSJet rfl (fun _ _ => rfl) ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI329.leaf_pos x hmem

/-- Leaf `330` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI330.ctxC.D := hx
  have hsrc : (pnodes ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩).map PNode6.src = C549NLI330.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI330.c549Cert C549NLI330.ctxC
      C549NLI330.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI330.c549Cert C549NLI330.ctxC
      C549NLI330.sStepC C549NLI330.preC C549NLI330.hstepC
      C549NLI330.c549Check
      (hpre610_of_preC C549NLI330.piLit C549NLI330.preC fun _ => rfl)
      C549NLI330.piSJet rfl (fun _ _ => rfl) ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI330.leaf_pos x hmem

/-- Leaf `331` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI331.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI331.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI331.c549Cert C549NLI331.ctxC
      C549NLI331.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI331.c549Cert C549NLI331.ctxC
      C549NLI331.sStepC C549NLI331.preC C549NLI331.hstepC
      C549NLI331.c549Check
      (hpre610_of_preC C549NLI331.piLit C549NLI331.preC fun _ => rfl)
      C549NLI331.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI331.leaf_pos x hmem

/-- Leaf `332` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI332.ctxC.D := hx
  have hsrc : (pnodes ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(48276007489207 : Int), 999999999999⟩ ⟨(68047273419857 : Int), 999999999999⟩).map PNode6.src = C549NLI332.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI332.c549Cert C549NLI332.ctxC
      C549NLI332.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI332.c549Cert C549NLI332.ctxC
      C549NLI332.sStepC C549NLI332.preC C549NLI332.hstepC
      C549NLI332.c549Check
      (hpre610_of_preC C549NLI332.piLit C549NLI332.preC fun _ => rfl)
      C549NLI332.piSJet rfl (fun _ _ => rfl) ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(48276007489207 : Int), 999999999999⟩ ⟨(68047273419857 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI332.leaf_pos x hmem

/-- Leaf `333` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI333.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩).map PNode6.src = C549NLI333.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI333.c549Cert C549NLI333.ctxC
      C549NLI333.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI333.c549Cert C549NLI333.ctxC
      C549NLI333.sStepC C549NLI333.preC C549NLI333.hstepC
      C549NLI333.c549Check
      (hpre610_of_preC C549NLI333.piLit C549NLI333.preC fun _ => rfl)
      C549NLI333.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI333.leaf_pos x hmem

/-- Leaf `334` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI334.ctxC.D := hx
  have hsrc : (pnodes ⟨(15449859400297 : Int), 249999999999⟩ ⟨(61799437601189 : Int), 999999999999⟩ ⟨(49625058743369 : Int), 999999999999⟩ ⟨(35971149968981 : Int), 499999999999⟩).map PNode6.src = C549NLI334.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI334.c549Cert C549NLI334.ctxC
      C549NLI334.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI334.c549Cert C549NLI334.ctxC
      C549NLI334.sStepC C549NLI334.preC C549NLI334.hstepC
      C549NLI334.c549Check
      (hpre610_of_preC C549NLI334.piLit C549NLI334.preC fun _ => rfl)
      C549NLI334.piSJet rfl (fun _ _ => rfl) ⟨(15449859400297 : Int), 249999999999⟩ ⟨(61799437601189 : Int), 999999999999⟩ ⟨(49625058743369 : Int), 999999999999⟩ ⟨(35971149968981 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI334.leaf_pos x hmem

/-- Leaf `335` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI335.ctxC.D := hx
  have hsrc : (pnodes ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩).map PNode6.src = C549NLI335.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI335.c549Cert C549NLI335.ctxC
      C549NLI335.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI335.c549Cert C549NLI335.ctxC
      C549NLI335.sStepC C549NLI335.preC C549NLI335.hstepC
      C549NLI335.c549Check
      (hpre610_of_preC C549NLI335.piLit C549NLI335.preC fun _ => rfl)
      C549NLI335.piSJet rfl (fun _ _ => rfl) ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI335.leaf_pos x hmem

/-- Leaf `336` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI336.ctxC.D := hx
  have hsrc : (pnodes ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩).map PNode6.src = C549NLI336.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI336.c549Cert C549NLI336.ctxC
      C549NLI336.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI336.c549Cert C549NLI336.ctxC
      C549NLI336.sStepC C549NLI336.preC C549NLI336.hstepC
      C549NLI336.c549Check
      (hpre610_of_preC C549NLI336.piLit C549NLI336.preC fun _ => rfl)
      C549NLI336.piSJet rfl (fun _ _ => rfl) ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI336.leaf_pos x hmem

/-- Leaf `337` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI337.ctxC.D := hx
  have hsrc : (pnodes ⟨(53999996952617 : Int), 999999999999⟩ ⟨(26999998476309 : Int), 499999999999⟩ ⟨(46155575644429 : Int), 999999999999⟩ ⟨(15210321698391 : Int), 249999999999⟩).map PNode6.src = C549NLI337.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI337.c549Cert C549NLI337.ctxC
      C549NLI337.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI337.c549Cert C549NLI337.ctxC
      C549NLI337.sStepC C549NLI337.preC C549NLI337.hstepC
      C549NLI337.c549Check
      (hpre610_of_preC C549NLI337.piLit C549NLI337.preC fun _ => rfl)
      C549NLI337.piSJet rfl (fun _ _ => rfl) ⟨(53999996952617 : Int), 999999999999⟩ ⟨(26999998476309 : Int), 499999999999⟩ ⟨(46155575644429 : Int), 999999999999⟩ ⟨(15210321698391 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI337.leaf_pos x hmem

/-- Leaf `338` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI338.ctxC.D := hx
  have hsrc : (pnodes ⟨(53646720930953 : Int), 999999999999⟩ ⟨(26823360465477 : Int), 499999999999⟩ ⟨(22615714460589 : Int), 499999999999⟩ ⟨(152275637641 : Int), 2499999999⟩).map PNode6.src = C549NLI338.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI338.c549Cert C549NLI338.ctxC
      C549NLI338.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI338.c549Cert C549NLI338.ctxC
      C549NLI338.sStepC C549NLI338.preC C549NLI338.hstepC
      C549NLI338.c549Check
      (hpre610_of_preC C549NLI338.piLit C549NLI338.preC fun _ => rfl)
      C549NLI338.piSJet rfl (fun _ _ => rfl) ⟨(53646720930953 : Int), 999999999999⟩ ⟨(26823360465477 : Int), 499999999999⟩ ⟨(22615714460589 : Int), 499999999999⟩ ⟨(152275637641 : Int), 2499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI338.leaf_pos x hmem

/-- Leaf `339` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI339.ctxC.D := hx
  have hsrc : (pnodes ⟨(55462695283469 : Int), 999999999999⟩ ⟨(5546269528347 : Int), 99999999999⟩ ⟨(47140136930411 : Int), 999999999999⟩ ⟨(15672485098087 : Int), 249999999999⟩).map PNode6.src = C549NLI339.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI339.c549Cert C549NLI339.ctxC
      C549NLI339.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI339.c549Cert C549NLI339.ctxC
      C549NLI339.sStepC C549NLI339.preC C549NLI339.hstepC
      C549NLI339.c549Check
      (hpre610_of_preC C549NLI339.piLit C549NLI339.preC fun _ => rfl)
      C549NLI339.piSJet rfl (fun _ _ => rfl) ⟨(55462695283469 : Int), 999999999999⟩ ⟨(5546269528347 : Int), 99999999999⟩ ⟨(47140136930411 : Int), 999999999999⟩ ⟨(15672485098087 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI339.leaf_pos x hmem

/-- Leaf `340` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI340.ctxC.D := hx
  have hsrc : (pnodes ⟨(58244146796089 : Int), 999999999999⟩ ⟨(5824414679609 : Int), 99999999999⟩ ⟨(48598449985981 : Int), 999999999999⟩ ⟨(66505277467047 : Int), 999999999999⟩).map PNode6.src = C549NLI340.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI340.c549Cert C549NLI340.ctxC
      C549NLI340.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI340.c549Cert C549NLI340.ctxC
      C549NLI340.sStepC C549NLI340.preC C549NLI340.hstepC
      C549NLI340.c549Check
      (hpre610_of_preC C549NLI340.piLit C549NLI340.preC fun _ => rfl)
      C549NLI340.piSJet rfl (fun _ _ => rfl) ⟨(58244146796089 : Int), 999999999999⟩ ⟨(5824414679609 : Int), 99999999999⟩ ⟨(48598449985981 : Int), 999999999999⟩ ⟨(66505277467047 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI340.leaf_pos x hmem

/-- Leaf `341` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI341.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI341.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI341.c549Cert C549NLI341.ctxC
      C549NLI341.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI341.c549Cert C549NLI341.ctxC
      C549NLI341.sStepC C549NLI341.preC C549NLI341.hstepC
      C549NLI341.c549Check
      (hpre610_of_preC C549NLI341.piLit C549NLI341.preC fun _ => rfl)
      C549NLI341.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI341.leaf_pos x hmem

/-- Leaf `342` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI342.ctxC.D := hx
  have hsrc : (pnodes ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩).map PNode6.src = C549NLI342.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI342.c549Cert C549NLI342.ctxC
      C549NLI342.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI342.c549Cert C549NLI342.ctxC
      C549NLI342.sStepC C549NLI342.preC C549NLI342.hstepC
      C549NLI342.c549Check
      (hpre610_of_preC C549NLI342.piLit C549NLI342.preC fun _ => rfl)
      C549NLI342.piSJet rfl (fun _ _ => rfl) ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI342.leaf_pos x hmem

/-- Leaf `343` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI343.ctxC.D := hx
  have hsrc : (pnodes ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩).map PNode6.src = C549NLI343.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI343.c549Cert C549NLI343.ctxC
      C549NLI343.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI343.c549Cert C549NLI343.ctxC
      C549NLI343.sStepC C549NLI343.preC C549NLI343.hstepC
      C549NLI343.c549Check
      (hpre610_of_preC C549NLI343.piLit C549NLI343.preC fun _ => rfl)
      C549NLI343.piSJet rfl (fun _ _ => rfl) ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI343.leaf_pos x hmem

/-- Leaf `344` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI344.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩).map PNode6.src = C549NLI344.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI344.c549Cert C549NLI344.ctxC
      C549NLI344.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI344.c549Cert C549NLI344.ctxC
      C549NLI344.sStepC C549NLI344.preC C549NLI344.hstepC
      C549NLI344.c549Check
      (hpre610_of_preC C549NLI344.piLit C549NLI344.preC fun _ => rfl)
      C549NLI344.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI344.leaf_pos x hmem

/-- Leaf `345` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI345.ctxC.D := hx
  have hsrc : (pnodes ⟨(14861740241589 : Int), 249999999999⟩ ⟨(59446960966357 : Int), 999999999999⟩ ⟨(23855725659811 : Int), 499999999999⟩ ⟨(8652582480507 : Int), 124999999999⟩).map PNode6.src = C549NLI345.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI345.c549Cert C549NLI345.ctxC
      C549NLI345.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI345.c549Cert C549NLI345.ctxC
      C549NLI345.sStepC C549NLI345.preC C549NLI345.hstepC
      C549NLI345.c549Check
      (hpre610_of_preC C549NLI345.piLit C549NLI345.preC fun _ => rfl)
      C549NLI345.piSJet rfl (fun _ _ => rfl) ⟨(14861740241589 : Int), 249999999999⟩ ⟨(59446960966357 : Int), 999999999999⟩ ⟨(23855725659811 : Int), 499999999999⟩ ⟨(8652582480507 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI345.leaf_pos x hmem

/-- Leaf `346` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI346.ctxC.D := hx
  have hsrc : (pnodes ⟨(62050147096323 : Int), 999999999999⟩ ⟨(15512536774081 : Int), 249999999999⟩ ⟨(25545656872241 : Int), 499999999999⟩ ⟨(71345071092639 : Int), 999999999999⟩).map PNode6.src = C549NLI346.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI346.c549Cert C549NLI346.ctxC
      C549NLI346.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI346.c549Cert C549NLI346.ctxC
      C549NLI346.sStepC C549NLI346.preC C549NLI346.hstepC
      C549NLI346.c549Check
      (hpre610_of_preC C549NLI346.piLit C549NLI346.preC fun _ => rfl)
      C549NLI346.piSJet rfl (fun _ _ => rfl) ⟨(62050147096323 : Int), 999999999999⟩ ⟨(15512536774081 : Int), 249999999999⟩ ⟨(25545656872241 : Int), 499999999999⟩ ⟨(71345071092639 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI346.leaf_pos x hmem

/-- Leaf `347` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI347.ctxC.D := hx
  have hsrc : (pnodes ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩).map PNode6.src = C549NLI347.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI347.c549Cert C549NLI347.ctxC
      C549NLI347.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI347.c549Cert C549NLI347.ctxC
      C549NLI347.sStepC C549NLI347.preC C549NLI347.hstepC
      C549NLI347.c549Check
      (hpre610_of_preC C549NLI347.piLit C549NLI347.preC fun _ => rfl)
      C549NLI347.piSJet rfl (fun _ _ => rfl) ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI347.leaf_pos x hmem

/-- Leaf `348` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI348.ctxC.D := hx
  have hsrc : (pnodes ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩).map PNode6.src = C549NLI348.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI348.c549Cert C549NLI348.ctxC
      C549NLI348.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI348.c549Cert C549NLI348.ctxC
      C549NLI348.sStepC C549NLI348.preC C549NLI348.hstepC
      C549NLI348.c549Check
      (hpre610_of_preC C549NLI348.piLit C549NLI348.preC fun _ => rfl)
      C549NLI348.piSJet rfl (fun _ _ => rfl) ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI348.leaf_pos x hmem

/-- Leaf `349` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI349.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI349.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI349.c549Cert C549NLI349.ctxC
      C549NLI349.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI349.c549Cert C549NLI349.ctxC
      C549NLI349.sStepC C549NLI349.preC C549NLI349.hstepC
      C549NLI349.c549Check
      (hpre610_of_preC C549NLI349.piLit C549NLI349.preC fun _ => rfl)
      C549NLI349.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI349.leaf_pos x hmem

/-- Leaf `350` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI350.ctxC.D := hx
  have hsrc : (pnodes ⟨(3834396212893 : Int), 62499999999⟩ ⟨(61350339406289 : Int), 999999999999⟩ ⟨(10117241146643 : Int), 199999999999⟩ ⟨(35244730386437 : Int), 499999999999⟩).map PNode6.src = C549NLI350.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI350.c549Cert C549NLI350.ctxC
      C549NLI350.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI350.c549Cert C549NLI350.ctxC
      C549NLI350.sStepC C549NLI350.preC C549NLI350.hstepC
      C549NLI350.c549Check
      (hpre610_of_preC C549NLI350.piLit C549NLI350.preC fun _ => rfl)
      C549NLI350.piSJet rfl (fun _ _ => rfl) ⟨(3834396212893 : Int), 62499999999⟩ ⟨(61350339406289 : Int), 999999999999⟩ ⟨(10117241146643 : Int), 199999999999⟩ ⟨(35244730386437 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI350.leaf_pos x hmem

/-- Leaf `351` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI351.ctxC.D := hx
  have hsrc : (pnodes ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩).map PNode6.src = C549NLI351.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI351.c549Cert C549NLI351.ctxC
      C549NLI351.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI351.c549Cert C549NLI351.ctxC
      C549NLI351.sStepC C549NLI351.preC C549NLI351.hstepC
      C549NLI351.c549Check
      (hpre610_of_preC C549NLI351.piLit C549NLI351.preC fun _ => rfl)
      C549NLI351.piSJet rfl (fun _ _ => rfl) ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI351.leaf_pos x hmem

/-- Leaf `352` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI352.ctxC.D := hx
  have hsrc : (pnodes ⟨(61813532213291 : Int), 999999999999⟩ ⟨(15453383053323 : Int), 249999999999⟩ ⟨(12405664097863 : Int), 249999999999⟩ ⟨(71968170061653 : Int), 999999999999⟩).map PNode6.src = C549NLI352.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI352.c549Cert C549NLI352.ctxC
      C549NLI352.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI352.c549Cert C549NLI352.ctxC
      C549NLI352.sStepC C549NLI352.preC C549NLI352.hstepC
      C549NLI352.c549Check
      (hpre610_of_preC C549NLI352.piLit C549NLI352.preC fun _ => rfl)
      C549NLI352.piSJet rfl (fun _ _ => rfl) ⟨(61813532213291 : Int), 999999999999⟩ ⟨(15453383053323 : Int), 249999999999⟩ ⟨(12405664097863 : Int), 249999999999⟩ ⟨(71968170061653 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI352.leaf_pos x hmem

/-- Leaf `353` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI353.ctxC.D := hx
  have hsrc : (pnodes ⟨(321810077571 : Int), 4999999999⟩ ⟨(64362015514201 : Int), 999999999999⟩ ⟨(52048579843649 : Int), 999999999999⟩ ⟨(37335919093949 : Int), 499999999999⟩).map PNode6.src = C549NLI353.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI353.c549Cert C549NLI353.ctxC
      C549NLI353.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI353.c549Cert C549NLI353.ctxC
      C549NLI353.sStepC C549NLI353.preC C549NLI353.hstepC
      C549NLI353.c549Check
      (hpre610_of_preC C549NLI353.piLit C549NLI353.preC fun _ => rfl)
      C549NLI353.piSJet rfl (fun _ _ => rfl) ⟨(321810077571 : Int), 4999999999⟩ ⟨(64362015514201 : Int), 999999999999⟩ ⟨(52048579843649 : Int), 999999999999⟩ ⟨(37335919093949 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI353.leaf_pos x hmem

/-- Leaf `354` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI354.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI354.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI354.c549Cert C549NLI354.ctxC
      C549NLI354.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI354.c549Cert C549NLI354.ctxC
      C549NLI354.sStepC C549NLI354.preC C549NLI354.hstepC
      C549NLI354.c549Check
      (hpre610_of_preC C549NLI354.piLit C549NLI354.preC fun _ => rfl)
      C549NLI354.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI354.leaf_pos x hmem

/-- Leaf `355` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI355.ctxC.D := hx
  have hsrc : (pnodes ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩).map PNode6.src = C549NLI355.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI355.c549Cert C549NLI355.ctxC
      C549NLI355.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI355.c549Cert C549NLI355.ctxC
      C549NLI355.sStepC C549NLI355.preC C549NLI355.hstepC
      C549NLI355.c549Check
      (hpre610_of_preC C549NLI355.piLit C549NLI355.preC fun _ => rfl)
      C549NLI355.piSJet rfl (fun _ _ => rfl) ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI355.leaf_pos x hmem

/-- Leaf `356` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI356.ctxC.D := hx
  have hsrc : (pnodes ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩).map PNode6.src = C549NLI356.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI356.c549Cert C549NLI356.ctxC
      C549NLI356.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI356.c549Cert C549NLI356.ctxC
      C549NLI356.sStepC C549NLI356.preC C549NLI356.hstepC
      C549NLI356.c549Check
      (hpre610_of_preC C549NLI356.piLit C549NLI356.preC fun _ => rfl)
      C549NLI356.piSJet rfl (fun _ _ => rfl) ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI356.leaf_pos x hmem

/-- Leaf `357` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI357.ctxC.D := hx
  have hsrc : (pnodes ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩).map PNode6.src = C549NLI357.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI357.c549Cert C549NLI357.ctxC
      C549NLI357.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI357.c549Cert C549NLI357.ctxC
      C549NLI357.sStepC C549NLI357.preC C549NLI357.hstepC
      C549NLI357.c549Check
      (hpre610_of_preC C549NLI357.piLit C549NLI357.preC fun _ => rfl)
      C549NLI357.piSJet rfl (fun _ _ => rfl) ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI357.leaf_pos x hmem

/-- Leaf `358` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI358.ctxC.D := hx
  have hsrc : (pnodes ⟨(12478174146473 : Int), 199999999999⟩ ⟨(31195435366183 : Int), 499999999999⟩ ⟨(51195409776969 : Int), 999999999999⟩ ⟨(14372573213247 : Int), 199999999999⟩).map PNode6.src = C549NLI358.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI358.c549Cert C549NLI358.ctxC
      C549NLI358.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI358.c549Cert C549NLI358.ctxC
      C549NLI358.sStepC C549NLI358.preC C549NLI358.hstepC
      C549NLI358.c549Check
      (hpre610_of_preC C549NLI358.piLit C549NLI358.preC fun _ => rfl)
      C549NLI358.piSJet rfl (fun _ _ => rfl) ⟨(12478174146473 : Int), 199999999999⟩ ⟨(31195435366183 : Int), 499999999999⟩ ⟨(51195409776969 : Int), 999999999999⟩ ⟨(14372573213247 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI358.leaf_pos x hmem

/-- Leaf `359` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI359.ctxC.D := hx
  have hsrc : (pnodes ⟨(62022062211399 : Int), 999999999999⟩ ⟨(310110311057 : Int), 4999999999⟩ ⟨(51059535978651 : Int), 999999999999⟩ ⟨(14263794989489 : Int), 199999999999⟩).map PNode6.src = C549NLI359.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI359.c549Cert C549NLI359.ctxC
      C549NLI359.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI359.c549Cert C549NLI359.ctxC
      C549NLI359.sStepC C549NLI359.preC C549NLI359.hstepC
      C549NLI359.c549Check
      (hpre610_of_preC C549NLI359.piLit C549NLI359.preC fun _ => rfl)
      C549NLI359.piSJet rfl (fun _ _ => rfl) ⟨(62022062211399 : Int), 999999999999⟩ ⟨(310110311057 : Int), 4999999999⟩ ⟨(51059535978651 : Int), 999999999999⟩ ⟨(14263794989489 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI359.leaf_pos x hmem

/-- Leaf `360` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI360.ctxC.D := hx
  have hsrc : (pnodes ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩).map PNode6.src = C549NLI360.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI360.c549Cert C549NLI360.ctxC
      C549NLI360.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI360.c549Cert C549NLI360.ctxC
      C549NLI360.sStepC C549NLI360.preC C549NLI360.hstepC
      C549NLI360.c549Check
      (hpre610_of_preC C549NLI360.piLit C549NLI360.preC fun _ => rfl)
      C549NLI360.piSJet rfl (fun _ _ => rfl) ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI360.leaf_pos x hmem

/-- Leaf `361` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI361.ctxC.D := hx
  have hsrc : (pnodes ⟨(65103058093999 : Int), 999999999999⟩ ⟨(32551529047 : Int), 499999999⟩ ⟨(10528396200343 : Int), 199999999999⟩ ⟨(37767837449993 : Int), 499999999999⟩).map PNode6.src = C549NLI361.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI361.c549Cert C549NLI361.ctxC
      C549NLI361.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI361.c549Cert C549NLI361.ctxC
      C549NLI361.sStepC C549NLI361.preC C549NLI361.hstepC
      C549NLI361.c549Check
      (hpre610_of_preC C549NLI361.piLit C549NLI361.preC fun _ => rfl)
      C549NLI361.piSJet rfl (fun _ _ => rfl) ⟨(65103058093999 : Int), 999999999999⟩ ⟨(32551529047 : Int), 499999999⟩ ⟨(10528396200343 : Int), 199999999999⟩ ⟨(37767837449993 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI361.leaf_pos x hmem

/-- Leaf `362` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI362.ctxC.D := hx
  have hsrc : (pnodes ⟨(62903128593691 : Int), 999999999999⟩ ⟨(15725782148423 : Int), 249999999999⟩ ⟨(12969154170951 : Int), 249999999999⟩ ⟨(72266339434003 : Int), 999999999999⟩).map PNode6.src = C549NLI362.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI362.c549Cert C549NLI362.ctxC
      C549NLI362.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI362.c549Cert C549NLI362.ctxC
      C549NLI362.sStepC C549NLI362.preC C549NLI362.hstepC
      C549NLI362.c549Check
      (hpre610_of_preC C549NLI362.piLit C549NLI362.preC fun _ => rfl)
      C549NLI362.piSJet rfl (fun _ _ => rfl) ⟨(62903128593691 : Int), 999999999999⟩ ⟨(15725782148423 : Int), 249999999999⟩ ⟨(12969154170951 : Int), 249999999999⟩ ⟨(72266339434003 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI362.leaf_pos x hmem

/-- Leaf `363` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI363.ctxC.D := hx
  have hsrc : (pnodes ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩).map PNode6.src = C549NLI363.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI363.c549Cert C549NLI363.ctxC
      C549NLI363.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI363.c549Cert C549NLI363.ctxC
      C549NLI363.sStepC C549NLI363.preC C549NLI363.hstepC
      C549NLI363.c549Check
      (hpre610_of_preC C549NLI363.piLit C549NLI363.preC fun _ => rfl)
      C549NLI363.piSJet rfl (fun _ _ => rfl) ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI363.leaf_pos x hmem

/-- Leaf `364` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI364.ctxC.D := hx
  have hsrc : (pnodes ⟨(65907502347579 : Int), 999999999999⟩ ⟨(3295375117379 : Int), 49999999999⟩ ⟨(2668012629333 : Int), 49999999999⟩ ⟨(3821086617469 : Int), 49999999999⟩).map PNode6.src = C549NLI364.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI364.c549Cert C549NLI364.ctxC
      C549NLI364.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI364.c549Cert C549NLI364.ctxC
      C549NLI364.sStepC C549NLI364.preC C549NLI364.hstepC
      C549NLI364.c549Check
      (hpre610_of_preC C549NLI364.piLit C549NLI364.preC fun _ => rfl)
      C549NLI364.piSJet rfl (fun _ _ => rfl) ⟨(65907502347579 : Int), 999999999999⟩ ⟨(3295375117379 : Int), 49999999999⟩ ⟨(2668012629333 : Int), 49999999999⟩ ⟨(3821086617469 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI364.leaf_pos x hmem

/-- Leaf `365` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI365.ctxC.D := hx
  have hsrc : (pnodes ⟨(65823079499333 : Int), 999999999999⟩ ⟨(32911539749667 : Int), 499999999999⟩ ⟨(26640408879777 : Int), 499999999999⟩ ⟨(76331579627467 : Int), 999999999999⟩).map PNode6.src = C549NLI365.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI365.c549Cert C549NLI365.ctxC
      C549NLI365.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI365.c549Cert C549NLI365.ctxC
      C549NLI365.sStepC C549NLI365.preC C549NLI365.hstepC
      C549NLI365.c549Check
      (hpre610_of_preC C549NLI365.piLit C549NLI365.preC fun _ => rfl)
      C549NLI365.piSJet rfl (fun _ _ => rfl) ⟨(65823079499333 : Int), 999999999999⟩ ⟨(32911539749667 : Int), 499999999999⟩ ⟨(26640408879777 : Int), 499999999999⟩ ⟨(76331579627467 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI365.leaf_pos x hmem

/-- Leaf `366` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI366.ctxC.D := hx
  have hsrc : (pnodes ⟨(2744990966677 : Int), 39999999999⟩ ⟨(34312387083463 : Int), 499999999999⟩ ⟨(27987371136479 : Int), 499999999999⟩ ⟨(1238772574687 : Int), 15624999999⟩).map PNode6.src = C549NLI366.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI366.c549Cert C549NLI366.ctxC
      C549NLI366.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI366.c549Cert C549NLI366.ctxC
      C549NLI366.sStepC C549NLI366.preC C549NLI366.hstepC
      C549NLI366.c549Check
      (hpre610_of_preC C549NLI366.piLit C549NLI366.preC fun _ => rfl)
      C549NLI366.piSJet rfl (fun _ _ => rfl) ⟨(2744990966677 : Int), 39999999999⟩ ⟨(34312387083463 : Int), 499999999999⟩ ⟨(27987371136479 : Int), 499999999999⟩ ⟨(1238772574687 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI366.leaf_pos x hmem

/-- Leaf `367` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI367.ctxC.D := hx
  have hsrc : (pnodes ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩).map PNode6.src = C549NLI367.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI367.c549Cert C549NLI367.ctxC
      C549NLI367.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI367.c549Cert C549NLI367.ctxC
      C549NLI367.sStepC C549NLI367.preC C549NLI367.hstepC
      C549NLI367.c549Check
      (hpre610_of_preC C549NLI367.piLit C549NLI367.preC fun _ => rfl)
      C549NLI367.piSJet rfl (fun _ _ => rfl) ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI367.leaf_pos x hmem

/-- Leaf `368` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI368.ctxC.D := hx
  have hsrc : (pnodes ⟨(61699961377647 : Int), 999999999999⟩ ⟨(3856247586103 : Int), 62499999999⟩ ⟨(26095716732161 : Int), 499999999999⟩ ⟨(4370455112951 : Int), 62499999999⟩).map PNode6.src = C549NLI368.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI368.c549Cert C549NLI368.ctxC
      C549NLI368.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI368.c549Cert C549NLI368.ctxC
      C549NLI368.sStepC C549NLI368.preC C549NLI368.hstepC
      C549NLI368.c549Check
      (hpre610_of_preC C549NLI368.piLit C549NLI368.preC fun _ => rfl)
      C549NLI368.piSJet rfl (fun _ _ => rfl) ⟨(61699961377647 : Int), 999999999999⟩ ⟨(3856247586103 : Int), 62499999999⟩ ⟨(26095716732161 : Int), 499999999999⟩ ⟨(4370455112951 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI368.leaf_pos x hmem

/-- Leaf `369` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI369.ctxC.D := hx
  have hsrc : (pnodes ⟨(130077964647 : Int), 1999999999⟩ ⟨(65038982323501 : Int), 999999999999⟩ ⟨(5565818406669 : Int), 99999999999⟩ ⟨(73227761059257 : Int), 999999999999⟩).map PNode6.src = C549NLI369.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI369.c549Cert C549NLI369.ctxC
      C549NLI369.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI369.c549Cert C549NLI369.ctxC
      C549NLI369.sStepC C549NLI369.preC C549NLI369.hstepC
      C549NLI369.c549Check
      (hpre610_of_preC C549NLI369.piLit C549NLI369.preC fun _ => rfl)
      C549NLI369.piSJet rfl (fun _ _ => rfl) ⟨(130077964647 : Int), 1999999999⟩ ⟨(65038982323501 : Int), 999999999999⟩ ⟨(5565818406669 : Int), 99999999999⟩ ⟨(73227761059257 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI369.leaf_pos x hmem

/-- Leaf `370` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI370.ctxC.D := hx
  have hsrc : (pnodes ⟨(66129843489523 : Int), 999999999999⟩ ⟨(16532460872381 : Int), 249999999999⟩ ⟨(27430111184097 : Int), 499999999999⟩ ⟨(37870398735721 : Int), 499999999999⟩).map PNode6.src = C549NLI370.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI370.c549Cert C549NLI370.ctxC
      C549NLI370.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI370.c549Cert C549NLI370.ctxC
      C549NLI370.sStepC C549NLI370.preC C549NLI370.hstepC
      C549NLI370.c549Check
      (hpre610_of_preC C549NLI370.piLit C549NLI370.preC fun _ => rfl)
      C549NLI370.piSJet rfl (fun _ _ => rfl) ⟨(66129843489523 : Int), 999999999999⟩ ⟨(16532460872381 : Int), 249999999999⟩ ⟨(27430111184097 : Int), 499999999999⟩ ⟨(37870398735721 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI370.leaf_pos x hmem

/-- Leaf `371` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI371.ctxC.D := hx
  have hsrc : (pnodes ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩).map PNode6.src = C549NLI371.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI371.c549Cert C549NLI371.ctxC
      C549NLI371.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI371.c549Cert C549NLI371.ctxC
      C549NLI371.sStepC C549NLI371.preC C549NLI371.hstepC
      C549NLI371.c549Check
      (hpre610_of_preC C549NLI371.piLit C549NLI371.preC fun _ => rfl)
      C549NLI371.piSJet rfl (fun _ _ => rfl) ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI371.leaf_pos x hmem

/-- Leaf `372` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI372.ctxC.D := hx
  have hsrc : (pnodes ⟨(66384158673107 : Int), 999999999999⟩ ⟨(16596039668277 : Int), 249999999999⟩ ⟨(10737340951119 : Int), 199999999999⟩ ⟨(77015912498381 : Int), 999999999999⟩).map PNode6.src = C549NLI372.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI372.c549Cert C549NLI372.ctxC
      C549NLI372.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI372.c549Cert C549NLI372.ctxC
      C549NLI372.sStepC C549NLI372.preC C549NLI372.hstepC
      C549NLI372.c549Check
      (hpre610_of_preC C549NLI372.piLit C549NLI372.preC fun _ => rfl)
      C549NLI372.piSJet rfl (fun _ _ => rfl) ⟨(66384158673107 : Int), 999999999999⟩ ⟨(16596039668277 : Int), 249999999999⟩ ⟨(10737340951119 : Int), 199999999999⟩ ⟨(77015912498381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI372.leaf_pos x hmem

/-- Leaf `373` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI373.ctxC.D := hx
  have hsrc : (pnodes ⟨(69414896714837 : Int), 999999999999⟩ ⟨(34707448357419 : Int), 499999999999⟩ ⟨(14153573469083 : Int), 249999999999⟩ ⟨(40098869998877 : Int), 499999999999⟩).map PNode6.src = C549NLI373.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI373.c549Cert C549NLI373.ctxC
      C549NLI373.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI373.c549Cert C549NLI373.ctxC
      C549NLI373.sStepC C549NLI373.preC C549NLI373.hstepC
      C549NLI373.c549Check
      (hpre610_of_preC C549NLI373.piLit C549NLI373.preC fun _ => rfl)
      C549NLI373.piSJet rfl (fun _ _ => rfl) ⟨(69414896714837 : Int), 999999999999⟩ ⟨(34707448357419 : Int), 499999999999⟩ ⟨(14153573469083 : Int), 249999999999⟩ ⟨(40098869998877 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI373.leaf_pos x hmem

/-- Leaf `374` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI374.ctxC.D := hx
  have hsrc : (pnodes ⟨(3294623711783 : Int), 49999999999⟩ ⟨(65892474235661 : Int), 999999999999⟩ ⟨(53362486674169 : Int), 999999999999⟩ ⟨(38197124688069 : Int), 499999999999⟩).map PNode6.src = C549NLI374.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI374.c549Cert C549NLI374.ctxC
      C549NLI374.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI374.c549Cert C549NLI374.ctxC
      C549NLI374.sStepC C549NLI374.preC C549NLI374.hstepC
      C549NLI374.c549Check
      (hpre610_of_preC C549NLI374.piLit C549NLI374.preC fun _ => rfl)
      C549NLI374.piSJet rfl (fun _ _ => rfl) ⟨(3294623711783 : Int), 49999999999⟩ ⟨(65892474235661 : Int), 999999999999⟩ ⟨(53362486674169 : Int), 999999999999⟩ ⟨(38197124688069 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI374.leaf_pos x hmem

/-- Leaf `375` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI375.ctxC.D := hx
  have hsrc : (pnodes ⟨(2744990966677 : Int), 39999999999⟩ ⟨(34312387083463 : Int), 499999999999⟩ ⟨(27978523315773 : Int), 499999999999⟩ ⟨(79293935399867 : Int), 999999999999⟩).map PNode6.src = C549NLI375.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI375.c549Cert C549NLI375.ctxC
      C549NLI375.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI375.c549Cert C549NLI375.ctxC
      C549NLI375.sStepC C549NLI375.preC C549NLI375.hstepC
      C549NLI375.c549Check
      (hpre610_of_preC C549NLI375.piLit C549NLI375.preC fun _ => rfl)
      C549NLI375.piSJet rfl (fun _ _ => rfl) ⟨(2744990966677 : Int), 39999999999⟩ ⟨(34312387083463 : Int), 499999999999⟩ ⟨(27978523315773 : Int), 499999999999⟩ ⟨(79293935399867 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI375.leaf_pos x hmem

/-- Leaf `376` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI376.ctxC.D := hx
  have hsrc : (pnodes ⟨(2744990966677 : Int), 39999999999⟩ ⟨(34312387083463 : Int), 499999999999⟩ ⟨(27987371136479 : Int), 499999999999⟩ ⟨(1238772574687 : Int), 15624999999⟩).map PNode6.src = C549NLI376.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI376.c549Cert C549NLI376.ctxC
      C549NLI376.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI376.c549Cert C549NLI376.ctxC
      C549NLI376.sStepC C549NLI376.preC C549NLI376.hstepC
      C549NLI376.c549Check
      (hpre610_of_preC C549NLI376.piLit C549NLI376.preC fun _ => rfl)
      C549NLI376.piSJet rfl (fun _ _ => rfl) ⟨(2744990966677 : Int), 39999999999⟩ ⟨(34312387083463 : Int), 499999999999⟩ ⟨(27987371136479 : Int), 499999999999⟩ ⟨(1238772574687 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI376.leaf_pos x hmem

/-- Leaf `377` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI377.ctxC.D := hx
  have hsrc : (pnodes ⟨(14288271844193 : Int), 199999999999⟩ ⟨(35720679610483 : Int), 499999999999⟩ ⟨(58669851735113 : Int), 999999999999⟩ ⟨(82253170832849 : Int), 999999999999⟩).map PNode6.src = C549NLI377.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI377.c549Cert C549NLI377.ctxC
      C549NLI377.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI377.c549Cert C549NLI377.ctxC
      C549NLI377.sStepC C549NLI377.preC C549NLI377.hstepC
      C549NLI377.c549Check
      (hpre610_of_preC C549NLI377.piLit C549NLI377.preC fun _ => rfl)
      C549NLI377.piSJet rfl (fun _ _ => rfl) ⟨(14288271844193 : Int), 199999999999⟩ ⟨(35720679610483 : Int), 499999999999⟩ ⟨(58669851735113 : Int), 999999999999⟩ ⟨(82253170832849 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI377.leaf_pos x hmem

/-- Leaf `378` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI378.ctxC.D := hx
  have hsrc : (pnodes ⟨(66159788463589 : Int), 999999999999⟩ ⟨(6615978846359 : Int), 99999999999⟩ ⟨(54894143402981 : Int), 999999999999⟩ ⟨(37884258733499 : Int), 499999999999⟩).map PNode6.src = C549NLI378.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI378.c549Cert C549NLI378.ctxC
      C549NLI378.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI378.c549Cert C549NLI378.ctxC
      C549NLI378.sStepC C549NLI378.preC C549NLI378.hstepC
      C549NLI378.c549Check
      (hpre610_of_preC C549NLI378.piLit C549NLI378.preC fun _ => rfl)
      C549NLI378.piSJet rfl (fun _ _ => rfl) ⟨(66159788463589 : Int), 999999999999⟩ ⟨(6615978846359 : Int), 99999999999⟩ ⟨(54894143402981 : Int), 999999999999⟩ ⟨(37884258733499 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI378.leaf_pos x hmem

/-- Leaf `379` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI379.ctxC.D := hx
  have hsrc : (pnodes ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩).map PNode6.src = C549NLI379.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI379.c549Cert C549NLI379.ctxC
      C549NLI379.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI379.c549Cert C549NLI379.ctxC
      C549NLI379.sStepC C549NLI379.preC C549NLI379.hstepC
      C549NLI379.c549Check
      (hpre610_of_preC C549NLI379.piLit C549NLI379.preC fun _ => rfl)
      C549NLI379.piSJet rfl (fun _ _ => rfl) ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI379.leaf_pos x hmem

/-- Leaf `380` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI380.ctxC.D := hx
  have hsrc : (pnodes ⟨(69414896714837 : Int), 999999999999⟩ ⟨(34707448357419 : Int), 499999999999⟩ ⟨(11319359639691 : Int), 199999999999⟩ ⟨(20052521982201 : Int), 249999999999⟩).map PNode6.src = C549NLI380.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI380.c549Cert C549NLI380.ctxC
      C549NLI380.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI380.c549Cert C549NLI380.ctxC
      C549NLI380.sStepC C549NLI380.preC C549NLI380.hstepC
      C549NLI380.c549Check
      (hpre610_of_preC C549NLI380.piLit C549NLI380.preC fun _ => rfl)
      C549NLI380.piSJet rfl (fun _ _ => rfl) ⟨(69414896714837 : Int), 999999999999⟩ ⟨(34707448357419 : Int), 499999999999⟩ ⟨(11319359639691 : Int), 199999999999⟩ ⟨(20052521982201 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI380.leaf_pos x hmem

/-- Leaf `381` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI381.ctxC.D := hx
  have hsrc : (pnodes ⟨(69414896714837 : Int), 999999999999⟩ ⟨(34707448357419 : Int), 499999999999⟩ ⟨(14153573469083 : Int), 249999999999⟩ ⟨(40098869998877 : Int), 499999999999⟩).map PNode6.src = C549NLI381.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI381.c549Cert C549NLI381.ctxC
      C549NLI381.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI381.c549Cert C549NLI381.ctxC
      C549NLI381.sStepC C549NLI381.preC C549NLI381.hstepC
      C549NLI381.c549Check
      (hpre610_of_preC C549NLI381.piLit C549NLI381.preC fun _ => rfl)
      C549NLI381.piSJet rfl (fun _ _ => rfl) ⟨(69414896714837 : Int), 999999999999⟩ ⟨(34707448357419 : Int), 499999999999⟩ ⟨(14153573469083 : Int), 249999999999⟩ ⟨(40098869998877 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI381.leaf_pos x hmem

/-- Leaf `382` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI382.ctxC.D := hx
  have hsrc : (pnodes ⟨(36234607083271 : Int), 499999999999⟩ ⟨(72469214166543 : Int), 999999999999⟩ ⟨(14888063077251 : Int), 249999999999⟩ ⟨(83409251577731 : Int), 999999999999⟩).map PNode6.src = C549NLI382.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI382.c549Cert C549NLI382.ctxC
      C549NLI382.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI382.c549Cert C549NLI382.ctxC
      C549NLI382.sStepC C549NLI382.preC C549NLI382.hstepC
      C549NLI382.c549Check
      (hpre610_of_preC C549NLI382.piLit C549NLI382.preC fun _ => rfl)
      C549NLI382.piSJet rfl (fun _ _ => rfl) ⟨(36234607083271 : Int), 499999999999⟩ ⟨(72469214166543 : Int), 999999999999⟩ ⟨(14888063077251 : Int), 249999999999⟩ ⟨(83409251577731 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI382.leaf_pos x hmem

/-- Leaf `383` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI383.ctxC.D := hx
  have hsrc : (pnodes ⟨(29462270329269 : Int), 499999999999⟩ ⟨(58924540658539 : Int), 999999999999⟩ ⟨(924865520751 : Int), 19999999999⟩ ⟨(13864721280941 : Int), 199999999999⟩).map PNode6.src = C549NLI383.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI383.c549Cert C549NLI383.ctxC
      C549NLI383.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI383.c549Cert C549NLI383.ctxC
      C549NLI383.sStepC C549NLI383.preC C549NLI383.hstepC
      C549NLI383.c549Check
      (hpre610_of_preC C549NLI383.piLit C549NLI383.preC fun _ => rfl)
      C549NLI383.piSJet rfl (fun _ _ => rfl) ⟨(29462270329269 : Int), 499999999999⟩ ⟨(58924540658539 : Int), 999999999999⟩ ⟨(924865520751 : Int), 19999999999⟩ ⟨(13864721280941 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI383.leaf_pos x hmem

/-- Leaf `384` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI384.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(9650421304287 : Int), 199999999999⟩ ⟨(67930231730433 : Int), 999999999999⟩).map PNode6.src = C549NLI384.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI384.c549Cert C549NLI384.ctxC
      C549NLI384.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI384.c549Cert C549NLI384.ctxC
      C549NLI384.sStepC C549NLI384.preC C549NLI384.hstepC
      C549NLI384.c549Check
      (hpre610_of_preC C549NLI384.piLit C549NLI384.preC fun _ => rfl)
      C549NLI384.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(9650421304287 : Int), 199999999999⟩ ⟨(67930231730433 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI384.leaf_pos x hmem

/-- Leaf `385` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI385.ctxC.D := hx
  have hsrc : (pnodes ⟨(60896493219371 : Int), 999999999999⟩ ⟨(15224123304843 : Int), 249999999999⟩ ⟨(50128471820627 : Int), 999999999999⟩ ⟨(70027866494437 : Int), 999999999999⟩).map PNode6.src = C549NLI385.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI385.c549Cert C549NLI385.ctxC
      C549NLI385.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI385.c549Cert C549NLI385.ctxC
      C549NLI385.sStepC C549NLI385.preC C549NLI385.hstepC
      C549NLI385.c549Check
      (hpre610_of_preC C549NLI385.piLit C549NLI385.preC fun _ => rfl)
      C549NLI385.piSJet rfl (fun _ _ => rfl) ⟨(60896493219371 : Int), 999999999999⟩ ⟨(15224123304843 : Int), 249999999999⟩ ⟨(50128471820627 : Int), 999999999999⟩ ⟨(70027866494437 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI385.leaf_pos x hmem

/-- Leaf `386` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI386.ctxC.D := hx
  have hsrc : (pnodes ⟨(61215092791489 : Int), 999999999999⟩ ⟨(6121509279149 : Int), 99999999999⟩ ⟨(48490375797433 : Int), 999999999999⟩ ⟨(35858257856333 : Int), 499999999999⟩).map PNode6.src = C549NLI386.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI386.c549Cert C549NLI386.ctxC
      C549NLI386.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI386.c549Cert C549NLI386.ctxC
      C549NLI386.sStepC C549NLI386.preC C549NLI386.hstepC
      C549NLI386.c549Check
      (hpre610_of_preC C549NLI386.piLit C549NLI386.preC fun _ => rfl)
      C549NLI386.piSJet rfl (fun _ _ => rfl) ⟨(61215092791489 : Int), 999999999999⟩ ⟨(6121509279149 : Int), 99999999999⟩ ⟨(48490375797433 : Int), 999999999999⟩ ⟨(35858257856333 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI386.leaf_pos x hmem

/-- Leaf `387` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI387.ctxC.D := hx
  have hsrc : (pnodes ⟨(12485033686819 : Int), 199999999999⟩ ⟨(3901573027131 : Int), 62499999999⟩ ⟨(6182910654903 : Int), 124999999999⟩ ⟨(73124460486171 : Int), 999999999999⟩).map PNode6.src = C549NLI387.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI387.c549Cert C549NLI387.ctxC
      C549NLI387.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI387.c549Cert C549NLI387.ctxC
      C549NLI387.sStepC C549NLI387.preC C549NLI387.hstepC
      C549NLI387.c549Check
      (hpre610_of_preC C549NLI387.piLit C549NLI387.preC fun _ => rfl)
      C549NLI387.piSJet rfl (fun _ _ => rfl) ⟨(12485033686819 : Int), 199999999999⟩ ⟨(3901573027131 : Int), 62499999999⟩ ⟨(6182910654903 : Int), 124999999999⟩ ⟨(73124460486171 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI387.leaf_pos x hmem

/-- Leaf `388` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI388.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(9650421304287 : Int), 199999999999⟩ ⟨(67930231730433 : Int), 999999999999⟩).map PNode6.src = C549NLI388.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI388.c549Cert C549NLI388.ctxC
      C549NLI388.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI388.c549Cert C549NLI388.ctxC
      C549NLI388.sStepC C549NLI388.preC C549NLI388.hstepC
      C549NLI388.c549Check
      (hpre610_of_preC C549NLI388.piLit C549NLI388.preC fun _ => rfl)
      C549NLI388.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(9650421304287 : Int), 199999999999⟩ ⟨(67930231730433 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI388.leaf_pos x hmem

/-- Leaf `389` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI389.ctxC.D := hx
  have hsrc : (pnodes ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩).map PNode6.src = C549NLI389.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI389.c549Cert C549NLI389.ctxC
      C549NLI389.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI389.c549Cert C549NLI389.ctxC
      C549NLI389.sStepC C549NLI389.preC C549NLI389.hstepC
      C549NLI389.c549Check
      (hpre610_of_preC C549NLI389.piLit C549NLI389.preC fun _ => rfl)
      C549NLI389.piSJet rfl (fun _ _ => rfl) ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI389.leaf_pos x hmem

/-- Leaf `390` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI390.ctxC.D := hx
  have hsrc : (pnodes ⟨(60054404042097 : Int), 999999999999⟩ ⟨(30027202021049 : Int), 499999999999⟩ ⟨(49248627557183 : Int), 999999999999⟩ ⟨(69192742202033 : Int), 999999999999⟩).map PNode6.src = C549NLI390.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI390.c549Cert C549NLI390.ctxC
      C549NLI390.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI390.c549Cert C549NLI390.ctxC
      C549NLI390.sStepC C549NLI390.preC C549NLI390.hstepC
      C549NLI390.c549Check
      (hpre610_of_preC C549NLI390.piLit C549NLI390.preC fun _ => rfl)
      C549NLI390.piSJet rfl (fun _ _ => rfl) ⟨(60054404042097 : Int), 999999999999⟩ ⟨(30027202021049 : Int), 499999999999⟩ ⟨(49248627557183 : Int), 999999999999⟩ ⟨(69192742202033 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI390.leaf_pos x hmem

/-- Leaf `391` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI391.ctxC.D := hx
  have hsrc : (pnodes ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩).map PNode6.src = C549NLI391.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI391.c549Cert C549NLI391.ctxC
      C549NLI391.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI391.c549Cert C549NLI391.ctxC
      C549NLI391.sStepC C549NLI391.preC C549NLI391.hstepC
      C549NLI391.c549Check
      (hpre610_of_preC C549NLI391.piLit C549NLI391.preC fun _ => rfl)
      C549NLI391.piSJet rfl (fun _ _ => rfl) ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI391.leaf_pos x hmem

/-- Leaf `392` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI392.ctxC.D := hx
  have hsrc : (pnodes ⟨(31137085022599 : Int), 499999999999⟩ ⟨(62274170045199 : Int), 999999999999⟩ ⟨(49391348421623 : Int), 999999999999⟩ ⟨(18228821977041 : Int), 249999999999⟩).map PNode6.src = C549NLI392.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI392.c549Cert C549NLI392.ctxC
      C549NLI392.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI392.c549Cert C549NLI392.ctxC
      C549NLI392.sStepC C549NLI392.preC C549NLI392.hstepC
      C549NLI392.c549Check
      (hpre610_of_preC C549NLI392.piLit C549NLI392.preC fun _ => rfl)
      C549NLI392.piSJet rfl (fun _ _ => rfl) ⟨(31137085022599 : Int), 499999999999⟩ ⟨(62274170045199 : Int), 999999999999⟩ ⟨(49391348421623 : Int), 999999999999⟩ ⟨(18228821977041 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI392.leaf_pos x hmem

/-- Leaf `393` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI393.ctxC.D := hx
  have hsrc : (pnodes ⟨(15919507413517 : Int), 249999999999⟩ ⟨(63678029654069 : Int), 999999999999⟩ ⟨(50571493598009 : Int), 999999999999⟩ ⟨(74513803798461 : Int), 999999999999⟩).map PNode6.src = C549NLI393.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI393.c549Cert C549NLI393.ctxC
      C549NLI393.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI393.c549Cert C549NLI393.ctxC
      C549NLI393.sStepC C549NLI393.preC C549NLI393.hstepC
      C549NLI393.c549Check
      (hpre610_of_preC C549NLI393.piLit C549NLI393.preC fun _ => rfl)
      C549NLI393.piSJet rfl (fun _ _ => rfl) ⟨(15919507413517 : Int), 249999999999⟩ ⟨(63678029654069 : Int), 999999999999⟩ ⟨(50571493598009 : Int), 999999999999⟩ ⟨(74513803798461 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI393.leaf_pos x hmem

/-- Leaf `394` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI394.ctxC.D := hx
  have hsrc : (pnodes ⟨(3039885633 : Int), 49999999⟩ ⟨(60797712660001 : Int), 999999999999⟩ ⟨(47875989421519 : Int), 999999999999⟩ ⟨(71418578579293 : Int), 999999999999⟩).map PNode6.src = C549NLI394.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI394.c549Cert C549NLI394.ctxC
      C549NLI394.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI394.c549Cert C549NLI394.ctxC
      C549NLI394.sStepC C549NLI394.preC C549NLI394.hstepC
      C549NLI394.c549Check
      (hpre610_of_preC C549NLI394.piLit C549NLI394.preC fun _ => rfl)
      C549NLI394.piSJet rfl (fun _ _ => rfl) ⟨(3039885633 : Int), 49999999⟩ ⟨(60797712660001 : Int), 999999999999⟩ ⟨(47875989421519 : Int), 999999999999⟩ ⟨(71418578579293 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI394.leaf_pos x hmem

/-- Leaf `395` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI395.ctxC.D := hx
  have hsrc : (pnodes ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩).map PNode6.src = C549NLI395.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI395.c549Cert C549NLI395.ctxC
      C549NLI395.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI395.c549Cert C549NLI395.ctxC
      C549NLI395.sStepC C549NLI395.preC C549NLI395.hstepC
      C549NLI395.c549Check
      (hpre610_of_preC C549NLI395.piLit C549NLI395.preC fun _ => rfl)
      C549NLI395.piSJet rfl (fun _ _ => rfl) ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI395.leaf_pos x hmem

/-- Leaf `396` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI396.ctxC.D := hx
  have hsrc : (pnodes ⟨(62784473683867 : Int), 999999999999⟩ ⟨(15696118420967 : Int), 249999999999⟩ ⟨(25952916332297 : Int), 499999999999⟩ ⟨(72038634127221 : Int), 999999999999⟩).map PNode6.src = C549NLI396.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI396.c549Cert C549NLI396.ctxC
      C549NLI396.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI396.c549Cert C549NLI396.ctxC
      C549NLI396.sStepC C549NLI396.preC C549NLI396.hstepC
      C549NLI396.c549Check
      (hpre610_of_preC C549NLI396.piLit C549NLI396.preC fun _ => rfl)
      C549NLI396.piSJet rfl (fun _ _ => rfl) ⟨(62784473683867 : Int), 999999999999⟩ ⟨(15696118420967 : Int), 249999999999⟩ ⟨(25952916332297 : Int), 499999999999⟩ ⟨(72038634127221 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI396.leaf_pos x hmem

/-- Leaf `397` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI397.ctxC.D := hx
  have hsrc : (pnodes ⟨(63221917233901 : Int), 999999999999⟩ ⟨(31610958616951 : Int), 499999999999⟩ ⟨(50267737387731 : Int), 999999999999⟩ ⟨(4621272237309 : Int), 62499999999⟩).map PNode6.src = C549NLI397.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI397.c549Cert C549NLI397.ctxC
      C549NLI397.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI397.c549Cert C549NLI397.ctxC
      C549NLI397.sStepC C549NLI397.preC C549NLI397.hstepC
      C549NLI397.c549Check
      (hpre610_of_preC C549NLI397.piLit C549NLI397.preC fun _ => rfl)
      C549NLI397.piSJet rfl (fun _ _ => rfl) ⟨(63221917233901 : Int), 999999999999⟩ ⟨(31610958616951 : Int), 499999999999⟩ ⟨(50267737387731 : Int), 999999999999⟩ ⟨(4621272237309 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI397.leaf_pos x hmem

/-- Leaf `398` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI398.ctxC.D := hx
  have hsrc : (pnodes ⟨(64326615821003 : Int), 999999999999⟩ ⟨(16081653955251 : Int), 249999999999⟩ ⟨(3194336209947 : Int), 62499999999⟩ ⟨(18814320256603 : Int), 249999999999⟩).map PNode6.src = C549NLI398.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI398.c549Cert C549NLI398.ctxC
      C549NLI398.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI398.c549Cert C549NLI398.ctxC
      C549NLI398.sStepC C549NLI398.preC C549NLI398.hstepC
      C549NLI398.c549Check
      (hpre610_of_preC C549NLI398.piLit C549NLI398.preC fun _ => rfl)
      C549NLI398.piSJet rfl (fun _ _ => rfl) ⟨(64326615821003 : Int), 999999999999⟩ ⟨(16081653955251 : Int), 249999999999⟩ ⟨(3194336209947 : Int), 62499999999⟩ ⟨(18814320256603 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI398.leaf_pos x hmem

/-- Leaf `399` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI399.ctxC.D := hx
  have hsrc : (pnodes ⟨(60896493219371 : Int), 999999999999⟩ ⟨(15224123304843 : Int), 249999999999⟩ ⟨(50128471820627 : Int), 999999999999⟩ ⟨(70027866494437 : Int), 999999999999⟩).map PNode6.src = C549NLI399.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI399.c549Cert C549NLI399.ctxC
      C549NLI399.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI399.c549Cert C549NLI399.ctxC
      C549NLI399.sStepC C549NLI399.preC C549NLI399.hstepC
      C549NLI399.c549Check
      (hpre610_of_preC C549NLI399.piLit C549NLI399.preC fun _ => rfl)
      C549NLI399.piSJet rfl (fun _ _ => rfl) ⟨(60896493219371 : Int), 999999999999⟩ ⟨(15224123304843 : Int), 249999999999⟩ ⟨(50128471820627 : Int), 999999999999⟩ ⟨(70027866494437 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI399.leaf_pos x hmem

/-- Leaf `400` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI400.ctxC.D := hx
  have hsrc : (pnodes ⟨(62784473683867 : Int), 999999999999⟩ ⟨(15696118420967 : Int), 249999999999⟩ ⟨(25952916332297 : Int), 499999999999⟩ ⟨(72038634127221 : Int), 999999999999⟩).map PNode6.src = C549NLI400.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI400.c549Cert C549NLI400.ctxC
      C549NLI400.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI400.c549Cert C549NLI400.ctxC
      C549NLI400.sStepC C549NLI400.preC C549NLI400.hstepC
      C549NLI400.c549Check
      (hpre610_of_preC C549NLI400.piLit C549NLI400.preC fun _ => rfl)
      C549NLI400.piSJet rfl (fun _ _ => rfl) ⟨(62784473683867 : Int), 999999999999⟩ ⟨(15696118420967 : Int), 249999999999⟩ ⟨(25952916332297 : Int), 499999999999⟩ ⟨(72038634127221 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI400.leaf_pos x hmem

/-- Leaf `401` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI401.ctxC.D := hx
  have hsrc : (pnodes ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩).map PNode6.src = C549NLI401.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI401.c549Cert C549NLI401.ctxC
      C549NLI401.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI401.c549Cert C549NLI401.ctxC
      C549NLI401.sStepC C549NLI401.preC C549NLI401.hstepC
      C549NLI401.c549Check
      (hpre610_of_preC C549NLI401.piLit C549NLI401.preC fun _ => rfl)
      C549NLI401.piSJet rfl (fun _ _ => rfl) ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI401.leaf_pos x hmem

/-- Leaf `402` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI402.ctxC.D := hx
  have hsrc : (pnodes ⟨(64077905017023 : Int), 999999999999⟩ ⟨(1001217265891 : Int), 15624999999⟩ ⟨(53070539997237 : Int), 999999999999⟩ ⟨(14690777524887 : Int), 199999999999⟩).map PNode6.src = C549NLI402.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI402.c549Cert C549NLI402.ctxC
      C549NLI402.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI402.c549Cert C549NLI402.ctxC
      C549NLI402.sStepC C549NLI402.preC C549NLI402.hstepC
      C549NLI402.c549Check
      (hpre610_of_preC C549NLI402.piLit C549NLI402.preC fun _ => rfl)
      C549NLI402.piSJet rfl (fun _ _ => rfl) ⟨(64077905017023 : Int), 999999999999⟩ ⟨(1001217265891 : Int), 15624999999⟩ ⟨(53070539997237 : Int), 999999999999⟩ ⟨(14690777524887 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI402.leaf_pos x hmem

/-- Leaf `403` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI403.ctxC.D := hx
  have hsrc : (pnodes ⟨(64486317766253 : Int), 999999999999⟩ ⟨(32243158883127 : Int), 499999999999⟩ ⟨(51390183167027 : Int), 999999999999⟩ ⟨(75339361771653 : Int), 999999999999⟩).map PNode6.src = C549NLI403.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI403.c549Cert C549NLI403.ctxC
      C549NLI403.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI403.c549Cert C549NLI403.ctxC
      C549NLI403.sStepC C549NLI403.preC C549NLI403.hstepC
      C549NLI403.c549Check
      (hpre610_of_preC C549NLI403.piLit C549NLI403.preC fun _ => rfl)
      C549NLI403.piSJet rfl (fun _ _ => rfl) ⟨(64486317766253 : Int), 999999999999⟩ ⟨(32243158883127 : Int), 499999999999⟩ ⟨(51390183167027 : Int), 999999999999⟩ ⟨(75339361771653 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI403.leaf_pos x hmem

/-- Leaf `404` (= `leafB 119`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf119 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 119).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI404.ctxC.D := hx
  have hsrc : (pnodes ⟨(65803324796513 : Int), 999999999999⟩ ⟨(32901662398257 : Int), 499999999999⟩ ⟨(26225659919633 : Int), 499999999999⟩ ⟨(76870112239217 : Int), 999999999999⟩).map PNode6.src = C549NLI404.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI404.c549Cert C549NLI404.ctxC
      C549NLI404.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI404.c549Cert C549NLI404.ctxC
      C549NLI404.sStepC C549NLI404.preC C549NLI404.hstepC
      C549NLI404.c549Check
      (hpre610_of_preC C549NLI404.piLit C549NLI404.preC fun _ => rfl)
      C549NLI404.piSJet rfl (fun _ _ => rfl) ⟨(65803324796513 : Int), 999999999999⟩ ⟨(32901662398257 : Int), 499999999999⟩ ⟨(26225659919633 : Int), 499999999999⟩ ⟨(76870112239217 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI404.leaf_pos x hmem

/-- Leaf `405` (= `leafB 120`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf120 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 120).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI405.ctxC.D := hx
  have hsrc : (pnodes ⟨(65178324340863 : Int), 999999999999⟩ ⟨(509205658913 : Int), 7812499999⟩ ⟨(52010355805019 : Int), 999999999999⟩ ⟨(38050462601659 : Int), 499999999999⟩).map PNode6.src = C549NLI405.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI405.c549Cert C549NLI405.ctxC
      C549NLI405.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI405.c549Cert C549NLI405.ctxC
      C549NLI405.sStepC C549NLI405.preC C549NLI405.hstepC
      C549NLI405.c549Check
      (hpre610_of_preC C549NLI405.piLit C549NLI405.preC fun _ => rfl)
      C549NLI405.piSJet rfl (fun _ _ => rfl) ⟨(65178324340863 : Int), 999999999999⟩ ⟨(509205658913 : Int), 7812499999⟩ ⟨(52010355805019 : Int), 999999999999⟩ ⟨(38050462601659 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI405.leaf_pos x hmem

/-- Leaf `406` (= `leafB 121`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf121 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 121).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI406.ctxC.D := hx
  have hsrc : (pnodes ⟨(33212800152159 : Int), 499999999999⟩ ⟨(66425600304319 : Int), 999999999999⟩ ⟨(206979015619 : Int), 3906249999⟩ ⟨(2424069168349 : Int), 31249999999⟩).map PNode6.src = C549NLI406.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI406.c549Cert C549NLI406.ctxC
      C549NLI406.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI406.c549Cert C549NLI406.ctxC
      C549NLI406.sStepC C549NLI406.preC C549NLI406.hstepC
      C549NLI406.c549Check
      (hpre610_of_preC C549NLI406.piLit C549NLI406.preC fun _ => rfl)
      C549NLI406.piSJet rfl (fun _ _ => rfl) ⟨(33212800152159 : Int), 499999999999⟩ ⟨(66425600304319 : Int), 999999999999⟩ ⟨(206979015619 : Int), 3906249999⟩ ⟨(2424069168349 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI406.leaf_pos x hmem

/-- Leaf `407` (= `leafB 122`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf122 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 122).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI407.ctxC.D := hx
  have hsrc : (pnodes ⟨(16902223189463 : Int), 249999999999⟩ ⟨(67608892757853 : Int), 999999999999⟩ ⟨(13592428418993 : Int), 249999999999⟩ ⟨(78650232006513 : Int), 999999999999⟩).map PNode6.src = C549NLI407.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI407.c549Cert C549NLI407.ctxC
      C549NLI407.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI407.c549Cert C549NLI407.ctxC
      C549NLI407.sStepC C549NLI407.preC C549NLI407.hstepC
      C549NLI407.c549Check
      (hpre610_of_preC C549NLI407.piLit C549NLI407.preC fun _ => rfl)
      C549NLI407.piSJet rfl (fun _ _ => rfl) ⟨(16902223189463 : Int), 249999999999⟩ ⟨(67608892757853 : Int), 999999999999⟩ ⟨(13592428418993 : Int), 249999999999⟩ ⟨(78650232006513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI407.leaf_pos x hmem

/-- Leaf `408` (= `leafB 123`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf123 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 123).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI408.ctxC.D := hx
  have hsrc : (pnodes ⟨(34518244852397 : Int), 499999999999⟩ ⟨(13807297940959 : Int), 199999999999⟩ ⟨(3473564902817 : Int), 62499999999⟩ ⟨(40134980438501 : Int), 499999999999⟩).map PNode6.src = C549NLI408.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI408.c549Cert C549NLI408.ctxC
      C549NLI408.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI408.c549Cert C549NLI408.ctxC
      C549NLI408.sStepC C549NLI408.preC C549NLI408.hstepC
      C549NLI408.c549Check
      (hpre610_of_preC C549NLI408.piLit C549NLI408.preC fun _ => rfl)
      C549NLI408.piSJet rfl (fun _ _ => rfl) ⟨(34518244852397 : Int), 499999999999⟩ ⟨(13807297940959 : Int), 199999999999⟩ ⟨(3473564902817 : Int), 62499999999⟩ ⟨(40134980438501 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI408.leaf_pos x hmem

/-- Leaf `409` (= `leafB 124`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf124 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 124).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI409.ctxC.D := hx
  have hsrc : (pnodes ⟨(66249328276877 : Int), 999999999999⟩ ⟨(33124664138439 : Int), 499999999999⟩ ⟨(52911595715037 : Int), 999999999999⟩ ⟨(7731953202887 : Int), 99999999999⟩).map PNode6.src = C549NLI409.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI409.c549Cert C549NLI409.ctxC
      C549NLI409.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI409.c549Cert C549NLI409.ctxC
      C549NLI409.sStepC C549NLI409.preC C549NLI409.hstepC
      C549NLI409.c549Check
      (hpre610_of_preC C549NLI409.piLit C549NLI409.preC fun _ => rfl)
      C549NLI409.piSJet rfl (fun _ _ => rfl) ⟨(66249328276877 : Int), 999999999999⟩ ⟨(33124664138439 : Int), 499999999999⟩ ⟨(52911595715037 : Int), 999999999999⟩ ⟨(7731953202887 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI409.leaf_pos x hmem

/-- Leaf `410` (= `leafB 125`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf125 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 125).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI410.ctxC.D := hx
  have hsrc : (pnodes ⟨(67676337211441 : Int), 999999999999⟩ ⟨(33838168605721 : Int), 499999999999⟩ ⟨(54078235724117 : Int), 999999999999⟩ ⟨(15793312075281 : Int), 199999999999⟩).map PNode6.src = C549NLI410.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI410.c549Cert C549NLI410.ctxC
      C549NLI410.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI410.c549Cert C549NLI410.ctxC
      C549NLI410.sStepC C549NLI410.preC C549NLI410.hstepC
      C549NLI410.c549Check
      (hpre610_of_preC C549NLI410.piLit C549NLI410.preC fun _ => rfl)
      C549NLI410.piSJet rfl (fun _ _ => rfl) ⟨(67676337211441 : Int), 999999999999⟩ ⟨(33838168605721 : Int), 499999999999⟩ ⟨(54078235724117 : Int), 999999999999⟩ ⟨(15793312075281 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI410.leaf_pos x hmem

/-- Leaf `411` (= `leafB 126`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf126 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 126).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI411.ctxC.D := hx
  have hsrc : (pnodes ⟨(34447828094477 : Int), 499999999999⟩ ⟨(13779131237791 : Int), 199999999999⟩ ⟨(55480142521487 : Int), 999999999999⟩ ⟨(16018959603181 : Int), 199999999999⟩).map PNode6.src = C549NLI411.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI411.c549Cert C549NLI411.ctxC
      C549NLI411.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI411.c549Cert C549NLI411.ctxC
      C549NLI411.sStepC C549NLI411.preC C549NLI411.hstepC
      C549NLI411.c549Check
      (hpre610_of_preC C549NLI411.piLit C549NLI411.preC fun _ => rfl)
      C549NLI411.piSJet rfl (fun _ _ => rfl) ⟨(34447828094477 : Int), 499999999999⟩ ⟨(13779131237791 : Int), 199999999999⟩ ⟨(55480142521487 : Int), 999999999999⟩ ⟨(16018959603181 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI411.leaf_pos x hmem

/-- Leaf `412` (= `leafB 127`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf127 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 127).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI412.ctxC.D := hx
  have hsrc : (pnodes ⟨(17622167648017 : Int), 249999999999⟩ ⟨(70488670592069 : Int), 999999999999⟩ ⟨(56870640992649 : Int), 999999999999⟩ ⟨(10234008529133 : Int), 124999999999⟩).map PNode6.src = C549NLI412.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI412.c549Cert C549NLI412.ctxC
      C549NLI412.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI412.c549Cert C549NLI412.ctxC
      C549NLI412.sStepC C549NLI412.preC C549NLI412.hstepC
      C549NLI412.c549Check
      (hpre610_of_preC C549NLI412.piLit C549NLI412.preC fun _ => rfl)
      C549NLI412.piSJet rfl (fun _ _ => rfl) ⟨(17622167648017 : Int), 249999999999⟩ ⟨(70488670592069 : Int), 999999999999⟩ ⟨(56870640992649 : Int), 999999999999⟩ ⟨(10234008529133 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI412.leaf_pos x hmem

/-- Leaf `413` (= `leafB 128`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf128 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 128).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI413.ctxC.D := hx
  have hsrc : (pnodes ⟨(67365076680967 : Int), 999999999999⟩ ⟨(8420634585121 : Int), 124999999999⟩ ⟨(53992695394479 : Int), 999999999999⟩ ⟨(15698275009063 : Int), 199999999999⟩).map PNode6.src = C549NLI413.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI413.c549Cert C549NLI413.ctxC
      C549NLI413.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI413.c549Cert C549NLI413.ctxC
      C549NLI413.sStepC C549NLI413.preC C549NLI413.hstepC
      C549NLI413.c549Check
      (hpre610_of_preC C549NLI413.piLit C549NLI413.preC fun _ => rfl)
      C549NLI413.piSJet rfl (fun _ _ => rfl) ⟨(67365076680967 : Int), 999999999999⟩ ⟨(8420634585121 : Int), 124999999999⟩ ⟨(53992695394479 : Int), 999999999999⟩ ⟨(15698275009063 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI413.leaf_pos x hmem

/-- Leaf `414` (= `leafB 129`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf129 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 129).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI414.ctxC.D := hx
  have hsrc : (pnodes ⟨(68500339007509 : Int), 999999999999⟩ ⟨(6850033900751 : Int), 99999999999⟩ ⟨(27414911174063 : Int), 499999999999⟩ ⟨(19966039087599 : Int), 249999999999⟩).map PNode6.src = C549NLI414.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI414.c549Cert C549NLI414.ctxC
      C549NLI414.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI414.c549Cert C549NLI414.ctxC
      C549NLI414.sStepC C549NLI414.preC C549NLI414.hstepC
      C549NLI414.c549Check
      (hpre610_of_preC C549NLI414.piLit C549NLI414.preC fun _ => rfl)
      C549NLI414.piSJet rfl (fun _ _ => rfl) ⟨(68500339007509 : Int), 999999999999⟩ ⟨(6850033900751 : Int), 99999999999⟩ ⟨(27414911174063 : Int), 499999999999⟩ ⟨(19966039087599 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI414.leaf_pos x hmem

/-- Leaf `415` (= `leafB 130`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf130 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 130).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI415.ctxC.D := hx
  have hsrc : (pnodes ⟨(17488765672573 : Int), 249999999999⟩ ⟨(69955062690293 : Int), 999999999999⟩ ⟨(56534920037971 : Int), 999999999999⟩ ⟨(81186356047711 : Int), 999999999999⟩).map PNode6.src = C549NLI415.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI415.c549Cert C549NLI415.ctxC
      C549NLI415.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI415.c549Cert C549NLI415.ctxC
      C549NLI415.sStepC C549NLI415.preC C549NLI415.hstepC
      C549NLI415.c549Check
      (hpre610_of_preC C549NLI415.piLit C549NLI415.preC fun _ => rfl)
      C549NLI415.piSJet rfl (fun _ _ => rfl) ⟨(17488765672573 : Int), 249999999999⟩ ⟨(69955062690293 : Int), 999999999999⟩ ⟨(56534920037971 : Int), 999999999999⟩ ⟨(81186356047711 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI415.leaf_pos x hmem

/-- Leaf `416` (= `leafB 131`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf131 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 131).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI416.ctxC.D := hx
  have hsrc : (pnodes ⟨(4455878846931 : Int), 62499999999⟩ ⟨(71294061550897 : Int), 999999999999⟩ ⟨(28789791432001 : Int), 499999999999⟩ ⟨(82766406603487 : Int), 999999999999⟩).map PNode6.src = C549NLI416.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI416.c549Cert C549NLI416.ctxC
      C549NLI416.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI416.c549Cert C549NLI416.ctxC
      C549NLI416.sStepC C549NLI416.preC C549NLI416.hstepC
      C549NLI416.c549Check
      (hpre610_of_preC C549NLI416.piLit C549NLI416.preC fun _ => rfl)
      C549NLI416.piSJet rfl (fun _ _ => rfl) ⟨(4455878846931 : Int), 62499999999⟩ ⟨(71294061550897 : Int), 999999999999⟩ ⟨(28789791432001 : Int), 499999999999⟩ ⟨(82766406603487 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI416.leaf_pos x hmem

/-- Leaf `417` (= `leafB 132`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf132 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 132).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI417.ctxC.D := hx
  have hsrc : (pnodes ⟨(68685253348841 : Int), 999999999999⟩ ⟨(34342626674421 : Int), 499999999999⟩ ⟨(27582843097317 : Int), 499999999999⟩ ⟨(39975227084609 : Int), 499999999999⟩).map PNode6.src = C549NLI417.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI417.c549Cert C549NLI417.ctxC
      C549NLI417.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI417.c549Cert C549NLI417.ctxC
      C549NLI417.sStepC C549NLI417.preC C549NLI417.hstepC
      C549NLI417.c549Check
      (hpre610_of_preC C549NLI417.piLit C549NLI417.preC fun _ => rfl)
      C549NLI417.piSJet rfl (fun _ _ => rfl) ⟨(68685253348841 : Int), 999999999999⟩ ⟨(34342626674421 : Int), 499999999999⟩ ⟨(27582843097317 : Int), 499999999999⟩ ⟨(39975227084609 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI417.leaf_pos x hmem

/-- Leaf `418` (= `leafB 133`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf133 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 133).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI418.ctxC.D := hx
  have hsrc : (pnodes ⟨(8752530914699 : Int), 124999999999⟩ ⟨(70020247317593 : Int), 999999999999⟩ ⟨(11241384232621 : Int), 199999999999⟩ ⟨(81525775569437 : Int), 999999999999⟩).map PNode6.src = C549NLI418.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI418.c549Cert C549NLI418.ctxC
      C549NLI418.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI418.c549Cert C549NLI418.ctxC
      C549NLI418.sStepC C549NLI418.preC C549NLI418.hstepC
      C549NLI418.c549Check
      (hpre610_of_preC C549NLI418.piLit C549NLI418.preC fun _ => rfl)
      C549NLI418.piSJet rfl (fun _ _ => rfl) ⟨(8752530914699 : Int), 124999999999⟩ ⟨(70020247317593 : Int), 999999999999⟩ ⟨(11241384232621 : Int), 199999999999⟩ ⟨(81525775569437 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI418.leaf_pos x hmem

/-- Leaf `419` (= `leafB 134`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf134 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 134).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI419.ctxC.D := hx
  have hsrc : (pnodes ⟨(71444029745499 : Int), 999999999999⟩ ⟨(142888059491 : Int), 1999999999⟩ ⟨(57871458868843 : Int), 999999999999⟩ ⟨(82821452661393 : Int), 999999999999⟩).map PNode6.src = C549NLI419.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI419.c549Cert C549NLI419.ctxC
      C549NLI419.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI419.c549Cert C549NLI419.ctxC
      C549NLI419.sStepC C549NLI419.preC C549NLI419.hstepC
      C549NLI419.c549Check
      (hpre610_of_preC C549NLI419.piLit C549NLI419.preC fun _ => rfl)
      C549NLI419.piSJet rfl (fun _ _ => rfl) ⟨(71444029745499 : Int), 999999999999⟩ ⟨(142888059491 : Int), 1999999999⟩ ⟨(57871458868843 : Int), 999999999999⟩ ⟨(82821452661393 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI419.leaf_pos x hmem

/-- Leaf `420` (= `leafB 135`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf135 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 135).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI420.ctxC.D := hx
  have hsrc : (pnodes ⟨(18241967276049 : Int), 249999999999⟩ ⟨(72967869104197 : Int), 999999999999⟩ ⟨(11828542454013 : Int), 199999999999⟩ ⟨(84562163102387 : Int), 999999999999⟩).map PNode6.src = C549NLI420.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI420.c549Cert C549NLI420.ctxC
      C549NLI420.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI420.c549Cert C549NLI420.ctxC
      C549NLI420.sStepC C549NLI420.preC C549NLI420.hstepC
      C549NLI420.c549Check
      (hpre610_of_preC C549NLI420.piLit C549NLI420.preC fun _ => rfl)
      C549NLI420.piSJet rfl (fun _ _ => rfl) ⟨(18241967276049 : Int), 249999999999⟩ ⟨(72967869104197 : Int), 999999999999⟩ ⟨(11828542454013 : Int), 199999999999⟩ ⟨(84562163102387 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI420.leaf_pos x hmem

/-- Leaf `421` (= `leafB 136`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf136 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 136).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI421.ctxC.D := hx
  have hsrc : (pnodes ⟨(15219168253067 : Int), 249999999999⟩ ⟨(60876673012269 : Int), 999999999999⟩ ⟨(313046632753 : Int), 6249999999⟩ ⟨(70022745308713 : Int), 999999999999⟩).map PNode6.src = C549NLI421.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI421.c549Cert C549NLI421.ctxC
      C549NLI421.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI421.c549Cert C549NLI421.ctxC
      C549NLI421.sStepC C549NLI421.preC C549NLI421.hstepC
      C549NLI421.c549Check
      (hpre610_of_preC C549NLI421.piLit C549NLI421.preC fun _ => rfl)
      C549NLI421.piSJet rfl (fun _ _ => rfl) ⟨(15219168253067 : Int), 249999999999⟩ ⟨(60876673012269 : Int), 999999999999⟩ ⟨(313046632753 : Int), 6249999999⟩ ⟨(70022745308713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI421.leaf_pos x hmem

/-- Leaf `422` (= `leafB 137`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf137 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 137).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI422.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI422.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI422.c549Cert C549NLI422.ctxC
      C549NLI422.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI422.c549Cert C549NLI422.ctxC
      C549NLI422.sStepC C549NLI422.preC C549NLI422.hstepC
      C549NLI422.c549Check
      (hpre610_of_preC C549NLI422.piLit C549NLI422.preC fun _ => rfl)
      C549NLI422.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI422.leaf_pos x hmem

/-- Leaf `423` (= `leafB 138`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf138 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 138).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI423.ctxC.D := hx
  have hsrc : (pnodes ⟨(12458749140769 : Int), 199999999999⟩ ⟨(31146872851923 : Int), 499999999999⟩ ⟨(12847078709419 : Int), 249999999999⟩ ⟨(715560102701 : Int), 9999999999⟩).map PNode6.src = C549NLI423.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI423.c549Cert C549NLI423.ctxC
      C549NLI423.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI423.c549Cert C549NLI423.ctxC
      C549NLI423.sStepC C549NLI423.preC C549NLI423.hstepC
      C549NLI423.c549Check
      (hpre610_of_preC C549NLI423.piLit C549NLI423.preC fun _ => rfl)
      C549NLI423.piSJet rfl (fun _ _ => rfl) ⟨(12458749140769 : Int), 199999999999⟩ ⟨(31146872851923 : Int), 499999999999⟩ ⟨(12847078709419 : Int), 249999999999⟩ ⟨(715560102701 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI423.leaf_pos x hmem

/-- Leaf `424` (= `leafB 139`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf139 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 139).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI424.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI424.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI424.c549Cert C549NLI424.ctxC
      C549NLI424.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI424.c549Cert C549NLI424.ctxC
      C549NLI424.sStepC C549NLI424.preC C549NLI424.hstepC
      C549NLI424.c549Check
      (hpre610_of_preC C549NLI424.piLit C549NLI424.preC fun _ => rfl)
      C549NLI424.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI424.leaf_pos x hmem

/-- Leaf `425` (= `leafB 140`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf140 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 140).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI425.ctxC.D := hx
  have hsrc : (pnodes ⟨(6235950017 : Int), 97656249⟩ ⟨(63856128174081 : Int), 999999999999⟩ ⟨(1288428053111 : Int), 24999999999⟩ ⟨(37078077262379 : Int), 499999999999⟩).map PNode6.src = C549NLI425.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI425.c549Cert C549NLI425.ctxC
      C549NLI425.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI425.c549Cert C549NLI425.ctxC
      C549NLI425.sStepC C549NLI425.preC C549NLI425.hstepC
      C549NLI425.c549Check
      (hpre610_of_preC C549NLI425.piLit C549NLI425.preC fun _ => rfl)
      C549NLI425.piSJet rfl (fun _ _ => rfl) ⟨(6235950017 : Int), 97656249⟩ ⟨(63856128174081 : Int), 999999999999⟩ ⟨(1288428053111 : Int), 24999999999⟩ ⟨(37078077262379 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI425.leaf_pos x hmem

/-- Leaf `426` (= `leafB 141`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf141 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 141).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI426.ctxC.D := hx
  have hsrc : (pnodes ⟨(16365195542223 : Int), 249999999999⟩ ⟨(65460782168893 : Int), 999999999999⟩ ⟨(26479875913933 : Int), 499999999999⟩ ⟨(37965420749207 : Int), 499999999999⟩).map PNode6.src = C549NLI426.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI426.c549Cert C549NLI426.ctxC
      C549NLI426.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI426.c549Cert C549NLI426.ctxC
      C549NLI426.sStepC C549NLI426.preC C549NLI426.hstepC
      C549NLI426.c549Check
      (hpre610_of_preC C549NLI426.piLit C549NLI426.preC fun _ => rfl)
      C549NLI426.piSJet rfl (fun _ _ => rfl) ⟨(16365195542223 : Int), 249999999999⟩ ⟨(65460782168893 : Int), 999999999999⟩ ⟨(26479875913933 : Int), 499999999999⟩ ⟨(37965420749207 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI426.leaf_pos x hmem

/-- Leaf `427` (= `leafB 142`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf142 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 142).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI427.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI427.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI427.c549Cert C549NLI427.ctxC
      C549NLI427.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI427.c549Cert C549NLI427.ctxC
      C549NLI427.sStepC C549NLI427.preC C549NLI427.hstepC
      C549NLI427.c549Check
      (hpre610_of_preC C549NLI427.piLit C549NLI427.preC fun _ => rfl)
      C549NLI427.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI427.leaf_pos x hmem

/-- Leaf `428` (= `leafB 143`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf143 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 143).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI428.ctxC.D := hx
  have hsrc : (pnodes ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩).map PNode6.src = C549NLI428.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI428.c549Cert C549NLI428.ctxC
      C549NLI428.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI428.c549Cert C549NLI428.ctxC
      C549NLI428.sStepC C549NLI428.preC C549NLI428.hstepC
      C549NLI428.c549Check
      (hpre610_of_preC C549NLI428.piLit C549NLI428.preC fun _ => rfl)
      C549NLI428.piSJet rfl (fun _ _ => rfl) ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI428.leaf_pos x hmem

/-- Leaf `429` (= `leafB 144`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf144 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 144).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI429.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI429.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI429.c549Cert C549NLI429.ctxC
      C549NLI429.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI429.c549Cert C549NLI429.ctxC
      C549NLI429.sStepC C549NLI429.preC C549NLI429.hstepC
      C549NLI429.c549Check
      (hpre610_of_preC C549NLI429.piLit C549NLI429.preC fun _ => rfl)
      C549NLI429.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI429.leaf_pos x hmem

/-- Leaf `430` (= `leafB 145`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf145 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 145).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI430.ctxC.D := hx
  have hsrc : (pnodes ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩).map PNode6.src = C549NLI430.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI430.c549Cert C549NLI430.ctxC
      C549NLI430.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI430.c549Cert C549NLI430.ctxC
      C549NLI430.sStepC C549NLI430.preC C549NLI430.hstepC
      C549NLI430.c549Check
      (hpre610_of_preC C549NLI430.piLit C549NLI430.preC fun _ => rfl)
      C549NLI430.piSJet rfl (fun _ _ => rfl) ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI430.leaf_pos x hmem

/-- Leaf `431` (= `leafB 146`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf146 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 146).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI431.ctxC.D := hx
  have hsrc : (pnodes ⟨(64602973906199 : Int), 999999999999⟩ ⟨(323014869531 : Int), 4999999999⟩ ⟨(13034086218723 : Int), 249999999999⟩ ⟨(75025928972167 : Int), 999999999999⟩).map PNode6.src = C549NLI431.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI431.c549Cert C549NLI431.ctxC
      C549NLI431.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI431.c549Cert C549NLI431.ctxC
      C549NLI431.sStepC C549NLI431.preC C549NLI431.hstepC
      C549NLI431.c549Check
      (hpre610_of_preC C549NLI431.piLit C549NLI431.preC fun _ => rfl)
      C549NLI431.piSJet rfl (fun _ _ => rfl) ⟨(64602973906199 : Int), 999999999999⟩ ⟨(323014869531 : Int), 4999999999⟩ ⟨(13034086218723 : Int), 249999999999⟩ ⟨(75025928972167 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI431.leaf_pos x hmem

/-- Leaf `432` (= `leafB 147`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf147 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 147).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI432.ctxC.D := hx
  have hsrc : (pnodes ⟨(66447177359139 : Int), 999999999999⟩ ⟨(3322358867957 : Int), 49999999999⟩ ⟨(26907348854097 : Int), 499999999999⟩ ⟨(77035271587563 : Int), 999999999999⟩).map PNode6.src = C549NLI432.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI432.c549Cert C549NLI432.ctxC
      C549NLI432.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI432.c549Cert C549NLI432.ctxC
      C549NLI432.sStepC C549NLI432.preC C549NLI432.hstepC
      C549NLI432.c549Check
      (hpre610_of_preC C549NLI432.piLit C549NLI432.preC fun _ => rfl)
      C549NLI432.piSJet rfl (fun _ _ => rfl) ⟨(66447177359139 : Int), 999999999999⟩ ⟨(3322358867957 : Int), 49999999999⟩ ⟨(26907348854097 : Int), 499999999999⟩ ⟨(77035271587563 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI432.leaf_pos x hmem

/-- Leaf `433` (= `leafB 148`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf148 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 148).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI433.ctxC.D := hx
  have hsrc : (pnodes ⟨(15918848526133 : Int), 249999999999⟩ ⟨(63675394104533 : Int), 999999999999⟩ ⟨(51244391492057 : Int), 999999999999⟩ ⟨(74048119282963 : Int), 999999999999⟩).map PNode6.src = C549NLI433.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI433.c549Cert C549NLI433.ctxC
      C549NLI433.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI433.c549Cert C549NLI433.ctxC
      C549NLI433.sStepC C549NLI433.preC C549NLI433.hstepC
      C549NLI433.c549Check
      (hpre610_of_preC C549NLI433.piLit C549NLI433.preC fun _ => rfl)
      C549NLI433.piSJet rfl (fun _ _ => rfl) ⟨(15918848526133 : Int), 249999999999⟩ ⟨(63675394104533 : Int), 999999999999⟩ ⟨(51244391492057 : Int), 999999999999⟩ ⟨(74048119282963 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI433.leaf_pos x hmem

/-- Leaf `434` (= `leafB 149`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf149 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 149).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI434.ctxC.D := hx
  have hsrc : (pnodes ⟨(6511594585411 : Int), 99999999999⟩ ⟨(65115945854111 : Int), 999999999999⟩ ⟨(2097298143597 : Int), 39999999999⟩ ⟨(37851719311979 : Int), 499999999999⟩).map PNode6.src = C549NLI434.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI434.c549Cert C549NLI434.ctxC
      C549NLI434.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI434.c549Cert C549NLI434.ctxC
      C549NLI434.sStepC C549NLI434.preC C549NLI434.hstepC
      C549NLI434.c549Check
      (hpre610_of_preC C549NLI434.piLit C549NLI434.preC fun _ => rfl)
      C549NLI434.piSJet rfl (fun _ _ => rfl) ⟨(6511594585411 : Int), 99999999999⟩ ⟨(65115945854111 : Int), 999999999999⟩ ⟨(2097298143597 : Int), 39999999999⟩ ⟨(37851719311979 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI434.leaf_pos x hmem

/-- Leaf `435` (= `leafB 150`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf150 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 150).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI435.ctxC.D := hx
  have hsrc : (pnodes ⟨(66378690023173 : Int), 999999999999⟩ ⟨(33189345011587 : Int), 499999999999⟩ ⟨(10778573010907 : Int), 199999999999⟩ ⟨(38431172486013 : Int), 499999999999⟩).map PNode6.src = C549NLI435.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI435.c549Cert C549NLI435.ctxC
      C549NLI435.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI435.c549Cert C549NLI435.ctxC
      C549NLI435.sStepC C549NLI435.preC C549NLI435.hstepC
      C549NLI435.c549Check
      (hpre610_of_preC C549NLI435.piLit C549NLI435.preC fun _ => rfl)
      C549NLI435.piSJet rfl (fun _ _ => rfl) ⟨(66378690023173 : Int), 999999999999⟩ ⟨(33189345011587 : Int), 499999999999⟩ ⟨(10778573010907 : Int), 199999999999⟩ ⟨(38431172486013 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI435.leaf_pos x hmem

/-- Leaf `436` (= `leafB 151`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf151 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 151).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI436.ctxC.D := hx
  have hsrc : (pnodes ⟨(67910949846919 : Int), 999999999999⟩ ⟨(1697773746173 : Int), 24999999999⟩ ⟨(55194807986919 : Int), 999999999999⟩ ⟨(78595975657211 : Int), 999999999999⟩).map PNode6.src = C549NLI436.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI436.c549Cert C549NLI436.ctxC
      C549NLI436.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI436.c549Cert C549NLI436.ctxC
      C549NLI436.sStepC C549NLI436.preC C549NLI436.hstepC
      C549NLI436.c549Check
      (hpre610_of_preC C549NLI436.piLit C549NLI436.preC fun _ => rfl)
      C549NLI436.piSJet rfl (fun _ _ => rfl) ⟨(67910949846919 : Int), 999999999999⟩ ⟨(1697773746173 : Int), 24999999999⟩ ⟨(55194807986919 : Int), 999999999999⟩ ⟨(78595975657211 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI436.leaf_pos x hmem

/-- Leaf `437` (= `leafB 152`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf152 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 152).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI437.ctxC.D := hx
  have hsrc : (pnodes ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩).map PNode6.src = C549NLI437.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI437.c549Cert C549NLI437.ctxC
      C549NLI437.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI437.c549Cert C549NLI437.ctxC
      C549NLI437.sStepC C549NLI437.preC C549NLI437.hstepC
      C549NLI437.c549Check
      (hpre610_of_preC C549NLI437.piLit C549NLI437.preC fun _ => rfl)
      C549NLI437.piSJet rfl (fun _ _ => rfl) ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI437.leaf_pos x hmem

/-- Leaf `438` (= `leafB 153`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf153 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 153).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI438.ctxC.D := hx
  have hsrc : (pnodes ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩).map PNode6.src = C549NLI438.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI438.c549Cert C549NLI438.ctxC
      C549NLI438.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI438.c549Cert C549NLI438.ctxC
      C549NLI438.sStepC C549NLI438.preC C549NLI438.hstepC
      C549NLI438.c549Check
      (hpre610_of_preC C549NLI438.piLit C549NLI438.preC fun _ => rfl)
      C549NLI438.piSJet rfl (fun _ _ => rfl) ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI438.leaf_pos x hmem

/-- Leaf `439` (= `leafB 154`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf154 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 154).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI439.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI439.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI439.c549Cert C549NLI439.ctxC
      C549NLI439.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI439.c549Cert C549NLI439.ctxC
      C549NLI439.sStepC C549NLI439.preC C549NLI439.hstepC
      C549NLI439.c549Check
      (hpre610_of_preC C549NLI439.piLit C549NLI439.preC fun _ => rfl)
      C549NLI439.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI439.leaf_pos x hmem

/-- Leaf `440` (= `leafB 155`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf155 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 155).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI440.ctxC.D := hx
  have hsrc : (pnodes ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩).map PNode6.src = C549NLI440.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI440.c549Cert C549NLI440.ctxC
      C549NLI440.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI440.c549Cert C549NLI440.ctxC
      C549NLI440.sStepC C549NLI440.preC C549NLI440.hstepC
      C549NLI440.c549Check
      (hpre610_of_preC C549NLI440.piLit C549NLI440.preC fun _ => rfl)
      C549NLI440.piSJet rfl (fun _ _ => rfl) ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI440.leaf_pos x hmem

/-- Leaf `441` (= `leafB 156`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf156 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 156).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI441.ctxC.D := hx
  have hsrc : (pnodes ⟨(13475501355789 : Int), 199999999999⟩ ⟨(33688753389473 : Int), 499999999999⟩ ⟨(54762883464291 : Int), 999999999999⟩ ⟨(38988727326531 : Int), 499999999999⟩).map PNode6.src = C549NLI441.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI441.c549Cert C549NLI441.ctxC
      C549NLI441.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI441.c549Cert C549NLI441.ctxC
      C549NLI441.sStepC C549NLI441.preC C549NLI441.hstepC
      C549NLI441.c549Check
      (hpre610_of_preC C549NLI441.piLit C549NLI441.preC fun _ => rfl)
      C549NLI441.piSJet rfl (fun _ _ => rfl) ⟨(13475501355789 : Int), 199999999999⟩ ⟨(33688753389473 : Int), 499999999999⟩ ⟨(54762883464291 : Int), 999999999999⟩ ⟨(38988727326531 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI441.leaf_pos x hmem

/-- Leaf `442` (= `leafB 157`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf157 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 157).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI442.ctxC.D := hx
  have hsrc : (pnodes ⟨(69160348741739 : Int), 999999999999⟩ ⟨(3458017437087 : Int), 49999999999⟩ ⟨(14083253201371 : Int), 249999999999⟩ ⟨(1998890214659 : Int), 24999999999⟩).map PNode6.src = C549NLI442.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI442.c549Cert C549NLI442.ctxC
      C549NLI442.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI442.c549Cert C549NLI442.ctxC
      C549NLI442.sStepC C549NLI442.preC C549NLI442.hstepC
      C549NLI442.c549Check
      (hpre610_of_preC C549NLI442.piLit C549NLI442.preC fun _ => rfl)
      C549NLI442.piSJet rfl (fun _ _ => rfl) ⟨(69160348741739 : Int), 999999999999⟩ ⟨(3458017437087 : Int), 49999999999⟩ ⟨(14083253201371 : Int), 249999999999⟩ ⟨(1998890214659 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI442.leaf_pos x hmem

/-- Leaf `443` (= `leafB 158`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf158 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 158).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI443.ctxC.D := hx
  have hsrc : (pnodes ⟨(68114466689853 : Int), 999999999999⟩ ⟨(34057233344927 : Int), 499999999999⟩ ⟨(55405881328431 : Int), 999999999999⟩ ⟨(78799425499849 : Int), 999999999999⟩).map PNode6.src = C549NLI443.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI443.c549Cert C549NLI443.ctxC
      C549NLI443.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI443.c549Cert C549NLI443.ctxC
      C549NLI443.sStepC C549NLI443.preC C549NLI443.hstepC
      C549NLI443.c549Check
      (hpre610_of_preC C549NLI443.piLit C549NLI443.preC fun _ => rfl)
      C549NLI443.piSJet rfl (fun _ _ => rfl) ⟨(68114466689853 : Int), 999999999999⟩ ⟨(34057233344927 : Int), 499999999999⟩ ⟨(55405881328431 : Int), 999999999999⟩ ⟨(78799425499849 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI443.leaf_pos x hmem

/-- Leaf `444` (= `leafB 159`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf159 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 159).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI444.ctxC.D := hx
  have hsrc : (pnodes ⟨(17459716941731 : Int), 249999999999⟩ ⟨(2793554710677 : Int), 39999999999⟩ ⟨(11385828393451 : Int), 199999999999⟩ ⟨(80709402778141 : Int), 999999999999⟩).map PNode6.src = C549NLI444.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI444.c549Cert C549NLI444.ctxC
      C549NLI444.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI444.c549Cert C549NLI444.ctxC
      C549NLI444.sStepC C549NLI444.preC C549NLI444.hstepC
      C549NLI444.c549Check
      (hpre610_of_preC C549NLI444.piLit C549NLI444.preC fun _ => rfl)
      C549NLI444.piSJet rfl (fun _ _ => rfl) ⟨(17459716941731 : Int), 249999999999⟩ ⟨(2793554710677 : Int), 39999999999⟩ ⟨(11385828393451 : Int), 199999999999⟩ ⟨(80709402778141 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI444.leaf_pos x hmem

/-- Leaf `445` (= `leafB 160`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf160 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 160).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI445.ctxC.D := hx
  have hsrc : (pnodes ⟨(14374741150463 : Int), 199999999999⟩ ⟨(17968426438079 : Int), 249999999999⟩ ⟨(56961753785033 : Int), 999999999999⟩ ⟨(1315381673133 : Int), 15624999999⟩).map PNode6.src = C549NLI445.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI445.c549Cert C549NLI445.ctxC
      C549NLI445.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI445.c549Cert C549NLI445.ctxC
      C549NLI445.sStepC C549NLI445.preC C549NLI445.hstepC
      C549NLI445.c549Check
      (hpre610_of_preC C549NLI445.piLit C549NLI445.preC fun _ => rfl)
      C549NLI445.piSJet rfl (fun _ _ => rfl) ⟨(14374741150463 : Int), 199999999999⟩ ⟨(17968426438079 : Int), 249999999999⟩ ⟨(56961753785033 : Int), 999999999999⟩ ⟨(1315381673133 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI445.leaf_pos x hmem

/-- Leaf `446` (= `leafB 161`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf161 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 161).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI446.ctxC.D := hx
  have hsrc : (pnodes ⟨(13687091164673 : Int), 199999999999⟩ ⟨(34217727911683 : Int), 499999999999⟩ ⟨(11424652724467 : Int), 199999999999⟩ ⟨(78126538260933 : Int), 999999999999⟩).map PNode6.src = C549NLI446.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI446.c549Cert C549NLI446.ctxC
      C549NLI446.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI446.c549Cert C549NLI446.ctxC
      C549NLI446.sStepC C549NLI446.preC C549NLI446.hstepC
      C549NLI446.c549Check
      (hpre610_of_preC C549NLI446.piLit C549NLI446.preC fun _ => rfl)
      C549NLI446.piSJet rfl (fun _ _ => rfl) ⟨(13687091164673 : Int), 199999999999⟩ ⟨(34217727911683 : Int), 499999999999⟩ ⟨(11424652724467 : Int), 199999999999⟩ ⟨(78126538260933 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI446.leaf_pos x hmem

/-- Leaf `447` (= `leafB 162`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf162 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 162).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI447.ctxC.D := hx
  have hsrc : (pnodes ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩).map PNode6.src = C549NLI447.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI447.c549Cert C549NLI447.ctxC
      C549NLI447.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI447.c549Cert C549NLI447.ctxC
      C549NLI447.sStepC C549NLI447.preC C549NLI447.hstepC
      C549NLI447.c549Check
      (hpre610_of_preC C549NLI447.piLit C549NLI447.preC fun _ => rfl)
      C549NLI447.piSJet rfl (fun _ _ => rfl) ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI447.leaf_pos x hmem

/-- Leaf `448` (= `leafB 163`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf163 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 163).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI448.ctxC.D := hx
  have hsrc : (pnodes ⟨(70806090251821 : Int), 999999999999⟩ ⟨(35403045125911 : Int), 499999999999⟩ ⟨(28875797330803 : Int), 499999999999⟩ ⟨(81803167099689 : Int), 999999999999⟩).map PNode6.src = C549NLI448.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI448.c549Cert C549NLI448.ctxC
      C549NLI448.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI448.c549Cert C549NLI448.ctxC
      C549NLI448.sStepC C549NLI448.preC C549NLI448.hstepC
      C549NLI448.c549Check
      (hpre610_of_preC C549NLI448.piLit C549NLI448.preC fun _ => rfl)
      C549NLI448.piSJet rfl (fun _ _ => rfl) ⟨(70806090251821 : Int), 999999999999⟩ ⟨(35403045125911 : Int), 499999999999⟩ ⟨(28875797330803 : Int), 499999999999⟩ ⟨(81803167099689 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI448.leaf_pos x hmem

/-- Leaf `449` (= `leafB 164`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf164 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 164).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI449.ctxC.D := hx
  have hsrc : (pnodes ⟨(7298789028191 : Int), 99999999999⟩ ⟨(72987890281911 : Int), 999999999999⟩ ⟨(28890740215589 : Int), 499999999999⟩ ⟨(85532244064971 : Int), 999999999999⟩).map PNode6.src = C549NLI449.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI449.c549Cert C549NLI449.ctxC
      C549NLI449.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI449.c549Cert C549NLI449.ctxC
      C549NLI449.sStepC C549NLI449.preC C549NLI449.hstepC
      C549NLI449.c549Check
      (hpre610_of_preC C549NLI449.piLit C549NLI449.preC fun _ => rfl)
      C549NLI449.piSJet rfl (fun _ _ => rfl) ⟨(7298789028191 : Int), 99999999999⟩ ⟨(72987890281911 : Int), 999999999999⟩ ⟨(28890740215589 : Int), 499999999999⟩ ⟨(85532244064971 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI449.leaf_pos x hmem

/-- Leaf `450` (= `leafB 165`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf165 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 165).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI450.ctxC.D := hx
  have hsrc : (pnodes ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(57931007049421 : Int), 999999999999⟩ ⟨(637863968339 : Int), 7812499999⟩).map PNode6.src = C549NLI450.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI450.c549Cert C549NLI450.ctxC
      C549NLI450.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI450.c549Cert C549NLI450.ctxC
      C549NLI450.sStepC C549NLI450.preC C549NLI450.hstepC
      C549NLI450.c549Check
      (hpre610_of_preC C549NLI450.piLit C549NLI450.preC fun _ => rfl)
      C549NLI450.piSJet rfl (fun _ _ => rfl) ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(57931007049421 : Int), 999999999999⟩ ⟨(637863968339 : Int), 7812499999⟩ hsrc
  rw [← hgen]
  exact C549NLI450.leaf_pos x hmem

/-- Leaf `451` (= `leafB 166`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf166 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 166).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI451.ctxC.D := hx
  have hsrc : (pnodes ⟨(72436107186467 : Int), 999999999999⟩ ⟨(18109026796617 : Int), 249999999999⟩ ⟨(59326622754453 : Int), 999999999999⟩ ⟨(16702492126877 : Int), 199999999999⟩).map PNode6.src = C549NLI451.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI451.c549Cert C549NLI451.ctxC
      C549NLI451.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI451.c549Cert C549NLI451.ctxC
      C549NLI451.sStepC C549NLI451.preC C549NLI451.hstepC
      C549NLI451.c549Check
      (hpre610_of_preC C549NLI451.piLit C549NLI451.preC fun _ => rfl)
      C549NLI451.piSJet rfl (fun _ _ => rfl) ⟨(72436107186467 : Int), 999999999999⟩ ⟨(18109026796617 : Int), 249999999999⟩ ⟨(59326622754453 : Int), 999999999999⟩ ⟨(16702492126877 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI451.leaf_pos x hmem

/-- Leaf `452` (= `leafB 167`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf167 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 167).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI452.ctxC.D := hx
  have hsrc : (pnodes ⟨(7464731733453 : Int), 99999999999⟩ ⟨(74647317334531 : Int), 999999999999⟩ ⟨(5959225490763 : Int), 99999999999⟩ ⟨(87139010354193 : Int), 999999999999⟩).map PNode6.src = C549NLI452.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI452.c549Cert C549NLI452.ctxC
      C549NLI452.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI452.c549Cert C549NLI452.ctxC
      C549NLI452.sStepC C549NLI452.preC C549NLI452.hstepC
      C549NLI452.c549Check
      (hpre610_of_preC C549NLI452.piLit C549NLI452.preC fun _ => rfl)
      C549NLI452.piSJet rfl (fun _ _ => rfl) ⟨(7464731733453 : Int), 99999999999⟩ ⟨(74647317334531 : Int), 999999999999⟩ ⟨(5959225490763 : Int), 99999999999⟩ ⟨(87139010354193 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI452.leaf_pos x hmem

/-- Leaf `453` (= `leafB 168`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf168 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 168).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI453.ctxC.D := hx
  have hsrc : (pnodes ⟨(71826197485199 : Int), 999999999999⟩ ⟨(179565493713 : Int), 2499999999⟩ ⟨(58834428726459 : Int), 999999999999⟩ ⟨(41402038859207 : Int), 499999999999⟩).map PNode6.src = C549NLI453.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI453.c549Cert C549NLI453.ctxC
      C549NLI453.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI453.c549Cert C549NLI453.ctxC
      C549NLI453.sStepC C549NLI453.preC C549NLI453.hstepC
      C549NLI453.c549Check
      (hpre610_of_preC C549NLI453.piLit C549NLI453.preC fun _ => rfl)
      C549NLI453.piSJet rfl (fun _ _ => rfl) ⟨(71826197485199 : Int), 999999999999⟩ ⟨(179565493713 : Int), 2499999999⟩ ⟨(58834428726459 : Int), 999999999999⟩ ⟨(41402038859207 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI453.leaf_pos x hmem

/-- Leaf `454` (= `leafB 169`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf169 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 169).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI454.ctxC.D := hx
  have hsrc : (pnodes ⟨(73714040433379 : Int), 999999999999⟩ ⟨(3685702021669 : Int), 49999999999⟩ ⟨(6048651519533 : Int), 99999999999⟩ ⟨(84905247149709 : Int), 999999999999⟩).map PNode6.src = C549NLI454.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI454.c549Cert C549NLI454.ctxC
      C549NLI454.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI454.c549Cert C549NLI454.ctxC
      C549NLI454.sStepC C549NLI454.preC C549NLI454.hstepC
      C549NLI454.c549Check
      (hpre610_of_preC C549NLI454.piLit C549NLI454.preC fun _ => rfl)
      C549NLI454.piSJet rfl (fun _ _ => rfl) ⟨(73714040433379 : Int), 999999999999⟩ ⟨(3685702021669 : Int), 49999999999⟩ ⟨(6048651519533 : Int), 99999999999⟩ ⟨(84905247149709 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI454.leaf_pos x hmem

/-- Leaf `455` (= `leafB 170`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf170 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB 170).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI455.ctxC.D := hx
  have hsrc : (pnodes ⟨(38007951756771 : Int), 499999999999⟩ ⟨(76015903513543 : Int), 999999999999⟩ ⟨(6069127273191 : Int), 99999999999⟩ ⟨(44366103581849 : Int), 499999999999⟩).map PNode6.src = C549NLI455.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI455.c549Cert C549NLI455.ctxC
      C549NLI455.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI455.c549Cert C549NLI455.ctxC
      C549NLI455.sStepC C549NLI455.preC C549NLI455.hstepC
      C549NLI455.c549Check
      (hpre610_of_preC C549NLI455.piLit C549NLI455.preC fun _ => rfl)
      C549NLI455.piSJet rfl (fun _ _ => rfl) ⟨(38007951756771 : Int), 499999999999⟩ ⟨(76015903513543 : Int), 999999999999⟩ ⟨(6069127273191 : Int), 99999999999⟩ ⟨(44366103581849 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI455.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 171-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 171) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0010.leafB j).mem x) :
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
  | ⟨150, _⟩, hx => exact lf150 x hx
  | ⟨151, _⟩, hx => exact lf151 x hx
  | ⟨152, _⟩, hx => exact lf152 x hx
  | ⟨153, _⟩, hx => exact lf153 x hx
  | ⟨154, _⟩, hx => exact lf154 x hx
  | ⟨155, _⟩, hx => exact lf155 x hx
  | ⟨156, _⟩, hx => exact lf156 x hx
  | ⟨157, _⟩, hx => exact lf157 x hx
  | ⟨158, _⟩, hx => exact lf158 x hx
  | ⟨159, _⟩, hx => exact lf159 x hx
  | ⟨160, _⟩, hx => exact lf160 x hx
  | ⟨161, _⟩, hx => exact lf161 x hx
  | ⟨162, _⟩, hx => exact lf162 x hx
  | ⟨163, _⟩, hx => exact lf163 x hx
  | ⟨164, _⟩, hx => exact lf164 x hx
  | ⟨165, _⟩, hx => exact lf165 x hx
  | ⟨166, _⟩, hx => exact lf166 x hx
  | ⟨167, _⟩, hx => exact lf167 x hx
  | ⟨168, _⟩, hx => exact lf168 x hx
  | ⟨169, _⟩, hx => exact lf169 x hx
  | ⟨170, _⟩, hx => exact lf170 x hx
  | ⟨j + 171, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0010
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
