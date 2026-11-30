/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1010 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 106 G4 fleet leaves (`C549NLI1404`..
`C549NLI1509`, in `CoverTree1983.Shard1010.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1010
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1404
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1405
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1406
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1407
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1408
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1409
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1410
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1411
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1412
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1413
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1414
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1415
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1416
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1417
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1418
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1419
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1420
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1421
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1422
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1423
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1424
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1425
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1426
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1427
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1428
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1429
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1430
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1431
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1432
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1433
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1434
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1435
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1436
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1437
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1438
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1439
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1440
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1441
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1442
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1443
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1444
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1445
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1446
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1447
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1448
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1449
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1450
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1451
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1452
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1453
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1454
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1455
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1456
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1457
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1458
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1459
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1460
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1461
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1462
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1463
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1464
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1465
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1466
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1467
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1468
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1469
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1470
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1471
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1472
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1473
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1474
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1475
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1476
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1477
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1478
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1479
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1480
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1481
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1482
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1483
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1484
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1485
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1486
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1487
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1488
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1489
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1490
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1491
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1492
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1493
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1494
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1495
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1496
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1497
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1498
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1499
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1500
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1501
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1502
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1503
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1504
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1505
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1506
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1507
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1508
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1509

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard1010

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `1404` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1404.ctxC.D := hx
  have hsrc : (pnodes ⟨(66501166225899 : Int), 999999999999⟩ ⟨(665011662259 : Int), 9999999999⟩ ⟨(13262023802581 : Int), 249999999999⟩ ⟨(19414411228141 : Int), 249999999999⟩).map PNode6.src = C549NLI1404.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1404.c549Cert C549NLI1404.ctxC
      C549NLI1404.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1404.c549Cert C549NLI1404.ctxC
      C549NLI1404.sStepC C549NLI1404.preC C549NLI1404.hstepC
      C549NLI1404.c549Check
      (hpre610_of_preC C549NLI1404.piLit C549NLI1404.preC fun _ => rfl)
      C549NLI1404.piSJet rfl (fun _ _ => rfl) ⟨(66501166225899 : Int), 999999999999⟩ ⟨(665011662259 : Int), 9999999999⟩ ⟨(13262023802581 : Int), 249999999999⟩ ⟨(19414411228141 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1404.leaf_pos x hmem

/-- Leaf `1405` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1405.ctxC.D := hx
  have hsrc : (pnodes ⟨(34494905433473 : Int), 499999999999⟩ ⟨(68989810866947 : Int), 999999999999⟩ ⟨(13853151173781 : Int), 249999999999⟩ ⟨(20075842522507 : Int), 249999999999⟩).map PNode6.src = C549NLI1405.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1405.c549Cert C549NLI1405.ctxC
      C549NLI1405.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1405.c549Cert C549NLI1405.ctxC
      C549NLI1405.sStepC C549NLI1405.preC C549NLI1405.hstepC
      C549NLI1405.c549Check
      (hpre610_of_preC C549NLI1405.piLit C549NLI1405.preC fun _ => rfl)
      C549NLI1405.piSJet rfl (fun _ _ => rfl) ⟨(34494905433473 : Int), 499999999999⟩ ⟨(68989810866947 : Int), 999999999999⟩ ⟨(13853151173781 : Int), 249999999999⟩ ⟨(20075842522507 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1405.leaf_pos x hmem

/-- Leaf `1406` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1406.ctxC.D := hx
  have hsrc : (pnodes ⟨(34307597060337 : Int), 499999999999⟩ ⟨(2744607764827 : Int), 39999999999⟩ ⟨(27473624238157 : Int), 499999999999⟩ ⟨(79980557720723 : Int), 999999999999⟩).map PNode6.src = C549NLI1406.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1406.c549Cert C549NLI1406.ctxC
      C549NLI1406.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1406.c549Cert C549NLI1406.ctxC
      C549NLI1406.sStepC C549NLI1406.preC C549NLI1406.hstepC
      C549NLI1406.c549Check
      (hpre610_of_preC C549NLI1406.piLit C549NLI1406.preC fun _ => rfl)
      C549NLI1406.piSJet rfl (fun _ _ => rfl) ⟨(34307597060337 : Int), 499999999999⟩ ⟨(2744607764827 : Int), 39999999999⟩ ⟨(27473624238157 : Int), 499999999999⟩ ⟨(79980557720723 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1406.leaf_pos x hmem

/-- Leaf `1407` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1407.ctxC.D := hx
  have hsrc : (pnodes ⟨(8913054965467 : Int), 124999999999⟩ ⟨(71304439723737 : Int), 999999999999⟩ ⟨(3597353814779 : Int), 62499999999⟩ ⟨(4139976420417 : Int), 49999999999⟩).map PNode6.src = C549NLI1407.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1407.c549Cert C549NLI1407.ctxC
      C549NLI1407.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1407.c549Cert C549NLI1407.ctxC
      C549NLI1407.sStepC C549NLI1407.preC C549NLI1407.hstepC
      C549NLI1407.c549Check
      (hpre610_of_preC C549NLI1407.piLit C549NLI1407.preC fun _ => rfl)
      C549NLI1407.piSJet rfl (fun _ _ => rfl) ⟨(8913054965467 : Int), 124999999999⟩ ⟨(71304439723737 : Int), 999999999999⟩ ⟨(3597353814779 : Int), 62499999999⟩ ⟨(4139976420417 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1407.leaf_pos x hmem

/-- Leaf `1408` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1408.ctxC.D := hx
  have hsrc : (pnodes ⟨(67485806243893 : Int), 999999999999⟩ ⟨(33742903121947 : Int), 499999999999⟩ ⟨(26937993121073 : Int), 499999999999⟩ ⟨(78778462762437 : Int), 999999999999⟩).map PNode6.src = C549NLI1408.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1408.c549Cert C549NLI1408.ctxC
      C549NLI1408.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1408.c549Cert C549NLI1408.ctxC
      C549NLI1408.sStepC C549NLI1408.preC C549NLI1408.hstepC
      C549NLI1408.c549Check
      (hpre610_of_preC C549NLI1408.piLit C549NLI1408.preC fun _ => rfl)
      C549NLI1408.piSJet rfl (fun _ _ => rfl) ⟨(67485806243893 : Int), 999999999999⟩ ⟨(33742903121947 : Int), 499999999999⟩ ⟨(26937993121073 : Int), 499999999999⟩ ⟨(78778462762437 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1408.leaf_pos x hmem

/-- Leaf `1409` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1409.ctxC.D := hx
  have hsrc : (pnodes ⟨(17530861195439 : Int), 249999999999⟩ ⟨(70123444781757 : Int), 999999999999⟩ ⟨(56377600574727 : Int), 999999999999⟩ ⟨(81585299959961 : Int), 999999999999⟩).map PNode6.src = C549NLI1409.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1409.c549Cert C549NLI1409.ctxC
      C549NLI1409.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1409.c549Cert C549NLI1409.ctxC
      C549NLI1409.sStepC C549NLI1409.preC C549NLI1409.hstepC
      C549NLI1409.c549Check
      (hpre610_of_preC C549NLI1409.piLit C549NLI1409.preC fun _ => rfl)
      C549NLI1409.piSJet rfl (fun _ _ => rfl) ⟨(17530861195439 : Int), 249999999999⟩ ⟨(70123444781757 : Int), 999999999999⟩ ⟨(56377600574727 : Int), 999999999999⟩ ⟨(81585299959961 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1409.leaf_pos x hmem

/-- Leaf `1410` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1410.ctxC.D := hx
  have hsrc : (pnodes ⟨(69882053709967 : Int), 999999999999⟩ ⟨(4367628356873 : Int), 62499999999⟩ ⟨(5607559738939 : Int), 99999999999⟩ ⟨(16275785988847 : Int), 199999999999⟩).map PNode6.src = C549NLI1410.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1410.c549Cert C549NLI1410.ctxC
      C549NLI1410.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1410.c549Cert C549NLI1410.ctxC
      C549NLI1410.sStepC C549NLI1410.preC C549NLI1410.hstepC
      C549NLI1410.c549Check
      (hpre610_of_preC C549NLI1410.piLit C549NLI1410.preC fun _ => rfl)
      C549NLI1410.piSJet rfl (fun _ _ => rfl) ⟨(69882053709967 : Int), 999999999999⟩ ⟨(4367628356873 : Int), 62499999999⟩ ⟨(5607559738939 : Int), 99999999999⟩ ⟨(16275785988847 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1410.leaf_pos x hmem

/-- Leaf `1411` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1411.ctxC.D := hx
  have hsrc : (pnodes ⟨(72701817449363 : Int), 999999999999⟩ ⟨(18175454362341 : Int), 249999999999⟩ ⟨(14700407444953 : Int), 249999999999⟩ ⟨(5271339390441 : Int), 62499999999⟩).map PNode6.src = C549NLI1411.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1411.c549Cert C549NLI1411.ctxC
      C549NLI1411.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1411.c549Cert C549NLI1411.ctxC
      C549NLI1411.sStepC C549NLI1411.preC C549NLI1411.hstepC
      C549NLI1411.c549Check
      (hpre610_of_preC C549NLI1411.piLit C549NLI1411.preC fun _ => rfl)
      C549NLI1411.piSJet rfl (fun _ _ => rfl) ⟨(72701817449363 : Int), 999999999999⟩ ⟨(18175454362341 : Int), 249999999999⟩ ⟨(14700407444953 : Int), 249999999999⟩ ⟨(5271339390441 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1411.leaf_pos x hmem

/-- Leaf `1412` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1412.ctxC.D := hx
  have hsrc : (pnodes ⟨(8635780219423 : Int), 124999999999⟩ ⟨(13817248351077 : Int), 199999999999⟩ ⟨(2778574547781 : Int), 49999999999⟩ ⟨(40179680787483 : Int), 499999999999⟩).map PNode6.src = C549NLI1412.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1412.c549Cert C549NLI1412.ctxC
      C549NLI1412.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1412.c549Cert C549NLI1412.ctxC
      C549NLI1412.sStepC C549NLI1412.preC C549NLI1412.hstepC
      C549NLI1412.c549Check
      (hpre610_of_preC C549NLI1412.piLit C549NLI1412.preC fun _ => rfl)
      C549NLI1412.piSJet rfl (fun _ _ => rfl) ⟨(8635780219423 : Int), 124999999999⟩ ⟨(13817248351077 : Int), 199999999999⟩ ⟨(2778574547781 : Int), 49999999999⟩ ⟨(40179680787483 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1412.leaf_pos x hmem

/-- Leaf `1413` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1413.ctxC.D := hx
  have hsrc : (pnodes ⟨(35781256817027 : Int), 499999999999⟩ ⟨(14312502726811 : Int), 199999999999⟩ ⟨(14476117016031 : Int), 249999999999⟩ ⟨(83002766781953 : Int), 999999999999⟩).map PNode6.src = C549NLI1413.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1413.c549Cert C549NLI1413.ctxC
      C549NLI1413.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1413.c549Cert C549NLI1413.ctxC
      C549NLI1413.sStepC C549NLI1413.preC C549NLI1413.hstepC
      C549NLI1413.c549Check
      (hpre610_of_preC C549NLI1413.piLit C549NLI1413.preC fun _ => rfl)
      C549NLI1413.piSJet rfl (fun _ _ => rfl) ⟨(35781256817027 : Int), 499999999999⟩ ⟨(14312502726811 : Int), 199999999999⟩ ⟨(14476117016031 : Int), 249999999999⟩ ⟨(83002766781953 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1413.leaf_pos x hmem

/-- Leaf `1414` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1414.ctxC.D := hx
  have hsrc : (pnodes ⟨(8918888420903 : Int), 124999999999⟩ ⟨(2854044294689 : Int), 39999999999⟩ ⟨(57635753564161 : Int), 999999999999⟩ ⟨(82825605679341 : Int), 999999999999⟩).map PNode6.src = C549NLI1414.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1414.c549Cert C549NLI1414.ctxC
      C549NLI1414.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1414.c549Cert C549NLI1414.ctxC
      C549NLI1414.sStepC C549NLI1414.preC C549NLI1414.hstepC
      C549NLI1414.c549Check
      (hpre610_of_preC C549NLI1414.piLit C549NLI1414.preC fun _ => rfl)
      C549NLI1414.piSJet rfl (fun _ _ => rfl) ⟨(8918888420903 : Int), 124999999999⟩ ⟨(2854044294689 : Int), 39999999999⟩ ⟨(57635753564161 : Int), 999999999999⟩ ⟨(82825605679341 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1414.leaf_pos x hmem

/-- Leaf `1415` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1415.ctxC.D := hx
  have hsrc : (pnodes ⟨(37022941238479 : Int), 499999999999⟩ ⟨(74045882476959 : Int), 999999999999⟩ ⟨(60234241344851 : Int), 999999999999⟩ ⟨(17131750165343 : Int), 199999999999⟩).map PNode6.src = C549NLI1415.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1415.c549Cert C549NLI1415.ctxC
      C549NLI1415.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1415.c549Cert C549NLI1415.ctxC
      C549NLI1415.sStepC C549NLI1415.preC C549NLI1415.hstepC
      C549NLI1415.c549Check
      (hpre610_of_preC C549NLI1415.piLit C549NLI1415.preC fun _ => rfl)
      C549NLI1415.piSJet rfl (fun _ _ => rfl) ⟨(37022941238479 : Int), 499999999999⟩ ⟨(74045882476959 : Int), 999999999999⟩ ⟨(60234241344851 : Int), 999999999999⟩ ⟨(17131750165343 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1415.leaf_pos x hmem

/-- Leaf `1416` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1416.ctxC.D := hx
  have hsrc : (pnodes ⟨(35140748552917 : Int), 499999999999⟩ ⟨(14056299421167 : Int), 199999999999⟩ ⟨(28305060490609 : Int), 499999999999⟩ ⟨(20424054251921 : Int), 249999999999⟩).map PNode6.src = C549NLI1416.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1416.c549Cert C549NLI1416.ctxC
      C549NLI1416.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1416.c549Cert C549NLI1416.ctxC
      C549NLI1416.sStepC C549NLI1416.preC C549NLI1416.hstepC
      C549NLI1416.c549Check
      (hpre610_of_preC C549NLI1416.piLit C549NLI1416.preC fun _ => rfl)
      C549NLI1416.piSJet rfl (fun _ _ => rfl) ⟨(35140748552917 : Int), 499999999999⟩ ⟨(14056299421167 : Int), 199999999999⟩ ⟨(28305060490609 : Int), 499999999999⟩ ⟨(20424054251921 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1416.leaf_pos x hmem

/-- Leaf `1417` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1417.ctxC.D := hx
  have hsrc : (pnodes ⟨(72924524189557 : Int), 999999999999⟩ ⟨(36462262094779 : Int), 499999999999⟩ ⟨(59101590918931 : Int), 999999999999⟩ ⟨(330141090689 : Int), 3906249999⟩).map PNode6.src = C549NLI1417.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1417.c549Cert C549NLI1417.ctxC
      C549NLI1417.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1417.c549Cert C549NLI1417.ctxC
      C549NLI1417.sStepC C549NLI1417.preC C549NLI1417.hstepC
      C549NLI1417.c549Check
      (hpre610_of_preC C549NLI1417.piLit C549NLI1417.preC fun _ => rfl)
      C549NLI1417.piSJet rfl (fun _ _ => rfl) ⟨(72924524189557 : Int), 999999999999⟩ ⟨(36462262094779 : Int), 499999999999⟩ ⟨(59101590918931 : Int), 999999999999⟩ ⟨(330141090689 : Int), 3906249999⟩ hsrc
  rw [← hgen]
  exact C549NLI1417.leaf_pos x hmem

/-- Leaf `1418` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1418.ctxC.D := hx
  have hsrc : (pnodes ⟨(14555617368053 : Int), 199999999999⟩ ⟨(36389043420133 : Int), 499999999999⟩ ⟨(14728937663571 : Int), 249999999999⟩ ⟨(10549166268227 : Int), 124999999999⟩).map PNode6.src = C549NLI1418.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1418.c549Cert C549NLI1418.ctxC
      C549NLI1418.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1418.c549Cert C549NLI1418.ctxC
      C549NLI1418.sStepC C549NLI1418.preC C549NLI1418.hstepC
      C549NLI1418.c549Check
      (hpre610_of_preC C549NLI1418.piLit C549NLI1418.preC fun _ => rfl)
      C549NLI1418.piSJet rfl (fun _ _ => rfl) ⟨(14555617368053 : Int), 199999999999⟩ ⟨(36389043420133 : Int), 499999999999⟩ ⟨(14728937663571 : Int), 249999999999⟩ ⟨(10549166268227 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1418.leaf_pos x hmem

/-- Leaf `1419` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1419.ctxC.D := hx
  have hsrc : (pnodes ⟨(37810960542171 : Int), 499999999999⟩ ⟨(75621921084343 : Int), 999999999999⟩ ⟨(2466097830173 : Int), 39999999999⟩ ⟨(87386073429827 : Int), 999999999999⟩).map PNode6.src = C549NLI1419.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1419.c549Cert C549NLI1419.ctxC
      C549NLI1419.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1419.c549Cert C549NLI1419.ctxC
      C549NLI1419.sStepC C549NLI1419.preC C549NLI1419.hstepC
      C549NLI1419.c549Check
      (hpre610_of_preC C549NLI1419.piLit C549NLI1419.preC fun _ => rfl)
      C549NLI1419.piSJet rfl (fun _ _ => rfl) ⟨(37810960542171 : Int), 499999999999⟩ ⟨(75621921084343 : Int), 999999999999⟩ ⟨(2466097830173 : Int), 39999999999⟩ ⟨(87386073429827 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1419.leaf_pos x hmem

/-- Leaf `1420` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1420.ctxC.D := hx
  have hsrc : (pnodes ⟨(7123998455307 : Int), 99999999999⟩ ⟨(71239984553071 : Int), 999999999999⟩ ⟨(28555010912771 : Int), 499999999999⟩ ⟨(10374786296993 : Int), 124999999999⟩).map PNode6.src = C549NLI1420.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1420.c549Cert C549NLI1420.ctxC
      C549NLI1420.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1420.c549Cert C549NLI1420.ctxC
      C549NLI1420.sStepC C549NLI1420.preC C549NLI1420.hstepC
      C549NLI1420.c549Check
      (hpre610_of_preC C549NLI1420.piLit C549NLI1420.preC fun _ => rfl)
      C549NLI1420.piSJet rfl (fun _ _ => rfl) ⟨(7123998455307 : Int), 99999999999⟩ ⟨(71239984553071 : Int), 999999999999⟩ ⟨(28555010912771 : Int), 499999999999⟩ ⟨(10374786296993 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1420.leaf_pos x hmem

/-- Leaf `1421` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1421.ctxC.D := hx
  have hsrc : (pnodes ⟨(73990802150019 : Int), 999999999999⟩ ⟨(3699540107501 : Int), 49999999999⟩ ⟨(29874508683513 : Int), 499999999999⟩ ⟨(85903041443721 : Int), 999999999999⟩).map PNode6.src = C549NLI1421.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1421.c549Cert C549NLI1421.ctxC
      C549NLI1421.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1421.c549Cert C549NLI1421.ctxC
      C549NLI1421.sStepC C549NLI1421.preC C549NLI1421.hstepC
      C549NLI1421.c549Check
      (hpre610_of_preC C549NLI1421.piLit C549NLI1421.preC fun _ => rfl)
      C549NLI1421.piSJet rfl (fun _ _ => rfl) ⟨(73990802150019 : Int), 999999999999⟩ ⟨(3699540107501 : Int), 49999999999⟩ ⟨(29874508683513 : Int), 499999999999⟩ ⟨(85903041443721 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1421.leaf_pos x hmem

/-- Leaf `1422` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1422.ctxC.D := hx
  have hsrc : (pnodes ⟨(14661871531523 : Int), 199999999999⟩ ⟨(4581834853601 : Int), 62499999999⟩ ⟨(14725115191223 : Int), 249999999999⟩ ⟨(85318576887029 : Int), 999999999999⟩).map PNode6.src = C549NLI1422.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1422.c549Cert C549NLI1422.ctxC
      C549NLI1422.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1422.c549Cert C549NLI1422.ctxC
      C549NLI1422.sStepC C549NLI1422.preC C549NLI1422.hstepC
      C549NLI1422.c549Check
      (hpre610_of_preC C549NLI1422.piLit C549NLI1422.preC fun _ => rfl)
      C549NLI1422.piSJet rfl (fun _ _ => rfl) ⟨(14661871531523 : Int), 199999999999⟩ ⟨(4581834853601 : Int), 62499999999⟩ ⟨(14725115191223 : Int), 249999999999⟩ ⟨(85318576887029 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1422.leaf_pos x hmem

/-- Leaf `1423` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1423.ctxC.D := hx
  have hsrc : (pnodes ⟨(19075458134717 : Int), 249999999999⟩ ⟨(76301832538869 : Int), 999999999999⟩ ⟨(61853687371267 : Int), 999999999999⟩ ⟨(88419797874439 : Int), 999999999999⟩).map PNode6.src = C549NLI1423.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1423.c549Cert C549NLI1423.ctxC
      C549NLI1423.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1423.c549Cert C549NLI1423.ctxC
      C549NLI1423.sStepC C549NLI1423.preC C549NLI1423.hstepC
      C549NLI1423.c549Check
      (hpre610_of_preC C549NLI1423.piLit C549NLI1423.preC fun _ => rfl)
      C549NLI1423.piSJet rfl (fun _ _ => rfl) ⟨(19075458134717 : Int), 249999999999⟩ ⟨(76301832538869 : Int), 999999999999⟩ ⟨(61853687371267 : Int), 999999999999⟩ ⟨(88419797874439 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1423.leaf_pos x hmem

/-- Leaf `1424` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1424.ctxC.D := hx
  have hsrc : (pnodes ⟨(1450463804137 : Int), 19999999999⟩ ⟨(72523190206851 : Int), 999999999999⟩ ⟨(14559976912171 : Int), 249999999999⟩ ⟨(10552946413673 : Int), 124999999999⟩).map PNode6.src = C549NLI1424.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1424.c549Cert C549NLI1424.ctxC
      C549NLI1424.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1424.c549Cert C549NLI1424.ctxC
      C549NLI1424.sStepC C549NLI1424.preC C549NLI1424.hstepC
      C549NLI1424.c549Check
      (hpre610_of_preC C549NLI1424.piLit C549NLI1424.preC fun _ => rfl)
      C549NLI1424.piSJet rfl (fun _ _ => rfl) ⟨(1450463804137 : Int), 19999999999⟩ ⟨(72523190206851 : Int), 999999999999⟩ ⟨(14559976912171 : Int), 249999999999⟩ ⟨(10552946413673 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1424.leaf_pos x hmem

/-- Leaf `1425` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1425.ctxC.D := hx
  have hsrc : (pnodes ⟨(37691992649739 : Int), 499999999999⟩ ⟨(75383985299479 : Int), 999999999999⟩ ⟨(30485110547061 : Int), 499999999999⟩ ⟨(17490709098259 : Int), 199999999999⟩).map PNode6.src = C549NLI1425.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1425.c549Cert C549NLI1425.ctxC
      C549NLI1425.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1425.c549Cert C549NLI1425.ctxC
      C549NLI1425.sStepC C549NLI1425.preC C549NLI1425.hstepC
      C549NLI1425.c549Check
      (hpre610_of_preC C549NLI1425.piLit C549NLI1425.preC fun _ => rfl)
      C549NLI1425.piSJet rfl (fun _ _ => rfl) ⟨(37691992649739 : Int), 499999999999⟩ ⟨(75383985299479 : Int), 999999999999⟩ ⟨(30485110547061 : Int), 499999999999⟩ ⟨(17490709098259 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1425.leaf_pos x hmem

/-- Leaf `1426` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1426.ctxC.D := hx
  have hsrc : (pnodes ⟨(74912342675409 : Int), 999999999999⟩ ⟨(7491234267541 : Int), 99999999999⟩ ⟨(3774577559221 : Int), 62499999999⟩ ⟨(87042372544001 : Int), 999999999999⟩).map PNode6.src = C549NLI1426.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1426.c549Cert C549NLI1426.ctxC
      C549NLI1426.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1426.c549Cert C549NLI1426.ctxC
      C549NLI1426.sStepC C549NLI1426.preC C549NLI1426.hstepC
      C549NLI1426.c549Check
      (hpre610_of_preC C549NLI1426.piLit C549NLI1426.preC fun _ => rfl)
      C549NLI1426.piSJet rfl (fun _ _ => rfl) ⟨(74912342675409 : Int), 999999999999⟩ ⟨(7491234267541 : Int), 99999999999⟩ ⟨(3774577559221 : Int), 62499999999⟩ ⟨(87042372544001 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1426.leaf_pos x hmem

/-- Leaf `1427` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1427.ctxC.D := hx
  have hsrc : (pnodes ⟨(77994842982767 : Int), 999999999999⟩ ⟨(4874677686423 : Int), 62499999999⟩ ⟨(63395023271967 : Int), 999999999999⟩ ⟨(90263293138241 : Int), 999999999999⟩).map PNode6.src = C549NLI1427.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1427.c549Cert C549NLI1427.ctxC
      C549NLI1427.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1427.c549Cert C549NLI1427.ctxC
      C549NLI1427.sStepC C549NLI1427.preC C549NLI1427.hstepC
      C549NLI1427.c549Check
      (hpre610_of_preC C549NLI1427.piLit C549NLI1427.preC fun _ => rfl)
      C549NLI1427.piSJet rfl (fun _ _ => rfl) ⟨(77994842982767 : Int), 999999999999⟩ ⟨(4874677686423 : Int), 62499999999⟩ ⟨(63395023271967 : Int), 999999999999⟩ ⟨(90263293138241 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1427.leaf_pos x hmem

/-- Leaf `1428` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1428.ctxC.D := hx
  have hsrc : (pnodes ⟨(74140116326393 : Int), 999999999999⟩ ⟨(37070058163197 : Int), 499999999999⟩ ⟨(29996158764641 : Int), 499999999999⟩ ⟨(42995451896823 : Int), 499999999999⟩).map PNode6.src = C549NLI1428.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1428.c549Cert C549NLI1428.ctxC
      C549NLI1428.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1428.c549Cert C549NLI1428.ctxC
      C549NLI1428.sStepC C549NLI1428.preC C549NLI1428.hstepC
      C549NLI1428.c549Check
      (hpre610_of_preC C549NLI1428.piLit C549NLI1428.preC fun _ => rfl)
      C549NLI1428.piSJet rfl (fun _ _ => rfl) ⟨(74140116326393 : Int), 999999999999⟩ ⟨(37070058163197 : Int), 499999999999⟩ ⟨(29996158764641 : Int), 499999999999⟩ ⟨(42995451896823 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1428.leaf_pos x hmem

/-- Leaf `1429` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1429.ctxC.D := hx
  have hsrc : (pnodes ⟨(15379809072037 : Int), 199999999999⟩ ⟨(38449522680093 : Int), 499999999999⟩ ⟨(156554677473 : Int), 2499999999⟩ ⟨(17782494345201 : Int), 199999999999⟩).map PNode6.src = C549NLI1429.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1429.c549Cert C549NLI1429.ctxC
      C549NLI1429.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1429.c549Cert C549NLI1429.ctxC
      C549NLI1429.sStepC C549NLI1429.preC C549NLI1429.hstepC
      C549NLI1429.c549Check
      (hpre610_of_preC C549NLI1429.piLit C549NLI1429.preC fun _ => rfl)
      C549NLI1429.piSJet rfl (fun _ _ => rfl) ⟨(15379809072037 : Int), 199999999999⟩ ⟨(38449522680093 : Int), 499999999999⟩ ⟨(156554677473 : Int), 2499999999⟩ ⟨(17782494345201 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1429.leaf_pos x hmem

/-- Leaf `1430` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1430.ctxC.D := hx
  have hsrc : (pnodes ⟨(38199198332059 : Int), 499999999999⟩ ⟨(76398396664119 : Int), 999999999999⟩ ⟨(31005724926473 : Int), 499999999999⟩ ⟨(8847604259251 : Int), 99999999999⟩).map PNode6.src = C549NLI1430.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1430.c549Cert C549NLI1430.ctxC
      C549NLI1430.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1430.c549Cert C549NLI1430.ctxC
      C549NLI1430.sStepC C549NLI1430.preC C549NLI1430.hstepC
      C549NLI1430.c549Check
      (hpre610_of_preC C549NLI1430.piLit C549NLI1430.preC fun _ => rfl)
      C549NLI1430.piSJet rfl (fun _ _ => rfl) ⟨(38199198332059 : Int), 499999999999⟩ ⟨(76398396664119 : Int), 999999999999⟩ ⟨(31005724926473 : Int), 499999999999⟩ ⟨(8847604259251 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1430.leaf_pos x hmem

/-- Leaf `1431` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1431.ctxC.D := hx
  have hsrc : (pnodes ⟨(79413731731691 : Int), 999999999999⟩ ⟨(19853432932923 : Int), 249999999999⟩ ⟨(12981511731583 : Int), 199999999999⟩ ⟨(91652007093001 : Int), 999999999999⟩).map PNode6.src = C549NLI1431.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1431.c549Cert C549NLI1431.ctxC
      C549NLI1431.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1431.c549Cert C549NLI1431.ctxC
      C549NLI1431.sStepC C549NLI1431.preC C549NLI1431.hstepC
      C549NLI1431.c549Check
      (hpre610_of_preC C549NLI1431.piLit C549NLI1431.preC fun _ => rfl)
      C549NLI1431.piSJet rfl (fun _ _ => rfl) ⟨(79413731731691 : Int), 999999999999⟩ ⟨(19853432932923 : Int), 249999999999⟩ ⟨(12981511731583 : Int), 199999999999⟩ ⟨(91652007093001 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1431.leaf_pos x hmem

/-- Leaf `1432` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1432.ctxC.D := hx
  have hsrc : (pnodes ⟨(15125618863079 : Int), 199999999999⟩ ⟨(18907023578849 : Int), 249999999999⟩ ⟨(3066255637849 : Int), 49999999999⟩ ⟨(87626753020413 : Int), 999999999999⟩).map PNode6.src = C549NLI1432.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1432.c549Cert C549NLI1432.ctxC
      C549NLI1432.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1432.c549Cert C549NLI1432.ctxC
      C549NLI1432.sStepC C549NLI1432.preC C549NLI1432.hstepC
      C549NLI1432.c549Check
      (hpre610_of_preC C549NLI1432.piLit C549NLI1432.preC fun _ => rfl)
      C549NLI1432.piSJet rfl (fun _ _ => rfl) ⟨(15125618863079 : Int), 199999999999⟩ ⟨(18907023578849 : Int), 249999999999⟩ ⟨(3066255637849 : Int), 49999999999⟩ ⟨(87626753020413 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1432.leaf_pos x hmem

/-- Leaf `1433` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1433.ctxC.D := hx
  have hsrc : (pnodes ⟨(4907288432191 : Int), 62499999999⟩ ⟨(78516614915057 : Int), 999999999999⟩ ⟨(64069940265711 : Int), 999999999999⟩ ⟨(22672616178149 : Int), 249999999999⟩).map PNode6.src = C549NLI1433.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1433.c549Cert C549NLI1433.ctxC
      C549NLI1433.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1433.c549Cert C549NLI1433.ctxC
      C549NLI1433.sStepC C549NLI1433.preC C549NLI1433.hstepC
      C549NLI1433.c549Check
      (hpre610_of_preC C549NLI1433.piLit C549NLI1433.preC fun _ => rfl)
      C549NLI1433.piSJet rfl (fun _ _ => rfl) ⟨(4907288432191 : Int), 62499999999⟩ ⟨(78516614915057 : Int), 999999999999⟩ ⟨(64069940265711 : Int), 999999999999⟩ ⟨(22672616178149 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1433.leaf_pos x hmem

/-- Leaf `1434` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1434.ctxC.D := hx
  have hsrc : (pnodes ⟨(78152230541877 : Int), 999999999999⟩ ⟨(39076115270939 : Int), 499999999999⟩ ⟨(63624382604959 : Int), 999999999999⟩ ⟨(18074822505883 : Int), 199999999999⟩).map PNode6.src = C549NLI1434.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1434.c549Cert C549NLI1434.ctxC
      C549NLI1434.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1434.c549Cert C549NLI1434.ctxC
      C549NLI1434.sStepC C549NLI1434.preC C549NLI1434.hstepC
      C549NLI1434.c549Check
      (hpre610_of_preC C549NLI1434.piLit C549NLI1434.preC fun _ => rfl)
      C549NLI1434.piSJet rfl (fun _ _ => rfl) ⟨(78152230541877 : Int), 999999999999⟩ ⟨(39076115270939 : Int), 499999999999⟩ ⟨(63624382604959 : Int), 999999999999⟩ ⟨(18074822505883 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1434.leaf_pos x hmem

/-- Leaf `1435` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1435.ctxC.D := hx
  have hsrc : (pnodes ⟨(3251126759239 : Int), 39999999999⟩ ⟨(5079885561311 : Int), 62499999999⟩ ⟨(66656064633603 : Int), 999999999999⟩ ⟨(46822138335837 : Int), 499999999999⟩).map PNode6.src = C549NLI1435.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1435.c549Cert C549NLI1435.ctxC
      C549NLI1435.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1435.c549Cert C549NLI1435.ctxC
      C549NLI1435.sStepC C549NLI1435.preC C549NLI1435.hstepC
      C549NLI1435.c549Check
      (hpre610_of_preC C549NLI1435.piLit C549NLI1435.preC fun _ => rfl)
      C549NLI1435.piSJet rfl (fun _ _ => rfl) ⟨(3251126759239 : Int), 39999999999⟩ ⟨(5079885561311 : Int), 62499999999⟩ ⟨(66656064633603 : Int), 999999999999⟩ ⟨(46822138335837 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1435.leaf_pos x hmem

/-- Leaf `1436` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1436.ctxC.D := hx
  have hsrc : (pnodes ⟨(8640624972117 : Int), 124999999999⟩ ⟨(69124999776937 : Int), 999999999999⟩ ⟨(561767934421 : Int), 9999999999⟩ ⟨(40002184524369 : Int), 499999999999⟩).map PNode6.src = C549NLI1436.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1436.c549Cert C549NLI1436.ctxC
      C549NLI1436.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1436.c549Cert C549NLI1436.ctxC
      C549NLI1436.sStepC C549NLI1436.preC C549NLI1436.hstepC
      C549NLI1436.c549Check
      (hpre610_of_preC C549NLI1436.piLit C549NLI1436.preC fun _ => rfl)
      C549NLI1436.piSJet rfl (fun _ _ => rfl) ⟨(8640624972117 : Int), 124999999999⟩ ⟨(69124999776937 : Int), 999999999999⟩ ⟨(561767934421 : Int), 9999999999⟩ ⟨(40002184524369 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1436.leaf_pos x hmem

/-- Leaf `1437` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1437.ctxC.D := hx
  have hsrc : (pnodes ⟨(281631454801 : Int), 3906249999⟩ ⟨(72097652429057 : Int), 999999999999⟩ ⟨(29519282197531 : Int), 499999999999⟩ ⟨(41564981913061 : Int), 499999999999⟩).map PNode6.src = C549NLI1437.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1437.c549Cert C549NLI1437.ctxC
      C549NLI1437.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1437.c549Cert C549NLI1437.ctxC
      C549NLI1437.sStepC C549NLI1437.preC C549NLI1437.hstepC
      C549NLI1437.c549Check
      (hpre610_of_preC C549NLI1437.piLit C549NLI1437.preC fun _ => rfl)
      C549NLI1437.piSJet rfl (fun _ _ => rfl) ⟨(281631454801 : Int), 3906249999⟩ ⟨(72097652429057 : Int), 999999999999⟩ ⟨(29519282197531 : Int), 499999999999⟩ ⟨(41564981913061 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1437.leaf_pos x hmem

/-- Leaf `1438` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1438.ctxC.D := hx
  have hsrc : (pnodes ⟨(35931446563017 : Int), 499999999999⟩ ⟨(14372578625207 : Int), 199999999999⟩ ⟨(58752270507463 : Int), 999999999999⟩ ⟨(82926000308139 : Int), 999999999999⟩).map PNode6.src = C549NLI1438.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1438.c549Cert C549NLI1438.ctxC
      C549NLI1438.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1438.c549Cert C549NLI1438.ctxC
      C549NLI1438.sStepC C549NLI1438.preC C549NLI1438.hstepC
      C549NLI1438.c549Check
      (hpre610_of_preC C549NLI1438.piLit C549NLI1438.preC fun _ => rfl)
      C549NLI1438.piSJet rfl (fun _ _ => rfl) ⟨(35931446563017 : Int), 499999999999⟩ ⟨(14372578625207 : Int), 199999999999⟩ ⟨(58752270507463 : Int), 999999999999⟩ ⟨(82926000308139 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1438.leaf_pos x hmem

/-- Leaf `1439` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1439.ctxC.D := hx
  have hsrc : (pnodes ⟨(37464296787603 : Int), 499999999999⟩ ⟨(74928593575207 : Int), 999999999999⟩ ⟨(61730186151161 : Int), 999999999999⟩ ⟨(86127651704083 : Int), 999999999999⟩).map PNode6.src = C549NLI1439.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1439.c549Cert C549NLI1439.ctxC
      C549NLI1439.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1439.c549Cert C549NLI1439.ctxC
      C549NLI1439.sStepC C549NLI1439.preC C549NLI1439.hstepC
      C549NLI1439.c549Check
      (hpre610_of_preC C549NLI1439.piLit C549NLI1439.preC fun _ => rfl)
      C549NLI1439.piSJet rfl (fun _ _ => rfl) ⟨(37464296787603 : Int), 499999999999⟩ ⟨(74928593575207 : Int), 999999999999⟩ ⟨(61730186151161 : Int), 999999999999⟩ ⟨(86127651704083 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1439.leaf_pos x hmem

/-- Leaf `1440` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1440.ctxC.D := hx
  have hsrc : (pnodes ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57802493222023 : Int), 999999999999⟩ ⟨(79309910862767 : Int), 999999999999⟩).map PNode6.src = C549NLI1440.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1440.c549Cert C549NLI1440.ctxC
      C549NLI1440.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1440.c549Cert C549NLI1440.ctxC
      C549NLI1440.sStepC C549NLI1440.preC C549NLI1440.hstepC
      C549NLI1440.c549Check
      (hpre610_of_preC C549NLI1440.piLit C549NLI1440.preC fun _ => rfl)
      C549NLI1440.piSJet rfl (fun _ _ => rfl) ⟨(34697244457849 : Int), 499999999999⟩ ⟨(69394488915699 : Int), 999999999999⟩ ⟨(57802493222023 : Int), 999999999999⟩ ⟨(79309910862767 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1440.leaf_pos x hmem

/-- Leaf `1441` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1441.ctxC.D := hx
  have hsrc : (pnodes ⟨(17456020116421 : Int), 249999999999⟩ ⟨(13964816093137 : Int), 199999999999⟩ ⟨(11596406076629 : Int), 199999999999⟩ ⟨(79930523446333 : Int), 999999999999⟩).map PNode6.src = C549NLI1441.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1441.c549Cert C549NLI1441.ctxC
      C549NLI1441.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1441.c549Cert C549NLI1441.ctxC
      C549NLI1441.sStepC C549NLI1441.preC C549NLI1441.hstepC
      C549NLI1441.c549Check
      (hpre610_of_preC C549NLI1441.piLit C549NLI1441.preC fun _ => rfl)
      C549NLI1441.piSJet rfl (fun _ _ => rfl) ⟨(17456020116421 : Int), 249999999999⟩ ⟨(13964816093137 : Int), 199999999999⟩ ⟨(11596406076629 : Int), 199999999999⟩ ⟨(79930523446333 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1441.leaf_pos x hmem

/-- Leaf `1442` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1442.ctxC.D := hx
  have hsrc : (pnodes ⟨(18219824943639 : Int), 249999999999⟩ ⟨(72879299774557 : Int), 999999999999⟩ ⟨(11931902395669 : Int), 199999999999⟩ ⟨(84044793424489 : Int), 999999999999⟩).map PNode6.src = C549NLI1442.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1442.c549Cert C549NLI1442.ctxC
      C549NLI1442.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1442.c549Cert C549NLI1442.ctxC
      C549NLI1442.sStepC C549NLI1442.preC C549NLI1442.hstepC
      C549NLI1442.c549Check
      (hpre610_of_preC C549NLI1442.piLit C549NLI1442.preC fun _ => rfl)
      C549NLI1442.piSJet rfl (fun _ _ => rfl) ⟨(18219824943639 : Int), 249999999999⟩ ⟨(72879299774557 : Int), 999999999999⟩ ⟨(11931902395669 : Int), 199999999999⟩ ⟨(84044793424489 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1442.leaf_pos x hmem

/-- Leaf `1443` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1443.ctxC.D := hx
  have hsrc : (pnodes ⟨(36384575441367 : Int), 499999999999⟩ ⟨(14553830176547 : Int), 199999999999⟩ ⟨(59539345516887 : Int), 999999999999⟩ ⟨(16787811025633 : Int), 199999999999⟩).map PNode6.src = C549NLI1443.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1443.c549Cert C549NLI1443.ctxC
      C549NLI1443.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1443.c549Cert C549NLI1443.ctxC
      C549NLI1443.sStepC C549NLI1443.preC C549NLI1443.hstepC
      C549NLI1443.c549Check
      (hpre610_of_preC C549NLI1443.piLit C549NLI1443.preC fun _ => rfl)
      C549NLI1443.piSJet rfl (fun _ _ => rfl) ⟨(36384575441367 : Int), 499999999999⟩ ⟨(14553830176547 : Int), 199999999999⟩ ⟨(59539345516887 : Int), 999999999999⟩ ⟨(16787811025633 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1443.leaf_pos x hmem

/-- Leaf `1444` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1444.ctxC.D := hx
  have hsrc : (pnodes ⟨(76026437161551 : Int), 999999999999⟩ ⟨(4751652322597 : Int), 62499999999⟩ ⟨(62701296359269 : Int), 999999999999⟩ ⟨(17468355079773 : Int), 199999999999⟩).map PNode6.src = C549NLI1444.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1444.c549Cert C549NLI1444.ctxC
      C549NLI1444.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1444.c549Cert C549NLI1444.ctxC
      C549NLI1444.sStepC C549NLI1444.preC C549NLI1444.hstepC
      C549NLI1444.c549Check
      (hpre610_of_preC C549NLI1444.piLit C549NLI1444.preC fun _ => rfl)
      C549NLI1444.piSJet rfl (fun _ _ => rfl) ⟨(76026437161551 : Int), 999999999999⟩ ⟨(4751652322597 : Int), 62499999999⟩ ⟨(62701296359269 : Int), 999999999999⟩ ⟨(17468355079773 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1444.leaf_pos x hmem

/-- Leaf `1445` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1445.ctxC.D := hx
  have hsrc : (pnodes ⟨(720668663139 : Int), 9999999999⟩ ⟨(72066866313901 : Int), 999999999999⟩ ⟨(922524893769 : Int), 15624999999⟩ ⟨(83074404679621 : Int), 999999999999⟩).map PNode6.src = C549NLI1445.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1445.c549Cert C549NLI1445.ctxC
      C549NLI1445.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1445.c549Cert C549NLI1445.ctxC
      C549NLI1445.sStepC C549NLI1445.preC C549NLI1445.hstepC
      C549NLI1445.c549Check
      (hpre610_of_preC C549NLI1445.piLit C549NLI1445.preC fun _ => rfl)
      C549NLI1445.piSJet rfl (fun _ _ => rfl) ⟨(720668663139 : Int), 9999999999⟩ ⟨(72066866313901 : Int), 999999999999⟩ ⟨(922524893769 : Int), 15624999999⟩ ⟨(83074404679621 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1445.leaf_pos x hmem

/-- Leaf `1446` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1446.ctxC.D := hx
  have hsrc : (pnodes ⟨(75056054429771 : Int), 999999999999⟩ ⟨(18764013607443 : Int), 249999999999⟩ ⟨(61897171736073 : Int), 999999999999⟩ ⟨(43114854586919 : Int), 499999999999⟩).map PNode6.src = C549NLI1446.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1446.c549Cert C549NLI1446.ctxC
      C549NLI1446.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1446.c549Cert C549NLI1446.ctxC
      C549NLI1446.sStepC C549NLI1446.preC C549NLI1446.hstepC
      C549NLI1446.c549Check
      (hpre610_of_preC C549NLI1446.piLit C549NLI1446.preC fun _ => rfl)
      C549NLI1446.piSJet rfl (fun _ _ => rfl) ⟨(75056054429771 : Int), 999999999999⟩ ⟨(18764013607443 : Int), 249999999999⟩ ⟨(61897171736073 : Int), 999999999999⟩ ⟨(43114854586919 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1446.leaf_pos x hmem

/-- Leaf `1447` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1447.ctxC.D := hx
  have hsrc : (pnodes ⟨(74913783794577 : Int), 999999999999⟩ ⟨(37456891897289 : Int), 499999999999⟩ ⟨(61731151748743 : Int), 999999999999⟩ ⟨(86101189937277 : Int), 999999999999⟩).map PNode6.src = C549NLI1447.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1447.c549Cert C549NLI1447.ctxC
      C549NLI1447.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1447.c549Cert C549NLI1447.ctxC
      C549NLI1447.sStepC C549NLI1447.preC C549NLI1447.hstepC
      C549NLI1447.c549Check
      (hpre610_of_preC C549NLI1447.piLit C549NLI1447.preC fun _ => rfl)
      C549NLI1447.piSJet rfl (fun _ _ => rfl) ⟨(74913783794577 : Int), 999999999999⟩ ⟨(37456891897289 : Int), 499999999999⟩ ⟨(61731151748743 : Int), 999999999999⟩ ⟨(86101189937277 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1447.leaf_pos x hmem

/-- Leaf `1448` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1448.ctxC.D := hx
  have hsrc : (pnodes ⟨(78016050843723 : Int), 999999999999⟩ ⟨(19504012710931 : Int), 249999999999⟩ ⟨(8091663980619 : Int), 124999999999⟩ ⟨(89345434780323 : Int), 999999999999⟩).map PNode6.src = C549NLI1448.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1448.c549Cert C549NLI1448.ctxC
      C549NLI1448.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1448.c549Cert C549NLI1448.ctxC
      C549NLI1448.sStepC C549NLI1448.preC C549NLI1448.hstepC
      C549NLI1448.c549Check
      (hpre610_of_preC C549NLI1448.piLit C549NLI1448.preC fun _ => rfl)
      C549NLI1448.piSJet rfl (fun _ _ => rfl) ⟨(78016050843723 : Int), 999999999999⟩ ⟨(19504012710931 : Int), 249999999999⟩ ⟨(8091663980619 : Int), 124999999999⟩ ⟨(89345434780323 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1448.leaf_pos x hmem

/-- Leaf `1449` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1449.ctxC.D := hx
  have hsrc : (pnodes ⟨(14581948568151 : Int), 199999999999⟩ ⟨(18227435710189 : Int), 249999999999⟩ ⟨(7466732363923 : Int), 124999999999⟩ ⟨(84044793424489 : Int), 999999999999⟩).map PNode6.src = C549NLI1449.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1449.c549Cert C549NLI1449.ctxC
      C549NLI1449.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1449.c549Cert C549NLI1449.ctxC
      C549NLI1449.sStepC C549NLI1449.preC C549NLI1449.hstepC
      C549NLI1449.c549Check
      (hpre610_of_preC C549NLI1449.piLit C549NLI1449.preC fun _ => rfl)
      C549NLI1449.piSJet rfl (fun _ _ => rfl) ⟨(14581948568151 : Int), 199999999999⟩ ⟨(18227435710189 : Int), 249999999999⟩ ⟨(7466732363923 : Int), 124999999999⟩ ⟨(84044793424489 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1449.leaf_pos x hmem

/-- Leaf `1450` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1450.ctxC.D := hx
  have hsrc : (pnodes ⟨(76122914115331 : Int), 999999999999⟩ ⟨(19030728528833 : Int), 249999999999⟩ ⟨(15703228409963 : Int), 249999999999⟩ ⟨(87429594456871 : Int), 999999999999⟩).map PNode6.src = C549NLI1450.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1450.c549Cert C549NLI1450.ctxC
      C549NLI1450.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1450.c549Cert C549NLI1450.ctxC
      C549NLI1450.sStepC C549NLI1450.preC C549NLI1450.hstepC
      C549NLI1450.c549Check
      (hpre610_of_preC C549NLI1450.piLit C549NLI1450.preC fun _ => rfl)
      C549NLI1450.piSJet rfl (fun _ _ => rfl) ⟨(76122914115331 : Int), 999999999999⟩ ⟨(19030728528833 : Int), 249999999999⟩ ⟨(15703228409963 : Int), 249999999999⟩ ⟨(87429594456871 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1450.leaf_pos x hmem

/-- Leaf `1451` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1451.ctxC.D := hx
  have hsrc : (pnodes ⟨(38020515120843 : Int), 499999999999⟩ ⟨(76041030241687 : Int), 999999999999⟩ ⟨(501893428089 : Int), 7999999999⟩ ⟨(17468355079773 : Int), 199999999999⟩).map PNode6.src = C549NLI1451.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1451.c549Cert C549NLI1451.ctxC
      C549NLI1451.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1451.c549Cert C549NLI1451.ctxC
      C549NLI1451.sStepC C549NLI1451.preC C549NLI1451.hstepC
      C549NLI1451.c549Check
      (hpre610_of_preC C549NLI1451.piLit C549NLI1451.preC fun _ => rfl)
      C549NLI1451.piSJet rfl (fun _ _ => rfl) ⟨(38020515120843 : Int), 499999999999⟩ ⟨(76041030241687 : Int), 999999999999⟩ ⟨(501893428089 : Int), 7999999999⟩ ⟨(17468355079773 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1451.leaf_pos x hmem

/-- Leaf `1452` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1452.ctxC.D := hx
  have hsrc : (pnodes ⟨(79345805390661 : Int), 999999999999⟩ ⟨(39672902695331 : Int), 499999999999⟩ ⟨(65924264575583 : Int), 999999999999⟩ ⟨(90804763125917 : Int), 999999999999⟩).map PNode6.src = C549NLI1452.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1452.c549Cert C549NLI1452.ctxC
      C549NLI1452.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1452.c549Cert C549NLI1452.ctxC
      C549NLI1452.sStepC C549NLI1452.preC C549NLI1452.hstepC
      C549NLI1452.c549Check
      (hpre610_of_preC C549NLI1452.piLit C549NLI1452.preC fun _ => rfl)
      C549NLI1452.piSJet rfl (fun _ _ => rfl) ⟨(79345805390661 : Int), 999999999999⟩ ⟨(39672902695331 : Int), 499999999999⟩ ⟨(65924264575583 : Int), 999999999999⟩ ⟨(90804763125917 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1452.leaf_pos x hmem

/-- Leaf `1453` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1453.ctxC.D := hx
  have hsrc : (pnodes ⟨(74570260527971 : Int), 999999999999⟩ ⟨(18642565131993 : Int), 249999999999⟩ ⟨(61022782691211 : Int), 999999999999⟩ ⟨(86009694238733 : Int), 999999999999⟩).map PNode6.src = C549NLI1453.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1453.c549Cert C549NLI1453.ctxC
      C549NLI1453.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1453.c549Cert C549NLI1453.ctxC
      C549NLI1453.sStepC C549NLI1453.preC C549NLI1453.hstepC
      C549NLI1453.c549Check
      (hpre610_of_preC C549NLI1453.piLit C549NLI1453.preC fun _ => rfl)
      C549NLI1453.piSJet rfl (fun _ _ => rfl) ⟨(74570260527971 : Int), 999999999999⟩ ⟨(18642565131993 : Int), 249999999999⟩ ⟨(61022782691211 : Int), 999999999999⟩ ⟨(86009694238733 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1453.leaf_pos x hmem

/-- Leaf `1454` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1454.ctxC.D := hx
  have hsrc : (pnodes ⟨(243102519193 : Int), 3124999999⟩ ⟨(77792806141761 : Int), 999999999999⟩ ⟨(12828206740681 : Int), 199999999999⟩ ⟨(22345817799811 : Int), 249999999999⟩).map PNode6.src = C549NLI1454.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1454.c549Cert C549NLI1454.ctxC
      C549NLI1454.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1454.c549Cert C549NLI1454.ctxC
      C549NLI1454.sStepC C549NLI1454.preC C549NLI1454.hstepC
      C549NLI1454.c549Check
      (hpre610_of_preC C549NLI1454.piLit C549NLI1454.preC fun _ => rfl)
      C549NLI1454.piSJet rfl (fun _ _ => rfl) ⟨(243102519193 : Int), 3124999999⟩ ⟨(77792806141761 : Int), 999999999999⟩ ⟨(12828206740681 : Int), 199999999999⟩ ⟨(22345817799811 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1454.leaf_pos x hmem

/-- Leaf `1455` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1455.ctxC.D := hx
  have hsrc : (pnodes ⟨(19333963853953 : Int), 249999999999⟩ ⟨(77335855415813 : Int), 999999999999⟩ ⟨(15898207242529 : Int), 249999999999⟩ ⟨(44490507890359 : Int), 499999999999⟩).map PNode6.src = C549NLI1455.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1455.c549Cert C549NLI1455.ctxC
      C549NLI1455.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1455.c549Cert C549NLI1455.ctxC
      C549NLI1455.sStepC C549NLI1455.preC C549NLI1455.hstepC
      C549NLI1455.c549Check
      (hpre610_of_preC C549NLI1455.piLit C549NLI1455.preC fun _ => rfl)
      C549NLI1455.piSJet rfl (fun _ _ => rfl) ⟨(19333963853953 : Int), 249999999999⟩ ⟨(77335855415813 : Int), 999999999999⟩ ⟨(15898207242529 : Int), 249999999999⟩ ⟨(44490507890359 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1455.leaf_pos x hmem

/-- Leaf `1456` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1456.ctxC.D := hx
  have hsrc : (pnodes ⟨(2521432649271 : Int), 31249999999⟩ ⟨(80685844776673 : Int), 999999999999⟩ ⟨(66866218024679 : Int), 999999999999⟩ ⟨(2889454151679 : Int), 31249999999⟩).map PNode6.src = C549NLI1456.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1456.c549Cert C549NLI1456.ctxC
      C549NLI1456.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1456.c549Cert C549NLI1456.ctxC
      C549NLI1456.sStepC C549NLI1456.preC C549NLI1456.hstepC
      C549NLI1456.c549Check
      (hpre610_of_preC C549NLI1456.piLit C549NLI1456.preC fun _ => rfl)
      C549NLI1456.piSJet rfl (fun _ _ => rfl) ⟨(2521432649271 : Int), 31249999999⟩ ⟨(80685844776673 : Int), 999999999999⟩ ⟨(66866218024679 : Int), 999999999999⟩ ⟨(2889454151679 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1456.leaf_pos x hmem

/-- Leaf `1457` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1457.ctxC.D := hx
  have hsrc : (pnodes ⟨(37736091014897 : Int), 499999999999⟩ ⟨(15094436405959 : Int), 199999999999⟩ ⟨(12358202584051 : Int), 199999999999⟩ ⟨(8702856567223 : Int), 99999999999⟩).map PNode6.src = C549NLI1457.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1457.c549Cert C549NLI1457.ctxC
      C549NLI1457.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1457.c549Cert C549NLI1457.ctxC
      C549NLI1457.sStepC C549NLI1457.preC C549NLI1457.hstepC
      C549NLI1457.c549Check
      (hpre610_of_preC C549NLI1457.piLit C549NLI1457.preC fun _ => rfl)
      C549NLI1457.piSJet rfl (fun _ _ => rfl) ⟨(37736091014897 : Int), 499999999999⟩ ⟨(15094436405959 : Int), 199999999999⟩ ⟨(12358202584051 : Int), 199999999999⟩ ⟨(8702856567223 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1457.leaf_pos x hmem

/-- Leaf `1458` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1458.ctxC.D := hx
  have hsrc : (pnodes ⟨(78870185453157 : Int), 999999999999⟩ ⟨(39435092726579 : Int), 499999999999⟩ ⟨(16268731860651 : Int), 249999999999⟩ ⟨(22647110915593 : Int), 249999999999⟩).map PNode6.src = C549NLI1458.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1458.c549Cert C549NLI1458.ctxC
      C549NLI1458.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1458.c549Cert C549NLI1458.ctxC
      C549NLI1458.sStepC C549NLI1458.preC C549NLI1458.hstepC
      C549NLI1458.c549Check
      (hpre610_of_preC C549NLI1458.piLit C549NLI1458.preC fun _ => rfl)
      C549NLI1458.piSJet rfl (fun _ _ => rfl) ⟨(78870185453157 : Int), 999999999999⟩ ⟨(39435092726579 : Int), 499999999999⟩ ⟨(16268731860651 : Int), 249999999999⟩ ⟨(22647110915593 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1458.leaf_pos x hmem

/-- Leaf `1459` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1459.ctxC.D := hx
  have hsrc : (pnodes ⟨(7860731980559 : Int), 99999999999⟩ ⟨(78607319805591 : Int), 999999999999⟩ ⟨(16189074448283 : Int), 249999999999⟩ ⟨(9035952274201 : Int), 99999999999⟩).map PNode6.src = C549NLI1459.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1459.c549Cert C549NLI1459.ctxC
      C549NLI1459.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1459.c549Cert C549NLI1459.ctxC
      C549NLI1459.sStepC C549NLI1459.preC C549NLI1459.hstepC
      C549NLI1459.c549Check
      (hpre610_of_preC C549NLI1459.piLit C549NLI1459.preC fun _ => rfl)
      C549NLI1459.piSJet rfl (fun _ _ => rfl) ⟨(7860731980559 : Int), 99999999999⟩ ⟨(78607319805591 : Int), 999999999999⟩ ⟨(16189074448283 : Int), 249999999999⟩ ⟨(9035952274201 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1459.leaf_pos x hmem

/-- Leaf `1460` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1460.ctxC.D := hx
  have hsrc : (pnodes ⟨(82109321653057 : Int), 999999999999⟩ ⟨(41054660826529 : Int), 499999999999⟩ ⟨(68167919442581 : Int), 999999999999⟩ ⟨(94005404969717 : Int), 999999999999⟩).map PNode6.src = C549NLI1460.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1460.c549Cert C549NLI1460.ctxC
      C549NLI1460.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1460.c549Cert C549NLI1460.ctxC
      C549NLI1460.sStepC C549NLI1460.preC C549NLI1460.hstepC
      C549NLI1460.c549Check
      (hpre610_of_preC C549NLI1460.piLit C549NLI1460.preC fun _ => rfl)
      C549NLI1460.piSJet rfl (fun _ _ => rfl) ⟨(82109321653057 : Int), 999999999999⟩ ⟨(41054660826529 : Int), 499999999999⟩ ⟨(68167919442581 : Int), 999999999999⟩ ⟨(94005404969717 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1460.leaf_pos x hmem

/-- Leaf `1461` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1461.ctxC.D := hx
  have hsrc : (pnodes ⟨(15549081008703 : Int), 199999999999⟩ ⟨(19436351260879 : Int), 249999999999⟩ ⟨(64145680091399 : Int), 999999999999⟩ ⟨(44648705850149 : Int), 499999999999⟩).map PNode6.src = C549NLI1461.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1461.c549Cert C549NLI1461.ctxC
      C549NLI1461.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1461.c549Cert C549NLI1461.ctxC
      C549NLI1461.sStepC C549NLI1461.preC C549NLI1461.hstepC
      C549NLI1461.c549Check
      (hpre610_of_preC C549NLI1461.piLit C549NLI1461.preC fun _ => rfl)
      C549NLI1461.piSJet rfl (fun _ _ => rfl) ⟨(15549081008703 : Int), 199999999999⟩ ⟨(19436351260879 : Int), 249999999999⟩ ⟨(64145680091399 : Int), 999999999999⟩ ⟨(44648705850149 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1461.leaf_pos x hmem

/-- Leaf `1462` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1462.ctxC.D := hx
  have hsrc : (pnodes ⟨(81008506374459 : Int), 999999999999⟩ ⟨(4050425318723 : Int), 49999999999⟩ ⟨(67292085156073 : Int), 999999999999⟩ ⟨(92717482091511 : Int), 999999999999⟩).map PNode6.src = C549NLI1462.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1462.c549Cert C549NLI1462.ctxC
      C549NLI1462.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1462.c549Cert C549NLI1462.ctxC
      C549NLI1462.sStepC C549NLI1462.preC C549NLI1462.hstepC
      C549NLI1462.c549Check
      (hpre610_of_preC C549NLI1462.piLit C549NLI1462.preC fun _ => rfl)
      C549NLI1462.piSJet rfl (fun _ _ => rfl) ⟨(81008506374459 : Int), 999999999999⟩ ⟨(4050425318723 : Int), 49999999999⟩ ⟨(67292085156073 : Int), 999999999999⟩ ⟨(92717482091511 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1462.leaf_pos x hmem

/-- Leaf `1463` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1463.ctxC.D := hx
  have hsrc : (pnodes ⟨(16487762720649 : Int), 199999999999⟩ ⟨(41219406801623 : Int), 499999999999⟩ ⟨(65417328311061 : Int), 999999999999⟩ ⟨(48251655757249 : Int), 499999999999⟩).map PNode6.src = C549NLI1463.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1463.c549Cert C549NLI1463.ctxC
      C549NLI1463.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1463.c549Cert C549NLI1463.ctxC
      C549NLI1463.sStepC C549NLI1463.preC C549NLI1463.hstepC
      C549NLI1463.c549Check
      (hpre610_of_preC C549NLI1463.piLit C549NLI1463.preC fun _ => rfl)
      C549NLI1463.piSJet rfl (fun _ _ => rfl) ⟨(16487762720649 : Int), 199999999999⟩ ⟨(41219406801623 : Int), 499999999999⟩ ⟨(65417328311061 : Int), 999999999999⟩ ⟨(48251655757249 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1463.leaf_pos x hmem

/-- Leaf `1464` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1464.ctxC.D := hx
  have hsrc : (pnodes ⟨(9864613869981 : Int), 124999999999⟩ ⟨(78916910959849 : Int), 999999999999⟩ ⟨(13037807729351 : Int), 199999999999⟩ ⟨(45293892831157 : Int), 499999999999⟩).map PNode6.src = C549NLI1464.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1464.c549Cert C549NLI1464.ctxC
      C549NLI1464.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1464.c549Cert C549NLI1464.ctxC
      C549NLI1464.sStepC C549NLI1464.preC C549NLI1464.hstepC
      C549NLI1464.c549Check
      (hpre610_of_preC C549NLI1464.piLit C549NLI1464.preC fun _ => rfl)
      C549NLI1464.piSJet rfl (fun _ _ => rfl) ⟨(9864613869981 : Int), 124999999999⟩ ⟨(78916910959849 : Int), 999999999999⟩ ⟨(13037807729351 : Int), 199999999999⟩ ⟨(45293892831157 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1464.leaf_pos x hmem

/-- Leaf `1465` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1465.ctxC.D := hx
  have hsrc : (pnodes ⟨(82366759176959 : Int), 999999999999⟩ ⟨(64349030607 : Int), 781249999⟩ ⟨(13702800604479 : Int), 199999999999⟩ ⟨(94204020213989 : Int), 999999999999⟩).map PNode6.src = C549NLI1465.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1465.c549Cert C549NLI1465.ctxC
      C549NLI1465.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1465.c549Cert C549NLI1465.ctxC
      C549NLI1465.sStepC C549NLI1465.preC C549NLI1465.hstepC
      C549NLI1465.c549Check
      (hpre610_of_preC C549NLI1465.piLit C549NLI1465.preC fun _ => rfl)
      C549NLI1465.piSJet rfl (fun _ _ => rfl) ⟨(82366759176959 : Int), 999999999999⟩ ⟨(64349030607 : Int), 781249999⟩ ⟨(13702800604479 : Int), 199999999999⟩ ⟨(94204020213989 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1465.leaf_pos x hmem

/-- Leaf `1466` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1466.ctxC.D := hx
  have hsrc : (pnodes ⟨(42002709517159 : Int), 499999999999⟩ ⟨(84005419034319 : Int), 999999999999⟩ ⟨(66763913188947 : Int), 999999999999⟩ ⟨(98266987080919 : Int), 999999999999⟩).map PNode6.src = C549NLI1466.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1466.c549Cert C549NLI1466.ctxC
      C549NLI1466.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1466.c549Cert C549NLI1466.ctxC
      C549NLI1466.sStepC C549NLI1466.preC C549NLI1466.hstepC
      C549NLI1466.c549Check
      (hpre610_of_preC C549NLI1466.piLit C549NLI1466.preC fun _ => rfl)
      C549NLI1466.piSJet rfl (fun _ _ => rfl) ⟨(42002709517159 : Int), 499999999999⟩ ⟨(84005419034319 : Int), 999999999999⟩ ⟨(66763913188947 : Int), 999999999999⟩ ⟨(98266987080919 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1466.leaf_pos x hmem

/-- Leaf `1467` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1467.ctxC.D := hx
  have hsrc : (pnodes ⟨(70936020200203 : Int), 999999999999⟩ ⟨(17734005050051 : Int), 249999999999⟩ ⟨(28592792843007 : Int), 499999999999⟩ ⟨(20605895262999 : Int), 249999999999⟩).map PNode6.src = C549NLI1467.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1467.c549Cert C549NLI1467.ctxC
      C549NLI1467.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1467.c549Cert C549NLI1467.ctxC
      C549NLI1467.sStepC C549NLI1467.preC C549NLI1467.hstepC
      C549NLI1467.c549Check
      (hpre610_of_preC C549NLI1467.piLit C549NLI1467.preC fun _ => rfl)
      C549NLI1467.piSJet rfl (fun _ _ => rfl) ⟨(70936020200203 : Int), 999999999999⟩ ⟨(17734005050051 : Int), 249999999999⟩ ⟨(28592792843007 : Int), 499999999999⟩ ⟨(20605895262999 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1467.leaf_pos x hmem

/-- Leaf `1468` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1468.ctxC.D := hx
  have hsrc : (pnodes ⟨(72383561563139 : Int), 999999999999⟩ ⟨(3619178078157 : Int), 49999999999⟩ ⟨(14596957296253 : Int), 249999999999⟩ ⟨(84081040503739 : Int), 999999999999⟩).map PNode6.src = C549NLI1468.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1468.c549Cert C549NLI1468.ctxC
      C549NLI1468.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1468.c549Cert C549NLI1468.ctxC
      C549NLI1468.sStepC C549NLI1468.preC C549NLI1468.hstepC
      C549NLI1468.c549Check
      (hpre610_of_preC C549NLI1468.piLit C549NLI1468.preC fun _ => rfl)
      C549NLI1468.piSJet rfl (fun _ _ => rfl) ⟨(72383561563139 : Int), 999999999999⟩ ⟨(3619178078157 : Int), 49999999999⟩ ⟨(14596957296253 : Int), 249999999999⟩ ⟨(84081040503739 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1468.leaf_pos x hmem

/-- Leaf `1469` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1469.ctxC.D := hx
  have hsrc : (pnodes ⟨(36727841785043 : Int), 499999999999⟩ ⟨(73455683570087 : Int), 999999999999⟩ ⟨(59580750954721 : Int), 999999999999⟩ ⟨(2659301374783 : Int), 31249999999⟩).map PNode6.src = C549NLI1469.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1469.c549Cert C549NLI1469.ctxC
      C549NLI1469.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1469.c549Cert C549NLI1469.ctxC
      C549NLI1469.sStepC C549NLI1469.preC C549NLI1469.hstepC
      C549NLI1469.c549Check
      (hpre610_of_preC C549NLI1469.piLit C549NLI1469.preC fun _ => rfl)
      C549NLI1469.piSJet rfl (fun _ _ => rfl) ⟨(36727841785043 : Int), 499999999999⟩ ⟨(73455683570087 : Int), 999999999999⟩ ⟨(59580750954721 : Int), 999999999999⟩ ⟨(2659301374783 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1469.leaf_pos x hmem

/-- Leaf `1470` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1470.ctxC.D := hx
  have hsrc : (pnodes ⟨(1502303276641 : Int), 19999999999⟩ ⟨(75115163832051 : Int), 999999999999⟩ ⟨(15255537518233 : Int), 249999999999⟩ ⟨(17390655968661 : Int), 199999999999⟩).map PNode6.src = C549NLI1470.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1470.c549Cert C549NLI1470.ctxC
      C549NLI1470.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1470.c549Cert C549NLI1470.ctxC
      C549NLI1470.sStepC C549NLI1470.preC C549NLI1470.hstepC
      C549NLI1470.c549Check
      (hpre610_of_preC C549NLI1470.piLit C549NLI1470.preC fun _ => rfl)
      C549NLI1470.piSJet rfl (fun _ _ => rfl) ⟨(1502303276641 : Int), 19999999999⟩ ⟨(75115163832051 : Int), 999999999999⟩ ⟨(15255537518233 : Int), 249999999999⟩ ⟨(17390655968661 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1470.leaf_pos x hmem

/-- Leaf `1471` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1471.ctxC.D := hx
  have hsrc : (pnodes ⟨(7221770583497 : Int), 99999999999⟩ ⟨(72217705834971 : Int), 999999999999⟩ ⟨(7285928107771 : Int), 124999999999⟩ ⟨(20966297621227 : Int), 249999999999⟩).map PNode6.src = C549NLI1471.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1471.c549Cert C549NLI1471.ctxC
      C549NLI1471.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1471.c549Cert C549NLI1471.ctxC
      C549NLI1471.sStepC C549NLI1471.preC C549NLI1471.hstepC
      C549NLI1471.c549Check
      (hpre610_of_preC C549NLI1471.piLit C549NLI1471.preC fun _ => rfl)
      C549NLI1471.piSJet rfl (fun _ _ => rfl) ⟨(7221770583497 : Int), 99999999999⟩ ⟨(72217705834971 : Int), 999999999999⟩ ⟨(7285928107771 : Int), 124999999999⟩ ⟨(20966297621227 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1471.leaf_pos x hmem

/-- Leaf `1472` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1472.ctxC.D := hx
  have hsrc : (pnodes ⟨(9226856713901 : Int), 124999999999⟩ ⟨(73814853711209 : Int), 999999999999⟩ ⟨(14913129432879 : Int), 249999999999⟩ ⟨(42833521875703 : Int), 499999999999⟩).map PNode6.src = C549NLI1472.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1472.c549Cert C549NLI1472.ctxC
      C549NLI1472.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1472.c549Cert C549NLI1472.ctxC
      C549NLI1472.sStepC C549NLI1472.preC C549NLI1472.hstepC
      C549NLI1472.c549Check
      (hpre610_of_preC C549NLI1472.piLit C549NLI1472.preC fun _ => rfl)
      C549NLI1472.piSJet rfl (fun _ _ => rfl) ⟨(9226856713901 : Int), 124999999999⟩ ⟨(73814853711209 : Int), 999999999999⟩ ⟨(14913129432879 : Int), 249999999999⟩ ⟨(42833521875703 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1472.leaf_pos x hmem

/-- Leaf `1473` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1473.ctxC.D := hx
  have hsrc : (pnodes ⟨(74984952853841 : Int), 999999999999⟩ ⟨(37492476426921 : Int), 499999999999⟩ ⟨(30471659039247 : Int), 499999999999⟩ ⟨(86783629162239 : Int), 999999999999⟩).map PNode6.src = C549NLI1473.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1473.c549Cert C549NLI1473.ctxC
      C549NLI1473.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1473.c549Cert C549NLI1473.ctxC
      C549NLI1473.sStepC C549NLI1473.preC C549NLI1473.hstepC
      C549NLI1473.c549Check
      (hpre610_of_preC C549NLI1473.piLit C549NLI1473.preC fun _ => rfl)
      C549NLI1473.piSJet rfl (fun _ _ => rfl) ⟨(74984952853841 : Int), 999999999999⟩ ⟨(37492476426921 : Int), 499999999999⟩ ⟨(30471659039247 : Int), 499999999999⟩ ⟨(86783629162239 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1473.leaf_pos x hmem

/-- Leaf `1474` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1474.ctxC.D := hx
  have hsrc : (pnodes ⟨(4798709182263 : Int), 62499999999⟩ ⟨(76779346916209 : Int), 999999999999⟩ ⟨(2502390047797 : Int), 39999999999⟩ ⟨(88749162002737 : Int), 999999999999⟩).map PNode6.src = C549NLI1474.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1474.c549Cert C549NLI1474.ctxC
      C549NLI1474.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1474.c549Cert C549NLI1474.ctxC
      C549NLI1474.sStepC C549NLI1474.preC C549NLI1474.hstepC
      C549NLI1474.c549Check
      (hpre610_of_preC C549NLI1474.piLit C549NLI1474.preC fun _ => rfl)
      C549NLI1474.piSJet rfl (fun _ _ => rfl) ⟨(4798709182263 : Int), 62499999999⟩ ⟨(76779346916209 : Int), 999999999999⟩ ⟨(2502390047797 : Int), 39999999999⟩ ⟨(88749162002737 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1474.leaf_pos x hmem

/-- Leaf `1475` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1475.ctxC.D := hx
  have hsrc : (pnodes ⟨(36727841785043 : Int), 499999999999⟩ ⟨(73455683570087 : Int), 999999999999⟩ ⟨(59569937863033 : Int), 999999999999⟩ ⟨(42552606854609 : Int), 499999999999⟩).map PNode6.src = C549NLI1475.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1475.c549Cert C549NLI1475.ctxC
      C549NLI1475.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1475.c549Cert C549NLI1475.ctxC
      C549NLI1475.sStepC C549NLI1475.preC C549NLI1475.hstepC
      C549NLI1475.c549Check
      (hpre610_of_preC C549NLI1475.piLit C549NLI1475.preC fun _ => rfl)
      C549NLI1475.piSJet rfl (fun _ _ => rfl) ⟨(36727841785043 : Int), 499999999999⟩ ⟨(73455683570087 : Int), 999999999999⟩ ⟨(59569937863033 : Int), 999999999999⟩ ⟨(42552606854609 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1475.leaf_pos x hmem

/-- Leaf `1476` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1476.ctxC.D := hx
  have hsrc : (pnodes ⟨(37405016619621 : Int), 499999999999⟩ ⟨(74810033239243 : Int), 999999999999⟩ ⟨(30300444759131 : Int), 499999999999⟩ ⟨(21680368908457 : Int), 249999999999⟩).map PNode6.src = C549NLI1476.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1476.c549Cert C549NLI1476.ctxC
      C549NLI1476.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1476.c549Cert C549NLI1476.ctxC
      C549NLI1476.sStepC C549NLI1476.preC C549NLI1476.hstepC
      C549NLI1476.c549Check
      (hpre610_of_preC C549NLI1476.piLit C549NLI1476.preC fun _ => rfl)
      C549NLI1476.piSJet rfl (fun _ _ => rfl) ⟨(37405016619621 : Int), 499999999999⟩ ⟨(74810033239243 : Int), 999999999999⟩ ⟨(30300444759131 : Int), 499999999999⟩ ⟨(21680368908457 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1476.leaf_pos x hmem

/-- Leaf `1477` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1477.ctxC.D := hx
  have hsrc : (pnodes ⟨(38510542779799 : Int), 499999999999⟩ ⟨(77021085559599 : Int), 999999999999⟩ ⟨(60888128252359 : Int), 999999999999⟩ ⟨(90316837187107 : Int), 999999999999⟩).map PNode6.src = C549NLI1477.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1477.c549Cert C549NLI1477.ctxC
      C549NLI1477.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1477.c549Cert C549NLI1477.ctxC
      C549NLI1477.sStepC C549NLI1477.preC C549NLI1477.hstepC
      C549NLI1477.c549Check
      (hpre610_of_preC C549NLI1477.piLit C549NLI1477.preC fun _ => rfl)
      C549NLI1477.piSJet rfl (fun _ _ => rfl) ⟨(38510542779799 : Int), 499999999999⟩ ⟨(77021085559599 : Int), 999999999999⟩ ⟨(60888128252359 : Int), 999999999999⟩ ⟨(90316837187107 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1477.leaf_pos x hmem

/-- Leaf `1478` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1478.ctxC.D := hx
  have hsrc : (pnodes ⟨(74984952853841 : Int), 999999999999⟩ ⟨(37492476426921 : Int), 499999999999⟩ ⟨(30474593115547 : Int), 499999999999⟩ ⟨(17355901597731 : Int), 199999999999⟩).map PNode6.src = C549NLI1478.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1478.c549Cert C549NLI1478.ctxC
      C549NLI1478.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1478.c549Cert C549NLI1478.ctxC
      C549NLI1478.sStepC C549NLI1478.preC C549NLI1478.hstepC
      C549NLI1478.c549Check
      (hpre610_of_preC C549NLI1478.piLit C549NLI1478.preC fun _ => rfl)
      C549NLI1478.piSJet rfl (fun _ _ => rfl) ⟨(74984952853841 : Int), 999999999999⟩ ⟨(37492476426921 : Int), 499999999999⟩ ⟨(30474593115547 : Int), 499999999999⟩ ⟨(17355901597731 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1478.leaf_pos x hmem

/-- Leaf `1479` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1479.ctxC.D := hx
  have hsrc : (pnodes ⟨(9563733265323 : Int), 124999999999⟩ ⟨(15301973224517 : Int), 199999999999⟩ ⟨(7772620070227 : Int), 124999999999⟩ ⟨(8854968871657 : Int), 99999999999⟩).map PNode6.src = C549NLI1479.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1479.c549Cert C549NLI1479.ctxC
      C549NLI1479.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1479.c549Cert C549NLI1479.ctxC
      C549NLI1479.sStepC C549NLI1479.preC C549NLI1479.hstepC
      C549NLI1479.c549Check
      (hpre610_of_preC C549NLI1479.piLit C549NLI1479.preC fun _ => rfl)
      C549NLI1479.piSJet rfl (fun _ _ => rfl) ⟨(9563733265323 : Int), 124999999999⟩ ⟨(15301973224517 : Int), 199999999999⟩ ⟨(7772620070227 : Int), 124999999999⟩ ⟨(8854968871657 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1479.leaf_pos x hmem

/-- Leaf `1480` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1480.ctxC.D := hx
  have hsrc : (pnodes ⟨(39412717205607 : Int), 499999999999⟩ ⟨(15765086882243 : Int), 199999999999⟩ ⟨(12505818001401 : Int), 199999999999⟩ ⟨(18457530845841 : Int), 199999999999⟩).map PNode6.src = C549NLI1480.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1480.c549Cert C549NLI1480.ctxC
      C549NLI1480.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1480.c549Cert C549NLI1480.ctxC
      C549NLI1480.sStepC C549NLI1480.preC C549NLI1480.hstepC
      C549NLI1480.c549Check
      (hpre610_of_preC C549NLI1480.piLit C549NLI1480.preC fun _ => rfl)
      C549NLI1480.piSJet rfl (fun _ _ => rfl) ⟨(39412717205607 : Int), 499999999999⟩ ⟨(15765086882243 : Int), 199999999999⟩ ⟨(12505818001401 : Int), 199999999999⟩ ⟨(18457530845841 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1480.leaf_pos x hmem

/-- Leaf `1481` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1481.ctxC.D := hx
  have hsrc : (pnodes ⟨(19043222487571 : Int), 249999999999⟩ ⟨(15234577990057 : Int), 199999999999⟩ ⟨(61766824587653 : Int), 999999999999⟩ ⟨(44129008903199 : Int), 499999999999⟩).map PNode6.src = C549NLI1481.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1481.c549Cert C549NLI1481.ctxC
      C549NLI1481.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1481.c549Cert C549NLI1481.ctxC
      C549NLI1481.sStepC C549NLI1481.preC C549NLI1481.hstepC
      C549NLI1481.c549Check
      (hpre610_of_preC C549NLI1481.piLit C549NLI1481.preC fun _ => rfl)
      C549NLI1481.piSJet rfl (fun _ _ => rfl) ⟨(19043222487571 : Int), 249999999999⟩ ⟨(15234577990057 : Int), 199999999999⟩ ⟨(61766824587653 : Int), 999999999999⟩ ⟨(44129008903199 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1481.leaf_pos x hmem

/-- Leaf `1482` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1482.ctxC.D := hx
  have hsrc : (pnodes ⟨(38917047938037 : Int), 499999999999⟩ ⟨(3113363835043 : Int), 39999999999⟩ ⟨(12633452760671 : Int), 199999999999⟩ ⟨(281704316139 : Int), 3124999999⟩).map PNode6.src = C549NLI1482.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1482.c549Cert C549NLI1482.ctxC
      C549NLI1482.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1482.c549Cert C549NLI1482.ctxC
      C549NLI1482.sStepC C549NLI1482.preC C549NLI1482.hstepC
      C549NLI1482.c549Check
      (hpre610_of_preC C549NLI1482.piLit C549NLI1482.preC fun _ => rfl)
      C549NLI1482.piSJet rfl (fun _ _ => rfl) ⟨(38917047938037 : Int), 499999999999⟩ ⟨(3113363835043 : Int), 39999999999⟩ ⟨(12633452760671 : Int), 199999999999⟩ ⟨(281704316139 : Int), 3124999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1482.leaf_pos x hmem

/-- Leaf `1483` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1483.ctxC.D := hx
  have hsrc : (pnodes ⟨(15745277811839 : Int), 199999999999⟩ ⟨(19681597264799 : Int), 249999999999⟩ ⟨(16030338786457 : Int), 249999999999⟩ ⟨(9101725376467 : Int), 99999999999⟩).map PNode6.src = C549NLI1483.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1483.c549Cert C549NLI1483.ctxC
      C549NLI1483.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1483.c549Cert C549NLI1483.ctxC
      C549NLI1483.sStepC C549NLI1483.preC C549NLI1483.hstepC
      C549NLI1483.c549Check
      (hpre610_of_preC C549NLI1483.piLit C549NLI1483.preC fun _ => rfl)
      C549NLI1483.piSJet rfl (fun _ _ => rfl) ⟨(15745277811839 : Int), 199999999999⟩ ⟨(19681597264799 : Int), 249999999999⟩ ⟨(16030338786457 : Int), 249999999999⟩ ⟨(9101725376467 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1483.leaf_pos x hmem

/-- Leaf `1484` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1484.ctxC.D := hx
  have hsrc : (pnodes ⟨(20158568241419 : Int), 249999999999⟩ ⟨(80634272965677 : Int), 999999999999⟩ ⟨(8229161931393 : Int), 124999999999⟩ ⟨(93111487816751 : Int), 999999999999⟩).map PNode6.src = C549NLI1484.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1484.c549Cert C549NLI1484.ctxC
      C549NLI1484.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1484.c549Cert C549NLI1484.ctxC
      C549NLI1484.sStepC C549NLI1484.preC C549NLI1484.hstepC
      C549NLI1484.c549Check
      (hpre610_of_preC C549NLI1484.piLit C549NLI1484.preC fun _ => rfl)
      C549NLI1484.piSJet rfl (fun _ _ => rfl) ⟨(20158568241419 : Int), 249999999999⟩ ⟨(80634272965677 : Int), 999999999999⟩ ⟨(8229161931393 : Int), 124999999999⟩ ⟨(93111487816751 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1484.leaf_pos x hmem

/-- Leaf `1485` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1485.ctxC.D := hx
  have hsrc : (pnodes ⟨(2427472225313 : Int), 31249999999⟩ ⟨(77679111210017 : Int), 999999999999⟩ ⟨(6308449839311 : Int), 99999999999⟩ ⟨(89935725377883 : Int), 999999999999⟩).map PNode6.src = C549NLI1485.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1485.c549Cert C549NLI1485.ctxC
      C549NLI1485.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1485.c549Cert C549NLI1485.ctxC
      C549NLI1485.sStepC C549NLI1485.preC C549NLI1485.hstepC
      C549NLI1485.c549Check
      (hpre610_of_preC C549NLI1485.piLit C549NLI1485.preC fun _ => rfl)
      C549NLI1485.piSJet rfl (fun _ _ => rfl) ⟨(2427472225313 : Int), 31249999999⟩ ⟨(77679111210017 : Int), 999999999999⟩ ⟨(6308449839311 : Int), 99999999999⟩ ⟨(89935725377883 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1485.leaf_pos x hmem

/-- Leaf `1486` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1486.ctxC.D := hx
  have hsrc : (pnodes ⟨(3178304039331 : Int), 39999999999⟩ ⟨(19864400245819 : Int), 249999999999⟩ ⟨(3232114578991 : Int), 49999999999⟩ ⟨(91915150260141 : Int), 999999999999⟩).map PNode6.src = C549NLI1486.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1486.c549Cert C549NLI1486.ctxC
      C549NLI1486.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1486.c549Cert C549NLI1486.ctxC
      C549NLI1486.sStepC C549NLI1486.preC C549NLI1486.hstepC
      C549NLI1486.c549Check
      (hpre610_of_preC C549NLI1486.piLit C549NLI1486.preC fun _ => rfl)
      C549NLI1486.piSJet rfl (fun _ _ => rfl) ⟨(3178304039331 : Int), 39999999999⟩ ⟨(19864400245819 : Int), 249999999999⟩ ⟨(3232114578991 : Int), 49999999999⟩ ⟨(91915150260141 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1486.leaf_pos x hmem

/-- Leaf `1487` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1487.ctxC.D := hx
  have hsrc : (pnodes ⟨(20395332257443 : Int), 249999999999⟩ ⟨(81581329029773 : Int), 999999999999⟩ ⟨(806781993813 : Int), 12499999999⟩ ⟨(19126196177041 : Int), 199999999999⟩).map PNode6.src = C549NLI1487.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1487.c549Cert C549NLI1487.ctxC
      C549NLI1487.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1487.c549Cert C549NLI1487.ctxC
      C549NLI1487.sStepC C549NLI1487.preC C549NLI1487.hstepC
      C549NLI1487.c549Check
      (hpre610_of_preC C549NLI1487.piLit C549NLI1487.preC fun _ => rfl)
      C549NLI1487.piSJet rfl (fun _ _ => rfl) ⟨(20395332257443 : Int), 249999999999⟩ ⟨(81581329029773 : Int), 999999999999⟩ ⟨(806781993813 : Int), 12499999999⟩ ⟨(19126196177041 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1487.leaf_pos x hmem

/-- Leaf `1488` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1488.ctxC.D := hx
  have hsrc : (pnodes ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(1974805274463 : Int), 31249999999⟩ ⟨(93687542422097 : Int), 999999999999⟩).map PNode6.src = C549NLI1488.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1488.c549Cert C549NLI1488.ctxC
      C549NLI1488.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1488.c549Cert C549NLI1488.ctxC
      C549NLI1488.sStepC C549NLI1488.preC C549NLI1488.hstepC
      C549NLI1488.c549Check
      (hpre610_of_preC C549NLI1488.piLit C549NLI1488.preC fun _ => rfl)
      C549NLI1488.piSJet rfl (fun _ _ => rfl) ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(1974805274463 : Int), 31249999999⟩ ⟨(93687542422097 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1488.leaf_pos x hmem

/-- Leaf `1489` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1489.ctxC.D := hx
  have hsrc : (pnodes ⟨(3312560529551 : Int), 39999999999⟩ ⟨(10351751654847 : Int), 124999999999⟩ ⟨(13174063612709 : Int), 199999999999⟩ ⟨(4841854700327 : Int), 49999999999⟩).map PNode6.src = C549NLI1489.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1489.c549Cert C549NLI1489.ctxC
      C549NLI1489.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1489.c549Cert C549NLI1489.ctxC
      C549NLI1489.sStepC C549NLI1489.preC C549NLI1489.hstepC
      C549NLI1489.c549Check
      (hpre610_of_preC C549NLI1489.piLit C549NLI1489.preC fun _ => rfl)
      C549NLI1489.piSJet rfl (fun _ _ => rfl) ⟨(3312560529551 : Int), 39999999999⟩ ⟨(10351751654847 : Int), 124999999999⟩ ⟨(13174063612709 : Int), 199999999999⟩ ⟨(4841854700327 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1489.leaf_pos x hmem

/-- Leaf `1490` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1490.ctxC.D := hx
  have hsrc : (pnodes ⟨(2554028567301 : Int), 31249999999⟩ ⟨(81728914153633 : Int), 999999999999⟩ ⟨(32425375551461 : Int), 499999999999⟩ ⟨(23918626239359 : Int), 249999999999⟩).map PNode6.src = C549NLI1490.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1490.c549Cert C549NLI1490.ctxC
      C549NLI1490.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1490.c549Cert C549NLI1490.ctxC
      C549NLI1490.sStepC C549NLI1490.preC C549NLI1490.hstepC
      C549NLI1490.c549Check
      (hpre610_of_preC C549NLI1490.piLit C549NLI1490.preC fun _ => rfl)
      C549NLI1490.piSJet rfl (fun _ _ => rfl) ⟨(2554028567301 : Int), 31249999999⟩ ⟨(81728914153633 : Int), 999999999999⟩ ⟨(32425375551461 : Int), 499999999999⟩ ⟨(23918626239359 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1490.leaf_pos x hmem

/-- Leaf `1491` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1491.ctxC.D := hx
  have hsrc : (pnodes ⟨(1697124216237 : Int), 19999999999⟩ ⟨(84856210811851 : Int), 999999999999⟩ ⟨(67766183249789 : Int), 999999999999⟩ ⟨(12379984750121 : Int), 124999999999⟩).map PNode6.src = C549NLI1491.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1491.c549Cert C549NLI1491.ctxC
      C549NLI1491.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1491.c549Cert C549NLI1491.ctxC
      C549NLI1491.sStepC C549NLI1491.preC C549NLI1491.hstepC
      C549NLI1491.c549Check
      (hpre610_of_preC C549NLI1491.piLit C549NLI1491.preC fun _ => rfl)
      C549NLI1491.piSJet rfl (fun _ _ => rfl) ⟨(1697124216237 : Int), 19999999999⟩ ⟨(84856210811851 : Int), 999999999999⟩ ⟨(67766183249789 : Int), 999999999999⟩ ⟨(12379984750121 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1491.leaf_pos x hmem

/-- Leaf `1492` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1492.ctxC.D := hx
  have hsrc : (pnodes ⟨(75539131871087 : Int), 999999999999⟩ ⟨(4721195741943 : Int), 62499999999⟩ ⟨(60087315695329 : Int), 999999999999⟩ ⟨(706623990771 : Int), 7999999999⟩).map PNode6.src = C549NLI1492.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1492.c549Cert C549NLI1492.ctxC
      C549NLI1492.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1492.c549Cert C549NLI1492.ctxC
      C549NLI1492.sStepC C549NLI1492.preC C549NLI1492.hstepC
      C549NLI1492.c549Check
      (hpre610_of_preC C549NLI1492.piLit C549NLI1492.preC fun _ => rfl)
      C549NLI1492.piSJet rfl (fun _ _ => rfl) ⟨(75539131871087 : Int), 999999999999⟩ ⟨(4721195741943 : Int), 62499999999⟩ ⟨(60087315695329 : Int), 999999999999⟩ ⟨(706623990771 : Int), 7999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1492.leaf_pos x hmem

/-- Leaf `1493` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1493.ctxC.D := hx
  have hsrc : (pnodes ⟨(39267360319537 : Int), 499999999999⟩ ⟨(3141388825563 : Int), 39999999999⟩ ⟨(62965669526841 : Int), 999999999999⟩ ⟨(91491688981851 : Int), 999999999999⟩).map PNode6.src = C549NLI1493.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1493.c549Cert C549NLI1493.ctxC
      C549NLI1493.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1493.c549Cert C549NLI1493.ctxC
      C549NLI1493.sStepC C549NLI1493.preC C549NLI1493.hstepC
      C549NLI1493.c549Check
      (hpre610_of_preC C549NLI1493.piLit C549NLI1493.preC fun _ => rfl)
      C549NLI1493.piSJet rfl (fun _ _ => rfl) ⟨(39267360319537 : Int), 499999999999⟩ ⟨(3141388825563 : Int), 39999999999⟩ ⟨(62965669526841 : Int), 999999999999⟩ ⟨(91491688981851 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1493.leaf_pos x hmem

/-- Leaf `1494` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1494.ctxC.D := hx
  have hsrc : (pnodes ⟨(75504869989651 : Int), 999999999999⟩ ⟨(18876217497413 : Int), 249999999999⟩ ⟨(62121833043631 : Int), 999999999999⟩ ⟨(86849574803839 : Int), 999999999999⟩).map PNode6.src = C549NLI1494.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1494.c549Cert C549NLI1494.ctxC
      C549NLI1494.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1494.c549Cert C549NLI1494.ctxC
      C549NLI1494.sStepC C549NLI1494.preC C549NLI1494.hstepC
      C549NLI1494.c549Check
      (hpre610_of_preC C549NLI1494.piLit C549NLI1494.preC fun _ => rfl)
      C549NLI1494.piSJet rfl (fun _ _ => rfl) ⟨(75504869989651 : Int), 999999999999⟩ ⟨(18876217497413 : Int), 249999999999⟩ ⟨(62121833043631 : Int), 999999999999⟩ ⟨(86849574803839 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1494.leaf_pos x hmem

/-- Leaf `1495` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1495.ctxC.D := hx
  have hsrc : (pnodes ⟨(19406368981943 : Int), 249999999999⟩ ⟨(77625475927773 : Int), 999999999999⟩ ⟨(16012269169641 : Int), 249999999999⟩ ⟨(17831595332611 : Int), 199999999999⟩).map PNode6.src = C549NLI1495.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1495.c549Cert C549NLI1495.ctxC
      C549NLI1495.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1495.c549Cert C549NLI1495.ctxC
      C549NLI1495.sStepC C549NLI1495.preC C549NLI1495.hstepC
      C549NLI1495.c549Check
      (hpre610_of_preC C549NLI1495.piLit C549NLI1495.preC fun _ => rfl)
      C549NLI1495.piSJet rfl (fun _ _ => rfl) ⟨(19406368981943 : Int), 249999999999⟩ ⟨(77625475927773 : Int), 999999999999⟩ ⟨(16012269169641 : Int), 249999999999⟩ ⟨(17831595332611 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1495.leaf_pos x hmem

/-- Leaf `1496` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1496.ctxC.D := hx
  have hsrc : (pnodes ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(6406616531861 : Int), 99999999999⟩ ⟨(11636643684551 : Int), 124999999999⟩).map PNode6.src = C549NLI1496.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1496.c549Cert C549NLI1496.ctxC
      C549NLI1496.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1496.c549Cert C549NLI1496.ctxC
      C549NLI1496.sStepC C549NLI1496.preC C549NLI1496.hstepC
      C549NLI1496.c549Check
      (hpre610_of_preC C549NLI1496.piLit C549NLI1496.preC fun _ => rfl)
      C549NLI1496.piSJet rfl (fun _ _ => rfl) ⟨(19977180746157 : Int), 249999999999⟩ ⟨(79908722984629 : Int), 999999999999⟩ ⟨(6406616531861 : Int), 99999999999⟩ ⟨(11636643684551 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1496.leaf_pos x hmem

/-- Leaf `1497` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1497.ctxC.D := hx
  have hsrc : (pnodes ⟨(78452629408119 : Int), 999999999999⟩ ⟨(1961315735203 : Int), 24999999999⟩ ⟨(62877607696059 : Int), 999999999999⟩ ⟨(91411359100037 : Int), 999999999999⟩).map PNode6.src = C549NLI1497.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1497.c549Cert C549NLI1497.ctxC
      C549NLI1497.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1497.c549Cert C549NLI1497.ctxC
      C549NLI1497.sStepC C549NLI1497.preC C549NLI1497.hstepC
      C549NLI1497.c549Check
      (hpre610_of_preC C549NLI1497.piLit C549NLI1497.preC fun _ => rfl)
      C549NLI1497.piSJet rfl (fun _ _ => rfl) ⟨(78452629408119 : Int), 999999999999⟩ ⟨(1961315735203 : Int), 24999999999⟩ ⟨(62877607696059 : Int), 999999999999⟩ ⟨(91411359100037 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1497.leaf_pos x hmem

/-- Leaf `1498` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1498.ctxC.D := hx
  have hsrc : (pnodes ⟨(40804057992401 : Int), 499999999999⟩ ⟨(81608115984803 : Int), 999999999999⟩ ⟨(32965635721549 : Int), 499999999999⟩ ⟨(47362529057987 : Int), 499999999999⟩).map PNode6.src = C549NLI1498.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1498.c549Cert C549NLI1498.ctxC
      C549NLI1498.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1498.c549Cert C549NLI1498.ctxC
      C549NLI1498.sStepC C549NLI1498.preC C549NLI1498.hstepC
      C549NLI1498.c549Check
      (hpre610_of_preC C549NLI1498.piLit C549NLI1498.preC fun _ => rfl)
      C549NLI1498.piSJet rfl (fun _ _ => rfl) ⟨(40804057992401 : Int), 499999999999⟩ ⟨(81608115984803 : Int), 999999999999⟩ ⟨(32965635721549 : Int), 499999999999⟩ ⟨(47362529057987 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1498.leaf_pos x hmem

/-- Leaf `1499` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1499.ctxC.D := hx
  have hsrc : (pnodes ⟨(39369483864723 : Int), 499999999999⟩ ⟨(78738967729447 : Int), 999999999999⟩ ⟨(65250961493343 : Int), 999999999999⟩ ⟨(90232821647071 : Int), 999999999999⟩).map PNode6.src = C549NLI1499.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1499.c549Cert C549NLI1499.ctxC
      C549NLI1499.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1499.c549Cert C549NLI1499.ctxC
      C549NLI1499.sStepC C549NLI1499.preC C549NLI1499.hstepC
      C549NLI1499.c549Check
      (hpre610_of_preC C549NLI1499.piLit C549NLI1499.preC fun _ => rfl)
      C549NLI1499.piSJet rfl (fun _ _ => rfl) ⟨(39369483864723 : Int), 499999999999⟩ ⟨(78738967729447 : Int), 999999999999⟩ ⟨(65250961493343 : Int), 999999999999⟩ ⟨(90232821647071 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1499.leaf_pos x hmem

/-- Leaf `1500` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1500.ctxC.D := hx
  have hsrc : (pnodes ⟨(20203977885201 : Int), 249999999999⟩ ⟨(16163182308161 : Int), 199999999999⟩ ⟨(67108293680861 : Int), 999999999999⟩ ⟨(46257161703853 : Int), 499999999999⟩).map PNode6.src = C549NLI1500.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1500.c549Cert C549NLI1500.ctxC
      C549NLI1500.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1500.c549Cert C549NLI1500.ctxC
      C549NLI1500.sStepC C549NLI1500.preC C549NLI1500.hstepC
      C549NLI1500.c549Check
      (hpre610_of_preC C549NLI1500.piLit C549NLI1500.preC fun _ => rfl)
      C549NLI1500.piSJet rfl (fun _ _ => rfl) ⟨(20203977885201 : Int), 249999999999⟩ ⟨(16163182308161 : Int), 199999999999⟩ ⟨(67108293680861 : Int), 999999999999⟩ ⟨(46257161703853 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1500.leaf_pos x hmem

/-- Leaf `1501` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1501.ctxC.D := hx
  have hsrc : (pnodes ⟨(2601038571023 : Int), 31249999999⟩ ⟨(83233234272737 : Int), 999999999999⟩ ⟨(3364203080889 : Int), 49999999999⟩ ⟨(603647688899 : Int), 6249999999⟩).map PNode6.src = C549NLI1501.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1501.c549Cert C549NLI1501.ctxC
      C549NLI1501.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1501.c549Cert C549NLI1501.ctxC
      C549NLI1501.sStepC C549NLI1501.preC C549NLI1501.hstepC
      C549NLI1501.c549Check
      (hpre610_of_preC C549NLI1501.piLit C549NLI1501.preC fun _ => rfl)
      C549NLI1501.piSJet rfl (fun _ _ => rfl) ⟨(2601038571023 : Int), 31249999999⟩ ⟨(83233234272737 : Int), 999999999999⟩ ⟨(3364203080889 : Int), 49999999999⟩ ⟨(603647688899 : Int), 6249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1501.leaf_pos x hmem

/-- Leaf `1502` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1502.ctxC.D := hx
  have hsrc : (pnodes ⟨(81569167765057 : Int), 999999999999⟩ ⟨(40784583882529 : Int), 499999999999⟩ ⟨(65409478291093 : Int), 999999999999⟩ ⟨(47509626417851 : Int), 499999999999⟩).map PNode6.src = C549NLI1502.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1502.c549Cert C549NLI1502.ctxC
      C549NLI1502.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1502.c549Cert C549NLI1502.ctxC
      C549NLI1502.sStepC C549NLI1502.preC C549NLI1502.hstepC
      C549NLI1502.c549Check
      (hpre610_of_preC C549NLI1502.piLit C549NLI1502.preC fun _ => rfl)
      C549NLI1502.piSJet rfl (fun _ _ => rfl) ⟨(81569167765057 : Int), 999999999999⟩ ⟨(40784583882529 : Int), 499999999999⟩ ⟨(65409478291093 : Int), 999999999999⟩ ⟨(47509626417851 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1502.leaf_pos x hmem

/-- Leaf `1503` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1503.ctxC.D := hx
  have hsrc : (pnodes ⟨(16934668716151 : Int), 199999999999⟩ ⟨(21168335895189 : Int), 249999999999⟩ ⟨(68342270441599 : Int), 999999999999⟩ ⟨(98328451107381 : Int), 999999999999⟩).map PNode6.src = C549NLI1503.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1503.c549Cert C549NLI1503.ctxC
      C549NLI1503.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1503.c549Cert C549NLI1503.ctxC
      C549NLI1503.sStepC C549NLI1503.preC C549NLI1503.hstepC
      C549NLI1503.c549Check
      (hpre610_of_preC C549NLI1503.piLit C549NLI1503.preC fun _ => rfl)
      C549NLI1503.piSJet rfl (fun _ _ => rfl) ⟨(16934668716151 : Int), 199999999999⟩ ⟨(21168335895189 : Int), 249999999999⟩ ⟨(68342270441599 : Int), 999999999999⟩ ⟨(98328451107381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1503.leaf_pos x hmem

/-- Leaf `1504` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1504.ctxC.D := hx
  have hsrc : (pnodes ⟨(20725140284817 : Int), 249999999999⟩ ⟨(82900561139269 : Int), 999999999999⟩ ⟨(66470025425959 : Int), 999999999999⟩ ⟨(48287528913487 : Int), 499999999999⟩).map PNode6.src = C549NLI1504.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1504.c549Cert C549NLI1504.ctxC
      C549NLI1504.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1504.c549Cert C549NLI1504.ctxC
      C549NLI1504.sStepC C549NLI1504.preC C549NLI1504.hstepC
      C549NLI1504.c549Check
      (hpre610_of_preC C549NLI1504.piLit C549NLI1504.preC fun _ => rfl)
      C549NLI1504.piSJet rfl (fun _ _ => rfl) ⟨(20725140284817 : Int), 249999999999⟩ ⟨(82900561139269 : Int), 999999999999⟩ ⟨(66470025425959 : Int), 999999999999⟩ ⟨(48287528913487 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1504.leaf_pos x hmem

/-- Leaf `1505` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1505.ctxC.D := hx
  have hsrc : (pnodes ⟨(10790257982797 : Int), 124999999999⟩ ⟨(86322063862377 : Int), 999999999999⟩ ⟨(69754926162847 : Int), 999999999999⟩ ⟨(50093032686533 : Int), 499999999999⟩).map PNode6.src = C549NLI1505.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1505.c549Cert C549NLI1505.ctxC
      C549NLI1505.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1505.c549Cert C549NLI1505.ctxC
      C549NLI1505.sStepC C549NLI1505.preC C549NLI1505.hstepC
      C549NLI1505.c549Check
      (hpre610_of_preC C549NLI1505.piLit C549NLI1505.preC fun _ => rfl)
      C549NLI1505.piSJet rfl (fun _ _ => rfl) ⟨(10790257982797 : Int), 124999999999⟩ ⟨(86322063862377 : Int), 999999999999⟩ ⟨(69754926162847 : Int), 999999999999⟩ ⟨(50093032686533 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1505.leaf_pos x hmem

/-- Leaf `1506` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1506.ctxC.D := hx
  have hsrc : (pnodes ⟨(42386037186741 : Int), 499999999999⟩ ⟨(84772074373483 : Int), 999999999999⟩ ⟨(68539477580701 : Int), 999999999999⟩ ⟨(12295164954243 : Int), 124999999999⟩).map PNode6.src = C549NLI1506.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1506.c549Cert C549NLI1506.ctxC
      C549NLI1506.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1506.c549Cert C549NLI1506.ctxC
      C549NLI1506.sStepC C549NLI1506.preC C549NLI1506.hstepC
      C549NLI1506.c549Check
      (hpre610_of_preC C549NLI1506.piLit C549NLI1506.preC fun _ => rfl)
      C549NLI1506.piSJet rfl (fun _ _ => rfl) ⟨(42386037186741 : Int), 499999999999⟩ ⟨(84772074373483 : Int), 999999999999⟩ ⟨(68539477580701 : Int), 999999999999⟩ ⟨(12295164954243 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1506.leaf_pos x hmem

/-- Leaf `1507` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1507.ctxC.D := hx
  have hsrc : (pnodes ⟨(17613029294397 : Int), 199999999999⟩ ⟨(44032573235993 : Int), 499999999999⟩ ⟨(35832220291463 : Int), 499999999999⟩ ⟨(25464617612239 : Int), 249999999999⟩).map PNode6.src = C549NLI1507.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1507.c549Cert C549NLI1507.ctxC
      C549NLI1507.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1507.c549Cert C549NLI1507.ctxC
      C549NLI1507.sStepC C549NLI1507.preC C549NLI1507.hstepC
      C549NLI1507.c549Check
      (hpre610_of_preC C549NLI1507.piLit C549NLI1507.preC fun _ => rfl)
      C549NLI1507.piSJet rfl (fun _ _ => rfl) ⟨(17613029294397 : Int), 199999999999⟩ ⟨(44032573235993 : Int), 499999999999⟩ ⟨(35832220291463 : Int), 499999999999⟩ ⟨(25464617612239 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1507.leaf_pos x hmem

/-- Leaf `1508` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1508.ctxC.D := hx
  have hsrc : (pnodes ⟨(17280938202797 : Int), 199999999999⟩ ⟨(43202345506993 : Int), 499999999999⟩ ⟨(2796383894869 : Int), 39999999999⟩ ⟨(12527587964773 : Int), 124999999999⟩).map PNode6.src = C549NLI1508.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1508.c549Cert C549NLI1508.ctxC
      C549NLI1508.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1508.c549Cert C549NLI1508.ctxC
      C549NLI1508.sStepC C549NLI1508.preC C549NLI1508.hstepC
      C549NLI1508.c549Check
      (hpre610_of_preC C549NLI1508.piLit C549NLI1508.preC fun _ => rfl)
      C549NLI1508.piSJet rfl (fun _ _ => rfl) ⟨(17280938202797 : Int), 199999999999⟩ ⟨(43202345506993 : Int), 499999999999⟩ ⟨(2796383894869 : Int), 39999999999⟩ ⟨(12527587964773 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1508.leaf_pos x hmem

/-- Leaf `1509` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1509.ctxC.D := hx
  have hsrc : (pnodes ⟨(17992187889651 : Int), 199999999999⟩ ⟨(1405639678879 : Int), 15624999999⟩ ⟨(18329941532587 : Int), 249999999999⟩ ⟨(51985943165957 : Int), 499999999999⟩).map PNode6.src = C549NLI1509.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1509.c549Cert C549NLI1509.ctxC
      C549NLI1509.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1509.c549Cert C549NLI1509.ctxC
      C549NLI1509.sStepC C549NLI1509.preC C549NLI1509.hstepC
      C549NLI1509.c549Check
      (hpre610_of_preC C549NLI1509.piLit C549NLI1509.preC fun _ => rfl)
      C549NLI1509.piSJet rfl (fun _ _ => rfl) ⟨(17992187889651 : Int), 199999999999⟩ ⟨(1405639678879 : Int), 15624999999⟩ ⟨(18329941532587 : Int), 249999999999⟩ ⟨(51985943165957 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1509.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 106-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 106) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard1010.leafB j).mem x) :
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

end Shard1010
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
