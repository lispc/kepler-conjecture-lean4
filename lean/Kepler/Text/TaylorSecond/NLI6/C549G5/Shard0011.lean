/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0011 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 116 G4 fleet leaves (`C549NLI456`..
`C549NLI571`, in `CoverTree1983.Shard0011.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0011
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI456
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI457
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI458
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI459
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI460
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI461
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI462
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI463
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI464
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI465
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI466
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI467
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI468
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI469
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI470
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI471
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI472
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI473
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI474
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI475
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI476
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI477
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI478
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI479
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI480
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI481
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI482
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI483
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI484
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI485
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI486
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI487
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI488
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI489
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI490
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI491
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI492
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI493
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI494
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI495
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI496
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI497
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI498
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI499
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI500
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI501
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI502
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI503
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI504
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI505
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI506
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI507
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI508
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI509
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI510
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI511
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI512
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI513
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI514
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI515
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI516
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI517
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI518
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI519
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI520
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI521
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI522
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI523
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI524
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI525
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI526
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI527
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI528
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI529
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI530
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI531
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI532
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI533
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI534
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI535
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI536
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI537
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI538
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI539
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI540
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI541
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI542
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI543
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI544
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI545
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI546
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI547
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI548
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI549
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI550
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI551
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI552
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI553
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI554
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI555
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI556
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI557
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI558
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI559
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI560
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI561
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI562
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI563
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI564
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI565
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI566
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI567
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI568
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI569
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI570
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI571

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0011

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `456` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI456.ctxC.D := hx
  have hsrc : (pnodes ⟨(57980286151811 : Int), 999999999999⟩ ⟨(14495071537953 : Int), 249999999999⟩ ⟨(47540627597271 : Int), 999999999999⟩ ⟨(6680805259959 : Int), 99999999999⟩).map PNode6.src = C549NLI456.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI456.c549Cert C549NLI456.ctxC
      C549NLI456.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI456.c549Cert C549NLI456.ctxC
      C549NLI456.sStepC C549NLI456.preC C549NLI456.hstepC
      C549NLI456.c549Check
      (hpre610_of_preC C549NLI456.piLit C549NLI456.preC fun _ => rfl)
      C549NLI456.piSJet rfl (fun _ _ => rfl) ⟨(57980286151811 : Int), 999999999999⟩ ⟨(14495071537953 : Int), 249999999999⟩ ⟨(47540627597271 : Int), 999999999999⟩ ⟨(6680805259959 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI456.leaf_pos x hmem

/-- Leaf `457` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI457.ctxC.D := hx
  have hsrc : (pnodes ⟨(59718283778731 : Int), 999999999999⟩ ⟨(14929570944683 : Int), 249999999999⟩ ⟨(3071133206181 : Int), 62499999999⟩ ⟨(68687632710749 : Int), 999999999999⟩).map PNode6.src = C549NLI457.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI457.c549Cert C549NLI457.ctxC
      C549NLI457.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI457.c549Cert C549NLI457.ctxC
      C549NLI457.sStepC C549NLI457.preC C549NLI457.hstepC
      C549NLI457.c549Check
      (hpre610_of_preC C549NLI457.piLit C549NLI457.preC fun _ => rfl)
      C549NLI457.piSJet rfl (fun _ _ => rfl) ⟨(59718283778731 : Int), 999999999999⟩ ⟨(14929570944683 : Int), 249999999999⟩ ⟨(3071133206181 : Int), 62499999999⟩ ⟨(68687632710749 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI457.leaf_pos x hmem

/-- Leaf `458` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI458.ctxC.D := hx
  have hsrc : (pnodes ⟨(61215092791489 : Int), 999999999999⟩ ⟨(6121509279149 : Int), 99999999999⟩ ⟨(48517930368591 : Int), 999999999999⟩ ⟨(71697877260697 : Int), 999999999999⟩).map PNode6.src = C549NLI458.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI458.c549Cert C549NLI458.ctxC
      C549NLI458.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI458.c549Cert C549NLI458.ctxC
      C549NLI458.sStepC C549NLI458.preC C549NLI458.hstepC
      C549NLI458.c549Check
      (hpre610_of_preC C549NLI458.piLit C549NLI458.preC fun _ => rfl)
      C549NLI458.piSJet rfl (fun _ _ => rfl) ⟨(61215092791489 : Int), 999999999999⟩ ⟨(6121509279149 : Int), 99999999999⟩ ⟨(48517930368591 : Int), 999999999999⟩ ⟨(71697877260697 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI458.leaf_pos x hmem

/-- Leaf `459` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI459.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(12084953892729 : Int), 249999999999⟩ ⟨(67867845090853 : Int), 999999999999⟩).map PNode6.src = C549NLI459.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI459.c549Cert C549NLI459.ctxC
      C549NLI459.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI459.c549Cert C549NLI459.ctxC
      C549NLI459.sStepC C549NLI459.preC C549NLI459.hstepC
      C549NLI459.c549Check
      (hpre610_of_preC C549NLI459.piLit C549NLI459.preC fun _ => rfl)
      C549NLI459.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(12084953892729 : Int), 249999999999⟩ ⟨(67867845090853 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI459.leaf_pos x hmem

/-- Leaf `460` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI460.ctxC.D := hx
  have hsrc : (pnodes ⟨(60896493219371 : Int), 999999999999⟩ ⟨(15224123304843 : Int), 249999999999⟩ ⟨(50236192034643 : Int), 999999999999⟩ ⟨(34975315519279 : Int), 499999999999⟩).map PNode6.src = C549NLI460.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI460.c549Cert C549NLI460.ctxC
      C549NLI460.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI460.c549Cert C549NLI460.ctxC
      C549NLI460.sStepC C549NLI460.preC C549NLI460.hstepC
      C549NLI460.c549Check
      (hpre610_of_preC C549NLI460.piLit C549NLI460.preC fun _ => rfl)
      C549NLI460.piSJet rfl (fun _ _ => rfl) ⟨(60896493219371 : Int), 999999999999⟩ ⟨(15224123304843 : Int), 249999999999⟩ ⟨(50236192034643 : Int), 999999999999⟩ ⟨(34975315519279 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI460.leaf_pos x hmem

/-- Leaf `461` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI461.ctxC.D := hx
  have hsrc : (pnodes ⟨(12485033686819 : Int), 199999999999⟩ ⟨(3901573027131 : Int), 62499999999⟩ ⟨(4954548281581 : Int), 99999999999⟩ ⟨(73068792521833 : Int), 999999999999⟩).map PNode6.src = C549NLI461.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI461.c549Cert C549NLI461.ctxC
      C549NLI461.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI461.c549Cert C549NLI461.ctxC
      C549NLI461.sStepC C549NLI461.preC C549NLI461.hstepC
      C549NLI461.c549Check
      (hpre610_of_preC C549NLI461.piLit C549NLI461.preC fun _ => rfl)
      C549NLI461.piSJet rfl (fun _ _ => rfl) ⟨(12485033686819 : Int), 199999999999⟩ ⟨(3901573027131 : Int), 62499999999⟩ ⟨(4954548281581 : Int), 99999999999⟩ ⟨(73068792521833 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI461.leaf_pos x hmem

/-- Leaf `462` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI462.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(48307471764793 : Int), 999999999999⟩ ⟨(2715634832123 : Int), 39999999999⟩).map PNode6.src = C549NLI462.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI462.c549Cert C549NLI462.ctxC
      C549NLI462.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI462.c549Cert C549NLI462.ctxC
      C549NLI462.sStepC C549NLI462.preC C549NLI462.hstepC
      C549NLI462.c549Check
      (hpre610_of_preC C549NLI462.piLit C549NLI462.preC fun _ => rfl)
      C549NLI462.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(48307471764793 : Int), 999999999999⟩ ⟨(2715634832123 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI462.leaf_pos x hmem

/-- Leaf `463` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI463.ctxC.D := hx
  have hsrc : (pnodes ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(24874748206759 : Int), 499999999999⟩ ⟨(69634854878891 : Int), 999999999999⟩).map PNode6.src = C549NLI463.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI463.c549Cert C549NLI463.ctxC
      C549NLI463.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI463.c549Cert C549NLI463.ctxC
      C549NLI463.sStepC C549NLI463.preC C549NLI463.hstepC
      C549NLI463.c549Check
      (hpre610_of_preC C549NLI463.piLit C549NLI463.preC fun _ => rfl)
      C549NLI463.piSJet rfl (fun _ _ => rfl) ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(24874748206759 : Int), 499999999999⟩ ⟨(69634854878891 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI463.leaf_pos x hmem

/-- Leaf `464` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI464.ctxC.D := hx
  have hsrc : (pnodes ⟨(31137085022599 : Int), 499999999999⟩ ⟨(62274170045199 : Int), 999999999999⟩ ⟨(12352245685923 : Int), 249999999999⟩ ⟨(3645166983099 : Int), 49999999999⟩).map PNode6.src = C549NLI464.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI464.c549Cert C549NLI464.ctxC
      C549NLI464.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI464.c549Cert C549NLI464.ctxC
      C549NLI464.sStepC C549NLI464.preC C549NLI464.hstepC
      C549NLI464.c549Check
      (hpre610_of_preC C549NLI464.piLit C549NLI464.preC fun _ => rfl)
      C549NLI464.piSJet rfl (fun _ _ => rfl) ⟨(31137085022599 : Int), 499999999999⟩ ⟨(62274170045199 : Int), 999999999999⟩ ⟨(12352245685923 : Int), 249999999999⟩ ⟨(3645166983099 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI464.leaf_pos x hmem

/-- Leaf `465` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI465.ctxC.D := hx
  have hsrc : (pnodes ⟨(60054404042097 : Int), 999999999999⟩ ⟨(30027202021049 : Int), 499999999999⟩ ⟨(9871532834067 : Int), 199999999999⟩ ⟨(69115004719319 : Int), 999999999999⟩).map PNode6.src = C549NLI465.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI465.c549Cert C549NLI465.ctxC
      C549NLI465.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI465.c549Cert C549NLI465.ctxC
      C549NLI465.sStepC C549NLI465.preC C549NLI465.hstepC
      C549NLI465.c549Check
      (hpre610_of_preC C549NLI465.piLit C549NLI465.preC fun _ => rfl)
      C549NLI465.piSJet rfl (fun _ _ => rfl) ⟨(60054404042097 : Int), 999999999999⟩ ⟨(30027202021049 : Int), 499999999999⟩ ⟨(9871532834067 : Int), 199999999999⟩ ⟨(69115004719319 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI465.leaf_pos x hmem

/-- Leaf `466` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI466.ctxC.D := hx
  have hsrc : (pnodes ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(51080687686013 : Int), 999999999999⟩ ⟨(71111901388099 : Int), 999999999999⟩).map PNode6.src = C549NLI466.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI466.c549Cert C549NLI466.ctxC
      C549NLI466.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI466.c549Cert C549NLI466.ctxC
      C549NLI466.sStepC C549NLI466.preC C549NLI466.hstepC
      C549NLI466.c549Check
      (hpre610_of_preC C549NLI466.piLit C549NLI466.preC fun _ => rfl)
      C549NLI466.piSJet rfl (fun _ _ => rfl) ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(51080687686013 : Int), 999999999999⟩ ⟨(71111901388099 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI466.leaf_pos x hmem

/-- Leaf `467` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI467.ctxC.D := hx
  have hsrc : (pnodes ⟨(15919507413517 : Int), 249999999999⟩ ⟨(63678029654069 : Int), 999999999999⟩ ⟨(3164594634079 : Int), 62499999999⟩ ⟨(74471673584997 : Int), 999999999999⟩).map PNode6.src = C549NLI467.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI467.c549Cert C549NLI467.ctxC
      C549NLI467.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI467.c549Cert C549NLI467.ctxC
      C549NLI467.sStepC C549NLI467.preC C549NLI467.hstepC
      C549NLI467.c549Check
      (hpre610_of_preC C549NLI467.piLit C549NLI467.preC fun _ => rfl)
      C549NLI467.piSJet rfl (fun _ _ => rfl) ⟨(15919507413517 : Int), 249999999999⟩ ⟨(63678029654069 : Int), 999999999999⟩ ⟨(3164594634079 : Int), 62499999999⟩ ⟨(74471673584997 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI467.leaf_pos x hmem

/-- Leaf `468` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI468.ctxC.D := hx
  have hsrc : (pnodes ⟨(7641206061043 : Int), 124999999999⟩ ⟨(12225929697669 : Int), 199999999999⟩ ⟨(48379005862523 : Int), 999999999999⟩ ⟨(71645932476109 : Int), 999999999999⟩).map PNode6.src = C549NLI468.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI468.c549Cert C549NLI468.ctxC
      C549NLI468.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI468.c549Cert C549NLI468.ctxC
      C549NLI468.sStepC C549NLI468.preC C549NLI468.hstepC
      C549NLI468.c549Check
      (hpre610_of_preC C549NLI468.piLit C549NLI468.preC fun _ => rfl)
      C549NLI468.piSJet rfl (fun _ _ => rfl) ⟨(7641206061043 : Int), 124999999999⟩ ⟨(12225929697669 : Int), 199999999999⟩ ⟨(48379005862523 : Int), 999999999999⟩ ⟨(71645932476109 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI468.leaf_pos x hmem

/-- Leaf `469` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI469.ctxC.D := hx
  have hsrc : (pnodes ⟨(63409237515217 : Int), 999999999999⟩ ⟨(31704618757609 : Int), 499999999999⟩ ⟨(50556255958123 : Int), 999999999999⟩ ⟨(9258043620971 : Int), 124999999999⟩).map PNode6.src = C549NLI469.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI469.c549Cert C549NLI469.ctxC
      C549NLI469.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI469.c549Cert C549NLI469.ctxC
      C549NLI469.sStepC C549NLI469.preC C549NLI469.hstepC
      C549NLI469.c549Check
      (hpre610_of_preC C549NLI469.piLit C549NLI469.preC fun _ => rfl)
      C549NLI469.piSJet rfl (fun _ _ => rfl) ⟨(63409237515217 : Int), 999999999999⟩ ⟨(31704618757609 : Int), 499999999999⟩ ⟨(50556255958123 : Int), 999999999999⟩ ⟨(9258043620971 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI469.leaf_pos x hmem

/-- Leaf `470` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI470.ctxC.D := hx
  have hsrc : (pnodes ⟨(62299447527903 : Int), 999999999999⟩ ⟨(1946857735247 : Int), 31249999999⟩ ⟨(2467064464573 : Int), 49999999999⟩ ⟨(18248081227249 : Int), 249999999999⟩).map PNode6.src = C549NLI470.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI470.c549Cert C549NLI470.ctxC
      C549NLI470.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI470.c549Cert C549NLI470.ctxC
      C549NLI470.sStepC C549NLI470.preC C549NLI470.hstepC
      C549NLI470.c549Check
      (hpre610_of_preC C549NLI470.piLit C549NLI470.preC fun _ => rfl)
      C549NLI470.piSJet rfl (fun _ _ => rfl) ⟨(62299447527903 : Int), 999999999999⟩ ⟨(1946857735247 : Int), 31249999999⟩ ⟨(2467064464573 : Int), 49999999999⟩ ⟨(18248081227249 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI470.leaf_pos x hmem

/-- Leaf `471` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI471.ctxC.D := hx
  have hsrc : (pnodes ⟨(12949631311333 : Int), 199999999999⟩ ⟨(32374078278333 : Int), 499999999999⟩ ⟨(3232786444187 : Int), 62499999999⟩ ⟨(7555934791527 : Int), 99999999999⟩).map PNode6.src = C549NLI471.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI471.c549Cert C549NLI471.ctxC
      C549NLI471.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI471.c549Cert C549NLI471.ctxC
      C549NLI471.sStepC C549NLI471.preC C549NLI471.hstepC
      C549NLI471.c549Check
      (hpre610_of_preC C549NLI471.piLit C549NLI471.preC fun _ => rfl)
      C549NLI471.piSJet rfl (fun _ _ => rfl) ⟨(12949631311333 : Int), 199999999999⟩ ⟨(32374078278333 : Int), 499999999999⟩ ⟨(3232786444187 : Int), 62499999999⟩ ⟨(7555934791527 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI471.leaf_pos x hmem

/-- Leaf `472` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI472.ctxC.D := hx
  have hsrc : (pnodes ⟨(62134124973437 : Int), 999999999999⟩ ⟨(31067062486719 : Int), 499999999999⟩ ⟨(24603322769481 : Int), 499999999999⟩ ⟨(72801133282611 : Int), 999999999999⟩).map PNode6.src = C549NLI472.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI472.c549Cert C549NLI472.ctxC
      C549NLI472.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI472.c549Cert C549NLI472.ctxC
      C549NLI472.sStepC C549NLI472.preC C549NLI472.hstepC
      C549NLI472.c549Check
      (hpre610_of_preC C549NLI472.piLit C549NLI472.preC fun _ => rfl)
      C549NLI472.piSJet rfl (fun _ _ => rfl) ⟨(62134124973437 : Int), 999999999999⟩ ⟨(31067062486719 : Int), 499999999999⟩ ⟨(24603322769481 : Int), 499999999999⟩ ⟨(72801133282611 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI472.leaf_pos x hmem

/-- Leaf `473` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI473.ctxC.D := hx
  have hsrc : (pnodes ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(51589227073387 : Int), 999999999999⟩ ⟨(75425625355381 : Int), 999999999999⟩).map PNode6.src = C549NLI473.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI473.c549Cert C549NLI473.ctxC
      C549NLI473.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI473.c549Cert C549NLI473.ctxC
      C549NLI473.sStepC C549NLI473.preC C549NLI473.hstepC
      C549NLI473.c549Check
      (hpre610_of_preC C549NLI473.piLit C549NLI473.preC fun _ => rfl)
      C549NLI473.piSJet rfl (fun _ _ => rfl) ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(51589227073387 : Int), 999999999999⟩ ⟨(75425625355381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI473.leaf_pos x hmem

/-- Leaf `474` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI474.ctxC.D := hx
  have hsrc : (pnodes ⟨(63472492528017 : Int), 999999999999⟩ ⟨(31736246264009 : Int), 499999999999⟩ ⟨(50337087111239 : Int), 999999999999⟩ ⟨(7432154651643 : Int), 99999999999⟩).map PNode6.src = C549NLI474.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI474.c549Cert C549NLI474.ctxC
      C549NLI474.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI474.c549Cert C549NLI474.ctxC
      C549NLI474.sStepC C549NLI474.preC C549NLI474.hstepC
      C549NLI474.c549Check
      (hpre610_of_preC C549NLI474.piLit C549NLI474.preC fun _ => rfl)
      C549NLI474.piSJet rfl (fun _ _ => rfl) ⟨(63472492528017 : Int), 999999999999⟩ ⟨(31736246264009 : Int), 499999999999⟩ ⟨(50337087111239 : Int), 999999999999⟩ ⟨(7432154651643 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI474.leaf_pos x hmem

/-- Leaf `475` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI475.ctxC.D := hx
  have hsrc : (pnodes ⟨(6611013246013 : Int), 99999999999⟩ ⟨(66110132460131 : Int), 999999999999⟩ ⟨(52910857090371 : Int), 999999999999⟩ ⟨(19270347087161 : Int), 249999999999⟩).map PNode6.src = C549NLI475.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI475.c549Cert C549NLI475.ctxC
      C549NLI475.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI475.c549Cert C549NLI475.ctxC
      C549NLI475.sStepC C549NLI475.preC C549NLI475.hstepC
      C549NLI475.c549Check
      (hpre610_of_preC C549NLI475.piLit C549NLI475.preC fun _ => rfl)
      C549NLI475.piSJet rfl (fun _ _ => rfl) ⟨(6611013246013 : Int), 99999999999⟩ ⟨(66110132460131 : Int), 999999999999⟩ ⟨(52910857090371 : Int), 999999999999⟩ ⟨(19270347087161 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI475.leaf_pos x hmem

/-- Leaf `476` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI476.ctxC.D := hx
  have hsrc : (pnodes ⟨(6482440408097 : Int), 99999999999⟩ ⟨(64824404080971 : Int), 999999999999⟩ ⟨(10316516574339 : Int), 199999999999⟩ ⟨(37893415896401 : Int), 499999999999⟩).map PNode6.src = C549NLI476.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI476.c549Cert C549NLI476.ctxC
      C549NLI476.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI476.c549Cert C549NLI476.ctxC
      C549NLI476.sStepC C549NLI476.preC C549NLI476.hstepC
      C549NLI476.c549Check
      (hpre610_of_preC C549NLI476.piLit C549NLI476.preC fun _ => rfl)
      C549NLI476.piSJet rfl (fun _ _ => rfl) ⟨(6482440408097 : Int), 99999999999⟩ ⟨(64824404080971 : Int), 999999999999⟩ ⟨(10316516574339 : Int), 199999999999⟩ ⟨(37893415896401 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI476.leaf_pos x hmem

/-- Leaf `477` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI477.ctxC.D := hx
  have hsrc : (pnodes ⟨(13481833214559 : Int), 199999999999⟩ ⟨(16852291518199 : Int), 249999999999⟩ ⟨(13528858090457 : Int), 249999999999⟩ ⟨(78482554249667 : Int), 999999999999⟩).map PNode6.src = C549NLI477.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI477.c549Cert C549NLI477.ctxC
      C549NLI477.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI477.c549Cert C549NLI477.ctxC
      C549NLI477.sStepC C549NLI477.preC C549NLI477.hstepC
      C549NLI477.c549Check
      (hpre610_of_preC C549NLI477.piLit C549NLI477.preC fun _ => rfl)
      C549NLI477.piSJet rfl (fun _ _ => rfl) ⟨(13481833214559 : Int), 199999999999⟩ ⟨(16852291518199 : Int), 249999999999⟩ ⟨(13528858090457 : Int), 249999999999⟩ ⟨(78482554249667 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI477.leaf_pos x hmem

/-- Leaf `478` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI478.ctxC.D := hx
  have hsrc : (pnodes ⟨(3226125219603 : Int), 49999999999⟩ ⟨(64522504392061 : Int), 999999999999⟩ ⟨(3340083928323 : Int), 62499999999⟩ ⟨(36980839701449 : Int), 499999999999⟩).map PNode6.src = C549NLI478.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI478.c549Cert C549NLI478.ctxC
      C549NLI478.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI478.c549Cert C549NLI478.ctxC
      C549NLI478.sStepC C549NLI478.preC C549NLI478.hstepC
      C549NLI478.c549Check
      (hpre610_of_preC C549NLI478.piLit C549NLI478.preC fun _ => rfl)
      C549NLI478.piSJet rfl (fun _ _ => rfl) ⟨(3226125219603 : Int), 49999999999⟩ ⟨(64522504392061 : Int), 999999999999⟩ ⟨(3340083928323 : Int), 62499999999⟩ ⟨(36980839701449 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI478.leaf_pos x hmem

/-- Leaf `479` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI479.ctxC.D := hx
  have hsrc : (pnodes ⟨(6694275021257 : Int), 99999999999⟩ ⟨(66942750212571 : Int), 999999999999⟩ ⟨(1116702578427 : Int), 19999999999⟩ ⟨(19113316677093 : Int), 249999999999⟩).map PNode6.src = C549NLI479.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI479.c549Cert C549NLI479.ctxC
      C549NLI479.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI479.c549Cert C549NLI479.ctxC
      C549NLI479.sStepC C549NLI479.preC C549NLI479.hstepC
      C549NLI479.c549Check
      (hpre610_of_preC C549NLI479.piLit C549NLI479.preC fun _ => rfl)
      C549NLI479.piSJet rfl (fun _ _ => rfl) ⟨(6694275021257 : Int), 99999999999⟩ ⟨(66942750212571 : Int), 999999999999⟩ ⟨(1116702578427 : Int), 19999999999⟩ ⟨(19113316677093 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI479.leaf_pos x hmem

/-- Leaf `480` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI480.ctxC.D := hx
  have hsrc : (pnodes ⟨(68587029917747 : Int), 999999999999⟩ ⟨(17146757479437 : Int), 249999999999⟩ ⟨(11006977483857 : Int), 199999999999⟩ ⟨(19967978291227 : Int), 249999999999⟩).map PNode6.src = C549NLI480.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI480.c549Cert C549NLI480.ctxC
      C549NLI480.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI480.c549Cert C549NLI480.ctxC
      C549NLI480.sStepC C549NLI480.preC C549NLI480.hstepC
      C549NLI480.c549Check
      (hpre610_of_preC C549NLI480.piLit C549NLI480.preC fun _ => rfl)
      C549NLI480.piSJet rfl (fun _ _ => rfl) ⟨(68587029917747 : Int), 999999999999⟩ ⟨(17146757479437 : Int), 249999999999⟩ ⟨(11006977483857 : Int), 199999999999⟩ ⟨(19967978291227 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI480.leaf_pos x hmem

/-- Leaf `481` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI481.ctxC.D := hx
  have hsrc : (pnodes ⟨(66021273360181 : Int), 999999999999⟩ ⟨(33010636680091 : Int), 499999999999⟩ ⟨(10529239732843 : Int), 199999999999⟩ ⟨(9638784640717 : Int), 124999999999⟩).map PNode6.src = C549NLI481.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI481.c549Cert C549NLI481.ctxC
      C549NLI481.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI481.c549Cert C549NLI481.ctxC
      C549NLI481.sStepC C549NLI481.preC C549NLI481.hstepC
      C549NLI481.c549Check
      (hpre610_of_preC C549NLI481.piLit C549NLI481.preC fun _ => rfl)
      C549NLI481.piSJet rfl (fun _ _ => rfl) ⟨(66021273360181 : Int), 999999999999⟩ ⟨(33010636680091 : Int), 499999999999⟩ ⟨(10529239732843 : Int), 199999999999⟩ ⟨(9638784640717 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI481.leaf_pos x hmem

/-- Leaf `482` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI482.ctxC.D := hx
  have hsrc : (pnodes ⟨(68757309077579 : Int), 999999999999⟩ ⟨(3437865453879 : Int), 49999999999⟩ ⟨(11063895839587 : Int), 199999999999⟩ ⟨(19992014537761 : Int), 249999999999⟩).map PNode6.src = C549NLI482.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI482.c549Cert C549NLI482.ctxC
      C549NLI482.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI482.c549Cert C549NLI482.ctxC
      C549NLI482.sStepC C549NLI482.preC C549NLI482.hstepC
      C549NLI482.c549Check
      (hpre610_of_preC C549NLI482.piLit C549NLI482.preC fun _ => rfl)
      C549NLI482.piSJet rfl (fun _ _ => rfl) ⟨(68757309077579 : Int), 999999999999⟩ ⟨(3437865453879 : Int), 49999999999⟩ ⟨(11063895839587 : Int), 199999999999⟩ ⟨(19992014537761 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI482.leaf_pos x hmem

/-- Leaf `483` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI483.ctxC.D := hx
  have hsrc : (pnodes ⟨(33626458882873 : Int), 499999999999⟩ ⟨(67252917765747 : Int), 999999999999⟩ ⟨(3349290164651 : Int), 62499999999⟩ ⟨(78575869556839 : Int), 999999999999⟩).map PNode6.src = C549NLI483.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI483.c549Cert C549NLI483.ctxC
      C549NLI483.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI483.c549Cert C549NLI483.ctxC
      C549NLI483.sStepC C549NLI483.preC C549NLI483.hstepC
      C549NLI483.c549Check
      (hpre610_of_preC C549NLI483.piLit C549NLI483.preC fun _ => rfl)
      C549NLI483.piSJet rfl (fun _ _ => rfl) ⟨(33626458882873 : Int), 499999999999⟩ ⟨(67252917765747 : Int), 999999999999⟩ ⟨(3349290164651 : Int), 62499999999⟩ ⟨(78575869556839 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI483.leaf_pos x hmem

/-- Leaf `484` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI484.ctxC.D := hx
  have hsrc : (pnodes ⟨(175403856899 : Int), 2499999999⟩ ⟨(70161542759601 : Int), 999999999999⟩ ⟨(56490892829273 : Int), 999999999999⟩ ⟨(81572441376767 : Int), 999999999999⟩).map PNode6.src = C549NLI484.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI484.c549Cert C549NLI484.ctxC
      C549NLI484.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI484.c549Cert C549NLI484.ctxC
      C549NLI484.sStepC C549NLI484.preC C549NLI484.hstepC
      C549NLI484.c549Check
      (hpre610_of_preC C549NLI484.piLit C549NLI484.preC fun _ => rfl)
      C549NLI484.piSJet rfl (fun _ _ => rfl) ⟨(175403856899 : Int), 2499999999⟩ ⟨(70161542759601 : Int), 999999999999⟩ ⟨(56490892829273 : Int), 999999999999⟩ ⟨(81572441376767 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI484.leaf_pos x hmem

/-- Leaf `485` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI485.ctxC.D := hx
  have hsrc : (pnodes ⟨(67365076680967 : Int), 999999999999⟩ ⟨(8420634585121 : Int), 124999999999⟩ ⟨(27023847201861 : Int), 499999999999⟩ ⟨(78453513892669 : Int), 999999999999⟩).map PNode6.src = C549NLI485.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI485.c549Cert C549NLI485.ctxC
      C549NLI485.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI485.c549Cert C549NLI485.ctxC
      C549NLI485.sStepC C549NLI485.preC C549NLI485.hstepC
      C549NLI485.c549Check
      (hpre610_of_preC C549NLI485.piLit C549NLI485.preC fun _ => rfl)
      C549NLI485.piSJet rfl (fun _ _ => rfl) ⟨(67365076680967 : Int), 999999999999⟩ ⟨(8420634585121 : Int), 124999999999⟩ ⟨(27023847201861 : Int), 499999999999⟩ ⟨(78453513892669 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI485.leaf_pos x hmem

/-- Leaf `486` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI486.ctxC.D := hx
  have hsrc : (pnodes ⟨(17488765672573 : Int), 249999999999⟩ ⟨(69955062690293 : Int), 999999999999⟩ ⟨(56568890561231 : Int), 999999999999⟩ ⟨(81162689782171 : Int), 999999999999⟩).map PNode6.src = C549NLI486.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI486.c549Cert C549NLI486.ctxC
      C549NLI486.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI486.c549Cert C549NLI486.ctxC
      C549NLI486.sStepC C549NLI486.preC C549NLI486.hstepC
      C549NLI486.c549Check
      (hpre610_of_preC C549NLI486.piLit C549NLI486.preC fun _ => rfl)
      C549NLI486.piSJet rfl (fun _ _ => rfl) ⟨(17488765672573 : Int), 249999999999⟩ ⟨(69955062690293 : Int), 999999999999⟩ ⟨(56568890561231 : Int), 999999999999⟩ ⟨(81162689782171 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI486.leaf_pos x hmem

/-- Leaf `487` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI487.ctxC.D := hx
  have hsrc : (pnodes ⟨(68500339007509 : Int), 999999999999⟩ ⟨(6850033900751 : Int), 99999999999⟩ ⟨(54895082209051 : Int), 999999999999⟩ ⟨(15963862737507 : Int), 199999999999⟩).map PNode6.src = C549NLI487.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI487.c549Cert C549NLI487.ctxC
      C549NLI487.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI487.c549Cert C549NLI487.ctxC
      C549NLI487.sStepC C549NLI487.preC C549NLI487.hstepC
      C549NLI487.c549Check
      (hpre610_of_preC C549NLI487.piLit C549NLI487.preC fun _ => rfl)
      C549NLI487.piSJet rfl (fun _ _ => rfl) ⟨(68500339007509 : Int), 999999999999⟩ ⟨(6850033900751 : Int), 99999999999⟩ ⟨(54895082209051 : Int), 999999999999⟩ ⟨(15963862737507 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI487.leaf_pos x hmem

/-- Leaf `488` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI488.ctxC.D := hx
  have hsrc : (pnodes ⟨(4455878846931 : Int), 62499999999⟩ ⟨(71294061550897 : Int), 999999999999⟩ ⟨(28822102309301 : Int), 499999999999⟩ ⟨(20680353144251 : Int), 249999999999⟩).map PNode6.src = C549NLI488.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI488.c549Cert C549NLI488.ctxC
      C549NLI488.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI488.c549Cert C549NLI488.ctxC
      C549NLI488.sStepC C549NLI488.preC C549NLI488.hstepC
      C549NLI488.c549Check
      (hpre610_of_preC C549NLI488.piLit C549NLI488.preC fun _ => rfl)
      C549NLI488.piSJet rfl (fun _ _ => rfl) ⟨(4455878846931 : Int), 62499999999⟩ ⟨(71294061550897 : Int), 999999999999⟩ ⟨(28822102309301 : Int), 499999999999⟩ ⟨(20680353144251 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI488.leaf_pos x hmem

/-- Leaf `489` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI489.ctxC.D := hx
  have hsrc : (pnodes ⟨(68685253348841 : Int), 999999999999⟩ ⟨(34342626674421 : Int), 499999999999⟩ ⟨(55221675777367 : Int), 999999999999⟩ ⟨(79911792493527 : Int), 999999999999⟩).map PNode6.src = C549NLI489.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI489.c549Cert C549NLI489.ctxC
      C549NLI489.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI489.c549Cert C549NLI489.ctxC
      C549NLI489.sStepC C549NLI489.preC C549NLI489.hstepC
      C549NLI489.c549Check
      (hpre610_of_preC C549NLI489.piLit C549NLI489.preC fun _ => rfl)
      C549NLI489.piSJet rfl (fun _ _ => rfl) ⟨(68685253348841 : Int), 999999999999⟩ ⟨(34342626674421 : Int), 499999999999⟩ ⟨(55221675777367 : Int), 999999999999⟩ ⟨(79911792493527 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI489.leaf_pos x hmem

/-- Leaf `490` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI490.ctxC.D := hx
  have hsrc : (pnodes ⟨(71444029745499 : Int), 999999999999⟩ ⟨(142888059491 : Int), 1999999999⟩ ⟨(11579527478773 : Int), 199999999999⟩ ⟨(4140157713409 : Int), 49999999999⟩).map PNode6.src = C549NLI490.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI490.c549Cert C549NLI490.ctxC
      C549NLI490.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI490.c549Cert C549NLI490.ctxC
      C549NLI490.sStepC C549NLI490.preC C549NLI490.hstepC
      C549NLI490.c549Check
      (hpre610_of_preC C549NLI490.piLit C549NLI490.preC fun _ => rfl)
      C549NLI490.piSJet rfl (fun _ _ => rfl) ⟨(71444029745499 : Int), 999999999999⟩ ⟨(142888059491 : Int), 1999999999⟩ ⟨(11579527478773 : Int), 199999999999⟩ ⟨(4140157713409 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI490.leaf_pos x hmem

/-- Leaf `491` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI491.ctxC.D := hx
  have hsrc : (pnodes ⟨(8752530914699 : Int), 124999999999⟩ ⟨(70020247317593 : Int), 999999999999⟩ ⟨(14073473044751 : Int), 249999999999⟩ ⟨(81465746005129 : Int), 999999999999⟩).map PNode6.src = C549NLI491.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI491.c549Cert C549NLI491.ctxC
      C549NLI491.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI491.c549Cert C549NLI491.ctxC
      C549NLI491.sStepC C549NLI491.preC C549NLI491.hstepC
      C549NLI491.c549Check
      (hpre610_of_preC C549NLI491.piLit C549NLI491.preC fun _ => rfl)
      C549NLI491.piSJet rfl (fun _ _ => rfl) ⟨(8752530914699 : Int), 124999999999⟩ ⟨(70020247317593 : Int), 999999999999⟩ ⟨(14073473044751 : Int), 249999999999⟩ ⟨(81465746005129 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI491.leaf_pos x hmem

/-- Leaf `492` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI492.ctxC.D := hx
  have hsrc : (pnodes ⟨(18241967276049 : Int), 249999999999⟩ ⟨(72967869104197 : Int), 999999999999⟩ ⟨(11841528289739 : Int), 199999999999⟩ ⟨(84516714543913 : Int), 999999999999⟩).map PNode6.src = C549NLI492.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI492.c549Cert C549NLI492.ctxC
      C549NLI492.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI492.c549Cert C549NLI492.ctxC
      C549NLI492.sStepC C549NLI492.preC C549NLI492.hstepC
      C549NLI492.c549Check
      (hpre610_of_preC C549NLI492.piLit C549NLI492.preC fun _ => rfl)
      C549NLI492.piSJet rfl (fun _ _ => rfl) ⟨(18241967276049 : Int), 249999999999⟩ ⟨(72967869104197 : Int), 999999999999⟩ ⟨(11841528289739 : Int), 199999999999⟩ ⟨(84516714543913 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI492.leaf_pos x hmem

/-- Leaf `493` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI493.ctxC.D := hx
  have hsrc : (pnodes ⟨(12249887005113 : Int), 199999999999⟩ ⟨(30624717512783 : Int), 499999999999⟩ ⟨(49041464880901 : Int), 999999999999⟩ ⟨(14279945804151 : Int), 199999999999⟩).map PNode6.src = C549NLI493.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI493.c549Cert C549NLI493.ctxC
      C549NLI493.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI493.c549Cert C549NLI493.ctxC
      C549NLI493.sStepC C549NLI493.preC C549NLI493.hstepC
      C549NLI493.c549Check
      (hpre610_of_preC C549NLI493.piLit C549NLI493.preC fun _ => rfl)
      C549NLI493.piSJet rfl (fun _ _ => rfl) ⟨(12249887005113 : Int), 199999999999⟩ ⟨(30624717512783 : Int), 499999999999⟩ ⟨(49041464880901 : Int), 999999999999⟩ ⟨(14279945804151 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI493.leaf_pos x hmem

/-- Leaf `494` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI494.ctxC.D := hx
  have hsrc : (pnodes ⟨(6235950017 : Int), 97656249⟩ ⟨(63856128174081 : Int), 999999999999⟩ ⟨(805531601229 : Int), 15624999999⟩ ⟨(7414440624241 : Int), 99999999999⟩).map PNode6.src = C549NLI494.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI494.c549Cert C549NLI494.ctxC
      C549NLI494.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI494.c549Cert C549NLI494.ctxC
      C549NLI494.sStepC C549NLI494.preC C549NLI494.hstepC
      C549NLI494.c549Check
      (hpre610_of_preC C549NLI494.piLit C549NLI494.preC fun _ => rfl)
      C549NLI494.piSJet rfl (fun _ _ => rfl) ⟨(6235950017 : Int), 97656249⟩ ⟨(63856128174081 : Int), 999999999999⟩ ⟨(805531601229 : Int), 15624999999⟩ ⟨(7414440624241 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI494.leaf_pos x hmem

/-- Leaf `495` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI495.ctxC.D := hx
  have hsrc : (pnodes ⟨(62787345155213 : Int), 999999999999⟩ ⟨(31393672577607 : Int), 499999999999⟩ ⟨(25201959049471 : Int), 499999999999⟩ ⟨(73102301356079 : Int), 999999999999⟩).map PNode6.src = C549NLI495.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI495.c549Cert C549NLI495.ctxC
      C549NLI495.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI495.c549Cert C549NLI495.ctxC
      C549NLI495.sStepC C549NLI495.preC C549NLI495.hstepC
      C549NLI495.c549Check
      (hpre610_of_preC C549NLI495.piLit C549NLI495.preC fun _ => rfl)
      C549NLI495.piSJet rfl (fun _ _ => rfl) ⟨(62787345155213 : Int), 999999999999⟩ ⟨(31393672577607 : Int), 499999999999⟩ ⟨(25201959049471 : Int), 499999999999⟩ ⟨(73102301356079 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI495.leaf_pos x hmem

/-- Leaf `496` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI496.ctxC.D := hx
  have hsrc : (pnodes ⟨(16365195542223 : Int), 249999999999⟩ ⟨(65460782168893 : Int), 999999999999⟩ ⟨(5300142085647 : Int), 99999999999⟩ ⟨(18975440363009 : Int), 249999999999⟩).map PNode6.src = C549NLI496.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI496.c549Cert C549NLI496.ctxC
      C549NLI496.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI496.c549Cert C549NLI496.ctxC
      C549NLI496.sStepC C549NLI496.preC C549NLI496.hstepC
      C549NLI496.c549Check
      (hpre610_of_preC C549NLI496.piLit C549NLI496.preC fun _ => rfl)
      C549NLI496.piSJet rfl (fun _ _ => rfl) ⟨(16365195542223 : Int), 249999999999⟩ ⟨(65460782168893 : Int), 999999999999⟩ ⟨(5300142085647 : Int), 99999999999⟩ ⟨(18975440363009 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI496.leaf_pos x hmem

/-- Leaf `497` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI497.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(50527018420421 : Int), 999999999999⟩ ⟨(70771625468319 : Int), 999999999999⟩).map PNode6.src = C549NLI497.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI497.c549Cert C549NLI497.ctxC
      C549NLI497.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI497.c549Cert C549NLI497.ctxC
      C549NLI497.sStepC C549NLI497.preC C549NLI497.hstepC
      C549NLI497.c549Check
      (hpre610_of_preC C549NLI497.piLit C549NLI497.preC fun _ => rfl)
      C549NLI497.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(50527018420421 : Int), 999999999999⟩ ⟨(70771625468319 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI497.leaf_pos x hmem

/-- Leaf `498` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI498.ctxC.D := hx
  have hsrc : (pnodes ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(6334123665983 : Int), 124999999999⟩ ⟨(14265709632167 : Int), 199999999999⟩).map PNode6.src = C549NLI498.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI498.c549Cert C549NLI498.ctxC
      C549NLI498.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI498.c549Cert C549NLI498.ctxC
      C549NLI498.sStepC C549NLI498.preC C549NLI498.hstepC
      C549NLI498.c549Check
      (hpre610_of_preC C549NLI498.piLit C549NLI498.preC fun _ => rfl)
      C549NLI498.piSJet rfl (fun _ _ => rfl) ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(6334123665983 : Int), 124999999999⟩ ⟨(14265709632167 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI498.leaf_pos x hmem

/-- Leaf `499` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI499.ctxC.D := hx
  have hsrc : (pnodes ⟨(64602973906199 : Int), 999999999999⟩ ⟨(323014869531 : Int), 4999999999⟩ ⟨(26076525524761 : Int), 499999999999⟩ ⟨(75014316908683 : Int), 999999999999⟩).map PNode6.src = C549NLI499.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI499.c549Cert C549NLI499.ctxC
      C549NLI499.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI499.c549Cert C549NLI499.ctxC
      C549NLI499.sStepC C549NLI499.preC C549NLI499.hstepC
      C549NLI499.c549Check
      (hpre610_of_preC C549NLI499.piLit C549NLI499.preC fun _ => rfl)
      C549NLI499.piSJet rfl (fun _ _ => rfl) ⟨(64602973906199 : Int), 999999999999⟩ ⟨(323014869531 : Int), 4999999999⟩ ⟨(26076525524761 : Int), 499999999999⟩ ⟨(75014316908683 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI499.leaf_pos x hmem

/-- Leaf `500` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI500.ctxC.D := hx
  have hsrc : (pnodes ⟨(1270935064239 : Int), 19999999999⟩ ⟨(63546753211951 : Int), 999999999999⟩ ⟨(10203757911099 : Int), 199999999999⟩ ⟨(18495713692389 : Int), 249999999999⟩).map PNode6.src = C549NLI500.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI500.c549Cert C549NLI500.ctxC
      C549NLI500.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI500.c549Cert C549NLI500.ctxC
      C549NLI500.sStepC C549NLI500.preC C549NLI500.hstepC
      C549NLI500.c549Check
      (hpre610_of_preC C549NLI500.piLit C549NLI500.preC fun _ => rfl)
      C549NLI500.piSJet rfl (fun _ _ => rfl) ⟨(1270935064239 : Int), 19999999999⟩ ⟨(63546753211951 : Int), 999999999999⟩ ⟨(10203757911099 : Int), 199999999999⟩ ⟨(18495713692389 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI500.leaf_pos x hmem

/-- Leaf `501` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI501.ctxC.D := hx
  have hsrc : (pnodes ⟨(66447177359139 : Int), 999999999999⟩ ⟨(3322358867957 : Int), 49999999999⟩ ⟨(53847063458883 : Int), 999999999999⟩ ⟨(15402530330889 : Int), 199999999999⟩).map PNode6.src = C549NLI501.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI501.c549Cert C549NLI501.ctxC
      C549NLI501.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI501.c549Cert C549NLI501.ctxC
      C549NLI501.sStepC C549NLI501.preC C549NLI501.hstepC
      C549NLI501.c549Check
      (hpre610_of_preC C549NLI501.piLit C549NLI501.preC fun _ => rfl)
      C549NLI501.piSJet rfl (fun _ _ => rfl) ⟨(66447177359139 : Int), 999999999999⟩ ⟨(3322358867957 : Int), 49999999999⟩ ⟨(53847063458883 : Int), 999999999999⟩ ⟨(15402530330889 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI501.leaf_pos x hmem

/-- Leaf `502` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI502.ctxC.D := hx
  have hsrc : (pnodes ⟨(1597085168969 : Int), 24999999999⟩ ⟨(63883406758761 : Int), 999999999999⟩ ⟨(50341208451 : Int), 976562499⟩ ⟨(14838920365523 : Int), 199999999999⟩).map PNode6.src = C549NLI502.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI502.c549Cert C549NLI502.ctxC
      C549NLI502.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI502.c549Cert C549NLI502.ctxC
      C549NLI502.sStepC C549NLI502.preC C549NLI502.hstepC
      C549NLI502.c549Check
      (hpre610_of_preC C549NLI502.piLit C549NLI502.preC fun _ => rfl)
      C549NLI502.piSJet rfl (fun _ _ => rfl) ⟨(1597085168969 : Int), 24999999999⟩ ⟨(63883406758761 : Int), 999999999999⟩ ⟨(50341208451 : Int), 976562499⟩ ⟨(14838920365523 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI502.leaf_pos x hmem

/-- Leaf `503` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI503.ctxC.D := hx
  have hsrc : (pnodes ⟨(16626187862229 : Int), 249999999999⟩ ⟨(66504751448917 : Int), 999999999999⟩ ⟨(54063281523663 : Int), 999999999999⟩ ⟨(76960545225833 : Int), 999999999999⟩).map PNode6.src = C549NLI503.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI503.c549Cert C549NLI503.ctxC
      C549NLI503.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI503.c549Cert C549NLI503.ctxC
      C549NLI503.sStepC C549NLI503.preC C549NLI503.hstepC
      C549NLI503.c549Check
      (hpre610_of_preC C549NLI503.piLit C549NLI503.preC fun _ => rfl)
      C549NLI503.piSJet rfl (fun _ _ => rfl) ⟨(16626187862229 : Int), 249999999999⟩ ⟨(66504751448917 : Int), 999999999999⟩ ⟨(54063281523663 : Int), 999999999999⟩ ⟨(76960545225833 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI503.leaf_pos x hmem

/-- Leaf `504` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI504.ctxC.D := hx
  have hsrc : (pnodes ⟨(65500693376057 : Int), 999999999999⟩ ⟨(32750346688029 : Int), 499999999999⟩ ⟨(10598934529449 : Int), 199999999999⟩ ⟨(15195060166383 : Int), 199999999999⟩).map PNode6.src = C549NLI504.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI504.c549Cert C549NLI504.ctxC
      C549NLI504.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI504.c549Cert C549NLI504.ctxC
      C549NLI504.sStepC C549NLI504.preC C549NLI504.hstepC
      C549NLI504.c549Check
      (hpre610_of_preC C549NLI504.piLit C549NLI504.preC fun _ => rfl)
      C549NLI504.piSJet rfl (fun _ _ => rfl) ⟨(65500693376057 : Int), 999999999999⟩ ⟨(32750346688029 : Int), 499999999999⟩ ⟨(10598934529449 : Int), 199999999999⟩ ⟨(15195060166383 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI504.leaf_pos x hmem

/-- Leaf `505` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI505.ctxC.D := hx
  have hsrc : (pnodes ⟨(13641655572153 : Int), 199999999999⟩ ⟨(34104138930383 : Int), 499999999999⟩ ⟨(695173536009 : Int), 12499999999⟩ ⟨(78815191228547 : Int), 999999999999⟩).map PNode6.src = C549NLI505.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI505.c549Cert C549NLI505.ctxC
      C549NLI505.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI505.c549Cert C549NLI505.ctxC
      C549NLI505.sStepC C549NLI505.preC C549NLI505.hstepC
      C549NLI505.c549Check
      (hpre610_of_preC C549NLI505.piLit C549NLI505.preC fun _ => rfl)
      C549NLI505.piSJet rfl (fun _ _ => rfl) ⟨(13641655572153 : Int), 199999999999⟩ ⟨(34104138930383 : Int), 499999999999⟩ ⟨(695173536009 : Int), 12499999999⟩ ⟨(78815191228547 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI505.leaf_pos x hmem

/-- Leaf `506` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI506.ctxC.D := hx
  have hsrc : (pnodes ⟨(32287999643073 : Int), 499999999999⟩ ⟨(64575999286147 : Int), 999999999999⟩ ⟨(6510774275111 : Int), 124999999999⟩ ⟨(75014316908683 : Int), 999999999999⟩).map PNode6.src = C549NLI506.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI506.c549Cert C549NLI506.ctxC
      C549NLI506.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI506.c549Cert C549NLI506.ctxC
      C549NLI506.sStepC C549NLI506.preC C549NLI506.hstepC
      C549NLI506.c549Check
      (hpre610_of_preC C549NLI506.piLit C549NLI506.preC fun _ => rfl)
      C549NLI506.piSJet rfl (fun _ _ => rfl) ⟨(32287999643073 : Int), 499999999999⟩ ⟨(64575999286147 : Int), 999999999999⟩ ⟨(6510774275111 : Int), 124999999999⟩ ⟨(75014316908683 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI506.leaf_pos x hmem

/-- Leaf `507` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI507.ctxC.D := hx
  have hsrc : (pnodes ⟨(67450061441003 : Int), 999999999999⟩ ⟨(16862515360251 : Int), 249999999999⟩ ⟨(13715476431061 : Int), 249999999999⟩ ⟨(9754160071713 : Int), 124999999999⟩).map PNode6.src = C549NLI507.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI507.c549Cert C549NLI507.ctxC
      C549NLI507.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI507.c549Cert C549NLI507.ctxC
      C549NLI507.sStepC C549NLI507.preC C549NLI507.hstepC
      C549NLI507.c549Check
      (hpre610_of_preC C549NLI507.piLit C549NLI507.preC fun _ => rfl)
      C549NLI507.piSJet rfl (fun _ _ => rfl) ⟨(67450061441003 : Int), 999999999999⟩ ⟨(16862515360251 : Int), 249999999999⟩ ⟨(13715476431061 : Int), 249999999999⟩ ⟨(9754160071713 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI507.leaf_pos x hmem

/-- Leaf `508` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI508.ctxC.D := hx
  have hsrc : (pnodes ⟨(33203917496343 : Int), 499999999999⟩ ⟨(66407834992687 : Int), 999999999999⟩ ⟨(1679684616853 : Int), 31249999999⟩ ⟨(15402530330889 : Int), 199999999999⟩).map PNode6.src = C549NLI508.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI508.c549Cert C549NLI508.ctxC
      C549NLI508.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI508.c549Cert C549NLI508.ctxC
      C549NLI508.sStepC C549NLI508.preC C549NLI508.hstepC
      C549NLI508.c549Check
      (hpre610_of_preC C549NLI508.piLit C549NLI508.preC fun _ => rfl)
      C549NLI508.piSJet rfl (fun _ _ => rfl) ⟨(33203917496343 : Int), 499999999999⟩ ⟨(66407834992687 : Int), 999999999999⟩ ⟨(1679684616853 : Int), 31249999999⟩ ⟨(15402530330889 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI508.leaf_pos x hmem

/-- Leaf `509` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI509.ctxC.D := hx
  have hsrc : (pnodes ⟨(69351911890133 : Int), 999999999999⟩ ⟨(34675955945067 : Int), 499999999999⟩ ⟨(56610608989871 : Int), 999999999999⟩ ⟨(16018257477553 : Int), 199999999999⟩).map PNode6.src = C549NLI509.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI509.c549Cert C549NLI509.ctxC
      C549NLI509.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI509.c549Cert C549NLI509.ctxC
      C549NLI509.sStepC C549NLI509.preC C549NLI509.hstepC
      C549NLI509.c549Check
      (hpre610_of_preC C549NLI509.piLit C549NLI509.preC fun _ => rfl)
      C549NLI509.piSJet rfl (fun _ _ => rfl) ⟨(69351911890133 : Int), 999999999999⟩ ⟨(34675955945067 : Int), 499999999999⟩ ⟨(56610608989871 : Int), 999999999999⟩ ⟨(16018257477553 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI509.leaf_pos x hmem

/-- Leaf `510` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI510.ctxC.D := hx
  have hsrc : (pnodes ⟨(8486584644497 : Int), 124999999999⟩ ⟨(67892677155977 : Int), 999999999999⟩ ⟨(55182117126679 : Int), 999999999999⟩ ⟨(19643327703429 : Int), 249999999999⟩).map PNode6.src = C549NLI510.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI510.c549Cert C549NLI510.ctxC
      C549NLI510.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI510.c549Cert C549NLI510.ctxC
      C549NLI510.sStepC C549NLI510.preC C549NLI510.hstepC
      C549NLI510.c549Check
      (hpre610_of_preC C549NLI510.piLit C549NLI510.preC fun _ => rfl)
      C549NLI510.piSJet rfl (fun _ _ => rfl) ⟨(8486584644497 : Int), 124999999999⟩ ⟨(67892677155977 : Int), 999999999999⟩ ⟨(55182117126679 : Int), 999999999999⟩ ⟨(19643327703429 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI510.leaf_pos x hmem

/-- Leaf `511` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI511.ctxC.D := hx
  have hsrc : (pnodes ⟨(4423438436421 : Int), 62499999999⟩ ⟨(70775014982737 : Int), 999999999999⟩ ⟨(28988150056019 : Int), 499999999999⟩ ⟨(4079507971843 : Int), 49999999999⟩).map PNode6.src = C549NLI511.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI511.c549Cert C549NLI511.ctxC
      C549NLI511.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI511.c549Cert C549NLI511.ctxC
      C549NLI511.sStepC C549NLI511.preC C549NLI511.hstepC
      C549NLI511.c549Check
      (hpre610_of_preC C549NLI511.piLit C549NLI511.preC fun _ => rfl)
      C549NLI511.piSJet rfl (fun _ _ => rfl) ⟨(4423438436421 : Int), 62499999999⟩ ⟨(70775014982737 : Int), 999999999999⟩ ⟨(28988150056019 : Int), 499999999999⟩ ⟨(4079507971843 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI511.leaf_pos x hmem

/-- Leaf `512` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI512.ctxC.D := hx
  have hsrc : (pnodes ⟨(17357159510947 : Int), 249999999999⟩ ⟨(69428638043789 : Int), 999999999999⟩ ⟨(56488557580077 : Int), 999999999999⟩ ⟨(2509691065041 : Int), 31249999999⟩).map PNode6.src = C549NLI512.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI512.c549Cert C549NLI512.ctxC
      C549NLI512.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI512.c549Cert C549NLI512.ctxC
      C549NLI512.sStepC C549NLI512.preC C549NLI512.hstepC
      C549NLI512.c549Check
      (hpre610_of_preC C549NLI512.piLit C549NLI512.preC fun _ => rfl)
      C549NLI512.piSJet rfl (fun _ _ => rfl) ⟨(17357159510947 : Int), 249999999999⟩ ⟨(69428638043789 : Int), 999999999999⟩ ⟨(56488557580077 : Int), 999999999999⟩ ⟨(2509691065041 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI512.leaf_pos x hmem

/-- Leaf `513` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI513.ctxC.D := hx
  have hsrc : (pnodes ⟨(72408757859331 : Int), 999999999999⟩ ⟨(18102189464833 : Int), 249999999999⟩ ⟨(29710031265289 : Int), 499999999999⟩ ⟨(83398516763339 : Int), 999999999999⟩).map PNode6.src = C549NLI513.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI513.c549Cert C549NLI513.ctxC
      C549NLI513.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI513.c549Cert C549NLI513.ctxC
      C549NLI513.sStepC C549NLI513.preC C549NLI513.hstepC
      C549NLI513.c549Check
      (hpre610_of_preC C549NLI513.piLit C549NLI513.preC fun _ => rfl)
      C549NLI513.piSJet rfl (fun _ _ => rfl) ⟨(72408757859331 : Int), 999999999999⟩ ⟨(18102189464833 : Int), 249999999999⟩ ⟨(29710031265289 : Int), 499999999999⟩ ⟨(83398516763339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI513.leaf_pos x hmem

/-- Leaf `514` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI514.ctxC.D := hx
  have hsrc : (pnodes ⟨(2148402087679 : Int), 31249999999⟩ ⟨(68748866805729 : Int), 999999999999⟩ ⟨(55899525404351 : Int), 999999999999⟩ ⟨(7954908191621 : Int), 99999999999⟩).map PNode6.src = C549NLI514.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI514.c549Cert C549NLI514.ctxC
      C549NLI514.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI514.c549Cert C549NLI514.ctxC
      C549NLI514.sStepC C549NLI514.preC C549NLI514.hstepC
      C549NLI514.c549Check
      (hpre610_of_preC C549NLI514.piLit C549NLI514.preC fun _ => rfl)
      C549NLI514.piSJet rfl (fun _ _ => rfl) ⟨(2148402087679 : Int), 31249999999⟩ ⟨(68748866805729 : Int), 999999999999⟩ ⟨(55899525404351 : Int), 999999999999⟩ ⟨(7954908191621 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI514.leaf_pos x hmem

/-- Leaf `515` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI515.ctxC.D := hx
  have hsrc : (pnodes ⟨(71839984340073 : Int), 999999999999⟩ ⟨(35919992170037 : Int), 499999999999⟩ ⟨(7362715216257 : Int), 124999999999⟩ ⟨(82780153884847 : Int), 999999999999⟩).map PNode6.src = C549NLI515.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI515.c549Cert C549NLI515.ctxC
      C549NLI515.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI515.c549Cert C549NLI515.ctxC
      C549NLI515.sStepC C549NLI515.preC C549NLI515.hstepC
      C549NLI515.c549Check
      (hpre610_of_preC C549NLI515.piLit C549NLI515.preC fun _ => rfl)
      C549NLI515.piSJet rfl (fun _ _ => rfl) ⟨(71839984340073 : Int), 999999999999⟩ ⟨(35919992170037 : Int), 499999999999⟩ ⟨(7362715216257 : Int), 124999999999⟩ ⟨(82780153884847 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI515.leaf_pos x hmem

/-- Leaf `516` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI516.ctxC.D := hx
  have hsrc : (pnodes ⟨(14114020269203 : Int), 199999999999⟩ ⟨(2205315667063 : Int), 31249999999⟩ ⟨(14381493253387 : Int), 249999999999⟩ ⟨(407769568409 : Int), 4999999999⟩).map PNode6.src = C549NLI516.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI516.c549Cert C549NLI516.ctxC
      C549NLI516.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI516.c549Cert C549NLI516.ctxC
      C549NLI516.sStepC C549NLI516.preC C549NLI516.hstepC
      C549NLI516.c549Check
      (hpre610_of_preC C549NLI516.piLit C549NLI516.preC fun _ => rfl)
      C549NLI516.piSJet rfl (fun _ _ => rfl) ⟨(14114020269203 : Int), 199999999999⟩ ⟨(2205315667063 : Int), 31249999999⟩ ⟨(14381493253387 : Int), 249999999999⟩ ⟨(407769568409 : Int), 4999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI516.leaf_pos x hmem

/-- Leaf `517` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI517.ctxC.D := hx
  have hsrc : (pnodes ⟨(9217613206699 : Int), 124999999999⟩ ⟨(73740905653593 : Int), 999999999999⟩ ⟨(7578375209499 : Int), 124999999999⟩ ⟨(84851688262541 : Int), 999999999999⟩).map PNode6.src = C549NLI517.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI517.c549Cert C549NLI517.ctxC
      C549NLI517.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI517.c549Cert C549NLI517.ctxC
      C549NLI517.sStepC C549NLI517.preC C549NLI517.hstepC
      C549NLI517.c549Check
      (hpre610_of_preC C549NLI517.piLit C549NLI517.preC fun _ => rfl)
      C549NLI517.piSJet rfl (fun _ _ => rfl) ⟨(9217613206699 : Int), 124999999999⟩ ⟨(73740905653593 : Int), 999999999999⟩ ⟨(7578375209499 : Int), 124999999999⟩ ⟨(84851688262541 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI517.leaf_pos x hmem

/-- Leaf `518` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI518.ctxC.D := hx
  have hsrc : (pnodes ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(14493560955521 : Int), 249999999999⟩ ⟨(81615892781179 : Int), 999999999999⟩).map PNode6.src = C549NLI518.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI518.c549Cert C549NLI518.ctxC
      C549NLI518.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI518.c549Cert C549NLI518.ctxC
      C549NLI518.sStepC C549NLI518.preC C549NLI518.hstepC
      C549NLI518.c549Check
      (hpre610_of_preC C549NLI518.piLit C549NLI518.preC fun _ => rfl)
      C549NLI518.piSJet rfl (fun _ _ => rfl) ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(14493560955521 : Int), 249999999999⟩ ⟨(81615892781179 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI518.leaf_pos x hmem

/-- Leaf `519` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI519.ctxC.D := hx
  have hsrc : (pnodes ⟨(92132363493 : Int), 1249999999⟩ ⟨(73705890794401 : Int), 999999999999⟩ ⟨(60790258571829 : Int), 999999999999⟩ ⟨(84673851562111 : Int), 999999999999⟩).map PNode6.src = C549NLI519.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI519.c549Cert C549NLI519.ctxC
      C549NLI519.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI519.c549Cert C549NLI519.ctxC
      C549NLI519.sStepC C549NLI519.preC C549NLI519.hstepC
      C549NLI519.c549Check
      (hpre610_of_preC C549NLI519.piLit C549NLI519.preC fun _ => rfl)
      C549NLI519.piSJet rfl (fun _ _ => rfl) ⟨(92132363493 : Int), 1249999999⟩ ⟨(73705890794401 : Int), 999999999999⟩ ⟨(60790258571829 : Int), 999999999999⟩ ⟨(84673851562111 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI519.leaf_pos x hmem

/-- Leaf `520` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI520.ctxC.D := hx
  have hsrc : (pnodes ⟨(72436107186467 : Int), 999999999999⟩ ⟨(18109026796617 : Int), 249999999999⟩ ⟨(29707523294997 : Int), 499999999999⟩ ⟨(41724787259397 : Int), 499999999999⟩).map PNode6.src = C549NLI520.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI520.c549Cert C549NLI520.ctxC
      C549NLI520.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI520.c549Cert C549NLI520.ctxC
      C549NLI520.sStepC C549NLI520.preC C549NLI520.hstepC
      C549NLI520.c549Check
      (hpre610_of_preC C549NLI520.piLit C549NLI520.preC fun _ => rfl)
      C549NLI520.piSJet rfl (fun _ _ => rfl) ⟨(72436107186467 : Int), 999999999999⟩ ⟨(18109026796617 : Int), 249999999999⟩ ⟨(29707523294997 : Int), 499999999999⟩ ⟨(41724787259397 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI520.leaf_pos x hmem

/-- Leaf `521` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI521.ctxC.D := hx
  have hsrc : (pnodes ⟨(37734040403967 : Int), 499999999999⟩ ⟨(15093616161587 : Int), 199999999999⟩ ⟨(62375840913339 : Int), 999999999999⟩ ⟨(43301607683837 : Int), 499999999999⟩).map PNode6.src = C549NLI521.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI521.c549Cert C549NLI521.ctxC
      C549NLI521.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI521.c549Cert C549NLI521.ctxC
      C549NLI521.sStepC C549NLI521.preC C549NLI521.hstepC
      C549NLI521.c549Check
      (hpre610_of_preC C549NLI521.piLit C549NLI521.preC fun _ => rfl)
      C549NLI521.piSJet rfl (fun _ _ => rfl) ⟨(37734040403967 : Int), 499999999999⟩ ⟨(15093616161587 : Int), 199999999999⟩ ⟨(62375840913339 : Int), 999999999999⟩ ⟨(43301607683837 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI521.leaf_pos x hmem

/-- Leaf `522` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI522.ctxC.D := hx
  have hsrc : (pnodes ⟨(71826197485199 : Int), 999999999999⟩ ⟨(179565493713 : Int), 2499999999⟩ ⟨(11773616968743 : Int), 199999999999⟩ ⟨(82780153884847 : Int), 999999999999⟩).map PNode6.src = C549NLI522.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI522.c549Cert C549NLI522.ctxC
      C549NLI522.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI522.c549Cert C549NLI522.ctxC
      C549NLI522.sStepC C549NLI522.preC C549NLI522.hstepC
      C549NLI522.c549Check
      (hpre610_of_preC C549NLI522.piLit C549NLI522.preC fun _ => rfl)
      C549NLI522.piSJet rfl (fun _ _ => rfl) ⟨(71826197485199 : Int), 999999999999⟩ ⟨(179565493713 : Int), 2499999999⟩ ⟨(11773616968743 : Int), 199999999999⟩ ⟨(82780153884847 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI522.leaf_pos x hmem

/-- Leaf `523` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI523.ctxC.D := hx
  have hsrc : (pnodes ⟨(9370272533457 : Int), 124999999999⟩ ⟨(74962180267657 : Int), 999999999999⟩ ⟨(61903857259047 : Int), 999999999999⟩ ⟨(43030714023279 : Int), 499999999999⟩).map PNode6.src = C549NLI523.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI523.c549Cert C549NLI523.ctxC
      C549NLI523.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI523.c549Cert C549NLI523.ctxC
      C549NLI523.sStepC C549NLI523.preC C549NLI523.hstepC
      C549NLI523.c549Check
      (hpre610_of_preC C549NLI523.piLit C549NLI523.preC fun _ => rfl)
      C549NLI523.piSJet rfl (fun _ _ => rfl) ⟨(9370272533457 : Int), 124999999999⟩ ⟨(74962180267657 : Int), 999999999999⟩ ⟨(61903857259047 : Int), 999999999999⟩ ⟨(43030714023279 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI523.leaf_pos x hmem

/-- Leaf `524` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI524.ctxC.D := hx
  have hsrc : (pnodes ⟨(73714040433379 : Int), 999999999999⟩ ⟨(3685702021669 : Int), 49999999999⟩ ⟨(30280812873107 : Int), 499999999999⟩ ⟨(84851688262541 : Int), 999999999999⟩).map PNode6.src = C549NLI524.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI524.c549Cert C549NLI524.ctxC
      C549NLI524.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI524.c549Cert C549NLI524.ctxC
      C549NLI524.sStepC C549NLI524.preC C549NLI524.hstepC
      C549NLI524.c549Check
      (hpre610_of_preC C549NLI524.piLit C549NLI524.preC fun _ => rfl)
      C549NLI524.piSJet rfl (fun _ _ => rfl) ⟨(73714040433379 : Int), 999999999999⟩ ⟨(3685702021669 : Int), 49999999999⟩ ⟨(30280812873107 : Int), 499999999999⟩ ⟨(84851688262541 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI524.leaf_pos x hmem

/-- Leaf `525` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI525.ctxC.D := hx
  have hsrc : (pnodes ⟨(7694837419741 : Int), 99999999999⟩ ⟨(76948374197411 : Int), 999999999999⟩ ⟨(31858784964931 : Int), 499999999999⟩ ⟨(44108320829189 : Int), 499999999999⟩).map PNode6.src = C549NLI525.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI525.c549Cert C549NLI525.ctxC
      C549NLI525.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI525.c549Cert C549NLI525.ctxC
      C549NLI525.sStepC C549NLI525.preC C549NLI525.hstepC
      C549NLI525.c549Check
      (hpre610_of_preC C549NLI525.piLit C549NLI525.preC fun _ => rfl)
      C549NLI525.piSJet rfl (fun _ _ => rfl) ⟨(7694837419741 : Int), 99999999999⟩ ⟨(76948374197411 : Int), 999999999999⟩ ⟨(31858784964931 : Int), 499999999999⟩ ⟨(44108320829189 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI525.leaf_pos x hmem

/-- Leaf `526` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI526.ctxC.D := hx
  have hsrc : (pnodes ⟨(3938763665449 : Int), 62499999999⟩ ⟨(12604043729437 : Int), 199999999999⟩ ⟨(50193867817501 : Int), 999999999999⟩ ⟨(575356098877 : Int), 7812499999⟩).map PNode6.src = C549NLI526.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI526.c549Cert C549NLI526.ctxC
      C549NLI526.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI526.c549Cert C549NLI526.ctxC
      C549NLI526.sStepC C549NLI526.preC C549NLI526.hstepC
      C549NLI526.c549Check
      (hpre610_of_preC C549NLI526.piLit C549NLI526.preC fun _ => rfl)
      C549NLI526.piSJet rfl (fun _ _ => rfl) ⟨(3938763665449 : Int), 62499999999⟩ ⟨(12604043729437 : Int), 199999999999⟩ ⟨(50193867817501 : Int), 999999999999⟩ ⟨(575356098877 : Int), 7812499999⟩ hsrc
  rw [← hgen]
  exact C549NLI526.leaf_pos x hmem

/-- Leaf `527` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI527.ctxC.D := hx
  have hsrc : (pnodes ⟨(16095190683913 : Int), 249999999999⟩ ⟨(64380762735653 : Int), 999999999999⟩ ⟨(2568010848977 : Int), 49999999999⟩ ⟨(18794768774621 : Int), 249999999999⟩).map PNode6.src = C549NLI527.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI527.c549Cert C549NLI527.ctxC
      C549NLI527.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI527.c549Cert C549NLI527.ctxC
      C549NLI527.sStepC C549NLI527.preC C549NLI527.hstepC
      C549NLI527.c549Check
      (hpre610_of_preC C549NLI527.piLit C549NLI527.preC fun _ => rfl)
      C549NLI527.piSJet rfl (fun _ _ => rfl) ⟨(16095190683913 : Int), 249999999999⟩ ⟨(64380762735653 : Int), 999999999999⟩ ⟨(2568010848977 : Int), 49999999999⟩ ⟨(18794768774621 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI527.leaf_pos x hmem

/-- Leaf `528` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI528.ctxC.D := hx
  have hsrc : (pnodes ⟨(16095190683913 : Int), 249999999999⟩ ⟨(64380762735653 : Int), 999999999999⟩ ⟨(12851085560397 : Int), 249999999999⟩ ⟨(4696806935451 : Int), 62499999999⟩).map PNode6.src = C549NLI528.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI528.c549Cert C549NLI528.ctxC
      C549NLI528.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI528.c549Cert C549NLI528.ctxC
      C549NLI528.sStepC C549NLI528.preC C549NLI528.hstepC
      C549NLI528.c549Check
      (hpre610_of_preC C549NLI528.piLit C549NLI528.preC fun _ => rfl)
      C549NLI528.piSJet rfl (fun _ _ => rfl) ⟨(16095190683913 : Int), 249999999999⟩ ⟨(64380762735653 : Int), 999999999999⟩ ⟨(12851085560397 : Int), 249999999999⟩ ⟨(4696806935451 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI528.leaf_pos x hmem

/-- Leaf `529` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI529.ctxC.D := hx
  have hsrc : (pnodes ⟨(65893382414631 : Int), 999999999999⟩ ⟨(8236672801829 : Int), 124999999999⟩ ⟨(26368020179781 : Int), 499999999999⟩ ⟨(76829588956837 : Int), 999999999999⟩).map PNode6.src = C549NLI529.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI529.c549Cert C549NLI529.ctxC
      C549NLI529.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI529.c549Cert C549NLI529.ctxC
      C549NLI529.sStepC C549NLI529.preC C549NLI529.hstepC
      C549NLI529.c549Check
      (hpre610_of_preC C549NLI529.piLit C549NLI529.preC fun _ => rfl)
      C549NLI529.piSJet rfl (fun _ _ => rfl) ⟨(65893382414631 : Int), 999999999999⟩ ⟨(8236672801829 : Int), 124999999999⟩ ⟨(26368020179781 : Int), 499999999999⟩ ⟨(76829588956837 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI529.leaf_pos x hmem

/-- Leaf `530` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI530.ctxC.D := hx
  have hsrc : (pnodes ⟨(125510702413 : Int), 1953124999⟩ ⟨(64261479635457 : Int), 999999999999⟩ ⟨(25632907686161 : Int), 499999999999⟩ ⟨(75039267747543 : Int), 999999999999⟩).map PNode6.src = C549NLI530.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI530.c549Cert C549NLI530.ctxC
      C549NLI530.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI530.c549Cert C549NLI530.ctxC
      C549NLI530.sStepC C549NLI530.preC C549NLI530.hstepC
      C549NLI530.c549Check
      (hpre610_of_preC C549NLI530.piLit C549NLI530.preC fun _ => rfl)
      C549NLI530.piSJet rfl (fun _ _ => rfl) ⟨(125510702413 : Int), 1953124999⟩ ⟨(64261479635457 : Int), 999999999999⟩ ⟨(25632907686161 : Int), 499999999999⟩ ⟨(75039267747543 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI530.leaf_pos x hmem

/-- Leaf `531` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI531.ctxC.D := hx
  have hsrc : (pnodes ⟨(65803324796513 : Int), 999999999999⟩ ⟨(32901662398257 : Int), 499999999999⟩ ⟨(2631706637823 : Int), 49999999999⟩ ⟨(38372526557181 : Int), 499999999999⟩).map PNode6.src = C549NLI531.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI531.c549Cert C549NLI531.ctxC
      C549NLI531.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI531.c549Cert C549NLI531.ctxC
      C549NLI531.sStepC C549NLI531.preC C549NLI531.hstepC
      C549NLI531.c549Check
      (hpre610_of_preC C549NLI531.piLit C549NLI531.preC fun _ => rfl)
      C549NLI531.piSJet rfl (fun _ _ => rfl) ⟨(65803324796513 : Int), 999999999999⟩ ⟨(32901662398257 : Int), 499999999999⟩ ⟨(2631706637823 : Int), 49999999999⟩ ⟨(38372526557181 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI531.leaf_pos x hmem

/-- Leaf `532` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI532.ctxC.D := hx
  have hsrc : (pnodes ⟨(65803324796513 : Int), 999999999999⟩ ⟨(32901662398257 : Int), 499999999999⟩ ⟨(52659519113831 : Int), 999999999999⟩ ⟨(4795477261853 : Int), 62499999999⟩).map PNode6.src = C549NLI532.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI532.c549Cert C549NLI532.ctxC
      C549NLI532.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI532.c549Cert C549NLI532.ctxC
      C549NLI532.sStepC C549NLI532.preC C549NLI532.hstepC
      C549NLI532.c549Check
      (hpre610_of_preC C549NLI532.piLit C549NLI532.preC fun _ => rfl)
      C549NLI532.piSJet rfl (fun _ _ => rfl) ⟨(65803324796513 : Int), 999999999999⟩ ⟨(32901662398257 : Int), 499999999999⟩ ⟨(52659519113831 : Int), 999999999999⟩ ⟨(4795477261853 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI532.leaf_pos x hmem

/-- Leaf `533` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI533.ctxC.D := hx
  have hsrc : (pnodes ⟨(33742917505543 : Int), 499999999999⟩ ⟨(67485835011087 : Int), 999999999999⟩ ⟨(54207561765211 : Int), 999999999999⟩ ⟨(15710144622833 : Int), 199999999999⟩).map PNode6.src = C549NLI533.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI533.c549Cert C549NLI533.ctxC
      C549NLI533.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI533.c549Cert C549NLI533.ctxC
      C549NLI533.sStepC C549NLI533.preC C549NLI533.hstepC
      C549NLI533.c549Check
      (hpre610_of_preC C549NLI533.piLit C549NLI533.preC fun _ => rfl)
      C549NLI533.piSJet rfl (fun _ _ => rfl) ⟨(33742917505543 : Int), 499999999999⟩ ⟨(67485835011087 : Int), 999999999999⟩ ⟨(54207561765211 : Int), 999999999999⟩ ⟨(15710144622833 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI533.leaf_pos x hmem

/-- Leaf `534` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI534.ctxC.D := hx
  have hsrc : (pnodes ⟨(8145871320021 : Int), 124999999999⟩ ⟨(65166970560169 : Int), 999999999999⟩ ⟨(52133120908611 : Int), 999999999999⟩ ⟨(18999351647339 : Int), 249999999999⟩).map PNode6.src = C549NLI534.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI534.c549Cert C549NLI534.ctxC
      C549NLI534.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI534.c549Cert C549NLI534.ctxC
      C549NLI534.sStepC C549NLI534.preC C549NLI534.hstepC
      C549NLI534.c549Check
      (hpre610_of_preC C549NLI534.piLit C549NLI534.preC fun _ => rfl)
      C549NLI534.piSJet rfl (fun _ _ => rfl) ⟨(8145871320021 : Int), 124999999999⟩ ⟨(65166970560169 : Int), 999999999999⟩ ⟨(52133120908611 : Int), 999999999999⟩ ⟨(18999351647339 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI534.leaf_pos x hmem

/-- Leaf `535` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI535.ctxC.D := hx
  have hsrc : (pnodes ⟨(6644427645399 : Int), 99999999999⟩ ⟨(66444276453991 : Int), 999999999999⟩ ⟨(26572209829787 : Int), 499999999999⟩ ⟨(77494221759017 : Int), 999999999999⟩).map PNode6.src = C549NLI535.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI535.c549Cert C549NLI535.ctxC
      C549NLI535.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI535.c549Cert C549NLI535.ctxC
      C549NLI535.sStepC C549NLI535.preC C549NLI535.hstepC
      C549NLI535.c549Check
      (hpre610_of_preC C549NLI535.piLit C549NLI535.preC fun _ => rfl)
      C549NLI535.piSJet rfl (fun _ _ => rfl) ⟨(6644427645399 : Int), 99999999999⟩ ⟨(66444276453991 : Int), 999999999999⟩ ⟨(26572209829787 : Int), 499999999999⟩ ⟨(77494221759017 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI535.leaf_pos x hmem

/-- Leaf `536` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI536.ctxC.D := hx
  have hsrc : (pnodes ⟨(6667481956831 : Int), 99999999999⟩ ⟨(66674819568311 : Int), 999999999999⟩ ⟨(26743419435223 : Int), 499999999999⟩ ⟨(3882724944089 : Int), 49999999999⟩).map PNode6.src = C549NLI536.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI536.c549Cert C549NLI536.ctxC
      C549NLI536.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI536.c549Cert C549NLI536.ctxC
      C549NLI536.sStepC C549NLI536.preC C549NLI536.hstepC
      C549NLI536.c549Check
      (hpre610_of_preC C549NLI536.piLit C549NLI536.preC fun _ => rfl)
      C549NLI536.piSJet rfl (fun _ _ => rfl) ⟨(6667481956831 : Int), 99999999999⟩ ⟨(66674819568311 : Int), 999999999999⟩ ⟨(26743419435223 : Int), 499999999999⟩ ⟨(3882724944089 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI536.leaf_pos x hmem

/-- Leaf `537` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI537.ctxC.D := hx
  have hsrc : (pnodes ⟨(13624748839113 : Int), 199999999999⟩ ⟨(34061872097783 : Int), 499999999999⟩ ⟨(27353116084029 : Int), 499999999999⟩ ⟨(9912836697009 : Int), 124999999999⟩).map PNode6.src = C549NLI537.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI537.c549Cert C549NLI537.ctxC
      C549NLI537.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI537.c549Cert C549NLI537.ctxC
      C549NLI537.sStepC C549NLI537.preC C549NLI537.hstepC
      C549NLI537.c549Check
      (hpre610_of_preC C549NLI537.piLit C549NLI537.preC fun _ => rfl)
      C549NLI537.piSJet rfl (fun _ _ => rfl) ⟨(13624748839113 : Int), 199999999999⟩ ⟨(34061872097783 : Int), 499999999999⟩ ⟨(27353116084029 : Int), 499999999999⟩ ⟨(9912836697009 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI537.leaf_pos x hmem

/-- Leaf `538` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI538.ctxC.D := hx
  have hsrc : (pnodes ⟨(6657273462793 : Int), 99999999999⟩ ⟨(66572734627931 : Int), 999999999999⟩ ⟨(53388597457801 : Int), 999999999999⟩ ⟨(9693357626787 : Int), 124999999999⟩).map PNode6.src = C549NLI538.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI538.c549Cert C549NLI538.ctxC
      C549NLI538.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI538.c549Cert C549NLI538.ctxC
      C549NLI538.sStepC C549NLI538.preC C549NLI538.hstepC
      C549NLI538.c549Check
      (hpre610_of_preC C549NLI538.piLit C549NLI538.preC fun _ => rfl)
      C549NLI538.piSJet rfl (fun _ _ => rfl) ⟨(6657273462793 : Int), 99999999999⟩ ⟨(66572734627931 : Int), 999999999999⟩ ⟨(53388597457801 : Int), 999999999999⟩ ⟨(9693357626787 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI538.leaf_pos x hmem

/-- Leaf `539` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI539.ctxC.D := hx
  have hsrc : (pnodes ⟨(17012360411473 : Int), 249999999999⟩ ⟨(68049441645893 : Int), 999999999999⟩ ⟨(13660792463913 : Int), 249999999999⟩ ⟨(79218539526817 : Int), 999999999999⟩).map PNode6.src = C549NLI539.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI539.c549Cert C549NLI539.ctxC
      C549NLI539.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI539.c549Cert C549NLI539.ctxC
      C549NLI539.sStepC C549NLI539.preC C549NLI539.hstepC
      C549NLI539.c549Check
      (hpre610_of_preC C549NLI539.piLit C549NLI539.preC fun _ => rfl)
      C549NLI539.piSJet rfl (fun _ _ => rfl) ⟨(17012360411473 : Int), 249999999999⟩ ⟨(68049441645893 : Int), 999999999999⟩ ⟨(13660792463913 : Int), 249999999999⟩ ⟨(79218539526817 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI539.leaf_pos x hmem

/-- Leaf `540` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI540.ctxC.D := hx
  have hsrc : (pnodes ⟨(68223508351951 : Int), 999999999999⟩ ⟨(4263969271997 : Int), 62499999999⟩ ⟨(10981740492827 : Int), 199999999999⟩ ⟨(19833570936361 : Int), 249999999999⟩).map PNode6.src = C549NLI540.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI540.c549Cert C549NLI540.ctxC
      C549NLI540.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI540.c549Cert C549NLI540.ctxC
      C549NLI540.sStepC C549NLI540.preC C549NLI540.hstepC
      C549NLI540.c549Check
      (hpre610_of_preC C549NLI540.piLit C549NLI540.preC fun _ => rfl)
      C549NLI540.piSJet rfl (fun _ _ => rfl) ⟨(68223508351951 : Int), 999999999999⟩ ⟨(4263969271997 : Int), 62499999999⟩ ⟨(10981740492827 : Int), 199999999999⟩ ⟨(19833570936361 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI540.leaf_pos x hmem

/-- Leaf `541` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI541.ctxC.D := hx
  have hsrc : (pnodes ⟨(8732526966013 : Int), 124999999999⟩ ⟨(13972043145621 : Int), 199999999999⟩ ⟨(14090983121893 : Int), 249999999999⟩ ⟨(20285472938921 : Int), 249999999999⟩).map PNode6.src = C549NLI541.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI541.c549Cert C549NLI541.ctxC
      C549NLI541.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI541.c549Cert C549NLI541.ctxC
      C549NLI541.sStepC C549NLI541.preC C549NLI541.hstepC
      C549NLI541.c549Check
      (hpre610_of_preC C549NLI541.piLit C549NLI541.preC fun _ => rfl)
      C549NLI541.piSJet rfl (fun _ _ => rfl) ⟨(8732526966013 : Int), 124999999999⟩ ⟨(13972043145621 : Int), 199999999999⟩ ⟨(14090983121893 : Int), 249999999999⟩ ⟨(20285472938921 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI541.leaf_pos x hmem

/-- Leaf `542` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI542.ctxC.D := hx
  have hsrc : (pnodes ⟨(6948304216557 : Int), 99999999999⟩ ⟨(69483042165571 : Int), 999999999999⟩ ⟨(448712772039 : Int), 7999999999⟩ ⟨(40341664412961 : Int), 499999999999⟩).map PNode6.src = C549NLI542.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI542.c549Cert C549NLI542.ctxC
      C549NLI542.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI542.c549Cert C549NLI542.ctxC
      C549NLI542.sStepC C549NLI542.preC C549NLI542.hstepC
      C549NLI542.c549Check
      (hpre610_of_preC C549NLI542.piLit C549NLI542.preC fun _ => rfl)
      C549NLI542.piSJet rfl (fun _ _ => rfl) ⟨(6948304216557 : Int), 99999999999⟩ ⟨(69483042165571 : Int), 999999999999⟩ ⟨(448712772039 : Int), 7999999999⟩ ⟨(40341664412961 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI542.leaf_pos x hmem

/-- Leaf `543` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI543.ctxC.D := hx
  have hsrc : (pnodes ⟨(7109075747459 : Int), 99999999999⟩ ⟨(71090757474591 : Int), 999999999999⟩ ⟨(14377580572771 : Int), 249999999999⟩ ⟨(82464261511261 : Int), 999999999999⟩).map PNode6.src = C549NLI543.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI543.c549Cert C549NLI543.ctxC
      C549NLI543.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI543.c549Cert C549NLI543.ctxC
      C549NLI543.sStepC C549NLI543.preC C549NLI543.hstepC
      C549NLI543.c549Check
      (hpre610_of_preC C549NLI543.piLit C549NLI543.preC fun _ => rfl)
      C549NLI543.piSJet rfl (fun _ _ => rfl) ⟨(7109075747459 : Int), 99999999999⟩ ⟨(71090757474591 : Int), 999999999999⟩ ⟨(14377580572771 : Int), 249999999999⟩ ⟨(82464261511261 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI543.leaf_pos x hmem

/-- Leaf `544` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI544.ctxC.D := hx
  have hsrc : (pnodes ⟨(35422472633209 : Int), 499999999999⟩ ⟨(70844945266419 : Int), 999999999999⟩ ⟨(572080685141 : Int), 9999999999⟩ ⟨(16450227276837 : Int), 199999999999⟩).map PNode6.src = C549NLI544.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI544.c549Cert C549NLI544.ctxC
      C549NLI544.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI544.c549Cert C549NLI544.ctxC
      C549NLI544.sStepC C549NLI544.preC C549NLI544.hstepC
      C549NLI544.c549Check
      (hpre610_of_preC C549NLI544.piLit C549NLI544.preC fun _ => rfl)
      C549NLI544.piSJet rfl (fun _ _ => rfl) ⟨(35422472633209 : Int), 499999999999⟩ ⟨(70844945266419 : Int), 999999999999⟩ ⟨(572080685141 : Int), 9999999999⟩ ⟨(16450227276837 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI544.leaf_pos x hmem

/-- Leaf `545` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI545.ctxC.D := hx
  have hsrc : (pnodes ⟨(72635645783881 : Int), 999999999999⟩ ⟨(36317822891941 : Int), 499999999999⟩ ⟨(58861598311453 : Int), 999999999999⟩ ⟨(2630794631229 : Int), 31249999999⟩).map PNode6.src = C549NLI545.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI545.c549Cert C549NLI545.ctxC
      C549NLI545.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI545.c549Cert C549NLI545.ctxC
      C549NLI545.sStepC C549NLI545.preC C549NLI545.hstepC
      C549NLI545.c549Check
      (hpre610_of_preC C549NLI545.piLit C549NLI545.preC fun _ => rfl)
      C549NLI545.piSJet rfl (fun _ _ => rfl) ⟨(72635645783881 : Int), 999999999999⟩ ⟨(36317822891941 : Int), 499999999999⟩ ⟨(58861598311453 : Int), 999999999999⟩ ⟨(2630794631229 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI545.leaf_pos x hmem

/-- Leaf `546` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI546.ctxC.D := hx
  have hsrc : (pnodes ⟨(70981911349691 : Int), 999999999999⟩ ⟨(17745477837423 : Int), 249999999999⟩ ⟨(14358483743729 : Int), 249999999999⟩ ⟨(16465972902939 : Int), 199999999999⟩).map PNode6.src = C549NLI546.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI546.c549Cert C549NLI546.ctxC
      C549NLI546.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI546.c549Cert C549NLI546.ctxC
      C549NLI546.sStepC C549NLI546.preC C549NLI546.hstepC
      C549NLI546.c549Check
      (hpre610_of_preC C549NLI546.piLit C549NLI546.preC fun _ => rfl)
      C549NLI546.piSJet rfl (fun _ _ => rfl) ⟨(70981911349691 : Int), 999999999999⟩ ⟨(17745477837423 : Int), 249999999999⟩ ⟨(14358483743729 : Int), 249999999999⟩ ⟨(16465972902939 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI546.leaf_pos x hmem

/-- Leaf `547` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI547.ctxC.D := hx
  have hsrc : (pnodes ⟨(72742017417013 : Int), 999999999999⟩ ⟨(36371008708507 : Int), 499999999999⟩ ⟨(5903607762341 : Int), 99999999999⟩ ⟨(16849384243511 : Int), 199999999999⟩).map PNode6.src = C549NLI547.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI547.c549Cert C549NLI547.ctxC
      C549NLI547.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI547.c549Cert C549NLI547.ctxC
      C549NLI547.sStepC C549NLI547.preC C549NLI547.hstepC
      C549NLI547.c549Check
      (hpre610_of_preC C549NLI547.piLit C549NLI547.preC fun _ => rfl)
      C549NLI547.piSJet rfl (fun _ _ => rfl) ⟨(72742017417013 : Int), 999999999999⟩ ⟨(36371008708507 : Int), 499999999999⟩ ⟨(5903607762341 : Int), 99999999999⟩ ⟨(16849384243511 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI547.leaf_pos x hmem

/-- Leaf `548` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI548.ctxC.D := hx
  have hsrc : (pnodes ⟨(36278211052173 : Int), 499999999999⟩ ⟨(72556422104347 : Int), 999999999999⟩ ⟨(58812737877441 : Int), 999999999999⟩ ⟨(42041439796133 : Int), 499999999999⟩).map PNode6.src = C549NLI548.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI548.c549Cert C549NLI548.ctxC
      C549NLI548.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI548.c549Cert C549NLI548.ctxC
      C549NLI548.sStepC C549NLI548.preC C549NLI548.hstepC
      C549NLI548.c549Check
      (hpre610_of_preC C549NLI548.piLit C549NLI548.preC fun _ => rfl)
      C549NLI548.piSJet rfl (fun _ _ => rfl) ⟨(36278211052173 : Int), 499999999999⟩ ⟨(72556422104347 : Int), 999999999999⟩ ⟨(58812737877441 : Int), 999999999999⟩ ⟨(42041439796133 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI548.leaf_pos x hmem

/-- Leaf `549` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI549.ctxC.D := hx
  have hsrc : (pnodes ⟨(37243562754309 : Int), 499999999999⟩ ⟨(74487125508619 : Int), 999999999999⟩ ⟨(60633694128481 : Int), 999999999999⟩ ⟨(17228138459401 : Int), 199999999999⟩).map PNode6.src = C549NLI549.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI549.c549Cert C549NLI549.ctxC
      C549NLI549.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI549.c549Cert C549NLI549.ctxC
      C549NLI549.sStepC C549NLI549.preC C549NLI549.hstepC
      C549NLI549.c549Check
      (hpre610_of_preC C549NLI549.piLit C549NLI549.preC fun _ => rfl)
      C549NLI549.piSJet rfl (fun _ _ => rfl) ⟨(37243562754309 : Int), 499999999999⟩ ⟨(74487125508619 : Int), 999999999999⟩ ⟨(60633694128481 : Int), 999999999999⟩ ⟨(17228138459401 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI549.leaf_pos x hmem

/-- Leaf `550` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI550.ctxC.D := hx
  have hsrc : (pnodes ⟨(72827114227771 : Int), 999999999999⟩ ⟨(18206778556943 : Int), 249999999999⟩ ⟨(57214883340779 : Int), 999999999999⟩ ⟨(85638976277107 : Int), 999999999999⟩).map PNode6.src = C549NLI550.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI550.c549Cert C549NLI550.ctxC
      C549NLI550.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI550.c549Cert C549NLI550.ctxC
      C549NLI550.sStepC C549NLI550.preC C549NLI550.hstepC
      C549NLI550.c549Check
      (hpre610_of_preC C549NLI550.piLit C549NLI550.preC fun _ => rfl)
      C549NLI550.piSJet rfl (fun _ _ => rfl) ⟨(72827114227771 : Int), 999999999999⟩ ⟨(18206778556943 : Int), 249999999999⟩ ⟨(57214883340779 : Int), 999999999999⟩ ⟨(85638976277107 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI550.leaf_pos x hmem

/-- Leaf `551` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI551.ctxC.D := hx
  have hsrc : (pnodes ⟨(18616617704233 : Int), 249999999999⟩ ⟨(74466470816933 : Int), 999999999999⟩ ⟨(3662395752917 : Int), 62499999999⟩ ⟨(17500566885911 : Int), 199999999999⟩).map PNode6.src = C549NLI551.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI551.c549Cert C549NLI551.ctxC
      C549NLI551.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI551.c549Cert C549NLI551.ctxC
      C549NLI551.sStepC C549NLI551.preC C549NLI551.hstepC
      C549NLI551.c549Check
      (hpre610_of_preC C549NLI551.piLit C549NLI551.preC fun _ => rfl)
      C549NLI551.piSJet rfl (fun _ _ => rfl) ⟨(18616617704233 : Int), 249999999999⟩ ⟨(74466470816933 : Int), 999999999999⟩ ⟨(3662395752917 : Int), 62499999999⟩ ⟨(17500566885911 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI551.leaf_pos x hmem

/-- Leaf `552` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI552.ctxC.D := hx
  have hsrc : (pnodes ⟨(74570230892659 : Int), 999999999999⟩ ⟨(3728511544633 : Int), 49999999999⟩ ⟨(11754780924671 : Int), 199999999999⟩ ⟨(87561788504427 : Int), 999999999999⟩).map PNode6.src = C549NLI552.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI552.c549Cert C549NLI552.ctxC
      C549NLI552.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI552.c549Cert C549NLI552.ctxC
      C549NLI552.sStepC C549NLI552.preC C549NLI552.hstepC
      C549NLI552.c549Check
      (hpre610_of_preC C549NLI552.piLit C549NLI552.preC fun _ => rfl)
      C549NLI552.piSJet rfl (fun _ _ => rfl) ⟨(74570230892659 : Int), 999999999999⟩ ⟨(3728511544633 : Int), 49999999999⟩ ⟨(11754780924671 : Int), 199999999999⟩ ⟨(87561788504427 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI552.leaf_pos x hmem

/-- Leaf `553` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI553.ctxC.D := hx
  have hsrc : (pnodes ⟨(19093706691407 : Int), 249999999999⟩ ⟨(76374826765629 : Int), 999999999999⟩ ⟨(1206687231883 : Int), 19999999999⟩ ⟨(89587907320051 : Int), 999999999999⟩).map PNode6.src = C549NLI553.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI553.c549Cert C549NLI553.ctxC
      C549NLI553.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI553.c549Cert C549NLI553.ctxC
      C549NLI553.sStepC C549NLI553.preC C549NLI553.hstepC
      C549NLI553.c549Check
      (hpre610_of_preC C549NLI553.piLit C549NLI553.preC fun _ => rfl)
      C549NLI553.piSJet rfl (fun _ _ => rfl) ⟨(19093706691407 : Int), 249999999999⟩ ⟨(76374826765629 : Int), 999999999999⟩ ⟨(1206687231883 : Int), 19999999999⟩ ⟨(89587907320051 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI553.leaf_pos x hmem

/-- Leaf `554` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI554.ctxC.D := hx
  have hsrc : (pnodes ⟨(527805491387 : Int), 7999999999⟩ ⟨(4123480401461 : Int), 62499999999⟩ ⟨(53542982774517 : Int), 999999999999⟩ ⟨(76411592011153 : Int), 999999999999⟩).map PNode6.src = C549NLI554.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI554.c549Cert C549NLI554.ctxC
      C549NLI554.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI554.c549Cert C549NLI554.ctxC
      C549NLI554.sStepC C549NLI554.preC C549NLI554.hstepC
      C549NLI554.c549Check
      (hpre610_of_preC C549NLI554.piLit C549NLI554.preC fun _ => rfl)
      C549NLI554.piSJet rfl (fun _ _ => rfl) ⟨(527805491387 : Int), 7999999999⟩ ⟨(4123480401461 : Int), 62499999999⟩ ⟨(53542982774517 : Int), 999999999999⟩ ⟨(76411592011153 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI554.leaf_pos x hmem

/-- Leaf `555` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI555.ctxC.D := hx
  have hsrc : (pnodes ⟨(33826955124219 : Int), 499999999999⟩ ⟨(67653910248439 : Int), 999999999999⟩ ⟨(6883139034141 : Int), 124999999999⟩ ⟨(4890175320443 : Int), 62499999999⟩).map PNode6.src = C549NLI555.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI555.c549Cert C549NLI555.ctxC
      C549NLI555.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI555.c549Cert C549NLI555.ctxC
      C549NLI555.sStepC C549NLI555.preC C549NLI555.hstepC
      C549NLI555.c549Check
      (hpre610_of_preC C549NLI555.piLit C549NLI555.preC fun _ => rfl)
      C549NLI555.piSJet rfl (fun _ _ => rfl) ⟨(33826955124219 : Int), 499999999999⟩ ⟨(67653910248439 : Int), 999999999999⟩ ⟨(6883139034141 : Int), 124999999999⟩ ⟨(4890175320443 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI555.leaf_pos x hmem

/-- Leaf `556` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI556.ctxC.D := hx
  have hsrc : (pnodes ⟨(68585152995969 : Int), 999999999999⟩ ⟨(6858515299597 : Int), 99999999999⟩ ⟨(6748268538301 : Int), 124999999999⟩ ⟨(80581277068557 : Int), 999999999999⟩).map PNode6.src = C549NLI556.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI556.c549Cert C549NLI556.ctxC
      C549NLI556.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI556.c549Cert C549NLI556.ctxC
      C549NLI556.sStepC C549NLI556.preC C549NLI556.hstepC
      C549NLI556.c549Check
      (hpre610_of_preC C549NLI556.piLit C549NLI556.preC fun _ => rfl)
      C549NLI556.piSJet rfl (fun _ _ => rfl) ⟨(68585152995969 : Int), 999999999999⟩ ⟨(6858515299597 : Int), 99999999999⟩ ⟨(6748268538301 : Int), 124999999999⟩ ⟨(80581277068557 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI556.leaf_pos x hmem

/-- Leaf `557` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI557.ctxC.D := hx
  have hsrc : (pnodes ⟨(66954496308083 : Int), 999999999999⟩ ⟨(16738624077021 : Int), 249999999999⟩ ⟨(27189554155793 : Int), 499999999999⟩ ⟨(77515945011173 : Int), 999999999999⟩).map PNode6.src = C549NLI557.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI557.c549Cert C549NLI557.ctxC
      C549NLI557.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI557.c549Cert C549NLI557.ctxC
      C549NLI557.sStepC C549NLI557.preC C549NLI557.hstepC
      C549NLI557.c549Check
      (hpre610_of_preC C549NLI557.piLit C549NLI557.preC fun _ => rfl)
      C549NLI557.piSJet rfl (fun _ _ => rfl) ⟨(66954496308083 : Int), 999999999999⟩ ⟨(16738624077021 : Int), 249999999999⟩ ⟨(27189554155793 : Int), 499999999999⟩ ⟨(77515945011173 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI557.leaf_pos x hmem

/-- Leaf `558` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI558.ctxC.D := hx
  have hsrc : (pnodes ⟨(34428691499353 : Int), 499999999999⟩ ⟨(68857382998707 : Int), 999999999999⟩ ⟨(2245178272601 : Int), 39999999999⟩ ⟨(79574885890659 : Int), 999999999999⟩).map PNode6.src = C549NLI558.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI558.c549Cert C549NLI558.ctxC
      C549NLI558.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI558.c549Cert C549NLI558.ctxC
      C549NLI558.sStepC C549NLI558.preC C549NLI558.hstepC
      C549NLI558.c549Check
      (hpre610_of_preC C549NLI558.piLit C549NLI558.preC fun _ => rfl)
      C549NLI558.piSJet rfl (fun _ _ => rfl) ⟨(34428691499353 : Int), 499999999999⟩ ⟨(68857382998707 : Int), 999999999999⟩ ⟨(2245178272601 : Int), 39999999999⟩ ⟨(79574885890659 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI558.leaf_pos x hmem

/-- Leaf `559` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI559.ctxC.D := hx
  have hsrc : (pnodes ⟨(69894906505079 : Int), 999999999999⟩ ⟨(1747372662627 : Int), 24999999999⟩ ⟨(13753530877001 : Int), 249999999999⟩ ⟨(82122117150947 : Int), 999999999999⟩).map PNode6.src = C549NLI559.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI559.c549Cert C549NLI559.ctxC
      C549NLI559.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI559.c549Cert C549NLI559.ctxC
      C549NLI559.sStepC C549NLI559.preC C549NLI559.hstepC
      C549NLI559.c549Check
      (hpre610_of_preC C549NLI559.piLit C549NLI559.preC fun _ => rfl)
      C549NLI559.piSJet rfl (fun _ _ => rfl) ⟨(69894906505079 : Int), 999999999999⟩ ⟨(1747372662627 : Int), 24999999999⟩ ⟨(13753530877001 : Int), 249999999999⟩ ⟨(82122117150947 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI559.leaf_pos x hmem

/-- Leaf `560` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI560.ctxC.D := hx
  have hsrc : (pnodes ⟨(34738370793789 : Int), 499999999999⟩ ⟨(69476741587579 : Int), 999999999999⟩ ⟨(27437335192421 : Int), 499999999999⟩ ⟨(81503409704191 : Int), 999999999999⟩).map PNode6.src = C549NLI560.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI560.c549Cert C549NLI560.ctxC
      C549NLI560.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI560.c549Cert C549NLI560.ctxC
      C549NLI560.sStepC C549NLI560.preC C549NLI560.hstepC
      C549NLI560.c549Check
      (hpre610_of_preC C549NLI560.piLit C549NLI560.preC fun _ => rfl)
      C549NLI560.piSJet rfl (fun _ _ => rfl) ⟨(34738370793789 : Int), 499999999999⟩ ⟨(69476741587579 : Int), 999999999999⟩ ⟨(27437335192421 : Int), 499999999999⟩ ⟨(81503409704191 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI560.leaf_pos x hmem

/-- Leaf `561` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI561.ctxC.D := hx
  have hsrc : (pnodes ⟨(71322218626399 : Int), 999999999999⟩ ⟨(89152773283 : Int), 1249999999⟩ ⟨(442001236753 : Int), 7812499999⟩ ⟨(83503628969651 : Int), 999999999999⟩).map PNode6.src = C549NLI561.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI561.c549Cert C549NLI561.ctxC
      C549NLI561.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI561.c549Cert C549NLI561.ctxC
      C549NLI561.sStepC C549NLI561.preC C549NLI561.hstepC
      C549NLI561.c549Check
      (hpre610_of_preC C549NLI561.piLit C549NLI561.preC fun _ => rfl)
      C549NLI561.piSJet rfl (fun _ _ => rfl) ⟨(71322218626399 : Int), 999999999999⟩ ⟨(89152773283 : Int), 1249999999⟩ ⟨(442001236753 : Int), 7812499999⟩ ⟨(83503628969651 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI561.leaf_pos x hmem

/-- Leaf `562` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI562.ctxC.D := hx
  have hsrc : (pnodes ⟨(70782304584979 : Int), 999999999999⟩ ⟨(3539115229249 : Int), 49999999999⟩ ⟨(3493934765389 : Int), 62499999999⟩ ⟨(41518456039617 : Int), 499999999999⟩).map PNode6.src = C549NLI562.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI562.c549Cert C549NLI562.ctxC
      C549NLI562.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI562.c549Cert C549NLI562.ctxC
      C549NLI562.sStepC C549NLI562.preC C549NLI562.hstepC
      C549NLI562.c549Check
      (hpre610_of_preC C549NLI562.piLit C549NLI562.preC fun _ => rfl)
      C549NLI562.piSJet rfl (fun _ _ => rfl) ⟨(70782304584979 : Int), 999999999999⟩ ⟨(3539115229249 : Int), 49999999999⟩ ⟨(3493934765389 : Int), 62499999999⟩ ⟨(41518456039617 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI562.leaf_pos x hmem

/-- Leaf `563` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI563.ctxC.D := hx
  have hsrc : (pnodes ⟨(36402834990897 : Int), 499999999999⟩ ⟨(14561133996359 : Int), 199999999999⟩ ⟨(57771443010203 : Int), 999999999999⟩ ⟨(85227880036493 : Int), 999999999999⟩).map PNode6.src = C549NLI563.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI563.c549Cert C549NLI563.ctxC
      C549NLI563.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI563.c549Cert C549NLI563.ctxC
      C549NLI563.sStepC C549NLI563.preC C549NLI563.hstepC
      C549NLI563.c549Check
      (hpre610_of_preC C549NLI563.piLit C549NLI563.preC fun _ => rfl)
      C549NLI563.piSJet rfl (fun _ _ => rfl) ⟨(36402834990897 : Int), 499999999999⟩ ⟨(14561133996359 : Int), 199999999999⟩ ⟨(57771443010203 : Int), 999999999999⟩ ⟨(85227880036493 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI563.leaf_pos x hmem

/-- Leaf `564` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI564.ctxC.D := hx
  have hsrc : (pnodes ⟨(74162528573989 : Int), 999999999999⟩ ⟨(7416252857399 : Int), 99999999999⟩ ⟨(14775563103067 : Int), 249999999999⟩ ⟨(8664343627057 : Int), 99999999999⟩).map PNode6.src = C549NLI564.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI564.c549Cert C549NLI564.ctxC
      C549NLI564.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI564.c549Cert C549NLI564.ctxC
      C549NLI564.sStepC C549NLI564.preC C549NLI564.hstepC
      C549NLI564.c549Check
      (hpre610_of_preC C549NLI564.piLit C549NLI564.preC fun _ => rfl)
      C549NLI564.piSJet rfl (fun _ _ => rfl) ⟨(74162528573989 : Int), 999999999999⟩ ⟨(7416252857399 : Int), 99999999999⟩ ⟨(14775563103067 : Int), 249999999999⟩ ⟨(8664343627057 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI564.leaf_pos x hmem

/-- Leaf `565` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI565.ctxC.D := hx
  have hsrc : (pnodes ⟨(37975367223323 : Int), 499999999999⟩ ⟨(75950734446647 : Int), 999999999999⟩ ⟨(30346401178377 : Int), 499999999999⟩ ⟨(88619477927 : Int), 999999999⟩).map PNode6.src = C549NLI565.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI565.c549Cert C549NLI565.ctxC
      C549NLI565.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI565.c549Cert C549NLI565.ctxC
      C549NLI565.sStepC C549NLI565.preC C549NLI565.hstepC
      C549NLI565.c549Check
      (hpre610_of_preC C549NLI565.piLit C549NLI565.preC fun _ => rfl)
      C549NLI565.piSJet rfl (fun _ _ => rfl) ⟨(37975367223323 : Int), 499999999999⟩ ⟨(75950734446647 : Int), 999999999999⟩ ⟨(30346401178377 : Int), 499999999999⟩ ⟨(88619477927 : Int), 999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI565.leaf_pos x hmem

/-- Leaf `566` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI566.ctxC.D := hx
  have hsrc : (pnodes ⟨(75526786913167 : Int), 999999999999⟩ ⟨(4720424182073 : Int), 62499999999⟩ ⟨(60192774169979 : Int), 999999999999⟩ ⟨(882350328417 : Int), 9999999999⟩).map PNode6.src = C549NLI566.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI566.c549Cert C549NLI566.ctxC
      C549NLI566.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI566.c549Cert C549NLI566.ctxC
      C549NLI566.sStepC C549NLI566.preC C549NLI566.hstepC
      C549NLI566.c549Check
      (hpre610_of_preC C549NLI566.piLit C549NLI566.preC fun _ => rfl)
      C549NLI566.piSJet rfl (fun _ _ => rfl) ⟨(75526786913167 : Int), 999999999999⟩ ⟨(4720424182073 : Int), 62499999999⟩ ⟨(60192774169979 : Int), 999999999999⟩ ⟨(882350328417 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI566.leaf_pos x hmem

/-- Leaf `567` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI567.ctxC.D := hx
  have hsrc : (pnodes ⟨(77559920755693 : Int), 999999999999⟩ ⟨(38779960377847 : Int), 499999999999⟩ ⟨(7756030157493 : Int), 124999999999⟩ ⟨(18089884877253 : Int), 199999999999⟩).map PNode6.src = C549NLI567.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI567.c549Cert C549NLI567.ctxC
      C549NLI567.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI567.c549Cert C549NLI567.ctxC
      C549NLI567.sStepC C549NLI567.preC C549NLI567.hstepC
      C549NLI567.c549Check
      (hpre610_of_preC C549NLI567.piLit C549NLI567.preC fun _ => rfl)
      C549NLI567.piSJet rfl (fun _ _ => rfl) ⟨(77559920755693 : Int), 999999999999⟩ ⟨(38779960377847 : Int), 499999999999⟩ ⟨(7756030157493 : Int), 124999999999⟩ ⟨(18089884877253 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI567.leaf_pos x hmem

/-- Leaf `568` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI568.ctxC.D := hx
  have hsrc : (pnodes ⟨(77080234688723 : Int), 999999999999⟩ ⟨(19270058672181 : Int), 249999999999⟩ ⟨(7736479950759 : Int), 124999999999⟩ ⟨(89733635552749 : Int), 999999999999⟩).map PNode6.src = C549NLI568.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI568.c549Cert C549NLI568.ctxC
      C549NLI568.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI568.c549Cert C549NLI568.ctxC
      C549NLI568.sStepC C549NLI568.preC C549NLI568.hstepC
      C549NLI568.c549Check
      (hpre610_of_preC C549NLI568.piLit C549NLI568.preC fun _ => rfl)
      C549NLI568.piSJet rfl (fun _ _ => rfl) ⟨(77080234688723 : Int), 999999999999⟩ ⟨(19270058672181 : Int), 249999999999⟩ ⟨(7736479950759 : Int), 124999999999⟩ ⟨(89733635552749 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI568.leaf_pos x hmem

/-- Leaf `569` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI569.ctxC.D := hx
  have hsrc : (pnodes ⟨(19755830668873 : Int), 249999999999⟩ ⟨(79023322675493 : Int), 999999999999⟩ ⟨(3977459944251 : Int), 62499999999⟩ ⟨(91866223530039 : Int), 999999999999⟩).map PNode6.src = C549NLI569.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI569.c549Cert C549NLI569.ctxC
      C549NLI569.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI569.c549Cert C549NLI569.ctxC
      C549NLI569.sStepC C549NLI569.preC C549NLI569.hstepC
      C549NLI569.c549Check
      (hpre610_of_preC C549NLI569.piLit C549NLI569.preC fun _ => rfl)
      C549NLI569.piSJet rfl (fun _ _ => rfl) ⟨(19755830668873 : Int), 249999999999⟩ ⟨(79023322675493 : Int), 999999999999⟩ ⟨(3977459944251 : Int), 62499999999⟩ ⟨(91866223530039 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI569.leaf_pos x hmem

/-- Leaf `570` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI570.ctxC.D := hx
  have hsrc : (pnodes ⟨(19663432303889 : Int), 249999999999⟩ ⟨(78653729215557 : Int), 999999999999⟩ ⟨(31594176511753 : Int), 499999999999⟩ ⟨(22885653640989 : Int), 249999999999⟩).map PNode6.src = C549NLI570.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI570.c549Cert C549NLI570.ctxC
      C549NLI570.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI570.c549Cert C549NLI570.ctxC
      C549NLI570.sStepC C549NLI570.preC C549NLI570.hstepC
      C549NLI570.c549Check
      (hpre610_of_preC C549NLI570.piLit C549NLI570.preC fun _ => rfl)
      C549NLI570.piSJet rfl (fun _ _ => rfl) ⟨(19663432303889 : Int), 249999999999⟩ ⟨(78653729215557 : Int), 999999999999⟩ ⟨(31594176511753 : Int), 499999999999⟩ ⟨(22885653640989 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI570.leaf_pos x hmem

/-- Leaf `571` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI571.ctxC.D := hx
  have hsrc : (pnodes ⟨(40399823652547 : Int), 499999999999⟩ ⟨(16159929461019 : Int), 199999999999⟩ ⟨(6514943537393 : Int), 99999999999⟩ ⟨(23469018247087 : Int), 249999999999⟩).map PNode6.src = C549NLI571.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI571.c549Cert C549NLI571.ctxC
      C549NLI571.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI571.c549Cert C549NLI571.ctxC
      C549NLI571.sStepC C549NLI571.preC C549NLI571.hstepC
      C549NLI571.c549Check
      (hpre610_of_preC C549NLI571.piLit C549NLI571.preC fun _ => rfl)
      C549NLI571.piSJet rfl (fun _ _ => rfl) ⟨(40399823652547 : Int), 499999999999⟩ ⟨(16159929461019 : Int), 199999999999⟩ ⟨(6514943537393 : Int), 99999999999⟩ ⟨(23469018247087 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI571.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 116-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 116) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0011.leafB j).mem x) :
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
  | ⟨j + 116, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0011
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
