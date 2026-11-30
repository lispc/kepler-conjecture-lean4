/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0100 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 168 G4 fleet leaves (`C549NLI572`..
`C549NLI739`, in `CoverTree1983.Shard0100.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0100
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI572
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI573
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI574
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI575
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI576
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI577
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI578
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI579
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI580
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI581
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI582
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI583
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI584
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI585
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI586
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI587
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI588
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI589
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI590
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI591
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI592
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI593
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI594
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI595
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI596
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI597
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI598
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI599
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI600
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI601
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI602
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI603
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI604
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI605
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI606
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI607
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI608
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI609
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI610
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI611
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI612
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI613
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI614
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI615
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI616
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI617
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI618
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI619
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI620
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI621
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI622
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI623
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI624
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI625
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI626
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI627
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI628
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI629
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI630
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI631
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI632
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI633
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI634
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI635
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI636
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI637
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI638
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI639
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI640
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI641
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI642
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI643
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI644
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI645
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI646
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI647
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI648
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI649
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI650
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI651
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI652
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI653
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI654
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI655
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI656
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI657
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI658
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI659
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI660
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI661
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI662
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI663
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI664
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI665
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI666
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI667
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI668
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI669
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI670
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI671
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI672
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI673
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI674
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI675
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI676
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI677
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI678
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI679
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI680
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI681
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI682
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI683
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI684
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI685
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI686
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI687
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI688
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI689
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI690
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI691
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI692
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI693
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI694
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI695
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI696
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI697
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI698
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI699
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI700
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI701
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI702
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI703
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI704
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI705
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI706
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI707
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI708
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI709
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI710
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI711
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI712
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI713
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI714
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI715
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI716
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI717
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI718
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI719
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI720
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI721
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI722
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI723
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI724
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI725
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI726
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI727
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI728
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI729
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI730
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI731
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI732
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI733
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI734
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI735
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI736
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI737
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI738
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI739

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0100

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `572` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI572.ctxC.D := hx
  have hsrc : (pnodes ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩).map PNode6.src = C549NLI572.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI572.c549Cert C549NLI572.ctxC
      C549NLI572.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI572.c549Cert C549NLI572.ctxC
      C549NLI572.sStepC C549NLI572.preC C549NLI572.hstepC
      C549NLI572.c549Check
      (hpre610_of_preC C549NLI572.piLit C549NLI572.preC fun _ => rfl)
      C549NLI572.piSJet rfl (fun _ _ => rfl) ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI572.leaf_pos x hmem

/-- Leaf `573` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI573.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩).map PNode6.src = C549NLI573.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI573.c549Cert C549NLI573.ctxC
      C549NLI573.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI573.c549Cert C549NLI573.ctxC
      C549NLI573.sStepC C549NLI573.preC C549NLI573.hstepC
      C549NLI573.c549Check
      (hpre610_of_preC C549NLI573.piLit C549NLI573.preC fun _ => rfl)
      C549NLI573.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI573.leaf_pos x hmem

/-- Leaf `574` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI574.ctxC.D := hx
  have hsrc : (pnodes ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩).map PNode6.src = C549NLI574.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI574.c549Cert C549NLI574.ctxC
      C549NLI574.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI574.c549Cert C549NLI574.ctxC
      C549NLI574.sStepC C549NLI574.preC C549NLI574.hstepC
      C549NLI574.c549Check
      (hpre610_of_preC C549NLI574.piLit C549NLI574.preC fun _ => rfl)
      C549NLI574.piSJet rfl (fun _ _ => rfl) ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI574.leaf_pos x hmem

/-- Leaf `575` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI575.ctxC.D := hx
  have hsrc : (pnodes ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩).map PNode6.src = C549NLI575.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI575.c549Cert C549NLI575.ctxC
      C549NLI575.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI575.c549Cert C549NLI575.ctxC
      C549NLI575.sStepC C549NLI575.preC C549NLI575.hstepC
      C549NLI575.c549Check
      (hpre610_of_preC C549NLI575.piLit C549NLI575.preC fun _ => rfl)
      C549NLI575.piSJet rfl (fun _ _ => rfl) ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI575.leaf_pos x hmem

/-- Leaf `576` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI576.ctxC.D := hx
  have hsrc : (pnodes ⟨(7208905058357 : Int), 124999999999⟩ ⟨(57671240466857 : Int), 999999999999⟩ ⟨(22551267141901 : Int), 499999999999⟩ ⟨(2718148003373 : Int), 39999999999⟩).map PNode6.src = C549NLI576.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI576.c549Cert C549NLI576.ctxC
      C549NLI576.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI576.c549Cert C549NLI576.ctxC
      C549NLI576.sStepC C549NLI576.preC C549NLI576.hstepC
      C549NLI576.c549Check
      (hpre610_of_preC C549NLI576.piLit C549NLI576.preC fun _ => rfl)
      C549NLI576.piSJet rfl (fun _ _ => rfl) ⟨(7208905058357 : Int), 124999999999⟩ ⟨(57671240466857 : Int), 999999999999⟩ ⟨(22551267141901 : Int), 499999999999⟩ ⟨(2718148003373 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI576.leaf_pos x hmem

/-- Leaf `577` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI577.ctxC.D := hx
  have hsrc : (pnodes ⟨(1185339369369 : Int), 19999999999⟩ ⟨(59266968468451 : Int), 999999999999⟩ ⟨(46433527598491 : Int), 999999999999⟩ ⟨(17444688693197 : Int), 249999999999⟩).map PNode6.src = C549NLI577.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI577.c549Cert C549NLI577.ctxC
      C549NLI577.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI577.c549Cert C549NLI577.ctxC
      C549NLI577.sStepC C549NLI577.preC C549NLI577.hstepC
      C549NLI577.c549Check
      (hpre610_of_preC C549NLI577.piLit C549NLI577.preC fun _ => rfl)
      C549NLI577.piSJet rfl (fun _ _ => rfl) ⟨(1185339369369 : Int), 19999999999⟩ ⟨(59266968468451 : Int), 999999999999⟩ ⟨(46433527598491 : Int), 999999999999⟩ ⟨(17444688693197 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI577.leaf_pos x hmem

/-- Leaf `578` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI578.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩).map PNode6.src = C549NLI578.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI578.c549Cert C549NLI578.ctxC
      C549NLI578.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI578.c549Cert C549NLI578.ctxC
      C549NLI578.sStepC C549NLI578.preC C549NLI578.hstepC
      C549NLI578.c549Check
      (hpre610_of_preC C549NLI578.piLit C549NLI578.preC fun _ => rfl)
      C549NLI578.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI578.leaf_pos x hmem

/-- Leaf `579` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI579.ctxC.D := hx
  have hsrc : (pnodes ⟨(58417799539427 : Int), 999999999999⟩ ⟨(14604449884857 : Int), 249999999999⟩ ⟨(2396185264827 : Int), 49999999999⟩ ⟨(33647425892287 : Int), 499999999999⟩).map PNode6.src = C549NLI579.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI579.c549Cert C549NLI579.ctxC
      C549NLI579.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI579.c549Cert C549NLI579.ctxC
      C549NLI579.sStepC C549NLI579.preC C549NLI579.hstepC
      C549NLI579.c549Check
      (hpre610_of_preC C549NLI579.piLit C549NLI579.preC fun _ => rfl)
      C549NLI579.piSJet rfl (fun _ _ => rfl) ⟨(58417799539427 : Int), 999999999999⟩ ⟨(14604449884857 : Int), 249999999999⟩ ⟨(2396185264827 : Int), 49999999999⟩ ⟨(33647425892287 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI579.leaf_pos x hmem

/-- Leaf `580` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI580.ctxC.D := hx
  have hsrc : (pnodes ⟨(5919626519803 : Int), 99999999999⟩ ⟨(59196265198031 : Int), 999999999999⟩ ⟨(1856076752157 : Int), 39999999999⟩ ⟨(34839839114529 : Int), 499999999999⟩).map PNode6.src = C549NLI580.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI580.c549Cert C549NLI580.ctxC
      C549NLI580.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI580.c549Cert C549NLI580.ctxC
      C549NLI580.sStepC C549NLI580.preC C549NLI580.hstepC
      C549NLI580.c549Check
      (hpre610_of_preC C549NLI580.piLit C549NLI580.preC fun _ => rfl)
      C549NLI580.piSJet rfl (fun _ _ => rfl) ⟨(5919626519803 : Int), 99999999999⟩ ⟨(59196265198031 : Int), 999999999999⟩ ⟨(1856076752157 : Int), 39999999999⟩ ⟨(34839839114529 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI580.leaf_pos x hmem

/-- Leaf `581` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI581.ctxC.D := hx
  have hsrc : (pnodes ⟨(59654070170433 : Int), 999999999999⟩ ⟨(29827035085217 : Int), 499999999999⟩ ⟨(47030494306307 : Int), 999999999999⟩ ⟨(35019097579401 : Int), 499999999999⟩).map PNode6.src = C549NLI581.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI581.c549Cert C549NLI581.ctxC
      C549NLI581.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI581.c549Cert C549NLI581.ctxC
      C549NLI581.sStepC C549NLI581.preC C549NLI581.hstepC
      C549NLI581.c549Check
      (hpre610_of_preC C549NLI581.piLit C549NLI581.preC fun _ => rfl)
      C549NLI581.piSJet rfl (fun _ _ => rfl) ⟨(59654070170433 : Int), 999999999999⟩ ⟨(29827035085217 : Int), 499999999999⟩ ⟨(47030494306307 : Int), 999999999999⟩ ⟨(35019097579401 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI581.leaf_pos x hmem

/-- Leaf `582` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI582.ctxC.D := hx
  have hsrc : (pnodes ⟨(1921146687977 : Int), 31249999999⟩ ⟨(12295338803053 : Int), 199999999999⟩ ⟨(24299249975259 : Int), 499999999999⟩ ⟨(36044949773347 : Int), 499999999999⟩).map PNode6.src = C549NLI582.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI582.c549Cert C549NLI582.ctxC
      C549NLI582.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI582.c549Cert C549NLI582.ctxC
      C549NLI582.sStepC C549NLI582.preC C549NLI582.hstepC
      C549NLI582.c549Check
      (hpre610_of_preC C549NLI582.piLit C549NLI582.preC fun _ => rfl)
      C549NLI582.piSJet rfl (fun _ _ => rfl) ⟨(1921146687977 : Int), 31249999999⟩ ⟨(12295338803053 : Int), 199999999999⟩ ⟨(24299249975259 : Int), 499999999999⟩ ⟨(36044949773347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI582.leaf_pos x hmem

/-- Leaf `583` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI583.ctxC.D := hx
  have hsrc : (pnodes ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩).map PNode6.src = C549NLI583.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI583.c549Cert C549NLI583.ctxC
      C549NLI583.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI583.c549Cert C549NLI583.ctxC
      C549NLI583.sStepC C549NLI583.preC C549NLI583.hstepC
      C549NLI583.c549Check
      (hpre610_of_preC C549NLI583.piLit C549NLI583.preC fun _ => rfl)
      C549NLI583.piSJet rfl (fun _ _ => rfl) ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI583.leaf_pos x hmem

/-- Leaf `584` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI584.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩).map PNode6.src = C549NLI584.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI584.c549Cert C549NLI584.ctxC
      C549NLI584.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI584.c549Cert C549NLI584.ctxC
      C549NLI584.sStepC C549NLI584.preC C549NLI584.hstepC
      C549NLI584.c549Check
      (hpre610_of_preC C549NLI584.piLit C549NLI584.preC fun _ => rfl)
      C549NLI584.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI584.leaf_pos x hmem

/-- Leaf `585` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI585.ctxC.D := hx
  have hsrc : (pnodes ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩).map PNode6.src = C549NLI585.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI585.c549Cert C549NLI585.ctxC
      C549NLI585.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI585.c549Cert C549NLI585.ctxC
      C549NLI585.sStepC C549NLI585.preC C549NLI585.hstepC
      C549NLI585.c549Check
      (hpre610_of_preC C549NLI585.piLit C549NLI585.preC fun _ => rfl)
      C549NLI585.piSJet rfl (fun _ _ => rfl) ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI585.leaf_pos x hmem

/-- Leaf `586` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI586.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩).map PNode6.src = C549NLI586.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI586.c549Cert C549NLI586.ctxC
      C549NLI586.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI586.c549Cert C549NLI586.ctxC
      C549NLI586.sStepC C549NLI586.preC C549NLI586.hstepC
      C549NLI586.c549Check
      (hpre610_of_preC C549NLI586.piLit C549NLI586.preC fun _ => rfl)
      C549NLI586.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI586.leaf_pos x hmem

/-- Leaf `587` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI587.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46765675702753 : Int), 999999999999⟩ ⟨(66208923705259 : Int), 999999999999⟩).map PNode6.src = C549NLI587.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI587.c549Cert C549NLI587.ctxC
      C549NLI587.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI587.c549Cert C549NLI587.ctxC
      C549NLI587.sStepC C549NLI587.preC C549NLI587.hstepC
      C549NLI587.c549Check
      (hpre610_of_preC C549NLI587.piLit C549NLI587.preC fun _ => rfl)
      C549NLI587.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46765675702753 : Int), 999999999999⟩ ⟨(66208923705259 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI587.leaf_pos x hmem

/-- Leaf `588` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI588.ctxC.D := hx
  have hsrc : (pnodes ⟨(59563240883343 : Int), 999999999999⟩ ⟨(3722702555209 : Int), 62499999999⟩ ⟨(6120770551839 : Int), 124999999999⟩ ⟨(68541039323647 : Int), 999999999999⟩).map PNode6.src = C549NLI588.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI588.c549Cert C549NLI588.ctxC
      C549NLI588.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI588.c549Cert C549NLI588.ctxC
      C549NLI588.sStepC C549NLI588.preC C549NLI588.hstepC
      C549NLI588.c549Check
      (hpre610_of_preC C549NLI588.piLit C549NLI588.preC fun _ => rfl)
      C549NLI588.piSJet rfl (fun _ _ => rfl) ⟨(59563240883343 : Int), 999999999999⟩ ⟨(3722702555209 : Int), 62499999999⟩ ⟨(6120770551839 : Int), 124999999999⟩ ⟨(68541039323647 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI588.leaf_pos x hmem

/-- Leaf `589` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI589.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(23961391294337 : Int), 499999999999⟩ ⟨(33850654013963 : Int), 499999999999⟩).map PNode6.src = C549NLI589.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI589.c549Cert C549NLI589.ctxC
      C549NLI589.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI589.c549Cert C549NLI589.ctxC
      C549NLI589.sStepC C549NLI589.preC C549NLI589.hstepC
      C549NLI589.c549Check
      (hpre610_of_preC C549NLI589.piLit C549NLI589.preC fun _ => rfl)
      C549NLI589.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(23961391294337 : Int), 499999999999⟩ ⟨(33850654013963 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI589.leaf_pos x hmem

/-- Leaf `590` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI590.ctxC.D := hx
  have hsrc : (pnodes ⟨(61113965107451 : Int), 999999999999⟩ ⟨(15278491276863 : Int), 249999999999⟩ ⟨(50354754183297 : Int), 999999999999⟩ ⟨(14048818019249 : Int), 199999999999⟩).map PNode6.src = C549NLI590.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI590.c549Cert C549NLI590.ctxC
      C549NLI590.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI590.c549Cert C549NLI590.ctxC
      C549NLI590.sStepC C549NLI590.preC C549NLI590.hstepC
      C549NLI590.c549Check
      (hpre610_of_preC C549NLI590.piLit C549NLI590.preC fun _ => rfl)
      C549NLI590.piSJet rfl (fun _ _ => rfl) ⟨(61113965107451 : Int), 999999999999⟩ ⟨(15278491276863 : Int), 249999999999⟩ ⟨(50354754183297 : Int), 999999999999⟩ ⟨(14048818019249 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI590.leaf_pos x hmem

/-- Leaf `591` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI591.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩).map PNode6.src = C549NLI591.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI591.c549Cert C549NLI591.ctxC
      C549NLI591.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI591.c549Cert C549NLI591.ctxC
      C549NLI591.sStepC C549NLI591.preC C549NLI591.hstepC
      C549NLI591.c549Check
      (hpre610_of_preC C549NLI591.piLit C549NLI591.preC fun _ => rfl)
      C549NLI591.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI591.leaf_pos x hmem

/-- Leaf `592` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI592.ctxC.D := hx
  have hsrc : (pnodes ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48736332391149 : Int), 999999999999⟩ ⟨(6838400851641 : Int), 99999999999⟩).map PNode6.src = C549NLI592.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI592.c549Cert C549NLI592.ctxC
      C549NLI592.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI592.c549Cert C549NLI592.ctxC
      C549NLI592.sStepC C549NLI592.preC C549NLI592.hstepC
      C549NLI592.c549Check
      (hpre610_of_preC C549NLI592.piLit C549NLI592.preC fun _ => rfl)
      C549NLI592.piSJet rfl (fun _ _ => rfl) ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48736332391149 : Int), 999999999999⟩ ⟨(6838400851641 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI592.leaf_pos x hmem

/-- Leaf `593` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI593.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩).map PNode6.src = C549NLI593.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI593.c549Cert C549NLI593.ctxC
      C549NLI593.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI593.c549Cert C549NLI593.ctxC
      C549NLI593.sStepC C549NLI593.preC C549NLI593.hstepC
      C549NLI593.c549Check
      (hpre610_of_preC C549NLI593.piLit C549NLI593.preC fun _ => rfl)
      C549NLI593.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI593.leaf_pos x hmem

/-- Leaf `594` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI594.ctxC.D := hx
  have hsrc : (pnodes ⟨(30495522343147 : Int), 499999999999⟩ ⟨(12198208937259 : Int), 199999999999⟩ ⟨(50216912257173 : Int), 999999999999⟩ ⟨(70129001042411 : Int), 999999999999⟩).map PNode6.src = C549NLI594.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI594.c549Cert C549NLI594.ctxC
      C549NLI594.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI594.c549Cert C549NLI594.ctxC
      C549NLI594.sStepC C549NLI594.preC C549NLI594.hstepC
      C549NLI594.c549Check
      (hpre610_of_preC C549NLI594.piLit C549NLI594.preC fun _ => rfl)
      C549NLI594.piSJet rfl (fun _ _ => rfl) ⟨(30495522343147 : Int), 499999999999⟩ ⟨(12198208937259 : Int), 199999999999⟩ ⟨(50216912257173 : Int), 999999999999⟩ ⟨(70129001042411 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI594.leaf_pos x hmem

/-- Leaf `595` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI595.ctxC.D := hx
  have hsrc : (pnodes ⟨(60657025498629 : Int), 999999999999⟩ ⟨(6065702549863 : Int), 99999999999⟩ ⟨(47726956537747 : Int), 999999999999⟩ ⟨(71278938714931 : Int), 999999999999⟩).map PNode6.src = C549NLI595.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI595.c549Cert C549NLI595.ctxC
      C549NLI595.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI595.c549Cert C549NLI595.ctxC
      C549NLI595.sStepC C549NLI595.preC C549NLI595.hstepC
      C549NLI595.c549Check
      (hpre610_of_preC C549NLI595.piLit C549NLI595.preC fun _ => rfl)
      C549NLI595.piSJet rfl (fun _ _ => rfl) ⟨(60657025498629 : Int), 999999999999⟩ ⟨(6065702549863 : Int), 99999999999⟩ ⟨(47726956537747 : Int), 999999999999⟩ ⟨(71278938714931 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI595.leaf_pos x hmem

/-- Leaf `596` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI596.ctxC.D := hx
  have hsrc : (pnodes ⟨(779408291537 : Int), 12499999999⟩ ⟨(62352663322961 : Int), 999999999999⟩ ⟨(9827687931623 : Int), 199999999999⟩ ⟨(2928787597597 : Int), 39999999999⟩).map PNode6.src = C549NLI596.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI596.c549Cert C549NLI596.ctxC
      C549NLI596.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI596.c549Cert C549NLI596.ctxC
      C549NLI596.sStepC C549NLI596.preC C549NLI596.hstepC
      C549NLI596.c549Check
      (hpre610_of_preC C549NLI596.piLit C549NLI596.preC fun _ => rfl)
      C549NLI596.piSJet rfl (fun _ _ => rfl) ⟨(779408291537 : Int), 12499999999⟩ ⟨(62352663322961 : Int), 999999999999⟩ ⟨(9827687931623 : Int), 199999999999⟩ ⟨(2928787597597 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI596.leaf_pos x hmem

/-- Leaf `597` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI597.ctxC.D := hx
  have hsrc : (pnodes ⟨(61458642795857 : Int), 999999999999⟩ ⟨(30729321397929 : Int), 499999999999⟩ ⟨(48521877708839 : Int), 999999999999⟩ ⟨(36055363443689 : Int), 499999999999⟩).map PNode6.src = C549NLI597.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI597.c549Cert C549NLI597.ctxC
      C549NLI597.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI597.c549Cert C549NLI597.ctxC
      C549NLI597.sStepC C549NLI597.preC C549NLI597.hstepC
      C549NLI597.c549Check
      (hpre610_of_preC C549NLI597.piLit C549NLI597.preC fun _ => rfl)
      C549NLI597.piSJet rfl (fun _ _ => rfl) ⟨(61458642795857 : Int), 999999999999⟩ ⟨(30729321397929 : Int), 499999999999⟩ ⟨(48521877708839 : Int), 999999999999⟩ ⟨(36055363443689 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI597.leaf_pos x hmem

/-- Leaf `598` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI598.ctxC.D := hx
  have hsrc : (pnodes ⟨(12635320645307 : Int), 199999999999⟩ ⟨(7897075403317 : Int), 124999999999⟩ ⟨(24980668554213 : Int), 499999999999⟩ ⟨(74070447445823 : Int), 999999999999⟩).map PNode6.src = C549NLI598.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI598.c549Cert C549NLI598.ctxC
      C549NLI598.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI598.c549Cert C549NLI598.ctxC
      C549NLI598.sStepC C549NLI598.preC C549NLI598.hstepC
      C549NLI598.c549Check
      (hpre610_of_preC C549NLI598.piLit C549NLI598.preC fun _ => rfl)
      C549NLI598.piSJet rfl (fun _ _ => rfl) ⟨(12635320645307 : Int), 199999999999⟩ ⟨(7897075403317 : Int), 124999999999⟩ ⟨(24980668554213 : Int), 499999999999⟩ ⟨(74070447445823 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI598.leaf_pos x hmem

/-- Leaf `599` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI599.ctxC.D := hx
  have hsrc : (pnodes ⟨(63514530171831 : Int), 999999999999⟩ ⟨(7939316271479 : Int), 124999999999⟩ ⟨(50415670079963 : Int), 999999999999⟩ ⟨(74340105570851 : Int), 999999999999⟩).map PNode6.src = C549NLI599.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI599.c549Cert C549NLI599.ctxC
      C549NLI599.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI599.c549Cert C549NLI599.ctxC
      C549NLI599.sStepC C549NLI599.preC C549NLI599.hstepC
      C549NLI599.c549Check
      (hpre610_of_preC C549NLI599.piLit C549NLI599.preC fun _ => rfl)
      C549NLI599.piSJet rfl (fun _ _ => rfl) ⟨(63514530171831 : Int), 999999999999⟩ ⟨(7939316271479 : Int), 124999999999⟩ ⟨(50415670079963 : Int), 999999999999⟩ ⟨(74340105570851 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI599.leaf_pos x hmem

/-- Leaf `600` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI600.ctxC.D := hx
  have hsrc : (pnodes ⟨(32737840880203 : Int), 499999999999⟩ ⟨(65475681760407 : Int), 999999999999⟩ ⟨(52168398341751 : Int), 999999999999⟩ ⟨(76502209238927 : Int), 999999999999⟩).map PNode6.src = C549NLI600.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI600.c549Cert C549NLI600.ctxC
      C549NLI600.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI600.c549Cert C549NLI600.ctxC
      C549NLI600.sStepC C549NLI600.preC C549NLI600.hstepC
      C549NLI600.c549Check
      (hpre610_of_preC C549NLI600.piLit C549NLI600.preC fun _ => rfl)
      C549NLI600.piSJet rfl (fun _ _ => rfl) ⟨(32737840880203 : Int), 499999999999⟩ ⟨(65475681760407 : Int), 999999999999⟩ ⟨(52168398341751 : Int), 999999999999⟩ ⟨(76502209238927 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI600.leaf_pos x hmem

/-- Leaf `601` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI601.ctxC.D := hx
  have hsrc : (pnodes ⟨(31818075061213 : Int), 499999999999⟩ ⟨(63636150122427 : Int), 999999999999⟩ ⟨(50670872555849 : Int), 999999999999⟩ ⟨(18593651267363 : Int), 249999999999⟩).map PNode6.src = C549NLI601.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI601.c549Cert C549NLI601.ctxC
      C549NLI601.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI601.c549Cert C549NLI601.ctxC
      C549NLI601.sStepC C549NLI601.preC C549NLI601.hstepC
      C549NLI601.c549Check
      (hpre610_of_preC C549NLI601.piLit C549NLI601.preC fun _ => rfl)
      C549NLI601.piSJet rfl (fun _ _ => rfl) ⟨(31818075061213 : Int), 499999999999⟩ ⟨(63636150122427 : Int), 999999999999⟩ ⟨(50670872555849 : Int), 999999999999⟩ ⟨(18593651267363 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI601.leaf_pos x hmem

/-- Leaf `602` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI602.ctxC.D := hx
  have hsrc : (pnodes ⟨(65563462018471 : Int), 999999999999⟩ ⟨(8195432752309 : Int), 124999999999⟩ ⟨(26156837125749 : Int), 499999999999⟩ ⟨(15310668946853 : Int), 199999999999⟩).map PNode6.src = C549NLI602.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI602.c549Cert C549NLI602.ctxC
      C549NLI602.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI602.c549Cert C549NLI602.ctxC
      C549NLI602.sStepC C549NLI602.preC C549NLI602.hstepC
      C549NLI602.c549Check
      (hpre610_of_preC C549NLI602.piLit C549NLI602.preC fun _ => rfl)
      C549NLI602.piSJet rfl (fun _ _ => rfl) ⟨(65563462018471 : Int), 999999999999⟩ ⟨(8195432752309 : Int), 124999999999⟩ ⟨(26156837125749 : Int), 499999999999⟩ ⟨(15310668946853 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI602.leaf_pos x hmem

/-- Leaf `603` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI603.ctxC.D := hx
  have hsrc : (pnodes ⟨(16457249694961 : Int), 249999999999⟩ ⟨(13165799755969 : Int), 199999999999⟩ ⟨(2634965597987 : Int), 49999999999⟩ ⟨(76744359269483 : Int), 999999999999⟩).map PNode6.src = C549NLI603.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI603.c549Cert C549NLI603.ctxC
      C549NLI603.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI603.c549Cert C549NLI603.ctxC
      C549NLI603.sStepC C549NLI603.preC C549NLI603.hstepC
      C549NLI603.c549Check
      (hpre610_of_preC C549NLI603.piLit C549NLI603.preC fun _ => rfl)
      C549NLI603.piSJet rfl (fun _ _ => rfl) ⟨(16457249694961 : Int), 249999999999⟩ ⟨(13165799755969 : Int), 199999999999⟩ ⟨(2634965597987 : Int), 49999999999⟩ ⟨(76744359269483 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI603.leaf_pos x hmem

/-- Leaf `604` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI604.ctxC.D := hx
  have hsrc : (pnodes ⟨(67980261605171 : Int), 999999999999⟩ ⟨(16995065401293 : Int), 249999999999⟩ ⟨(54627846817111 : Int), 999999999999⟩ ⟨(2472195042481 : Int), 31249999999⟩).map PNode6.src = C549NLI604.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI604.c549Cert C549NLI604.ctxC
      C549NLI604.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI604.c549Cert C549NLI604.ctxC
      C549NLI604.sStepC C549NLI604.preC C549NLI604.hstepC
      C549NLI604.c549Check
      (hpre610_of_preC C549NLI604.piLit C549NLI604.preC fun _ => rfl)
      C549NLI604.piSJet rfl (fun _ _ => rfl) ⟨(67980261605171 : Int), 999999999999⟩ ⟨(16995065401293 : Int), 249999999999⟩ ⟨(54627846817111 : Int), 999999999999⟩ ⟨(2472195042481 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI604.leaf_pos x hmem

/-- Leaf `605` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI605.ctxC.D := hx
  have hsrc : (pnodes ⟨(15583238316357 : Int), 249999999999⟩ ⟨(62332953265429 : Int), 999999999999⟩ ⟨(49105208910889 : Int), 999999999999⟩ ⟨(36604209400689 : Int), 499999999999⟩).map PNode6.src = C549NLI605.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI605.c549Cert C549NLI605.ctxC
      C549NLI605.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI605.c549Cert C549NLI605.ctxC
      C549NLI605.sStepC C549NLI605.preC C549NLI605.hstepC
      C549NLI605.c549Check
      (hpre610_of_preC C549NLI605.piLit C549NLI605.preC fun _ => rfl)
      C549NLI605.piSJet rfl (fun _ _ => rfl) ⟨(15583238316357 : Int), 249999999999⟩ ⟨(62332953265429 : Int), 999999999999⟩ ⟨(49105208910889 : Int), 999999999999⟩ ⟨(36604209400689 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI605.leaf_pos x hmem

/-- Leaf `606` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI606.ctxC.D := hx
  have hsrc : (pnodes ⟨(31944049291429 : Int), 499999999999⟩ ⟨(63888098582859 : Int), 999999999999⟩ ⟨(50329530316337 : Int), 999999999999⟩ ⟨(3001417440931 : Int), 39999999999⟩).map PNode6.src = C549NLI606.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI606.c549Cert C549NLI606.ctxC
      C549NLI606.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI606.c549Cert C549NLI606.ctxC
      C549NLI606.sStepC C549NLI606.preC C549NLI606.hstepC
      C549NLI606.c549Check
      (hpre610_of_preC C549NLI606.piLit C549NLI606.preC fun _ => rfl)
      C549NLI606.piSJet rfl (fun _ _ => rfl) ⟨(31944049291429 : Int), 499999999999⟩ ⟨(63888098582859 : Int), 999999999999⟩ ⟨(50329530316337 : Int), 999999999999⟩ ⟨(3001417440931 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI606.leaf_pos x hmem

/-- Leaf `607` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI607.ctxC.D := hx
  have hsrc : (pnodes ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(51268388515339 : Int), 999999999999⟩ ⟨(9455509017003 : Int), 124999999999⟩).map PNode6.src = C549NLI607.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI607.c549Cert C549NLI607.ctxC
      C549NLI607.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI607.c549Cert C549NLI607.ctxC
      C549NLI607.sStepC C549NLI607.preC C549NLI607.hstepC
      C549NLI607.c549Check
      (hpre610_of_preC C549NLI607.piLit C549NLI607.preC fun _ => rfl)
      C549NLI607.piSJet rfl (fun _ _ => rfl) ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(51268388515339 : Int), 999999999999⟩ ⟨(9455509017003 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI607.leaf_pos x hmem

/-- Leaf `608` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI608.ctxC.D := hx
  have hsrc : (pnodes ⟨(8305063478637 : Int), 124999999999⟩ ⟨(66440507829097 : Int), 999999999999⟩ ⟨(26419453670363 : Int), 499999999999⟩ ⟨(77696409390747 : Int), 999999999999⟩).map PNode6.src = C549NLI608.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI608.c549Cert C549NLI608.ctxC
      C549NLI608.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI608.c549Cert C549NLI608.ctxC
      C549NLI608.sStepC C549NLI608.preC C549NLI608.hstepC
      C549NLI608.c549Check
      (hpre610_of_preC C549NLI608.piLit C549NLI608.preC fun _ => rfl)
      C549NLI608.piSJet rfl (fun _ _ => rfl) ⟨(8305063478637 : Int), 124999999999⟩ ⟨(66440507829097 : Int), 999999999999⟩ ⟨(26419453670363 : Int), 499999999999⟩ ⟨(77696409390747 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI608.leaf_pos x hmem

/-- Leaf `609` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI609.ctxC.D := hx
  have hsrc : (pnodes ⟨(64720321459309 : Int), 999999999999⟩ ⟨(6472032145931 : Int), 99999999999⟩ ⟨(51460507853623 : Int), 999999999999⟩ ⟨(15138369992889 : Int), 199999999999⟩).map PNode6.src = C549NLI609.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI609.c549Cert C549NLI609.ctxC
      C549NLI609.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI609.c549Cert C549NLI609.ctxC
      C549NLI609.sStepC C549NLI609.preC C549NLI609.hstepC
      C549NLI609.c549Check
      (hpre610_of_preC C549NLI609.piLit C549NLI609.preC fun _ => rfl)
      C549NLI609.piSJet rfl (fun _ _ => rfl) ⟨(64720321459309 : Int), 999999999999⟩ ⟨(6472032145931 : Int), 99999999999⟩ ⟨(51460507853623 : Int), 999999999999⟩ ⟨(15138369992889 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI609.leaf_pos x hmem

/-- Leaf `610` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI610.ctxC.D := hx
  have hsrc : (pnodes ⟨(16628031726663 : Int), 249999999999⟩ ⟨(66512126906653 : Int), 999999999999⟩ ⟨(26468078425233 : Int), 499999999999⟩ ⟨(19438186240613 : Int), 249999999999⟩).map PNode6.src = C549NLI610.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI610.c549Cert C549NLI610.ctxC
      C549NLI610.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI610.c549Cert C549NLI610.ctxC
      C549NLI610.sStepC C549NLI610.preC C549NLI610.hstepC
      C549NLI610.c549Check
      (hpre610_of_preC C549NLI610.piLit C549NLI610.preC fun _ => rfl)
      C549NLI610.piSJet rfl (fun _ _ => rfl) ⟨(16628031726663 : Int), 249999999999⟩ ⟨(66512126906653 : Int), 999999999999⟩ ⟨(26468078425233 : Int), 499999999999⟩ ⟨(19438186240613 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI610.leaf_pos x hmem

/-- Leaf `611` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI611.ctxC.D := hx
  have hsrc : (pnodes ⟨(8386712800113 : Int), 124999999999⟩ ⟨(13418740480181 : Int), 199999999999⟩ ⟨(26852642466887 : Int), 499999999999⟩ ⟨(4888951260681 : Int), 62499999999⟩).map PNode6.src = C549NLI611.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI611.c549Cert C549NLI611.ctxC
      C549NLI611.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI611.c549Cert C549NLI611.ctxC
      C549NLI611.sStepC C549NLI611.preC C549NLI611.hstepC
      C549NLI611.c549Check
      (hpre610_of_preC C549NLI611.piLit C549NLI611.preC fun _ => rfl)
      C549NLI611.piSJet rfl (fun _ _ => rfl) ⟨(8386712800113 : Int), 124999999999⟩ ⟨(13418740480181 : Int), 199999999999⟩ ⟨(26852642466887 : Int), 499999999999⟩ ⟨(4888951260681 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI611.leaf_pos x hmem

/-- Leaf `612` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI612.ctxC.D := hx
  have hsrc : (pnodes ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(27742323426589 : Int), 499999999999⟩ ⟨(80501518584507 : Int), 999999999999⟩).map PNode6.src = C549NLI612.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI612.c549Cert C549NLI612.ctxC
      C549NLI612.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI612.c549Cert C549NLI612.ctxC
      C549NLI612.sStepC C549NLI612.preC C549NLI612.hstepC
      C549NLI612.c549Check
      (hpre610_of_preC C549NLI612.piLit C549NLI612.preC fun _ => rfl)
      C549NLI612.piSJet rfl (fun _ _ => rfl) ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(27742323426589 : Int), 499999999999⟩ ⟨(80501518584507 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI612.leaf_pos x hmem

/-- Leaf `613` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI613.ctxC.D := hx
  have hsrc : (pnodes ⟨(29252854766233 : Int), 499999999999⟩ ⟨(58505709532467 : Int), 999999999999⟩ ⟨(371955453711 : Int), 7999999999⟩ ⟨(34220256849557 : Int), 499999999999⟩).map PNode6.src = C549NLI613.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI613.c549Cert C549NLI613.ctxC
      C549NLI613.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI613.c549Cert C549NLI613.ctxC
      C549NLI613.sStepC C549NLI613.preC C549NLI613.hstepC
      C549NLI613.c549Check
      (hpre610_of_preC C549NLI613.piLit C549NLI613.preC fun _ => rfl)
      C549NLI613.piSJet rfl (fun _ _ => rfl) ⟨(29252854766233 : Int), 499999999999⟩ ⟨(58505709532467 : Int), 999999999999⟩ ⟨(371955453711 : Int), 7999999999⟩ ⟨(34220256849557 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI613.leaf_pos x hmem

/-- Leaf `614` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI614.ctxC.D := hx
  have hsrc : (pnodes ⟨(15090754344641 : Int), 249999999999⟩ ⟨(12072603475713 : Int), 199999999999⟩ ⟨(48123578635403 : Int), 999999999999⟩ ⟨(35254463949307 : Int), 499999999999⟩).map PNode6.src = C549NLI614.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI614.c549Cert C549NLI614.ctxC
      C549NLI614.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI614.c549Cert C549NLI614.ctxC
      C549NLI614.sStepC C549NLI614.preC C549NLI614.hstepC
      C549NLI614.c549Check
      (hpre610_of_preC C549NLI614.piLit C549NLI614.preC fun _ => rfl)
      C549NLI614.piSJet rfl (fun _ _ => rfl) ⟨(15090754344641 : Int), 249999999999⟩ ⟨(12072603475713 : Int), 199999999999⟩ ⟨(48123578635403 : Int), 999999999999⟩ ⟨(35254463949307 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI614.leaf_pos x hmem

/-- Leaf `615` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI615.ctxC.D := hx
  have hsrc : (pnodes ⟨(15203009861431 : Int), 249999999999⟩ ⟨(2432481577829 : Int), 39999999999⟩ ⟨(48729951228043 : Int), 999999999999⟩ ⟨(14172649909469 : Int), 199999999999⟩).map PNode6.src = C549NLI615.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI615.c549Cert C549NLI615.ctxC
      C549NLI615.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI615.c549Cert C549NLI615.ctxC
      C549NLI615.sStepC C549NLI615.preC C549NLI615.hstepC
      C549NLI615.c549Check
      (hpre610_of_preC C549NLI615.piLit C549NLI615.preC fun _ => rfl)
      C549NLI615.piSJet rfl (fun _ _ => rfl) ⟨(15203009861431 : Int), 249999999999⟩ ⟨(2432481577829 : Int), 39999999999⟩ ⟨(48729951228043 : Int), 999999999999⟩ ⟨(14172649909469 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI615.leaf_pos x hmem

/-- Leaf `616` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI616.ctxC.D := hx
  have hsrc : (pnodes ⟨(62790130946087 : Int), 999999999999⟩ ⟨(7848766368261 : Int), 124999999999⟩ ⟨(50505963089611 : Int), 999999999999⟩ ⟨(73036626296979 : Int), 999999999999⟩).map PNode6.src = C549NLI616.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI616.c549Cert C549NLI616.ctxC
      C549NLI616.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI616.c549Cert C549NLI616.ctxC
      C549NLI616.sStepC C549NLI616.preC C549NLI616.hstepC
      C549NLI616.c549Check
      (hpre610_of_preC C549NLI616.piLit C549NLI616.preC fun _ => rfl)
      C549NLI616.piSJet rfl (fun _ _ => rfl) ⟨(62790130946087 : Int), 999999999999⟩ ⟨(7848766368261 : Int), 124999999999⟩ ⟨(50505963089611 : Int), 999999999999⟩ ⟨(73036626296979 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI616.leaf_pos x hmem

/-- Leaf `617` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI617.ctxC.D := hx
  have hsrc : (pnodes ⟨(60177902207681 : Int), 999999999999⟩ ⟨(30088951103841 : Int), 499999999999⟩ ⟨(9613104281529 : Int), 199999999999⟩ ⟨(70231513439807 : Int), 999999999999⟩).map PNode6.src = C549NLI617.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI617.c549Cert C549NLI617.ctxC
      C549NLI617.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI617.c549Cert C549NLI617.ctxC
      C549NLI617.sStepC C549NLI617.preC C549NLI617.hstepC
      C549NLI617.c549Check
      (hpre610_of_preC C549NLI617.piLit C549NLI617.preC fun _ => rfl)
      C549NLI617.piSJet rfl (fun _ _ => rfl) ⟨(60177902207681 : Int), 999999999999⟩ ⟨(30088951103841 : Int), 499999999999⟩ ⟨(9613104281529 : Int), 199999999999⟩ ⟨(70231513439807 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI617.leaf_pos x hmem

/-- Leaf `618` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI618.ctxC.D := hx
  have hsrc : (pnodes ⟨(486844704647 : Int), 7812499999⟩ ⟨(62316122194817 : Int), 999999999999⟩ ⟨(2499523032681 : Int), 49999999999⟩ ⟨(290311612291 : Int), 3999999999⟩).map PNode6.src = C549NLI618.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI618.c549Cert C549NLI618.ctxC
      C549NLI618.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI618.c549Cert C549NLI618.ctxC
      C549NLI618.sStepC C549NLI618.preC C549NLI618.hstepC
      C549NLI618.c549Check
      (hpre610_of_preC C549NLI618.piLit C549NLI618.preC fun _ => rfl)
      C549NLI618.piSJet rfl (fun _ _ => rfl) ⟨(486844704647 : Int), 7812499999⟩ ⟨(62316122194817 : Int), 999999999999⟩ ⟨(2499523032681 : Int), 49999999999⟩ ⟨(290311612291 : Int), 3999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI618.leaf_pos x hmem

/-- Leaf `619` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI619.ctxC.D := hx
  have hsrc : (pnodes ⟨(62640012332533 : Int), 999999999999⟩ ⟨(31320006166267 : Int), 499999999999⟩ ⟨(50435513478683 : Int), 999999999999⟩ ⟨(72827201444113 : Int), 999999999999⟩).map PNode6.src = C549NLI619.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI619.c549Cert C549NLI619.ctxC
      C549NLI619.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI619.c549Cert C549NLI619.ctxC
      C549NLI619.sStepC C549NLI619.preC C549NLI619.hstepC
      C549NLI619.c549Check
      (hpre610_of_preC C549NLI619.piLit C549NLI619.preC fun _ => rfl)
      C549NLI619.piSJet rfl (fun _ _ => rfl) ⟨(62640012332533 : Int), 999999999999⟩ ⟨(31320006166267 : Int), 499999999999⟩ ⟨(50435513478683 : Int), 999999999999⟩ ⟨(72827201444113 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI619.leaf_pos x hmem

/-- Leaf `620` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI620.ctxC.D := hx
  have hsrc : (pnodes ⟨(32439986512917 : Int), 499999999999⟩ ⟨(12975994605167 : Int), 199999999999⟩ ⟨(52494193088903 : Int), 999999999999⟩ ⟨(75254112788677 : Int), 999999999999⟩).map PNode6.src = C549NLI620.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI620.c549Cert C549NLI620.ctxC
      C549NLI620.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI620.c549Cert C549NLI620.ctxC
      C549NLI620.sStepC C549NLI620.preC C549NLI620.hstepC
      C549NLI620.c549Check
      (hpre610_of_preC C549NLI620.piLit C549NLI620.preC fun _ => rfl)
      C549NLI620.piSJet rfl (fun _ _ => rfl) ⟨(32439986512917 : Int), 499999999999⟩ ⟨(12975994605167 : Int), 199999999999⟩ ⟨(52494193088903 : Int), 999999999999⟩ ⟨(75254112788677 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI620.leaf_pos x hmem

/-- Leaf `621` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI621.ctxC.D := hx
  have hsrc : (pnodes ⟨(14885662101499 : Int), 249999999999⟩ ⟨(59542648405997 : Int), 999999999999⟩ ⟨(47280139142287 : Int), 999999999999⟩ ⟨(13935913893371 : Int), 199999999999⟩).map PNode6.src = C549NLI621.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI621.c549Cert C549NLI621.ctxC
      C549NLI621.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI621.c549Cert C549NLI621.ctxC
      C549NLI621.sStepC C549NLI621.preC C549NLI621.hstepC
      C549NLI621.c549Check
      (hpre610_of_preC C549NLI621.piLit C549NLI621.preC fun _ => rfl)
      C549NLI621.piSJet rfl (fun _ _ => rfl) ⟨(14885662101499 : Int), 249999999999⟩ ⟨(59542648405997 : Int), 999999999999⟩ ⟨(47280139142287 : Int), 999999999999⟩ ⟨(13935913893371 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI621.leaf_pos x hmem

/-- Leaf `622` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI622.ctxC.D := hx
  have hsrc : (pnodes ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩).map PNode6.src = C549NLI622.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI622.c549Cert C549NLI622.ctxC
      C549NLI622.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI622.c549Cert C549NLI622.ctxC
      C549NLI622.sStepC C549NLI622.preC C549NLI622.hstepC
      C549NLI622.c549Check
      (hpre610_of_preC C549NLI622.piLit C549NLI622.preC fun _ => rfl)
      C549NLI622.piSJet rfl (fun _ _ => rfl) ⟨(15128641511429 : Int), 249999999999⟩ ⟨(60514566045717 : Int), 999999999999⟩ ⟨(49714463083473 : Int), 999999999999⟩ ⟨(69659870569251 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI622.leaf_pos x hmem

/-- Leaf `623` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI623.ctxC.D := hx
  have hsrc : (pnodes ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩).map PNode6.src = C549NLI623.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI623.c549Cert C549NLI623.ctxC
      C549NLI623.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI623.c549Cert C549NLI623.ctxC
      C549NLI623.sStepC C549NLI623.preC C549NLI623.hstepC
      C549NLI623.c549Check
      (hpre610_of_preC C549NLI623.piLit C549NLI623.preC fun _ => rfl)
      C549NLI623.piSJet rfl (fun _ _ => rfl) ⟨(61911788754269 : Int), 999999999999⟩ ⟨(6191178875427 : Int), 99999999999⟩ ⟨(25496503888943 : Int), 499999999999⟩ ⟨(71174801238017 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI623.leaf_pos x hmem

/-- Leaf `624` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI624.ctxC.D := hx
  have hsrc : (pnodes ⟨(62015932898267 : Int), 999999999999⟩ ⟨(15503983224567 : Int), 249999999999⟩ ⟨(24850284788643 : Int), 499999999999⟩ ⟨(72262059548413 : Int), 999999999999⟩).map PNode6.src = C549NLI624.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI624.c549Cert C549NLI624.ctxC
      C549NLI624.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI624.c549Cert C549NLI624.ctxC
      C549NLI624.sStepC C549NLI624.preC C549NLI624.hstepC
      C549NLI624.c549Check
      (hpre610_of_preC C549NLI624.piLit C549NLI624.preC fun _ => rfl)
      C549NLI624.piSJet rfl (fun _ _ => rfl) ⟨(62015932898267 : Int), 999999999999⟩ ⟨(15503983224567 : Int), 249999999999⟩ ⟨(24850284788643 : Int), 499999999999⟩ ⟨(72262059548413 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI624.leaf_pos x hmem

/-- Leaf `625` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI625.ctxC.D := hx
  have hsrc : (pnodes ⟨(63888660587143 : Int), 999999999999⟩ ⟨(7986082573393 : Int), 124999999999⟩ ⟨(51346021968051 : Int), 999999999999⟩ ⟨(74344521864727 : Int), 999999999999⟩).map PNode6.src = C549NLI625.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI625.c549Cert C549NLI625.ctxC
      C549NLI625.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI625.c549Cert C549NLI625.ctxC
      C549NLI625.sStepC C549NLI625.preC C549NLI625.hstepC
      C549NLI625.c549Check
      (hpre610_of_preC C549NLI625.piLit C549NLI625.preC fun _ => rfl)
      C549NLI625.piSJet rfl (fun _ _ => rfl) ⟨(63888660587143 : Int), 999999999999⟩ ⟨(7986082573393 : Int), 124999999999⟩ ⟨(51346021968051 : Int), 999999999999⟩ ⟨(74344521864727 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI625.leaf_pos x hmem

/-- Leaf `626` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI626.ctxC.D := hx
  have hsrc : (pnodes ⟨(12293027438533 : Int), 199999999999⟩ ⟨(30732568596333 : Int), 499999999999⟩ ⟨(24556499350647 : Int), 499999999999⟩ ⟨(71720565661413 : Int), 999999999999⟩).map PNode6.src = C549NLI626.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI626.c549Cert C549NLI626.ctxC
      C549NLI626.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI626.c549Cert C549NLI626.ctxC
      C549NLI626.sStepC C549NLI626.preC C549NLI626.hstepC
      C549NLI626.c549Check
      (hpre610_of_preC C549NLI626.piLit C549NLI626.preC fun _ => rfl)
      C549NLI626.piSJet rfl (fun _ _ => rfl) ⟨(12293027438533 : Int), 199999999999⟩ ⟨(30732568596333 : Int), 499999999999⟩ ⟨(24556499350647 : Int), 499999999999⟩ ⟨(71720565661413 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI626.leaf_pos x hmem

/-- Leaf `627` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI627.ctxC.D := hx
  have hsrc : (pnodes ⟨(63491502400663 : Int), 999999999999⟩ ⟨(7936437800083 : Int), 124999999999⟩ ⟨(50900507309073 : Int), 999999999999⟩ ⟨(18492363474327 : Int), 249999999999⟩).map PNode6.src = C549NLI627.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI627.c549Cert C549NLI627.ctxC
      C549NLI627.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI627.c549Cert C549NLI627.ctxC
      C549NLI627.sStepC C549NLI627.preC C549NLI627.hstepC
      C549NLI627.c549Check
      (hpre610_of_preC C549NLI627.piLit C549NLI627.preC fun _ => rfl)
      C549NLI627.piSJet rfl (fun _ _ => rfl) ⟨(63491502400663 : Int), 999999999999⟩ ⟨(7936437800083 : Int), 124999999999⟩ ⟨(50900507309073 : Int), 999999999999⟩ ⟨(18492363474327 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI627.leaf_pos x hmem

/-- Leaf `628` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI628.ctxC.D := hx
  have hsrc : (pnodes ⟨(32024727273181 : Int), 499999999999⟩ ⟨(64049454546363 : Int), 999999999999⟩ ⟨(5162553863551 : Int), 99999999999⟩ ⟨(37213804615917 : Int), 499999999999⟩).map PNode6.src = C549NLI628.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI628.c549Cert C549NLI628.ctxC
      C549NLI628.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI628.c549Cert C549NLI628.ctxC
      C549NLI628.sStepC C549NLI628.preC C549NLI628.hstepC
      C549NLI628.c549Check
      (hpre610_of_preC C549NLI628.piLit C549NLI628.preC fun _ => rfl)
      C549NLI628.piSJet rfl (fun _ _ => rfl) ⟨(32024727273181 : Int), 499999999999⟩ ⟨(64049454546363 : Int), 999999999999⟩ ⟨(5162553863551 : Int), 99999999999⟩ ⟨(37213804615917 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI628.leaf_pos x hmem

/-- Leaf `629` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI629.ctxC.D := hx
  have hsrc : (pnodes ⟨(66202307753721 : Int), 999999999999⟩ ⟨(33101153876861 : Int), 499999999999⟩ ⟨(53565986303961 : Int), 999999999999⟩ ⟨(76786562725003 : Int), 999999999999⟩).map PNode6.src = C549NLI629.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI629.c549Cert C549NLI629.ctxC
      C549NLI629.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI629.c549Cert C549NLI629.ctxC
      C549NLI629.sStepC C549NLI629.preC C549NLI629.hstepC
      C549NLI629.c549Check
      (hpre610_of_preC C549NLI629.piLit C549NLI629.preC fun _ => rfl)
      C549NLI629.piSJet rfl (fun _ _ => rfl) ⟨(66202307753721 : Int), 999999999999⟩ ⟨(33101153876861 : Int), 499999999999⟩ ⟨(53565986303961 : Int), 999999999999⟩ ⟨(76786562725003 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI629.leaf_pos x hmem

/-- Leaf `630` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI630.ctxC.D := hx
  have hsrc : (pnodes ⟨(12937352157627 : Int), 199999999999⟩ ⟨(8085845098517 : Int), 124999999999⟩ ⟨(52261169599809 : Int), 999999999999⟩ ⟨(75083448206533 : Int), 999999999999⟩).map PNode6.src = C549NLI630.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI630.c549Cert C549NLI630.ctxC
      C549NLI630.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI630.c549Cert C549NLI630.ctxC
      C549NLI630.sStepC C549NLI630.preC C549NLI630.hstepC
      C549NLI630.c549Check
      (hpre610_of_preC C549NLI630.piLit C549NLI630.preC fun _ => rfl)
      C549NLI630.piSJet rfl (fun _ _ => rfl) ⟨(12937352157627 : Int), 199999999999⟩ ⟨(8085845098517 : Int), 124999999999⟩ ⟨(52261169599809 : Int), 999999999999⟩ ⟨(75083448206533 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI630.leaf_pos x hmem

/-- Leaf `631` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI631.ctxC.D := hx
  have hsrc : (pnodes ⟨(33437388911263 : Int), 499999999999⟩ ⟨(66874777822527 : Int), 999999999999⟩ ⟨(5423654045821 : Int), 99999999999⟩ ⟨(77478187231953 : Int), 999999999999⟩).map PNode6.src = C549NLI631.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI631.c549Cert C549NLI631.ctxC
      C549NLI631.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI631.c549Cert C549NLI631.ctxC
      C549NLI631.sStepC C549NLI631.preC C549NLI631.hstepC
      C549NLI631.c549Check
      (hpre610_of_preC C549NLI631.piLit C549NLI631.preC fun _ => rfl)
      C549NLI631.piSJet rfl (fun _ _ => rfl) ⟨(33437388911263 : Int), 499999999999⟩ ⟨(66874777822527 : Int), 999999999999⟩ ⟨(5423654045821 : Int), 99999999999⟩ ⟨(77478187231953 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI631.leaf_pos x hmem

/-- Leaf `632` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI632.ctxC.D := hx
  have hsrc : (pnodes ⟨(67135128191741 : Int), 999999999999⟩ ⟨(33567564095871 : Int), 499999999999⟩ ⟨(3412956189691 : Int), 62499999999⟩ ⟨(38833921276183 : Int), 499999999999⟩).map PNode6.src = C549NLI632.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI632.c549Cert C549NLI632.ctxC
      C549NLI632.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI632.c549Cert C549NLI632.ctxC
      C549NLI632.sStepC C549NLI632.preC C549NLI632.hstepC
      C549NLI632.c549Check
      (hpre610_of_preC C549NLI632.piLit C549NLI632.preC fun _ => rfl)
      C549NLI632.piSJet rfl (fun _ _ => rfl) ⟨(67135128191741 : Int), 999999999999⟩ ⟨(33567564095871 : Int), 499999999999⟩ ⟨(3412956189691 : Int), 62499999999⟩ ⟨(38833921276183 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI632.leaf_pos x hmem

/-- Leaf `633` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI633.ctxC.D := hx
  have hsrc : (pnodes ⟨(69468787550837 : Int), 999999999999⟩ ⟨(34734393775419 : Int), 499999999999⟩ ⟨(28384973033951 : Int), 499999999999⟩ ⟨(80181033362101 : Int), 999999999999⟩).map PNode6.src = C549NLI633.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI633.c549Cert C549NLI633.ctxC
      C549NLI633.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI633.c549Cert C549NLI633.ctxC
      C549NLI633.sStepC C549NLI633.preC C549NLI633.hstepC
      C549NLI633.c549Check
      (hpre610_of_preC C549NLI633.piLit C549NLI633.preC fun _ => rfl)
      C549NLI633.piSJet rfl (fun _ _ => rfl) ⟨(69468787550837 : Int), 999999999999⟩ ⟨(34734393775419 : Int), 499999999999⟩ ⟨(28384973033951 : Int), 499999999999⟩ ⟨(80181033362101 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI633.leaf_pos x hmem

/-- Leaf `634` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI634.ctxC.D := hx
  have hsrc : (pnodes ⟨(66699692879057 : Int), 999999999999⟩ ⟨(33349846439529 : Int), 499999999999⟩ ⟨(54163239704979 : Int), 999999999999⟩ ⟨(1206675111799 : Int), 15624999999⟩).map PNode6.src = C549NLI634.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI634.c549Cert C549NLI634.ctxC
      C549NLI634.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI634.c549Cert C549NLI634.ctxC
      C549NLI634.sStepC C549NLI634.preC C549NLI634.hstepC
      C549NLI634.c549Check
      (hpre610_of_preC C549NLI634.piLit C549NLI634.preC fun _ => rfl)
      C549NLI634.piSJet rfl (fun _ _ => rfl) ⟨(66699692879057 : Int), 999999999999⟩ ⟨(33349846439529 : Int), 499999999999⟩ ⟨(54163239704979 : Int), 999999999999⟩ ⟨(1206675111799 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI634.leaf_pos x hmem

/-- Leaf `635` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI635.ctxC.D := hx
  have hsrc : (pnodes ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(56402428291257 : Int), 999999999999⟩ ⟨(4991323179749 : Int), 62499999999⟩).map PNode6.src = C549NLI635.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI635.c549Cert C549NLI635.ctxC
      C549NLI635.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI635.c549Cert C549NLI635.ctxC
      C549NLI635.sStepC C549NLI635.preC C549NLI635.hstepC
      C549NLI635.c549Check
      (hpre610_of_preC C549NLI635.piLit C549NLI635.preC fun _ => rfl)
      C549NLI635.piSJet rfl (fun _ _ => rfl) ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(56402428291257 : Int), 999999999999⟩ ⟨(4991323179749 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI635.leaf_pos x hmem

/-- Leaf `636` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI636.ctxC.D := hx
  have hsrc : (pnodes ⟨(69328832203707 : Int), 999999999999⟩ ⟨(17332208050927 : Int), 249999999999⟩ ⟨(11335017932817 : Int), 199999999999⟩ ⟨(2000141895127 : Int), 24999999999⟩).map PNode6.src = C549NLI636.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI636.c549Cert C549NLI636.ctxC
      C549NLI636.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI636.c549Cert C549NLI636.ctxC
      C549NLI636.sStepC C549NLI636.preC C549NLI636.hstepC
      C549NLI636.c549Check
      (hpre610_of_preC C549NLI636.piLit C549NLI636.preC fun _ => rfl)
      C549NLI636.piSJet rfl (fun _ _ => rfl) ⟨(69328832203707 : Int), 999999999999⟩ ⟨(17332208050927 : Int), 249999999999⟩ ⟨(11335017932817 : Int), 199999999999⟩ ⟨(2000141895127 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI636.leaf_pos x hmem

/-- Leaf `637` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI637.ctxC.D := hx
  have hsrc : (pnodes ⟨(35944701726739 : Int), 499999999999⟩ ⟨(71889403453479 : Int), 999999999999⟩ ⟨(29542546204719 : Int), 499999999999⟩ ⟨(16547053529571 : Int), 199999999999⟩).map PNode6.src = C549NLI637.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI637.c549Cert C549NLI637.ctxC
      C549NLI637.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI637.c549Cert C549NLI637.ctxC
      C549NLI637.sStepC C549NLI637.preC C549NLI637.hstepC
      C549NLI637.c549Check
      (hpre610_of_preC C549NLI637.piLit C549NLI637.preC fun _ => rfl)
      C549NLI637.piSJet rfl (fun _ _ => rfl) ⟨(35944701726739 : Int), 499999999999⟩ ⟨(71889403453479 : Int), 999999999999⟩ ⟨(29542546204719 : Int), 499999999999⟩ ⟨(16547053529571 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI637.leaf_pos x hmem

/-- Leaf `638` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI638.ctxC.D := hx
  have hsrc : (pnodes ⟨(65898264914721 : Int), 999999999999⟩ ⟨(32949132457361 : Int), 499999999999⟩ ⟨(5323956017323 : Int), 99999999999⟩ ⟨(76489946202769 : Int), 999999999999⟩).map PNode6.src = C549NLI638.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI638.c549Cert C549NLI638.ctxC
      C549NLI638.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI638.c549Cert C549NLI638.ctxC
      C549NLI638.sStepC C549NLI638.preC C549NLI638.hstepC
      C549NLI638.c549Check
      (hpre610_of_preC C549NLI638.piLit C549NLI638.preC fun _ => rfl)
      C549NLI638.piSJet rfl (fun _ _ => rfl) ⟨(65898264914721 : Int), 999999999999⟩ ⟨(32949132457361 : Int), 499999999999⟩ ⟨(5323956017323 : Int), 99999999999⟩ ⟨(76489946202769 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI638.leaf_pos x hmem

/-- Leaf `639` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI639.ctxC.D := hx
  have hsrc : (pnodes ⟨(13594905931747 : Int), 199999999999⟩ ⟨(4248408103671 : Int), 62499999999⟩ ⟨(27538227373313 : Int), 499999999999⟩ ⟨(9848586111401 : Int), 124999999999⟩).map PNode6.src = C549NLI639.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI639.c549Cert C549NLI639.ctxC
      C549NLI639.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI639.c549Cert C549NLI639.ctxC
      C549NLI639.sStepC C549NLI639.preC C549NLI639.hstepC
      C549NLI639.c549Check
      (hpre610_of_preC C549NLI639.piLit C549NLI639.preC fun _ => rfl)
      C549NLI639.piSJet rfl (fun _ _ => rfl) ⟨(13594905931747 : Int), 199999999999⟩ ⟨(4248408103671 : Int), 62499999999⟩ ⟨(27538227373313 : Int), 499999999999⟩ ⟨(9848586111401 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI639.leaf_pos x hmem

/-- Leaf `640` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI640.ctxC.D := hx
  have hsrc : (pnodes ⟨(68543698167963 : Int), 999999999999⟩ ⟨(17135924541991 : Int), 249999999999⟩ ⟨(27908048996561 : Int), 499999999999⟩ ⟨(792530145919 : Int), 9999999999⟩).map PNode6.src = C549NLI640.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI640.c549Cert C549NLI640.ctxC
      C549NLI640.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI640.c549Cert C549NLI640.ctxC
      C549NLI640.sStepC C549NLI640.preC C549NLI640.hstepC
      C549NLI640.c549Check
      (hpre610_of_preC C549NLI640.piLit C549NLI640.preC fun _ => rfl)
      C549NLI640.piSJet rfl (fun _ _ => rfl) ⟨(68543698167963 : Int), 999999999999⟩ ⟨(17135924541991 : Int), 249999999999⟩ ⟨(27908048996561 : Int), 499999999999⟩ ⟨(792530145919 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI640.leaf_pos x hmem

/-- Leaf `641` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI641.ctxC.D := hx
  have hsrc : (pnodes ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(11562897234729 : Int), 199999999999⟩ ⟨(40864569279783 : Int), 499999999999⟩).map PNode6.src = C549NLI641.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI641.c549Cert C549NLI641.ctxC
      C549NLI641.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI641.c549Cert C549NLI641.ctxC
      C549NLI641.sStepC C549NLI641.preC C549NLI641.hstepC
      C549NLI641.c549Check
      (hpre610_of_preC C549NLI641.piLit C549NLI641.preC fun _ => rfl)
      C549NLI641.piSJet rfl (fun _ _ => rfl) ⟨(70789006566031 : Int), 999999999999⟩ ⟨(4424312910377 : Int), 62499999999⟩ ⟨(11562897234729 : Int), 199999999999⟩ ⟨(40864569279783 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI641.leaf_pos x hmem

/-- Leaf `642` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI642.ctxC.D := hx
  have hsrc : (pnodes ⟨(34080435244349 : Int), 499999999999⟩ ⟨(68160870488699 : Int), 999999999999⟩ ⟨(55410823690457 : Int), 999999999999⟩ ⟨(9859520422461 : Int), 124999999999⟩).map PNode6.src = C549NLI642.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI642.c549Cert C549NLI642.ctxC
      C549NLI642.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI642.c549Cert C549NLI642.ctxC
      C549NLI642.sStepC C549NLI642.preC C549NLI642.hstepC
      C549NLI642.c549Check
      (hpre610_of_preC C549NLI642.piLit C549NLI642.preC fun _ => rfl)
      C549NLI642.piSJet rfl (fun _ _ => rfl) ⟨(34080435244349 : Int), 499999999999⟩ ⟨(68160870488699 : Int), 999999999999⟩ ⟨(55410823690457 : Int), 999999999999⟩ ⟨(9859520422461 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI642.leaf_pos x hmem

/-- Leaf `643` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI643.ctxC.D := hx
  have hsrc : (pnodes ⟨(17625679750431 : Int), 249999999999⟩ ⟨(2820108760069 : Int), 39999999999⟩ ⟨(57524631239629 : Int), 999999999999⟩ ⟨(16287643873829 : Int), 199999999999⟩).map PNode6.src = C549NLI643.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI643.c549Cert C549NLI643.ctxC
      C549NLI643.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI643.c549Cert C549NLI643.ctxC
      C549NLI643.sStepC C549NLI643.preC C549NLI643.hstepC
      C549NLI643.c549Check
      (hpre610_of_preC C549NLI643.piLit C549NLI643.preC fun _ => rfl)
      C549NLI643.piSJet rfl (fun _ _ => rfl) ⟨(17625679750431 : Int), 249999999999⟩ ⟨(2820108760069 : Int), 39999999999⟩ ⟨(57524631239629 : Int), 999999999999⟩ ⟨(16287643873829 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI643.leaf_pos x hmem

/-- Leaf `644` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI644.ctxC.D := hx
  have hsrc : (pnodes ⟨(70940042461633 : Int), 999999999999⟩ ⟨(35470021230817 : Int), 499999999999⟩ ⟨(58105182215861 : Int), 999999999999⟩ ⟨(40892441381563 : Int), 499999999999⟩).map PNode6.src = C549NLI644.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI644.c549Cert C549NLI644.ctxC
      C549NLI644.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI644.c549Cert C549NLI644.ctxC
      C549NLI644.sStepC C549NLI644.preC C549NLI644.hstepC
      C549NLI644.c549Check
      (hpre610_of_preC C549NLI644.piLit C549NLI644.preC fun _ => rfl)
      C549NLI644.piSJet rfl (fun _ _ => rfl) ⟨(70940042461633 : Int), 999999999999⟩ ⟨(35470021230817 : Int), 499999999999⟩ ⟨(58105182215861 : Int), 999999999999⟩ ⟨(40892441381563 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI644.leaf_pos x hmem

/-- Leaf `645` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI645.ctxC.D := hx
  have hsrc : (pnodes ⟨(73430976255437 : Int), 999999999999⟩ ⟨(36715488127719 : Int), 499999999999⟩ ⟨(60396404092293 : Int), 999999999999⟩ ⟨(5279859624811 : Int), 62499999999⟩).map PNode6.src = C549NLI645.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI645.c549Cert C549NLI645.ctxC
      C549NLI645.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI645.c549Cert C549NLI645.ctxC
      C549NLI645.sStepC C549NLI645.preC C549NLI645.hstepC
      C549NLI645.c549Check
      (hpre610_of_preC C549NLI645.piLit C549NLI645.preC fun _ => rfl)
      C549NLI645.piSJet rfl (fun _ _ => rfl) ⟨(73430976255437 : Int), 999999999999⟩ ⟨(36715488127719 : Int), 499999999999⟩ ⟨(60396404092293 : Int), 999999999999⟩ ⟨(5279859624811 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI645.leaf_pos x hmem

/-- Leaf `646` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI646.ctxC.D := hx
  have hsrc : (pnodes ⟨(14151213024749 : Int), 249999999999⟩ ⟨(56604852098997 : Int), 999999999999⟩ ⟨(22941170880951 : Int), 499999999999⟩ ⟨(65597479195031 : Int), 999999999999⟩).map PNode6.src = C549NLI646.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI646.c549Cert C549NLI646.ctxC
      C549NLI646.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI646.c549Cert C549NLI646.ctxC
      C549NLI646.sStepC C549NLI646.preC C549NLI646.hstepC
      C549NLI646.c549Check
      (hpre610_of_preC C549NLI646.piLit C549NLI646.preC fun _ => rfl)
      C549NLI646.piSJet rfl (fun _ _ => rfl) ⟨(14151213024749 : Int), 249999999999⟩ ⟨(56604852098997 : Int), 999999999999⟩ ⟨(22941170880951 : Int), 499999999999⟩ ⟨(65597479195031 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI646.leaf_pos x hmem

/-- Leaf `647` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI647.ctxC.D := hx
  have hsrc : (pnodes ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩).map PNode6.src = C549NLI647.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI647.c549Cert C549NLI647.ctxC
      C549NLI647.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI647.c549Cert C549NLI647.ctxC
      C549NLI647.sStepC C549NLI647.preC C549NLI647.hstepC
      C549NLI647.c549Check
      (hpre610_of_preC C549NLI647.piLit C549NLI647.preC fun _ => rfl)
      C549NLI647.piSJet rfl (fun _ _ => rfl) ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI647.leaf_pos x hmem

/-- Leaf `648` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI648.ctxC.D := hx
  have hsrc : (pnodes ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩).map PNode6.src = C549NLI648.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI648.c549Cert C549NLI648.ctxC
      C549NLI648.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI648.c549Cert C549NLI648.ctxC
      C549NLI648.sStepC C549NLI648.preC C549NLI648.hstepC
      C549NLI648.c549Check
      (hpre610_of_preC C549NLI648.piLit C549NLI648.preC fun _ => rfl)
      C549NLI648.piSJet rfl (fun _ _ => rfl) ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI648.leaf_pos x hmem

/-- Leaf `649` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI649.ctxC.D := hx
  have hsrc : (pnodes ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩).map PNode6.src = C549NLI649.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI649.c549Cert C549NLI649.ctxC
      C549NLI649.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI649.c549Cert C549NLI649.ctxC
      C549NLI649.sStepC C549NLI649.preC C549NLI649.hstepC
      C549NLI649.c549Check
      (hpre610_of_preC C549NLI649.piLit C549NLI649.preC fun _ => rfl)
      C549NLI649.piSJet rfl (fun _ _ => rfl) ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI649.leaf_pos x hmem

/-- Leaf `650` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI650.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI650.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI650.c549Cert C549NLI650.ctxC
      C549NLI650.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI650.c549Cert C549NLI650.ctxC
      C549NLI650.sStepC C549NLI650.preC C549NLI650.hstepC
      C549NLI650.c549Check
      (hpre610_of_preC C549NLI650.piLit C549NLI650.preC fun _ => rfl)
      C549NLI650.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI650.leaf_pos x hmem

/-- Leaf `651` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI651.ctxC.D := hx
  have hsrc : (pnodes ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(48276007489207 : Int), 999999999999⟩ ⟨(68047273419857 : Int), 999999999999⟩).map PNode6.src = C549NLI651.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI651.c549Cert C549NLI651.ctxC
      C549NLI651.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI651.c549Cert C549NLI651.ctxC
      C549NLI651.sStepC C549NLI651.preC C549NLI651.hstepC
      C549NLI651.c549Check
      (hpre610_of_preC C549NLI651.piLit C549NLI651.preC fun _ => rfl)
      C549NLI651.piSJet rfl (fun _ _ => rfl) ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(48276007489207 : Int), 999999999999⟩ ⟨(68047273419857 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI651.leaf_pos x hmem

/-- Leaf `652` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI652.ctxC.D := hx
  have hsrc : (pnodes ⟨(61444192490221 : Int), 999999999999⟩ ⟨(30722096245111 : Int), 499999999999⟩ ⟨(25345517734487 : Int), 499999999999⟩ ⟨(70577592085831 : Int), 999999999999⟩).map PNode6.src = C549NLI652.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI652.c549Cert C549NLI652.ctxC
      C549NLI652.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI652.c549Cert C549NLI652.ctxC
      C549NLI652.sStepC C549NLI652.preC C549NLI652.hstepC
      C549NLI652.c549Check
      (hpre610_of_preC C549NLI652.piLit C549NLI652.preC fun _ => rfl)
      C549NLI652.piSJet rfl (fun _ _ => rfl) ⟨(61444192490221 : Int), 999999999999⟩ ⟨(30722096245111 : Int), 499999999999⟩ ⟨(25345517734487 : Int), 499999999999⟩ ⟨(70577592085831 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI652.leaf_pos x hmem

/-- Leaf `653` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI653.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩).map PNode6.src = C549NLI653.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI653.c549Cert C549NLI653.ctxC
      C549NLI653.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI653.c549Cert C549NLI653.ctxC
      C549NLI653.sStepC C549NLI653.preC C549NLI653.hstepC
      C549NLI653.c549Check
      (hpre610_of_preC C549NLI653.piLit C549NLI653.preC fun _ => rfl)
      C549NLI653.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI653.leaf_pos x hmem

/-- Leaf `654` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI654.ctxC.D := hx
  have hsrc : (pnodes ⟨(62022062211399 : Int), 999999999999⟩ ⟨(310110311057 : Int), 4999999999⟩ ⟨(51059535978651 : Int), 999999999999⟩ ⟨(14263794989489 : Int), 199999999999⟩).map PNode6.src = C549NLI654.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI654.c549Cert C549NLI654.ctxC
      C549NLI654.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI654.c549Cert C549NLI654.ctxC
      C549NLI654.sStepC C549NLI654.preC C549NLI654.hstepC
      C549NLI654.c549Check
      (hpre610_of_preC C549NLI654.piLit C549NLI654.preC fun _ => rfl)
      C549NLI654.piSJet rfl (fun _ _ => rfl) ⟨(62022062211399 : Int), 999999999999⟩ ⟨(310110311057 : Int), 4999999999⟩ ⟨(51059535978651 : Int), 999999999999⟩ ⟨(14263794989489 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI654.leaf_pos x hmem

/-- Leaf `655` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI655.ctxC.D := hx
  have hsrc : (pnodes ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩).map PNode6.src = C549NLI655.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI655.c549Cert C549NLI655.ctxC
      C549NLI655.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI655.c549Cert C549NLI655.ctxC
      C549NLI655.sStepC C549NLI655.preC C549NLI655.hstepC
      C549NLI655.c549Check
      (hpre610_of_preC C549NLI655.piLit C549NLI655.preC fun _ => rfl)
      C549NLI655.piSJet rfl (fun _ _ => rfl) ⟨(58995780861747 : Int), 999999999999⟩ ⟨(14748945215437 : Int), 249999999999⟩ ⟨(1930318366379 : Int), 39999999999⟩ ⟨(2722402967009 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI655.leaf_pos x hmem

/-- Leaf `656` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI656.ctxC.D := hx
  have hsrc : (pnodes ⟨(3834396212893 : Int), 62499999999⟩ ⟨(61350339406289 : Int), 999999999999⟩ ⟨(10117241146643 : Int), 199999999999⟩ ⟨(35244730386437 : Int), 499999999999⟩).map PNode6.src = C549NLI656.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI656.c549Cert C549NLI656.ctxC
      C549NLI656.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI656.c549Cert C549NLI656.ctxC
      C549NLI656.sStepC C549NLI656.preC C549NLI656.hstepC
      C549NLI656.c549Check
      (hpre610_of_preC C549NLI656.piLit C549NLI656.preC fun _ => rfl)
      C549NLI656.piSJet rfl (fun _ _ => rfl) ⟨(3834396212893 : Int), 62499999999⟩ ⟨(61350339406289 : Int), 999999999999⟩ ⟨(10117241146643 : Int), 199999999999⟩ ⟨(35244730386437 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI656.leaf_pos x hmem

/-- Leaf `657` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI657.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI657.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI657.c549Cert C549NLI657.ctxC
      C549NLI657.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI657.c549Cert C549NLI657.ctxC
      C549NLI657.sStepC C549NLI657.preC C549NLI657.hstepC
      C549NLI657.c549Check
      (hpre610_of_preC C549NLI657.piLit C549NLI657.preC fun _ => rfl)
      C549NLI657.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI657.leaf_pos x hmem

/-- Leaf `658` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI658.ctxC.D := hx
  have hsrc : (pnodes ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩).map PNode6.src = C549NLI658.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI658.c549Cert C549NLI658.ctxC
      C549NLI658.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI658.c549Cert C549NLI658.ctxC
      C549NLI658.sStepC C549NLI658.preC C549NLI658.hstepC
      C549NLI658.c549Check
      (hpre610_of_preC C549NLI658.piLit C549NLI658.preC fun _ => rfl)
      C549NLI658.piSJet rfl (fun _ _ => rfl) ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI658.leaf_pos x hmem

/-- Leaf `659` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI659.ctxC.D := hx
  have hsrc : (pnodes ⟨(31365967984937 : Int), 499999999999⟩ ⟨(501855487759 : Int), 7999999999⟩ ⟨(49548545000381 : Int), 999999999999⟩ ⟨(7359030689841 : Int), 99999999999⟩).map PNode6.src = C549NLI659.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI659.c549Cert C549NLI659.ctxC
      C549NLI659.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI659.c549Cert C549NLI659.ctxC
      C549NLI659.sStepC C549NLI659.preC C549NLI659.hstepC
      C549NLI659.c549Check
      (hpre610_of_preC C549NLI659.piLit C549NLI659.preC fun _ => rfl)
      C549NLI659.piSJet rfl (fun _ _ => rfl) ⟨(31365967984937 : Int), 499999999999⟩ ⟨(501855487759 : Int), 7999999999⟩ ⟨(49548545000381 : Int), 999999999999⟩ ⟨(7359030689841 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI659.leaf_pos x hmem

/-- Leaf `660` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI660.ctxC.D := hx
  have hsrc : (pnodes ⟨(63453476960249 : Int), 999999999999⟩ ⟨(253813907841 : Int), 3999999999⟩ ⟨(49915926690169 : Int), 999999999999⟩ ⟨(37286350516481 : Int), 499999999999⟩).map PNode6.src = C549NLI660.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI660.c549Cert C549NLI660.ctxC
      C549NLI660.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI660.c549Cert C549NLI660.ctxC
      C549NLI660.sStepC C549NLI660.preC C549NLI660.hstepC
      C549NLI660.c549Check
      (hpre610_of_preC C549NLI660.piLit C549NLI660.preC fun _ => rfl)
      C549NLI660.piSJet rfl (fun _ _ => rfl) ⟨(63453476960249 : Int), 999999999999⟩ ⟨(253813907841 : Int), 3999999999⟩ ⟨(49915926690169 : Int), 999999999999⟩ ⟨(37286350516481 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI660.leaf_pos x hmem

/-- Leaf `661` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI661.ctxC.D := hx
  have hsrc : (pnodes ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩).map PNode6.src = C549NLI661.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI661.c549Cert C549NLI661.ctxC
      C549NLI661.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI661.c549Cert C549NLI661.ctxC
      C549NLI661.sStepC C549NLI661.preC C549NLI661.hstepC
      C549NLI661.c549Check
      (hpre610_of_preC C549NLI661.piLit C549NLI661.preC fun _ => rfl)
      C549NLI661.piSJet rfl (fun _ _ => rfl) ⟨(27485756197209 : Int), 499999999999⟩ ⟨(54971512394419 : Int), 999999999999⟩ ⟨(9303830784129 : Int), 199999999999⟩ ⟨(12457451855603 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI661.leaf_pos x hmem

/-- Leaf `662` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI662.ctxC.D := hx
  have hsrc : (pnodes ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩).map PNode6.src = C549NLI662.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI662.c549Cert C549NLI662.ctxC
      C549NLI662.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI662.c549Cert C549NLI662.ctxC
      C549NLI662.sStepC C549NLI662.preC C549NLI662.hstepC
      C549NLI662.c549Check
      (hpre610_of_preC C549NLI662.piLit C549NLI662.preC fun _ => rfl)
      C549NLI662.piSJet rfl (fun _ _ => rfl) ⟨(58385125946779 : Int), 999999999999⟩ ⟨(2919256297339 : Int), 49999999999⟩ ⟨(9970441606771 : Int), 199999999999⟩ ⟨(13164198749323 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI662.leaf_pos x hmem

/-- Leaf `663` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI663.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI663.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI663.c549Cert C549NLI663.ctxC
      C549NLI663.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI663.c549Cert C549NLI663.ctxC
      C549NLI663.sStepC C549NLI663.preC C549NLI663.hstepC
      C549NLI663.c549Check
      (hpre610_of_preC C549NLI663.piLit C549NLI663.preC fun _ => rfl)
      C549NLI663.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI663.leaf_pos x hmem

/-- Leaf `664` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI664.ctxC.D := hx
  have hsrc : (pnodes ⟨(54807366087399 : Int), 999999999999⟩ ⟨(274036830437 : Int), 4999999999⟩ ⟨(22947108521857 : Int), 499999999999⟩ ⟨(62461312800973 : Int), 999999999999⟩).map PNode6.src = C549NLI664.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI664.c549Cert C549NLI664.ctxC
      C549NLI664.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI664.c549Cert C549NLI664.ctxC
      C549NLI664.sStepC C549NLI664.preC C549NLI664.hstepC
      C549NLI664.c549Check
      (hpre610_of_preC C549NLI664.piLit C549NLI664.preC fun _ => rfl)
      C549NLI664.piSJet rfl (fun _ _ => rfl) ⟨(54807366087399 : Int), 999999999999⟩ ⟨(274036830437 : Int), 4999999999⟩ ⟨(22947108521857 : Int), 499999999999⟩ ⟨(62461312800973 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI664.leaf_pos x hmem

/-- Leaf `665` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI665.ctxC.D := hx
  have hsrc : (pnodes ⟨(53646720930953 : Int), 999999999999⟩ ⟨(26823360465477 : Int), 499999999999⟩ ⟨(22615714460589 : Int), 499999999999⟩ ⟨(152275637641 : Int), 2499999999⟩).map PNode6.src = C549NLI665.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI665.c549Cert C549NLI665.ctxC
      C549NLI665.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI665.c549Cert C549NLI665.ctxC
      C549NLI665.sStepC C549NLI665.preC C549NLI665.hstepC
      C549NLI665.c549Check
      (hpre610_of_preC C549NLI665.piLit C549NLI665.preC fun _ => rfl)
      C549NLI665.piSJet rfl (fun _ _ => rfl) ⟨(53646720930953 : Int), 999999999999⟩ ⟨(26823360465477 : Int), 499999999999⟩ ⟨(22615714460589 : Int), 499999999999⟩ ⟨(152275637641 : Int), 2499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI665.leaf_pos x hmem

/-- Leaf `666` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI666.ctxC.D := hx
  have hsrc : (pnodes ⟨(27655307129977 : Int), 499999999999⟩ ⟨(11062122851991 : Int), 199999999999⟩ ⟨(23604668679631 : Int), 499999999999⟩ ⟨(779603922447 : Int), 12499999999⟩).map PNode6.src = C549NLI666.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI666.c549Cert C549NLI666.ctxC
      C549NLI666.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI666.c549Cert C549NLI666.ctxC
      C549NLI666.sStepC C549NLI666.preC C549NLI666.hstepC
      C549NLI666.c549Check
      (hpre610_of_preC C549NLI666.piLit C549NLI666.preC fun _ => rfl)
      C549NLI666.piSJet rfl (fun _ _ => rfl) ⟨(27655307129977 : Int), 499999999999⟩ ⟨(11062122851991 : Int), 199999999999⟩ ⟨(23604668679631 : Int), 499999999999⟩ ⟨(779603922447 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI666.leaf_pos x hmem

/-- Leaf `667` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI667.ctxC.D := hx
  have hsrc : (pnodes ⟨(58244146796089 : Int), 999999999999⟩ ⟨(5824414679609 : Int), 99999999999⟩ ⟨(48598449985981 : Int), 999999999999⟩ ⟨(66505277467047 : Int), 999999999999⟩).map PNode6.src = C549NLI667.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI667.c549Cert C549NLI667.ctxC
      C549NLI667.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI667.c549Cert C549NLI667.ctxC
      C549NLI667.sStepC C549NLI667.preC C549NLI667.hstepC
      C549NLI667.c549Check
      (hpre610_of_preC C549NLI667.piLit C549NLI667.preC fun _ => rfl)
      C549NLI667.piSJet rfl (fun _ _ => rfl) ⟨(58244146796089 : Int), 999999999999⟩ ⟨(5824414679609 : Int), 99999999999⟩ ⟨(48598449985981 : Int), 999999999999⟩ ⟨(66505277467047 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI667.leaf_pos x hmem

/-- Leaf `668` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI668.ctxC.D := hx
  have hsrc : (pnodes ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩).map PNode6.src = C549NLI668.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI668.c549Cert C549NLI668.ctxC
      C549NLI668.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI668.c549Cert C549NLI668.ctxC
      C549NLI668.sStepC C549NLI668.preC C549NLI668.hstepC
      C549NLI668.c549Check
      (hpre610_of_preC C549NLI668.piLit C549NLI668.preC fun _ => rfl)
      C549NLI668.piSJet rfl (fun _ _ => rfl) ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI668.leaf_pos x hmem

/-- Leaf `669` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI669.ctxC.D := hx
  have hsrc : (pnodes ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩).map PNode6.src = C549NLI669.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI669.c549Cert C549NLI669.ctxC
      C549NLI669.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI669.c549Cert C549NLI669.ctxC
      C549NLI669.sStepC C549NLI669.preC C549NLI669.hstepC
      C549NLI669.c549Check
      (hpre610_of_preC C549NLI669.piLit C549NLI669.preC fun _ => rfl)
      C549NLI669.piSJet rfl (fun _ _ => rfl) ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI669.leaf_pos x hmem

/-- Leaf `670` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI670.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩).map PNode6.src = C549NLI670.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI670.c549Cert C549NLI670.ctxC
      C549NLI670.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI670.c549Cert C549NLI670.ctxC
      C549NLI670.sStepC C549NLI670.preC C549NLI670.hstepC
      C549NLI670.c549Check
      (hpre610_of_preC C549NLI670.piLit C549NLI670.preC fun _ => rfl)
      C549NLI670.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(9680832232929 : Int), 199999999999⟩ ⟨(17144316647683 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI670.leaf_pos x hmem

/-- Leaf `671` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI671.ctxC.D := hx
  have hsrc : (pnodes ⟨(62050147096323 : Int), 999999999999⟩ ⟨(15512536774081 : Int), 249999999999⟩ ⟨(25545656872241 : Int), 499999999999⟩ ⟨(71345071092639 : Int), 999999999999⟩).map PNode6.src = C549NLI671.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI671.c549Cert C549NLI671.ctxC
      C549NLI671.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI671.c549Cert C549NLI671.ctxC
      C549NLI671.sStepC C549NLI671.preC C549NLI671.hstepC
      C549NLI671.c549Check
      (hpre610_of_preC C549NLI671.piLit C549NLI671.preC fun _ => rfl)
      C549NLI671.piSJet rfl (fun _ _ => rfl) ⟨(62050147096323 : Int), 999999999999⟩ ⟨(15512536774081 : Int), 249999999999⟩ ⟨(25545656872241 : Int), 499999999999⟩ ⟨(71345071092639 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI671.leaf_pos x hmem

/-- Leaf `672` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI672.ctxC.D := hx
  have hsrc : (pnodes ⟨(14861740241589 : Int), 249999999999⟩ ⟨(59446960966357 : Int), 999999999999⟩ ⟨(23855725659811 : Int), 499999999999⟩ ⟨(8652582480507 : Int), 124999999999⟩).map PNode6.src = C549NLI672.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI672.c549Cert C549NLI672.ctxC
      C549NLI672.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI672.c549Cert C549NLI672.ctxC
      C549NLI672.sStepC C549NLI672.preC C549NLI672.hstepC
      C549NLI672.c549Check
      (hpre610_of_preC C549NLI672.piLit C549NLI672.preC fun _ => rfl)
      C549NLI672.piSJet rfl (fun _ _ => rfl) ⟨(14861740241589 : Int), 249999999999⟩ ⟨(59446960966357 : Int), 999999999999⟩ ⟨(23855725659811 : Int), 499999999999⟩ ⟨(8652582480507 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI672.leaf_pos x hmem

/-- Leaf `673` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI673.ctxC.D := hx
  have hsrc : (pnodes ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩).map PNode6.src = C549NLI673.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI673.c549Cert C549NLI673.ctxC
      C549NLI673.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI673.c549Cert C549NLI673.ctxC
      C549NLI673.sStepC C549NLI673.preC C549NLI673.hstepC
      C549NLI673.c549Check
      (hpre610_of_preC C549NLI673.piLit C549NLI673.preC fun _ => rfl)
      C549NLI673.piSJet rfl (fun _ _ => rfl) ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI673.leaf_pos x hmem

/-- Leaf `674` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI674.ctxC.D := hx
  have hsrc : (pnodes ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩).map PNode6.src = C549NLI674.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI674.c549Cert C549NLI674.ctxC
      C549NLI674.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI674.c549Cert C549NLI674.ctxC
      C549NLI674.sStepC C549NLI674.preC C549NLI674.hstepC
      C549NLI674.c549Check
      (hpre610_of_preC C549NLI674.piLit C549NLI674.preC fun _ => rfl)
      C549NLI674.piSJet rfl (fun _ _ => rfl) ⟨(59354040768549 : Int), 999999999999⟩ ⟨(1187080815371 : Int), 19999999999⟩ ⟨(48386160637031 : Int), 999999999999⟩ ⟨(34294984217509 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI674.leaf_pos x hmem

/-- Leaf `675` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI675.ctxC.D := hx
  have hsrc : (pnodes ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩).map PNode6.src = C549NLI675.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI675.c549Cert C549NLI675.ctxC
      C549NLI675.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI675.c549Cert C549NLI675.ctxC
      C549NLI675.sStepC C549NLI675.preC C549NLI675.hstepC
      C549NLI675.c549Check
      (hpre610_of_preC C549NLI675.piLit C549NLI675.preC fun _ => rfl)
      C549NLI675.piSJet rfl (fun _ _ => rfl) ⟨(12397065238011 : Int), 199999999999⟩ ⟨(7748165773757 : Int), 124999999999⟩ ⟨(25509564870287 : Int), 499999999999⟩ ⟨(35642003753611 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI675.leaf_pos x hmem

/-- Leaf `676` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI676.ctxC.D := hx
  have hsrc : (pnodes ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩).map PNode6.src = C549NLI676.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI676.c549Cert C549NLI676.ctxC
      C549NLI676.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI676.c549Cert C549NLI676.ctxC
      C549NLI676.sStepC C549NLI676.preC C549NLI676.hstepC
      C549NLI676.c549Check
      (hpre610_of_preC C549NLI676.piLit C549NLI676.preC fun _ => rfl)
      C549NLI676.piSJet rfl (fun _ _ => rfl) ⟨(57606353399997 : Int), 999999999999⟩ ⟨(28803176699999 : Int), 499999999999⟩ ⟨(9739160352101 : Int), 199999999999⟩ ⟨(32656173975959 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI676.leaf_pos x hmem

/-- Leaf `677` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI677.ctxC.D := hx
  have hsrc : (pnodes ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩).map PNode6.src = C549NLI677.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI677.c549Cert C549NLI677.ctxC
      C549NLI677.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI677.c549Cert C549NLI677.ctxC
      C549NLI677.sStepC C549NLI677.preC C549NLI677.hstepC
      C549NLI677.c549Check
      (hpre610_of_preC C549NLI677.piLit C549NLI677.preC fun _ => rfl)
      C549NLI677.piSJet rfl (fun _ _ => rfl) ⟨(61260076808957 : Int), 999999999999⟩ ⟨(30630038404479 : Int), 499999999999⟩ ⟨(52442621770783 : Int), 999999999999⟩ ⟨(1379183155797 : Int), 19999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI677.leaf_pos x hmem

/-- Leaf `678` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI678.ctxC.D := hx
  have hsrc : (pnodes ⟨(12478174146473 : Int), 199999999999⟩ ⟨(31195435366183 : Int), 499999999999⟩ ⟨(51195409776969 : Int), 999999999999⟩ ⟨(14372573213247 : Int), 199999999999⟩).map PNode6.src = C549NLI678.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI678.c549Cert C549NLI678.ctxC
      C549NLI678.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI678.c549Cert C549NLI678.ctxC
      C549NLI678.sStepC C549NLI678.preC C549NLI678.hstepC
      C549NLI678.c549Check
      (hpre610_of_preC C549NLI678.piLit C549NLI678.preC fun _ => rfl)
      C549NLI678.piSJet rfl (fun _ _ => rfl) ⟨(12478174146473 : Int), 199999999999⟩ ⟨(31195435366183 : Int), 499999999999⟩ ⟨(51195409776969 : Int), 999999999999⟩ ⟨(14372573213247 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI678.leaf_pos x hmem

/-- Leaf `679` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI679.ctxC.D := hx
  have hsrc : (pnodes ⟨(3171987335049 : Int), 49999999999⟩ ⟨(63439746700981 : Int), 999999999999⟩ ⟨(12470252562643 : Int), 249999999999⟩ ⟨(37286350516481 : Int), 499999999999⟩).map PNode6.src = C549NLI679.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI679.c549Cert C549NLI679.ctxC
      C549NLI679.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI679.c549Cert C549NLI679.ctxC
      C549NLI679.sStepC C549NLI679.preC C549NLI679.hstepC
      C549NLI679.c549Check
      (hpre610_of_preC C549NLI679.piLit C549NLI679.preC fun _ => rfl)
      C549NLI679.piSJet rfl (fun _ _ => rfl) ⟨(3171987335049 : Int), 49999999999⟩ ⟨(63439746700981 : Int), 999999999999⟩ ⟨(12470252562643 : Int), 249999999999⟩ ⟨(37286350516481 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI679.leaf_pos x hmem

/-- Leaf `680` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI680.ctxC.D := hx
  have hsrc : (pnodes ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩).map PNode6.src = C549NLI680.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI680.c549Cert C549NLI680.ctxC
      C549NLI680.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI680.c549Cert C549NLI680.ctxC
      C549NLI680.sStepC C549NLI680.preC C549NLI680.hstepC
      C549NLI680.c549Check
      (hpre610_of_preC C549NLI680.piLit C549NLI680.preC fun _ => rfl)
      C549NLI680.piSJet rfl (fun _ _ => rfl) ⟨(15599863250781 : Int), 249999999999⟩ ⟨(19967824961 : Int), 319999999⟩ ⟨(1024079776447 : Int), 19999999999⟩ ⟨(1122994631813 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI680.leaf_pos x hmem

/-- Leaf `681` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI681.ctxC.D := hx
  have hsrc : (pnodes ⟨(326759279541 : Int), 4999999999⟩ ⟨(65351855908201 : Int), 999999999999⟩ ⟨(54164471441887 : Int), 999999999999⟩ ⟨(37443090733517 : Int), 499999999999⟩).map PNode6.src = C549NLI681.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI681.c549Cert C549NLI681.ctxC
      C549NLI681.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI681.c549Cert C549NLI681.ctxC
      C549NLI681.sStepC C549NLI681.preC C549NLI681.hstepC
      C549NLI681.c549Check
      (hpre610_of_preC C549NLI681.piLit C549NLI681.preC fun _ => rfl)
      C549NLI681.piSJet rfl (fun _ _ => rfl) ⟨(326759279541 : Int), 4999999999⟩ ⟨(65351855908201 : Int), 999999999999⟩ ⟨(54164471441887 : Int), 999999999999⟩ ⟨(37443090733517 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI681.leaf_pos x hmem

/-- Leaf `682` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI682.ctxC.D := hx
  have hsrc : (pnodes ⟨(64277998954237 : Int), 999999999999⟩ ⟨(32138999477119 : Int), 499999999999⟩ ⟨(12677801115469 : Int), 249999999999⟩ ⟨(75443329997739 : Int), 999999999999⟩).map PNode6.src = C549NLI682.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI682.c549Cert C549NLI682.ctxC
      C549NLI682.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI682.c549Cert C549NLI682.ctxC
      C549NLI682.sStepC C549NLI682.preC C549NLI682.hstepC
      C549NLI682.c549Check
      (hpre610_of_preC C549NLI682.piLit C549NLI682.preC fun _ => rfl)
      C549NLI682.piSJet rfl (fun _ _ => rfl) ⟨(64277998954237 : Int), 999999999999⟩ ⟨(32138999477119 : Int), 499999999999⟩ ⟨(12677801115469 : Int), 249999999999⟩ ⟨(75443329997739 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI682.leaf_pos x hmem

/-- Leaf `683` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI683.ctxC.D := hx
  have hsrc : (pnodes ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩).map PNode6.src = C549NLI683.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI683.c549Cert C549NLI683.ctxC
      C549NLI683.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI683.c549Cert C549NLI683.ctxC
      C549NLI683.sStepC C549NLI683.preC C549NLI683.hstepC
      C549NLI683.c549Check
      (hpre610_of_preC C549NLI683.piLit C549NLI683.preC fun _ => rfl)
      C549NLI683.piSJet rfl (fun _ _ => rfl) ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI683.leaf_pos x hmem

/-- Leaf `684` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI684.ctxC.D := hx
  have hsrc : (pnodes ⟨(66159788463589 : Int), 999999999999⟩ ⟨(6615978846359 : Int), 99999999999⟩ ⟨(54894143402981 : Int), 999999999999⟩ ⟨(37884258733499 : Int), 499999999999⟩).map PNode6.src = C549NLI684.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI684.c549Cert C549NLI684.ctxC
      C549NLI684.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI684.c549Cert C549NLI684.ctxC
      C549NLI684.sStepC C549NLI684.preC C549NLI684.hstepC
      C549NLI684.c549Check
      (hpre610_of_preC C549NLI684.piLit C549NLI684.preC fun _ => rfl)
      C549NLI684.piSJet rfl (fun _ _ => rfl) ⟨(66159788463589 : Int), 999999999999⟩ ⟨(6615978846359 : Int), 99999999999⟩ ⟨(54894143402981 : Int), 999999999999⟩ ⟨(37884258733499 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI684.leaf_pos x hmem

/-- Leaf `685` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI685.ctxC.D := hx
  have hsrc : (pnodes ⟨(66830335884351 : Int), 999999999999⟩ ⟨(1044223998193 : Int), 15624999999⟩ ⟨(10647959757007 : Int), 199999999999⟩ ⟨(78090405391183 : Int), 999999999999⟩).map PNode6.src = C549NLI685.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI685.c549Cert C549NLI685.ctxC
      C549NLI685.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI685.c549Cert C549NLI685.ctxC
      C549NLI685.sStepC C549NLI685.preC C549NLI685.hstepC
      C549NLI685.c549Check
      (hpre610_of_preC C549NLI685.piLit C549NLI685.preC fun _ => rfl)
      C549NLI685.piSJet rfl (fun _ _ => rfl) ⟨(66830335884351 : Int), 999999999999⟩ ⟨(1044223998193 : Int), 15624999999⟩ ⟨(10647959757007 : Int), 199999999999⟩ ⟨(78090405391183 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI685.leaf_pos x hmem

/-- Leaf `686` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI686.ctxC.D := hx
  have hsrc : (pnodes ⟨(67614955595813 : Int), 999999999999⟩ ⟨(33807477797907 : Int), 499999999999⟩ ⟨(838725993797 : Int), 15624999999⟩ ⟨(9891747654033 : Int), 124999999999⟩).map PNode6.src = C549NLI686.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI686.c549Cert C549NLI686.ctxC
      C549NLI686.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI686.c549Cert C549NLI686.ctxC
      C549NLI686.sStepC C549NLI686.preC C549NLI686.hstepC
      C549NLI686.c549Check
      (hpre610_of_preC C549NLI686.piLit C549NLI686.preC fun _ => rfl)
      C549NLI686.piSJet rfl (fun _ _ => rfl) ⟨(67614955595813 : Int), 999999999999⟩ ⟨(33807477797907 : Int), 499999999999⟩ ⟨(838725993797 : Int), 15624999999⟩ ⟨(9891747654033 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI686.leaf_pos x hmem

/-- Leaf `687` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI687.ctxC.D := hx
  have hsrc : (pnodes ⟨(8360841609359 : Int), 124999999999⟩ ⟨(66886732874873 : Int), 999999999999⟩ ⟨(10659833653877 : Int), 199999999999⟩ ⟨(39073228466371 : Int), 499999999999⟩).map PNode6.src = C549NLI687.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI687.c549Cert C549NLI687.ctxC
      C549NLI687.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI687.c549Cert C549NLI687.ctxC
      C549NLI687.sStepC C549NLI687.preC C549NLI687.hstepC
      C549NLI687.c549Check
      (hpre610_of_preC C549NLI687.piLit C549NLI687.preC fun _ => rfl)
      C549NLI687.piSJet rfl (fun _ _ => rfl) ⟨(8360841609359 : Int), 124999999999⟩ ⟨(66886732874873 : Int), 999999999999⟩ ⟨(10659833653877 : Int), 199999999999⟩ ⟨(39073228466371 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI687.leaf_pos x hmem

/-- Leaf `688` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI688.ctxC.D := hx
  have hsrc : (pnodes ⟨(66129843489523 : Int), 999999999999⟩ ⟨(16532460872381 : Int), 249999999999⟩ ⟨(27430111184097 : Int), 499999999999⟩ ⟨(37870398735721 : Int), 499999999999⟩).map PNode6.src = C549NLI688.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI688.c549Cert C549NLI688.ctxC
      C549NLI688.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI688.c549Cert C549NLI688.ctxC
      C549NLI688.sStepC C549NLI688.preC C549NLI688.hstepC
      C549NLI688.c549Check
      (hpre610_of_preC C549NLI688.piLit C549NLI688.preC fun _ => rfl)
      C549NLI688.piSJet rfl (fun _ _ => rfl) ⟨(66129843489523 : Int), 999999999999⟩ ⟨(16532460872381 : Int), 249999999999⟩ ⟨(27430111184097 : Int), 499999999999⟩ ⟨(37870398735721 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI688.leaf_pos x hmem

/-- Leaf `689` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI689.ctxC.D := hx
  have hsrc : (pnodes ⟨(69000822386159 : Int), 999999999999⟩ ⟨(862510279827 : Int), 12499999999⟩ ⟨(57722548385621 : Int), 999999999999⟩ ⟨(78678678101519 : Int), 999999999999⟩).map PNode6.src = C549NLI689.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI689.c549Cert C549NLI689.ctxC
      C549NLI689.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI689.c549Cert C549NLI689.ctxC
      C549NLI689.sStepC C549NLI689.preC C549NLI689.hstepC
      C549NLI689.c549Check
      (hpre610_of_preC C549NLI689.piLit C549NLI689.preC fun _ => rfl)
      C549NLI689.piSJet rfl (fun _ _ => rfl) ⟨(69000822386159 : Int), 999999999999⟩ ⟨(862510279827 : Int), 12499999999⟩ ⟨(57722548385621 : Int), 999999999999⟩ ⟨(78678678101519 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI689.leaf_pos x hmem

/-- Leaf `690` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI690.ctxC.D := hx
  have hsrc : (pnodes ⟨(3476864387937 : Int), 49999999999⟩ ⟨(69537287758741 : Int), 999999999999⟩ ⟨(55899866402259 : Int), 999999999999⟩ ⟨(16181561993693 : Int), 199999999999⟩).map PNode6.src = C549NLI690.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI690.c549Cert C549NLI690.ctxC
      C549NLI690.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI690.c549Cert C549NLI690.ctxC
      C549NLI690.sStepC C549NLI690.preC C549NLI690.hstepC
      C549NLI690.c549Check
      (hpre610_of_preC C549NLI690.piLit C549NLI690.preC fun _ => rfl)
      C549NLI690.piSJet rfl (fun _ _ => rfl) ⟨(3476864387937 : Int), 49999999999⟩ ⟨(69537287758741 : Int), 999999999999⟩ ⟨(55899866402259 : Int), 999999999999⟩ ⟨(16181561993693 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI690.leaf_pos x hmem

/-- Leaf `691` (= `leafB 119`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf119 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 119).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI691.ctxC.D := hx
  have hsrc : (pnodes ⟨(8817429776407 : Int), 124999999999⟩ ⟨(70539438211257 : Int), 999999999999⟩ ⟨(28285535685677 : Int), 499999999999⟩ ⟨(41083264750433 : Int), 499999999999⟩).map PNode6.src = C549NLI691.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI691.c549Cert C549NLI691.ctxC
      C549NLI691.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI691.c549Cert C549NLI691.ctxC
      C549NLI691.sStepC C549NLI691.preC C549NLI691.hstepC
      C549NLI691.c549Check
      (hpre610_of_preC C549NLI691.piLit C549NLI691.preC fun _ => rfl)
      C549NLI691.piSJet rfl (fun _ _ => rfl) ⟨(8817429776407 : Int), 124999999999⟩ ⟨(70539438211257 : Int), 999999999999⟩ ⟨(28285535685677 : Int), 499999999999⟩ ⟨(41083264750433 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI691.leaf_pos x hmem

/-- Leaf `692` (= `leafB 120`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf120 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 120).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI692.ctxC.D := hx
  have hsrc : (pnodes ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩).map PNode6.src = C549NLI692.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI692.c549Cert C549NLI692.ctxC
      C549NLI692.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI692.c549Cert C549NLI692.ctxC
      C549NLI692.sStepC C549NLI692.preC C549NLI692.hstepC
      C549NLI692.c549Check
      (hpre610_of_preC C549NLI692.piLit C549NLI692.preC fun _ => rfl)
      C549NLI692.piSJet rfl (fun _ _ => rfl) ⟨(12657023280253 : Int), 199999999999⟩ ⟨(31642558200633 : Int), 499999999999⟩ ⟨(26009663169397 : Int), 499999999999⟩ ⟨(36414288415063 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI692.leaf_pos x hmem

/-- Leaf `693` (= `leafB 121`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf121 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 121).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI693.ctxC.D := hx
  have hsrc : (pnodes ⟨(66129843489523 : Int), 999999999999⟩ ⟨(16532460872381 : Int), 249999999999⟩ ⟨(27430111184097 : Int), 499999999999⟩ ⟨(37870398735721 : Int), 499999999999⟩).map PNode6.src = C549NLI693.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI693.c549Cert C549NLI693.ctxC
      C549NLI693.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI693.c549Cert C549NLI693.ctxC
      C549NLI693.sStepC C549NLI693.preC C549NLI693.hstepC
      C549NLI693.c549Check
      (hpre610_of_preC C549NLI693.piLit C549NLI693.preC fun _ => rfl)
      C549NLI693.piSJet rfl (fun _ _ => rfl) ⟨(66129843489523 : Int), 999999999999⟩ ⟨(16532460872381 : Int), 249999999999⟩ ⟨(27430111184097 : Int), 499999999999⟩ ⟨(37870398735721 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI693.leaf_pos x hmem

/-- Leaf `694` (= `leafB 122`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf122 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 122).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI694.ctxC.D := hx
  have hsrc : (pnodes ⟨(61699961377647 : Int), 999999999999⟩ ⟨(3856247586103 : Int), 62499999999⟩ ⟨(26095716732161 : Int), 499999999999⟩ ⟨(4370455112951 : Int), 62499999999⟩).map PNode6.src = C549NLI694.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI694.c549Cert C549NLI694.ctxC
      C549NLI694.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI694.c549Cert C549NLI694.ctxC
      C549NLI694.sStepC C549NLI694.preC C549NLI694.hstepC
      C549NLI694.c549Check
      (hpre610_of_preC C549NLI694.piLit C549NLI694.preC fun _ => rfl)
      C549NLI694.piSJet rfl (fun _ _ => rfl) ⟨(61699961377647 : Int), 999999999999⟩ ⟨(3856247586103 : Int), 62499999999⟩ ⟨(26095716732161 : Int), 499999999999⟩ ⟨(4370455112951 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI694.leaf_pos x hmem

/-- Leaf `695` (= `leafB 123`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf123 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 123).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI695.ctxC.D := hx
  have hsrc : (pnodes ⟨(130077964647 : Int), 1999999999⟩ ⟨(65038982323501 : Int), 999999999999⟩ ⟨(5565818406669 : Int), 99999999999⟩ ⟨(73227761059257 : Int), 999999999999⟩).map PNode6.src = C549NLI695.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI695.c549Cert C549NLI695.ctxC
      C549NLI695.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI695.c549Cert C549NLI695.ctxC
      C549NLI695.sStepC C549NLI695.preC C549NLI695.hstepC
      C549NLI695.c549Check
      (hpre610_of_preC C549NLI695.piLit C549NLI695.preC fun _ => rfl)
      C549NLI695.piSJet rfl (fun _ _ => rfl) ⟨(130077964647 : Int), 1999999999⟩ ⟨(65038982323501 : Int), 999999999999⟩ ⟨(5565818406669 : Int), 99999999999⟩ ⟨(73227761059257 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI695.leaf_pos x hmem

/-- Leaf `696` (= `leafB 124`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf124 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 124).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI696.ctxC.D := hx
  have hsrc : (pnodes ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩).map PNode6.src = C549NLI696.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI696.c549Cert C549NLI696.ctxC
      C549NLI696.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI696.c549Cert C549NLI696.ctxC
      C549NLI696.sStepC C549NLI696.preC C549NLI696.hstepC
      C549NLI696.c549Check
      (hpre610_of_preC C549NLI696.piLit C549NLI696.preC fun _ => rfl)
      C549NLI696.piSJet rfl (fun _ _ => rfl) ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI696.leaf_pos x hmem

/-- Leaf `697` (= `leafB 125`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf125 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 125).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI697.ctxC.D := hx
  have hsrc : (pnodes ⟨(67614955595813 : Int), 999999999999⟩ ⟨(33807477797907 : Int), 499999999999⟩ ⟨(838725993797 : Int), 15624999999⟩ ⟨(9891747654033 : Int), 124999999999⟩).map PNode6.src = C549NLI697.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI697.c549Cert C549NLI697.ctxC
      C549NLI697.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI697.c549Cert C549NLI697.ctxC
      C549NLI697.sStepC C549NLI697.preC C549NLI697.hstepC
      C549NLI697.c549Check
      (hpre610_of_preC C549NLI697.piLit C549NLI697.preC fun _ => rfl)
      C549NLI697.piSJet rfl (fun _ _ => rfl) ⟨(67614955595813 : Int), 999999999999⟩ ⟨(33807477797907 : Int), 499999999999⟩ ⟨(838725993797 : Int), 15624999999⟩ ⟨(9891747654033 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI697.leaf_pos x hmem

/-- Leaf `698` (= `leafB 126`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf126 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 126).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI698.ctxC.D := hx
  have hsrc : (pnodes ⟨(8521626966547 : Int), 124999999999⟩ ⟨(68173015732377 : Int), 999999999999⟩ ⟨(53835457216169 : Int), 999999999999⟩ ⟨(19995098922017 : Int), 249999999999⟩).map PNode6.src = C549NLI698.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI698.c549Cert C549NLI698.ctxC
      C549NLI698.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI698.c549Cert C549NLI698.ctxC
      C549NLI698.sStepC C549NLI698.preC C549NLI698.hstepC
      C549NLI698.c549Check
      (hpre610_of_preC C549NLI698.piLit C549NLI698.preC fun _ => rfl)
      C549NLI698.piSJet rfl (fun _ _ => rfl) ⟨(8521626966547 : Int), 124999999999⟩ ⟨(68173015732377 : Int), 999999999999⟩ ⟨(53835457216169 : Int), 999999999999⟩ ⟨(19995098922017 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI698.leaf_pos x hmem

/-- Leaf `699` (= `leafB 127`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf127 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 127).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI699.ctxC.D := hx
  have hsrc : (pnodes ⟨(66159788463589 : Int), 999999999999⟩ ⟨(6615978846359 : Int), 99999999999⟩ ⟨(54894143402981 : Int), 999999999999⟩ ⟨(37884258733499 : Int), 499999999999⟩).map PNode6.src = C549NLI699.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI699.c549Cert C549NLI699.ctxC
      C549NLI699.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI699.c549Cert C549NLI699.ctxC
      C549NLI699.sStepC C549NLI699.preC C549NLI699.hstepC
      C549NLI699.c549Check
      (hpre610_of_preC C549NLI699.piLit C549NLI699.preC fun _ => rfl)
      C549NLI699.piSJet rfl (fun _ _ => rfl) ⟨(66159788463589 : Int), 999999999999⟩ ⟨(6615978846359 : Int), 99999999999⟩ ⟨(54894143402981 : Int), 999999999999⟩ ⟨(37884258733499 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI699.leaf_pos x hmem

/-- Leaf `700` (= `leafB 128`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf128 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 128).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI700.ctxC.D := hx
  have hsrc : (pnodes ⟨(69000822386159 : Int), 999999999999⟩ ⟨(862510279827 : Int), 12499999999⟩ ⟨(57722548385621 : Int), 999999999999⟩ ⟨(78678678101519 : Int), 999999999999⟩).map PNode6.src = C549NLI700.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI700.c549Cert C549NLI700.ctxC
      C549NLI700.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI700.c549Cert C549NLI700.ctxC
      C549NLI700.sStepC C549NLI700.preC C549NLI700.hstepC
      C549NLI700.c549Check
      (hpre610_of_preC C549NLI700.piLit C549NLI700.preC fun _ => rfl)
      C549NLI700.piSJet rfl (fun _ _ => rfl) ⟨(69000822386159 : Int), 999999999999⟩ ⟨(862510279827 : Int), 12499999999⟩ ⟨(57722548385621 : Int), 999999999999⟩ ⟨(78678678101519 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI700.leaf_pos x hmem

/-- Leaf `701` (= `leafB 129`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf129 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 129).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI701.ctxC.D := hx
  have hsrc : (pnodes ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩).map PNode6.src = C549NLI701.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI701.c549Cert C549NLI701.ctxC
      C549NLI701.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI701.c549Cert C549NLI701.ctxC
      C549NLI701.sStepC C549NLI701.preC C549NLI701.hstepC
      C549NLI701.c549Check
      (hpre610_of_preC C549NLI701.piLit C549NLI701.preC fun _ => rfl)
      C549NLI701.piSJet rfl (fun _ _ => rfl) ⟨(33266114619533 : Int), 499999999999⟩ ⟨(66532229239067 : Int), 999999999999⟩ ⟨(27510172123227 : Int), 499999999999⟩ ⟨(38163584652261 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI701.leaf_pos x hmem

/-- Leaf `702` (= `leafB 130`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf130 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 130).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI702.ctxC.D := hx
  have hsrc : (pnodes ⟨(8710021581169 : Int), 124999999999⟩ ⟨(69680172649353 : Int), 999999999999⟩ ⟨(29093646378129 : Int), 499999999999⟩ ⟨(79529188871663 : Int), 999999999999⟩).map PNode6.src = C549NLI702.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI702.c549Cert C549NLI702.ctxC
      C549NLI702.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI702.c549Cert C549NLI702.ctxC
      C549NLI702.sStepC C549NLI702.preC C549NLI702.hstepC
      C549NLI702.c549Check
      (hpre610_of_preC C549NLI702.piLit C549NLI702.preC fun _ => rfl)
      C549NLI702.piSJet rfl (fun _ _ => rfl) ⟨(8710021581169 : Int), 124999999999⟩ ⟨(69680172649353 : Int), 999999999999⟩ ⟨(29093646378129 : Int), 499999999999⟩ ⟨(79529188871663 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI702.leaf_pos x hmem

/-- Leaf `703` (= `leafB 131`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf131 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 131).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI703.ctxC.D := hx
  have hsrc : (pnodes ⟨(8817429776407 : Int), 124999999999⟩ ⟨(70539438211257 : Int), 999999999999⟩ ⟨(28285535685677 : Int), 499999999999⟩ ⟨(41083264750433 : Int), 499999999999⟩).map PNode6.src = C549NLI703.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI703.c549Cert C549NLI703.ctxC
      C549NLI703.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI703.c549Cert C549NLI703.ctxC
      C549NLI703.sStepC C549NLI703.preC C549NLI703.hstepC
      C549NLI703.c549Check
      (hpre610_of_preC C549NLI703.piLit C549NLI703.preC fun _ => rfl)
      C549NLI703.piSJet rfl (fun _ _ => rfl) ⟨(8817429776407 : Int), 124999999999⟩ ⟨(70539438211257 : Int), 999999999999⟩ ⟨(28285535685677 : Int), 499999999999⟩ ⟨(41083264750433 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI703.leaf_pos x hmem

/-- Leaf `704` (= `leafB 132`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf132 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 132).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI704.ctxC.D := hx
  have hsrc : (pnodes ⟨(35673663727917 : Int), 499999999999⟩ ⟨(14269465491167 : Int), 199999999999⟩ ⟨(14251047919497 : Int), 249999999999⟩ ⟨(83255056310829 : Int), 999999999999⟩).map PNode6.src = C549NLI704.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI704.c549Cert C549NLI704.ctxC
      C549NLI704.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI704.c549Cert C549NLI704.ctxC
      C549NLI704.sStepC C549NLI704.preC C549NLI704.hstepC
      C549NLI704.c549Check
      (hpre610_of_preC C549NLI704.piLit C549NLI704.preC fun _ => rfl)
      C549NLI704.piSJet rfl (fun _ _ => rfl) ⟨(35673663727917 : Int), 499999999999⟩ ⟨(14269465491167 : Int), 199999999999⟩ ⟨(14251047919497 : Int), 249999999999⟩ ⟨(83255056310829 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI704.leaf_pos x hmem

/-- Leaf `705` (= `leafB 133`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf133 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 133).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI705.ctxC.D := hx
  have hsrc : (pnodes ⟨(15410235540313 : Int), 249999999999⟩ ⟨(61640942161253 : Int), 999999999999⟩ ⟨(49125581649777 : Int), 999999999999⟩ ⟨(2250409843017 : Int), 31249999999⟩).map PNode6.src = C549NLI705.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI705.c549Cert C549NLI705.ctxC
      C549NLI705.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI705.c549Cert C549NLI705.ctxC
      C549NLI705.sStepC C549NLI705.preC C549NLI705.hstepC
      C549NLI705.c549Check
      (hpre610_of_preC C549NLI705.piLit C549NLI705.preC fun _ => rfl)
      C549NLI705.piSJet rfl (fun _ _ => rfl) ⟨(15410235540313 : Int), 249999999999⟩ ⟨(61640942161253 : Int), 999999999999⟩ ⟨(49125581649777 : Int), 999999999999⟩ ⟨(2250409843017 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI705.leaf_pos x hmem

/-- Leaf `706` (= `leafB 134`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf134 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 134).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI706.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI706.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI706.c549Cert C549NLI706.ctxC
      C549NLI706.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI706.c549Cert C549NLI706.ctxC
      C549NLI706.sStepC C549NLI706.preC C549NLI706.hstepC
      C549NLI706.c549Check
      (hpre610_of_preC C549NLI706.piLit C549NLI706.preC fun _ => rfl)
      C549NLI706.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI706.leaf_pos x hmem

/-- Leaf `707` (= `leafB 135`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf135 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 135).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI707.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI707.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI707.c549Cert C549NLI707.ctxC
      C549NLI707.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI707.c549Cert C549NLI707.ctxC
      C549NLI707.sStepC C549NLI707.preC C549NLI707.hstepC
      C549NLI707.c549Check
      (hpre610_of_preC C549NLI707.piLit C549NLI707.preC fun _ => rfl)
      C549NLI707.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI707.leaf_pos x hmem

/-- Leaf `708` (= `leafB 136`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf136 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 136).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI708.ctxC.D := hx
  have hsrc : (pnodes ⟨(4012788643843 : Int), 62499999999⟩ ⟨(64204618301489 : Int), 999999999999⟩ ⟨(1614870405259 : Int), 31249999999⟩ ⟨(74659709632971 : Int), 999999999999⟩).map PNode6.src = C549NLI708.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI708.c549Cert C549NLI708.ctxC
      C549NLI708.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI708.c549Cert C549NLI708.ctxC
      C549NLI708.sStepC C549NLI708.preC C549NLI708.hstepC
      C549NLI708.c549Check
      (hpre610_of_preC C549NLI708.piLit C549NLI708.preC fun _ => rfl)
      C549NLI708.piSJet rfl (fun _ _ => rfl) ⟨(4012788643843 : Int), 62499999999⟩ ⟨(64204618301489 : Int), 999999999999⟩ ⟨(1614870405259 : Int), 31249999999⟩ ⟨(74659709632971 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI708.leaf_pos x hmem

/-- Leaf `709` (= `leafB 137`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf137 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 137).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI709.ctxC.D := hx
  have hsrc : (pnodes ⟨(32546127045269 : Int), 499999999999⟩ ⟨(65092254090539 : Int), 999999999999⟩ ⟨(52240144777017 : Int), 999999999999⟩ ⟨(37897791356657 : Int), 499999999999⟩).map PNode6.src = C549NLI709.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI709.c549Cert C549NLI709.ctxC
      C549NLI709.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI709.c549Cert C549NLI709.ctxC
      C549NLI709.sStepC C549NLI709.preC C549NLI709.hstepC
      C549NLI709.c549Check
      (hpre610_of_preC C549NLI709.piLit C549NLI709.preC fun _ => rfl)
      C549NLI709.piSJet rfl (fun _ _ => rfl) ⟨(32546127045269 : Int), 499999999999⟩ ⟨(65092254090539 : Int), 999999999999⟩ ⟨(52240144777017 : Int), 999999999999⟩ ⟨(37897791356657 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI709.leaf_pos x hmem

/-- Leaf `710` (= `leafB 138`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf138 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 138).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI710.ctxC.D := hx
  have hsrc : (pnodes ⟨(3992353199113 : Int), 62499999999⟩ ⟨(63877651185809 : Int), 999999999999⟩ ⟨(25647101571147 : Int), 499999999999⟩ ⟨(37180685059681 : Int), 499999999999⟩).map PNode6.src = C549NLI710.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI710.c549Cert C549NLI710.ctxC
      C549NLI710.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI710.c549Cert C549NLI710.ctxC
      C549NLI710.sStepC C549NLI710.preC C549NLI710.hstepC
      C549NLI710.c549Check
      (hpre610_of_preC C549NLI710.piLit C549NLI710.preC fun _ => rfl)
      C549NLI710.piSJet rfl (fun _ _ => rfl) ⟨(3992353199113 : Int), 62499999999⟩ ⟨(63877651185809 : Int), 999999999999⟩ ⟨(25647101571147 : Int), 499999999999⟩ ⟨(37180685059681 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI710.leaf_pos x hmem

/-- Leaf `711` (= `leafB 139`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf139 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 139).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI711.ctxC.D := hx
  have hsrc : (pnodes ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩).map PNode6.src = C549NLI711.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI711.c549Cert C549NLI711.ctxC
      C549NLI711.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI711.c549Cert C549NLI711.ctxC
      C549NLI711.sStepC C549NLI711.preC C549NLI711.hstepC
      C549NLI711.c549Check
      (hpre610_of_preC C549NLI711.piLit C549NLI711.preC fun _ => rfl)
      C549NLI711.piSJet rfl (fun _ _ => rfl) ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI711.leaf_pos x hmem

/-- Leaf `712` (= `leafB 140`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf140 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 140).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI712.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI712.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI712.c549Cert C549NLI712.ctxC
      C549NLI712.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI712.c549Cert C549NLI712.ctxC
      C549NLI712.sStepC C549NLI712.preC C549NLI712.hstepC
      C549NLI712.c549Check
      (hpre610_of_preC C549NLI712.piLit C549NLI712.preC fun _ => rfl)
      C549NLI712.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI712.leaf_pos x hmem

/-- Leaf `713` (= `leafB 141`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf141 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 141).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI713.ctxC.D := hx
  have hsrc : (pnodes ⟨(16639911956987 : Int), 249999999999⟩ ⟨(66559647827949 : Int), 999999999999⟩ ⟨(53942441067649 : Int), 999999999999⟩ ⟨(77140044656613 : Int), 999999999999⟩).map PNode6.src = C549NLI713.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI713.c549Cert C549NLI713.ctxC
      C549NLI713.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI713.c549Cert C549NLI713.ctxC
      C549NLI713.sStepC C549NLI713.preC C549NLI713.hstepC
      C549NLI713.c549Check
      (hpre610_of_preC C549NLI713.piLit C549NLI713.preC fun _ => rfl)
      C549NLI713.piSJet rfl (fun _ _ => rfl) ⟨(16639911956987 : Int), 249999999999⟩ ⟨(66559647827949 : Int), 999999999999⟩ ⟨(53942441067649 : Int), 999999999999⟩ ⟨(77140044656613 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI713.leaf_pos x hmem

/-- Leaf `714` (= `leafB 142`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf142 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 142).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI714.ctxC.D := hx
  have hsrc : (pnodes ⟨(33860369912563 : Int), 499999999999⟩ ⟨(67720739825127 : Int), 999999999999⟩ ⟨(10967644961591 : Int), 199999999999⟩ ⟨(39258649699261 : Int), 499999999999⟩).map PNode6.src = C549NLI714.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI714.c549Cert C549NLI714.ctxC
      C549NLI714.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI714.c549Cert C549NLI714.ctxC
      C549NLI714.sStepC C549NLI714.preC C549NLI714.hstepC
      C549NLI714.c549Check
      (hpre610_of_preC C549NLI714.piLit C549NLI714.preC fun _ => rfl)
      C549NLI714.piSJet rfl (fun _ _ => rfl) ⟨(33860369912563 : Int), 499999999999⟩ ⟨(67720739825127 : Int), 999999999999⟩ ⟨(10967644961591 : Int), 199999999999⟩ ⟨(39258649699261 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI714.leaf_pos x hmem

/-- Leaf `715` (= `leafB 143`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf143 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 143).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI715.ctxC.D := hx
  have hsrc : (pnodes ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩).map PNode6.src = C549NLI715.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI715.c549Cert C549NLI715.ctxC
      C549NLI715.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI715.c549Cert C549NLI715.ctxC
      C549NLI715.sStepC C549NLI715.preC C549NLI715.hstepC
      C549NLI715.c549Check
      (hpre610_of_preC C549NLI715.piLit C549NLI715.preC fun _ => rfl)
      C549NLI715.piSJet rfl (fun _ _ => rfl) ⟨(15372055167053 : Int), 249999999999⟩ ⟨(61488220668213 : Int), 999999999999⟩ ⟨(25246262281459 : Int), 499999999999⟩ ⟨(35398119742257 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI715.leaf_pos x hmem

/-- Leaf `716` (= `leafB 144`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf144 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 144).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI716.ctxC.D := hx
  have hsrc : (pnodes ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩).map PNode6.src = C549NLI716.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI716.c549Cert C549NLI716.ctxC
      C549NLI716.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI716.c549Cert C549NLI716.ctxC
      C549NLI716.sStepC C549NLI716.preC C549NLI716.hstepC
      C549NLI716.c549Check
      (hpre610_of_preC C549NLI716.piLit C549NLI716.preC fun _ => rfl)
      C549NLI716.piSJet rfl (fun _ _ => rfl) ⟨(31574414822559 : Int), 499999999999⟩ ⟨(63148829645119 : Int), 999999999999⟩ ⟨(52076399915031 : Int), 999999999999⟩ ⟨(9068832221359 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI716.leaf_pos x hmem

/-- Leaf `717` (= `leafB 145`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf145 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 145).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI717.ctxC.D := hx
  have hsrc : (pnodes ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩).map PNode6.src = C549NLI717.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI717.c549Cert C549NLI717.ctxC
      C549NLI717.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI717.c549Cert C549NLI717.ctxC
      C549NLI717.sStepC C549NLI717.preC C549NLI717.hstepC
      C549NLI717.c549Check
      (hpre610_of_preC C549NLI717.piLit C549NLI717.preC fun _ => rfl)
      C549NLI717.piSJet rfl (fun _ _ => rfl) ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(12659648725629 : Int), 249999999999⟩ ⟨(71352970060491 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI717.leaf_pos x hmem

/-- Leaf `718` (= `leafB 146`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf146 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 146).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI718.ctxC.D := hx
  have hsrc : (pnodes ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩).map PNode6.src = C549NLI718.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI718.c549Cert C549NLI718.ctxC
      C549NLI718.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI718.c549Cert C549NLI718.ctxC
      C549NLI718.sStepC C549NLI718.preC C549NLI718.hstepC
      C549NLI718.c549Check
      (hpre610_of_preC C549NLI718.piLit C549NLI718.preC fun _ => rfl)
      C549NLI718.piSJet rfl (fun _ _ => rfl) ⟨(1276032404171 : Int), 19999999999⟩ ⟨(63801620208551 : Int), 999999999999⟩ ⟨(52539709495677 : Int), 999999999999⟩ ⟨(73354430054237 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI718.leaf_pos x hmem

/-- Leaf `719` (= `leafB 147`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf147 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 147).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI719.ctxC.D := hx
  have hsrc : (pnodes ⟨(32579567703121 : Int), 499999999999⟩ ⟨(65159135406243 : Int), 999999999999⟩ ⟨(52299967016711 : Int), 999999999999⟩ ⟨(75869225011391 : Int), 999999999999⟩).map PNode6.src = C549NLI719.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI719.c549Cert C549NLI719.ctxC
      C549NLI719.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI719.c549Cert C549NLI719.ctxC
      C549NLI719.sStepC C549NLI719.preC C549NLI719.hstepC
      C549NLI719.c549Check
      (hpre610_of_preC C549NLI719.piLit C549NLI719.preC fun _ => rfl)
      C549NLI719.piSJet rfl (fun _ _ => rfl) ⟨(32579567703121 : Int), 499999999999⟩ ⟨(65159135406243 : Int), 999999999999⟩ ⟨(52299967016711 : Int), 999999999999⟩ ⟨(75869225011391 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI719.leaf_pos x hmem

/-- Leaf `720` (= `leafB 148`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf148 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 148).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI720.ctxC.D := hx
  have hsrc : (pnodes ⟨(65862218752877 : Int), 999999999999⟩ ⟨(32931109376439 : Int), 499999999999⟩ ⟨(52639948592869 : Int), 999999999999⟩ ⟨(76842042725607 : Int), 999999999999⟩).map PNode6.src = C549NLI720.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI720.c549Cert C549NLI720.ctxC
      C549NLI720.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI720.c549Cert C549NLI720.ctxC
      C549NLI720.sStepC C549NLI720.preC C549NLI720.hstepC
      C549NLI720.c549Check
      (hpre610_of_preC C549NLI720.piLit C549NLI720.preC fun _ => rfl)
      C549NLI720.piSJet rfl (fun _ _ => rfl) ⟨(65862218752877 : Int), 999999999999⟩ ⟨(32931109376439 : Int), 499999999999⟩ ⟨(52639948592869 : Int), 999999999999⟩ ⟨(76842042725607 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI720.leaf_pos x hmem

/-- Leaf `721` (= `leafB 149`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf149 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 149).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI721.ctxC.D := hx
  have hsrc : (pnodes ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩).map PNode6.src = C549NLI721.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI721.c549Cert C549NLI721.ctxC
      C549NLI721.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI721.c549Cert C549NLI721.ctxC
      C549NLI721.sStepC C549NLI721.preC C549NLI721.hstepC
      C549NLI721.c549Check
      (hpre610_of_preC C549NLI721.piLit C549NLI721.preC fun _ => rfl)
      C549NLI721.piSJet rfl (fun _ _ => rfl) ⟨(64059069162737 : Int), 999999999999⟩ ⟨(32029534581369 : Int), 499999999999⟩ ⟨(10606360925489 : Int), 199999999999⟩ ⟨(7344900531627 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI721.leaf_pos x hmem

/-- Leaf `722` (= `leafB 150`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf150 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 150).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI722.ctxC.D := hx
  have hsrc : (pnodes ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩).map PNode6.src = C549NLI722.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI722.c549Cert C549NLI722.ctxC
      C549NLI722.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI722.c549Cert C549NLI722.ctxC
      C549NLI722.sStepC C549NLI722.preC C549NLI722.hstepC
      C549NLI722.c549Check
      (hpre610_of_preC C549NLI722.piLit C549NLI722.preC fun _ => rfl)
      C549NLI722.piSJet rfl (fun _ _ => rfl) ⟨(65628143299053 : Int), 999999999999⟩ ⟨(32814071649527 : Int), 499999999999⟩ ⟨(54492959626601 : Int), 999999999999⟩ ⟨(15026142202037 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI722.leaf_pos x hmem

/-- Leaf `723` (= `leafB 151`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf151 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 151).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI723.ctxC.D := hx
  have hsrc : (pnodes ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩).map PNode6.src = C549NLI723.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI723.c549Cert C549NLI723.ctxC
      C549NLI723.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI723.c549Cert C549NLI723.ctxC
      C549NLI723.sStepC C549NLI723.preC C549NLI723.hstepC
      C549NLI723.c549Check
      (hpre610_of_preC C549NLI723.piLit C549NLI723.preC fun _ => rfl)
      C549NLI723.piSJet rfl (fun _ _ => rfl) ⟨(12951301872979 : Int), 199999999999⟩ ⟨(2023640917653 : Int), 31249999999⟩ ⟨(26773747400147 : Int), 499999999999⟩ ⟨(37146590728033 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI723.leaf_pos x hmem

/-- Leaf `724` (= `leafB 152`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf152 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 152).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI724.ctxC.D := hx
  have hsrc : (pnodes ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩).map PNode6.src = C549NLI724.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI724.c549Cert C549NLI724.ctxC
      C549NLI724.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI724.c549Cert C549NLI724.ctxC
      C549NLI724.sStepC C549NLI724.preC C549NLI724.hstepC
      C549NLI724.c549Check
      (hpre610_of_preC C549NLI724.piLit C549NLI724.preC fun _ => rfl)
      C549NLI724.piSJet rfl (fun _ _ => rfl) ⟨(8325690128381 : Int), 124999999999⟩ ⟨(66605521027049 : Int), 999999999999⟩ ⟨(55310832049787 : Int), 999999999999⟩ ⟨(1906125441919 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI724.leaf_pos x hmem

/-- Leaf `725` (= `leafB 153`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf153 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 153).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI725.ctxC.D := hx
  have hsrc : (pnodes ⟨(67759319898029 : Int), 999999999999⟩ ⟨(6775931989803 : Int), 99999999999⟩ ⟨(2743282066217 : Int), 49999999999⟩ ⟨(78564701158701 : Int), 999999999999⟩).map PNode6.src = C549NLI725.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI725.c549Cert C549NLI725.ctxC
      C549NLI725.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI725.c549Cert C549NLI725.ctxC
      C549NLI725.sStepC C549NLI725.preC C549NLI725.hstepC
      C549NLI725.c549Check
      (hpre610_of_preC C549NLI725.piLit C549NLI725.preC fun _ => rfl)
      C549NLI725.piSJet rfl (fun _ _ => rfl) ⟨(67759319898029 : Int), 999999999999⟩ ⟨(6775931989803 : Int), 99999999999⟩ ⟨(2743282066217 : Int), 49999999999⟩ ⟨(78564701158701 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI725.leaf_pos x hmem

/-- Leaf `726` (= `leafB 154`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf154 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 154).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI726.ctxC.D := hx
  have hsrc : (pnodes ⟨(8595122409561 : Int), 124999999999⟩ ⟨(68760979276489 : Int), 999999999999⟩ ⟨(55569482335643 : Int), 999999999999⟩ ⟨(79800859488303 : Int), 999999999999⟩).map PNode6.src = C549NLI726.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI726.c549Cert C549NLI726.ctxC
      C549NLI726.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI726.c549Cert C549NLI726.ctxC
      C549NLI726.sStepC C549NLI726.preC C549NLI726.hstepC
      C549NLI726.c549Check
      (hpre610_of_preC C549NLI726.piLit C549NLI726.preC fun _ => rfl)
      C549NLI726.piSJet rfl (fun _ _ => rfl) ⟨(8595122409561 : Int), 124999999999⟩ ⟨(68760979276489 : Int), 999999999999⟩ ⟨(55569482335643 : Int), 999999999999⟩ ⟨(79800859488303 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI726.leaf_pos x hmem

/-- Leaf `727` (= `leafB 155`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf155 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 155).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI727.ctxC.D := hx
  have hsrc : (pnodes ⟨(34228476192151 : Int), 499999999999⟩ ⟨(68456952384303 : Int), 999999999999⟩ ⟨(55559629500257 : Int), 999999999999⟩ ⟨(79283265758213 : Int), 999999999999⟩).map PNode6.src = C549NLI727.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI727.c549Cert C549NLI727.ctxC
      C549NLI727.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI727.c549Cert C549NLI727.ctxC
      C549NLI727.sStepC C549NLI727.preC C549NLI727.hstepC
      C549NLI727.c549Check
      (hpre610_of_preC C549NLI727.piLit C549NLI727.preC fun _ => rfl)
      C549NLI727.piSJet rfl (fun _ _ => rfl) ⟨(34228476192151 : Int), 499999999999⟩ ⟨(68456952384303 : Int), 999999999999⟩ ⟨(55559629500257 : Int), 999999999999⟩ ⟨(79283265758213 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI727.leaf_pos x hmem

/-- Leaf `728` (= `leafB 156`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf156 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 156).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI728.ctxC.D := hx
  have hsrc : (pnodes ⟨(69474688081807 : Int), 999999999999⟩ ⟨(4342168005113 : Int), 62499999999⟩ ⟨(28117447797223 : Int), 499999999999⟩ ⟨(20141842464151 : Int), 249999999999⟩).map PNode6.src = C549NLI728.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI728.c549Cert C549NLI728.ctxC
      C549NLI728.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI728.c549Cert C549NLI728.ctxC
      C549NLI728.sStepC C549NLI728.preC C549NLI728.hstepC
      C549NLI728.c549Check
      (hpre610_of_preC C549NLI728.piLit C549NLI728.preC fun _ => rfl)
      C549NLI728.piSJet rfl (fun _ _ => rfl) ⟨(69474688081807 : Int), 999999999999⟩ ⟨(4342168005113 : Int), 62499999999⟩ ⟨(28117447797223 : Int), 499999999999⟩ ⟨(20141842464151 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI728.leaf_pos x hmem

/-- Leaf `729` (= `leafB 157`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf157 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 157).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI729.ctxC.D := hx
  have hsrc : (pnodes ⟨(14374741150463 : Int), 199999999999⟩ ⟨(17968426438079 : Int), 249999999999⟩ ⟨(56961753785033 : Int), 999999999999⟩ ⟨(1315381673133 : Int), 15624999999⟩).map PNode6.src = C549NLI729.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI729.c549Cert C549NLI729.ctxC
      C549NLI729.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI729.c549Cert C549NLI729.ctxC
      C549NLI729.sStepC C549NLI729.preC C549NLI729.hstepC
      C549NLI729.c549Check
      (hpre610_of_preC C549NLI729.piLit C549NLI729.preC fun _ => rfl)
      C549NLI729.piSJet rfl (fun _ _ => rfl) ⟨(14374741150463 : Int), 199999999999⟩ ⟨(17968426438079 : Int), 249999999999⟩ ⟨(56961753785033 : Int), 999999999999⟩ ⟨(1315381673133 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI729.leaf_pos x hmem

/-- Leaf `730` (= `leafB 158`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf158 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 158).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI730.ctxC.D := hx
  have hsrc : (pnodes ⟨(14193591559653 : Int), 199999999999⟩ ⟨(35483978899133 : Int), 499999999999⟩ ⟨(28993705187523 : Int), 499999999999⟩ ⟨(81916801122291 : Int), 999999999999⟩).map PNode6.src = C549NLI730.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI730.c549Cert C549NLI730.ctxC
      C549NLI730.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI730.c549Cert C549NLI730.ctxC
      C549NLI730.sStepC C549NLI730.preC C549NLI730.hstepC
      C549NLI730.c549Check
      (hpre610_of_preC C549NLI730.piLit C549NLI730.preC fun _ => rfl)
      C549NLI730.piSJet rfl (fun _ _ => rfl) ⟨(14193591559653 : Int), 199999999999⟩ ⟨(35483978899133 : Int), 499999999999⟩ ⟨(28993705187523 : Int), 499999999999⟩ ⟨(81916801122291 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI730.leaf_pos x hmem

/-- Leaf `731` (= `leafB 159`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf159 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 159).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI731.ctxC.D := hx
  have hsrc : (pnodes ⟨(72247085312001 : Int), 999999999999⟩ ⟨(36123542656001 : Int), 499999999999⟩ ⟨(58980871842093 : Int), 999999999999⟩ ⟨(8342984735037 : Int), 99999999999⟩).map PNode6.src = C549NLI731.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI731.c549Cert C549NLI731.ctxC
      C549NLI731.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI731.c549Cert C549NLI731.ctxC
      C549NLI731.sStepC C549NLI731.preC C549NLI731.hstepC
      C549NLI731.c549Check
      (hpre610_of_preC C549NLI731.piLit C549NLI731.preC fun _ => rfl)
      C549NLI731.piSJet rfl (fun _ _ => rfl) ⟨(72247085312001 : Int), 999999999999⟩ ⟨(36123542656001 : Int), 499999999999⟩ ⟨(58980871842093 : Int), 999999999999⟩ ⟨(8342984735037 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI731.leaf_pos x hmem

/-- Leaf `732` (= `leafB 160`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf160 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 160).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI732.ctxC.D := hx
  have hsrc : (pnodes ⟨(7464731733453 : Int), 99999999999⟩ ⟨(74647317334531 : Int), 999999999999⟩ ⟨(5959225490763 : Int), 99999999999⟩ ⟨(87139010354193 : Int), 999999999999⟩).map PNode6.src = C549NLI732.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI732.c549Cert C549NLI732.ctxC
      C549NLI732.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI732.c549Cert C549NLI732.ctxC
      C549NLI732.sStepC C549NLI732.preC C549NLI732.hstepC
      C549NLI732.c549Check
      (hpre610_of_preC C549NLI732.piLit C549NLI732.preC fun _ => rfl)
      C549NLI732.piSJet rfl (fun _ _ => rfl) ⟨(7464731733453 : Int), 99999999999⟩ ⟨(74647317334531 : Int), 999999999999⟩ ⟨(5959225490763 : Int), 99999999999⟩ ⟨(87139010354193 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI732.leaf_pos x hmem

/-- Leaf `733` (= `leafB 161`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf161 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 161).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI733.ctxC.D := hx
  have hsrc : (pnodes ⟨(34701688575879 : Int), 499999999999⟩ ⟨(69403377151759 : Int), 999999999999⟩ ⟨(5617077484901 : Int), 99999999999⟩ ⟨(80489139472357 : Int), 999999999999⟩).map PNode6.src = C549NLI733.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI733.c549Cert C549NLI733.ctxC
      C549NLI733.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI733.c549Cert C549NLI733.ctxC
      C549NLI733.sStepC C549NLI733.preC C549NLI733.hstepC
      C549NLI733.c549Check
      (hpre610_of_preC C549NLI733.piLit C549NLI733.preC fun _ => rfl)
      C549NLI733.piSJet rfl (fun _ _ => rfl) ⟨(34701688575879 : Int), 499999999999⟩ ⟨(69403377151759 : Int), 999999999999⟩ ⟨(5617077484901 : Int), 99999999999⟩ ⟨(80489139472357 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI733.leaf_pos x hmem

/-- Leaf `734` (= `leafB 162`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf162 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 162).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI734.ctxC.D := hx
  have hsrc : (pnodes ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩).map PNode6.src = C549NLI734.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI734.c549Cert C549NLI734.ctxC
      C549NLI734.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI734.c549Cert C549NLI734.ctxC
      C549NLI734.sStepC C549NLI734.preC C549NLI734.hstepC
      C549NLI734.c549Check
      (hpre610_of_preC C549NLI734.piLit C549NLI734.preC fun _ => rfl)
      C549NLI734.piSJet rfl (fun _ _ => rfl) ⟨(2160011344423 : Int), 31249999999⟩ ⟨(69120363021537 : Int), 999999999999⟩ ⟨(28796422056563 : Int), 499999999999⟩ ⟨(39491497424823 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI734.leaf_pos x hmem

/-- Leaf `735` (= `leafB 163`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf163 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 163).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI735.ctxC.D := hx
  have hsrc : (pnodes ⟨(35604833986111 : Int), 499999999999⟩ ⟨(71209667972223 : Int), 999999999999⟩ ⟨(59635749916579 : Int), 999999999999⟩ ⟨(81149312734709 : Int), 999999999999⟩).map PNode6.src = C549NLI735.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI735.c549Cert C549NLI735.ctxC
      C549NLI735.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI735.c549Cert C549NLI735.ctxC
      C549NLI735.sStepC C549NLI735.preC C549NLI735.hstepC
      C549NLI735.c549Check
      (hpre610_of_preC C549NLI735.piLit C549NLI735.preC fun _ => rfl)
      C549NLI735.piSJet rfl (fun _ _ => rfl) ⟨(35604833986111 : Int), 499999999999⟩ ⟨(71209667972223 : Int), 999999999999⟩ ⟨(59635749916579 : Int), 999999999999⟩ ⟨(81149312734709 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI735.leaf_pos x hmem

/-- Leaf `736` (= `leafB 164`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf164 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 164).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI736.ctxC.D := hx
  have hsrc : (pnodes ⟨(7298789028191 : Int), 99999999999⟩ ⟨(72987890281911 : Int), 999999999999⟩ ⟨(28890740215589 : Int), 499999999999⟩ ⟨(85532244064971 : Int), 999999999999⟩).map PNode6.src = C549NLI736.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI736.c549Cert C549NLI736.ctxC
      C549NLI736.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI736.c549Cert C549NLI736.ctxC
      C549NLI736.sStepC C549NLI736.preC C549NLI736.hstepC
      C549NLI736.c549Check
      (hpre610_of_preC C549NLI736.piLit C549NLI736.preC fun _ => rfl)
      C549NLI736.piSJet rfl (fun _ _ => rfl) ⟨(7298789028191 : Int), 99999999999⟩ ⟨(72987890281911 : Int), 999999999999⟩ ⟨(28890740215589 : Int), 499999999999⟩ ⟨(85532244064971 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI736.leaf_pos x hmem

/-- Leaf `737` (= `leafB 165`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf165 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 165).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI737.ctxC.D := hx
  have hsrc : (pnodes ⟨(36102975021743 : Int), 499999999999⟩ ⟨(72205950043487 : Int), 999999999999⟩ ⟨(29475662373951 : Int), 499999999999⟩ ⟨(83379492405701 : Int), 999999999999⟩).map PNode6.src = C549NLI737.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI737.c549Cert C549NLI737.ctxC
      C549NLI737.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI737.c549Cert C549NLI737.ctxC
      C549NLI737.sStepC C549NLI737.preC C549NLI737.hstepC
      C549NLI737.c549Check
      (hpre610_of_preC C549NLI737.piLit C549NLI737.preC fun _ => rfl)
      C549NLI737.piSJet rfl (fun _ _ => rfl) ⟨(36102975021743 : Int), 499999999999⟩ ⟨(72205950043487 : Int), 999999999999⟩ ⟨(29475662373951 : Int), 499999999999⟩ ⟨(83379492405701 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI737.leaf_pos x hmem

/-- Leaf `738` (= `leafB 166`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf166 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 166).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI738.ctxC.D := hx
  have hsrc : (pnodes ⟨(36657542780839 : Int), 499999999999⟩ ⟨(73315085561679 : Int), 999999999999⟩ ⟨(59740152769197 : Int), 999999999999⟩ ⟨(42371327831877 : Int), 499999999999⟩).map PNode6.src = C549NLI738.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI738.c549Cert C549NLI738.ctxC
      C549NLI738.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI738.c549Cert C549NLI738.ctxC
      C549NLI738.sStepC C549NLI738.preC C549NLI738.hstepC
      C549NLI738.c549Check
      (hpre610_of_preC C549NLI738.piLit C549NLI738.preC fun _ => rfl)
      C549NLI738.piSJet rfl (fun _ _ => rfl) ⟨(36657542780839 : Int), 499999999999⟩ ⟨(73315085561679 : Int), 999999999999⟩ ⟨(59740152769197 : Int), 999999999999⟩ ⟨(42371327831877 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI738.leaf_pos x hmem

/-- Leaf `739` (= `leafB 167`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf167 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB 167).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI739.ctxC.D := hx
  have hsrc : (pnodes ⟨(38007951756771 : Int), 499999999999⟩ ⟨(76015903513543 : Int), 999999999999⟩ ⟨(6069127273191 : Int), 99999999999⟩ ⟨(44366103581849 : Int), 499999999999⟩).map PNode6.src = C549NLI739.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI739.c549Cert C549NLI739.ctxC
      C549NLI739.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI739.c549Cert C549NLI739.ctxC
      C549NLI739.sStepC C549NLI739.preC C549NLI739.hstepC
      C549NLI739.c549Check
      (hpre610_of_preC C549NLI739.piLit C549NLI739.preC fun _ => rfl)
      C549NLI739.piSJet rfl (fun _ _ => rfl) ⟨(38007951756771 : Int), 499999999999⟩ ⟨(76015903513543 : Int), 999999999999⟩ ⟨(6069127273191 : Int), 99999999999⟩ ⟨(44366103581849 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI739.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 168-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 168) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0100.leafB j).mem x) :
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
  | ⟨j + 168, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0100
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
