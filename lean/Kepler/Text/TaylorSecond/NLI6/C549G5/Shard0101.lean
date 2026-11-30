/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0101 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 113 G4 fleet leaves (`C549NLI740`..
`C549NLI852`, in `CoverTree1983.Shard0101.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0101
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI740
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI741
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI742
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI743
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI744
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI745
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI746
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI747
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI748
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI749
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI750
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI751
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI752
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI753
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI754
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI755
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI756
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI757
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI758
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI759
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI760
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI761
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI762
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI763
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI764
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI765
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI766
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI767
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI768
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI769
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI770
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI771
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI772
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI773
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI774
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI775
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI776
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI777
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI778
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI779
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI780
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI781
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI782
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI783
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI784
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI785
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI786
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI787
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI788
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI789
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI790
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI791
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI792
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI793
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI794
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI795
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI796
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI797
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI798
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI799
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI800
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI801
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI802
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI803
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI804
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI805
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI806
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI807
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI808
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI809
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI810
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI811
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI812
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI813
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI814
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI815
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI816
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI817
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI818
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI819
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI820
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI821
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI822
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI823
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI824
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI825
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI826
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI827
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI828
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI829
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI830
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI831
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI832
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI833
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI834
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI835
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI836
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI837
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI838
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI839
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI840
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI841
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI842
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI843
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI844
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI845
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI846
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI847
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI848
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI849
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI850
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI851
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI852

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0101

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `740` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI740.ctxC.D := hx
  have hsrc : (pnodes ⟨(11830987497367 : Int), 199999999999⟩ ⟨(14788734371709 : Int), 249999999999⟩ ⟨(46423277726403 : Int), 999999999999⟩ ⟨(869940061089 : Int), 12499999999⟩).map PNode6.src = C549NLI740.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI740.c549Cert C549NLI740.ctxC
      C549NLI740.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI740.c549Cert C549NLI740.ctxC
      C549NLI740.sStepC C549NLI740.preC C549NLI740.hstepC
      C549NLI740.c549Check
      (hpre610_of_preC C549NLI740.piLit C549NLI740.preC fun _ => rfl)
      C549NLI740.piSJet rfl (fun _ _ => rfl) ⟨(11830987497367 : Int), 199999999999⟩ ⟨(14788734371709 : Int), 249999999999⟩ ⟨(46423277726403 : Int), 999999999999⟩ ⟨(869940061089 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI740.leaf_pos x hmem

/-- Leaf `741` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI741.ctxC.D := hx
  have hsrc : (pnodes ⟨(60963906489809 : Int), 999999999999⟩ ⟨(6096390648981 : Int), 99999999999⟩ ⟨(48018567257091 : Int), 999999999999⟩ ⟨(114569530191 : Int), 1599999999⟩).map PNode6.src = C549NLI741.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI741.c549Cert C549NLI741.ctxC
      C549NLI741.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI741.c549Cert C549NLI741.ctxC
      C549NLI741.sStepC C549NLI741.preC C549NLI741.hstepC
      C549NLI741.c549Check
      (hpre610_of_preC C549NLI741.piLit C549NLI741.preC fun _ => rfl)
      C549NLI741.piSJet rfl (fun _ _ => rfl) ⟨(60963906489809 : Int), 999999999999⟩ ⟨(6096390648981 : Int), 99999999999⟩ ⟨(48018567257091 : Int), 999999999999⟩ ⟨(114569530191 : Int), 1599999999⟩ hsrc
  rw [← hgen]
  exact C549NLI741.leaf_pos x hmem

/-- Leaf `742` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI742.ctxC.D := hx
  have hsrc : (pnodes ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(12084953892729 : Int), 249999999999⟩ ⟨(67867845090853 : Int), 999999999999⟩).map PNode6.src = C549NLI742.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI742.c549Cert C549NLI742.ctxC
      C549NLI742.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI742.c549Cert C549NLI742.ctxC
      C549NLI742.sStepC C549NLI742.preC C549NLI742.hstepC
      C549NLI742.c549Check
      (hpre610_of_preC C549NLI742.piLit C549NLI742.preC fun _ => rfl)
      C549NLI742.piSJet rfl (fun _ _ => rfl) ⟨(5891851222963 : Int), 99999999999⟩ ⟨(58918512229631 : Int), 999999999999⟩ ⟨(12084953892729 : Int), 249999999999⟩ ⟨(67867845090853 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI742.leaf_pos x hmem

/-- Leaf `743` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI743.ctxC.D := hx
  have hsrc : (pnodes ⟨(61313200921169 : Int), 999999999999⟩ ⟨(6131320092117 : Int), 99999999999⟩ ⟨(25363144861133 : Int), 499999999999⟩ ⟨(70323969920733 : Int), 999999999999⟩).map PNode6.src = C549NLI743.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI743.c549Cert C549NLI743.ctxC
      C549NLI743.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI743.c549Cert C549NLI743.ctxC
      C549NLI743.sStepC C549NLI743.preC C549NLI743.hstepC
      C549NLI743.c549Check
      (hpre610_of_preC C549NLI743.piLit C549NLI743.preC fun _ => rfl)
      C549NLI743.piSJet rfl (fun _ _ => rfl) ⟨(61313200921169 : Int), 999999999999⟩ ⟨(6131320092117 : Int), 99999999999⟩ ⟨(25363144861133 : Int), 499999999999⟩ ⟨(70323969920733 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI743.leaf_pos x hmem

/-- Leaf `744` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI744.ctxC.D := hx
  have hsrc : (pnodes ⟨(62206884802033 : Int), 999999999999⟩ ⟨(31103442401017 : Int), 499999999999⟩ ⟨(23977628823 : Int), 488281249⟩ ⟨(2919719368227 : Int), 39999999999⟩).map PNode6.src = C549NLI744.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI744.c549Cert C549NLI744.ctxC
      C549NLI744.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI744.c549Cert C549NLI744.ctxC
      C549NLI744.sStepC C549NLI744.preC C549NLI744.hstepC
      C549NLI744.c549Check
      (hpre610_of_preC C549NLI744.piLit C549NLI744.preC fun _ => rfl)
      C549NLI744.piSJet rfl (fun _ _ => rfl) ⟨(62206884802033 : Int), 999999999999⟩ ⟨(31103442401017 : Int), 499999999999⟩ ⟨(23977628823 : Int), 488281249⟩ ⟨(2919719368227 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI744.leaf_pos x hmem

/-- Leaf `745` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI745.ctxC.D := hx
  have hsrc : (pnodes ⟨(245020122269 : Int), 3999999999⟩ ⟨(61255030567251 : Int), 999999999999⟩ ⟨(48457366332417 : Int), 999999999999⟩ ⟨(35903485860413 : Int), 499999999999⟩).map PNode6.src = C549NLI745.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI745.c549Cert C549NLI745.ctxC
      C549NLI745.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI745.c549Cert C549NLI745.ctxC
      C549NLI745.sStepC C549NLI745.preC C549NLI745.hstepC
      C549NLI745.c549Check
      (hpre610_of_preC C549NLI745.piLit C549NLI745.preC fun _ => rfl)
      C549NLI745.piSJet rfl (fun _ _ => rfl) ⟨(245020122269 : Int), 3999999999⟩ ⟨(61255030567251 : Int), 999999999999⟩ ⟨(48457366332417 : Int), 999999999999⟩ ⟨(35903485860413 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI745.leaf_pos x hmem

/-- Leaf `746` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI746.ctxC.D := hx
  have hsrc : (pnodes ⟨(63274357206649 : Int), 999999999999⟩ ⟨(1265487144133 : Int), 19999999999⟩ ⟨(50267008472679 : Int), 999999999999⟩ ⟨(74030510055227 : Int), 999999999999⟩).map PNode6.src = C549NLI746.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI746.c549Cert C549NLI746.ctxC
      C549NLI746.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI746.c549Cert C549NLI746.ctxC
      C549NLI746.sStepC C549NLI746.preC C549NLI746.hstepC
      C549NLI746.c549Check
      (hpre610_of_preC C549NLI746.piLit C549NLI746.preC fun _ => rfl)
      C549NLI746.piSJet rfl (fun _ _ => rfl) ⟨(63274357206649 : Int), 999999999999⟩ ⟨(1265487144133 : Int), 19999999999⟩ ⟨(50267008472679 : Int), 999999999999⟩ ⟨(74030510055227 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI746.leaf_pos x hmem

/-- Leaf `747` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI747.ctxC.D := hx
  have hsrc : (pnodes ⟨(15602130725697 : Int), 249999999999⟩ ⟨(62408522902789 : Int), 999999999999⟩ ⟨(49388657831103 : Int), 999999999999⟩ ⟨(73146482755209 : Int), 999999999999⟩).map PNode6.src = C549NLI747.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI747.c549Cert C549NLI747.ctxC
      C549NLI747.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI747.c549Cert C549NLI747.ctxC
      C549NLI747.sStepC C549NLI747.preC C549NLI747.hstepC
      C549NLI747.c549Check
      (hpre610_of_preC C549NLI747.piLit C549NLI747.preC fun _ => rfl)
      C549NLI747.piSJet rfl (fun _ _ => rfl) ⟨(15602130725697 : Int), 249999999999⟩ ⟨(62408522902789 : Int), 999999999999⟩ ⟨(49388657831103 : Int), 999999999999⟩ ⟨(73146482755209 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI747.leaf_pos x hmem

/-- Leaf `748` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI748.ctxC.D := hx
  have hsrc : (pnodes ⟨(32314775768989 : Int), 499999999999⟩ ⟨(64629551537979 : Int), 999999999999⟩ ⟨(6431920223621 : Int), 124999999999⟩ ⟨(75540079475513 : Int), 999999999999⟩).map PNode6.src = C549NLI748.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI748.c549Cert C549NLI748.ctxC
      C549NLI748.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI748.c549Cert C549NLI748.ctxC
      C549NLI748.sStepC C549NLI748.preC C549NLI748.hstepC
      C549NLI748.c549Check
      (hpre610_of_preC C549NLI748.piLit C549NLI748.preC fun _ => rfl)
      C549NLI748.piSJet rfl (fun _ _ => rfl) ⟨(32314775768989 : Int), 499999999999⟩ ⟨(64629551537979 : Int), 999999999999⟩ ⟨(6431920223621 : Int), 124999999999⟩ ⟨(75540079475513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI748.leaf_pos x hmem

/-- Leaf `749` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI749.ctxC.D := hx
  have hsrc : (pnodes ⟨(60180690926361 : Int), 999999999999⟩ ⟨(30090345463181 : Int), 499999999999⟩ ⟨(47168195663843 : Int), 999999999999⟩ ⟨(70842024523343 : Int), 999999999999⟩).map PNode6.src = C549NLI749.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI749.c549Cert C549NLI749.ctxC
      C549NLI749.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI749.c549Cert C549NLI749.ctxC
      C549NLI749.sStepC C549NLI749.preC C549NLI749.hstepC
      C549NLI749.c549Check
      (hpre610_of_preC C549NLI749.piLit C549NLI749.preC fun _ => rfl)
      C549NLI749.piSJet rfl (fun _ _ => rfl) ⟨(60180690926361 : Int), 999999999999⟩ ⟨(30090345463181 : Int), 499999999999⟩ ⟨(47168195663843 : Int), 999999999999⟩ ⟨(70842024523343 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI749.leaf_pos x hmem

/-- Leaf `750` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI750.ctxC.D := hx
  have hsrc : (pnodes ⟨(61861222811859 : Int), 999999999999⟩ ⟨(3093061140593 : Int), 49999999999⟩ ⟨(48602043410823 : Int), 999999999999⟩ ⟨(18185610987553 : Int), 249999999999⟩).map PNode6.src = C549NLI750.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI750.c549Cert C549NLI750.ctxC
      C549NLI750.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI750.c549Cert C549NLI750.ctxC
      C549NLI750.sStepC C549NLI750.preC C549NLI750.hstepC
      C549NLI750.c549Check
      (hpre610_of_preC C549NLI750.piLit C549NLI750.preC fun _ => rfl)
      C549NLI750.piSJet rfl (fun _ _ => rfl) ⟨(61861222811859 : Int), 999999999999⟩ ⟨(3093061140593 : Int), 49999999999⟩ ⟨(48602043410823 : Int), 999999999999⟩ ⟨(18185610987553 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI750.leaf_pos x hmem

/-- Leaf `751` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI751.ctxC.D := hx
  have hsrc : (pnodes ⟨(61396965332729 : Int), 999999999999⟩ ⟨(6139696533273 : Int), 99999999999⟩ ⟨(24102606143077 : Int), 499999999999⟩ ⟨(2888717975181 : Int), 39999999999⟩).map PNode6.src = C549NLI751.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI751.c549Cert C549NLI751.ctxC
      C549NLI751.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI751.c549Cert C549NLI751.ctxC
      C549NLI751.sStepC C549NLI751.preC C549NLI751.hstepC
      C549NLI751.c549Check
      (hpre610_of_preC C549NLI751.piLit C549NLI751.preC fun _ => rfl)
      C549NLI751.piSJet rfl (fun _ _ => rfl) ⟨(61396965332729 : Int), 999999999999⟩ ⟨(6139696533273 : Int), 99999999999⟩ ⟨(24102606143077 : Int), 499999999999⟩ ⟨(2888717975181 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI751.leaf_pos x hmem

/-- Leaf `752` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI752.ctxC.D := hx
  have hsrc : (pnodes ⟨(158288836549 : Int), 2499999999⟩ ⟨(63315534619601 : Int), 999999999999⟩ ⟨(12482531656863 : Int), 249999999999⟩ ⟨(7432830082343 : Int), 99999999999⟩).map PNode6.src = C549NLI752.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI752.c549Cert C549NLI752.ctxC
      C549NLI752.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI752.c549Cert C549NLI752.ctxC
      C549NLI752.sStepC C549NLI752.preC C549NLI752.hstepC
      C549NLI752.c549Check
      (hpre610_of_preC C549NLI752.piLit C549NLI752.preC fun _ => rfl)
      C549NLI752.piSJet rfl (fun _ _ => rfl) ⟨(158288836549 : Int), 2499999999⟩ ⟨(63315534619601 : Int), 999999999999⟩ ⟨(12482531656863 : Int), 249999999999⟩ ⟨(7432830082343 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI752.leaf_pos x hmem

/-- Leaf `753` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI753.ctxC.D := hx
  have hsrc : (pnodes ⟨(15602130725697 : Int), 249999999999⟩ ⟨(62408522902789 : Int), 999999999999⟩ ⟨(24661931789821 : Int), 499999999999⟩ ⟨(36595095106423 : Int), 499999999999⟩).map PNode6.src = C549NLI753.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI753.c549Cert C549NLI753.ctxC
      C549NLI753.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI753.c549Cert C549NLI753.ctxC
      C549NLI753.sStepC C549NLI753.preC C549NLI753.hstepC
      C549NLI753.c549Check
      (hpre610_of_preC C549NLI753.piLit C549NLI753.preC fun _ => rfl)
      C549NLI753.piSJet rfl (fun _ _ => rfl) ⟨(15602130725697 : Int), 249999999999⟩ ⟨(62408522902789 : Int), 999999999999⟩ ⟨(24661931789821 : Int), 499999999999⟩ ⟨(36595095106423 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI753.leaf_pos x hmem

/-- Leaf `754` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI754.ctxC.D := hx
  have hsrc : (pnodes ⟨(64324006846013 : Int), 999999999999⟩ ⟨(32162003423007 : Int), 499999999999⟩ ⟨(5100395365153 : Int), 99999999999⟩ ⟨(2353884842743 : Int), 31249999999⟩).map PNode6.src = C549NLI754.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI754.c549Cert C549NLI754.ctxC
      C549NLI754.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI754.c549Cert C549NLI754.ctxC
      C549NLI754.sStepC C549NLI754.preC C549NLI754.hstepC
      C549NLI754.c549Check
      (hpre610_of_preC C549NLI754.piLit C549NLI754.preC fun _ => rfl)
      C549NLI754.piSJet rfl (fun _ _ => rfl) ⟨(64324006846013 : Int), 999999999999⟩ ⟨(32162003423007 : Int), 499999999999⟩ ⟨(5100395365153 : Int), 99999999999⟩ ⟨(2353884842743 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI754.leaf_pos x hmem

/-- Leaf `755` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI755.ctxC.D := hx
  have hsrc : (pnodes ⟨(63713789705931 : Int), 999999999999⟩ ⟨(15928447426483 : Int), 249999999999⟩ ⟨(6304448862187 : Int), 124999999999⟩ ⟨(37333447363603 : Int), 499999999999⟩).map PNode6.src = C549NLI755.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI755.c549Cert C549NLI755.ctxC
      C549NLI755.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI755.c549Cert C549NLI755.ctxC
      C549NLI755.sStepC C549NLI755.preC C549NLI755.hstepC
      C549NLI755.c549Check
      (hpre610_of_preC C549NLI755.piLit C549NLI755.preC fun _ => rfl)
      C549NLI755.piSJet rfl (fun _ _ => rfl) ⟨(63713789705931 : Int), 999999999999⟩ ⟨(15928447426483 : Int), 249999999999⟩ ⟨(6304448862187 : Int), 124999999999⟩ ⟨(37333447363603 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI755.leaf_pos x hmem

/-- Leaf `756` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI756.ctxC.D := hx
  have hsrc : (pnodes ⟨(65851160727833 : Int), 999999999999⟩ ⟨(32925580363917 : Int), 499999999999⟩ ⟨(5238685832123 : Int), 99999999999⟩ ⟨(15399178956863 : Int), 199999999999⟩).map PNode6.src = C549NLI756.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI756.c549Cert C549NLI756.ctxC
      C549NLI756.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI756.c549Cert C549NLI756.ctxC
      C549NLI756.sStepC C549NLI756.preC C549NLI756.hstepC
      C549NLI756.c549Check
      (hpre610_of_preC C549NLI756.piLit C549NLI756.preC fun _ => rfl)
      C549NLI756.piSJet rfl (fun _ _ => rfl) ⟨(65851160727833 : Int), 999999999999⟩ ⟨(32925580363917 : Int), 499999999999⟩ ⟨(5238685832123 : Int), 99999999999⟩ ⟨(15399178956863 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI756.leaf_pos x hmem

/-- Leaf `757` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI757.ctxC.D := hx
  have hsrc : (pnodes ⟨(13000321017833 : Int), 199999999999⟩ ⟨(32500802544583 : Int), 499999999999⟩ ⟨(12920077623363 : Int), 249999999999⟩ ⟨(38011718047321 : Int), 499999999999⟩).map PNode6.src = C549NLI757.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI757.c549Cert C549NLI757.ctxC
      C549NLI757.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI757.c549Cert C549NLI757.ctxC
      C549NLI757.sStepC C549NLI757.preC C549NLI757.hstepC
      C549NLI757.c549Check
      (hpre610_of_preC C549NLI757.piLit C549NLI757.preC fun _ => rfl)
      C549NLI757.piSJet rfl (fun _ _ => rfl) ⟨(13000321017833 : Int), 199999999999⟩ ⟨(32500802544583 : Int), 499999999999⟩ ⟨(12920077623363 : Int), 249999999999⟩ ⟨(38011718047321 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI757.leaf_pos x hmem

/-- Leaf `758` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI758.ctxC.D := hx
  have hsrc : (pnodes ⟨(67208845856157 : Int), 999999999999⟩ ⟨(33604422928079 : Int), 499999999999⟩ ⟨(3358412657493 : Int), 62499999999⟩ ⟨(39200288311003 : Int), 499999999999⟩).map PNode6.src = C549NLI758.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI758.c549Cert C549NLI758.ctxC
      C549NLI758.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI758.c549Cert C549NLI758.ctxC
      C549NLI758.sStepC C549NLI758.preC C549NLI758.hstepC
      C549NLI758.c549Check
      (hpre610_of_preC C549NLI758.piLit C549NLI758.preC fun _ => rfl)
      C549NLI758.piSJet rfl (fun _ _ => rfl) ⟨(67208845856157 : Int), 999999999999⟩ ⟨(33604422928079 : Int), 499999999999⟩ ⟨(3358412657493 : Int), 62499999999⟩ ⟨(39200288311003 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI758.leaf_pos x hmem

/-- Leaf `759` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI759.ctxC.D := hx
  have hsrc : (pnodes ⟨(3226125219603 : Int), 49999999999⟩ ⟨(64522504392061 : Int), 999999999999⟩ ⟨(3340083928323 : Int), 62499999999⟩ ⟨(36980839701449 : Int), 499999999999⟩).map PNode6.src = C549NLI759.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI759.c549Cert C549NLI759.ctxC
      C549NLI759.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI759.c549Cert C549NLI759.ctxC
      C549NLI759.sStepC C549NLI759.preC C549NLI759.hstepC
      C549NLI759.c549Check
      (hpre610_of_preC C549NLI759.piLit C549NLI759.preC fun _ => rfl)
      C549NLI759.piSJet rfl (fun _ _ => rfl) ⟨(3226125219603 : Int), 49999999999⟩ ⟨(64522504392061 : Int), 999999999999⟩ ⟨(3340083928323 : Int), 62499999999⟩ ⟨(36980839701449 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI759.leaf_pos x hmem

/-- Leaf `760` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI760.ctxC.D := hx
  have hsrc : (pnodes ⟨(67256085195723 : Int), 999999999999⟩ ⟨(16814021298931 : Int), 249999999999⟩ ⟨(56179411333467 : Int), 999999999999⟩ ⟨(76750477092549 : Int), 999999999999⟩).map PNode6.src = C549NLI760.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI760.c549Cert C549NLI760.ctxC
      C549NLI760.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI760.c549Cert C549NLI760.ctxC
      C549NLI760.sStepC C549NLI760.preC C549NLI760.hstepC
      C549NLI760.c549Check
      (hpre610_of_preC C549NLI760.piLit C549NLI760.preC fun _ => rfl)
      C549NLI760.piSJet rfl (fun _ _ => rfl) ⟨(67256085195723 : Int), 999999999999⟩ ⟨(16814021298931 : Int), 249999999999⟩ ⟨(56179411333467 : Int), 999999999999⟩ ⟨(76750477092549 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI760.leaf_pos x hmem

/-- Leaf `761` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI761.ctxC.D := hx
  have hsrc : (pnodes ⟨(68419115554229 : Int), 999999999999⟩ ⟨(6841911555423 : Int), 99999999999⟩ ⟨(10942740464699 : Int), 199999999999⟩ ⟨(19951130175541 : Int), 249999999999⟩).map PNode6.src = C549NLI761.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI761.c549Cert C549NLI761.ctxC
      C549NLI761.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI761.c549Cert C549NLI761.ctxC
      C549NLI761.sStepC C549NLI761.preC C549NLI761.hstepC
      C549NLI761.c549Check
      (hpre610_of_preC C549NLI761.piLit C549NLI761.preC fun _ => rfl)
      C549NLI761.piSJet rfl (fun _ _ => rfl) ⟨(68419115554229 : Int), 999999999999⟩ ⟨(6841911555423 : Int), 99999999999⟩ ⟨(10942740464699 : Int), 199999999999⟩ ⟨(19951130175541 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI761.leaf_pos x hmem

/-- Leaf `762` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI762.ctxC.D := hx
  have hsrc : (pnodes ⟨(8433134899469 : Int), 124999999999⟩ ⟨(67465079195753 : Int), 999999999999⟩ ⟨(54097553064703 : Int), 999999999999⟩ ⟨(3929544685517 : Int), 49999999999⟩).map PNode6.src = C549NLI762.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI762.c549Cert C549NLI762.ctxC
      C549NLI762.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI762.c549Cert C549NLI762.ctxC
      C549NLI762.sStepC C549NLI762.preC C549NLI762.hstepC
      C549NLI762.c549Check
      (hpre610_of_preC C549NLI762.piLit C549NLI762.preC fun _ => rfl)
      C549NLI762.piSJet rfl (fun _ _ => rfl) ⟨(8433134899469 : Int), 124999999999⟩ ⟨(67465079195753 : Int), 999999999999⟩ ⟨(54097553064703 : Int), 999999999999⟩ ⟨(3929544685517 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI762.leaf_pos x hmem

/-- Leaf `763` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI763.ctxC.D := hx
  have hsrc : (pnodes ⟨(69844446712299 : Int), 999999999999⟩ ⟨(698444467123 : Int), 9999999999⟩ ⟨(28163002239099 : Int), 499999999999⟩ ⟨(20285269736647 : Int), 249999999999⟩).map PNode6.src = C549NLI763.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI763.c549Cert C549NLI763.ctxC
      C549NLI763.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI763.c549Cert C549NLI763.ctxC
      C549NLI763.sStepC C549NLI763.preC C549NLI763.hstepC
      C549NLI763.c549Check
      (hpre610_of_preC C549NLI763.piLit C549NLI763.preC fun _ => rfl)
      C549NLI763.piSJet rfl (fun _ _ => rfl) ⟨(69844446712299 : Int), 999999999999⟩ ⟨(698444467123 : Int), 9999999999⟩ ⟨(28163002239099 : Int), 499999999999⟩ ⟨(20285269736647 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI763.leaf_pos x hmem

/-- Leaf `764` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI764.ctxC.D := hx
  have hsrc : (pnodes ⟨(8573031018477 : Int), 124999999999⟩ ⟨(68584248147817 : Int), 999999999999⟩ ⟨(10980536505151 : Int), 199999999999⟩ ⟨(39979037130347 : Int), 499999999999⟩).map PNode6.src = C549NLI764.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI764.c549Cert C549NLI764.ctxC
      C549NLI764.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI764.c549Cert C549NLI764.ctxC
      C549NLI764.sStepC C549NLI764.preC C549NLI764.hstepC
      C549NLI764.c549Check
      (hpre610_of_preC C549NLI764.piLit C549NLI764.preC fun _ => rfl)
      C549NLI764.piSJet rfl (fun _ _ => rfl) ⟨(8573031018477 : Int), 124999999999⟩ ⟨(68584248147817 : Int), 999999999999⟩ ⟨(10980536505151 : Int), 199999999999⟩ ⟨(39979037130347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI764.leaf_pos x hmem

/-- Leaf `765` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI765.ctxC.D := hx
  have hsrc : (pnodes ⟨(8899929650149 : Int), 124999999999⟩ ⟨(71199437201193 : Int), 999999999999⟩ ⟨(57460712522261 : Int), 999999999999⟩ ⟨(20671517590587 : Int), 249999999999⟩).map PNode6.src = C549NLI765.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI765.c549Cert C549NLI765.ctxC
      C549NLI765.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI765.c549Cert C549NLI765.ctxC
      C549NLI765.sStepC C549NLI765.preC C549NLI765.hstepC
      C549NLI765.c549Check
      (hpre610_of_preC C549NLI765.piLit C549NLI765.preC fun _ => rfl)
      C549NLI765.piSJet rfl (fun _ _ => rfl) ⟨(8899929650149 : Int), 124999999999⟩ ⟨(71199437201193 : Int), 999999999999⟩ ⟨(57460712522261 : Int), 999999999999⟩ ⟨(20671517590587 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI765.leaf_pos x hmem

/-- Leaf `766` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI766.ctxC.D := hx
  have hsrc : (pnodes ⟨(66326907059423 : Int), 999999999999⟩ ⟨(2072715845607 : Int), 31249999999⟩ ⟨(52788530876783 : Int), 999999999999⟩ ⟨(77536367002909 : Int), 999999999999⟩).map PNode6.src = C549NLI766.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI766.c549Cert C549NLI766.ctxC
      C549NLI766.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI766.c549Cert C549NLI766.ctxC
      C549NLI766.sStepC C549NLI766.preC C549NLI766.hstepC
      C549NLI766.c549Check
      (hpre610_of_preC C549NLI766.piLit C549NLI766.preC fun _ => rfl)
      C549NLI766.piSJet rfl (fun _ _ => rfl) ⟨(66326907059423 : Int), 999999999999⟩ ⟨(2072715845607 : Int), 31249999999⟩ ⟨(52788530876783 : Int), 999999999999⟩ ⟨(77536367002909 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI766.leaf_pos x hmem

/-- Leaf `767` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI767.ctxC.D := hx
  have hsrc : (pnodes ⟨(68419115554229 : Int), 999999999999⟩ ⟨(6841911555423 : Int), 99999999999⟩ ⟨(54699296726939 : Int), 999999999999⟩ ⟨(79814395218059 : Int), 999999999999⟩).map PNode6.src = C549NLI767.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI767.c549Cert C549NLI767.ctxC
      C549NLI767.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI767.c549Cert C549NLI767.ctxC
      C549NLI767.sStepC C549NLI767.preC C549NLI767.hstepC
      C549NLI767.c549Check
      (hpre610_of_preC C549NLI767.piLit C549NLI767.preC fun _ => rfl)
      C549NLI767.piSJet rfl (fun _ _ => rfl) ⟨(68419115554229 : Int), 999999999999⟩ ⟨(6841911555423 : Int), 99999999999⟩ ⟨(54699296726939 : Int), 999999999999⟩ ⟨(79814395218059 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI767.leaf_pos x hmem

/-- Leaf `768` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI768.ctxC.D := hx
  have hsrc : (pnodes ⟨(33754491914331 : Int), 499999999999⟩ ⟨(67508983828663 : Int), 999999999999⟩ ⟨(26855021285307 : Int), 499999999999⟩ ⟨(78931344358373 : Int), 999999999999⟩).map PNode6.src = C549NLI768.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI768.c549Cert C549NLI768.ctxC
      C549NLI768.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI768.c549Cert C549NLI768.ctxC
      C549NLI768.sStepC C549NLI768.preC C549NLI768.hstepC
      C549NLI768.c549Check
      (hpre610_of_preC C549NLI768.piLit C549NLI768.preC fun _ => rfl)
      C549NLI768.piSJet rfl (fun _ _ => rfl) ⟨(33754491914331 : Int), 499999999999⟩ ⟨(67508983828663 : Int), 999999999999⟩ ⟨(26855021285307 : Int), 499999999999⟩ ⟨(78931344358373 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI768.leaf_pos x hmem

/-- Leaf `769` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI769.ctxC.D := hx
  have hsrc : (pnodes ⟨(13974536870233 : Int), 199999999999⟩ ⟨(34936342175583 : Int), 499999999999⟩ ⟨(13992263796529 : Int), 249999999999⟩ ⟨(40718082280631 : Int), 499999999999⟩).map PNode6.src = C549NLI769.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI769.c549Cert C549NLI769.ctxC
      C549NLI769.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI769.c549Cert C549NLI769.ctxC
      C549NLI769.sStepC C549NLI769.preC C549NLI769.hstepC
      C549NLI769.c549Check
      (hpre610_of_preC C549NLI769.piLit C549NLI769.preC fun _ => rfl)
      C549NLI769.piSJet rfl (fun _ _ => rfl) ⟨(13974536870233 : Int), 199999999999⟩ ⟨(34936342175583 : Int), 499999999999⟩ ⟨(13992263796529 : Int), 249999999999⟩ ⟨(40718082280631 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI769.leaf_pos x hmem

/-- Leaf `770` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI770.ctxC.D := hx
  have hsrc : (pnodes ⟨(13782005872159 : Int), 199999999999⟩ ⟨(17227507340199 : Int), 249999999999⟩ ⟨(13831372282779 : Int), 249999999999⟩ ⟨(20056598891347 : Int), 249999999999⟩).map PNode6.src = C549NLI770.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI770.c549Cert C549NLI770.ctxC
      C549NLI770.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI770.c549Cert C549NLI770.ctxC
      C549NLI770.sStepC C549NLI770.preC C549NLI770.hstepC
      C549NLI770.c549Check
      (hpre610_of_preC C549NLI770.piLit C549NLI770.preC fun _ => rfl)
      C549NLI770.piSJet rfl (fun _ _ => rfl) ⟨(13782005872159 : Int), 199999999999⟩ ⟨(17227507340199 : Int), 249999999999⟩ ⟨(13831372282779 : Int), 249999999999⟩ ⟨(20056598891347 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI770.leaf_pos x hmem

/-- Leaf `771` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI771.ctxC.D := hx
  have hsrc : (pnodes ⟨(8899929650149 : Int), 124999999999⟩ ⟨(71199437201193 : Int), 999999999999⟩ ⟨(11484040676507 : Int), 199999999999⟩ ⟨(20678551628199 : Int), 249999999999⟩).map PNode6.src = C549NLI771.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI771.c549Cert C549NLI771.ctxC
      C549NLI771.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI771.c549Cert C549NLI771.ctxC
      C549NLI771.sStepC C549NLI771.preC C549NLI771.hstepC
      C549NLI771.c549Check
      (hpre610_of_preC C549NLI771.piLit C549NLI771.preC fun _ => rfl)
      C549NLI771.piSJet rfl (fun _ _ => rfl) ⟨(8899929650149 : Int), 124999999999⟩ ⟨(71199437201193 : Int), 999999999999⟩ ⟨(11484040676507 : Int), 199999999999⟩ ⟨(20678551628199 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI771.leaf_pos x hmem

/-- Leaf `772` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI772.ctxC.D := hx
  have hsrc : (pnodes ⟨(70212546911003 : Int), 999999999999⟩ ⟨(17553136727751 : Int), 249999999999⟩ ⟨(7047403198351 : Int), 124999999999⟩ ⟨(81737301213653 : Int), 999999999999⟩).map PNode6.src = C549NLI772.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI772.c549Cert C549NLI772.ctxC
      C549NLI772.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI772.c549Cert C549NLI772.ctxC
      C549NLI772.sStepC C549NLI772.preC C549NLI772.hstepC
      C549NLI772.c549Check
      (hpre610_of_preC C549NLI772.piLit C549NLI772.preC fun _ => rfl)
      C549NLI772.piSJet rfl (fun _ _ => rfl) ⟨(70212546911003 : Int), 999999999999⟩ ⟨(17553136727751 : Int), 249999999999⟩ ⟨(7047403198351 : Int), 124999999999⟩ ⟨(81737301213653 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI772.leaf_pos x hmem

/-- Leaf `773` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI773.ctxC.D := hx
  have hsrc : (pnodes ⟨(3637781536423 : Int), 49999999999⟩ ⟨(72755630728461 : Int), 999999999999⟩ ⟨(7349053377587 : Int), 124999999999⟩ ⟨(84440595275071 : Int), 999999999999⟩).map PNode6.src = C549NLI773.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI773.c549Cert C549NLI773.ctxC
      C549NLI773.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI773.c549Cert C549NLI773.ctxC
      C549NLI773.sStepC C549NLI773.preC C549NLI773.hstepC
      C549NLI773.c549Check
      (hpre610_of_preC C549NLI773.piLit C549NLI773.preC fun _ => rfl)
      C549NLI773.piSJet rfl (fun _ _ => rfl) ⟨(3637781536423 : Int), 49999999999⟩ ⟨(72755630728461 : Int), 999999999999⟩ ⟨(7349053377587 : Int), 124999999999⟩ ⟨(84440595275071 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI773.leaf_pos x hmem

/-- Leaf `774` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI774.ctxC.D := hx
  have hsrc : (pnodes ⟨(62628783433949 : Int), 999999999999⟩ ⟨(1252575668679 : Int), 19999999999⟩ ⟨(1008507009037 : Int), 19999999999⟩ ⟨(72814923337467 : Int), 999999999999⟩).map PNode6.src = C549NLI774.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI774.c549Cert C549NLI774.ctxC
      C549NLI774.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI774.c549Cert C549NLI774.ctxC
      C549NLI774.sStepC C549NLI774.preC C549NLI774.hstepC
      C549NLI774.c549Check
      (hpre610_of_preC C549NLI774.piLit C549NLI774.preC fun _ => rfl)
      C549NLI774.piSJet rfl (fun _ _ => rfl) ⟨(62628783433949 : Int), 999999999999⟩ ⟨(1252575668679 : Int), 19999999999⟩ ⟨(1008507009037 : Int), 19999999999⟩ ⟨(72814923337467 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI774.leaf_pos x hmem

/-- Leaf `775` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI775.ctxC.D := hx
  have hsrc : (pnodes ⟨(12946940180021 : Int), 199999999999⟩ ⟨(32367350450053 : Int), 499999999999⟩ ⟨(52365137344781 : Int), 999999999999⟩ ⟨(75093644152581 : Int), 999999999999⟩).map PNode6.src = C549NLI775.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI775.c549Cert C549NLI775.ctxC
      C549NLI775.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI775.c549Cert C549NLI775.ctxC
      C549NLI775.sStepC C549NLI775.preC C549NLI775.hstepC
      C549NLI775.c549Check
      (hpre610_of_preC C549NLI775.piLit C549NLI775.preC fun _ => rfl)
      C549NLI775.piSJet rfl (fun _ _ => rfl) ⟨(12946940180021 : Int), 199999999999⟩ ⟨(32367350450053 : Int), 499999999999⟩ ⟨(52365137344781 : Int), 999999999999⟩ ⟨(75093644152581 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI775.leaf_pos x hmem

/-- Leaf `776` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI776.ctxC.D := hx
  have hsrc : (pnodes ⟨(63997649695141 : Int), 999999999999⟩ ⟨(31998824847571 : Int), 499999999999⟩ ⟨(51630398051937 : Int), 999999999999⟩ ⟨(74335054516713 : Int), 999999999999⟩).map PNode6.src = C549NLI776.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI776.c549Cert C549NLI776.ctxC
      C549NLI776.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI776.c549Cert C549NLI776.ctxC
      C549NLI776.sStepC C549NLI776.preC C549NLI776.hstepC
      C549NLI776.c549Check
      (hpre610_of_preC C549NLI776.piLit C549NLI776.preC fun _ => rfl)
      C549NLI776.piSJet rfl (fun _ _ => rfl) ⟨(63997649695141 : Int), 999999999999⟩ ⟨(31998824847571 : Int), 499999999999⟩ ⟨(51630398051937 : Int), 999999999999⟩ ⟨(74335054516713 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI776.leaf_pos x hmem

/-- Leaf `777` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI777.ctxC.D := hx
  have hsrc : (pnodes ⟨(33119619322399 : Int), 499999999999⟩ ⟨(66239238644799 : Int), 999999999999⟩ ⟨(13428806894503 : Int), 249999999999⟩ ⟨(19186498831743 : Int), 249999999999⟩).map PNode6.src = C549NLI777.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI777.c549Cert C549NLI777.ctxC
      C549NLI777.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI777.c549Cert C549NLI777.ctxC
      C549NLI777.sStepC C549NLI777.preC C549NLI777.hstepC
      C549NLI777.c549Check
      (hpre610_of_preC C549NLI777.piLit C549NLI777.preC fun _ => rfl)
      C549NLI777.piSJet rfl (fun _ _ => rfl) ⟨(33119619322399 : Int), 499999999999⟩ ⟨(66239238644799 : Int), 999999999999⟩ ⟨(13428806894503 : Int), 249999999999⟩ ⟨(19186498831743 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI777.leaf_pos x hmem

/-- Leaf `778` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI778.ctxC.D := hx
  have hsrc : (pnodes ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(10454510120979 : Int), 199999999999⟩ ⟨(74953677451733 : Int), 999999999999⟩).map PNode6.src = C549NLI778.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI778.c549Cert C549NLI778.ctxC
      C549NLI778.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI778.c549Cert C549NLI778.ctxC
      C549NLI778.sStepC C549NLI778.preC C549NLI778.hstepC
      C549NLI778.c549Check
      (hpre610_of_preC C549NLI778.piLit C549NLI778.preC fun _ => rfl)
      C549NLI778.piSJet rfl (fun _ _ => rfl) ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(10454510120979 : Int), 199999999999⟩ ⟨(74953677451733 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI778.leaf_pos x hmem

/-- Leaf `779` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI779.ctxC.D := hx
  have hsrc : (pnodes ⟨(66967133681261 : Int), 999999999999⟩ ⟨(33483566840631 : Int), 499999999999⟩ ⟨(13621022984587 : Int), 249999999999⟩ ⟨(38732020708393 : Int), 499999999999⟩).map PNode6.src = C549NLI779.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI779.c549Cert C549NLI779.ctxC
      C549NLI779.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI779.c549Cert C549NLI779.ctxC
      C549NLI779.sStepC C549NLI779.preC C549NLI779.hstepC
      C549NLI779.c549Check
      (hpre610_of_preC C549NLI779.piLit C549NLI779.preC fun _ => rfl)
      C549NLI779.piSJet rfl (fun _ _ => rfl) ⟨(66967133681261 : Int), 999999999999⟩ ⟨(33483566840631 : Int), 499999999999⟩ ⟨(13621022984587 : Int), 249999999999⟩ ⟨(38732020708393 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI779.leaf_pos x hmem

/-- Leaf `780` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI780.ctxC.D := hx
  have hsrc : (pnodes ⟨(8268706485597 : Int), 124999999999⟩ ⟨(66149651884777 : Int), 999999999999⟩ ⟨(53640103227457 : Int), 999999999999⟩ ⟨(15328786272503 : Int), 199999999999⟩).map PNode6.src = C549NLI780.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI780.c549Cert C549NLI780.ctxC
      C549NLI780.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI780.c549Cert C549NLI780.ctxC
      C549NLI780.sStepC C549NLI780.preC C549NLI780.hstepC
      C549NLI780.c549Check
      (hpre610_of_preC C549NLI780.piLit C549NLI780.preC fun _ => rfl)
      C549NLI780.piSJet rfl (fun _ _ => rfl) ⟨(8268706485597 : Int), 124999999999⟩ ⟨(66149651884777 : Int), 999999999999⟩ ⟨(53640103227457 : Int), 999999999999⟩ ⟨(15328786272503 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI780.leaf_pos x hmem

/-- Leaf `781` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI781.ctxC.D := hx
  have hsrc : (pnodes ⟨(68621114581097 : Int), 999999999999⟩ ⟨(34310557290549 : Int), 499999999999⟩ ⟨(28002786003587 : Int), 499999999999⟩ ⟨(79253332023667 : Int), 999999999999⟩).map PNode6.src = C549NLI781.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI781.c549Cert C549NLI781.ctxC
      C549NLI781.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI781.c549Cert C549NLI781.ctxC
      C549NLI781.sStepC C549NLI781.preC C549NLI781.hstepC
      C549NLI781.c549Check
      (hpre610_of_preC C549NLI781.piLit C549NLI781.preC fun _ => rfl)
      C549NLI781.piSJet rfl (fun _ _ => rfl) ⟨(68621114581097 : Int), 999999999999⟩ ⟨(34310557290549 : Int), 499999999999⟩ ⟨(28002786003587 : Int), 499999999999⟩ ⟨(79253332023667 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI781.leaf_pos x hmem

/-- Leaf `782` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI782.ctxC.D := hx
  have hsrc : (pnodes ⟨(63997649695141 : Int), 999999999999⟩ ⟨(31998824847571 : Int), 499999999999⟩ ⟨(51586466150499 : Int), 999999999999⟩ ⟨(74365548764919 : Int), 999999999999⟩).map PNode6.src = C549NLI782.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI782.c549Cert C549NLI782.ctxC
      C549NLI782.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI782.c549Cert C549NLI782.ctxC
      C549NLI782.sStepC C549NLI782.preC C549NLI782.hstepC
      C549NLI782.c549Check
      (hpre610_of_preC C549NLI782.piLit C549NLI782.preC fun _ => rfl)
      C549NLI782.piSJet rfl (fun _ _ => rfl) ⟨(63997649695141 : Int), 999999999999⟩ ⟨(31998824847571 : Int), 499999999999⟩ ⟨(51586466150499 : Int), 999999999999⟩ ⟨(74365548764919 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI782.leaf_pos x hmem

/-- Leaf `783` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI783.ctxC.D := hx
  have hsrc : (pnodes ⟨(13204074101777 : Int), 199999999999⟩ ⟨(33010185254443 : Int), 499999999999⟩ ⟨(53372040006157 : Int), 999999999999⟩ ⟨(19152029901949 : Int), 249999999999⟩).map PNode6.src = C549NLI783.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI783.c549Cert C549NLI783.ctxC
      C549NLI783.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI783.c549Cert C549NLI783.ctxC
      C549NLI783.sStepC C549NLI783.preC C549NLI783.hstepC
      C549NLI783.c549Check
      (hpre610_of_preC C549NLI783.piLit C549NLI783.preC fun _ => rfl)
      C549NLI783.piSJet rfl (fun _ _ => rfl) ⟨(13204074101777 : Int), 199999999999⟩ ⟨(33010185254443 : Int), 499999999999⟩ ⟨(53372040006157 : Int), 999999999999⟩ ⟨(19152029901949 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI783.leaf_pos x hmem

/-- Leaf `784` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI784.ctxC.D := hx
  have hsrc : (pnodes ⟨(6553240937871 : Int), 99999999999⟩ ⟨(65532409378711 : Int), 999999999999⟩ ⟨(13238540154077 : Int), 249999999999⟩ ⟨(38029101459869 : Int), 499999999999⟩).map PNode6.src = C549NLI784.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI784.c549Cert C549NLI784.ctxC
      C549NLI784.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI784.c549Cert C549NLI784.ctxC
      C549NLI784.sStepC C549NLI784.preC C549NLI784.hstepC
      C549NLI784.c549Check
      (hpre610_of_preC C549NLI784.piLit C549NLI784.preC fun _ => rfl)
      C549NLI784.piSJet rfl (fun _ _ => rfl) ⟨(6553240937871 : Int), 99999999999⟩ ⟨(65532409378711 : Int), 999999999999⟩ ⟨(13238540154077 : Int), 249999999999⟩ ⟨(38029101459869 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI784.leaf_pos x hmem

/-- Leaf `785` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI785.ctxC.D := hx
  have hsrc : (pnodes ⟨(33855176752821 : Int), 499999999999⟩ ⟨(67710353505643 : Int), 999999999999⟩ ⟨(54927380708453 : Int), 999999999999⟩ ⟨(78437024371319 : Int), 999999999999⟩).map PNode6.src = C549NLI785.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI785.c549Cert C549NLI785.ctxC
      C549NLI785.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI785.c549Cert C549NLI785.ctxC
      C549NLI785.sStepC C549NLI785.preC C549NLI785.hstepC
      C549NLI785.c549Check
      (hpre610_of_preC C549NLI785.piLit C549NLI785.preC fun _ => rfl)
      C549NLI785.piSJet rfl (fun _ _ => rfl) ⟨(33855176752821 : Int), 499999999999⟩ ⟨(67710353505643 : Int), 999999999999⟩ ⟨(54927380708453 : Int), 999999999999⟩ ⟨(78437024371319 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI785.leaf_pos x hmem

/-- Leaf `786` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI786.ctxC.D := hx
  have hsrc : (pnodes ⟨(8268706485597 : Int), 124999999999⟩ ⟨(66149651884777 : Int), 999999999999⟩ ⟨(26807590585397 : Int), 499999999999⟩ ⟨(76661367304381 : Int), 999999999999⟩).map PNode6.src = C549NLI786.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI786.c549Cert C549NLI786.ctxC
      C549NLI786.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI786.c549Cert C549NLI786.ctxC
      C549NLI786.sStepC C549NLI786.preC C549NLI786.hstepC
      C549NLI786.c549Check
      (hpre610_of_preC C549NLI786.piLit C549NLI786.preC fun _ => rfl)
      C549NLI786.piSJet rfl (fun _ _ => rfl) ⟨(8268706485597 : Int), 124999999999⟩ ⟨(66149651884777 : Int), 999999999999⟩ ⟨(26807590585397 : Int), 499999999999⟩ ⟨(76661367304381 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI786.leaf_pos x hmem

/-- Leaf `787` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI787.ctxC.D := hx
  have hsrc : (pnodes ⟨(6843533083109 : Int), 99999999999⟩ ⟨(68435330831091 : Int), 999999999999⟩ ⟨(6964250170187 : Int), 124999999999⟩ ⟨(19784367351859 : Int), 249999999999⟩).map PNode6.src = C549NLI787.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI787.c549Cert C549NLI787.ctxC
      C549NLI787.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI787.c549Cert C549NLI787.ctxC
      C549NLI787.sStepC C549NLI787.preC C549NLI787.hstepC
      C549NLI787.c549Check
      (hpre610_of_preC C549NLI787.piLit C549NLI787.preC fun _ => rfl)
      C549NLI787.piSJet rfl (fun _ _ => rfl) ⟨(6843533083109 : Int), 99999999999⟩ ⟨(68435330831091 : Int), 999999999999⟩ ⟨(6964250170187 : Int), 124999999999⟩ ⟨(19784367351859 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI787.leaf_pos x hmem

/-- Leaf `788` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI788.ctxC.D := hx
  have hsrc : (pnodes ⟨(13562145170267 : Int), 199999999999⟩ ⟨(8476340731417 : Int), 124999999999⟩ ⟨(6891129850849 : Int), 124999999999⟩ ⟨(39234481522027 : Int), 499999999999⟩).map PNode6.src = C549NLI788.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI788.c549Cert C549NLI788.ctxC
      C549NLI788.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI788.c549Cert C549NLI788.ctxC
      C549NLI788.sStepC C549NLI788.preC C549NLI788.hstepC
      C549NLI788.c549Check
      (hpre610_of_preC C549NLI788.piLit C549NLI788.preC fun _ => rfl)
      C549NLI788.piSJet rfl (fun _ _ => rfl) ⟨(13562145170267 : Int), 199999999999⟩ ⟨(8476340731417 : Int), 124999999999⟩ ⟨(6891129850849 : Int), 124999999999⟩ ⟨(39234481522027 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI788.leaf_pos x hmem

/-- Leaf `789` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI789.ctxC.D := hx
  have hsrc : (pnodes ⟨(14047231384469 : Int), 199999999999⟩ ⟨(35118078461173 : Int), 499999999999⟩ ⟨(57402672597177 : Int), 999999999999⟩ ⟨(81062745186319 : Int), 999999999999⟩).map PNode6.src = C549NLI789.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI789.c549Cert C549NLI789.ctxC
      C549NLI789.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI789.c549Cert C549NLI789.ctxC
      C549NLI789.sStepC C549NLI789.preC C549NLI789.hstepC
      C549NLI789.c549Check
      (hpre610_of_preC C549NLI789.piLit C549NLI789.preC fun _ => rfl)
      C549NLI789.piSJet rfl (fun _ _ => rfl) ⟨(14047231384469 : Int), 199999999999⟩ ⟨(35118078461173 : Int), 499999999999⟩ ⟨(57402672597177 : Int), 999999999999⟩ ⟨(81062745186319 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI789.leaf_pos x hmem

/-- Leaf `790` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI790.ctxC.D := hx
  have hsrc : (pnodes ⟨(34511071433531 : Int), 499999999999⟩ ⟨(69022142867063 : Int), 999999999999⟩ ⟨(56317516172423 : Int), 999999999999⟩ ⟨(7972734652609 : Int), 99999999999⟩).map PNode6.src = C549NLI790.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI790.c549Cert C549NLI790.ctxC
      C549NLI790.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI790.c549Cert C549NLI790.ctxC
      C549NLI790.sStepC C549NLI790.preC C549NLI790.hstepC
      C549NLI790.c549Check
      (hpre610_of_preC C549NLI790.piLit C549NLI790.preC fun _ => rfl)
      C549NLI790.piSJet rfl (fun _ _ => rfl) ⟨(34511071433531 : Int), 499999999999⟩ ⟨(69022142867063 : Int), 999999999999⟩ ⟨(56317516172423 : Int), 999999999999⟩ ⟨(7972734652609 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI790.leaf_pos x hmem

/-- Leaf `791` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI791.ctxC.D := hx
  have hsrc : (pnodes ⟨(71510637889297 : Int), 999999999999⟩ ⟨(35755318944649 : Int), 499999999999⟩ ⟨(14666285582419 : Int), 249999999999⟩ ⟨(82376839816221 : Int), 999999999999⟩).map PNode6.src = C549NLI791.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI791.c549Cert C549NLI791.ctxC
      C549NLI791.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI791.c549Cert C549NLI791.ctxC
      C549NLI791.sStepC C549NLI791.preC C549NLI791.hstepC
      C549NLI791.c549Check
      (hpre610_of_preC C549NLI791.piLit C549NLI791.preC fun _ => rfl)
      C549NLI791.piSJet rfl (fun _ _ => rfl) ⟨(71510637889297 : Int), 999999999999⟩ ⟨(35755318944649 : Int), 499999999999⟩ ⟨(14666285582419 : Int), 249999999999⟩ ⟨(82376839816221 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI791.leaf_pos x hmem

/-- Leaf `792` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI792.ctxC.D := hx
  have hsrc : (pnodes ⟨(35196481809907 : Int), 499999999999⟩ ⟨(14078592723963 : Int), 199999999999⟩ ⟨(28716018979883 : Int), 499999999999⟩ ⟨(40656794235863 : Int), 499999999999⟩).map PNode6.src = C549NLI792.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI792.c549Cert C549NLI792.ctxC
      C549NLI792.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI792.c549Cert C549NLI792.ctxC
      C549NLI792.sStepC C549NLI792.preC C549NLI792.hstepC
      C549NLI792.c549Check
      (hpre610_of_preC C549NLI792.piLit C549NLI792.preC fun _ => rfl)
      C549NLI792.piSJet rfl (fun _ _ => rfl) ⟨(35196481809907 : Int), 499999999999⟩ ⟨(14078592723963 : Int), 199999999999⟩ ⟨(28716018979883 : Int), 499999999999⟩ ⟨(40656794235863 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI792.leaf_pos x hmem

/-- Leaf `793` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI793.ctxC.D := hx
  have hsrc : (pnodes ⟨(36523323272481 : Int), 499999999999⟩ ⟨(73046646544963 : Int), 999999999999⟩ ⟨(5999320116383 : Int), 99999999999⟩ ⟨(42048902949559 : Int), 499999999999⟩).map PNode6.src = C549NLI793.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI793.c549Cert C549NLI793.ctxC
      C549NLI793.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI793.c549Cert C549NLI793.ctxC
      C549NLI793.sStepC C549NLI793.preC C549NLI793.hstepC
      C549NLI793.c549Check
      (hpre610_of_preC C549NLI793.piLit C549NLI793.preC fun _ => rfl)
      C549NLI793.piSJet rfl (fun _ _ => rfl) ⟨(36523323272481 : Int), 499999999999⟩ ⟨(73046646544963 : Int), 999999999999⟩ ⟨(5999320116383 : Int), 99999999999⟩ ⟨(42048902949559 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI793.leaf_pos x hmem

/-- Leaf `794` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI794.ctxC.D := hx
  have hsrc : (pnodes ⟨(72827114227771 : Int), 999999999999⟩ ⟨(18206778556943 : Int), 249999999999⟩ ⟨(57214883340779 : Int), 999999999999⟩ ⟨(85638976277107 : Int), 999999999999⟩).map PNode6.src = C549NLI794.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI794.c549Cert C549NLI794.ctxC
      C549NLI794.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI794.c549Cert C549NLI794.ctxC
      C549NLI794.sStepC C549NLI794.preC C549NLI794.hstepC
      C549NLI794.c549Check
      (hpre610_of_preC C549NLI794.piLit C549NLI794.preC fun _ => rfl)
      C549NLI794.piSJet rfl (fun _ _ => rfl) ⟨(72827114227771 : Int), 999999999999⟩ ⟨(18206778556943 : Int), 249999999999⟩ ⟨(57214883340779 : Int), 999999999999⟩ ⟨(85638976277107 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI794.leaf_pos x hmem

/-- Leaf `795` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI795.ctxC.D := hx
  have hsrc : (pnodes ⟨(18616617704233 : Int), 249999999999⟩ ⟨(74466470816933 : Int), 999999999999⟩ ⟨(3662395752917 : Int), 62499999999⟩ ⟨(17500566885911 : Int), 199999999999⟩).map PNode6.src = C549NLI795.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI795.c549Cert C549NLI795.ctxC
      C549NLI795.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI795.c549Cert C549NLI795.ctxC
      C549NLI795.sStepC C549NLI795.preC C549NLI795.hstepC
      C549NLI795.c549Check
      (hpre610_of_preC C549NLI795.piLit C549NLI795.preC fun _ => rfl)
      C549NLI795.piSJet rfl (fun _ _ => rfl) ⟨(18616617704233 : Int), 249999999999⟩ ⟨(74466470816933 : Int), 999999999999⟩ ⟨(3662395752917 : Int), 62499999999⟩ ⟨(17500566885911 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI795.leaf_pos x hmem

/-- Leaf `796` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI796.ctxC.D := hx
  have hsrc : (pnodes ⟨(70626327604447 : Int), 999999999999⟩ ⟨(2207072737639 : Int), 31249999999⟩ ⟨(360838447723 : Int), 6249999999⟩ ⟨(40752067544757 : Int), 499999999999⟩).map PNode6.src = C549NLI796.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI796.c549Cert C549NLI796.ctxC
      C549NLI796.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI796.c549Cert C549NLI796.ctxC
      C549NLI796.sStepC C549NLI796.preC C549NLI796.hstepC
      C549NLI796.c549Check
      (hpre610_of_preC C549NLI796.piLit C549NLI796.preC fun _ => rfl)
      C549NLI796.piSJet rfl (fun _ _ => rfl) ⟨(70626327604447 : Int), 999999999999⟩ ⟨(2207072737639 : Int), 31249999999⟩ ⟨(360838447723 : Int), 6249999999⟩ ⟨(40752067544757 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI796.leaf_pos x hmem

/-- Leaf `797` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI797.ctxC.D := hx
  have hsrc : (pnodes ⟨(36523323272481 : Int), 499999999999⟩ ⟨(73046646544963 : Int), 999999999999⟩ ⟨(1498740586981 : Int), 24999999999⟩ ⟨(84128876063019 : Int), 999999999999⟩).map PNode6.src = C549NLI797.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI797.c549Cert C549NLI797.ctxC
      C549NLI797.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI797.c549Cert C549NLI797.ctxC
      C549NLI797.sStepC C549NLI797.preC C549NLI797.hstepC
      C549NLI797.c549Check
      (hpre610_of_preC C549NLI797.piLit C549NLI797.preC fun _ => rfl)
      C549NLI797.piSJet rfl (fun _ _ => rfl) ⟨(36523323272481 : Int), 499999999999⟩ ⟨(73046646544963 : Int), 999999999999⟩ ⟨(1498740586981 : Int), 24999999999⟩ ⟨(84128876063019 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI797.leaf_pos x hmem

/-- Leaf `798` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI798.ctxC.D := hx
  have hsrc : (pnodes ⟨(72194875827999 : Int), 999999999999⟩ ⟨(18048718957 : Int), 249999999⟩ ⟨(29539145311381 : Int), 499999999999⟩ ⟨(41635188749221 : Int), 499999999999⟩).map PNode6.src = C549NLI798.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI798.c549Cert C549NLI798.ctxC
      C549NLI798.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI798.c549Cert C549NLI798.ctxC
      C549NLI798.sStepC C549NLI798.preC C549NLI798.hstepC
      C549NLI798.c549Check
      (hpre610_of_preC C549NLI798.piLit C549NLI798.preC fun _ => rfl)
      C549NLI798.piSJet rfl (fun _ _ => rfl) ⟨(72194875827999 : Int), 999999999999⟩ ⟨(18048718957 : Int), 249999999⟩ ⟨(29539145311381 : Int), 499999999999⟩ ⟨(41635188749221 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI798.leaf_pos x hmem

/-- Leaf `799` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI799.ctxC.D := hx
  have hsrc : (pnodes ⟨(74797887970873 : Int), 999999999999⟩ ⟨(37398943985437 : Int), 499999999999⟩ ⟨(12308348153817 : Int), 199999999999⟩ ⟨(17207047664161 : Int), 199999999999⟩).map PNode6.src = C549NLI799.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI799.c549Cert C549NLI799.ctxC
      C549NLI799.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI799.c549Cert C549NLI799.ctxC
      C549NLI799.sStepC C549NLI799.preC C549NLI799.hstepC
      C549NLI799.c549Check
      (hpre610_of_preC C549NLI799.piLit C549NLI799.preC fun _ => rfl)
      C549NLI799.piSJet rfl (fun _ _ => rfl) ⟨(74797887970873 : Int), 999999999999⟩ ⟨(37398943985437 : Int), 499999999999⟩ ⟨(12308348153817 : Int), 199999999999⟩ ⟨(17207047664161 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI799.leaf_pos x hmem

/-- Leaf `800` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI800.ctxC.D := hx
  have hsrc : (pnodes ⟨(74570230892659 : Int), 999999999999⟩ ⟨(3728511544633 : Int), 49999999999⟩ ⟨(11754780924671 : Int), 199999999999⟩ ⟨(87561788504427 : Int), 999999999999⟩).map PNode6.src = C549NLI800.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI800.c549Cert C549NLI800.ctxC
      C549NLI800.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI800.c549Cert C549NLI800.ctxC
      C549NLI800.sStepC C549NLI800.preC C549NLI800.hstepC
      C549NLI800.c549Check
      (hpre610_of_preC C549NLI800.piLit C549NLI800.preC fun _ => rfl)
      C549NLI800.piSJet rfl (fun _ _ => rfl) ⟨(74570230892659 : Int), 999999999999⟩ ⟨(3728511544633 : Int), 49999999999⟩ ⟨(11754780924671 : Int), 199999999999⟩ ⟨(87561788504427 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI800.leaf_pos x hmem

/-- Leaf `801` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI801.ctxC.D := hx
  have hsrc : (pnodes ⟨(19093706691407 : Int), 249999999999⟩ ⟨(76374826765629 : Int), 999999999999⟩ ⟨(1206687231883 : Int), 19999999999⟩ ⟨(89587907320051 : Int), 999999999999⟩).map PNode6.src = C549NLI801.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI801.c549Cert C549NLI801.ctxC
      C549NLI801.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI801.c549Cert C549NLI801.ctxC
      C549NLI801.sStepC C549NLI801.preC C549NLI801.hstepC
      C549NLI801.c549Check
      (hpre610_of_preC C549NLI801.piLit C549NLI801.preC fun _ => rfl)
      C549NLI801.piSJet rfl (fun _ _ => rfl) ⟨(19093706691407 : Int), 249999999999⟩ ⟨(76374826765629 : Int), 999999999999⟩ ⟨(1206687231883 : Int), 19999999999⟩ ⟨(89587907320051 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI801.leaf_pos x hmem

/-- Leaf `802` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI802.ctxC.D := hx
  have hsrc : (pnodes ⟨(15550372230793 : Int), 249999999999⟩ ⟨(62201488923173 : Int), 999999999999⟩ ⟨(48985946816253 : Int), 999999999999⟩ ⟨(36532271565817 : Int), 499999999999⟩).map PNode6.src = C549NLI802.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI802.c549Cert C549NLI802.ctxC
      C549NLI802.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI802.c549Cert C549NLI802.ctxC
      C549NLI802.sStepC C549NLI802.preC C549NLI802.hstepC
      C549NLI802.c549Check
      (hpre610_of_preC C549NLI802.piLit C549NLI802.preC fun _ => rfl)
      C549NLI802.piSJet rfl (fun _ _ => rfl) ⟨(15550372230793 : Int), 249999999999⟩ ⟨(62201488923173 : Int), 999999999999⟩ ⟨(48985946816253 : Int), 999999999999⟩ ⟨(36532271565817 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI802.leaf_pos x hmem

/-- Leaf `803` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI803.ctxC.D := hx
  have hsrc : (pnodes ⟨(31450709921857 : Int), 499999999999⟩ ⟨(12580283968743 : Int), 199999999999⟩ ⟨(24681173326271 : Int), 499999999999⟩ ⟨(37001810664023 : Int), 499999999999⟩).map PNode6.src = C549NLI803.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI803.c549Cert C549NLI803.ctxC
      C549NLI803.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI803.c549Cert C549NLI803.ctxC
      C549NLI803.sStepC C549NLI803.preC C549NLI803.hstepC
      C549NLI803.c549Check
      (hpre610_of_preC C549NLI803.piLit C549NLI803.preC fun _ => rfl)
      C549NLI803.piSJet rfl (fun _ _ => rfl) ⟨(31450709921857 : Int), 499999999999⟩ ⟨(12580283968743 : Int), 199999999999⟩ ⟨(24681173326271 : Int), 499999999999⟩ ⟨(37001810664023 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI803.leaf_pos x hmem

/-- Leaf `804` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI804.ctxC.D := hx
  have hsrc : (pnodes ⟨(63661711707329 : Int), 999999999999⟩ ⟨(6366171170733 : Int), 99999999999⟩ ⟨(25169259328253 : Int), 499999999999⟩ ⟨(37321778543107 : Int), 499999999999⟩).map PNode6.src = C549NLI804.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI804.c549Cert C549NLI804.ctxC
      C549NLI804.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI804.c549Cert C549NLI804.ctxC
      C549NLI804.sStepC C549NLI804.preC C549NLI804.hstepC
      C549NLI804.c549Check
      (hpre610_of_preC C549NLI804.piLit C549NLI804.preC fun _ => rfl)
      C549NLI804.piSJet rfl (fun _ _ => rfl) ⟨(63661711707329 : Int), 999999999999⟩ ⟨(6366171170733 : Int), 99999999999⟩ ⟨(25169259328253 : Int), 499999999999⟩ ⟨(37321778543107 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI804.leaf_pos x hmem

/-- Leaf `805` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI805.ctxC.D := hx
  have hsrc : (pnodes ⟨(64583795355919 : Int), 999999999999⟩ ⟨(807297441949 : Int), 12499999999⟩ ⟨(637354510633 : Int), 12499999999⟩ ⟨(75778099098061 : Int), 999999999999⟩).map PNode6.src = C549NLI805.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI805.c549Cert C549NLI805.ctxC
      C549NLI805.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI805.c549Cert C549NLI805.ctxC
      C549NLI805.sStepC C549NLI805.preC C549NLI805.hstepC
      C549NLI805.c549Check
      (hpre610_of_preC C549NLI805.piLit C549NLI805.preC fun _ => rfl)
      C549NLI805.piSJet rfl (fun _ _ => rfl) ⟨(64583795355919 : Int), 999999999999⟩ ⟨(807297441949 : Int), 12499999999⟩ ⟨(637354510633 : Int), 12499999999⟩ ⟨(75778099098061 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI805.leaf_pos x hmem

/-- Leaf `806` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI806.ctxC.D := hx
  have hsrc : (pnodes ⟨(32366054186327 : Int), 499999999999⟩ ⟨(12946421674531 : Int), 199999999999⟩ ⟨(51464609463307 : Int), 999999999999⟩ ⟨(75709217942913 : Int), 999999999999⟩).map PNode6.src = C549NLI806.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI806.c549Cert C549NLI806.ctxC
      C549NLI806.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI806.c549Cert C549NLI806.ctxC
      C549NLI806.sStepC C549NLI806.preC C549NLI806.hstepC
      C549NLI806.c549Check
      (hpre610_of_preC C549NLI806.piLit C549NLI806.preC fun _ => rfl)
      C549NLI806.piSJet rfl (fun _ _ => rfl) ⟨(32366054186327 : Int), 499999999999⟩ ⟨(12946421674531 : Int), 199999999999⟩ ⟨(51464609463307 : Int), 999999999999⟩ ⟨(75709217942913 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI806.leaf_pos x hmem

/-- Leaf `807` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI807.ctxC.D := hx
  have hsrc : (pnodes ⟨(65665694949173 : Int), 999999999999⟩ ⟨(32832847474587 : Int), 499999999999⟩ ⟨(52093543026927 : Int), 999999999999⟩ ⟨(38439009356439 : Int), 499999999999⟩).map PNode6.src = C549NLI807.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI807.c549Cert C549NLI807.ctxC
      C549NLI807.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI807.c549Cert C549NLI807.ctxC
      C549NLI807.sStepC C549NLI807.preC C549NLI807.hstepC
      C549NLI807.c549Check
      (hpre610_of_preC C549NLI807.piLit C549NLI807.preC fun _ => rfl)
      C549NLI807.piSJet rfl (fun _ _ => rfl) ⟨(65665694949173 : Int), 999999999999⟩ ⟨(32832847474587 : Int), 499999999999⟩ ⟨(52093543026927 : Int), 999999999999⟩ ⟨(38439009356439 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI807.leaf_pos x hmem

/-- Leaf `808` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI808.ctxC.D := hx
  have hsrc : (pnodes ⟨(66289291725187 : Int), 999999999999⟩ ⟨(16572322931297 : Int), 249999999999⟩ ⟨(1322477869237 : Int), 24999999999⟩ ⟨(1209320901917 : Int), 15624999999⟩).map PNode6.src = C549NLI808.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI808.c549Cert C549NLI808.ctxC
      C549NLI808.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI808.c549Cert C549NLI808.ctxC
      C549NLI808.sStepC C549NLI808.preC C549NLI808.hstepC
      C549NLI808.c549Check
      (hpre610_of_preC C549NLI808.piLit C549NLI808.preC fun _ => rfl)
      C549NLI808.piSJet rfl (fun _ _ => rfl) ⟨(66289291725187 : Int), 999999999999⟩ ⟨(16572322931297 : Int), 249999999999⟩ ⟨(1322477869237 : Int), 24999999999⟩ ⟨(1209320901917 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI808.leaf_pos x hmem

/-- Leaf `809` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI809.ctxC.D := hx
  have hsrc : (pnodes ⟨(6742920381547 : Int), 99999999999⟩ ⟨(67429203815471 : Int), 999999999999⟩ ⟨(53778773948981 : Int), 999999999999⟩ ⟨(15749588600241 : Int), 199999999999⟩).map PNode6.src = C549NLI809.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI809.c549Cert C549NLI809.ctxC
      C549NLI809.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI809.c549Cert C549NLI809.ctxC
      C549NLI809.sStepC C549NLI809.preC C549NLI809.hstepC
      C549NLI809.c549Check
      (hpre610_of_preC C549NLI809.piLit C549NLI809.preC fun _ => rfl)
      C549NLI809.piSJet rfl (fun _ _ => rfl) ⟨(6742920381547 : Int), 99999999999⟩ ⟨(67429203815471 : Int), 999999999999⟩ ⟨(53778773948981 : Int), 999999999999⟩ ⟨(15749588600241 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI809.leaf_pos x hmem

/-- Leaf `810` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI810.ctxC.D := hx
  have hsrc : (pnodes ⟨(62929112277831 : Int), 999999999999⟩ ⟨(7866139034729 : Int), 124999999999⟩ ⟨(49357516258097 : Int), 999999999999⟩ ⟨(2314184760651 : Int), 31249999999⟩).map PNode6.src = C549NLI810.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI810.c549Cert C549NLI810.ctxC
      C549NLI810.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI810.c549Cert C549NLI810.ctxC
      C549NLI810.sStepC C549NLI810.preC C549NLI810.hstepC
      C549NLI810.c549Check
      (hpre610_of_preC C549NLI810.piLit C549NLI810.preC fun _ => rfl)
      C549NLI810.piSJet rfl (fun _ _ => rfl) ⟨(62929112277831 : Int), 999999999999⟩ ⟨(7866139034729 : Int), 124999999999⟩ ⟨(49357516258097 : Int), 999999999999⟩ ⟨(2314184760651 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI810.leaf_pos x hmem

/-- Leaf `811` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI811.ctxC.D := hx
  have hsrc : (pnodes ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(6334123665983 : Int), 124999999999⟩ ⟨(14265709632167 : Int), 199999999999⟩).map PNode6.src = C549NLI811.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI811.c549Cert C549NLI811.ctxC
      C549NLI811.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI811.c549Cert C549NLI811.ctxC
      C549NLI811.sStepC C549NLI811.preC C549NLI811.hstepC
      C549NLI811.c549Check
      (hpre610_of_preC C549NLI811.piLit C549NLI811.preC fun _ => rfl)
      C549NLI811.piSJet rfl (fun _ _ => rfl) ⟨(61868867898783 : Int), 999999999999⟩ ⟨(1933402121837 : Int), 31249999999⟩ ⟨(6334123665983 : Int), 124999999999⟩ ⟨(14265709632167 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI811.leaf_pos x hmem

/-- Leaf `812` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI812.ctxC.D := hx
  have hsrc : (pnodes ⟨(64826819922467 : Int), 999999999999⟩ ⟨(16206704980617 : Int), 249999999999⟩ ⟨(13406116675623 : Int), 249999999999⟩ ⟨(74360269858261 : Int), 999999999999⟩).map PNode6.src = C549NLI812.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI812.c549Cert C549NLI812.ctxC
      C549NLI812.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI812.c549Cert C549NLI812.ctxC
      C549NLI812.sStepC C549NLI812.preC C549NLI812.hstepC
      C549NLI812.c549Check
      (hpre610_of_preC C549NLI812.piLit C549NLI812.preC fun _ => rfl)
      C549NLI812.piSJet rfl (fun _ _ => rfl) ⟨(64826819922467 : Int), 999999999999⟩ ⟨(16206704980617 : Int), 249999999999⟩ ⟨(13406116675623 : Int), 249999999999⟩ ⟨(74360269858261 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI812.leaf_pos x hmem

/-- Leaf `813` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI813.ctxC.D := hx
  have hsrc : (pnodes ⟨(64624248182523 : Int), 999999999999⟩ ⟨(16156062045631 : Int), 249999999999⟩ ⟨(25490673090461 : Int), 499999999999⟩ ⟨(948146979631 : Int), 12499999999⟩).map PNode6.src = C549NLI813.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI813.c549Cert C549NLI813.ctxC
      C549NLI813.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI813.c549Cert C549NLI813.ctxC
      C549NLI813.sStepC C549NLI813.preC C549NLI813.hstepC
      C549NLI813.c549Check
      (hpre610_of_preC C549NLI813.piLit C549NLI813.preC fun _ => rfl)
      C549NLI813.piSJet rfl (fun _ _ => rfl) ⟨(64624248182523 : Int), 999999999999⟩ ⟨(16156062045631 : Int), 249999999999⟩ ⟨(25490673090461 : Int), 499999999999⟩ ⟨(948146979631 : Int), 12499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI813.leaf_pos x hmem

/-- Leaf `814` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI814.ctxC.D := hx
  have hsrc : (pnodes ⟨(8169968768147 : Int), 124999999999⟩ ⟨(65359750145177 : Int), 999999999999⟩ ⟨(1606220700651 : Int), 31249999999⟩ ⟨(15364804275147 : Int), 199999999999⟩).map PNode6.src = C549NLI814.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI814.c549Cert C549NLI814.ctxC
      C549NLI814.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI814.c549Cert C549NLI814.ctxC
      C549NLI814.sStepC C549NLI814.preC C549NLI814.hstepC
      C549NLI814.c549Check
      (hpre610_of_preC C549NLI814.piLit C549NLI814.preC fun _ => rfl)
      C549NLI814.piSJet rfl (fun _ _ => rfl) ⟨(8169968768147 : Int), 124999999999⟩ ⟨(65359750145177 : Int), 999999999999⟩ ⟨(1606220700651 : Int), 31249999999⟩ ⟨(15364804275147 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI814.leaf_pos x hmem

/-- Leaf `815` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI815.ctxC.D := hx
  have hsrc : (pnodes ⟨(65639157059161 : Int), 999999999999⟩ ⟨(32819578529581 : Int), 499999999999⟩ ⟨(52026609707503 : Int), 999999999999⟩ ⟨(38439009356439 : Int), 499999999999⟩).map PNode6.src = C549NLI815.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI815.c549Cert C549NLI815.ctxC
      C549NLI815.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI815.c549Cert C549NLI815.ctxC
      C549NLI815.sStepC C549NLI815.preC C549NLI815.hstepC
      C549NLI815.c549Check
      (hpre610_of_preC C549NLI815.piLit C549NLI815.preC fun _ => rfl)
      C549NLI815.piSJet rfl (fun _ _ => rfl) ⟨(65639157059161 : Int), 999999999999⟩ ⟨(32819578529581 : Int), 499999999999⟩ ⟨(52026609707503 : Int), 999999999999⟩ ⟨(38439009356439 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI815.leaf_pos x hmem

/-- Leaf `816` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI816.ctxC.D := hx
  have hsrc : (pnodes ⟨(66389660181699 : Int), 999999999999⟩ ⟨(663896601817 : Int), 9999999999⟩ ⟨(10486063145207 : Int), 199999999999⟩ ⟨(9735755581033 : Int), 124999999999⟩).map PNode6.src = C549NLI816.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI816.c549Cert C549NLI816.ctxC
      C549NLI816.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI816.c549Cert C549NLI816.ctxC
      C549NLI816.sStepC C549NLI816.preC C549NLI816.hstepC
      C549NLI816.c549Check
      (hpre610_of_preC C549NLI816.piLit C549NLI816.preC fun _ => rfl)
      C549NLI816.piSJet rfl (fun _ _ => rfl) ⟨(66389660181699 : Int), 999999999999⟩ ⟨(663896601817 : Int), 9999999999⟩ ⟨(10486063145207 : Int), 199999999999⟩ ⟨(9735755581033 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI816.leaf_pos x hmem

/-- Leaf `817` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI817.ctxC.D := hx
  have hsrc : (pnodes ⟨(67390434756033 : Int), 999999999999⟩ ⟨(33695217378017 : Int), 499999999999⟩ ⟨(13420373658857 : Int), 249999999999⟩ ⟨(15749588600241 : Int), 199999999999⟩).map PNode6.src = C549NLI817.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI817.c549Cert C549NLI817.ctxC
      C549NLI817.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI817.c549Cert C549NLI817.ctxC
      C549NLI817.sStepC C549NLI817.preC C549NLI817.hstepC
      C549NLI817.c549Check
      (hpre610_of_preC C549NLI817.piLit C549NLI817.preC fun _ => rfl)
      C549NLI817.piSJet rfl (fun _ _ => rfl) ⟨(67390434756033 : Int), 999999999999⟩ ⟨(33695217378017 : Int), 499999999999⟩ ⟨(13420373658857 : Int), 249999999999⟩ ⟨(15749588600241 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI817.leaf_pos x hmem

/-- Leaf `818` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI818.ctxC.D := hx
  have hsrc : (pnodes ⟨(4273251186937 : Int), 62499999999⟩ ⟨(68372018990993 : Int), 999999999999⟩ ⟨(54366429474027 : Int), 999999999999⟩ ⟨(79960973656247 : Int), 999999999999⟩).map PNode6.src = C549NLI818.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI818.c549Cert C549NLI818.ctxC
      C549NLI818.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI818.c549Cert C549NLI818.ctxC
      C549NLI818.sStepC C549NLI818.preC C549NLI818.hstepC
      C549NLI818.c549Check
      (hpre610_of_preC C549NLI818.piLit C549NLI818.preC fun _ => rfl)
      C549NLI818.piSJet rfl (fun _ _ => rfl) ⟨(4273251186937 : Int), 62499999999⟩ ⟨(68372018990993 : Int), 999999999999⟩ ⟨(54366429474027 : Int), 999999999999⟩ ⟨(79960973656247 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI818.leaf_pos x hmem

/-- Leaf `819` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI819.ctxC.D := hx
  have hsrc : (pnodes ⟨(68812126778999 : Int), 999999999999⟩ ⟨(68812126779 : Int), 999999999⟩ ⟨(27562919655023 : Int), 499999999999⟩ ⟨(80195756895619 : Int), 999999999999⟩).map PNode6.src = C549NLI819.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI819.c549Cert C549NLI819.ctxC
      C549NLI819.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI819.c549Cert C549NLI819.ctxC
      C549NLI819.sStepC C549NLI819.preC C549NLI819.hstepC
      C549NLI819.c549Check
      (hpre610_of_preC C549NLI819.piLit C549NLI819.preC fun _ => rfl)
      C549NLI819.piSJet rfl (fun _ _ => rfl) ⟨(68812126778999 : Int), 999999999999⟩ ⟨(68812126779 : Int), 999999999⟩ ⟨(27562919655023 : Int), 499999999999⟩ ⟨(80195756895619 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI819.leaf_pos x hmem

/-- Leaf `820` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI820.ctxC.D := hx
  have hsrc : (pnodes ⟨(69853046861 : Int), 999999999⟩ ⟨(69853046861001 : Int), 999999999999⟩ ⟨(55883489051971 : Int), 999999999999⟩ ⟨(5091326863413 : Int), 62499999999⟩).map PNode6.src = C549NLI820.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI820.c549Cert C549NLI820.ctxC
      C549NLI820.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI820.c549Cert C549NLI820.ctxC
      C549NLI820.sStepC C549NLI820.preC C549NLI820.hstepC
      C549NLI820.c549Check
      (hpre610_of_preC C549NLI820.piLit C549NLI820.preC fun _ => rfl)
      C549NLI820.piSJet rfl (fun _ _ => rfl) ⟨(69853046861 : Int), 999999999⟩ ⟨(69853046861001 : Int), 999999999999⟩ ⟨(55883489051971 : Int), 999999999999⟩ ⟨(5091326863413 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI820.leaf_pos x hmem

/-- Leaf `821` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI821.ctxC.D := hx
  have hsrc : (pnodes ⟨(70271659592347 : Int), 999999999999⟩ ⟨(17567914898087 : Int), 249999999999⟩ ⟨(56421109925629 : Int), 999999999999⟩ ⟨(40904983310367 : Int), 499999999999⟩).map PNode6.src = C549NLI821.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI821.c549Cert C549NLI821.ctxC
      C549NLI821.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI821.c549Cert C549NLI821.ctxC
      C549NLI821.sStepC C549NLI821.preC C549NLI821.hstepC
      C549NLI821.c549Check
      (hpre610_of_preC C549NLI821.piLit C549NLI821.preC fun _ => rfl)
      C549NLI821.piSJet rfl (fun _ _ => rfl) ⟨(70271659592347 : Int), 999999999999⟩ ⟨(17567914898087 : Int), 249999999999⟩ ⟨(56421109925629 : Int), 999999999999⟩ ⟨(40904983310367 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI821.leaf_pos x hmem

/-- Leaf `822` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI822.ctxC.D := hx
  have hsrc : (pnodes ⟨(71563233883649 : Int), 999999999999⟩ ⟨(1431264677673 : Int), 19999999999⟩ ⟨(2300066417351 : Int), 39999999999⟩ ⟨(83283563415183 : Int), 999999999999⟩).map PNode6.src = C549NLI822.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI822.c549Cert C549NLI822.ctxC
      C549NLI822.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI822.c549Cert C549NLI822.ctxC
      C549NLI822.sStepC C549NLI822.preC C549NLI822.hstepC
      C549NLI822.c549Check
      (hpre610_of_preC C549NLI822.piLit C549NLI822.preC fun _ => rfl)
      C549NLI822.piSJet rfl (fun _ _ => rfl) ⟨(71563233883649 : Int), 999999999999⟩ ⟨(1431264677673 : Int), 19999999999⟩ ⟨(2300066417351 : Int), 39999999999⟩ ⟨(83283563415183 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI822.leaf_pos x hmem

/-- Leaf `823` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI823.ctxC.D := hx
  have hsrc : (pnodes ⟨(71632507254659 : Int), 999999999999⟩ ⟨(3581625362733 : Int), 49999999999⟩ ⟨(14471984088053 : Int), 249999999999⟩ ⟨(83134944614523 : Int), 999999999999⟩).map PNode6.src = C549NLI823.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI823.c549Cert C549NLI823.ctxC
      C549NLI823.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI823.c549Cert C549NLI823.ctxC
      C549NLI823.sStepC C549NLI823.preC C549NLI823.hstepC
      C549NLI823.c549Check
      (hpre610_of_preC C549NLI823.piLit C549NLI823.preC fun _ => rfl)
      C549NLI823.piSJet rfl (fun _ _ => rfl) ⟨(71632507254659 : Int), 999999999999⟩ ⟨(3581625362733 : Int), 49999999999⟩ ⟨(14471984088053 : Int), 249999999999⟩ ⟨(83134944614523 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI823.leaf_pos x hmem

/-- Leaf `824` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI824.ctxC.D := hx
  have hsrc : (pnodes ⟨(72872800056083 : Int), 999999999999⟩ ⟨(18218200014021 : Int), 249999999999⟩ ⟨(58848415720389 : Int), 999999999999⟩ ⟨(10575438778743 : Int), 124999999999⟩).map PNode6.src = C549NLI824.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI824.c549Cert C549NLI824.ctxC
      C549NLI824.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI824.c549Cert C549NLI824.ctxC
      C549NLI824.sStepC C549NLI824.preC C549NLI824.hstepC
      C549NLI824.c549Check
      (hpre610_of_preC C549NLI824.piLit C549NLI824.preC fun _ => rfl)
      C549NLI824.piSJet rfl (fun _ _ => rfl) ⟨(72872800056083 : Int), 999999999999⟩ ⟨(18218200014021 : Int), 249999999999⟩ ⟨(58848415720389 : Int), 999999999999⟩ ⟨(10575438778743 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI824.leaf_pos x hmem

/-- Leaf `825` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI825.ctxC.D := hx
  have hsrc : (pnodes ⟨(36610040135581 : Int), 499999999999⟩ ⟨(73220080271163 : Int), 999999999999⟩ ⟨(29657572805427 : Int), 499999999999⟩ ⟨(84876815509267 : Int), 999999999999⟩).map PNode6.src = C549NLI825.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI825.c549Cert C549NLI825.ctxC
      C549NLI825.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI825.c549Cert C549NLI825.ctxC
      C549NLI825.sStepC C549NLI825.preC C549NLI825.hstepC
      C549NLI825.c549Check
      (hpre610_of_preC C549NLI825.piLit C549NLI825.preC fun _ => rfl)
      C549NLI825.piSJet rfl (fun _ _ => rfl) ⟨(36610040135581 : Int), 499999999999⟩ ⟨(73220080271163 : Int), 999999999999⟩ ⟨(29657572805427 : Int), 499999999999⟩ ⟨(84876815509267 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI825.leaf_pos x hmem

/-- Leaf `826` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI826.ctxC.D := hx
  have hsrc : (pnodes ⟨(7469444414043 : Int), 99999999999⟩ ⟨(74694444140431 : Int), 999999999999⟩ ⟨(60563783792817 : Int), 999999999999⟩ ⟨(10818494049249 : Int), 124999999999⟩).map PNode6.src = C549NLI826.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI826.c549Cert C549NLI826.ctxC
      C549NLI826.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI826.c549Cert C549NLI826.ctxC
      C549NLI826.sStepC C549NLI826.preC C549NLI826.hstepC
      C549NLI826.c549Check
      (hpre610_of_preC C549NLI826.piLit C549NLI826.preC fun _ => rfl)
      C549NLI826.piSJet rfl (fun _ _ => rfl) ⟨(7469444414043 : Int), 99999999999⟩ ⟨(74694444140431 : Int), 999999999999⟩ ⟨(60563783792817 : Int), 999999999999⟩ ⟨(10818494049249 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI826.leaf_pos x hmem

/-- Leaf `827` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI827.ctxC.D := hx
  have hsrc : (pnodes ⟨(69867223077521 : Int), 999999999999⟩ ⟨(34933611538761 : Int), 499999999999⟩ ⟨(55881355752013 : Int), 999999999999⟩ ⟨(16297400774903 : Int), 199999999999⟩).map PNode6.src = C549NLI827.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI827.c549Cert C549NLI827.ctxC
      C549NLI827.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI827.c549Cert C549NLI827.ctxC
      C549NLI827.sStepC C549NLI827.preC C549NLI827.hstepC
      C549NLI827.c549Check
      (hpre610_of_preC C549NLI827.piLit C549NLI827.preC fun _ => rfl)
      C549NLI827.piSJet rfl (fun _ _ => rfl) ⟨(69867223077521 : Int), 999999999999⟩ ⟨(34933611538761 : Int), 499999999999⟩ ⟨(55881355752013 : Int), 999999999999⟩ ⟨(16297400774903 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI827.leaf_pos x hmem

/-- Leaf `828` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI828.ctxC.D := hx
  have hsrc : (pnodes ⟨(565686503263 : Int), 7999999999⟩ ⟨(17677703226969 : Int), 249999999999⟩ ⟨(11278226290701 : Int), 199999999999⟩ ⟨(16516753213121 : Int), 199999999999⟩).map PNode6.src = C549NLI828.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI828.c549Cert C549NLI828.ctxC
      C549NLI828.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI828.c549Cert C549NLI828.ctxC
      C549NLI828.sStepC C549NLI828.preC C549NLI828.hstepC
      C549NLI828.c549Check
      (hpre610_of_preC C549NLI828.piLit C549NLI828.preC fun _ => rfl)
      C549NLI828.piSJet rfl (fun _ _ => rfl) ⟨(565686503263 : Int), 7999999999⟩ ⟨(17677703226969 : Int), 249999999999⟩ ⟨(11278226290701 : Int), 199999999999⟩ ⟨(16516753213121 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI828.leaf_pos x hmem

/-- Leaf `829` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI829.ctxC.D := hx
  have hsrc : (pnodes ⟨(71590906220581 : Int), 999999999999⟩ ⟨(35795453110291 : Int), 499999999999⟩ ⟨(14374119283443 : Int), 249999999999⟩ ⟨(65105227813 : Int), 781249999⟩).map PNode6.src = C549NLI829.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI829.c549Cert C549NLI829.ctxC
      C549NLI829.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI829.c549Cert C549NLI829.ctxC
      C549NLI829.sStepC C549NLI829.preC C549NLI829.hstepC
      C549NLI829.c549Check
      (hpre610_of_preC C549NLI829.piLit C549NLI829.preC fun _ => rfl)
      C549NLI829.piSJet rfl (fun _ _ => rfl) ⟨(71590906220581 : Int), 999999999999⟩ ⟨(35795453110291 : Int), 499999999999⟩ ⟨(14374119283443 : Int), 249999999999⟩ ⟨(65105227813 : Int), 781249999⟩ hsrc
  rw [← hgen]
  exact C549NLI829.leaf_pos x hmem

/-- Leaf `830` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI830.ctxC.D := hx
  have hsrc : (pnodes ⟨(18177356110553 : Int), 249999999999⟩ ⟨(72709424442213 : Int), 999999999999⟩ ⟨(29170399883039 : Int), 499999999999⟩ ⟨(5292119689959 : Int), 62499999999⟩).map PNode6.src = C549NLI830.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI830.c549Cert C549NLI830.ctxC
      C549NLI830.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI830.c549Cert C549NLI830.ctxC
      C549NLI830.sStepC C549NLI830.preC C549NLI830.hstepC
      C549NLI830.c549Check
      (hpre610_of_preC C549NLI830.piLit C549NLI830.preC fun _ => rfl)
      C549NLI830.piSJet rfl (fun _ _ => rfl) ⟨(18177356110553 : Int), 249999999999⟩ ⟨(72709424442213 : Int), 999999999999⟩ ⟨(29170399883039 : Int), 499999999999⟩ ⟨(5292119689959 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI830.leaf_pos x hmem

/-- Leaf `831` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI831.ctxC.D := hx
  have hsrc : (pnodes ⟨(36429604318517 : Int), 499999999999⟩ ⟨(14571841727407 : Int), 199999999999⟩ ⟨(29407374173843 : Int), 499999999999⟩ ⟨(10575438778743 : Int), 124999999999⟩).map PNode6.src = C549NLI831.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI831.c549Cert C549NLI831.ctxC
      C549NLI831.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI831.c549Cert C549NLI831.ctxC
      C549NLI831.sStepC C549NLI831.preC C549NLI831.hstepC
      C549NLI831.c549Check
      (hpre610_of_preC C549NLI831.piLit C549NLI831.preC fun _ => rfl)
      C549NLI831.piSJet rfl (fun _ _ => rfl) ⟨(36429604318517 : Int), 499999999999⟩ ⟨(14571841727407 : Int), 199999999999⟩ ⟨(29407374173843 : Int), 499999999999⟩ ⟨(10575438778743 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI831.leaf_pos x hmem

/-- Leaf `832` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI832.ctxC.D := hx
  have hsrc : (pnodes ⟨(295727047741 : Int), 3999999999⟩ ⟨(73931761935251 : Int), 999999999999⟩ ⟨(59570143100543 : Int), 999999999999⟩ ⟨(85925600938731 : Int), 999999999999⟩).map PNode6.src = C549NLI832.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI832.c549Cert C549NLI832.ctxC
      C549NLI832.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI832.c549Cert C549NLI832.ctxC
      C549NLI832.sStepC C549NLI832.preC C549NLI832.hstepC
      C549NLI832.c549Check
      (hpre610_of_preC C549NLI832.piLit C549NLI832.preC fun _ => rfl)
      C549NLI832.piSJet rfl (fun _ _ => rfl) ⟨(295727047741 : Int), 3999999999⟩ ⟨(73931761935251 : Int), 999999999999⟩ ⟨(59570143100543 : Int), 999999999999⟩ ⟨(85925600938731 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI832.leaf_pos x hmem

/-- Leaf `833` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI833.ctxC.D := hx
  have hsrc : (pnodes ⟨(37333961000173 : Int), 499999999999⟩ ⟨(74667922000347 : Int), 999999999999⟩ ⟨(30249169774173 : Int), 499999999999⟩ ⟨(10818494049249 : Int), 124999999999⟩).map PNode6.src = C549NLI833.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI833.c549Cert C549NLI833.ctxC
      C549NLI833.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI833.c549Cert C549NLI833.ctxC
      C549NLI833.sStepC C549NLI833.preC C549NLI833.hstepC
      C549NLI833.c549Check
      (hpre610_of_preC C549NLI833.piLit C549NLI833.preC fun _ => rfl)
      C549NLI833.piSJet rfl (fun _ _ => rfl) ⟨(37333961000173 : Int), 499999999999⟩ ⟨(74667922000347 : Int), 999999999999⟩ ⟨(30249169774173 : Int), 499999999999⟩ ⟨(10818494049249 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI833.leaf_pos x hmem

/-- Leaf `834` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI834.ctxC.D := hx
  have hsrc : (pnodes ⟨(7599705299017 : Int), 99999999999⟩ ⟨(75997052990171 : Int), 999999999999⟩ ⟨(30781286583421 : Int), 499999999999⟩ ⟨(5506088147259 : Int), 62499999999⟩).map PNode6.src = C549NLI834.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI834.c549Cert C549NLI834.ctxC
      C549NLI834.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI834.c549Cert C549NLI834.ctxC
      C549NLI834.sStepC C549NLI834.preC C549NLI834.hstepC
      C549NLI834.c549Check
      (hpre610_of_preC C549NLI834.piLit C549NLI834.preC fun _ => rfl)
      C549NLI834.piSJet rfl (fun _ _ => rfl) ⟨(7599705299017 : Int), 99999999999⟩ ⟨(75997052990171 : Int), 999999999999⟩ ⟨(30781286583421 : Int), 499999999999⟩ ⟨(5506088147259 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI834.leaf_pos x hmem

/-- Leaf `835` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI835.ctxC.D := hx
  have hsrc : (pnodes ⟨(33143379999519 : Int), 499999999999⟩ ⟨(66286759999039 : Int), 999999999999⟩ ⟨(429291268181 : Int), 7999999999⟩ ⟨(19216403048093 : Int), 249999999999⟩).map PNode6.src = C549NLI835.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI835.c549Cert C549NLI835.ctxC
      C549NLI835.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI835.c549Cert C549NLI835.ctxC
      C549NLI835.sStepC C549NLI835.preC C549NLI835.hstepC
      C549NLI835.c549Check
      (hpre610_of_preC C549NLI835.piLit C549NLI835.preC fun _ => rfl)
      C549NLI835.piSJet rfl (fun _ _ => rfl) ⟨(33143379999519 : Int), 499999999999⟩ ⟨(66286759999039 : Int), 999999999999⟩ ⟨(429291268181 : Int), 7999999999⟩ ⟨(19216403048093 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI835.leaf_pos x hmem

/-- Leaf `836` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI836.ctxC.D := hx
  have hsrc : (pnodes ⟨(13464655459459 : Int), 199999999999⟩ ⟨(4207704831081 : Int), 62499999999⟩ ⟨(5440848492281 : Int), 99999999999⟩ ⟨(78131709955059 : Int), 999999999999⟩).map PNode6.src = C549NLI836.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI836.c549Cert C549NLI836.ctxC
      C549NLI836.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI836.c549Cert C549NLI836.ctxC
      C549NLI836.sStepC C549NLI836.preC C549NLI836.hstepC
      C549NLI836.c549Check
      (hpre610_of_preC C549NLI836.piLit C549NLI836.preC fun _ => rfl)
      C549NLI836.piSJet rfl (fun _ _ => rfl) ⟨(13464655459459 : Int), 199999999999⟩ ⟨(4207704831081 : Int), 62499999999⟩ ⟨(5440848492281 : Int), 99999999999⟩ ⟨(78131709955059 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI836.leaf_pos x hmem

/-- Leaf `837` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI837.ctxC.D := hx
  have hsrc : (pnodes ⟨(68585152995969 : Int), 999999999999⟩ ⟨(6858515299597 : Int), 99999999999⟩ ⟨(6748268538301 : Int), 124999999999⟩ ⟨(80581277068557 : Int), 999999999999⟩).map PNode6.src = C549NLI837.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI837.c549Cert C549NLI837.ctxC
      C549NLI837.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI837.c549Cert C549NLI837.ctxC
      C549NLI837.sStepC C549NLI837.preC C549NLI837.hstepC
      C549NLI837.c549Check
      (hpre610_of_preC C549NLI837.piLit C549NLI837.preC fun _ => rfl)
      C549NLI837.piSJet rfl (fun _ _ => rfl) ⟨(68585152995969 : Int), 999999999999⟩ ⟨(6858515299597 : Int), 99999999999⟩ ⟨(6748268538301 : Int), 124999999999⟩ ⟨(80581277068557 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI837.leaf_pos x hmem

/-- Leaf `838` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI838.ctxC.D := hx
  have hsrc : (pnodes ⟨(34738370793789 : Int), 499999999999⟩ ⟨(69476741587579 : Int), 999999999999⟩ ⟨(27437335192421 : Int), 499999999999⟩ ⟨(81503409704191 : Int), 999999999999⟩).map PNode6.src = C549NLI838.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI838.c549Cert C549NLI838.ctxC
      C549NLI838.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI838.c549Cert C549NLI838.ctxC
      C549NLI838.sStepC C549NLI838.preC C549NLI838.hstepC
      C549NLI838.c549Check
      (hpre610_of_preC C549NLI838.piLit C549NLI838.preC fun _ => rfl)
      C549NLI838.piSJet rfl (fun _ _ => rfl) ⟨(34738370793789 : Int), 499999999999⟩ ⟨(69476741587579 : Int), 999999999999⟩ ⟨(27437335192421 : Int), 499999999999⟩ ⟨(81503409704191 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI838.leaf_pos x hmem

/-- Leaf `839` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI839.ctxC.D := hx
  have hsrc : (pnodes ⟨(71322218626399 : Int), 999999999999⟩ ⟨(89152773283 : Int), 1249999999⟩ ⟨(442001236753 : Int), 7812499999⟩ ⟨(83503628969651 : Int), 999999999999⟩).map PNode6.src = C549NLI839.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI839.c549Cert C549NLI839.ctxC
      C549NLI839.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI839.c549Cert C549NLI839.ctxC
      C549NLI839.sStepC C549NLI839.preC C549NLI839.hstepC
      C549NLI839.c549Check
      (hpre610_of_preC C549NLI839.piLit C549NLI839.preC fun _ => rfl)
      C549NLI839.piSJet rfl (fun _ _ => rfl) ⟨(71322218626399 : Int), 999999999999⟩ ⟨(89152773283 : Int), 1249999999⟩ ⟨(442001236753 : Int), 7812499999⟩ ⟨(83503628969651 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI839.leaf_pos x hmem

/-- Leaf `840` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI840.ctxC.D := hx
  have hsrc : (pnodes ⟨(67452549504463 : Int), 999999999999⟩ ⟨(4215784344029 : Int), 62499999999⟩ ⟨(1703853307249 : Int), 31249999999⟩ ⟨(19568632410151 : Int), 249999999999⟩).map PNode6.src = C549NLI840.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI840.c549Cert C549NLI840.ctxC
      C549NLI840.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI840.c549Cert C549NLI840.ctxC
      C549NLI840.sStepC C549NLI840.preC C549NLI840.hstepC
      C549NLI840.c549Check
      (hpre610_of_preC C549NLI840.piLit C549NLI840.preC fun _ => rfl)
      C549NLI840.piSJet rfl (fun _ _ => rfl) ⟨(67452549504463 : Int), 999999999999⟩ ⟨(4215784344029 : Int), 62499999999⟩ ⟨(1703853307249 : Int), 31249999999⟩ ⟨(19568632410151 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI840.leaf_pos x hmem

/-- Leaf `841` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI841.ctxC.D := hx
  have hsrc : (pnodes ⟨(13666265772429 : Int), 199999999999⟩ ⟨(34165664431073 : Int), 499999999999⟩ ⟨(11016010463283 : Int), 199999999999⟩ ⟨(3970053162413 : Int), 49999999999⟩).map PNode6.src = C549NLI841.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI841.c549Cert C549NLI841.ctxC
      C549NLI841.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI841.c549Cert C549NLI841.ctxC
      C549NLI841.sStepC C549NLI841.preC C549NLI841.hstepC
      C549NLI841.c549Check
      (hpre610_of_preC C549NLI841.piLit C549NLI841.preC fun _ => rfl)
      C549NLI841.piSJet rfl (fun _ _ => rfl) ⟨(13666265772429 : Int), 199999999999⟩ ⟨(34165664431073 : Int), 499999999999⟩ ⟨(11016010463283 : Int), 199999999999⟩ ⟨(3970053162413 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI841.leaf_pos x hmem

/-- Leaf `842` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI842.ctxC.D := hx
  have hsrc : (pnodes ⟨(69894906505079 : Int), 999999999999⟩ ⟨(1747372662627 : Int), 24999999999⟩ ⟨(13753530877001 : Int), 249999999999⟩ ⟨(82122117150947 : Int), 999999999999⟩).map PNode6.src = C549NLI842.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI842.c549Cert C549NLI842.ctxC
      C549NLI842.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI842.c549Cert C549NLI842.ctxC
      C549NLI842.sStepC C549NLI842.preC C549NLI842.hstepC
      C549NLI842.c549Check
      (hpre610_of_preC C549NLI842.piLit C549NLI842.preC fun _ => rfl)
      C549NLI842.piSJet rfl (fun _ _ => rfl) ⟨(69894906505079 : Int), 999999999999⟩ ⟨(1747372662627 : Int), 24999999999⟩ ⟨(13753530877001 : Int), 249999999999⟩ ⟨(82122117150947 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI842.leaf_pos x hmem

/-- Leaf `843` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI843.ctxC.D := hx
  have hsrc : (pnodes ⟨(70782304584979 : Int), 999999999999⟩ ⟨(3539115229249 : Int), 49999999999⟩ ⟨(3493934765389 : Int), 62499999999⟩ ⟨(41518456039617 : Int), 499999999999⟩).map PNode6.src = C549NLI843.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI843.c549Cert C549NLI843.ctxC
      C549NLI843.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI843.c549Cert C549NLI843.ctxC
      C549NLI843.sStepC C549NLI843.preC C549NLI843.hstepC
      C549NLI843.c549Check
      (hpre610_of_preC C549NLI843.piLit C549NLI843.preC fun _ => rfl)
      C549NLI843.piSJet rfl (fun _ _ => rfl) ⟨(70782304584979 : Int), 999999999999⟩ ⟨(3539115229249 : Int), 49999999999⟩ ⟨(3493934765389 : Int), 62499999999⟩ ⟨(41518456039617 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI843.leaf_pos x hmem

/-- Leaf `844` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI844.ctxC.D := hx
  have hsrc : (pnodes ⟨(36402834990897 : Int), 499999999999⟩ ⟨(14561133996359 : Int), 199999999999⟩ ⟨(57771443010203 : Int), 999999999999⟩ ⟨(85227880036493 : Int), 999999999999⟩).map PNode6.src = C549NLI844.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI844.c549Cert C549NLI844.ctxC
      C549NLI844.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI844.c549Cert C549NLI844.ctxC
      C549NLI844.sStepC C549NLI844.preC C549NLI844.hstepC
      C549NLI844.c549Check
      (hpre610_of_preC C549NLI844.piLit C549NLI844.preC fun _ => rfl)
      C549NLI844.piSJet rfl (fun _ _ => rfl) ⟨(36402834990897 : Int), 499999999999⟩ ⟨(14561133996359 : Int), 199999999999⟩ ⟨(57771443010203 : Int), 999999999999⟩ ⟨(85227880036493 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI844.leaf_pos x hmem

/-- Leaf `845` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI845.ctxC.D := hx
  have hsrc : (pnodes ⟨(74162528573989 : Int), 999999999999⟩ ⟨(7416252857399 : Int), 99999999999⟩ ⟨(14775563103067 : Int), 249999999999⟩ ⟨(8664343627057 : Int), 99999999999⟩).map PNode6.src = C549NLI845.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI845.c549Cert C549NLI845.ctxC
      C549NLI845.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI845.c549Cert C549NLI845.ctxC
      C549NLI845.sStepC C549NLI845.preC C549NLI845.hstepC
      C549NLI845.c549Check
      (hpre610_of_preC C549NLI845.piLit C549NLI845.preC fun _ => rfl)
      C549NLI845.piSJet rfl (fun _ _ => rfl) ⟨(74162528573989 : Int), 999999999999⟩ ⟨(7416252857399 : Int), 99999999999⟩ ⟨(14775563103067 : Int), 249999999999⟩ ⟨(8664343627057 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI845.leaf_pos x hmem

/-- Leaf `846` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI846.ctxC.D := hx
  have hsrc : (pnodes ⟨(37975367223323 : Int), 499999999999⟩ ⟨(75950734446647 : Int), 999999999999⟩ ⟨(30346401178377 : Int), 499999999999⟩ ⟨(88619477927 : Int), 999999999⟩).map PNode6.src = C549NLI846.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI846.c549Cert C549NLI846.ctxC
      C549NLI846.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI846.c549Cert C549NLI846.ctxC
      C549NLI846.sStepC C549NLI846.preC C549NLI846.hstepC
      C549NLI846.c549Check
      (hpre610_of_preC C549NLI846.piLit C549NLI846.preC fun _ => rfl)
      C549NLI846.piSJet rfl (fun _ _ => rfl) ⟨(37975367223323 : Int), 499999999999⟩ ⟨(75950734446647 : Int), 999999999999⟩ ⟨(30346401178377 : Int), 499999999999⟩ ⟨(88619477927 : Int), 999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI846.leaf_pos x hmem

/-- Leaf `847` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI847.ctxC.D := hx
  have hsrc : (pnodes ⟨(77080234688723 : Int), 999999999999⟩ ⟨(19270058672181 : Int), 249999999999⟩ ⟨(7736479950759 : Int), 124999999999⟩ ⟨(89733635552749 : Int), 999999999999⟩).map PNode6.src = C549NLI847.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI847.c549Cert C549NLI847.ctxC
      C549NLI847.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI847.c549Cert C549NLI847.ctxC
      C549NLI847.sStepC C549NLI847.preC C549NLI847.hstepC
      C549NLI847.c549Check
      (hpre610_of_preC C549NLI847.piLit C549NLI847.preC fun _ => rfl)
      C549NLI847.piSJet rfl (fun _ _ => rfl) ⟨(77080234688723 : Int), 999999999999⟩ ⟨(19270058672181 : Int), 249999999999⟩ ⟨(7736479950759 : Int), 124999999999⟩ ⟨(89733635552749 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI847.leaf_pos x hmem

/-- Leaf `848` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI848.ctxC.D := hx
  have hsrc : (pnodes ⟨(19755830668873 : Int), 249999999999⟩ ⟨(79023322675493 : Int), 999999999999⟩ ⟨(3977459944251 : Int), 62499999999⟩ ⟨(91866223530039 : Int), 999999999999⟩).map PNode6.src = C549NLI848.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI848.c549Cert C549NLI848.ctxC
      C549NLI848.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI848.c549Cert C549NLI848.ctxC
      C549NLI848.sStepC C549NLI848.preC C549NLI848.hstepC
      C549NLI848.c549Check
      (hpre610_of_preC C549NLI848.piLit C549NLI848.preC fun _ => rfl)
      C549NLI848.piSJet rfl (fun _ _ => rfl) ⟨(19755830668873 : Int), 249999999999⟩ ⟨(79023322675493 : Int), 999999999999⟩ ⟨(3977459944251 : Int), 62499999999⟩ ⟨(91866223530039 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI848.leaf_pos x hmem

/-- Leaf `849` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI849.ctxC.D := hx
  have hsrc : (pnodes ⟨(75526786913167 : Int), 999999999999⟩ ⟨(4720424182073 : Int), 62499999999⟩ ⟨(60192774169979 : Int), 999999999999⟩ ⟨(882350328417 : Int), 9999999999⟩).map PNode6.src = C549NLI849.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI849.c549Cert C549NLI849.ctxC
      C549NLI849.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI849.c549Cert C549NLI849.ctxC
      C549NLI849.sStepC C549NLI849.preC C549NLI849.hstepC
      C549NLI849.c549Check
      (hpre610_of_preC C549NLI849.piLit C549NLI849.preC fun _ => rfl)
      C549NLI849.piSJet rfl (fun _ _ => rfl) ⟨(75526786913167 : Int), 999999999999⟩ ⟨(4720424182073 : Int), 62499999999⟩ ⟨(60192774169979 : Int), 999999999999⟩ ⟨(882350328417 : Int), 9999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI849.leaf_pos x hmem

/-- Leaf `850` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI850.ctxC.D := hx
  have hsrc : (pnodes ⟨(77559920755693 : Int), 999999999999⟩ ⟨(38779960377847 : Int), 499999999999⟩ ⟨(7756030157493 : Int), 124999999999⟩ ⟨(18089884877253 : Int), 199999999999⟩).map PNode6.src = C549NLI850.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI850.c549Cert C549NLI850.ctxC
      C549NLI850.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI850.c549Cert C549NLI850.ctxC
      C549NLI850.sStepC C549NLI850.preC C549NLI850.hstepC
      C549NLI850.c549Check
      (hpre610_of_preC C549NLI850.piLit C549NLI850.preC fun _ => rfl)
      C549NLI850.piSJet rfl (fun _ _ => rfl) ⟨(77559920755693 : Int), 999999999999⟩ ⟨(38779960377847 : Int), 499999999999⟩ ⟨(7756030157493 : Int), 124999999999⟩ ⟨(18089884877253 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI850.leaf_pos x hmem

/-- Leaf `851` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI851.ctxC.D := hx
  have hsrc : (pnodes ⟨(19663432303889 : Int), 249999999999⟩ ⟨(78653729215557 : Int), 999999999999⟩ ⟨(31594176511753 : Int), 499999999999⟩ ⟨(22885653640989 : Int), 249999999999⟩).map PNode6.src = C549NLI851.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI851.c549Cert C549NLI851.ctxC
      C549NLI851.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI851.c549Cert C549NLI851.ctxC
      C549NLI851.sStepC C549NLI851.preC C549NLI851.hstepC
      C549NLI851.c549Check
      (hpre610_of_preC C549NLI851.piLit C549NLI851.preC fun _ => rfl)
      C549NLI851.piSJet rfl (fun _ _ => rfl) ⟨(19663432303889 : Int), 249999999999⟩ ⟨(78653729215557 : Int), 999999999999⟩ ⟨(31594176511753 : Int), 499999999999⟩ ⟨(22885653640989 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI851.leaf_pos x hmem

/-- Leaf `852` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI852.ctxC.D := hx
  have hsrc : (pnodes ⟨(40399823652547 : Int), 499999999999⟩ ⟨(16159929461019 : Int), 199999999999⟩ ⟨(6514943537393 : Int), 99999999999⟩ ⟨(23469018247087 : Int), 249999999999⟩).map PNode6.src = C549NLI852.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI852.c549Cert C549NLI852.ctxC
      C549NLI852.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI852.c549Cert C549NLI852.ctxC
      C549NLI852.sStepC C549NLI852.preC C549NLI852.hstepC
      C549NLI852.c549Check
      (hpre610_of_preC C549NLI852.piLit C549NLI852.preC fun _ => rfl)
      C549NLI852.piSJet rfl (fun _ _ => rfl) ⟨(40399823652547 : Int), 499999999999⟩ ⟨(16159929461019 : Int), 199999999999⟩ ⟨(6514943537393 : Int), 99999999999⟩ ⟨(23469018247087 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI852.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 113-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 113) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0101.leafB j).mem x) :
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
  | ⟨j + 113, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0101
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
