/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0000 — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not
patch by hand.

The shard's 147 G4 fleet leaves (`C549NLI0`..
`C549NLI146`, in `CoverTree1983.Shard0000.leafB` order):
each gets `0 < C549Align.F549cert x` on its leaf box via the
generic root alignment `AlignGen.sRoot_f_eq_F549cert_gen`
(every per-leaf input is `rfl`), and `shard_leaves` bundles the
family in the shape `CoverTree1983.Root.root_covers_full`
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`;
no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0000
import Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI0
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI2
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI3
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI4
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI5
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI6
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI7
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI8
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI9
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI10
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI11
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI12
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI13
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI14
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI15
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI16
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI17
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI18
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI19
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI20
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI21
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI22
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI23
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI24
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI25
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI26
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI27
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI28
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI29
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI30
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI31
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI32
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI33
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI34
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI35
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI36
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI37
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI38
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI39
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI40
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI41
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI42
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI43
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI44
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI45
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI46
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI47
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI48
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI49
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI50
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI51
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI52
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI53
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI54
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI55
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI56
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI57
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI58
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI59
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI60
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI61
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI62
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI63
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI64
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI65
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI66
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI67
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI68
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI69
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI70
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI71
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI72
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI73
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI74
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI75
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI76
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI77
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI78
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI79
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI80
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI81
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI82
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI83
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI84
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI85
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI86
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI87
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI88
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI89
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI90
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI91
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI92
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI93
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI94
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI95
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI96
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI97
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI98
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI99
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI100
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI101
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI102
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI103
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI104
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI105
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI106
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI107
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI108
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI109
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI110
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI111
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI112
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI113
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI114
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI115
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI116
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI117
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI118
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI119
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI120
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI121
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI122
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI123
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI124
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI125
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI126
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI127
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI128
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI129
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI130
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI131
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI132
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI133
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI134
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI135
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI136
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI137
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI138
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI139
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI140
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI141
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI142
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI143
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI144
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI145
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI146

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Shard0000

open Kepler.Text.TaylorSecond.NLI6.CoverTree1983
open Kepler.Text.TaylorSecond.NLI6.C549Align
open Kepler.Text.TaylorSecond.NLI6.C549G5.AlignGen

set_option autoImplicit false
/-- Leaf `0` (= `leafB 0`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf0 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 0).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI0.ctxC.D := hx
  have hsrc : (pnodes ⟨(13036728631751 : Int), 249999999999⟩ ⟨(10429382905401 : Int), 199999999999⟩ ⟨(42152357420627 : Int), 999999999999⟩ ⟨(60512644573321 : Int), 999999999999⟩).map PNode6.src = C549NLI0.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI0.c549Cert C549NLI0.ctxC
      C549NLI0.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI0.c549Cert C549NLI0.ctxC
      C549NLI0.sStepC C549NLI0.preC C549NLI0.hstepC
      C549NLI0.c549Check
      (hpre610_of_preC C549NLI0.piLit C549NLI0.preC fun _ => rfl)
      C549NLI0.piSJet rfl (fun _ _ => rfl) ⟨(13036728631751 : Int), 249999999999⟩ ⟨(10429382905401 : Int), 199999999999⟩ ⟨(42152357420627 : Int), 999999999999⟩ ⟨(60512644573321 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI0.leaf_pos x hmem

/-- Leaf `1` (= `leafB 1`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf1 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 1).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI1.ctxC.D := hx
  have hsrc : (pnodes ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩).map PNode6.src = C549NLI1.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI1.c549Cert C549NLI1.ctxC
      C549NLI1.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI1.c549Cert C549NLI1.ctxC
      C549NLI1.sStepC C549NLI1.preC C549NLI1.hstepC
      C549NLI1.c549Check
      (hpre610_of_preC C549NLI1.piLit C549NLI1.preC fun _ => rfl)
      C549NLI1.piSJet rfl (fun _ _ => rfl) ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI1.leaf_pos x hmem

/-- Leaf `2` (= `leafB 2`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf2 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 2).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI2.ctxC.D := hx
  have hsrc : (pnodes ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩).map PNode6.src = C549NLI2.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI2.c549Cert C549NLI2.ctxC
      C549NLI2.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI2.c549Cert C549NLI2.ctxC
      C549NLI2.sStepC C549NLI2.preC C549NLI2.hstepC
      C549NLI2.c549Check
      (hpre610_of_preC C549NLI2.piLit C549NLI2.preC fun _ => rfl)
      C549NLI2.piSJet rfl (fun _ _ => rfl) ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI2.leaf_pos x hmem

/-- Leaf `3` (= `leafB 3`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf3 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 3).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI3.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩).map PNode6.src = C549NLI3.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI3.c549Cert C549NLI3.ctxC
      C549NLI3.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI3.c549Cert C549NLI3.ctxC
      C549NLI3.sStepC C549NLI3.preC C549NLI3.hstepC
      C549NLI3.c549Check
      (hpre610_of_preC C549NLI3.piLit C549NLI3.preC fun _ => rfl)
      C549NLI3.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI3.leaf_pos x hmem

/-- Leaf `4` (= `leafB 4`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf4 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 4).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI4.ctxC.D := hx
  have hsrc : (pnodes ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(4355716354723 : Int), 99999999999⟩ ⟨(7768708604951 : Int), 124999999999⟩).map PNode6.src = C549NLI4.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI4.c549Cert C549NLI4.ctxC
      C549NLI4.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI4.c549Cert C549NLI4.ctxC
      C549NLI4.sStepC C549NLI4.preC C549NLI4.hstepC
      C549NLI4.c549Check
      (hpre610_of_preC C549NLI4.piLit C549NLI4.preC fun _ => rfl)
      C549NLI4.piSJet rfl (fun _ _ => rfl) ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(4355716354723 : Int), 99999999999⟩ ⟨(7768708604951 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI4.leaf_pos x hmem

/-- Leaf `5` (= `leafB 5`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf5 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 5).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI5.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩).map PNode6.src = C549NLI5.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI5.c549Cert C549NLI5.ctxC
      C549NLI5.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI5.c549Cert C549NLI5.ctxC
      C549NLI5.sStepC C549NLI5.preC C549NLI5.hstepC
      C549NLI5.c549Check
      (hpre610_of_preC C549NLI5.piLit C549NLI5.preC fun _ => rfl)
      C549NLI5.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI5.leaf_pos x hmem

/-- Leaf `6` (= `leafB 6`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf6 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 6).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI6.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩).map PNode6.src = C549NLI6.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI6.c549Cert C549NLI6.ctxC
      C549NLI6.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI6.c549Cert C549NLI6.ctxC
      C549NLI6.sStepC C549NLI6.preC C549NLI6.hstepC
      C549NLI6.c549Check
      (hpre610_of_preC C549NLI6.piLit C549NLI6.preC fun _ => rfl)
      C549NLI6.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI6.leaf_pos x hmem

/-- Leaf `7` (= `leafB 7`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf7 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 7).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI7.ctxC.D := hx
  have hsrc : (pnodes ⟨(57219003729613 : Int), 999999999999⟩ ⟨(28609501864807 : Int), 499999999999⟩ ⟨(46950142749761 : Int), 999999999999⟩ ⟨(2636273998323 : Int), 39999999999⟩).map PNode6.src = C549NLI7.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI7.c549Cert C549NLI7.ctxC
      C549NLI7.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI7.c549Cert C549NLI7.ctxC
      C549NLI7.sStepC C549NLI7.preC C549NLI7.hstepC
      C549NLI7.c549Check
      (hpre610_of_preC C549NLI7.piLit C549NLI7.preC fun _ => rfl)
      C549NLI7.piSJet rfl (fun _ _ => rfl) ⟨(57219003729613 : Int), 999999999999⟩ ⟨(28609501864807 : Int), 499999999999⟩ ⟨(46950142749761 : Int), 999999999999⟩ ⟨(2636273998323 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI7.leaf_pos x hmem

/-- Leaf `8` (= `leafB 8`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf8 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 8).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI8.ctxC.D := hx
  have hsrc : (pnodes ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩).map PNode6.src = C549NLI8.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI8.c549Cert C549NLI8.ctxC
      C549NLI8.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI8.c549Cert C549NLI8.ctxC
      C549NLI8.sStepC C549NLI8.preC C549NLI8.hstepC
      C549NLI8.c549Check
      (hpre610_of_preC C549NLI8.piLit C549NLI8.preC fun _ => rfl)
      C549NLI8.piSJet rfl (fun _ _ => rfl) ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI8.leaf_pos x hmem

/-- Leaf `9` (= `leafB 9`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf9 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 9).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI9.ctxC.D := hx
  have hsrc : (pnodes ⟨(55077563771693 : Int), 999999999999⟩ ⟨(27538781885847 : Int), 499999999999⟩ ⟨(22384313728721 : Int), 499999999999⟩ ⟨(995944665023 : Int), 15624999999⟩).map PNode6.src = C549NLI9.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI9.c549Cert C549NLI9.ctxC
      C549NLI9.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI9.c549Cert C549NLI9.ctxC
      C549NLI9.sStepC C549NLI9.preC C549NLI9.hstepC
      C549NLI9.c549Check
      (hpre610_of_preC C549NLI9.piLit C549NLI9.preC fun _ => rfl)
      C549NLI9.piSJet rfl (fun _ _ => rfl) ⟨(55077563771693 : Int), 999999999999⟩ ⟨(27538781885847 : Int), 499999999999⟩ ⟨(22384313728721 : Int), 499999999999⟩ ⟨(995944665023 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI9.leaf_pos x hmem

/-- Leaf `10` (= `leafB 10`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf10 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 10).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI10.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩).map PNode6.src = C549NLI10.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI10.c549Cert C549NLI10.ctxC
      C549NLI10.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI10.c549Cert C549NLI10.ctxC
      C549NLI10.sStepC C549NLI10.preC C549NLI10.hstepC
      C549NLI10.c549Check
      (hpre610_of_preC C549NLI10.piLit C549NLI10.preC fun _ => rfl)
      C549NLI10.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI10.leaf_pos x hmem

/-- Leaf `11` (= `leafB 11`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf11 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 11).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI11.ctxC.D := hx
  have hsrc : (pnodes ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46630620608739 : Int), 999999999999⟩ ⟨(65747154132177 : Int), 999999999999⟩).map PNode6.src = C549NLI11.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI11.c549Cert C549NLI11.ctxC
      C549NLI11.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI11.c549Cert C549NLI11.ctxC
      C549NLI11.sStepC C549NLI11.preC C549NLI11.hstepC
      C549NLI11.c549Check
      (hpre610_of_preC C549NLI11.piLit C549NLI11.preC fun _ => rfl)
      C549NLI11.piSJet rfl (fun _ _ => rfl) ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46630620608739 : Int), 999999999999⟩ ⟨(65747154132177 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI11.leaf_pos x hmem

/-- Leaf `12` (= `leafB 12`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf12 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 12).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI12.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩).map PNode6.src = C549NLI12.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI12.c549Cert C549NLI12.ctxC
      C549NLI12.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI12.c549Cert C549NLI12.ctxC
      C549NLI12.sStepC C549NLI12.preC C549NLI12.hstepC
      C549NLI12.c549Check
      (hpre610_of_preC C549NLI12.piLit C549NLI12.preC fun _ => rfl)
      C549NLI12.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI12.leaf_pos x hmem

/-- Leaf `13` (= `leafB 13`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf13 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 13).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI13.ctxC.D := hx
  have hsrc : (pnodes ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46649298550101 : Int), 999999999999⟩ ⟨(8216737871203 : Int), 124999999999⟩).map PNode6.src = C549NLI13.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI13.c549Cert C549NLI13.ctxC
      C549NLI13.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI13.c549Cert C549NLI13.ctxC
      C549NLI13.sStepC C549NLI13.preC C549NLI13.hstepC
      C549NLI13.c549Check
      (hpre610_of_preC C549NLI13.piLit C549NLI13.preC fun _ => rfl)
      C549NLI13.piSJet rfl (fun _ _ => rfl) ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46649298550101 : Int), 999999999999⟩ ⟨(8216737871203 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI13.leaf_pos x hmem

/-- Leaf `14` (= `leafB 14`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf14 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 14).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI14.ctxC.D := hx
  have hsrc : (pnodes ⟨(1819157490201 : Int), 31249999999⟩ ⟨(58213039686433 : Int), 999999999999⟩ ⟨(45830000877507 : Int), 999999999999⟩ ⟨(17097381010399 : Int), 249999999999⟩).map PNode6.src = C549NLI14.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI14.c549Cert C549NLI14.ctxC
      C549NLI14.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI14.c549Cert C549NLI14.ctxC
      C549NLI14.sStepC C549NLI14.preC C549NLI14.hstepC
      C549NLI14.c549Check
      (hpre610_of_preC C549NLI14.piLit C549NLI14.preC fun _ => rfl)
      C549NLI14.piSJet rfl (fun _ _ => rfl) ⟨(1819157490201 : Int), 31249999999⟩ ⟨(58213039686433 : Int), 999999999999⟩ ⟨(45830000877507 : Int), 999999999999⟩ ⟨(17097381010399 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI14.leaf_pos x hmem

/-- Leaf `15` (= `leafB 15`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf15 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 15).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI15.ctxC.D := hx
  have hsrc : (pnodes ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩).map PNode6.src = C549NLI15.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI15.c549Cert C549NLI15.ctxC
      C549NLI15.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI15.c549Cert C549NLI15.ctxC
      C549NLI15.sStepC C549NLI15.preC C549NLI15.hstepC
      C549NLI15.c549Check
      (hpre610_of_preC C549NLI15.piLit C549NLI15.preC fun _ => rfl)
      C549NLI15.piSJet rfl (fun _ _ => rfl) ⟨(13416184062021 : Int), 249999999999⟩ ⟨(10732947249617 : Int), 199999999999⟩ ⟨(43517830248579 : Int), 999999999999⟩ ⟨(31088608378347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI15.leaf_pos x hmem

/-- Leaf `16` (= `leafB 16`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf16 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 16).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI16.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩).map PNode6.src = C549NLI16.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI16.c549Cert C549NLI16.ctxC
      C549NLI16.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI16.c549Cert C549NLI16.ctxC
      C549NLI16.sStepC C549NLI16.preC C549NLI16.hstepC
      C549NLI16.c549Check
      (hpre610_of_preC C549NLI16.piLit C549NLI16.preC fun _ => rfl)
      C549NLI16.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI16.leaf_pos x hmem

/-- Leaf `17` (= `leafB 17`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf17 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 17).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI17.ctxC.D := hx
  have hsrc : (pnodes ⟨(55077563771693 : Int), 999999999999⟩ ⟨(27538781885847 : Int), 499999999999⟩ ⟨(22384313728721 : Int), 499999999999⟩ ⟨(995944665023 : Int), 15624999999⟩).map PNode6.src = C549NLI17.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI17.c549Cert C549NLI17.ctxC
      C549NLI17.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI17.c549Cert C549NLI17.ctxC
      C549NLI17.sStepC C549NLI17.preC C549NLI17.hstepC
      C549NLI17.c549Check
      (hpre610_of_preC C549NLI17.piLit C549NLI17.preC fun _ => rfl)
      C549NLI17.piSJet rfl (fun _ _ => rfl) ⟨(55077563771693 : Int), 999999999999⟩ ⟨(27538781885847 : Int), 499999999999⟩ ⟨(22384313728721 : Int), 499999999999⟩ ⟨(995944665023 : Int), 15624999999⟩ hsrc
  rw [← hgen]
  exact C549NLI17.leaf_pos x hmem

/-- Leaf `18` (= `leafB 18`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf18 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 18).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI18.ctxC.D := hx
  have hsrc : (pnodes ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46630620608739 : Int), 999999999999⟩ ⟨(65747154132177 : Int), 999999999999⟩).map PNode6.src = C549NLI18.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI18.c549Cert C549NLI18.ctxC
      C549NLI18.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI18.c549Cert C549NLI18.ctxC
      C549NLI18.sStepC C549NLI18.preC C549NLI18.hstepC
      C549NLI18.c549Check
      (hpre610_of_preC C549NLI18.piLit C549NLI18.preC fun _ => rfl)
      C549NLI18.piSJet rfl (fun _ _ => rfl) ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46630620608739 : Int), 999999999999⟩ ⟨(65747154132177 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI18.leaf_pos x hmem

/-- Leaf `19` (= `leafB 19`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf19 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 19).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI19.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩).map PNode6.src = C549NLI19.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI19.c549Cert C549NLI19.ctxC
      C549NLI19.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI19.c549Cert C549NLI19.ctxC
      C549NLI19.sStepC C549NLI19.preC C549NLI19.hstepC
      C549NLI19.c549Check
      (hpre610_of_preC C549NLI19.piLit C549NLI19.preC fun _ => rfl)
      C549NLI19.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(9033992134003 : Int), 199999999999⟩ ⟨(63965730284151 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI19.leaf_pos x hmem

/-- Leaf `20` (= `leafB 20`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf20 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 20).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI20.ctxC.D := hx
  have hsrc : (pnodes ⟨(57249444901503 : Int), 999999999999⟩ ⟨(447261288293 : Int), 7812499999⟩ ⟨(2936543747283 : Int), 62499999999⟩ ⟨(65935088178113 : Int), 999999999999⟩).map PNode6.src = C549NLI20.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI20.c549Cert C549NLI20.ctxC
      C549NLI20.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI20.c549Cert C549NLI20.ctxC
      C549NLI20.sStepC C549NLI20.preC C549NLI20.hstepC
      C549NLI20.c549Check
      (hpre610_of_preC C549NLI20.piLit C549NLI20.preC fun _ => rfl)
      C549NLI20.piSJet rfl (fun _ _ => rfl) ⟨(57249444901503 : Int), 999999999999⟩ ⟨(447261288293 : Int), 7812499999⟩ ⟨(2936543747283 : Int), 62499999999⟩ ⟨(65935088178113 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI20.leaf_pos x hmem

/-- Leaf `21` (= `leafB 21`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf21 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 21).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI21.ctxC.D := hx
  have hsrc : (pnodes ⟨(29040545552933 : Int), 499999999999⟩ ⟨(58081091105867 : Int), 999999999999⟩ ⟨(45548991848801 : Int), 999999999999⟩ ⟨(13670575159303 : Int), 199999999999⟩).map PNode6.src = C549NLI21.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI21.c549Cert C549NLI21.ctxC
      C549NLI21.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI21.c549Cert C549NLI21.ctxC
      C549NLI21.sStepC C549NLI21.preC C549NLI21.hstepC
      C549NLI21.c549Check
      (hpre610_of_preC C549NLI21.piLit C549NLI21.preC fun _ => rfl)
      C549NLI21.piSJet rfl (fun _ _ => rfl) ⟨(29040545552933 : Int), 499999999999⟩ ⟨(58081091105867 : Int), 999999999999⟩ ⟨(45548991848801 : Int), 999999999999⟩ ⟨(13670575159303 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI21.leaf_pos x hmem

/-- Leaf `22` (= `leafB 22`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf22 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 22).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI22.ctxC.D := hx
  have hsrc : (pnodes ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩).map PNode6.src = C549NLI22.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI22.c549Cert C549NLI22.ctxC
      C549NLI22.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI22.c549Cert C549NLI22.ctxC
      C549NLI22.sStepC C549NLI22.preC C549NLI22.hstepC
      C549NLI22.c549Check
      (hpre610_of_preC C549NLI22.piLit C549NLI22.preC fun _ => rfl)
      C549NLI22.piSJet rfl (fun _ _ => rfl) ⟨(27685600945517 : Int), 499999999999⟩ ⟨(11074240378207 : Int), 199999999999⟩ ⟨(2820669514263 : Int), 62499999999⟩ ⟨(63993427877323 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI22.leaf_pos x hmem

/-- Leaf `23` (= `leafB 23`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf23 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 23).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI23.ctxC.D := hx
  have hsrc : (pnodes ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46630620608739 : Int), 999999999999⟩ ⟨(65747154132177 : Int), 999999999999⟩).map PNode6.src = C549NLI23.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI23.c549Cert C549NLI23.ctxC
      C549NLI23.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI23.c549Cert C549NLI23.ctxC
      C549NLI23.sStepC C549NLI23.preC C549NLI23.hstepC
      C549NLI23.c549Check
      (hpre610_of_preC C549NLI23.piLit C549NLI23.preC fun _ => rfl)
      C549NLI23.piSJet rfl (fun _ _ => rfl) ⟨(56996065894219 : Int), 999999999999⟩ ⟨(2849803294711 : Int), 49999999999⟩ ⟨(46630620608739 : Int), 999999999999⟩ ⟨(65747154132177 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI23.leaf_pos x hmem

/-- Leaf `24` (= `leafB 24`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf24 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 24).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI24.ctxC.D := hx
  have hsrc : (pnodes ⟨(57993923208753 : Int), 999999999999⟩ ⟨(28996961604377 : Int), 499999999999⟩ ⟨(2842077002587 : Int), 62499999999⟩ ⟨(17063805675309 : Int), 249999999999⟩).map PNode6.src = C549NLI24.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI24.c549Cert C549NLI24.ctxC
      C549NLI24.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI24.c549Cert C549NLI24.ctxC
      C549NLI24.sStepC C549NLI24.preC C549NLI24.hstepC
      C549NLI24.c549Check
      (hpre610_of_preC C549NLI24.piLit C549NLI24.preC fun _ => rfl)
      C549NLI24.piSJet rfl (fun _ _ => rfl) ⟨(57993923208753 : Int), 999999999999⟩ ⟨(28996961604377 : Int), 499999999999⟩ ⟨(2842077002587 : Int), 62499999999⟩ ⟨(17063805675309 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI24.leaf_pos x hmem

/-- Leaf `25` (= `leafB 25`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf25 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 25).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI25.ctxC.D := hx
  have hsrc : (pnodes ⟨(29099036550519 : Int), 499999999999⟩ ⟨(58198073101039 : Int), 999999999999⟩ ⟨(22895984509907 : Int), 499999999999⟩ ⟨(17097381010399 : Int), 249999999999⟩).map PNode6.src = C549NLI25.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI25.c549Cert C549NLI25.ctxC
      C549NLI25.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI25.c549Cert C549NLI25.ctxC
      C549NLI25.sStepC C549NLI25.preC C549NLI25.hstepC
      C549NLI25.c549Check
      (hpre610_of_preC C549NLI25.piLit C549NLI25.preC fun _ => rfl)
      C549NLI25.piSJet rfl (fun _ _ => rfl) ⟨(29099036550519 : Int), 499999999999⟩ ⟨(58198073101039 : Int), 999999999999⟩ ⟨(22895984509907 : Int), 499999999999⟩ ⟨(17097381010399 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI25.leaf_pos x hmem

/-- Leaf `26` (= `leafB 26`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf26 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 26).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI26.ctxC.D := hx
  have hsrc : (pnodes ⟨(751354855661 : Int), 12499999999⟩ ⟨(60108388452881 : Int), 999999999999⟩ ⟨(5940896010231 : Int), 124999999999⟩ ⟨(70478401080931 : Int), 999999999999⟩).map PNode6.src = C549NLI26.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI26.c549Cert C549NLI26.ctxC
      C549NLI26.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI26.c549Cert C549NLI26.ctxC
      C549NLI26.sStepC C549NLI26.preC C549NLI26.hstepC
      C549NLI26.c549Check
      (hpre610_of_preC C549NLI26.piLit C549NLI26.preC fun _ => rfl)
      C549NLI26.piSJet rfl (fun _ _ => rfl) ⟨(751354855661 : Int), 12499999999⟩ ⟨(60108388452881 : Int), 999999999999⟩ ⟨(5940896010231 : Int), 124999999999⟩ ⟨(70478401080931 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI26.leaf_pos x hmem

/-- Leaf `27` (= `leafB 27`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf27 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 27).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI27.ctxC.D := hx
  have hsrc : (pnodes ⟨(57219003729613 : Int), 999999999999⟩ ⟨(28609501864807 : Int), 499999999999⟩ ⟨(9356246982921 : Int), 199999999999⟩ ⟨(66026849352999 : Int), 999999999999⟩).map PNode6.src = C549NLI27.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI27.c549Cert C549NLI27.ctxC
      C549NLI27.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI27.c549Cert C549NLI27.ctxC
      C549NLI27.sStepC C549NLI27.preC C549NLI27.hstepC
      C549NLI27.c549Check
      (hpre610_of_preC C549NLI27.piLit C549NLI27.preC fun _ => rfl)
      C549NLI27.piSJet rfl (fun _ _ => rfl) ⟨(57219003729613 : Int), 999999999999⟩ ⟨(28609501864807 : Int), 499999999999⟩ ⟨(9356246982921 : Int), 199999999999⟩ ⟨(66026849352999 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI27.leaf_pos x hmem

/-- Leaf `28` (= `leafB 28`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf28 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 28).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI28.ctxC.D := hx
  have hsrc : (pnodes ⟨(59038490245619 : Int), 999999999999⟩ ⟨(2951924512281 : Int), 49999999999⟩ ⟨(48504913149817 : Int), 999999999999⟩ ⟨(33979258604673 : Int), 499999999999⟩).map PNode6.src = C549NLI28.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI28.c549Cert C549NLI28.ctxC
      C549NLI28.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI28.c549Cert C549NLI28.ctxC
      C549NLI28.sStepC C549NLI28.preC C549NLI28.hstepC
      C549NLI28.c549Check
      (hpre610_of_preC C549NLI28.piLit C549NLI28.preC fun _ => rfl)
      C549NLI28.piSJet rfl (fun _ _ => rfl) ⟨(59038490245619 : Int), 999999999999⟩ ⟨(2951924512281 : Int), 49999999999⟩ ⟨(48504913149817 : Int), 999999999999⟩ ⟨(33979258604673 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI28.leaf_pos x hmem

/-- Leaf `29` (= `leafB 29`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf29 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 29).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI29.ctxC.D := hx
  have hsrc : (pnodes ⟨(751354855661 : Int), 12499999999⟩ ⟨(60108388452881 : Int), 999999999999⟩ ⟨(11571649942 : Int), 244140624⟩ ⟨(70565684214401 : Int), 999999999999⟩).map PNode6.src = C549NLI29.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI29.c549Cert C549NLI29.ctxC
      C549NLI29.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI29.c549Cert C549NLI29.ctxC
      C549NLI29.sStepC C549NLI29.preC C549NLI29.hstepC
      C549NLI29.c549Check
      (hpre610_of_preC C549NLI29.piLit C549NLI29.preC fun _ => rfl)
      C549NLI29.piSJet rfl (fun _ _ => rfl) ⟨(751354855661 : Int), 12499999999⟩ ⟨(60108388452881 : Int), 999999999999⟩ ⟨(11571649942 : Int), 244140624⟩ ⟨(70565684214401 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI29.leaf_pos x hmem

/-- Leaf `30` (= `leafB 30`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf30 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 30).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI30.ctxC.D := hx
  have hsrc : (pnodes ⟨(11745080837821 : Int), 199999999999⟩ ⟨(29362702094553 : Int), 499999999999⟩ ⟨(48159536128203 : Int), 999999999999⟩ ⟨(33830479135921 : Int), 499999999999⟩).map PNode6.src = C549NLI30.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI30.c549Cert C549NLI30.ctxC
      C549NLI30.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI30.c549Cert C549NLI30.ctxC
      C549NLI30.sStepC C549NLI30.preC C549NLI30.hstepC
      C549NLI30.c549Check
      (hpre610_of_preC C549NLI30.piLit C549NLI30.preC fun _ => rfl)
      C549NLI30.piSJet rfl (fun _ _ => rfl) ⟨(11745080837821 : Int), 199999999999⟩ ⟨(29362702094553 : Int), 499999999999⟩ ⟨(48159536128203 : Int), 999999999999⟩ ⟨(33830479135921 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI30.leaf_pos x hmem

/-- Leaf `31` (= `leafB 31`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf31 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 31).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI31.ctxC.D := hx
  have hsrc : (pnodes ⟨(15192742641547 : Int), 249999999999⟩ ⟨(60770970566189 : Int), 999999999999⟩ ⟨(2507483077913 : Int), 49999999999⟩ ⟨(69794220195551 : Int), 999999999999⟩).map PNode6.src = C549NLI31.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI31.c549Cert C549NLI31.ctxC
      C549NLI31.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI31.c549Cert C549NLI31.ctxC
      C549NLI31.sStepC C549NLI31.preC C549NLI31.hstepC
      C549NLI31.c549Check
      (hpre610_of_preC C549NLI31.piLit C549NLI31.preC fun _ => rfl)
      C549NLI31.piSJet rfl (fun _ _ => rfl) ⟨(15192742641547 : Int), 249999999999⟩ ⟨(60770970566189 : Int), 999999999999⟩ ⟨(2507483077913 : Int), 49999999999⟩ ⟨(69794220195551 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI31.leaf_pos x hmem

/-- Leaf `32` (= `leafB 32`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf32 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 32).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI32.ctxC.D := hx
  have hsrc : (pnodes ⟨(30963929024483 : Int), 499999999999⟩ ⟨(61927858048967 : Int), 999999999999⟩ ⟨(49028272679269 : Int), 999999999999⟩ ⟨(7256960578061 : Int), 99999999999⟩).map PNode6.src = C549NLI32.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI32.c549Cert C549NLI32.ctxC
      C549NLI32.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI32.c549Cert C549NLI32.ctxC
      C549NLI32.sStepC C549NLI32.preC C549NLI32.hstepC
      C549NLI32.c549Check
      (hpre610_of_preC C549NLI32.piLit C549NLI32.preC fun _ => rfl)
      C549NLI32.piSJet rfl (fun _ _ => rfl) ⟨(30963929024483 : Int), 499999999999⟩ ⟨(61927858048967 : Int), 999999999999⟩ ⟨(49028272679269 : Int), 999999999999⟩ ⟨(7256960578061 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI32.leaf_pos x hmem

/-- Leaf `33` (= `leafB 33`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf33 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 33).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI33.ctxC.D := hx
  have hsrc : (pnodes ⟨(59038490245619 : Int), 999999999999⟩ ⟨(2951924512281 : Int), 49999999999⟩ ⟨(48504913149817 : Int), 999999999999⟩ ⟨(33979258604673 : Int), 499999999999⟩).map PNode6.src = C549NLI33.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI33.c549Cert C549NLI33.ctxC
      C549NLI33.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI33.c549Cert C549NLI33.ctxC
      C549NLI33.sStepC C549NLI33.preC C549NLI33.hstepC
      C549NLI33.c549Check
      (hpre610_of_preC C549NLI33.piLit C549NLI33.preC fun _ => rfl)
      C549NLI33.piSJet rfl (fun _ _ => rfl) ⟨(59038490245619 : Int), 999999999999⟩ ⟨(2951924512281 : Int), 49999999999⟩ ⟨(48504913149817 : Int), 999999999999⟩ ⟨(33979258604673 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI33.leaf_pos x hmem

/-- Leaf `34` (= `leafB 34`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf34 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 34).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI34.ctxC.D := hx
  have hsrc : (pnodes ⟨(15192742641547 : Int), 249999999999⟩ ⟨(60770970566189 : Int), 999999999999⟩ ⟨(50111339622677 : Int), 999999999999⟩ ⟨(272741171643 : Int), 3906249999⟩).map PNode6.src = C549NLI34.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI34.c549Cert C549NLI34.ctxC
      C549NLI34.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI34.c549Cert C549NLI34.ctxC
      C549NLI34.sStepC C549NLI34.preC C549NLI34.hstepC
      C549NLI34.c549Check
      (hpre610_of_preC C549NLI34.piLit C549NLI34.preC fun _ => rfl)
      C549NLI34.piSJet rfl (fun _ _ => rfl) ⟨(15192742641547 : Int), 249999999999⟩ ⟨(60770970566189 : Int), 999999999999⟩ ⟨(50111339622677 : Int), 999999999999⟩ ⟨(272741171643 : Int), 3906249999⟩ hsrc
  rw [← hgen]
  exact C549NLI34.leaf_pos x hmem

/-- Leaf `35` (= `leafB 35`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf35 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 35).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI35.ctxC.D := hx
  have hsrc : (pnodes ⟨(62052587875031 : Int), 999999999999⟩ ⟨(7756573484379 : Int), 124999999999⟩ ⟨(3078290357153 : Int), 62499999999⟩ ⟨(4539421173051 : Int), 62499999999⟩).map PNode6.src = C549NLI35.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI35.c549Cert C549NLI35.ctxC
      C549NLI35.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI35.c549Cert C549NLI35.ctxC
      C549NLI35.sStepC C549NLI35.preC C549NLI35.hstepC
      C549NLI35.c549Check
      (hpre610_of_preC C549NLI35.piLit C549NLI35.preC fun _ => rfl)
      C549NLI35.piSJet rfl (fun _ _ => rfl) ⟨(62052587875031 : Int), 999999999999⟩ ⟨(7756573484379 : Int), 124999999999⟩ ⟨(3078290357153 : Int), 62499999999⟩ ⟨(4539421173051 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI35.leaf_pos x hmem

/-- Leaf `36` (= `leafB 36`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf36 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 36).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI36.ctxC.D := hx
  have hsrc : (pnodes ⟨(61834916937563 : Int), 999999999999⟩ ⟨(15458729234391 : Int), 249999999999⟩ ⟨(3060600113983 : Int), 62499999999⟩ ⟨(9056327210313 : Int), 124999999999⟩).map PNode6.src = C549NLI36.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI36.c549Cert C549NLI36.ctxC
      C549NLI36.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI36.c549Cert C549NLI36.ctxC
      C549NLI36.sStepC C549NLI36.preC C549NLI36.hstepC
      C549NLI36.c549Check
      (hpre610_of_preC C549NLI36.piLit C549NLI36.preC fun _ => rfl)
      C549NLI36.piSJet rfl (fun _ _ => rfl) ⟨(61834916937563 : Int), 999999999999⟩ ⟨(15458729234391 : Int), 249999999999⟩ ⟨(3060600113983 : Int), 62499999999⟩ ⟨(9056327210313 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI36.leaf_pos x hmem

/-- Leaf `37` (= `leafB 37`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf37 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 37).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI37.ctxC.D := hx
  have hsrc : (pnodes ⟨(32044712631837 : Int), 499999999999⟩ ⟨(2563577010547 : Int), 39999999999⟩ ⟨(6392779899279 : Int), 124999999999⟩ ⟨(74829006618131 : Int), 999999999999⟩).map PNode6.src = C549NLI37.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI37.c549Cert C549NLI37.ctxC
      C549NLI37.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI37.c549Cert C549NLI37.ctxC
      C549NLI37.sStepC C549NLI37.preC C549NLI37.hstepC
      C549NLI37.c549Check
      (hpre610_of_preC C549NLI37.piLit C549NLI37.preC fun _ => rfl)
      C549NLI37.piSJet rfl (fun _ _ => rfl) ⟨(32044712631837 : Int), 499999999999⟩ ⟨(2563577010547 : Int), 39999999999⟩ ⟨(6392779899279 : Int), 124999999999⟩ ⟨(74829006618131 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI37.leaf_pos x hmem

/-- Leaf `38` (= `leafB 38`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf38 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 38).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI38.ctxC.D := hx
  have hsrc : (pnodes ⟨(60091910084497 : Int), 999999999999⟩ ⟨(30045955042249 : Int), 499999999999⟩ ⟨(47398735743979 : Int), 999999999999⟩ ⟨(17634191158583 : Int), 249999999999⟩).map PNode6.src = C549NLI38.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI38.c549Cert C549NLI38.ctxC
      C549NLI38.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI38.c549Cert C549NLI38.ctxC
      C549NLI38.sStepC C549NLI38.preC C549NLI38.hstepC
      C549NLI38.c549Check
      (hpre610_of_preC C549NLI38.piLit C549NLI38.preC fun _ => rfl)
      C549NLI38.piSJet rfl (fun _ _ => rfl) ⟨(60091910084497 : Int), 999999999999⟩ ⟨(30045955042249 : Int), 499999999999⟩ ⟨(47398735743979 : Int), 999999999999⟩ ⟨(17634191158583 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI38.leaf_pos x hmem

/-- Leaf `39` (= `leafB 39`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf39 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 39).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI39.ctxC.D := hx
  have hsrc : (pnodes ⟨(30963929024483 : Int), 499999999999⟩ ⟨(61927858048967 : Int), 999999999999⟩ ⟨(48997355619763 : Int), 999999999999⟩ ⟨(36295241931059 : Int), 499999999999⟩).map PNode6.src = C549NLI39.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI39.c549Cert C549NLI39.ctxC
      C549NLI39.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI39.c549Cert C549NLI39.ctxC
      C549NLI39.sStepC C549NLI39.preC C549NLI39.hstepC
      C549NLI39.c549Check
      (hpre610_of_preC C549NLI39.piLit C549NLI39.preC fun _ => rfl)
      C549NLI39.piSJet rfl (fun _ _ => rfl) ⟨(30963929024483 : Int), 499999999999⟩ ⟨(61927858048967 : Int), 999999999999⟩ ⟨(48997355619763 : Int), 999999999999⟩ ⟨(36295241931059 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI39.leaf_pos x hmem

/-- Leaf `40` (= `leafB 40`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf40 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 40).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI40.ctxC.D := hx
  have hsrc : (pnodes ⟨(30963929024483 : Int), 499999999999⟩ ⟨(61927858048967 : Int), 999999999999⟩ ⟨(49027056896609 : Int), 999999999999⟩ ⟨(1814260678817 : Int), 24999999999⟩).map PNode6.src = C549NLI40.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI40.c549Cert C549NLI40.ctxC
      C549NLI40.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI40.c549Cert C549NLI40.ctxC
      C549NLI40.sStepC C549NLI40.preC C549NLI40.hstepC
      C549NLI40.c549Check
      (hpre610_of_preC C549NLI40.piLit C549NLI40.preC fun _ => rfl)
      C549NLI40.piSJet rfl (fun _ _ => rfl) ⟨(30963929024483 : Int), 499999999999⟩ ⟨(61927858048967 : Int), 999999999999⟩ ⟨(49027056896609 : Int), 999999999999⟩ ⟨(1814260678817 : Int), 24999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI40.leaf_pos x hmem

/-- Leaf `41` (= `leafB 41`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf41 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 41).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI41.ctxC.D := hx
  have hsrc : (pnodes ⟨(31992073533813 : Int), 499999999999⟩ ⟨(63984147067627 : Int), 999999999999⟩ ⟨(50912370211449 : Int), 999999999999⟩ ⟨(74805566045553 : Int), 999999999999⟩).map PNode6.src = C549NLI41.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI41.c549Cert C549NLI41.ctxC
      C549NLI41.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI41.c549Cert C549NLI41.ctxC
      C549NLI41.sStepC C549NLI41.preC C549NLI41.hstepC
      C549NLI41.c549Check
      (hpre610_of_preC C549NLI41.piLit C549NLI41.preC fun _ => rfl)
      C549NLI41.piSJet rfl (fun _ _ => rfl) ⟨(31992073533813 : Int), 499999999999⟩ ⟨(63984147067627 : Int), 999999999999⟩ ⟨(50912370211449 : Int), 999999999999⟩ ⟨(74805566045553 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI41.leaf_pos x hmem

/-- Leaf `42` (= `leafB 42`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf42 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 42).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI42.ctxC.D := hx
  have hsrc : (pnodes ⟨(31034272855939 : Int), 499999999999⟩ ⟨(62068545711879 : Int), 999999999999⟩ ⟨(9858810746617 : Int), 199999999999⟩ ⟨(7262991807881 : Int), 99999999999⟩).map PNode6.src = C549NLI42.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI42.c549Cert C549NLI42.ctxC
      C549NLI42.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI42.c549Cert C549NLI42.ctxC
      C549NLI42.sStepC C549NLI42.preC C549NLI42.hstepC
      C549NLI42.c549Check
      (hpre610_of_preC C549NLI42.piLit C549NLI42.preC fun _ => rfl)
      C549NLI42.piSJet rfl (fun _ _ => rfl) ⟨(31034272855939 : Int), 499999999999⟩ ⟨(62068545711879 : Int), 999999999999⟩ ⟨(9858810746617 : Int), 199999999999⟩ ⟨(7262991807881 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI42.leaf_pos x hmem

/-- Leaf `43` (= `leafB 43`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf43 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 43).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI43.ctxC.D := hx
  have hsrc : (pnodes ⟨(32044712631837 : Int), 499999999999⟩ ⟨(2563577010547 : Int), 39999999999⟩ ⟨(51122870860321 : Int), 999999999999⟩ ⟨(37421120160463 : Int), 499999999999⟩).map PNode6.src = C549NLI43.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI43.c549Cert C549NLI43.ctxC
      C549NLI43.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI43.c549Cert C549NLI43.ctxC
      C549NLI43.sStepC C549NLI43.preC C549NLI43.hstepC
      C549NLI43.c549Check
      (hpre610_of_preC C549NLI43.piLit C549NLI43.preC fun _ => rfl)
      C549NLI43.piSJet rfl (fun _ _ => rfl) ⟨(32044712631837 : Int), 499999999999⟩ ⟨(2563577010547 : Int), 39999999999⟩ ⟨(51122870860321 : Int), 999999999999⟩ ⟨(37421120160463 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI43.leaf_pos x hmem

/-- Leaf `44` (= `leafB 44`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf44 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 44).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI44.ctxC.D := hx
  have hsrc : (pnodes ⟨(32044712631837 : Int), 499999999999⟩ ⟨(2563577010547 : Int), 39999999999⟩ ⟨(10228680938947 : Int), 199999999999⟩ ⟨(18707052509493 : Int), 249999999999⟩).map PNode6.src = C549NLI44.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI44.c549Cert C549NLI44.ctxC
      C549NLI44.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI44.c549Cert C549NLI44.ctxC
      C549NLI44.sStepC C549NLI44.preC C549NLI44.hstepC
      C549NLI44.c549Check
      (hpre610_of_preC C549NLI44.piLit C549NLI44.preC fun _ => rfl)
      C549NLI44.piSJet rfl (fun _ _ => rfl) ⟨(32044712631837 : Int), 499999999999⟩ ⟨(2563577010547 : Int), 39999999999⟩ ⟨(10228680938947 : Int), 199999999999⟩ ⟨(18707052509493 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI44.leaf_pos x hmem

/-- Leaf `45` (= `leafB 45`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf45 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 45).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI45.ctxC.D := hx
  have hsrc : (pnodes ⟨(33156047800431 : Int), 499999999999⟩ ⟨(66312095600863 : Int), 999999999999⟩ ⟨(53207440134691 : Int), 999999999999⟩ ⟨(38612032969883 : Int), 499999999999⟩).map PNode6.src = C549NLI45.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI45.c549Cert C549NLI45.ctxC
      C549NLI45.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI45.c549Cert C549NLI45.ctxC
      C549NLI45.sStepC C549NLI45.preC C549NLI45.hstepC
      C549NLI45.c549Check
      (hpre610_of_preC C549NLI45.piLit C549NLI45.preC fun _ => rfl)
      C549NLI45.piSJet rfl (fun _ _ => rfl) ⟨(33156047800431 : Int), 499999999999⟩ ⟨(66312095600863 : Int), 999999999999⟩ ⟨(53207440134691 : Int), 999999999999⟩ ⟨(38612032969883 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI45.leaf_pos x hmem

/-- Leaf `46` (= `leafB 46`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf46 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 46).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI46.ctxC.D := hx
  have hsrc : (pnodes ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩).map PNode6.src = C549NLI46.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI46.c549Cert C549NLI46.ctxC
      C549NLI46.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI46.c549Cert C549NLI46.ctxC
      C549NLI46.sStepC C549NLI46.preC C549NLI46.hstepC
      C549NLI46.c549Check
      (hpre610_of_preC C549NLI46.piLit C549NLI46.preC fun _ => rfl)
      C549NLI46.piSJet rfl (fun _ _ => rfl) ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI46.leaf_pos x hmem

/-- Leaf `47` (= `leafB 47`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf47 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 47).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI47.ctxC.D := hx
  have hsrc : (pnodes ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩).map PNode6.src = C549NLI47.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI47.c549Cert C549NLI47.ctxC
      C549NLI47.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI47.c549Cert C549NLI47.ctxC
      C549NLI47.sStepC C549NLI47.preC C549NLI47.hstepC
      C549NLI47.c549Check
      (hpre610_of_preC C549NLI47.piLit C549NLI47.preC fun _ => rfl)
      C549NLI47.piSJet rfl (fun _ _ => rfl) ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI47.leaf_pos x hmem

/-- Leaf `48` (= `leafB 48`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf48 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 48).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI48.ctxC.D := hx
  have hsrc : (pnodes ⟨(11401023455483 : Int), 199999999999⟩ ⟨(7125639659677 : Int), 124999999999⟩ ⟨(22601353160217 : Int), 499999999999⟩ ⟨(16688098552809 : Int), 249999999999⟩).map PNode6.src = C549NLI48.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI48.c549Cert C549NLI48.ctxC
      C549NLI48.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI48.c549Cert C549NLI48.ctxC
      C549NLI48.sStepC C549NLI48.preC C549NLI48.hstepC
      C549NLI48.c549Check
      (hpre610_of_preC C549NLI48.piLit C549NLI48.preC fun _ => rfl)
      C549NLI48.piSJet rfl (fun _ _ => rfl) ⟨(11401023455483 : Int), 199999999999⟩ ⟨(7125639659677 : Int), 124999999999⟩ ⟨(22601353160217 : Int), 499999999999⟩ ⟨(16688098552809 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI48.leaf_pos x hmem

/-- Leaf `49` (= `leafB 49`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf49 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 49).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI49.ctxC.D := hx
  have hsrc : (pnodes ⟨(11401023455483 : Int), 199999999999⟩ ⟨(7125639659677 : Int), 124999999999⟩ ⟨(45221974034221 : Int), 999999999999⟩ ⟨(33369671320197 : Int), 499999999999⟩).map PNode6.src = C549NLI49.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI49.c549Cert C549NLI49.ctxC
      C549NLI49.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI49.c549Cert C549NLI49.ctxC
      C549NLI49.sStepC C549NLI49.preC C549NLI49.hstepC
      C549NLI49.c549Check
      (hpre610_of_preC C549NLI49.piLit C549NLI49.preC fun _ => rfl)
      C549NLI49.piSJet rfl (fun _ _ => rfl) ⟨(11401023455483 : Int), 199999999999⟩ ⟨(7125639659677 : Int), 124999999999⟩ ⟨(45221974034221 : Int), 999999999999⟩ ⟨(33369671320197 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI49.leaf_pos x hmem

/-- Leaf `50` (= `leafB 50`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf50 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 50).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI50.ctxC.D := hx
  have hsrc : (pnodes ⟨(7385157459359 : Int), 124999999999⟩ ⟨(59081259674873 : Int), 999999999999⟩ ⟨(47179951143337 : Int), 999999999999⟩ ⟨(68958267812147 : Int), 999999999999⟩).map PNode6.src = C549NLI50.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI50.c549Cert C549NLI50.ctxC
      C549NLI50.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI50.c549Cert C549NLI50.ctxC
      C549NLI50.sStepC C549NLI50.preC C549NLI50.hstepC
      C549NLI50.c549Check
      (hpre610_of_preC C549NLI50.piLit C549NLI50.preC fun _ => rfl)
      C549NLI50.piSJet rfl (fun _ _ => rfl) ⟨(7385157459359 : Int), 124999999999⟩ ⟨(59081259674873 : Int), 999999999999⟩ ⟨(47179951143337 : Int), 999999999999⟩ ⟨(68958267812147 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI50.leaf_pos x hmem

/-- Leaf `51` (= `leafB 51`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf51 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 51).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI51.ctxC.D := hx
  have hsrc : (pnodes ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩).map PNode6.src = C549NLI51.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI51.c549Cert C549NLI51.ctxC
      C549NLI51.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI51.c549Cert C549NLI51.ctxC
      C549NLI51.sStepC C549NLI51.preC C549NLI51.hstepC
      C549NLI51.c549Check
      (hpre610_of_preC C549NLI51.piLit C549NLI51.preC fun _ => rfl)
      C549NLI51.piSJet rfl (fun _ _ => rfl) ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI51.leaf_pos x hmem

/-- Leaf `52` (= `leafB 52`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf52 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 52).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI52.ctxC.D := hx
  have hsrc : (pnodes ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩).map PNode6.src = C549NLI52.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI52.c549Cert C549NLI52.ctxC
      C549NLI52.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI52.c549Cert C549NLI52.ctxC
      C549NLI52.sStepC C549NLI52.preC C549NLI52.hstepC
      C549NLI52.c549Check
      (hpre610_of_preC C549NLI52.piLit C549NLI52.preC fun _ => rfl)
      C549NLI52.piSJet rfl (fun _ _ => rfl) ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI52.leaf_pos x hmem

/-- Leaf `53` (= `leafB 53`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf53 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 53).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI53.ctxC.D := hx
  have hsrc : (pnodes ⟨(5842834087443 : Int), 99999999999⟩ ⟨(58428340874431 : Int), 999999999999⟩ ⟨(2905835986229 : Int), 62499999999⟩ ⟨(68308916279563 : Int), 999999999999⟩).map PNode6.src = C549NLI53.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI53.c549Cert C549NLI53.ctxC
      C549NLI53.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI53.c549Cert C549NLI53.ctxC
      C549NLI53.sStepC C549NLI53.preC C549NLI53.hstepC
      C549NLI53.c549Check
      (hpre610_of_preC C549NLI53.piLit C549NLI53.preC fun _ => rfl)
      C549NLI53.piSJet rfl (fun _ _ => rfl) ⟨(5842834087443 : Int), 99999999999⟩ ⟨(58428340874431 : Int), 999999999999⟩ ⟨(2905835986229 : Int), 62499999999⟩ ⟨(68308916279563 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI53.leaf_pos x hmem

/-- Leaf `54` (= `leafB 54`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf54 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 54).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI54.ctxC.D := hx
  have hsrc : (pnodes ⟨(5842834087443 : Int), 99999999999⟩ ⟨(58428340874431 : Int), 999999999999⟩ ⟨(46512108834683 : Int), 999999999999⟩ ⟨(68296162164707 : Int), 999999999999⟩).map PNode6.src = C549NLI54.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI54.c549Cert C549NLI54.ctxC
      C549NLI54.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI54.c549Cert C549NLI54.ctxC
      C549NLI54.sStepC C549NLI54.preC C549NLI54.hstepC
      C549NLI54.c549Check
      (hpre610_of_preC C549NLI54.piLit C549NLI54.preC fun _ => rfl)
      C549NLI54.piSJet rfl (fun _ _ => rfl) ⟨(5842834087443 : Int), 99999999999⟩ ⟨(58428340874431 : Int), 999999999999⟩ ⟨(46512108834683 : Int), 999999999999⟩ ⟨(68296162164707 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI54.leaf_pos x hmem

/-- Leaf `55` (= `leafB 55`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf55 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 55).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI55.ctxC.D := hx
  have hsrc : (pnodes ⟨(60737608703253 : Int), 999999999999⟩ ⟨(30368804351627 : Int), 499999999999⟩ ⟨(48707392035623 : Int), 999999999999⟩ ⟨(70751001286677 : Int), 999999999999⟩).map PNode6.src = C549NLI55.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI55.c549Cert C549NLI55.ctxC
      C549NLI55.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI55.c549Cert C549NLI55.ctxC
      C549NLI55.sStepC C549NLI55.preC C549NLI55.hstepC
      C549NLI55.c549Check
      (hpre610_of_preC C549NLI55.piLit C549NLI55.preC fun _ => rfl)
      C549NLI55.piSJet rfl (fun _ _ => rfl) ⟨(60737608703253 : Int), 999999999999⟩ ⟨(30368804351627 : Int), 499999999999⟩ ⟨(48707392035623 : Int), 999999999999⟩ ⟨(70751001286677 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI55.leaf_pos x hmem

/-- Leaf `56` (= `leafB 56`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf56 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 56).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI56.ctxC.D := hx
  have hsrc : (pnodes ⟨(11401023455483 : Int), 199999999999⟩ ⟨(7125639659677 : Int), 124999999999⟩ ⟨(22601353160217 : Int), 499999999999⟩ ⟨(16688098552809 : Int), 249999999999⟩).map PNode6.src = C549NLI56.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI56.c549Cert C549NLI56.ctxC
      C549NLI56.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI56.c549Cert C549NLI56.ctxC
      C549NLI56.sStepC C549NLI56.preC C549NLI56.hstepC
      C549NLI56.c549Check
      (hpre610_of_preC C549NLI56.piLit C549NLI56.preC fun _ => rfl)
      C549NLI56.piSJet rfl (fun _ _ => rfl) ⟨(11401023455483 : Int), 199999999999⟩ ⟨(7125639659677 : Int), 124999999999⟩ ⟨(22601353160217 : Int), 499999999999⟩ ⟨(16688098552809 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI56.leaf_pos x hmem

/-- Leaf `57` (= `leafB 57`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf57 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 57).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI57.ctxC.D := hx
  have hsrc : (pnodes ⟨(58954101176597 : Int), 999999999999⟩ ⟨(29477050588299 : Int), 499999999999⟩ ⟨(2934980260967 : Int), 62499999999⟩ ⟨(68890929397279 : Int), 999999999999⟩).map PNode6.src = C549NLI57.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI57.c549Cert C549NLI57.ctxC
      C549NLI57.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI57.c549Cert C549NLI57.ctxC
      C549NLI57.sStepC C549NLI57.preC C549NLI57.hstepC
      C549NLI57.c549Check
      (hpre610_of_preC C549NLI57.piLit C549NLI57.preC fun _ => rfl)
      C549NLI57.piSJet rfl (fun _ _ => rfl) ⟨(58954101176597 : Int), 999999999999⟩ ⟨(29477050588299 : Int), 499999999999⟩ ⟨(2934980260967 : Int), 62499999999⟩ ⟨(68890929397279 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI57.leaf_pos x hmem

/-- Leaf `58` (= `leafB 58`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf58 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 58).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI58.ctxC.D := hx
  have hsrc : (pnodes ⟨(11830987497367 : Int), 199999999999⟩ ⟨(14788734371709 : Int), 249999999999⟩ ⟨(9449236188207 : Int), 199999999999⟩ ⟨(17259800919749 : Int), 249999999999⟩).map PNode6.src = C549NLI58.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI58.c549Cert C549NLI58.ctxC
      C549NLI58.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI58.c549Cert C549NLI58.ctxC
      C549NLI58.sStepC C549NLI58.preC C549NLI58.hstepC
      C549NLI58.c549Check
      (hpre610_of_preC C549NLI58.piLit C549NLI58.preC fun _ => rfl)
      C549NLI58.piSJet rfl (fun _ _ => rfl) ⟨(11830987497367 : Int), 199999999999⟩ ⟨(14788734371709 : Int), 249999999999⟩ ⟨(9449236188207 : Int), 199999999999⟩ ⟨(17259800919749 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI58.leaf_pos x hmem

/-- Leaf `59` (= `leafB 59`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf59 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 59).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI59.ctxC.D := hx
  have hsrc : (pnodes ⟨(3825053772401 : Int), 62499999999⟩ ⟨(61200860358417 : Int), 999999999999⟩ ⟨(49143465550447 : Int), 999999999999⟩ ⟨(35623062792637 : Int), 499999999999⟩).map PNode6.src = C549NLI59.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI59.c549Cert C549NLI59.ctxC
      C549NLI59.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI59.c549Cert C549NLI59.ctxC
      C549NLI59.sStepC C549NLI59.preC C549NLI59.hstepC
      C549NLI59.c549Check
      (hpre610_of_preC C549NLI59.piLit C549NLI59.preC fun _ => rfl)
      C549NLI59.piSJet rfl (fun _ _ => rfl) ⟨(3825053772401 : Int), 62499999999⟩ ⟨(61200860358417 : Int), 999999999999⟩ ⟨(49143465550447 : Int), 999999999999⟩ ⟨(35623062792637 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI59.leaf_pos x hmem

/-- Leaf `60` (= `leafB 60`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf60 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 60).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI60.ctxC.D := hx
  have hsrc : (pnodes ⟨(5842834087443 : Int), 99999999999⟩ ⟨(58428340874431 : Int), 999999999999⟩ ⟨(2905835986229 : Int), 62499999999⟩ ⟨(68308916279563 : Int), 999999999999⟩).map PNode6.src = C549NLI60.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI60.c549Cert C549NLI60.ctxC
      C549NLI60.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI60.c549Cert C549NLI60.ctxC
      C549NLI60.sStepC C549NLI60.preC C549NLI60.hstepC
      C549NLI60.c549Check
      (hpre610_of_preC C549NLI60.piLit C549NLI60.preC fun _ => rfl)
      C549NLI60.piSJet rfl (fun _ _ => rfl) ⟨(5842834087443 : Int), 99999999999⟩ ⟨(58428340874431 : Int), 999999999999⟩ ⟨(2905835986229 : Int), 62499999999⟩ ⟨(68308916279563 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI60.leaf_pos x hmem

/-- Leaf `61` (= `leafB 61`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf61 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 61).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI61.ctxC.D := hx
  have hsrc : (pnodes ⟨(30321331045491 : Int), 499999999999⟩ ⟨(60642662090983 : Int), 999999999999⟩ ⟨(3034322046033 : Int), 62499999999⟩ ⟨(70696850704451 : Int), 999999999999⟩).map PNode6.src = C549NLI61.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI61.c549Cert C549NLI61.ctxC
      C549NLI61.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI61.c549Cert C549NLI61.ctxC
      C549NLI61.sStepC C549NLI61.preC C549NLI61.hstepC
      C549NLI61.c549Check
      (hpre610_of_preC C549NLI61.piLit C549NLI61.preC fun _ => rfl)
      C549NLI61.piSJet rfl (fun _ _ => rfl) ⟨(30321331045491 : Int), 499999999999⟩ ⟨(60642662090983 : Int), 999999999999⟩ ⟨(3034322046033 : Int), 62499999999⟩ ⟨(70696850704451 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI61.leaf_pos x hmem

/-- Leaf `62` (= `leafB 62`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf62 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 62).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI62.ctxC.D := hx
  have hsrc : (pnodes ⟨(1899394419727 : Int), 31249999999⟩ ⟨(12156124286253 : Int), 199999999999⟩ ⟨(24369128712139 : Int), 499999999999⟩ ⟨(276576572801 : Int), 3906249999⟩).map PNode6.src = C549NLI62.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI62.c549Cert C549NLI62.ctxC
      C549NLI62.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI62.c549Cert C549NLI62.ctxC
      C549NLI62.sStepC C549NLI62.preC C549NLI62.hstepC
      C549NLI62.c549Check
      (hpre610_of_preC C549NLI62.piLit C549NLI62.preC fun _ => rfl)
      C549NLI62.piSJet rfl (fun _ _ => rfl) ⟨(1899394419727 : Int), 31249999999⟩ ⟨(12156124286253 : Int), 199999999999⟩ ⟨(24369128712139 : Int), 499999999999⟩ ⟨(276576572801 : Int), 3906249999⟩ hsrc
  rw [← hgen]
  exact C549NLI62.leaf_pos x hmem

/-- Leaf `63` (= `leafB 63`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf63 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 63).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI63.ctxC.D := hx
  have hsrc : (pnodes ⟨(63072826316277 : Int), 999999999999⟩ ⟨(31536413158139 : Int), 499999999999⟩ ⟨(50898971807327 : Int), 999999999999⟩ ⟨(2930025940637 : Int), 39999999999⟩).map PNode6.src = C549NLI63.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI63.c549Cert C549NLI63.ctxC
      C549NLI63.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI63.c549Cert C549NLI63.ctxC
      C549NLI63.sStepC C549NLI63.preC C549NLI63.hstepC
      C549NLI63.c549Check
      (hpre610_of_preC C549NLI63.piLit C549NLI63.preC fun _ => rfl)
      C549NLI63.piSJet rfl (fun _ _ => rfl) ⟨(63072826316277 : Int), 999999999999⟩ ⟨(31536413158139 : Int), 499999999999⟩ ⟨(50898971807327 : Int), 999999999999⟩ ⟨(2930025940637 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI63.leaf_pos x hmem

/-- Leaf `64` (= `leafB 64`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf64 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 64).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI64.ctxC.D := hx
  have hsrc : (pnodes ⟨(1899394419727 : Int), 31249999999⟩ ⟨(12156124286253 : Int), 199999999999⟩ ⟨(4863169480033 : Int), 99999999999⟩ ⟨(17719209463159 : Int), 249999999999⟩).map PNode6.src = C549NLI64.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI64.c549Cert C549NLI64.ctxC
      C549NLI64.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI64.c549Cert C549NLI64.ctxC
      C549NLI64.sStepC C549NLI64.preC C549NLI64.hstepC
      C549NLI64.c549Check
      (hpre610_of_preC C549NLI64.piLit C549NLI64.preC fun _ => rfl)
      C549NLI64.piSJet rfl (fun _ _ => rfl) ⟨(1899394419727 : Int), 31249999999⟩ ⟨(12156124286253 : Int), 199999999999⟩ ⟨(4863169480033 : Int), 99999999999⟩ ⟨(17719209463159 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI64.leaf_pos x hmem

/-- Leaf `65` (= `leafB 65`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf65 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 65).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI65.ctxC.D := hx
  have hsrc : (pnodes ⟨(63072826316277 : Int), 999999999999⟩ ⟨(31536413158139 : Int), 499999999999⟩ ⟨(3175528072961 : Int), 62499999999⟩ ⟨(36656733120441 : Int), 499999999999⟩).map PNode6.src = C549NLI65.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI65.c549Cert C549NLI65.ctxC
      C549NLI65.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI65.c549Cert C549NLI65.ctxC
      C549NLI65.sStepC C549NLI65.preC C549NLI65.hstepC
      C549NLI65.c549Check
      (hpre610_of_preC C549NLI65.piLit C549NLI65.preC fun _ => rfl)
      C549NLI65.piSJet rfl (fun _ _ => rfl) ⟨(63072826316277 : Int), 999999999999⟩ ⟨(31536413158139 : Int), 499999999999⟩ ⟨(3175528072961 : Int), 62499999999⟩ ⟨(36656733120441 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI65.leaf_pos x hmem

/-- Leaf `66` (= `leafB 66`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf66 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 66).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI66.ctxC.D := hx
  have hsrc : (pnodes ⟨(31429344211303 : Int), 499999999999⟩ ⟨(62858688422607 : Int), 999999999999⟩ ⟨(10108901540879 : Int), 199999999999⟩ ⟨(73127848056271 : Int), 999999999999⟩).map PNode6.src = C549NLI66.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI66.c549Cert C549NLI66.ctxC
      C549NLI66.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI66.c549Cert C549NLI66.ctxC
      C549NLI66.sStepC C549NLI66.preC C549NLI66.hstepC
      C549NLI66.c549Check
      (hpre610_of_preC C549NLI66.piLit C549NLI66.preC fun _ => rfl)
      C549NLI66.piSJet rfl (fun _ _ => rfl) ⟨(31429344211303 : Int), 499999999999⟩ ⟨(62858688422607 : Int), 999999999999⟩ ⟨(10108901540879 : Int), 199999999999⟩ ⟨(73127848056271 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI66.leaf_pos x hmem

/-- Leaf `67` (= `leafB 67`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf67 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 67).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI67.ctxC.D := hx
  have hsrc : (pnodes ⟨(16313563160523 : Int), 249999999999⟩ ⟨(65254252642093 : Int), 999999999999⟩ ⟨(26429685387867 : Int), 499999999999⟩ ⟨(7564470832087 : Int), 99999999999⟩).map PNode6.src = C549NLI67.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI67.c549Cert C549NLI67.ctxC
      C549NLI67.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI67.c549Cert C549NLI67.ctxC
      C549NLI67.sStepC C549NLI67.preC C549NLI67.hstepC
      C549NLI67.c549Check
      (hpre610_of_preC C549NLI67.piLit C549NLI67.preC fun _ => rfl)
      C549NLI67.piSJet rfl (fun _ _ => rfl) ⟨(16313563160523 : Int), 249999999999⟩ ⟨(65254252642093 : Int), 999999999999⟩ ⟨(26429685387867 : Int), 499999999999⟩ ⟨(7564470832087 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI67.leaf_pos x hmem

/-- Leaf `68` (= `leafB 68`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf68 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 68).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI68.ctxC.D := hx
  have hsrc : (pnodes ⟨(31149053253089 : Int), 499999999999⟩ ⟨(62298106506179 : Int), 999999999999⟩ ⟨(50026038129017 : Int), 999999999999⟩ ⟨(14504487109339 : Int), 199999999999⟩).map PNode6.src = C549NLI68.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI68.c549Cert C549NLI68.ctxC
      C549NLI68.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI68.c549Cert C549NLI68.ctxC
      C549NLI68.sStepC C549NLI68.preC C549NLI68.hstepC
      C549NLI68.c549Check
      (hpre610_of_preC C549NLI68.piLit C549NLI68.preC fun _ => rfl)
      C549NLI68.piSJet rfl (fun _ _ => rfl) ⟨(31149053253089 : Int), 499999999999⟩ ⟨(62298106506179 : Int), 999999999999⟩ ⟨(50026038129017 : Int), 999999999999⟩ ⟨(14504487109339 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI68.leaf_pos x hmem

/-- Leaf `69` (= `leafB 69`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf69 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 69).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI69.ctxC.D := hx
  have hsrc : (pnodes ⟨(64806180883593 : Int), 999999999999⟩ ⟨(32403090441797 : Int), 499999999999⟩ ⟨(52409162226813 : Int), 999999999999⟩ ⟨(75186181417317 : Int), 999999999999⟩).map PNode6.src = C549NLI69.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI69.c549Cert C549NLI69.ctxC
      C549NLI69.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI69.c549Cert C549NLI69.ctxC
      C549NLI69.sStepC C549NLI69.preC C549NLI69.hstepC
      C549NLI69.c549Check
      (hpre610_of_preC C549NLI69.piLit C549NLI69.preC fun _ => rfl)
      C549NLI69.piSJet rfl (fun _ _ => rfl) ⟨(64806180883593 : Int), 999999999999⟩ ⟨(32403090441797 : Int), 499999999999⟩ ⟨(52409162226813 : Int), 999999999999⟩ ⟨(75186181417317 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI69.leaf_pos x hmem

/-- Leaf `70` (= `leafB 70`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf70 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 70).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI70.ctxC.D := hx
  have hsrc : (pnodes ⟨(2586363374501 : Int), 39999999999⟩ ⟨(32329542181263 : Int), 499999999999⟩ ⟨(52251604793589 : Int), 999999999999⟩ ⟨(75042415857267 : Int), 999999999999⟩).map PNode6.src = C549NLI70.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI70.c549Cert C549NLI70.ctxC
      C549NLI70.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI70.c549Cert C549NLI70.ctxC
      C549NLI70.sStepC C549NLI70.preC C549NLI70.hstepC
      C549NLI70.c549Check
      (hpre610_of_preC C549NLI70.piLit C549NLI70.preC fun _ => rfl)
      C549NLI70.piSJet rfl (fun _ _ => rfl) ⟨(2586363374501 : Int), 39999999999⟩ ⟨(32329542181263 : Int), 499999999999⟩ ⟨(52251604793589 : Int), 999999999999⟩ ⟨(75042415857267 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI70.leaf_pos x hmem

/-- Leaf `71` (= `leafB 71`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf71 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 71).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI71.ctxC.D := hx
  have hsrc : (pnodes ⟨(525392193119 : Int), 7812499999⟩ ⟨(67250200719233 : Int), 999999999999⟩ ⟨(54740659168533 : Int), 999999999999⟩ ⟨(38886499030347 : Int), 499999999999⟩).map PNode6.src = C549NLI71.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI71.c549Cert C549NLI71.ctxC
      C549NLI71.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI71.c549Cert C549NLI71.ctxC
      C549NLI71.sStepC C549NLI71.preC C549NLI71.hstepC
      C549NLI71.c549Check
      (hpre610_of_preC C549NLI71.piLit C549NLI71.preC fun _ => rfl)
      C549NLI71.piSJet rfl (fun _ _ => rfl) ⟨(525392193119 : Int), 7812499999⟩ ⟨(67250200719233 : Int), 999999999999⟩ ⟨(54740659168533 : Int), 999999999999⟩ ⟨(38886499030347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI71.leaf_pos x hmem

/-- Leaf `72` (= `leafB 72`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf72 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 72).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI72.ctxC.D := hx
  have hsrc : (pnodes ⟨(15748567187859 : Int), 249999999999⟩ ⟨(62994268751437 : Int), 999999999999⟩ ⟨(2029498843129 : Int), 39999999999⟩ ⟨(36613743388387 : Int), 499999999999⟩).map PNode6.src = C549NLI72.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI72.c549Cert C549NLI72.ctxC
      C549NLI72.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI72.c549Cert C549NLI72.ctxC
      C549NLI72.sStepC C549NLI72.preC C549NLI72.hstepC
      C549NLI72.c549Check
      (hpre610_of_preC C549NLI72.piLit C549NLI72.preC fun _ => rfl)
      C549NLI72.piSJet rfl (fun _ _ => rfl) ⟨(15748567187859 : Int), 249999999999⟩ ⟨(62994268751437 : Int), 999999999999⟩ ⟨(2029498843129 : Int), 39999999999⟩ ⟨(36613743388387 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI72.leaf_pos x hmem

/-- Leaf `73` (= `leafB 73`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf73 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 73).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI73.ctxC.D := hx
  have hsrc : (pnodes ⟨(16313563160523 : Int), 249999999999⟩ ⟨(65254252642093 : Int), 999999999999⟩ ⟨(13210157961791 : Int), 249999999999⟩ ⟨(37828899672567 : Int), 499999999999⟩).map PNode6.src = C549NLI73.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI73.c549Cert C549NLI73.ctxC
      C549NLI73.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI73.c549Cert C549NLI73.ctxC
      C549NLI73.sStepC C549NLI73.preC C549NLI73.hstepC
      C549NLI73.c549Check
      (hpre610_of_preC C549NLI73.piLit C549NLI73.preC fun _ => rfl)
      C549NLI73.piSJet rfl (fun _ _ => rfl) ⟨(16313563160523 : Int), 249999999999⟩ ⟨(65254252642093 : Int), 999999999999⟩ ⟨(13210157961791 : Int), 249999999999⟩ ⟨(37828899672567 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI73.leaf_pos x hmem

/-- Leaf `74` (= `leafB 74`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf74 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 74).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI74.ctxC.D := hx
  have hsrc : (pnodes ⟨(16313563160523 : Int), 249999999999⟩ ⟨(65254252642093 : Int), 999999999999⟩ ⟨(528537322141 : Int), 9999999999⟩ ⟨(15129729629833 : Int), 199999999999⟩).map PNode6.src = C549NLI74.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI74.c549Cert C549NLI74.ctxC
      C549NLI74.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI74.c549Cert C549NLI74.ctxC
      C549NLI74.sStepC C549NLI74.preC C549NLI74.hstepC
      C549NLI74.c549Check
      (hpre610_of_preC C549NLI74.piLit C549NLI74.preC fun _ => rfl)
      C549NLI74.piSJet rfl (fun _ _ => rfl) ⟨(16313563160523 : Int), 249999999999⟩ ⟨(65254252642093 : Int), 999999999999⟩ ⟨(528537322141 : Int), 9999999999⟩ ⟨(15129729629833 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI74.leaf_pos x hmem

/-- Leaf `75` (= `leafB 75`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf75 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 75).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI75.ctxC.D := hx
  have hsrc : (pnodes ⟨(8454772865759 : Int), 124999999999⟩ ⟨(67638182926073 : Int), 999999999999⟩ ⟨(55132898296111 : Int), 999999999999⟩ ⟨(39083919661903 : Int), 499999999999⟩).map PNode6.src = C549NLI75.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI75.c549Cert C549NLI75.ctxC
      C549NLI75.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI75.c549Cert C549NLI75.ctxC
      C549NLI75.sStepC C549NLI75.preC C549NLI75.hstepC
      C549NLI75.c549Check
      (hpre610_of_preC C549NLI75.piLit C549NLI75.preC fun _ => rfl)
      C549NLI75.piSJet rfl (fun _ _ => rfl) ⟨(8454772865759 : Int), 124999999999⟩ ⟨(67638182926073 : Int), 999999999999⟩ ⟨(55132898296111 : Int), 999999999999⟩ ⟨(39083919661903 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI75.leaf_pos x hmem

/-- Leaf `76` (= `leafB 76`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf76 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 76).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI76.ctxC.D := hx
  have hsrc : (pnodes ⟨(64760319380929 : Int), 999999999999⟩ ⟨(6476031938093 : Int), 99999999999⟩ ⟨(3273494245687 : Int), 62499999999⟩ ⟨(75130301483783 : Int), 999999999999⟩).map PNode6.src = C549NLI76.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI76.c549Cert C549NLI76.ctxC
      C549NLI76.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI76.c549Cert C549NLI76.ctxC
      C549NLI76.sStepC C549NLI76.preC C549NLI76.hstepC
      C549NLI76.c549Check
      (hpre610_of_preC C549NLI76.piLit C549NLI76.preC fun _ => rfl)
      C549NLI76.piSJet rfl (fun _ _ => rfl) ⟨(64760319380929 : Int), 999999999999⟩ ⟨(6476031938093 : Int), 99999999999⟩ ⟨(3273494245687 : Int), 62499999999⟩ ⟨(75130301483783 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI76.leaf_pos x hmem

/-- Leaf `77` (= `leafB 77`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf77 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 77).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI77.ctxC.D := hx
  have hsrc : (pnodes ⟨(525392193119 : Int), 7812499999⟩ ⟨(67250200719233 : Int), 999999999999⟩ ⟨(54722564462993 : Int), 999999999999⟩ ⟨(77785730903217 : Int), 999999999999⟩).map PNode6.src = C549NLI77.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI77.c549Cert C549NLI77.ctxC
      C549NLI77.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI77.c549Cert C549NLI77.ctxC
      C549NLI77.sStepC C549NLI77.preC C549NLI77.hstepC
      C549NLI77.c549Check
      (hpre610_of_preC C549NLI77.piLit C549NLI77.preC fun _ => rfl)
      C549NLI77.piSJet rfl (fun _ _ => rfl) ⟨(525392193119 : Int), 7812499999⟩ ⟨(67250200719233 : Int), 999999999999⟩ ⟨(54722564462993 : Int), 999999999999⟩ ⟨(77785730903217 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI77.leaf_pos x hmem

/-- Leaf `78` (= `leafB 78`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf78 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 78).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI78.ctxC.D := hx
  have hsrc : (pnodes ⟨(525392193119 : Int), 7812499999⟩ ⟨(67250200719233 : Int), 999999999999⟩ ⟨(54740659168533 : Int), 999999999999⟩ ⟨(38886499030347 : Int), 499999999999⟩).map PNode6.src = C549NLI78.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI78.c549Cert C549NLI78.ctxC
      C549NLI78.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI78.c549Cert C549NLI78.ctxC
      C549NLI78.sStepC C549NLI78.preC C549NLI78.hstepC
      C549NLI78.c549Check
      (hpre610_of_preC C549NLI78.piLit C549NLI78.preC fun _ => rfl)
      C549NLI78.piSJet rfl (fun _ _ => rfl) ⟨(525392193119 : Int), 7812499999⟩ ⟨(67250200719233 : Int), 999999999999⟩ ⟨(54740659168533 : Int), 999999999999⟩ ⟨(38886499030347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI78.leaf_pos x hmem

/-- Leaf `79` (= `leafB 79`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf79 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 79).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI79.ctxC.D := hx
  have hsrc : (pnodes ⟨(69844446712299 : Int), 999999999999⟩ ⟨(698444467123 : Int), 9999999999⟩ ⟨(1787873306309 : Int), 31249999999⟩ ⟨(2516214358497 : Int), 31249999999⟩).map PNode6.src = C549NLI79.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI79.c549Cert C549NLI79.ctxC
      C549NLI79.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI79.c549Cert C549NLI79.ctxC
      C549NLI79.sStepC C549NLI79.preC C549NLI79.hstepC
      C549NLI79.c549Check
      (hpre610_of_preC C549NLI79.piLit C549NLI79.preC fun _ => rfl)
      C549NLI79.piSJet rfl (fun _ _ => rfl) ⟨(69844446712299 : Int), 999999999999⟩ ⟨(698444467123 : Int), 9999999999⟩ ⟨(1787873306309 : Int), 31249999999⟩ ⟨(2516214358497 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI79.leaf_pos x hmem

/-- Leaf `80` (= `leafB 80`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf80 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 80).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI80.ctxC.D := hx
  have hsrc : (pnodes ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩).map PNode6.src = C549NLI80.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI80.c549Cert C549NLI80.ctxC
      C549NLI80.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI80.c549Cert C549NLI80.ctxC
      C549NLI80.sStepC C549NLI80.preC C549NLI80.hstepC
      C549NLI80.c549Check
      (hpre610_of_preC C549NLI80.piLit C549NLI80.preC fun _ => rfl)
      C549NLI80.piSJet rfl (fun _ _ => rfl) ⟨(54677064823229 : Int), 999999999999⟩ ⟨(5467706482323 : Int), 99999999999⟩ ⟨(22175459806871 : Int), 499999999999⟩ ⟨(31670801871687 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI80.leaf_pos x hmem

/-- Leaf `81` (= `leafB 81`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf81 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 81).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI81.ctxC.D := hx
  have hsrc : (pnodes ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩).map PNode6.src = C549NLI81.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI81.c549Cert C549NLI81.ctxC
      C549NLI81.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI81.c549Cert C549NLI81.ctxC
      C549NLI81.sStepC C549NLI81.preC C549NLI81.hstepC
      C549NLI81.c549Check
      (hpre610_of_preC C549NLI81.piLit C549NLI81.preC fun _ => rfl)
      C549NLI81.piSJet rfl (fun _ _ => rfl) ⟨(56578355935429 : Int), 999999999999⟩ ⟨(5657835593543 : Int), 99999999999⟩ ⟨(5774327231829 : Int), 124999999999⟩ ⟨(65332059526521 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI81.leaf_pos x hmem

/-- Leaf `82` (= `leafB 82`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf82 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 82).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI82.ctxC.D := hx
  have hsrc : (pnodes ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩).map PNode6.src = C549NLI82.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI82.c549Cert C549NLI82.ctxC
      C549NLI82.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI82.c549Cert C549NLI82.ctxC
      C549NLI82.sStepC C549NLI82.preC C549NLI82.hstepC
      C549NLI82.c549Check
      (hpre610_of_preC C549NLI82.piLit C549NLI82.preC fun _ => rfl)
      C549NLI82.piSJet rfl (fun _ _ => rfl) ⟨(27605856253737 : Int), 499999999999⟩ ⟨(2208468500299 : Int), 39999999999⟩ ⟨(5585260186171 : Int), 124999999999⟩ ⟨(32016316113013 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI82.leaf_pos x hmem

/-- Leaf `83` (= `leafB 83`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf83 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 83).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI83.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩).map PNode6.src = C549NLI83.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI83.c549Cert C549NLI83.ctxC
      C549NLI83.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI83.c549Cert C549NLI83.ctxC
      C549NLI83.sStepC C549NLI83.preC C549NLI83.hstepC
      C549NLI83.c549Check
      (hpre610_of_preC C549NLI83.piLit C549NLI83.preC fun _ => rfl)
      C549NLI83.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI83.leaf_pos x hmem

/-- Leaf `84` (= `leafB 84`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf84 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 84).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI84.ctxC.D := hx
  have hsrc : (pnodes ⟨(57641022052573 : Int), 999999999999⟩ ⟨(28820511026287 : Int), 499999999999⟩ ⟨(4510782032751 : Int), 99999999999⟩ ⟨(4243680684187 : Int), 62499999999⟩).map PNode6.src = C549NLI84.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI84.c549Cert C549NLI84.ctxC
      C549NLI84.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI84.c549Cert C549NLI84.ctxC
      C549NLI84.sStepC C549NLI84.preC C549NLI84.hstepC
      C549NLI84.c549Check
      (hpre610_of_preC C549NLI84.piLit C549NLI84.preC fun _ => rfl)
      C549NLI84.piSJet rfl (fun _ _ => rfl) ⟨(57641022052573 : Int), 999999999999⟩ ⟨(28820511026287 : Int), 499999999999⟩ ⟨(4510782032751 : Int), 99999999999⟩ ⟨(4243680684187 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI84.leaf_pos x hmem

/-- Leaf `85` (= `leafB 85`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf85 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 85).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI85.ctxC.D := hx
  have hsrc : (pnodes ⟨(58461023060807 : Int), 999999999999⟩ ⟨(7307627882601 : Int), 124999999999⟩ ⟨(1825409249157 : Int), 39999999999⟩ ⟨(3447030644379 : Int), 49999999999⟩).map PNode6.src = C549NLI85.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI85.c549Cert C549NLI85.ctxC
      C549NLI85.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI85.c549Cert C549NLI85.ctxC
      C549NLI85.sStepC C549NLI85.preC C549NLI85.hstepC
      C549NLI85.c549Check
      (hpre610_of_preC C549NLI85.piLit C549NLI85.preC fun _ => rfl)
      C549NLI85.piSJet rfl (fun _ _ => rfl) ⟨(58461023060807 : Int), 999999999999⟩ ⟨(7307627882601 : Int), 124999999999⟩ ⟨(1825409249157 : Int), 39999999999⟩ ⟨(3447030644379 : Int), 49999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI85.leaf_pos x hmem

/-- Leaf `86` (= `leafB 86`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf86 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 86).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI86.ctxC.D := hx
  have hsrc : (pnodes ⟨(57568321889911 : Int), 999999999999⟩ ⟨(7196040236239 : Int), 124999999999⟩ ⟨(351786491197 : Int), 7812499999⟩ ⟨(13565606760971 : Int), 199999999999⟩).map PNode6.src = C549NLI86.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI86.c549Cert C549NLI86.ctxC
      C549NLI86.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI86.c549Cert C549NLI86.ctxC
      C549NLI86.sStepC C549NLI86.preC C549NLI86.hstepC
      C549NLI86.c549Check
      (hpre610_of_preC C549NLI86.piLit C549NLI86.preC fun _ => rfl)
      C549NLI86.piSJet rfl (fun _ _ => rfl) ⟨(57568321889911 : Int), 999999999999⟩ ⟨(7196040236239 : Int), 124999999999⟩ ⟨(351786491197 : Int), 7812499999⟩ ⟨(13565606760971 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI86.leaf_pos x hmem

/-- Leaf `87` (= `leafB 87`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf87 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 87).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI87.ctxC.D := hx
  have hsrc : (pnodes ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩).map PNode6.src = C549NLI87.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI87.c549Cert C549NLI87.ctxC
      C549NLI87.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI87.c549Cert C549NLI87.ctxC
      C549NLI87.sStepC C549NLI87.preC C549NLI87.hstepC
      C549NLI87.c549Check
      (hpre610_of_preC C549NLI87.piLit C549NLI87.preC fun _ => rfl)
      C549NLI87.piSJet rfl (fun _ _ => rfl) ⟨(57317754675771 : Int), 999999999999⟩ ⟨(14329438668943 : Int), 249999999999⟩ ⟨(46747044260303 : Int), 999999999999⟩ ⟨(66222079815339 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI87.leaf_pos x hmem

/-- Leaf `88` (= `leafB 88`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf88 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 88).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI88.ctxC.D := hx
  have hsrc : (pnodes ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48736332391149 : Int), 999999999999⟩ ⟨(6838400851641 : Int), 99999999999⟩).map PNode6.src = C549NLI88.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI88.c549Cert C549NLI88.ctxC
      C549NLI88.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI88.c549Cert C549NLI88.ctxC
      C549NLI88.sStepC C549NLI88.preC C549NLI88.hstepC
      C549NLI88.c549Check
      (hpre610_of_preC C549NLI88.piLit C549NLI88.preC fun _ => rfl)
      C549NLI88.piSJet rfl (fun _ _ => rfl) ⟨(7422307337783 : Int), 124999999999⟩ ⟨(11875691740453 : Int), 199999999999⟩ ⟨(48736332391149 : Int), 999999999999⟩ ⟨(6838400851641 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI88.leaf_pos x hmem

/-- Leaf `89` (= `leafB 89`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf89 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 89).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI89.ctxC.D := hx
  have hsrc : (pnodes ⟨(7460408670127 : Int), 124999999999⟩ ⟨(59683269361017 : Int), 999999999999⟩ ⟨(47104527405941 : Int), 999999999999⟩ ⟨(35019097579401 : Int), 499999999999⟩).map PNode6.src = C549NLI89.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI89.c549Cert C549NLI89.ctxC
      C549NLI89.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI89.c549Cert C549NLI89.ctxC
      C549NLI89.sStepC C549NLI89.preC C549NLI89.hstepC
      C549NLI89.c549Check
      (hpre610_of_preC C549NLI89.piLit C549NLI89.preC fun _ => rfl)
      C549NLI89.piSJet rfl (fun _ _ => rfl) ⟨(7460408670127 : Int), 124999999999⟩ ⟨(59683269361017 : Int), 999999999999⟩ ⟨(47104527405941 : Int), 999999999999⟩ ⟨(35019097579401 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI89.leaf_pos x hmem

/-- Leaf `90` (= `leafB 90`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf90 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 90).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI90.ctxC.D := hx
  have hsrc : (pnodes ⟨(2428003813151 : Int), 39999999999⟩ ⟨(7587511916097 : Int), 124999999999⟩ ⟨(23918173224131 : Int), 499999999999⟩ ⟨(71278938714931 : Int), 999999999999⟩).map PNode6.src = C549NLI90.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI90.c549Cert C549NLI90.ctxC
      C549NLI90.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI90.c549Cert C549NLI90.ctxC
      C549NLI90.sStepC C549NLI90.preC C549NLI90.hstepC
      C549NLI90.c549Check
      (hpre610_of_preC C549NLI90.piLit C549NLI90.preC fun _ => rfl)
      C549NLI90.piSJet rfl (fun _ _ => rfl) ⟨(2428003813151 : Int), 39999999999⟩ ⟨(7587511916097 : Int), 124999999999⟩ ⟨(23918173224131 : Int), 499999999999⟩ ⟨(71278938714931 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI90.leaf_pos x hmem

/-- Leaf `91` (= `leafB 91`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf91 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 91).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI91.ctxC.D := hx
  have hsrc : (pnodes ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩).map PNode6.src = C549NLI91.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI91.c549Cert C549NLI91.ctxC
      C549NLI91.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI91.c549Cert C549NLI91.ctxC
      C549NLI91.sStepC C549NLI91.preC C549NLI91.hstepC
      C549NLI91.c549Check
      (hpre610_of_preC C549NLI91.piLit C549NLI91.preC fun _ => rfl)
      C549NLI91.piSJet rfl (fun _ _ => rfl) ⟨(11187988768763 : Int), 199999999999⟩ ⟨(6992492980477 : Int), 124999999999⟩ ⟨(181744789079 : Int), 3999999999⟩ ⟨(64761922548383 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI91.leaf_pos x hmem

/-- Leaf `92` (= `leafB 92`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf92 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 92).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI92.ctxC.D := hx
  have hsrc : (pnodes ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩).map PNode6.src = C549NLI92.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI92.c549Cert C549NLI92.ctxC
      C549NLI92.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI92.c549Cert C549NLI92.ctxC
      C549NLI92.sStepC C549NLI92.preC C549NLI92.hstepC
      C549NLI92.c549Check
      (hpre610_of_preC C549NLI92.piLit C549NLI92.preC fun _ => rfl)
      C549NLI92.piSJet rfl (fun _ _ => rfl) ⟨(58079585292549 : Int), 999999999999⟩ ⟨(1161591705851 : Int), 19999999999⟩ ⟨(47536701765603 : Int), 999999999999⟩ ⟨(2093222517687 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI92.leaf_pos x hmem

/-- Leaf `93` (= `leafB 93`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf93 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 93).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI93.ctxC.D := hx
  have hsrc : (pnodes ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩).map PNode6.src = C549NLI93.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI93.c549Cert C549NLI93.ctxC
      C549NLI93.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI93.c549Cert C549NLI93.ctxC
      C549NLI93.sStepC C549NLI93.preC C549NLI93.hstepC
      C549NLI93.c549Check
      (hpre610_of_preC C549NLI93.piLit C549NLI93.preC fun _ => rfl)
      C549NLI93.piSJet rfl (fun _ _ => rfl) ⟨(56277186987707 : Int), 999999999999⟩ ⟨(14069296746927 : Int), 249999999999⟩ ⟨(142331849917 : Int), 3124999999⟩ ⟨(65267051007513 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI93.leaf_pos x hmem

/-- Leaf `94` (= `leafB 94`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf94 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 94).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI94.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩).map PNode6.src = C549NLI94.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI94.c549Cert C549NLI94.ctxC
      C549NLI94.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI94.c549Cert C549NLI94.ctxC
      C549NLI94.sStepC C549NLI94.preC C549NLI94.hstepC
      C549NLI94.c549Check
      (hpre610_of_preC C549NLI94.piLit C549NLI94.preC fun _ => rfl)
      C549NLI94.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI94.leaf_pos x hmem

/-- Leaf `95` (= `leafB 95`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf95 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 95).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI95.ctxC.D := hx
  have hsrc : (pnodes ⟨(7406533512063 : Int), 124999999999⟩ ⟨(11850453619301 : Int), 199999999999⟩ ⟨(46436094938943 : Int), 999999999999⟩ ⟨(69752072628571 : Int), 999999999999⟩).map PNode6.src = C549NLI95.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI95.c549Cert C549NLI95.ctxC
      C549NLI95.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI95.c549Cert C549NLI95.ctxC
      C549NLI95.sStepC C549NLI95.preC C549NLI95.hstepC
      C549NLI95.c549Check
      (hpre610_of_preC C549NLI95.piLit C549NLI95.preC fun _ => rfl)
      C549NLI95.piSJet rfl (fun _ _ => rfl) ⟨(7406533512063 : Int), 124999999999⟩ ⟨(11850453619301 : Int), 199999999999⟩ ⟨(46436094938943 : Int), 999999999999⟩ ⟨(69752072628571 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI95.leaf_pos x hmem

/-- Leaf `96` (= `leafB 96`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf96 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 96).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI96.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(23961391294337 : Int), 499999999999⟩ ⟨(33850654013963 : Int), 499999999999⟩).map PNode6.src = C549NLI96.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI96.c549Cert C549NLI96.ctxC
      C549NLI96.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI96.c549Cert C549NLI96.ctxC
      C549NLI96.sStepC C549NLI96.preC C549NLI96.hstepC
      C549NLI96.c549Check
      (hpre610_of_preC C549NLI96.piLit C549NLI96.preC fun _ => rfl)
      C549NLI96.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(23961391294337 : Int), 499999999999⟩ ⟨(33850654013963 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI96.leaf_pos x hmem

/-- Leaf `97` (= `leafB 97`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf97 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 97).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI97.ctxC.D := hx
  have hsrc : (pnodes ⟨(6105692117781 : Int), 99999999999⟩ ⟨(61056921177811 : Int), 999999999999⟩ ⟨(25145123867741 : Int), 499999999999⟩ ⟨(70191069447121 : Int), 999999999999⟩).map PNode6.src = C549NLI97.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI97.c549Cert C549NLI97.ctxC
      C549NLI97.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI97.c549Cert C549NLI97.ctxC
      C549NLI97.sStepC C549NLI97.preC C549NLI97.hstepC
      C549NLI97.c549Check
      (hpre610_of_preC C549NLI97.piLit C549NLI97.preC fun _ => rfl)
      C549NLI97.piSJet rfl (fun _ _ => rfl) ⟨(6105692117781 : Int), 99999999999⟩ ⟨(61056921177811 : Int), 999999999999⟩ ⟨(25145123867741 : Int), 499999999999⟩ ⟨(70191069447121 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI97.leaf_pos x hmem

/-- Leaf `98` (= `leafB 98`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf98 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 98).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI98.ctxC.D := hx
  have hsrc : (pnodes ⟨(5919626519803 : Int), 99999999999⟩ ⟨(59196265198031 : Int), 999999999999⟩ ⟨(1856076752157 : Int), 39999999999⟩ ⟨(34839839114529 : Int), 499999999999⟩).map PNode6.src = C549NLI98.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI98.c549Cert C549NLI98.ctxC
      C549NLI98.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI98.c549Cert C549NLI98.ctxC
      C549NLI98.sStepC C549NLI98.preC C549NLI98.hstepC
      C549NLI98.c549Check
      (hpre610_of_preC C549NLI98.piLit C549NLI98.preC fun _ => rfl)
      C549NLI98.piSJet rfl (fun _ _ => rfl) ⟨(5919626519803 : Int), 99999999999⟩ ⟨(59196265198031 : Int), 999999999999⟩ ⟨(1856076752157 : Int), 39999999999⟩ ⟨(34839839114529 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI98.leaf_pos x hmem

/-- Leaf `99` (= `leafB 99`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf99 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 99).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI99.ctxC.D := hx
  have hsrc : (pnodes ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩).map PNode6.src = C549NLI99.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI99.c549Cert C549NLI99.ctxC
      C549NLI99.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI99.c549Cert C549NLI99.ctxC
      C549NLI99.sStepC C549NLI99.preC C549NLI99.hstepC
      C549NLI99.c549Check
      (hpre610_of_preC C549NLI99.piLit C549NLI99.preC fun _ => rfl)
      C549NLI99.piSJet rfl (fun _ _ => rfl) ⟨(58651769793133 : Int), 999999999999⟩ ⟨(29325884896567 : Int), 499999999999⟩ ⟨(47904601179647 : Int), 999999999999⟩ ⟨(6771417418497 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI99.leaf_pos x hmem

/-- Leaf `100` (= `leafB 100`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf100 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 100).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI100.ctxC.D := hx
  have hsrc : (pnodes ⟨(30495522343147 : Int), 499999999999⟩ ⟨(12198208937259 : Int), 199999999999⟩ ⟨(50216912257173 : Int), 999999999999⟩ ⟨(70129001042411 : Int), 999999999999⟩).map PNode6.src = C549NLI100.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI100.c549Cert C549NLI100.ctxC
      C549NLI100.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI100.c549Cert C549NLI100.ctxC
      C549NLI100.sStepC C549NLI100.preC C549NLI100.hstepC
      C549NLI100.c549Check
      (hpre610_of_preC C549NLI100.piLit C549NLI100.preC fun _ => rfl)
      C549NLI100.piSJet rfl (fun _ _ => rfl) ⟨(30495522343147 : Int), 499999999999⟩ ⟨(12198208937259 : Int), 199999999999⟩ ⟨(50216912257173 : Int), 999999999999⟩ ⟨(70129001042411 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI100.leaf_pos x hmem

/-- Leaf `101` (= `leafB 101`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf101 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 101).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI101.ctxC.D := hx
  have hsrc : (pnodes ⟨(30745431302499 : Int), 499999999999⟩ ⟨(61490862604999 : Int), 999999999999⟩ ⟨(24317168580867 : Int), 499999999999⟩ ⟨(36044949773347 : Int), 499999999999⟩).map PNode6.src = C549NLI101.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI101.c549Cert C549NLI101.ctxC
      C549NLI101.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI101.c549Cert C549NLI101.ctxC
      C549NLI101.sStepC C549NLI101.preC C549NLI101.hstepC
      C549NLI101.c549Check
      (hpre610_of_preC C549NLI101.piLit C549NLI101.preC fun _ => rfl)
      C549NLI101.piSJet rfl (fun _ _ => rfl) ⟨(30745431302499 : Int), 499999999999⟩ ⟨(61490862604999 : Int), 999999999999⟩ ⟨(24317168580867 : Int), 499999999999⟩ ⟨(36044949773347 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI101.leaf_pos x hmem

/-- Leaf `102` (= `leafB 102`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf102 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 102).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI102.ctxC.D := hx
  have hsrc : (pnodes ⟨(15595149841351 : Int), 249999999999⟩ ⟨(12476119873081 : Int), 199999999999⟩ ⟨(24604650777219 : Int), 499999999999⟩ ⟨(2928787597597 : Int), 39999999999⟩).map PNode6.src = C549NLI102.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI102.c549Cert C549NLI102.ctxC
      C549NLI102.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI102.c549Cert C549NLI102.ctxC
      C549NLI102.sStepC C549NLI102.preC C549NLI102.hstepC
      C549NLI102.c549Check
      (hpre610_of_preC C549NLI102.piLit C549NLI102.preC fun _ => rfl)
      C549NLI102.piSJet rfl (fun _ _ => rfl) ⟨(15595149841351 : Int), 249999999999⟩ ⟨(12476119873081 : Int), 199999999999⟩ ⟨(24604650777219 : Int), 499999999999⟩ ⟨(2928787597597 : Int), 39999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI102.leaf_pos x hmem

/-- Leaf `103` (= `leafB 103`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf103 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 103).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI103.ctxC.D := hx
  have hsrc : (pnodes ⟨(30745431302499 : Int), 499999999999⟩ ⟨(61490862604999 : Int), 999999999999⟩ ⟨(48519420734927 : Int), 999999999999⟩ ⟨(72167293002861 : Int), 999999999999⟩).map PNode6.src = C549NLI103.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI103.c549Cert C549NLI103.ctxC
      C549NLI103.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI103.c549Cert C549NLI103.ctxC
      C549NLI103.sStepC C549NLI103.preC C549NLI103.hstepC
      C549NLI103.c549Check
      (hpre610_of_preC C549NLI103.piLit C549NLI103.preC fun _ => rfl)
      C549NLI103.piSJet rfl (fun _ _ => rfl) ⟨(30745431302499 : Int), 499999999999⟩ ⟨(61490862604999 : Int), 999999999999⟩ ⟨(48519420734927 : Int), 999999999999⟩ ⟨(72167293002861 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI103.leaf_pos x hmem

/-- Leaf `104` (= `leafB 104`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf104 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 104).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI104.ctxC.D := hx
  have hsrc : (pnodes ⟨(15595149841351 : Int), 249999999999⟩ ⟨(12476119873081 : Int), 199999999999⟩ ⟨(24548962597053 : Int), 499999999999⟩ ⟨(36647210316777 : Int), 499999999999⟩).map PNode6.src = C549NLI104.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI104.c549Cert C549NLI104.ctxC
      C549NLI104.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI104.c549Cert C549NLI104.ctxC
      C549NLI104.sStepC C549NLI104.preC C549NLI104.hstepC
      C549NLI104.c549Check
      (hpre610_of_preC C549NLI104.piLit C549NLI104.preC fun _ => rfl)
      C549NLI104.piSJet rfl (fun _ _ => rfl) ⟨(15595149841351 : Int), 249999999999⟩ ⟨(12476119873081 : Int), 199999999999⟩ ⟨(24548962597053 : Int), 499999999999⟩ ⟨(36647210316777 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI104.leaf_pos x hmem

/-- Leaf `105` (= `leafB 105`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf105 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 105).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI105.ctxC.D := hx
  have hsrc : (pnodes ⟨(63514530171831 : Int), 999999999999⟩ ⟨(7939316271479 : Int), 124999999999⟩ ⟨(12604508661463 : Int), 249999999999⟩ ⟨(74338501924283 : Int), 999999999999⟩).map PNode6.src = C549NLI105.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI105.c549Cert C549NLI105.ctxC
      C549NLI105.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI105.c549Cert C549NLI105.ctxC
      C549NLI105.sStepC C549NLI105.preC C549NLI105.hstepC
      C549NLI105.c549Check
      (hpre610_of_preC C549NLI105.piLit C549NLI105.preC fun _ => rfl)
      C549NLI105.piSJet rfl (fun _ _ => rfl) ⟨(63514530171831 : Int), 999999999999⟩ ⟨(7939316271479 : Int), 124999999999⟩ ⟨(12604508661463 : Int), 249999999999⟩ ⟨(74338501924283 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI105.leaf_pos x hmem

/-- Leaf `106` (= `leafB 106`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf106 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 106).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI106.ctxC.D := hx
  have hsrc : (pnodes ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(51271876334573 : Int), 999999999999⟩ ⟨(37820854060333 : Int), 499999999999⟩).map PNode6.src = C549NLI106.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI106.c549Cert C549NLI106.ctxC
      C549NLI106.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI106.c549Cert C549NLI106.ctxC
      C549NLI106.sStepC C549NLI106.preC C549NLI106.hstepC
      C549NLI106.c549Check
      (hpre610_of_preC C549NLI106.piLit C549NLI106.preC fun _ => rfl)
      C549NLI106.piSJet rfl (fun _ _ => rfl) ⟨(64616071183103 : Int), 999999999999⟩ ⟨(252406528059 : Int), 3906249999⟩ ⟨(51271876334573 : Int), 999999999999⟩ ⟨(37820854060333 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI106.leaf_pos x hmem

/-- Leaf `107` (= `leafB 107`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf107 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 107).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI107.ctxC.D := hx
  have hsrc : (pnodes ⟨(63605017041157 : Int), 999999999999⟩ ⟨(31802508520579 : Int), 499999999999⟩ ⟨(50592632925901 : Int), 999999999999⟩ ⟨(18593651267363 : Int), 249999999999⟩).map PNode6.src = C549NLI107.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI107.c549Cert C549NLI107.ctxC
      C549NLI107.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI107.c549Cert C549NLI107.ctxC
      C549NLI107.sStepC C549NLI107.preC C549NLI107.hstepC
      C549NLI107.c549Check
      (hpre610_of_preC C549NLI107.piLit C549NLI107.preC fun _ => rfl)
      C549NLI107.piSJet rfl (fun _ _ => rfl) ⟨(63605017041157 : Int), 999999999999⟩ ⟨(31802508520579 : Int), 499999999999⟩ ⟨(50592632925901 : Int), 999999999999⟩ ⟨(18593651267363 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI107.leaf_pos x hmem

/-- Leaf `108` (= `leafB 108`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf108 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 108).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI108.ctxC.D := hx
  have hsrc : (pnodes ⟨(64674399072579 : Int), 999999999999⟩ ⟨(3233719953629 : Int), 49999999999⟩ ⟨(25672454303 : Int), 499999999⟩ ⟨(15138369992889 : Int), 199999999999⟩).map PNode6.src = C549NLI108.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI108.c549Cert C549NLI108.ctxC
      C549NLI108.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI108.c549Cert C549NLI108.ctxC
      C549NLI108.sStepC C549NLI108.preC C549NLI108.hstepC
      C549NLI108.c549Check
      (hpre610_of_preC C549NLI108.piLit C549NLI108.preC fun _ => rfl)
      C549NLI108.piSJet rfl (fun _ _ => rfl) ⟨(64674399072579 : Int), 999999999999⟩ ⟨(3233719953629 : Int), 49999999999⟩ ⟨(25672454303 : Int), 499999999⟩ ⟨(15138369992889 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI108.leaf_pos x hmem

/-- Leaf `109` (= `leafB 109`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf109 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 109).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI109.ctxC.D := hx
  have hsrc : (pnodes ⟨(16457249694961 : Int), 249999999999⟩ ⟨(13165799755969 : Int), 199999999999⟩ ⟨(13174262439249 : Int), 249999999999⟩ ⟨(38372956322201 : Int), 499999999999⟩).map PNode6.src = C549NLI109.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI109.c549Cert C549NLI109.ctxC
      C549NLI109.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI109.c549Cert C549NLI109.ctxC
      C549NLI109.sStepC C549NLI109.preC C549NLI109.hstepC
      C549NLI109.c549Check
      (hpre610_of_preC C549NLI109.piLit C549NLI109.preC fun _ => rfl)
      C549NLI109.piSJet rfl (fun _ _ => rfl) ⟨(16457249694961 : Int), 249999999999⟩ ⟨(13165799755969 : Int), 199999999999⟩ ⟨(13174262439249 : Int), 249999999999⟩ ⟨(38372956322201 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI109.leaf_pos x hmem

/-- Leaf `110` (= `leafB 110`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf110 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 110).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI110.ctxC.D := hx
  have hsrc : (pnodes ⟨(8386712800113 : Int), 124999999999⟩ ⟨(13418740480181 : Int), 199999999999⟩ ⟨(26852642466887 : Int), 499999999999⟩ ⟨(4888951260681 : Int), 62499999999⟩).map PNode6.src = C549NLI110.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI110.c549Cert C549NLI110.ctxC
      C549NLI110.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI110.c549Cert C549NLI110.ctxC
      C549NLI110.sStepC C549NLI110.preC C549NLI110.hstepC
      C549NLI110.c549Check
      (hpre610_of_preC C549NLI110.piLit C549NLI110.preC fun _ => rfl)
      C549NLI110.piSJet rfl (fun _ _ => rfl) ⟨(8386712800113 : Int), 124999999999⟩ ⟨(13418740480181 : Int), 199999999999⟩ ⟨(26852642466887 : Int), 499999999999⟩ ⟨(4888951260681 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI110.leaf_pos x hmem

/-- Leaf `111` (= `leafB 111`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf111 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 111).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI111.ctxC.D := hx
  have hsrc : (pnodes ⟨(1579806930459 : Int), 24999999999⟩ ⟨(63192277218361 : Int), 999999999999⟩ ⟨(49958950926967 : Int), 999999999999⟩ ⟨(9262349039223 : Int), 124999999999⟩).map PNode6.src = C549NLI111.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI111.c549Cert C549NLI111.ctxC
      C549NLI111.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI111.c549Cert C549NLI111.ctxC
      C549NLI111.sStepC C549NLI111.preC C549NLI111.hstepC
      C549NLI111.c549Check
      (hpre610_of_preC C549NLI111.piLit C549NLI111.preC fun _ => rfl)
      C549NLI111.piSJet rfl (fun _ _ => rfl) ⟨(1579806930459 : Int), 24999999999⟩ ⟨(63192277218361 : Int), 999999999999⟩ ⟨(49958950926967 : Int), 999999999999⟩ ⟨(9262349039223 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI111.leaf_pos x hmem

/-- Leaf `112` (= `leafB 112`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf112 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 112).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI112.ctxC.D := hx
  have hsrc : (pnodes ⟨(1997471680741 : Int), 31249999999⟩ ⟨(63919093783713 : Int), 999999999999⟩ ⟨(5032479275651 : Int), 99999999999⟩ ⟨(75091386551831 : Int), 999999999999⟩).map PNode6.src = C549NLI112.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI112.c549Cert C549NLI112.ctxC
      C549NLI112.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI112.c549Cert C549NLI112.ctxC
      C549NLI112.sStepC C549NLI112.preC C549NLI112.hstepC
      C549NLI112.c549Check
      (hpre610_of_preC C549NLI112.piLit C549NLI112.preC fun _ => rfl)
      C549NLI112.piSJet rfl (fun _ _ => rfl) ⟨(1997471680741 : Int), 31249999999⟩ ⟨(63919093783713 : Int), 999999999999⟩ ⟨(5032479275651 : Int), 99999999999⟩ ⟨(75091386551831 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI112.leaf_pos x hmem

/-- Leaf `113` (= `leafB 113`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf113 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 113).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI113.ctxC.D := hx
  have hsrc : (pnodes ⟨(32737840880203 : Int), 499999999999⟩ ⟨(65475681760407 : Int), 999999999999⟩ ⟨(10433908183443 : Int), 199999999999⟩ ⟨(7650143008119 : Int), 99999999999⟩).map PNode6.src = C549NLI113.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI113.c549Cert C549NLI113.ctxC
      C549NLI113.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI113.c549Cert C549NLI113.ctxC
      C549NLI113.sStepC C549NLI113.preC C549NLI113.hstepC
      C549NLI113.c549Check
      (hpre610_of_preC C549NLI113.piLit C549NLI113.preC fun _ => rfl)
      C549NLI113.piSJet rfl (fun _ _ => rfl) ⟨(32737840880203 : Int), 499999999999⟩ ⟨(65475681760407 : Int), 999999999999⟩ ⟨(10433908183443 : Int), 199999999999⟩ ⟨(7650143008119 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI113.leaf_pos x hmem

/-- Leaf `114` (= `leafB 114`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf114 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 114).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI114.ctxC.D := hx
  have hsrc : (pnodes ⟨(8305063478637 : Int), 124999999999⟩ ⟨(66440507829097 : Int), 999999999999⟩ ⟨(26419453670363 : Int), 499999999999⟩ ⟨(77696409390747 : Int), 999999999999⟩).map PNode6.src = C549NLI114.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI114.c549Cert C549NLI114.ctxC
      C549NLI114.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI114.c549Cert C549NLI114.ctxC
      C549NLI114.sStepC C549NLI114.preC C549NLI114.hstepC
      C549NLI114.c549Check
      (hpre610_of_preC C549NLI114.piLit C549NLI114.preC fun _ => rfl)
      C549NLI114.piSJet rfl (fun _ _ => rfl) ⟨(8305063478637 : Int), 124999999999⟩ ⟨(66440507829097 : Int), 999999999999⟩ ⟨(26419453670363 : Int), 499999999999⟩ ⟨(77696409390747 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI114.leaf_pos x hmem

/-- Leaf `115` (= `leafB 115`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf115 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 115).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI115.ctxC.D := hx
  have hsrc : (pnodes ⟨(6554835502931 : Int), 99999999999⟩ ⟨(65548355029311 : Int), 999999999999⟩ ⟨(26137899227433 : Int), 499999999999⟩ ⟨(15310668946853 : Int), 199999999999⟩).map PNode6.src = C549NLI115.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI115.c549Cert C549NLI115.ctxC
      C549NLI115.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI115.c549Cert C549NLI115.ctxC
      C549NLI115.sStepC C549NLI115.preC C549NLI115.hstepC
      C549NLI115.c549Check
      (hpre610_of_preC C549NLI115.piLit C549NLI115.preC fun _ => rfl)
      C549NLI115.piSJet rfl (fun _ _ => rfl) ⟨(6554835502931 : Int), 99999999999⟩ ⟨(65548355029311 : Int), 999999999999⟩ ⟨(26137899227433 : Int), 499999999999⟩ ⟨(15310668946853 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI115.leaf_pos x hmem

/-- Leaf `116` (= `leafB 116`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf116 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 116).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI116.ctxC.D := hx
  have hsrc : (pnodes ⟨(66482340633047 : Int), 999999999999⟩ ⟨(8310292579131 : Int), 124999999999⟩ ⟨(2643063507987 : Int), 49999999999⟩ ⟨(19438186240613 : Int), 249999999999⟩).map PNode6.src = C549NLI116.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI116.c549Cert C549NLI116.ctxC
      C549NLI116.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI116.c549Cert C549NLI116.ctxC
      C549NLI116.sStepC C549NLI116.preC C549NLI116.hstepC
      C549NLI116.c549Check
      (hpre610_of_preC C549NLI116.piLit C549NLI116.preC fun _ => rfl)
      C549NLI116.piSJet rfl (fun _ _ => rfl) ⟨(66482340633047 : Int), 999999999999⟩ ⟨(8310292579131 : Int), 124999999999⟩ ⟨(2643063507987 : Int), 49999999999⟩ ⟨(19438186240613 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI116.leaf_pos x hmem

/-- Leaf `117` (= `leafB 117`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf117 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 117).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI117.ctxC.D := hx
  have hsrc : (pnodes ⟨(67980261605171 : Int), 999999999999⟩ ⟨(16995065401293 : Int), 249999999999⟩ ⟨(54627846817111 : Int), 999999999999⟩ ⟨(2472195042481 : Int), 31249999999⟩).map PNode6.src = C549NLI117.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI117.c549Cert C549NLI117.ctxC
      C549NLI117.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI117.c549Cert C549NLI117.ctxC
      C549NLI117.sStepC C549NLI117.preC C549NLI117.hstepC
      C549NLI117.c549Check
      (hpre610_of_preC C549NLI117.piLit C549NLI117.preC fun _ => rfl)
      C549NLI117.piSJet rfl (fun _ _ => rfl) ⟨(67980261605171 : Int), 999999999999⟩ ⟨(16995065401293 : Int), 249999999999⟩ ⟨(54627846817111 : Int), 999999999999⟩ ⟨(2472195042481 : Int), 31249999999⟩ hsrc
  rw [← hgen]
  exact C549NLI117.leaf_pos x hmem

/-- Leaf `118` (= `leafB 118`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf118 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 118).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI118.ctxC.D := hx
  have hsrc : (pnodes ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(27742323426589 : Int), 499999999999⟩ ⟨(80501518584507 : Int), 999999999999⟩).map PNode6.src = C549NLI118.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI118.c549Cert C549NLI118.ctxC
      C549NLI118.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI118.c549Cert C549NLI118.ctxC
      C549NLI118.sStepC C549NLI118.preC C549NLI118.hstepC
      C549NLI118.c549Check
      (hpre610_of_preC C549NLI118.piLit C549NLI118.preC fun _ => rfl)
      C549NLI118.piSJet rfl (fun _ _ => rfl) ⟨(34567037280539 : Int), 499999999999⟩ ⟨(69134074561079 : Int), 999999999999⟩ ⟨(27742323426589 : Int), 499999999999⟩ ⟨(80501518584507 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI118.leaf_pos x hmem

/-- Leaf `119` (= `leafB 119`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf119 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 119).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI119.ctxC.D := hx
  have hsrc : (pnodes ⟨(29252854766233 : Int), 499999999999⟩ ⟨(58505709532467 : Int), 999999999999⟩ ⟨(371955453711 : Int), 7999999999⟩ ⟨(34220256849557 : Int), 499999999999⟩).map PNode6.src = C549NLI119.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI119.c549Cert C549NLI119.ctxC
      C549NLI119.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI119.c549Cert C549NLI119.ctxC
      C549NLI119.sStepC C549NLI119.preC C549NLI119.hstepC
      C549NLI119.c549Check
      (hpre610_of_preC C549NLI119.piLit C549NLI119.preC fun _ => rfl)
      C549NLI119.piSJet rfl (fun _ _ => rfl) ⟨(29252854766233 : Int), 499999999999⟩ ⟨(58505709532467 : Int), 999999999999⟩ ⟨(371955453711 : Int), 7999999999⟩ ⟨(34220256849557 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI119.leaf_pos x hmem

/-- Leaf `120` (= `leafB 120`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf120 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 120).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI120.ctxC.D := hx
  have hsrc : (pnodes ⟨(14885662101499 : Int), 249999999999⟩ ⟨(59542648405997 : Int), 999999999999⟩ ⟨(47280139142287 : Int), 999999999999⟩ ⟨(13935913893371 : Int), 199999999999⟩).map PNode6.src = C549NLI120.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI120.c549Cert C549NLI120.ctxC
      C549NLI120.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI120.c549Cert C549NLI120.ctxC
      C549NLI120.sStepC C549NLI120.preC C549NLI120.hstepC
      C549NLI120.c549Check
      (hpre610_of_preC C549NLI120.piLit C549NLI120.preC fun _ => rfl)
      C549NLI120.piSJet rfl (fun _ _ => rfl) ⟨(14885662101499 : Int), 249999999999⟩ ⟨(59542648405997 : Int), 999999999999⟩ ⟨(47280139142287 : Int), 999999999999⟩ ⟨(13935913893371 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI120.leaf_pos x hmem

/-- Leaf `121` (= `leafB 121`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf121 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 121).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI121.ctxC.D := hx
  have hsrc : (pnodes ⟨(60668619342661 : Int), 999999999999⟩ ⟨(30334309671331 : Int), 499999999999⟩ ⟨(48601445445961 : Int), 999999999999⟩ ⟨(4419091326303 : Int), 62499999999⟩).map PNode6.src = C549NLI121.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI121.c549Cert C549NLI121.ctxC
      C549NLI121.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI121.c549Cert C549NLI121.ctxC
      C549NLI121.sStepC C549NLI121.preC C549NLI121.hstepC
      C549NLI121.c549Check
      (hpre610_of_preC C549NLI121.piLit C549NLI121.preC fun _ => rfl)
      C549NLI121.piSJet rfl (fun _ _ => rfl) ⟨(60668619342661 : Int), 999999999999⟩ ⟨(30334309671331 : Int), 499999999999⟩ ⟨(48601445445961 : Int), 999999999999⟩ ⟨(4419091326303 : Int), 62499999999⟩ hsrc
  rw [← hgen]
  exact C549NLI121.leaf_pos x hmem

/-- Leaf `122` (= `leafB 122`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf122 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 122).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI122.ctxC.D := hx
  have hsrc : (pnodes ⟨(61804868581181 : Int), 999999999999⟩ ⟨(30902434290591 : Int), 499999999999⟩ ⟨(4951146478777 : Int), 99999999999⟩ ⟨(18007460980181 : Int), 249999999999⟩).map PNode6.src = C549NLI122.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI122.c549Cert C549NLI122.ctxC
      C549NLI122.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI122.c549Cert C549NLI122.ctxC
      C549NLI122.sStepC C549NLI122.preC C549NLI122.hstepC
      C549NLI122.c549Check
      (hpre610_of_preC C549NLI122.piLit C549NLI122.preC fun _ => rfl)
      C549NLI122.piSJet rfl (fun _ _ => rfl) ⟨(61804868581181 : Int), 999999999999⟩ ⟨(30902434290591 : Int), 499999999999⟩ ⟨(4951146478777 : Int), 99999999999⟩ ⟨(18007460980181 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI122.leaf_pos x hmem

/-- Leaf `123` (= `leafB 123`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf123 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 123).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI123.ctxC.D := hx
  have hsrc : (pnodes ⟨(60177902207681 : Int), 999999999999⟩ ⟨(30088951103841 : Int), 499999999999⟩ ⟨(9613104281529 : Int), 199999999999⟩ ⟨(70231513439807 : Int), 999999999999⟩).map PNode6.src = C549NLI123.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI123.c549Cert C549NLI123.ctxC
      C549NLI123.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI123.c549Cert C549NLI123.ctxC
      C549NLI123.sStepC C549NLI123.preC C549NLI123.hstepC
      C549NLI123.c549Check
      (hpre610_of_preC C549NLI123.piLit C549NLI123.preC fun _ => rfl)
      C549NLI123.piSJet rfl (fun _ _ => rfl) ⟨(60177902207681 : Int), 999999999999⟩ ⟨(30088951103841 : Int), 499999999999⟩ ⟨(9613104281529 : Int), 199999999999⟩ ⟨(70231513439807 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI123.leaf_pos x hmem

/-- Leaf `124` (= `leafB 124`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf124 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 124).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI124.ctxC.D := hx
  have hsrc : (pnodes ⟨(12293027438533 : Int), 199999999999⟩ ⟨(30732568596333 : Int), 499999999999⟩ ⟨(24556499350647 : Int), 499999999999⟩ ⟨(71720565661413 : Int), 999999999999⟩).map PNode6.src = C549NLI124.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI124.c549Cert C549NLI124.ctxC
      C549NLI124.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI124.c549Cert C549NLI124.ctxC
      C549NLI124.sStepC C549NLI124.preC C549NLI124.hstepC
      C549NLI124.c549Check
      (hpre610_of_preC C549NLI124.piLit C549NLI124.preC fun _ => rfl)
      C549NLI124.piSJet rfl (fun _ _ => rfl) ⟨(12293027438533 : Int), 199999999999⟩ ⟨(30732568596333 : Int), 499999999999⟩ ⟨(24556499350647 : Int), 499999999999⟩ ⟨(71720565661413 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI124.leaf_pos x hmem

/-- Leaf `125` (= `leafB 125`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf125 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 125).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI125.ctxC.D := hx
  have hsrc : (pnodes ⟨(12511302863983 : Int), 199999999999⟩ ⟨(15639128579979 : Int), 249999999999⟩ ⟨(12593960914293 : Int), 249999999999⟩ ⟨(14544977612281 : Int), 199999999999⟩).map PNode6.src = C549NLI125.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI125.c549Cert C549NLI125.ctxC
      C549NLI125.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI125.c549Cert C549NLI125.ctxC
      C549NLI125.sStepC C549NLI125.preC C549NLI125.hstepC
      C549NLI125.c549Check
      (hpre610_of_preC C549NLI125.piLit C549NLI125.preC fun _ => rfl)
      C549NLI125.piSJet rfl (fun _ _ => rfl) ⟨(12511302863983 : Int), 199999999999⟩ ⟨(15639128579979 : Int), 249999999999⟩ ⟨(12593960914293 : Int), 249999999999⟩ ⟨(14544977612281 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI125.leaf_pos x hmem

/-- Leaf `126` (= `leafB 126`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf126 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 126).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI126.ctxC.D := hx
  have hsrc : (pnodes ⟨(6392692809719 : Int), 99999999999⟩ ⟨(63926928097191 : Int), 999999999999⟩ ⟨(6442259340039 : Int), 124999999999⟩ ⟨(74277393101873 : Int), 999999999999⟩).map PNode6.src = C549NLI126.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI126.c549Cert C549NLI126.ctxC
      C549NLI126.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI126.c549Cert C549NLI126.ctxC
      C549NLI126.sStepC C549NLI126.preC C549NLI126.hstepC
      C549NLI126.c549Check
      (hpre610_of_preC C549NLI126.piLit C549NLI126.preC fun _ => rfl)
      C549NLI126.piSJet rfl (fun _ _ => rfl) ⟨(6392692809719 : Int), 99999999999⟩ ⟨(63926928097191 : Int), 999999999999⟩ ⟨(6442259340039 : Int), 124999999999⟩ ⟨(74277393101873 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI126.leaf_pos x hmem

/-- Leaf `127` (= `leafB 127`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf127 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 127).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI127.ctxC.D := hx
  have hsrc : (pnodes ⟨(15090754344641 : Int), 249999999999⟩ ⟨(12072603475713 : Int), 199999999999⟩ ⟨(48123578635403 : Int), 999999999999⟩ ⟨(35254463949307 : Int), 499999999999⟩).map PNode6.src = C549NLI127.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI127.c549Cert C549NLI127.ctxC
      C549NLI127.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI127.c549Cert C549NLI127.ctxC
      C549NLI127.sStepC C549NLI127.preC C549NLI127.hstepC
      C549NLI127.c549Check
      (hpre610_of_preC C549NLI127.piLit C549NLI127.preC fun _ => rfl)
      C549NLI127.piSJet rfl (fun _ _ => rfl) ⟨(15090754344641 : Int), 249999999999⟩ ⟨(12072603475713 : Int), 199999999999⟩ ⟨(48123578635403 : Int), 999999999999⟩ ⟨(35254463949307 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI127.leaf_pos x hmem

/-- Leaf `128` (= `leafB 128`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf128 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 128).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI128.ctxC.D := hx
  have hsrc : (pnodes ⟨(61269134646453 : Int), 999999999999⟩ ⟨(30634567323227 : Int), 499999999999⟩ ⟨(9749533868917 : Int), 199999999999⟩ ⟨(35817169256243 : Int), 499999999999⟩).map PNode6.src = C549NLI128.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI128.c549Cert C549NLI128.ctxC
      C549NLI128.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI128.c549Cert C549NLI128.ctxC
      C549NLI128.sStepC C549NLI128.preC C549NLI128.hstepC
      C549NLI128.c549Check
      (hpre610_of_preC C549NLI128.piLit C549NLI128.preC fun _ => rfl)
      C549NLI128.piSJet rfl (fun _ _ => rfl) ⟨(61269134646453 : Int), 999999999999⟩ ⟨(30634567323227 : Int), 499999999999⟩ ⟨(9749533868917 : Int), 199999999999⟩ ⟨(35817169256243 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI128.leaf_pos x hmem

/-- Leaf `129` (= `leafB 129`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf129 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 129).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI129.ctxC.D := hx
  have hsrc : (pnodes ⟨(7840090441049 : Int), 124999999999⟩ ⟨(62720723528393 : Int), 999999999999⟩ ⟨(50444013361189 : Int), 999999999999⟩ ⟨(14592024994313 : Int), 199999999999⟩).map PNode6.src = C549NLI129.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI129.c549Cert C549NLI129.ctxC
      C549NLI129.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI129.c549Cert C549NLI129.ctxC
      C549NLI129.sStepC C549NLI129.preC C549NLI129.hstepC
      C549NLI129.c549Check
      (hpre610_of_preC C549NLI129.piLit C549NLI129.preC fun _ => rfl)
      C549NLI129.piSJet rfl (fun _ _ => rfl) ⟨(7840090441049 : Int), 124999999999⟩ ⟨(62720723528393 : Int), 999999999999⟩ ⟨(50444013361189 : Int), 999999999999⟩ ⟨(14592024994313 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI129.leaf_pos x hmem

/-- Leaf `130` (= `leafB 130`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf130 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 130).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI130.ctxC.D := hx
  have hsrc : (pnodes ⟨(7969020272883 : Int), 124999999999⟩ ⟨(12750432436613 : Int), 199999999999⟩ ⟨(51224079539733 : Int), 999999999999⟩ ⟨(74194137513273 : Int), 999999999999⟩).map PNode6.src = C549NLI130.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI130.c549Cert C549NLI130.ctxC
      C549NLI130.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI130.c549Cert C549NLI130.ctxC
      C549NLI130.sStepC C549NLI130.preC C549NLI130.hstepC
      C549NLI130.c549Check
      (hpre610_of_preC C549NLI130.piLit C549NLI130.preC fun _ => rfl)
      C549NLI130.piSJet rfl (fun _ _ => rfl) ⟨(7969020272883 : Int), 124999999999⟩ ⟨(12750432436613 : Int), 199999999999⟩ ⟨(51224079539733 : Int), 999999999999⟩ ⟨(74194137513273 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI130.leaf_pos x hmem

/-- Leaf `131` (= `leafB 131`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf131 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 131).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI131.ctxC.D := hx
  have hsrc : (pnodes ⟨(486844704647 : Int), 7812499999⟩ ⟨(62316122194817 : Int), 999999999999⟩ ⟨(2499523032681 : Int), 49999999999⟩ ⟨(290311612291 : Int), 3999999999⟩).map PNode6.src = C549NLI131.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI131.c549Cert C549NLI131.ctxC
      C549NLI131.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI131.c549Cert C549NLI131.ctxC
      C549NLI131.sStepC C549NLI131.preC C549NLI131.hstepC
      C549NLI131.c549Check
      (hpre610_of_preC C549NLI131.piLit C549NLI131.preC fun _ => rfl)
      C549NLI131.piSJet rfl (fun _ _ => rfl) ⟨(486844704647 : Int), 7812499999⟩ ⟨(62316122194817 : Int), 999999999999⟩ ⟨(2499523032681 : Int), 49999999999⟩ ⟨(290311612291 : Int), 3999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI131.leaf_pos x hmem

/-- Leaf `132` (= `leafB 132`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf132 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 132).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI132.ctxC.D := hx
  have hsrc : (pnodes ⟨(63491502400663 : Int), 999999999999⟩ ⟨(7936437800083 : Int), 124999999999⟩ ⟨(50900507309073 : Int), 999999999999⟩ ⟨(18492363474327 : Int), 249999999999⟩).map PNode6.src = C549NLI132.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI132.c549Cert C549NLI132.ctxC
      C549NLI132.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI132.c549Cert C549NLI132.ctxC
      C549NLI132.sStepC C549NLI132.preC C549NLI132.hstepC
      C549NLI132.c549Check
      (hpre610_of_preC C549NLI132.piLit C549NLI132.preC fun _ => rfl)
      C549NLI132.piSJet rfl (fun _ _ => rfl) ⟨(63491502400663 : Int), 999999999999⟩ ⟨(7936437800083 : Int), 124999999999⟩ ⟨(50900507309073 : Int), 999999999999⟩ ⟨(18492363474327 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI132.leaf_pos x hmem

/-- Leaf `133` (= `leafB 133`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf133 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 133).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI133.ctxC.D := hx
  have hsrc : (pnodes ⟨(32419839871797 : Int), 499999999999⟩ ⟨(12967935948719 : Int), 199999999999⟩ ⟨(10493107471501 : Int), 199999999999⟩ ⟨(9400578047629 : Int), 124999999999⟩).map PNode6.src = C549NLI133.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI133.c549Cert C549NLI133.ctxC
      C549NLI133.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI133.c549Cert C549NLI133.ctxC
      C549NLI133.sStepC C549NLI133.preC C549NLI133.hstepC
      C549NLI133.c549Check
      (hpre610_of_preC C549NLI133.piLit C549NLI133.preC fun _ => rfl)
      C549NLI133.piSJet rfl (fun _ _ => rfl) ⟨(32419839871797 : Int), 499999999999⟩ ⟨(12967935948719 : Int), 199999999999⟩ ⟨(10493107471501 : Int), 199999999999⟩ ⟨(9400578047629 : Int), 124999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI133.leaf_pos x hmem

/-- Leaf `134` (= `leafB 134`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf134 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 134).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI134.ctxC.D := hx
  have hsrc : (pnodes ⟨(66123308226043 : Int), 999999999999⟩ ⟨(16530827056511 : Int), 249999999999⟩ ⟨(10701961489427 : Int), 199999999999⟩ ⟨(38344765902543 : Int), 499999999999⟩).map PNode6.src = C549NLI134.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI134.c549Cert C549NLI134.ctxC
      C549NLI134.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI134.c549Cert C549NLI134.ctxC
      C549NLI134.sStepC C549NLI134.preC C549NLI134.hstepC
      C549NLI134.c549Check
      (hpre610_of_preC C549NLI134.piLit C549NLI134.preC fun _ => rfl)
      C549NLI134.piSJet rfl (fun _ _ => rfl) ⟨(66123308226043 : Int), 999999999999⟩ ⟨(16530827056511 : Int), 249999999999⟩ ⟨(10701961489427 : Int), 199999999999⟩ ⟨(38344765902543 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI134.leaf_pos x hmem

/-- Leaf `135` (= `leafB 135`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf135 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 135).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI135.ctxC.D := hx
  have hsrc : (pnodes ⟨(32419839871797 : Int), 499999999999⟩ ⟨(12967935948719 : Int), 199999999999⟩ ⟨(6549862735561 : Int), 124999999999⟩ ⟨(15050213579619 : Int), 199999999999⟩).map PNode6.src = C549NLI135.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI135.c549Cert C549NLI135.ctxC
      C549NLI135.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI135.c549Cert C549NLI135.ctxC
      C549NLI135.sStepC C549NLI135.preC C549NLI135.hstepC
      C549NLI135.c549Check
      (hpre610_of_preC C549NLI135.piLit C549NLI135.preC fun _ => rfl)
      C549NLI135.piSJet rfl (fun _ _ => rfl) ⟨(32419839871797 : Int), 499999999999⟩ ⟨(12967935948719 : Int), 199999999999⟩ ⟨(6549862735561 : Int), 124999999999⟩ ⟨(15050213579619 : Int), 199999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI135.leaf_pos x hmem

/-- Leaf `136` (= `leafB 136`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf136 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 136).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI136.ctxC.D := hx
  have hsrc : (pnodes ⟨(66123308226043 : Int), 999999999999⟩ ⟨(16530827056511 : Int), 249999999999⟩ ⟨(53442243343439 : Int), 999999999999⟩ ⟨(7673663015753 : Int), 99999999999⟩).map PNode6.src = C549NLI136.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI136.c549Cert C549NLI136.ctxC
      C549NLI136.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI136.c549Cert C549NLI136.ctxC
      C549NLI136.sStepC C549NLI136.preC C549NLI136.hstepC
      C549NLI136.c549Check
      (hpre610_of_preC C549NLI136.piLit C549NLI136.preC fun _ => rfl)
      C549NLI136.piSJet rfl (fun _ _ => rfl) ⟨(66123308226043 : Int), 999999999999⟩ ⟨(16530827056511 : Int), 249999999999⟩ ⟨(53442243343439 : Int), 999999999999⟩ ⟨(7673663015753 : Int), 99999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI136.leaf_pos x hmem

/-- Leaf `137` (= `leafB 137`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf137 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 137).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI137.ctxC.D := hx
  have hsrc : (pnodes ⟨(67896383198659 : Int), 999999999999⟩ ⟨(3394819159933 : Int), 49999999999⟩ ⟨(26740934684839 : Int), 499999999999⟩ ⟨(19936661191827 : Int), 249999999999⟩).map PNode6.src = C549NLI137.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI137.c549Cert C549NLI137.ctxC
      C549NLI137.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI137.c549Cert C549NLI137.ctxC
      C549NLI137.sStepC C549NLI137.preC C549NLI137.hstepC
      C549NLI137.c549Check
      (hpre610_of_preC C549NLI137.piLit C549NLI137.preC fun _ => rfl)
      C549NLI137.piSJet rfl (fun _ _ => rfl) ⟨(67896383198659 : Int), 999999999999⟩ ⟨(3394819159933 : Int), 49999999999⟩ ⟨(26740934684839 : Int), 499999999999⟩ ⟨(19936661191827 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI137.leaf_pos x hmem

/-- Leaf `138` (= `leafB 138`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf138 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 138).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI138.ctxC.D := hx
  have hsrc : (pnodes ⟨(33394360522979 : Int), 499999999999⟩ ⟨(66788721045959 : Int), 999999999999⟩ ⟨(54227535835407 : Int), 999999999999⟩ ⟨(77335896420287 : Int), 999999999999⟩).map PNode6.src = C549NLI138.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI138.c549Cert C549NLI138.ctxC
      C549NLI138.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI138.c549Cert C549NLI138.ctxC
      C549NLI138.sStepC C549NLI138.preC C549NLI138.hstepC
      C549NLI138.c549Check
      (hpre610_of_preC C549NLI138.piLit C549NLI138.preC fun _ => rfl)
      C549NLI138.piSJet rfl (fun _ _ => rfl) ⟨(33394360522979 : Int), 499999999999⟩ ⟨(66788721045959 : Int), 999999999999⟩ ⟨(54227535835407 : Int), 999999999999⟩ ⟨(77335896420287 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI138.leaf_pos x hmem

/-- Leaf `139` (= `leafB 139`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf139 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 139).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI139.ctxC.D := hx
  have hsrc : (pnodes ⟨(68291511983323 : Int), 999999999999⟩ ⟨(17072877995831 : Int), 249999999999⟩ ⟨(11101014445927 : Int), 199999999999⟩ ⟨(19758934964213 : Int), 249999999999⟩).map PNode6.src = C549NLI139.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI139.c549Cert C549NLI139.ctxC
      C549NLI139.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI139.c549Cert C549NLI139.ctxC
      C549NLI139.sStepC C549NLI139.preC C549NLI139.hstepC
      C549NLI139.c549Check
      (hpre610_of_preC C549NLI139.piLit C549NLI139.preC fun _ => rfl)
      C549NLI139.piSJet rfl (fun _ _ => rfl) ⟨(68291511983323 : Int), 999999999999⟩ ⟨(17072877995831 : Int), 249999999999⟩ ⟨(11101014445927 : Int), 199999999999⟩ ⟨(19758934964213 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI139.leaf_pos x hmem

/-- Leaf `140` (= `leafB 140`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf140 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 140).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI140.ctxC.D := hx
  have hsrc : (pnodes ⟨(14038126873799 : Int), 199999999999⟩ ⟨(17547658592249 : Int), 249999999999⟩ ⟨(55551397822089 : Int), 999999999999⟩ ⟨(41132385374107 : Int), 499999999999⟩).map PNode6.src = C549NLI140.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI140.c549Cert C549NLI140.ctxC
      C549NLI140.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI140.c549Cert C549NLI140.ctxC
      C549NLI140.sStepC C549NLI140.preC C549NLI140.hstepC
      C549NLI140.c549Check
      (hpre610_of_preC C549NLI140.piLit C549NLI140.preC fun _ => rfl)
      C549NLI140.piSJet rfl (fun _ _ => rfl) ⟨(14038126873799 : Int), 199999999999⟩ ⟨(17547658592249 : Int), 249999999999⟩ ⟨(55551397822089 : Int), 999999999999⟩ ⟨(41132385374107 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI140.leaf_pos x hmem

/-- Leaf `141` (= `leafB 141`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf141 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 141).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI141.ctxC.D := hx
  have hsrc : (pnodes ⟨(66948782160749 : Int), 999999999999⟩ ⟨(267795128643 : Int), 3999999999⟩ ⟨(6787868148689 : Int), 124999999999⟩ ⟨(19389863668551 : Int), 249999999999⟩).map PNode6.src = C549NLI141.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI141.c549Cert C549NLI141.ctxC
      C549NLI141.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI141.c549Cert C549NLI141.ctxC
      C549NLI141.sStepC C549NLI141.preC C549NLI141.hstepC
      C549NLI141.c549Check
      (hpre610_of_preC C549NLI141.piLit C549NLI141.preC fun _ => rfl)
      C549NLI141.piSJet rfl (fun _ _ => rfl) ⟨(66948782160749 : Int), 999999999999⟩ ⟨(267795128643 : Int), 3999999999⟩ ⟨(6787868148689 : Int), 124999999999⟩ ⟨(19389863668551 : Int), 249999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI141.leaf_pos x hmem

/-- Leaf `142` (= `leafB 142`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf142 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 142).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI142.ctxC.D := hx
  have hsrc : (pnodes ⟨(68120068484381 : Int), 999999999999⟩ ⟨(34060034242191 : Int), 499999999999⟩ ⟨(13801790957647 : Int), 249999999999⟩ ⟨(78948442178527 : Int), 999999999999⟩).map PNode6.src = C549NLI142.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI142.c549Cert C549NLI142.ctxC
      C549NLI142.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI142.c549Cert C549NLI142.ctxC
      C549NLI142.sStepC C549NLI142.preC C549NLI142.hstepC
      C549NLI142.c549Check
      (hpre610_of_preC C549NLI142.piLit C549NLI142.preC fun _ => rfl)
      C549NLI142.piSJet rfl (fun _ _ => rfl) ⟨(68120068484381 : Int), 999999999999⟩ ⟨(34060034242191 : Int), 499999999999⟩ ⟨(13801790957647 : Int), 249999999999⟩ ⟨(78948442178527 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI142.leaf_pos x hmem

/-- Leaf `143` (= `leafB 143`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf143 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 143).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI143.ctxC.D := hx
  have hsrc : (pnodes ⟨(14038126873799 : Int), 199999999999⟩ ⟨(17547658592249 : Int), 249999999999⟩ ⟨(55551397822089 : Int), 999999999999⟩ ⟨(41132385374107 : Int), 499999999999⟩).map PNode6.src = C549NLI143.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI143.c549Cert C549NLI143.ctxC
      C549NLI143.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI143.c549Cert C549NLI143.ctxC
      C549NLI143.sStepC C549NLI143.preC C549NLI143.hstepC
      C549NLI143.c549Check
      (hpre610_of_preC C549NLI143.piLit C549NLI143.preC fun _ => rfl)
      C549NLI143.piSJet rfl (fun _ _ => rfl) ⟨(14038126873799 : Int), 199999999999⟩ ⟨(17547658592249 : Int), 249999999999⟩ ⟨(55551397822089 : Int), 999999999999⟩ ⟨(41132385374107 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI143.leaf_pos x hmem

/-- Leaf `144` (= `leafB 144`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf144 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 144).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI144.ctxC.D := hx
  have hsrc : (pnodes ⟨(69177036506443 : Int), 999999999999⟩ ⟨(17294259126611 : Int), 249999999999⟩ ⟨(5643330994077 : Int), 99999999999⟩ ⟨(79913742802829 : Int), 999999999999⟩).map PNode6.src = C549NLI144.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI144.c549Cert C549NLI144.ctxC
      C549NLI144.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI144.c549Cert C549NLI144.ctxC
      C549NLI144.sStepC C549NLI144.preC C549NLI144.hstepC
      C549NLI144.c549Check
      (hpre610_of_preC C549NLI144.piLit C549NLI144.preC fun _ => rfl)
      C549NLI144.piSJet rfl (fun _ _ => rfl) ⟨(69177036506443 : Int), 999999999999⟩ ⟨(17294259126611 : Int), 249999999999⟩ ⟨(5643330994077 : Int), 99999999999⟩ ⟨(79913742802829 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI144.leaf_pos x hmem

/-- Leaf `145` (= `leafB 145`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf145 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 145).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI145.ctxC.D := hx
  have hsrc : (pnodes ⟨(70586950744669 : Int), 999999999999⟩ ⟨(7058695074467 : Int), 99999999999⟩ ⟨(14396293591357 : Int), 249999999999⟩ ⟨(81541295820977 : Int), 999999999999⟩).map PNode6.src = C549NLI145.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI145.c549Cert C549NLI145.ctxC
      C549NLI145.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI145.c549Cert C549NLI145.ctxC
      C549NLI145.sStepC C549NLI145.preC C549NLI145.hstepC
      C549NLI145.c549Check
      (hpre610_of_preC C549NLI145.piLit C549NLI145.preC fun _ => rfl)
      C549NLI145.piSJet rfl (fun _ _ => rfl) ⟨(70586950744669 : Int), 999999999999⟩ ⟨(7058695074467 : Int), 99999999999⟩ ⟨(14396293591357 : Int), 249999999999⟩ ⟨(81541295820977 : Int), 999999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI145.leaf_pos x hmem

/-- Leaf `146` (= `leafB 146`): fleet leaf positivity on the
`F549cert` face. -/
theorem lf146 (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB 146).mem x) :
    0 < C549Align.F549cert x := by
  have hmem : x ∈ C549NLI146.ctxC.D := hx
  have hsrc : (pnodes ⟨(2272527095911 : Int), 31249999999⟩ ⟨(72720867069153 : Int), 999999999999⟩ ⟨(57897143709331 : Int), 999999999999⟩ ⟨(42498734583749 : Int), 499999999999⟩).map PNode6.src = C549NLI146.c549Cert.nodes := rfl
  have hgen : (sRoot C549NLI146.c549Cert C549NLI146.ctxC
      C549NLI146.sStepC).f = C549Align.F549cert :=
    sRoot_f_eq_F549cert_gen C549NLI146.c549Cert C549NLI146.ctxC
      C549NLI146.sStepC C549NLI146.preC C549NLI146.hstepC
      C549NLI146.c549Check
      (hpre610_of_preC C549NLI146.piLit C549NLI146.preC fun _ => rfl)
      C549NLI146.piSJet rfl (fun _ _ => rfl) ⟨(2272527095911 : Int), 31249999999⟩ ⟨(72720867069153 : Int), 999999999999⟩ ⟨(57897143709331 : Int), 999999999999⟩ ⟨(42498734583749 : Int), 499999999999⟩ hsrc
  rw [← hgen]
  exact C549NLI146.leaf_pos x hmem

/- The shard's leaf family, in the `root_covers_full` input shape.

`maxRecDepth` is an elaboration-resource bump only (the 147-way
`Fin` dispatch of the match compiler); the statement and the kernel-checked
proof term are unchanged — same device as `LpIneqProps.lpIneqTable_length`
(`maxRecDepth 2048 in`) and `PackIneqTskXLLIPLSClose` (`maxRecDepth
1000000`, 6,612-leaf assembly). -/
set_option maxRecDepth 10000 in
theorem shard_leaves (j : Fin 147) (x : Fin 6 → ℝ)
    (hx : (CoverTree1983.Shard0000.leafB j).mem x) :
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
  | ⟨j + 147, hj⟩, _ => exact absurd hj (by omega)  -- unreachable (isLt)

#print axioms shard_leaves

end Shard0000
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
