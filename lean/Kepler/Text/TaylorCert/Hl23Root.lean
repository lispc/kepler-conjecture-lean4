/-
Kepler.Text.TaylorCert.Hl23Root — lane `iyouobf-hl23-assembly-w1` (2026-12-03).

End-to-end hL23 assembly: the 34-leaf B&B cover (reconstructed from the
tight-atan 34-leaf table) as a `PosTree6` over `Box6`, `coversB` by `rfl`,
and the final `bank_TSKAJXYIYOUOBFsharpv2` closure through
`IysSlotsCond.bank_TSKAJXYIYOUOBFsharpv2_of_l23`.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.Hl23Align
import Kepler.Text.TaylorCert.Hl23Leaf2
import Kepler.Text.IysSlotsCond
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorCert.Hl23Leaf0
import Kepler.Text.TaylorCert.Hl23Leaf1
import Kepler.Text.TaylorCert.Hl23Leaf3
import Kepler.Text.TaylorCert.Hl23Leaf4
import Kepler.Text.TaylorCert.Hl23Leaf5
import Kepler.Text.TaylorCert.Hl23Leaf6
import Kepler.Text.TaylorCert.Hl23Leaf7
import Kepler.Text.TaylorCert.Hl23Leaf8
import Kepler.Text.TaylorCert.Hl23Leaf9
import Kepler.Text.TaylorCert.Hl23Leaf10
import Kepler.Text.TaylorCert.Hl23Leaf11
import Kepler.Text.TaylorCert.Hl23Leaf12
import Kepler.Text.TaylorCert.Hl23Leaf13
import Kepler.Text.TaylorCert.Hl23Leaf14
import Kepler.Text.TaylorCert.Hl23Leaf15
import Kepler.Text.TaylorCert.Hl23Leaf16
import Kepler.Text.TaylorCert.Hl23Leaf17
import Kepler.Text.TaylorCert.Hl23Leaf18
import Kepler.Text.TaylorCert.Hl23Leaf19
import Kepler.Text.TaylorCert.Hl23Leaf20
import Kepler.Text.TaylorCert.Hl23Leaf21
import Kepler.Text.TaylorCert.Hl23Leaf22
import Kepler.Text.TaylorCert.Hl23Leaf23
import Kepler.Text.TaylorCert.Hl23Leaf24
import Kepler.Text.TaylorCert.Hl23Leaf25
import Kepler.Text.TaylorCert.Hl23Leaf26
import Kepler.Text.TaylorCert.Hl23Leaf27
import Kepler.Text.TaylorCert.Hl23Leaf28
import Kepler.Text.TaylorCert.Hl23Leaf29
import Kepler.Text.TaylorCert.Hl23Leaf30
import Kepler.Text.TaylorCert.Hl23Leaf31
import Kepler.Text.TaylorCert.Hl23Leaf32
import Kepler.Text.TaylorCert.Hl23Leaf33

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.Hl23Root

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)
open Kepler.Text.Hl23
open Kepler.NliBanks17

/-! ## Boxes and the 34-leaf cover tree -/

def mkBox (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Box6 :=
  ⟨![l0, l1, l2, l3, l4, l5], ![h0, h1, h2, h3, h4, h5]⟩

theorem hl23l2_hsub :
    (2.6508 : ℝ) ≤ ((Kepler.Text.Hl23Leaf2.hl23l2Cert.lo 0).toQ : ℝ) ∧
      ((Kepler.Text.Hl23Leaf2.hl23l2Cert.hi 0).toQ : ℝ) ≤ (2828427124747 : ℝ) / 1000000000000 ∧
      (2.05 : ℝ) ≤ ((Kepler.Text.Hl23Leaf2.hl23l2Cert.lo 3).toQ : ℝ) ∧
      ((Kepler.Text.Hl23Leaf2.hl23l2Cert.hi 3).toQ : ℝ) ≤ (15397 : ℝ) / 6250 := by
  have e0 : (Kepler.Text.Hl23Leaf2.hl23l2Cert.lo 0 : QR) = ⟨(6627 : Int), 2499⟩ := by decide
  have e1 : (Kepler.Text.Hl23Leaf2.hl23l2Cert.hi 0 : QR) = ⟨(1369806781187 : Int), 499999999999⟩ := by decide
  have e3 : (Kepler.Text.Hl23Leaf2.hl23l2Cert.lo 3 : QR) = ⟨(210169 : Int), 99999⟩ := by decide
  have e4 : (Kepler.Text.Hl23Leaf2.hl23l2Cert.hi 3 : QR) = ⟨(107669 : Int), 49999⟩ := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; norm_num [QR.toQ]
  · rw [e1]; norm_num [QR.toQ]
  · rw [e3]; norm_num [QR.toQ]
  · rw [e4]; norm_num [QR.toQ]

theorem hl23l2_target :
    ∀ x ∈ Kepler.Text.Hl23Leaf2.hl23l2Ctx.D, 0 < targetFun x :=
  leaf_target_pos Kepler.Text.Hl23Leaf2.hl23l2Cert
    Kepler.Text.Hl23Leaf2.hl23l2_cq_low Kepler.Text.Hl23Leaf2.hl23l2_cq_high
    Kepler.Text.Hl23Leaf2.hl23l2_w_ge_lo Kepler.Text.Hl23Leaf2.hl23l2_w_ge_hi
    Kepler.Text.Hl23Leaf2.hl23l2Check (by decide +kernel) hl23l2_hsub

def b0 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b1 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b2 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b3 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b4 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b5 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b6 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b7 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b8 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b9 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b10 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b11 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b12 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b13 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b14 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b15 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b16 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b17 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b18 : Box6 := mkBox ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b19 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b20 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b21 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b22 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b23 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b24 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b25 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b26 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b27 : Box6 := mkBox ⟨(2695206781187 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b28 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b29 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b30 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b31 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b32 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b33 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b34 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b35 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b36 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b37 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b38 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b39 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b40 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b41 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b42 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b43 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b44 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b45 : Box6 := mkBox ⟨(1369806781187 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b46 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b47 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(41 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b48 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b49 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(210169 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b50 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b51 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(107669 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b52 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b53 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(220507 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b54 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b55 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(56419 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b56 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b57 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(46169 : Int), 19999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b58 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b59 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(118007 : Int), 49999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(477197 : Int), 199999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b60 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(477197 : Int), 199999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b61 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(477197 : Int), 199999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b62 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b63 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(241183 : Int), 99999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b64 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b65 : Box6 := mkBox ⟨(69600508589 : Int), 24999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(1403111867077 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩
def b66 : Box6 := mkBox ⟨(1403111867077 : Int), 499999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(97507 : Int), 39999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩

/-- The 34-leaf cover tree. -/
def hl23Tree : PosTree6 (fun x => 0 < targetFun x) :=
  (.node b0 0 ⟨(1369806781187 : Int), 499999999999⟩ (.node b1 3 ⟨(210169 : Int), 99999⟩ (.node b2 0 ⟨(2695206781187 : Int), 999999999999⟩ (.leaf b3 (fun x hx => Kepler.Text.Hl23Leaf0.hl23l0_target x hx)) (.leaf b4 (fun x hx => Kepler.Text.Hl23Leaf1.hl23l1_target x hx))) (.node b5 3 ⟨(107669 : Int), 49999⟩ (.leaf b6 (fun x hx => hl23l2_target x hx)) (.node b7 3 ⟨(220507 : Int), 99999⟩ (.leaf b8 (fun x hx => Kepler.Text.Hl23Leaf7.hl23l7_target x hx)) (.node b9 3 ⟨(56419 : Int), 24999⟩ (.leaf b10 (fun x hx => Kepler.Text.Hl23Leaf8.hl23l8_target x hx)) (.node b11 0 ⟨(2695206781187 : Int), 999999999999⟩ (.node b12 3 ⟨(46169 : Int), 19999⟩ (.leaf b13 (fun x hx => Kepler.Text.Hl23Leaf13.hl23l13_target x hx)) (.node b14 3 ⟨(118007 : Int), 49999⟩ (.leaf b15 (fun x hx => Kepler.Text.Hl23Leaf15.hl23l15_target x hx)) (.node b16 3 ⟨(241183 : Int), 99999⟩ (.leaf b17 (fun x hx => Kepler.Text.Hl23Leaf21.hl23l21_target x hx)) (.leaf b18 (fun x hx => Kepler.Text.Hl23Leaf23.hl23l23_target x hx))))) (.node b19 3 ⟨(46169 : Int), 19999⟩ (.leaf b20 (fun x hx => Kepler.Text.Hl23Leaf14.hl23l14_target x hx)) (.node b21 3 ⟨(118007 : Int), 49999⟩ (.leaf b22 (fun x hx => Kepler.Text.Hl23Leaf16.hl23l16_target x hx)) (.node b23 3 ⟨(241183 : Int), 99999⟩ (.leaf b24 (fun x hx => Kepler.Text.Hl23Leaf22.hl23l22_target x hx)) (.node b25 3 ⟨(97507 : Int), 39999⟩ (.leaf b26 (fun x hx => Kepler.Text.Hl23Leaf24.hl23l24_target x hx)) (.leaf b27 (fun x hx => Kepler.Text.Hl23Leaf25.hl23l25_target x hx))))))))))) (.node b28 0 ⟨(69600508589 : Int), 24999999999⟩ (.node b29 3 ⟨(210169 : Int), 99999⟩ (.leaf b30 (fun x hx => Kepler.Text.Hl23Leaf3.hl23l3_target x hx)) (.node b31 3 ⟨(107669 : Int), 49999⟩ (.leaf b32 (fun x hx => Kepler.Text.Hl23Leaf5.hl23l5_target x hx)) (.node b33 3 ⟨(220507 : Int), 99999⟩ (.leaf b34 (fun x hx => Kepler.Text.Hl23Leaf9.hl23l9_target x hx)) (.node b35 3 ⟨(56419 : Int), 24999⟩ (.leaf b36 (fun x hx => Kepler.Text.Hl23Leaf11.hl23l11_target x hx)) (.node b37 3 ⟨(46169 : Int), 19999⟩ (.leaf b38 (fun x hx => Kepler.Text.Hl23Leaf17.hl23l17_target x hx)) (.node b39 3 ⟨(118007 : Int), 49999⟩ (.leaf b40 (fun x hx => Kepler.Text.Hl23Leaf19.hl23l19_target x hx)) (.node b41 3 ⟨(241183 : Int), 99999⟩ (.leaf b42 (fun x hx => Kepler.Text.Hl23Leaf26.hl23l26_target x hx)) (.node b43 3 ⟨(97507 : Int), 39999⟩ (.leaf b44 (fun x hx => Kepler.Text.Hl23Leaf29.hl23l29_target x hx)) (.leaf b45 (fun x hx => Kepler.Text.Hl23Leaf30.hl23l30_target x hx)))))))))) (.node b46 3 ⟨(210169 : Int), 99999⟩ (.leaf b47 (fun x hx => Kepler.Text.Hl23Leaf4.hl23l4_target x hx)) (.node b48 3 ⟨(107669 : Int), 49999⟩ (.leaf b49 (fun x hx => Kepler.Text.Hl23Leaf6.hl23l6_target x hx)) (.node b50 3 ⟨(220507 : Int), 99999⟩ (.leaf b51 (fun x hx => Kepler.Text.Hl23Leaf10.hl23l10_target x hx)) (.node b52 3 ⟨(56419 : Int), 24999⟩ (.leaf b53 (fun x hx => Kepler.Text.Hl23Leaf12.hl23l12_target x hx)) (.node b54 3 ⟨(46169 : Int), 19999⟩ (.leaf b55 (fun x hx => Kepler.Text.Hl23Leaf18.hl23l18_target x hx)) (.node b56 3 ⟨(118007 : Int), 49999⟩ (.leaf b57 (fun x hx => Kepler.Text.Hl23Leaf20.hl23l20_target x hx)) (.node b58 3 ⟨(477197 : Int), 199999⟩ (.leaf b59 (fun x hx => Kepler.Text.Hl23Leaf27.hl23l27_target x hx)) (.node b60 3 ⟨(241183 : Int), 99999⟩ (.leaf b61 (fun x hx => Kepler.Text.Hl23Leaf28.hl23l28_target x hx)) (.node b62 3 ⟨(97507 : Int), 39999⟩ (.leaf b63 (fun x hx => Kepler.Text.Hl23Leaf31.hl23l31_target x hx)) (.node b64 0 ⟨(1403111867077 : Int), 499999999999⟩ (.leaf b65 (fun x hx => Kepler.Text.Hl23Leaf32.hl23l32_target x hx)) (.leaf b66 (fun x hx => Kepler.Text.Hl23Leaf33.hl23l33_target x hx))))))))))))))

/-- One kernel reduction checks the whole tree. -/
theorem hl23Tree_coversB : hl23Tree.coversB = true := by rfl

/-- Root theorem: positivity on the whole root box. -/
theorem root_pos (x : Fin 6 → ℝ) (hx : b0.mem x) : 0 < targetFun x :=
  PosTree6.covers_point hl23Tree hl23Tree_coversB hx

/-- **hL23**: `0 < gamma4fgcy y1 2 2 y4 2 2 lmfun` on the frozen box. -/
theorem hL23 : ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    (2.05 : ℝ) ≤ y4 → y4 ≤ 2 * hminus → 0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := by
  intro y1 y4 h1 h1' h4 h4'
  have hx0lo : ((b0.lo 0).toQ : ℝ) ≤ y1 := by
    have e : (b0.lo 0 : QR) = ⟨(6627 : Int), 2499⟩ := by decide
    rw [e]; norm_num [QR.toQ]
    have h : 2 * hplus = (2.6508 : ℝ) := iys_two_hplus
    linarith
  have hx0hi : y1 ≤ ((b0.hi 0).toQ : ℝ) := by
    have e : (b0.hi 0 : QR) = ⟨(2828427124747 : Int), 999999999999⟩ := by decide
    rw [e]; norm_num [QR.toQ]
    have hs : Real.sqrt 8 ≤ (2.828427124747 : ℝ) := by
      have hr : (0 : ℝ) < 2.828427124747 := by norm_num
      rw [← Real.sqrt_sq hr.le]
      apply Real.sqrt_le_sqrt
      norm_num
    linarith
  have hx3lo : ((b0.lo 3).toQ : ℝ) ≤ y4 := by
    have e : (b0.lo 3 : QR) = ⟨(41 : Int), 19⟩ := by decide
    rw [e]; norm_num [QR.toQ]
    have h : (2.05 : ℝ) = 41 / 20 := by norm_num
    linarith
  have hx3hi : y4 ≤ ((b0.hi 3).toQ : ℝ) := by
    have e : (b0.hi 3 : QR) = ⟨(15397 : Int), 6249⟩ := by decide
    rw [e]; norm_num [QR.toQ]
    have h : 2 * hminus ≤ (2.46352 : ℝ) := (nb17_two_hminus_bounds).2
    have h' : (2.46352 : ℝ) = 15397 / 6250 := by norm_num
    linarith
  have hx : b0.mem ![y1, 2, 2, y4, 2, 2] := by
    intro i
    fin_cases i
    · exact ⟨hx0lo, hx0hi⟩
    · norm_num [b0, mkBox, QR.toQ]
    · norm_num [b0, mkBox, QR.toQ]
    · exact ⟨hx3lo, hx3hi⟩
    · norm_num [b0, mkBox, QR.toQ]
    · norm_num [b0, mkBox, QR.toQ]
  have hp := root_pos ![y1, 2, 2, y4, 2, 2] hx
  simpa [targetFun] using hp

/-- The hL23 value slot closes `bank_TSKAJXYIYOUOBFsharpv2`. -/
theorem hl23_bank : bank_TSKAJXYIYOUOBFsharpv2 :=
  Kepler.Text.bank_TSKAJXYIYOUOBFsharpv2_of_l23 hL23

#print axioms hL23
#print axioms hl23_bank

end Kepler.Text.Hl23Root

