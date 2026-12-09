/-
Kepler.Text.TaylorSecond.NLI6.C3296257235.Common — lane `lp-batchA-close-w1` (2026-12-09).

Shared certificate builders, per-combo preC/shape proofs, single-decision `boxOkB`
context, packed K2T leaf terminals and wing-domain pruning for p1 / LP #88 (3296257235).

Generated whole-file by `emit_part2.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorSecond.NLI6.C3296257235.Align
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2T

namespace Kepler.Text.TaylorSecond.NLI6.C3296257235

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ toQ_le toQ_lt toQ_sub toQ_dZero)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6 mkCtx)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755

set_option autoImplicit false

/-! ## 1. The parameterized node list -/
def nodesPre : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 33, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 35, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 50, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 55, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 63, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 61, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 12, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 66, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 69, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 67, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkSqrt0 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 53, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def nodesMid0 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 73, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkSqrt1 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 1, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrt2 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 2, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def mkSqrt3 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 3, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def nodesMid3 : List (NNode 6) := [
    ⟨4, 75, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 78, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 59, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkAtn0 (o0 : Nat) : NNode 6 :=
  ⟨o0, 80, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def mkAtn1 (o1 : Nat) : NNode 6 :=
  ⟨o1, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def mkAtn2 (o2 : Nat) : NNode 6 :=
  ⟨o2, 88, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def nodesPost0 : List (NNode 6) := [
    ⟨4, 76, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def nodesPost1 : List (NNode 6) := [
    ⟨4, 77, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 86, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 71, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def nodesPost2 : List (NNode 6) := [
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.piLit⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 91, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 92, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 92, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 92, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 75, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 96, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 76, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 98, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 77, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 100, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 97, 99, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 102, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.const1Lit⟩,
    ⟨4, 104, 105, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 106, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(813 : Int), 499⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 108, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 109, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 110, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(813 : Int), 999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.sol0Lit⟩,
    ⟨3, 113, 114, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(-77 : Int), 99⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 115, 116, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 111, 107, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 118, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]

def mkNodes (s00 s01 s02 s03 s10 s11 s12 s13 s20 s21 s22 s23 s30 s31 s32 s33 : QR) (o0 o1 o2 : Nat) : List (NNode 6) :=
    nodesPre ++
    [mkSqrt0 s00 s01 s02 s03] ++
    nodesMid0 ++
    [mkSqrt1 s10 s11 s12 s13] ++
    [mkSqrt2 s20 s21 s22 s23] ++
    [mkSqrt3 s30 s31 s32 s33] ++
    nodesMid3 ++
    [mkAtn0 o0] ++
    nodesPost0 ++
    [mkAtn1 o1] ++
    nodesPost1 ++
    [mkAtn2 o2] ++
    nodesPost2

def mkCert (lo hi cq wq : Fin 6 → QR) (sq : Fin 4 → Fin 4 → QR) (o0 o1 o2 : Nat) : NLICert6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := mkNodes (sq 0 0) (sq 0 1) (sq 0 2) (sq 0 3) (sq 1 0) (sq 1 1) (sq 1 2) (sq 1 3)
    (sq 2 0) (sq 2 1) (sq 2 2) (sq 2 3) (sq 3 0) (sq 3 1) (sq 3 2) (sq 3 3) o0 o1 o2

/-! ## 2. Leaf-independent `preC` and `nodeShape` theorems -/
private theorem nodesPre_preC : nodesPre.all preC = true := by decide +kernel
private theorem nodesMid0_preC : nodesMid0.all preC = true := by decide +kernel
private theorem nodesMid3_preC : nodesMid3.all preC = true := by decide +kernel
private theorem nodesPost0_preC : nodesPost0.all preC = true := by decide +kernel
private theorem nodesPost1_preC : nodesPost1.all preC = true := by decide +kernel
private theorem nodesPost2_preC : nodesPost2.all preC = true := by decide +kernel
private theorem mkSqrt0_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrt0 s0 s1 s2 s3) = true := rfl
private theorem mkSqrt0_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrt0 s0 s1 s2 s3) = ⟨6, 53, 0, dZero⟩ := rfl
private theorem mkSqrt1_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrt1 s0 s1 s2 s3) = true := rfl
private theorem mkSqrt1_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrt1 s0 s1 s2 s3) = ⟨6, 1, 0, dZero⟩ := rfl
private theorem mkSqrt2_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrt2 s0 s1 s2 s3) = true := rfl
private theorem mkSqrt2_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrt2 s0 s1 s2 s3) = ⟨6, 2, 0, dZero⟩ := rfl
private theorem mkSqrt3_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrt3 s0 s1 s2 s3) = true := rfl
private theorem mkSqrt3_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrt3 s0 s1 s2 s3) = ⟨6, 3, 0, dZero⟩ := rfl
private theorem mkAtn0_preC0 : preC (mkAtn0 11) = true := rfl
private theorem mkAtn0_shape0 : nodeShape (mkAtn0 11) = ⟨11, 80, 0, dZero⟩ := rfl
private theorem mkAtn1_preC0 : preC (mkAtn1 11) = true := rfl
private theorem mkAtn1_shape0 : nodeShape (mkAtn1 11) = ⟨11, 84, 0, dZero⟩ := rfl
private theorem mkAtn2_preC0 : preC (mkAtn2 11) = true := rfl
private theorem mkAtn2_shape0 : nodeShape (mkAtn2 11) = ⟨11, 88, 0, dZero⟩ := rfl
private theorem mkAtn0_preC1 : preC (mkAtn0 12) = true := rfl
private theorem mkAtn0_shape1 : nodeShape (mkAtn0 12) = ⟨12, 80, 0, dZero⟩ := rfl
private theorem mkAtn1_preC1 : preC (mkAtn1 11) = true := rfl
private theorem mkAtn1_shape1 : nodeShape (mkAtn1 11) = ⟨11, 84, 0, dZero⟩ := rfl
private theorem mkAtn2_preC1 : preC (mkAtn2 11) = true := rfl
private theorem mkAtn2_shape1 : nodeShape (mkAtn2 11) = ⟨11, 88, 0, dZero⟩ := rfl
private theorem mkAtn0_preC2 : preC (mkAtn0 12) = true := rfl
private theorem mkAtn0_shape2 : nodeShape (mkAtn0 12) = ⟨12, 80, 0, dZero⟩ := rfl
private theorem mkAtn1_preC2 : preC (mkAtn1 12) = true := rfl
private theorem mkAtn1_shape2 : nodeShape (mkAtn1 12) = ⟨12, 84, 0, dZero⟩ := rfl
private theorem mkAtn2_preC2 : preC (mkAtn2 11) = true := rfl
private theorem mkAtn2_shape2 : nodeShape (mkAtn2 11) = ⟨11, 88, 0, dZero⟩ := rfl

theorem mkNodes0_preC (s : Fin 4 → Fin 4 → QR) :
    (mkNodes (s 0 0) (s 0 1) (s 0 2) (s 0 3) (s 1 0) (s 1 1) (s 1 2) (s 1 3)
      (s 2 0) (s 2 1) (s 2 2) (s 2 3) (s 3 0) (s 3 1) (s 3 2) (s 3 3)
      11 11 11).all preC = true := by
  simp only [mkNodes, List.all_append, List.all_cons, List.all_nil,
    nodesPre_preC, mkSqrt0_preC, mkSqrt1_preC, mkSqrt2_preC, mkSqrt3_preC, mkAtn0_preC0, mkAtn1_preC0, mkAtn2_preC0, nodesMid0_preC, nodesMid3_preC, nodesPost0_preC, nodesPost1_preC, nodesPost2_preC]
  trivial

theorem mkNodes0_shape (s : Fin 4 → Fin 4 → QR) :
    (mkNodes (s 0 0) (s 0 1) (s 0 2) (s 0 3) (s 1 0) (s 1 1) (s 1 2) (s 1 3)
      (s 2 0) (s 2 1) (s 2 2) (s 2 3) (s 3 0) (s 3 1) (s 3 2) (s 3 3)
      11 11 11).map nodeShape = templateShapes0 := by
  simp only [mkNodes, List.map_append, List.map_cons, List.map_nil,
    mkSqrt0_shape, mkSqrt1_shape, mkSqrt2_shape, mkSqrt3_shape, mkAtn0_shape0, mkAtn1_shape0, mkAtn2_shape0]
  rfl

theorem mkNodes1_preC (s : Fin 4 → Fin 4 → QR) :
    (mkNodes (s 0 0) (s 0 1) (s 0 2) (s 0 3) (s 1 0) (s 1 1) (s 1 2) (s 1 3)
      (s 2 0) (s 2 1) (s 2 2) (s 2 3) (s 3 0) (s 3 1) (s 3 2) (s 3 3)
      12 11 11).all preC = true := by
  simp only [mkNodes, List.all_append, List.all_cons, List.all_nil,
    nodesPre_preC, mkSqrt0_preC, mkSqrt1_preC, mkSqrt2_preC, mkSqrt3_preC, mkAtn0_preC1, mkAtn1_preC1, mkAtn2_preC1, nodesMid0_preC, nodesMid3_preC, nodesPost0_preC, nodesPost1_preC, nodesPost2_preC]
  trivial

theorem mkNodes1_shape (s : Fin 4 → Fin 4 → QR) :
    (mkNodes (s 0 0) (s 0 1) (s 0 2) (s 0 3) (s 1 0) (s 1 1) (s 1 2) (s 1 3)
      (s 2 0) (s 2 1) (s 2 2) (s 2 3) (s 3 0) (s 3 1) (s 3 2) (s 3 3)
      12 11 11).map nodeShape = templateShapes1 := by
  simp only [mkNodes, List.map_append, List.map_cons, List.map_nil,
    mkSqrt0_shape, mkSqrt1_shape, mkSqrt2_shape, mkSqrt3_shape, mkAtn0_shape1, mkAtn1_shape1, mkAtn2_shape1]
  rfl

theorem mkNodes2_preC (s : Fin 4 → Fin 4 → QR) :
    (mkNodes (s 0 0) (s 0 1) (s 0 2) (s 0 3) (s 1 0) (s 1 1) (s 1 2) (s 1 3)
      (s 2 0) (s 2 1) (s 2 2) (s 2 3) (s 3 0) (s 3 1) (s 3 2) (s 3 3)
      12 12 11).all preC = true := by
  simp only [mkNodes, List.all_append, List.all_cons, List.all_nil,
    nodesPre_preC, mkSqrt0_preC, mkSqrt1_preC, mkSqrt2_preC, mkSqrt3_preC, mkAtn0_preC2, mkAtn1_preC2, mkAtn2_preC2, nodesMid0_preC, nodesMid3_preC, nodesPost0_preC, nodesPost1_preC, nodesPost2_preC]
  trivial

theorem mkNodes2_shape (s : Fin 4 → Fin 4 → QR) :
    (mkNodes (s 0 0) (s 0 1) (s 0 2) (s 0 3) (s 1 0) (s 1 1) (s 1 2) (s 1 3)
      (s 2 0) (s 2 1) (s 2 2) (s 2 3) (s 3 0) (s 3 1) (s 3 2) (s 3 3)
      12 12 11).map nodeShape = templateShapes2 := by
  simp only [mkNodes, List.map_append, List.map_cons, List.map_nil,
    mkSqrt0_shape, mkSqrt1_shape, mkSqrt2_shape, mkSqrt3_shape, mkAtn0_shape2, mkAtn1_shape2, mkAtn2_shape2]
  rfl

/-! ## 3. Single-decision `QR` box checker -/

def boxOkB (lo hi cq wq : Fin 6 → QR) : Bool :=
  (List.finRange 6).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    dZero.le (wq i))

theorem boxOkB_all {{lo hi cq wq : Fin 6 → QR}} (h : boxOkB lo hi cq wq = true) (i : Fin 6) :
    (lo i).toQ ≤ (cq i).toQ ∧ (cq i).toQ ≤ (hi i).toQ ∧
    (cq i).toQ - (lo i).toQ ≤ (wq i).toQ ∧ (hi i).toQ - (cq i).toQ ≤ (wq i).toQ ∧
    (0 : ℚ) ≤ (wq i).toQ := by
  have hi_b := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi_b
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hi_b
  refine ⟨(toQ_le _ _).mp h1, (toQ_le _ _).mp h2, ?_, ?_, ?_⟩
  · have h3' := (toQ_le _ _).mp h3
    rwa [toQ_sub] at h3'
  · have h4' := (toQ_le _ _).mp h4
    rwa [toQ_sub] at h4'
  · have h5' := (toQ_le _ _).mp h5
    rwa [toQ_dZero] at h5'

theorem dBoxOK_of_boxOkB (cert : NLICert6) (h : boxOkB cert.lo cert.hi cert.cq cert.wq = true) :
    NLI6.dBoxOK cert = true := by
  unfold NLI6.dBoxOK
  apply List.all_eq_true.mpr
  intro i _
  have ha := boxOkB_all h i
  exact (toQ_le _ _).mpr (le_trans ha.1 ha.2.1)

noncomputable def mkCtxOf (cert : NLICert6)
    (h : boxOkB cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkB_all h i).1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkB_all h i).2.2.2.1)

/-! ## 4. Wing-domain pruning and leaf terminals -/

/-- The ℤ₂ wing-swap fundamental domain (`x1 ≤ x2`, 0-indexed slots). -/
def wingDom (x : Fin 6 → ℝ) : Prop := x 1 ≤ x 2

/-- Pruned leaf: `x 2 < x 1` holds pointwise on the box, so `wingDom` is vacuous. -/
theorem prunedLeaf (b : Box6) (hsep : (b.hi 2).lt (b.lo 1) = true) :
    ∀ x, b.mem x → wingDom x → 0 < targetFun x := by
  intro x hx hd
  have hltQ : (b.hi 2).toQ < (b.lo 1).toQ := (toQ_lt _ _).mp hsep
  have hltR : ((b.hi 2).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by exact_mod_cast hltQ
  have h1 : ((b.lo 1).toQ : ℝ) ≤ x 1 := (hx 1).1
  have h2 : x 2 ≤ ((b.hi 2).toQ : ℝ) := (hx 2).2
  have hx12 : x 1 ≤ x 2 := hd
  linarith

/-- Certified leaf terminal for tag combo (11, 11, 11). -/
theorem leafBank0 (lo hi cq wq : Fin 6 → QR) (sq : Fin 4 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755
      (wp755 (mkCert lo hi cq wq sq 11 11 11))
      (mkCert lo hi cq wq sq 11 11 11) = true) :
    ∀ x, (Box6.mk lo hi).mem x → wingDom x → 0 < targetFun x := by
  let cert := mkCert lo hi cq wq sq 11 11 11
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert
      (fun i => (boxOkB_all hok i).2.2.2.2)
      (mkNodes0_preC sq)
      (dBoxOK_of_boxOkB cert hok)
      hpack
  have hpos := leaf_target_pos0 cert (mkCtxOf cert hok) hchk (mkNodes0_shape sq)
  intro x hx _
  exact hpos x hx

/-- Certified leaf terminal for tag combo (12, 11, 11). -/
theorem leafBank1 (lo hi cq wq : Fin 6 → QR) (sq : Fin 4 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755
      (wp755 (mkCert lo hi cq wq sq 12 11 11))
      (mkCert lo hi cq wq sq 12 11 11) = true) :
    ∀ x, (Box6.mk lo hi).mem x → wingDom x → 0 < targetFun x := by
  let cert := mkCert lo hi cq wq sq 12 11 11
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert
      (fun i => (boxOkB_all hok i).2.2.2.2)
      (mkNodes1_preC sq)
      (dBoxOK_of_boxOkB cert hok)
      hpack
  have hpos := leaf_target_pos1 cert (mkCtxOf cert hok) hchk (mkNodes1_shape sq)
  intro x hx _
  exact hpos x hx

/-- Certified leaf terminal for tag combo (12, 12, 11). -/
theorem leafBank2 (lo hi cq wq : Fin 6 → QR) (sq : Fin 4 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755
      (wp755 (mkCert lo hi cq wq sq 12 12 11))
      (mkCert lo hi cq wq sq 12 12 11) = true) :
    ∀ x, (Box6.mk lo hi).mem x → wingDom x → 0 < targetFun x := by
  let cert := mkCert lo hi cq wq sq 12 12 11
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert
      (fun i => (boxOkB_all hok i).2.2.2.2)
      (mkNodes2_preC sq)
      (dBoxOK_of_boxOkB cert hok)
      hpack
  have hpos := leaf_target_pos2 cert (mkCtxOf cert hok) hchk (mkNodes2_shape sq)
  intro x hx _
  exact hpos x hx

#print axioms prunedLeaf
#print axioms leafBank0
#print axioms leafBank1
#print axioms leafBank2

end Kepler.Text.TaylorSecond.NLI6.C3296257235