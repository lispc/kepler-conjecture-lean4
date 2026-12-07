/-
T11 B-farm entry `6762190381` NLI6 leaf `Leaf122` (lane `t11-cayley-geom-land-w1`,
2026-12-01). Disjunct 1, atan pattern 10_11_11, box depth 10,
nodes 190. Python-side slack: 0.0769278815.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP6762190381
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT6762190381

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L6762190381
namespace Leaf122

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafHi : Fin 6 → QR := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafCq : Fin 6 → QR := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, piLit⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 14, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 17, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 26, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 34, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 42, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 43, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 50, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 46, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 45, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 59, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 61, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 55, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 66, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 65, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 70, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 69, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 74, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 73, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 78, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 77, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 82, 0, ⟨(72475664138213 : Int), 999999999999⟩, ⟨(36237832069107 : Int), 499999999999⟩, ⟨(12983699889897 : Int), 199999999999⟩, ⟨(79316027470981 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 83, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 33, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 85, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 5, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 88, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 92, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 97, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 18, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 99, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 103, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 104, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 105, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 107, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 108, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 102, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 113, 114, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 115, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 116, 0, ⟨(72475664138213 : Int), 999999999999⟩, ⟨(36237832069107 : Int), 499999999999⟩, ⟨(63513742314727 : Int), 999999999999⟩, ⟨(80445312615023 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 117, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 118, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 119, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 90, 120, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 87, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 123, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 126, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 127, 129, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 130, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 132, 133, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 135, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 134, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 138, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 139, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 140, 141, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 142, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 143, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 144, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 137, 145, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 146, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 148, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 150, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 151, 0, ⟨(72475664138213 : Int), 999999999999⟩, ⟨(36237832069107 : Int), 499999999999⟩, ⟨(63513742314727 : Int), 999999999999⟩, ⟨(80445312615023 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 152, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 147, 153, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 154, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 125, 155, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 122, 156, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 157, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, const1Lit⟩,
    ⟨2, 159, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 158, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 164, 0, ⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩, ⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 163, 165, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 166, 167, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 168, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 171, 0, ⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩, ⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 170, 172, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 173, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 175, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 169, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 179, 0, ⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩, ⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 178, 180, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 181, 182, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 183, 156, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 177, 184, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 160, 185, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 162, 186, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 187, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 188, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem cq_low (i : Fin 6) : ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafLo, leafCq, QR.toQ]

theorem cq_high (i : Fin 6) : ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafHi, leafCq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafLo, leafCq, leafWq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafHi, leafCq, leafWq, QR.toQ]

noncomputable def ctxC : NLCtx cert := mkCtx cert cq_low cq_high w_ge_lo w_ge_hi

theorem leafCheck : checkNLI6 preC cert = true := by
  decide +kernel

theorem leafShape : cert.nodes.map nodeShape = AlignP6762190381.templateShapes1_10_11_11 := by
  decide +kernel

def leafCqG : Fin 6 → QR := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafWqG : Fin 6 → QR := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩]

def certG : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCqG
  wq := leafWqG
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 21, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 17, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 27, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 26, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 36, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 41, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 44, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 49, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem cq_lowG (i : Fin 6) : ((certG.lo i).toQ : ℝ) ≤ ((certG.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certG, leafLo, leafCqG, QR.toQ]

theorem cq_highG (i : Fin 6) : ((certG.cq i).toQ : ℝ) ≤ ((certG.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certG, leafHi, leafCqG, QR.toQ]

theorem w_ge_loG (i : Fin 6) :
    ((certG.cq i).toQ : ℝ) - ((certG.lo i).toQ : ℝ) ≤ ((certG.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certG, leafLo, leafCqG, leafWqG, QR.toQ]

theorem w_ge_hiG (i : Fin 6) :
    ((certG.hi i).toQ : ℝ) - ((certG.cq i).toQ : ℝ) ≤ ((certG.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certG, leafHi, leafCqG, leafWqG, QR.toQ]

noncomputable def ctxG : NLCtx certG := mkCtx certG cq_lowG cq_highG w_ge_loG w_ge_hiG

theorem leafCheckG : checkNLI6 preC certG = true := by
  decide +kernel

theorem leafShapeG : certG.nodes.map nodeShape = AlignP6762190381.templateShapesg_ := by
  decide +kernel


theorem mem_root {x : Fin 6 → ℝ} (hx : (CT6762190381.leafB ⟨122, by decide⟩).mem x) : SB6762190381.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    have hb' : ((leafLo ⟨0, by decide⟩).toQ : ℝ) ≤ x ⟨0, by decide⟩ ∧
        x ⟨0, by decide⟩ ≤ ((leafHi ⟨0, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6762190381.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6762190381.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨1, by decide⟩
    have hb' : ((leafLo ⟨1, by decide⟩).toQ : ℝ) ≤ x ⟨1, by decide⟩ ∧
        x ⟨1, by decide⟩ ≤ ((leafHi ⟨1, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6762190381.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6762190381.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨2, by decide⟩
    have hb' : ((leafLo ⟨2, by decide⟩).toQ : ℝ) ≤ x ⟨2, by decide⟩ ∧
        x ⟨2, by decide⟩ ≤ ((leafHi ⟨2, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6762190381.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6762190381.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨3, by decide⟩
    have hb' : ((leafLo ⟨3, by decide⟩).toQ : ℝ) ≤ x ⟨3, by decide⟩ ∧
        x ⟨3, by decide⟩ ≤ ((leafHi ⟨3, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6762190381.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6762190381.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨4, by decide⟩
    have hb' : ((leafLo ⟨4, by decide⟩).toQ : ℝ) ≤ x ⟨4, by decide⟩ ∧
        x ⟨4, by decide⟩ ≤ ((leafHi ⟨4, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6762190381.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6762190381.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨5, by decide⟩
    have hb' : ((leafLo ⟨5, by decide⟩).toQ : ℝ) ≤ x ⟨5, by decide⟩ ∧
        x ⟨5, by decide⟩ ≤ ((leafHi ⟨5, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6762190381.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6762190381.rootBox, leafHi, QR.toQ]; norm_num

theorem deltaX_pos {x : Fin 6 → ℝ} (hx : (CT6762190381.leafB ⟨122, by decide⟩).mem x) :
    (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hm := mem_root hx
  have hg := AlignP6762190381.leaf_target_posg_ certG ctxG leafCheckG leafShapeG x hx
  unfold F6762190381.targetFunG at hg
  linarith

theorem target_pos (x : Fin 6 → ℝ) (hx : (CT6762190381.leafB ⟨122, by decide⟩).mem x) : SB6762190381.bankP x := by
  have hm := mem_root hx
  have hd := deltaX_pos hx
  refine Or.inr ( (SB6762190381.disj_ok_1 hm hd ?_))
  exact AlignP6762190381.leaf_target_pos1_10_11_11 cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf122
end L6762190381
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
