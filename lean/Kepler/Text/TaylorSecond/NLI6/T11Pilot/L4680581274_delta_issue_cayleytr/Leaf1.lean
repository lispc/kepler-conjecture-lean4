/-
T11 B-farm entry `4680581274_delta_issue_cayleytr` NLI6 leaf `Leaf1` (lane `t11-cayley-geom-land-w1`,
2026-12-01). Disjunct 0, atan pattern , box depth 3,
nodes 162. Python-side slack: 149.382561.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP4680581274_delta_issue_cayleytr
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4680581274_delta_issue_cayleytr

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L4680581274_delta_issue_cayleytr
namespace Leaf1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafHi : Fin 6 → QR := ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(2505889 : Int), 249999⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩]

def leafCq : Fin 6 → QR := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(2385457 : Int), 249999⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(7527 : Int), 15624⟩, ⟨(1469 : Int), 1249⟩, ⟨(0 : Int), 0⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 5, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 19, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 18, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(90601 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 22, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 25, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 27, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 27, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 41, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 46, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 43, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 46, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 57, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 60, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 59, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 60, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 63, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 68, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 66, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 70, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 75, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 79, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 81, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 85, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 84, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 85, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 87, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 85, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 90, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 93, 95, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 97, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 96, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 99, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 101, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 102, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 100, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 19, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 105, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 104, 107, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 105, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 108, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 20, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 111, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 20, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 114, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 113, 115, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 20, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 116, 118, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 19, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 120, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 119, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 123, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 120, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 124, 126, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 19, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 128, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 129, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 127, 130, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 128, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 131, 132, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 128, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 134, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 133, 135, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 19, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 137, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 136, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 137, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 140, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 139, 141, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 137, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 143, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 142, 144, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 145, 144, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 146, 144, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 101, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 148, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 147, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 151, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 150, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 154, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 153, 155, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 154, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 156, 157, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 158, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 159, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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

theorem leafShape : cert.nodes.map nodeShape = AlignP4680581274_delta_issue_cayleytr.templateShapes0_ := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT4680581274_delta_issue_cayleytr.leafB ⟨1, by decide⟩).mem x) : SB4680581274_delta_issue_cayleytr.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    have hb' : ((leafLo ⟨0, by decide⟩).toQ : ℝ) ≤ x ⟨0, by decide⟩ ∧
        x ⟨0, by decide⟩ ≤ ((leafHi ⟨0, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨1, by decide⟩
    have hb' : ((leafLo ⟨1, by decide⟩).toQ : ℝ) ≤ x ⟨1, by decide⟩ ∧
        x ⟨1, by decide⟩ ≤ ((leafHi ⟨1, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨2, by decide⟩
    have hb' : ((leafLo ⟨2, by decide⟩).toQ : ℝ) ≤ x ⟨2, by decide⟩ ∧
        x ⟨2, by decide⟩ ≤ ((leafHi ⟨2, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨3, by decide⟩
    have hb' : ((leafLo ⟨3, by decide⟩).toQ : ℝ) ≤ x ⟨3, by decide⟩ ∧
        x ⟨3, by decide⟩ ≤ ((leafHi ⟨3, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨4, by decide⟩
    have hb' : ((leafLo ⟨4, by decide⟩).toQ : ℝ) ≤ x ⟨4, by decide⟩ ∧
        x ⟨4, by decide⟩ ≤ ((leafHi ⟨4, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨5, by decide⟩
    have hb' : ((leafLo ⟨5, by decide⟩).toQ : ℝ) ≤ x ⟨5, by decide⟩ ∧
        x ⟨5, by decide⟩ ≤ ((leafHi ⟨5, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_delta_issue_cayleytr.rootBox, leafHi, QR.toQ]; norm_num
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT4680581274_delta_issue_cayleytr.leafB ⟨1, by decide⟩).mem x) : SB4680581274_delta_issue_cayleytr.bankP0 x := by
  have hp := AlignP4680581274_delta_issue_cayleytr.leaf_target_pos0_ cert ctxC leafCheck leafShape x hx
  unfold SB4680581274_delta_issue_cayleytr.bankP0 at ⊢
  unfold F4680581274_delta_issue_cayleytr.targetFun0 at hp
  exact hp

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf1
end L4680581274_delta_issue_cayleytr
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
