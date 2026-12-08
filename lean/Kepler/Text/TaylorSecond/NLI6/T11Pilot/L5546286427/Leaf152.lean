/-
T11 B-farm entry `5546286427` NLI6 leaf `Leaf152` (lane `t11-boxb-emitter-w1` (pipeline inherited from t11-fastwin-fleet-w1),
2026-12-01). Disjunct 0, atan pattern 12_10_10, box depth 27,
nodes 369. Python-side slack: 0.0100516488.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP5546286427
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT5546286427

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L5546286427
namespace Leaf152

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def leafLo : Fin 6 → QR := ![⟨(4 : Int), 0⟩, ⟨(161469 : Int), 39999⟩, ⟨(125539 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(333883339 : Int), 31999999⟩]

def leafHi : Fin 6 → QR := ![⟨(161469 : Int), 39999⟩, ⟨(81469 : Int), 19999⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(291341269 : Int), 31999999⟩, ⟨(10478169 : Int), 999999⟩]

def leafCq : Fin 6 → QR := ![⟨(321469 : Int), 79999⟩, ⟨(324407 : Int), 79999⟩, ⟨(252547 : Int), 39999⟩, ⟨(4 : Int), 0⟩, ⟨(581264469 : Int), 63999999⟩, ⟨(669184747 : Int), 63999999⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 79999⟩, ⟨(1469 : Int), 39999⟩, ⟨(0 : Int), 0⟩, ⟨(1418069 : Int), 63999999⟩, ⟨(1418069 : Int), 63999999⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(77 : Int), 124⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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
    ⟨6, 82, 0, ⟨(13720543032203 : Int), 249999999999⟩, ⟨(54882172128813 : Int), 999999999999⟩, ⟨(53999282863233 : Int), 999999999999⟩, ⟨(27875540736503 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 83, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 33, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨12, 85, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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
    ⟨6, 116, 0, ⟨(27566196947547 : Int), 499999999999⟩, ⟨(11026478779019 : Int), 199999999999⟩, ⟨(54247735516997 : Int), 999999999999⟩, ⟨(56003079419667 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 117, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 118, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 119, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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
    ⟨6, 151, 0, ⟨(34396784939793 : Int), 499999999999⟩, ⟨(68793569879587 : Int), 999999999999⟩, ⟨(4244538278617 : Int), 62499999999⟩, ⟨(34831693838737 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 152, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 147, 153, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 154, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 125, 155, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 122, 156, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 157, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, const1Lit⟩,
    ⟨2, 159, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 158, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 164, 0, ⟨(1002292684299 : Int), 499999999999⟩, ⟨(2004585368599 : Int), 999999999999⟩, ⟨(1999999999999 : Int), 999999999999⟩, ⟨(2009160272353 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 163, 165, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 166, 167, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 168, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 171, 0, ⟨(402744956517 : Int), 199999999999⟩, ⟨(1006862391293 : Int), 499999999999⟩, ⟨(62786258511 : Int), 31249999999⟩, ⟨(252284871227 : Int), 124999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 170, 172, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 173, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 175, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 169, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 179, 0, ⟨(2512702728139 : Int), 999999999999⟩, ⟨(125635136407 : Int), 49999999999⟩, ⟨(2505384202073 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 178, 180, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 181, 182, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 183, 156, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 177, 184, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 160, 185, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 162, 186, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, sol0Lit⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 189, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 192, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 192, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 195, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 197, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 199, 200, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 201, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 203, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 194, 205, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 192, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 209, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 210, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 211, 212, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 213, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 207, 214, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 206, 215, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 198, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 192, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 218, 219, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 220, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 221, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 222, 223, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 217, 224, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 216, 225, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 227, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 228, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 226, 229, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 192, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 231, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 232, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 230, 233, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 192, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 235, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 236, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 234, 237, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 193, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 239, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 240, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 238, 241, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 191, 242, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 244, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 245, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 245, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 247, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 248, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 249, 250, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 251, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 252, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 246, 253, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 245, 256, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 257, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 258, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 259, 260, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 261, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 255, 262, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 254, 263, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 198, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 245, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 266, 267, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 268, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 269, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 270, 271, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 265, 272, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 264, 273, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 275, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 276, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 274, 277, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 245, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 279, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 280, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 278, 281, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 245, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 283, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 284, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 282, 285, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 193, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 287, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 288, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 286, 289, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 191, 290, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 243, 291, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 190, 292, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 293, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 293, 293, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 297, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 243, 291, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 298, 299, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 301, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 301, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 303, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 304, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 305, 306, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 307, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 308, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 302, 309, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 301, 312, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 313, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 314, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 315, 316, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 317, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 311, 318, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 310, 319, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 198, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 301, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 322, 323, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 324, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 325, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 326, 327, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 321, 328, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 320, 329, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 331, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 332, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 330, 333, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 301, 198, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 335, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 336, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 334, 337, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 301, 196, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 339, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 340, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 338, 341, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 193, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 343, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 344, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 342, 345, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 191, 346, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 300, 347, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 348, 347, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 296, 349, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 295, 350, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 351, 0, ⟨(29365157003449 : Int), 499999999999⟩, ⟨(58730314006899 : Int), 999999999999⟩, ⟨(58240798698791 : Int), 999999999999⟩, ⟨(5921578280851 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 294, 352, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 354, 348, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 355, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 353, 356, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 357, 0, ⟨(296257025043 : Int), 124999999999⟩, ⟨(474011240069 : Int), 199999999999⟩, ⟨(147351975489 : Int), 62499999999⟩, ⟨(148900999873 : Int), 62499999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 358, 359, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 188, 360, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 361, 362, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 187, 363, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(3 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 364, 365, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 366, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 367, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem cq_low (i : Fin 6) : ((leafLo i).toQ : ℝ) ≤ ((leafCq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafLo, leafCq, QR.toQ]

theorem cq_high (i : Fin 6) : ((leafCq i).toQ : ℝ) ≤ ((leafHi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafHi, leafCq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((leafCq i).toQ : ℝ) - ((leafLo i).toQ : ℝ) ≤ ((leafWq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafLo, leafCq, leafWq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((leafHi i).toQ : ℝ) - ((leafCq i).toQ : ℝ) ≤ ((leafWq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafHi, leafCq, leafWq, QR.toQ]

noncomputable def ctxC : NLCtx cert :=
  mkCtx cert (fun i => cq_low i) (fun i => cq_high i) (fun i => w_ge_lo i) (fun i => w_ge_hi i)

theorem leafCheck : checkNLI6 preC cert = true := by
  decide +kernel

theorem leafShape : cert.nodes.map nodeShape = AlignP5546286427.templateShapes0_12_10_10 := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT5546286427.leafB ⟨152, by decide⟩).mem x) : SB5546286427.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    have hb' : ((leafLo ⟨0, by decide⟩).toQ : ℝ) ≤ x ⟨0, by decide⟩ ∧
        x ⟨0, by decide⟩ ≤ ((leafHi ⟨0, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨1, by decide⟩
    have hb' : ((leafLo ⟨1, by decide⟩).toQ : ℝ) ≤ x ⟨1, by decide⟩ ∧
        x ⟨1, by decide⟩ ≤ ((leafHi ⟨1, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨2, by decide⟩
    have hb' : ((leafLo ⟨2, by decide⟩).toQ : ℝ) ≤ x ⟨2, by decide⟩ ∧
        x ⟨2, by decide⟩ ≤ ((leafHi ⟨2, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨3, by decide⟩
    have hb' : ((leafLo ⟨3, by decide⟩).toQ : ℝ) ≤ x ⟨3, by decide⟩ ∧
        x ⟨3, by decide⟩ ≤ ((leafHi ⟨3, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨4, by decide⟩
    have hb' : ((leafLo ⟨4, by decide⟩).toQ : ℝ) ≤ x ⟨4, by decide⟩ ∧
        x ⟨4, by decide⟩ ≤ ((leafHi ⟨4, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨5, by decide⟩
    have hb' : ((leafLo ⟨5, by decide⟩).toQ : ℝ) ≤ x ⟨5, by decide⟩ ∧
        x ⟨5, by decide⟩ ≤ ((leafHi ⟨5, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num

theorem target_pos (x : Fin 6 → ℝ) (hx : (CT5546286427.leafB ⟨152, by decide⟩).mem x) : SB5546286427.bankP x := by
  have hm := mem_root hx
  refine Or.inl  (SB5546286427.disj_ok_0 hm ?_)
  exact AlignP5546286427.leaf_target_pos0_12_10_10 cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf152
end L5546286427
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
