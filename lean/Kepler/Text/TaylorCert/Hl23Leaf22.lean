/-
Kepler.Text.TaylorCert.Hl23Leaf22 — lane `iyouobf-hl23-assembly-w1` (2026-12-03).

hL23 halfatn4 certificate leaf `22`: the shared 359-node DAG on the leaf box
`[y1lo, y1hi] x [y4lo, y4hi]` (other coordinates 2).  `checkNLI6` kernel decision
+ `leaf_target_pos` through the quotient bridge.  No `axiom` / `sorry` /
`admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.Hl23Align

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.Hl23Leaf22

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)
open Kepler.Text.Hl23


def hl23l22Lo : Fin 6 → QR := ![⟨(2695206781187 : Int), 999999999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(118007 : Int), 49999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]

def hl23l22Hi : Fin 6 → QR := ![⟨(1369806781187 : Int), 499999999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(241183 : Int), 99999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]

def hl23l22Cq : Fin 6 → QR := ![⟨(5434820343561 : Int), 1999999999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(477197 : Int), 199999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]

def hl23l22Wq : Fin 6 → QR := ![⟨(44406781187 : Int), 1999999999999⟩, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩, ⟨(5169 : Int), 199999⟩, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩]

def hl23l22Cert : NLICert6 where
  lo := hl23l22Lo
  hi := hl23l22Hi
  cq := hl23l22Cq
  wq := hl23l22Wq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 6, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 8, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 14, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 15, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 12, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 21, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 24, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 27, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 30, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 29, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 32, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 34, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 33, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 36, 0, ⟨(11084581487329 : Int), 999999999999⟩, ⟨(1108458148733 : Int), 99999999999⟩, ⟨(10811289170593 : Int), 999999999999⟩, ⟨(5675647979929 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 11⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, sol0Lit⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 42, 0, ⟨(1414213562373 : Int), 499999999999⟩, ⟨(2828427124747 : Int), 999999999999⟩, ⟨(1414213562373 : Int), 499999999999⟩, ⟨(2828427124747 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨4, 41, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, piLit⟩,
    ⟨4, 45, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(20 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 48, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 47, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 50, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 44, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 40, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 46, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 53, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 46, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(-16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 59, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 61, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 62, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 64, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 66, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 70, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 71, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 72, 0, ⟨(12048541793439 : Int), 199999999999⟩, ⟨(15060677241799 : Int), 249999999999⟩, ⟨(11846812360011 : Int), 199999999999⟩, ⟨(30617372070769 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 73, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 69, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 75, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 78, 0, ⟨(211215387943 : Int), 199999999999⟩, ⟨(264019234929 : Int), 249999999999⟩, ⟨(517513426103 : Int), 499999999999⟩, ⟨(538357785401 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 79, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 80, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 75, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 82, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 83, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 84, 0, ⟨(1013545142303 : Int), 999999999999⟩, ⟨(31673285697 : Int), 31249999999⟩, ⟨(1008718818929 : Int), 999999999999⟩, ⟨(1018348592237 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 85, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 86, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 82, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 88, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 89, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 90, 0, ⟨(15677466693 : Int), 15624999999⟩, ⟨(1003357868353 : Int), 999999999999⟩, ⟨(501088365223 : Int), 499999999999⟩, ⟨(502268808737 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 91, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 92, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 88, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 94, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 95, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 96, 0, ⟨(500418854581 : Int), 499999999999⟩, ⟨(1000837709163 : Int), 999999999999⟩, ⟨(1000543986921 : Int), 999999999999⟩, ⟨(250282836307 : Int), 249999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 97, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 98, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 94, 99, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 100, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 58, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 65, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 105, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 106, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 107, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 109, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 108, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 111, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 113, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 114, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 4, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 115, 116, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 112, 118, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 121, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 122, 0, ⟨(11084581487329 : Int), 249999999999⟩, ⟨(44338325949317 : Int), 999999999999⟩, ⟨(345961253459 : Int), 7999999999⟩, ⟨(4540518383943 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 123, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 120, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 125, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 126, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 127, 0, ⟨(1378022072093 : Int), 999999999999⟩, ⟨(689011036047 : Int), 499999999999⟩, ⟨(1332796438519 : Int), 999999999999⟩, ⟨(177726234163 : Int), 124999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 128, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 129, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 125, 130, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 131, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 132, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 133, 0, ⟨(269138081791 : Int), 249999999999⟩, ⟨(215310465433 : Int), 199999999999⟩, ⟨(213834337669 : Int), 199999999999⟩, ⟨(1083882709101 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 134, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 135, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 131, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 137, 137, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 138, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 139, 0, ⟨(509132867887 : Int), 499999999999⟩, ⟨(40730629431 : Int), 39999999999⟩, ⟨(203315610693 : Int), 199999999999⟩, ⟨(101995062553 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 140, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 141, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 137, 142, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 143, 143, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 144, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 145, 0, ⟨(200902982903 : Int), 199999999999⟩, ⟨(251128728629 : Int), 249999999999⟩, ⟨(251025469327 : Int), 249999999999⟩, ⟨(1004927781959 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 146, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 147, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 143, 148, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 149, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 58, 150, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 151, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 103, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 65, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 154, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 155, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 156, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 34, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 157, 158, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 159, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 162, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 160, 163, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 164, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 165, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 166, 166, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 167, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 168, 0, ⟨(1378022072093 : Int), 999999999999⟩, ⟨(689011036047 : Int), 499999999999⟩, ⟨(1332796438519 : Int), 999999999999⟩, ⟨(177726234163 : Int), 124999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 169, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 170, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 166, 171, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 172, 172, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 173, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 174, 0, ⟨(269138081791 : Int), 249999999999⟩, ⟨(215310465433 : Int), 199999999999⟩, ⟨(213834337669 : Int), 199999999999⟩, ⟨(1083882709101 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 175, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 176, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 172, 177, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 178, 178, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 179, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 180, 0, ⟨(509132867887 : Int), 499999999999⟩, ⟨(40730629431 : Int), 39999999999⟩, ⟨(203315610693 : Int), 199999999999⟩, ⟨(101995062553 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 181, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 182, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 178, 183, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 184, 184, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 185, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 186, 0, ⟨(200902982903 : Int), 199999999999⟩, ⟨(251128728629 : Int), 249999999999⟩, ⟨(251025469327 : Int), 249999999999⟩, ⟨(1004927781959 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 187, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 188, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 184, 189, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 190, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 58, 191, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 192, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 153, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 194, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 195, 195, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 59, 197, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 198, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 199, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 200, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 201, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 6, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 203, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 8, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 204, 205, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 206, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 202, 207, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 70, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 210, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 211, 0, ⟨(52895290320089 : Int), 999999999999⟩, ⟨(5289529032009 : Int), 99999999999⟩, ⟨(52085177144409 : Int), 999999999999⟩, ⟨(53693182043241 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 212, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 209, 213, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 214, 214, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 215, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 216, 0, ⟨(1109312415417 : Int), 999999999999⟩, ⟨(554656207709 : Int), 499999999999⟩, ⟨(540780465851 : Int), 499999999999⟩, ⟨(568193193601 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 217, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 218, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 214, 219, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 220, 220, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 221, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 222, 0, ⟨(102558457463 : Int), 99999999999⟩, ⟨(1025584574631 : Int), 999999999999⟩, ⟨(203924426761 : Int), 199999999999⟩, ⟨(1031512551399 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 223, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 224, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 220, 225, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 226, 226, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 227, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 228, 0, ⟨(503147769453 : Int), 499999999999⟩, ⟨(1006295538907 : Int), 999999999999⟩, ⟨(1004858054171 : Int), 999999999999⟩, ⟨(503865486567 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 229, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 230, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 226, 231, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 232, 232, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 233, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 234, 0, ⟨(1001567717177 : Int), 999999999999⟩, ⟨(500783858589 : Int), 499999999999⟩, ⟨(1001211553093 : Int), 999999999999⟩, ⟨(1001923754653 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 235, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 236, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 232, 237, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 238, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 58, 239, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 240, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 65, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 242, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 243, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 244, 197, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 104, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 245, 246, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 247, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 249, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 250, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 251, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 252, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 248, 253, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 254, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 255, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 256, 256, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 257, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 258, 0, ⟨(1378022072093 : Int), 999999999999⟩, ⟨(689011036047 : Int), 499999999999⟩, ⟨(1332796438519 : Int), 999999999999⟩, ⟨(177726234163 : Int), 124999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 259, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 260, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 256, 261, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 262, 262, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 263, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 264, 0, ⟨(269138081791 : Int), 249999999999⟩, ⟨(215310465433 : Int), 199999999999⟩, ⟨(213834337669 : Int), 199999999999⟩, ⟨(1083882709101 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 265, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 266, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 262, 267, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 268, 268, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 269, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 270, 0, ⟨(509132867887 : Int), 499999999999⟩, ⟨(40730629431 : Int), 39999999999⟩, ⟨(203315610693 : Int), 199999999999⟩, ⟨(101995062553 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 271, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 272, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 268, 273, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 274, 274, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 275, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 276, 0, ⟨(200902982903 : Int), 199999999999⟩, ⟨(251128728629 : Int), 249999999999⟩, ⟨(251025469327 : Int), 249999999999⟩, ⟨(1004927781959 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 277, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 278, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 274, 279, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 280, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 58, 281, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 282, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 241, 283, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 65, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 285, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 286, 197, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 287, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 30, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 288, 289, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 290, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 17, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 292, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 293, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 294, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 291, 295, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 296, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 297, 124, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 298, 298, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 299, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 300, 0, ⟨(1378022072093 : Int), 999999999999⟩, ⟨(689011036047 : Int), 499999999999⟩, ⟨(1332796438519 : Int), 999999999999⟩, ⟨(177726234163 : Int), 124999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 301, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 302, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 298, 303, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 304, 304, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 305, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 306, 0, ⟨(269138081791 : Int), 249999999999⟩, ⟨(215310465433 : Int), 199999999999⟩, ⟨(213834337669 : Int), 199999999999⟩, ⟨(1083882709101 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 307, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 308, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 304, 309, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 310, 310, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 311, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 312, 0, ⟨(509132867887 : Int), 499999999999⟩, ⟨(40730629431 : Int), 39999999999⟩, ⟨(203315610693 : Int), 199999999999⟩, ⟨(101995062553 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 313, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 314, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 310, 315, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 316, 316, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 317, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 318, 0, ⟨(200902982903 : Int), 199999999999⟩, ⟨(251128728629 : Int), 249999999999⟩, ⟨(251025469327 : Int), 249999999999⟩, ⟨(1004927781959 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨2, 319, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 320, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 316, 321, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 322, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 58, 323, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 324, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 284, 325, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 326, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 327, 327, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 196, 328, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 329, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(6 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 331, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 332, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 40, 0, ⟨(1414213562373 : Int), 999999999999⟩, ⟨(707106781187 : Int), 499999999999⟩, ⟨(1414213562373 : Int), 999999999999⟩, ⟨(707106781187 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨4, 333, 334, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 331, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 336, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 335, 337, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 42, 338, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 339, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 341, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 342, 343, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 344, 345, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 49⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 347, 348, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(50 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 349, 350, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 351, 241, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 346, 352, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 353, 345, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 354, 345, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 340, 355, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 330, 356, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 39, 357, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem hl23l22_cq_low (i : Fin 6) :
    ((hl23l22Cert.lo i).toQ : ℝ) ≤ ((hl23l22Cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [hl23l22Cert, hl23l22Lo, hl23l22Hi, hl23l22Cq,
    hl23l22Wq, QR.toQ]

theorem hl23l22_cq_high (i : Fin 6) :
    ((hl23l22Cert.cq i).toQ : ℝ) ≤ ((hl23l22Cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [hl23l22Cert, hl23l22Lo, hl23l22Hi, hl23l22Cq,
    hl23l22Wq, QR.toQ]

theorem hl23l22_w_ge_lo (i : Fin 6) :
    ((hl23l22Cert.cq i).toQ : ℝ) - ((hl23l22Cert.lo i).toQ : ℝ) ≤
      ((hl23l22Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [hl23l22Cert, hl23l22Lo, hl23l22Hi, hl23l22Cq,
    hl23l22Wq, QR.toQ]

theorem hl23l22_w_ge_hi (i : Fin 6) :
    ((hl23l22Cert.hi i).toQ : ℝ) - ((hl23l22Cert.cq i).toQ : ℝ) ≤
      ((hl23l22Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [hl23l22Cert, hl23l22Lo, hl23l22Hi, hl23l22Cq,
    hl23l22Wq, QR.toQ]

noncomputable def hl23l22Ctx : NLCtx hl23l22Cert :=
  mkCtx hl23l22Cert hl23l22_cq_low hl23l22_cq_high hl23l22_w_ge_lo
    hl23l22_w_ge_hi

/-- **The data fold passes** (one kernel decision, 359 nodes). -/
theorem hl23l22Check : checkNLI6 preC hl23l22Cert = true := by
  decide +kernel

/-- The leaf box sits inside the bridge root box. -/
theorem hl23l22_hsub :
    (2.6508 : ℝ) ≤ ((hl23l22Cert.lo 0).toQ : ℝ) ∧
      ((hl23l22Cert.hi 0).toQ : ℝ) ≤ (2828427124747 : ℝ) / 1000000000000 ∧
      (2.05 : ℝ) ≤ ((hl23l22Cert.lo 3).toQ : ℝ) ∧
      ((hl23l22Cert.hi 3).toQ : ℝ) ≤ (15397 : ℝ) / 6250 := by
  have e0 : (hl23l22Cert.lo 0 : QR) = ⟨(2695206781187 : Int), 999999999999⟩ := by decide
  have e1 : (hl23l22Cert.hi 0 : QR) = ⟨(1369806781187 : Int), 499999999999⟩ := by decide
  have e3 : (hl23l22Cert.lo 3 : QR) = ⟨(118007 : Int), 49999⟩ := by decide
  have e4 : (hl23l22Cert.hi 3 : QR) = ⟨(241183 : Int), 99999⟩ := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; norm_num [QR.toQ]
  · rw [e1]; norm_num [QR.toQ]
  · rw [e3]; norm_num [QR.toQ]
  · rw [e4]; norm_num [QR.toQ]

/-- **The leaf value is positive**. -/
theorem hl23l22_target :
    ∀ x ∈ hl23l22Ctx.D, 0 < targetFun x :=
  leaf_target_pos hl23l22Cert hl23l22_cq_low hl23l22_cq_high
    hl23l22_w_ge_lo hl23l22_w_ge_hi hl23l22Check (by decide +kernel)
    hl23l22_hsub

#print axioms hl23l22Check
#print axioms hl23l22_target

end Kepler.Text.Hl23Leaf22

