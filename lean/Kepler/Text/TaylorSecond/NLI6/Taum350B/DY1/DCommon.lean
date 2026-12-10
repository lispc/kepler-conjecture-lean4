/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.DCommon — lane `lp350-routeB-w1` (2026-12-10).
Step 2 DY1 leaf banks (`dy1Target y > 0 ∨ deltaPinY y < 98`) under `wingDom y`.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum350B.PyCommon
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.AD0
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.AD1

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt)
open Kepler.Text.TaylorSecond.NLI6 (Box6)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC nodeShape Shape6)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.NLI6.LP542Res (boxOkB boxOkB_all mkCtxOf dBoxOK_of_boxOkB)
open Kepler.Text.TaylorSecond.NLI6.Taum350B (dy1Target deltaPinY wingDom)
set_option autoImplicit false

def dy1Pred (y : Fin 6 → ℝ) : Prop := 0 < dy1Target y ∨ deltaPinY y < 98

def nodesPreD0 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 33, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 35, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 36, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 41, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 17, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 18, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 21, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 43, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 55, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 58, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 14, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 63, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 61, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkSqrtD0_0 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 59, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def nodesMidD0_0 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 68, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 69, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 71, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.piLit⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 75, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.const1Lit⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 79, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(7573 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 84, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 3, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 93, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 95, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 96, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 10, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 99, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 95, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 97, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 11, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 103, 105, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 95, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 98, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 12, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 107, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 111, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 113, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 114, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 110, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 116, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 102, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 118, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 115, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 120, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 106, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 106, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 89, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 110, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 92, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 126, 127, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 124, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 122, 129, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 114, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 106, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 132, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 131, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 134, 133, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 110, 135, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 110, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 92, 137, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 102, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 139, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 86, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 140, 141, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 138, 142, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 136, 143, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 145, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 147, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 151, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 154, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 146, 148, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 156, 150, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 157, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 158, 153, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 159, 155, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 163, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 165, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 168, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 146, 162, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 170, 164, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 171, 166, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 172, 167, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 173, 169, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 175, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 130, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 178, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 144, 179, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 181, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 177, 182, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 184, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 180, 185, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 113, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 187, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 188, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 183, 186, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 189, 190, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 81, 191, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def nodesD0 (s : Fin 1 → Fin 4 → QR) : List (NNode 6) :=
    nodesPreD0 ++
    [mkSqrtD0_0 (s 0 0) (s 0 1) (s 0 2) (s 0 3)] ++
    nodesMidD0_0

def mkCertD0 (lo hi cq wq : Fin 6 → QR) (s : Fin 1 → Fin 4 → QR) : NLICert6 where
  lo := lo; hi := hi; cq := cq; wq := wq
  nodes := nodesD0 s

private theorem nodesPreD0_preC : nodesPreD0.all preC = true := by decide +kernel
private theorem mkSqrtD0_0_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtD0_0 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtD0_0_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtD0_0 s0 s1 s2 s3) = ⟨6, 59, 0, dZero⟩ := rfl
private theorem nodesMidD0_0_preC : nodesMidD0_0.all preC = true := by decide +kernel
theorem mkNodesD0_preC (s : Fin 1 → Fin 4 → QR) :
    (nodesD0 s).all preC = true := by
  simp only [nodesD0, List.all_append, List.all_cons, List.all_nil,
    nodesPreD0_preC, mkSqrtD0_0_preC, nodesMidD0_0_preC]
  trivial
theorem mkNodesD0_shape (s : Fin 1 → Fin 4 → QR) :
    (nodesD0 s).map nodeShape = Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.AD0.templateShapes := by
  simp only [nodesD0, List.map_append, List.map_cons, List.map_nil, mkSqrtD0_0_shape]
  rfl

theorem leafBankD0 (lo hi cq wq : Fin 6 → QR) (s : Fin 1 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertD0 lo hi cq wq s)) (mkCertD0 lo hi cq wq s) = true) :
    ∀ y, (Box6.mk lo hi).mem y → wingDom y → dy1Pred y := by
  intro y hy _
  let cert := mkCertD0 lo hi cq wq s
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) (mkNodesD0_preC s) (dBoxOK_of_boxOkB cert hok) hpack
  left
  exact AD0.leaf_target_pos cert (mkCtxOf cert hok) hchk (mkNodesD0_shape s) y hy

def nodesPreD1 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 33, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 35, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 36, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 41, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 17, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 18, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 21, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 43, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 55, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 57, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 58, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 14, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 63, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 61, 64, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def mkSqrtD1_0 (s0 s1 s2 s3 : QR) : NNode 6 :=
  ⟨6, 59, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩
def nodesMidD1_0 : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 68, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 69, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨12, 71, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.piLit⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 75, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, T11Pilot.const1Lit⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 79, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(7573 : Int), 9999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 84, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 3, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 93, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 95, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 96, 96, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 10, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 99, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 95, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 97, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 11, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 103, 105, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 95, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 98, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 12, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 107, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 111, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(16 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 113, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 114, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 110, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 116, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 102, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 118, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 115, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 120, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 106, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 106, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 89, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 110, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 92, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 126, 127, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 124, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 122, 129, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 114, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 106, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 132, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 131, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 134, 133, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 110, 135, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 110, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 92, 137, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 102, 106, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 112, 139, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 86, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 140, 141, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 138, 142, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 136, 143, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 145, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 147, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 151, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 154, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 146, 148, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 156, 150, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 157, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 158, 153, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 159, 155, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 161, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 163, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 165, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 67, 168, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 146, 162, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 170, 164, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 171, 166, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 172, 167, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 173, 169, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 175, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 130, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 178, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 144, 179, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 181, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 177, 182, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 184, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 180, 185, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 113, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 187, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 188, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 183, 186, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 189, 190, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 81, 191, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
def nodesD1 (s : Fin 1 → Fin 4 → QR) : List (NNode 6) :=
    nodesPreD1 ++
    [mkSqrtD1_0 (s 0 0) (s 0 1) (s 0 2) (s 0 3)] ++
    nodesMidD1_0

def mkCertD1 (lo hi cq wq : Fin 6 → QR) (s : Fin 1 → Fin 4 → QR) : NLICert6 where
  lo := lo; hi := hi; cq := cq; wq := wq
  nodes := nodesD1 s

private theorem nodesPreD1_preC : nodesPreD1.all preC = true := by decide +kernel
private theorem mkSqrtD1_0_preC {s0 s1 s2 s3 : QR} :
    preC (mkSqrtD1_0 s0 s1 s2 s3) = true := rfl
private theorem mkSqrtD1_0_shape {s0 s1 s2 s3 : QR} :
    nodeShape (mkSqrtD1_0 s0 s1 s2 s3) = ⟨6, 59, 0, dZero⟩ := rfl
private theorem nodesMidD1_0_preC : nodesMidD1_0.all preC = true := by decide +kernel
theorem mkNodesD1_preC (s : Fin 1 → Fin 4 → QR) :
    (nodesD1 s).all preC = true := by
  simp only [nodesD1, List.all_append, List.all_cons, List.all_nil,
    nodesPreD1_preC, mkSqrtD1_0_preC, nodesMidD1_0_preC]
  trivial
theorem mkNodesD1_shape (s : Fin 1 → Fin 4 → QR) :
    (nodesD1 s).map nodeShape = Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.AD1.templateShapes := by
  simp only [nodesD1, List.map_append, List.map_cons, List.map_nil, mkSqrtD1_0_shape]
  rfl

theorem leafBankD1 (lo hi cq wq : Fin 6 → QR) (s : Fin 1 → Fin 4 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (mkCertD1 lo hi cq wq s)) (mkCertD1 lo hi cq wq s) = true) :
    ∀ y, (Box6.mk lo hi).mem y → wingDom y → dy1Pred y := by
  intro y hy _
  let cert := mkCertD1 lo hi cq wq s
  have hchk : NLI6.checkNLI6 preC cert = true :=
    checkNLI6_of_packedK2T cert (fun i => (boxOkB_all hok i).2.2.2.2) (mkNodesD1_preC s) (dBoxOK_of_boxOkB cert hok) hpack
  left
  exact AD1.leaf_target_pos cert (mkCtxOf cert hok) hchk (mkNodesD1_shape s) y hy

theorem leafBankP (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkB lo hi cq wq = true)
    (hpack : pCheckFuseSymK2T lit7P755 (wp755 (PyCommon.mkCertPy lo hi cq wq)) (PyCommon.mkCertPy lo hi cq wq) = true) :
    ∀ y, (Box6.mk lo hi).mem y → wingDom y → dy1Pred y := by
  intro y hy _
  right
  exact PyCommon.leafBankPy_raw lo hi cq wq hok hpack y hy

theorem prunedLeaf (b : Box6) (hsep : (b.hi 2).lt (b.lo 1) = true) :
    ∀ y, b.mem y → wingDom y → dy1Pred y := by
  intro y hy hd
  exfalso
  have hltQ : (b.hi 2).toQ < (b.lo 1).toQ := (toQ_lt _ _).mp hsep
  have hltR : ((b.hi 2).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by exact_mod_cast hltQ
  have h1 : ((b.lo 1).toQ : ℝ) ≤ y 1 := (hy 1).1
  have h2 : y 2 ≤ ((b.hi 2).toQ : ℝ) := (hy 2).2
  have hy12 : y 1 ≤ y 2 := hd
  linarith

#print axioms leafBankD0
#print axioms leafBankD1
#print axioms leafBankP
#print axioms prunedLeaf
end Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1
