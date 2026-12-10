/-
Ox RIBCYXU single-leaf certificate — lane `ox-wave0-align-w1` (2026-12-03).

Leaf `L0 = [2.4627328, 2.44^5] .. [2.4635^6]` of `bank_TSKAJXYRIBCYXUsym`
(box `[2.001,2*hminus] x [2,2*hminus]^5`, `ineq.hl:183`): the 413-node
`gamma4fgcy` value DAG at y-coordinates, `lmfun (y_i/2)` in the linear branch
`(126/100 - y_i/2)*(50/13)`, the 14 `atn2` nodes as tag `11` wide `atan`
(`AtanN.dAtanWide`, no side condition), `mm1`/`mm2` computed from
`sol0`/`pi`, and exact `sqrt` brackets.

Python-side exact slack: 0.367620276028097 (margin terminal uses `1/10`).
`L0` lies in the `Delta >= 50` box `[2.4627328,2.6508] x [2,2.463509]^5`,
inside the statement box (`ribBox_in_bank`).

Trust: data + kernel decisions; no `axiom` / `sorry` / `admit` /
`native_decide`; no `set_option` beyond `autoImplicit false` / `maxRecDepth`.
-/
import Kepler.Text.TaylorCert.QitnpeaAlignKit

namespace Kepler.Text.OxRibcyxu

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)
open Kepler.Text.QitnpeaAlign

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ribLo : Fin 6 → QR := ![⟨(192401 : Int), 78124⟩, ⟨(61 : Int), 24⟩, ⟨(61 : Int), 24⟩, ⟨(61 : Int), 24⟩, ⟨(61 : Int), 24⟩, ⟨(61 : Int), 24⟩]

def ribHi : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(4927 : Int), 1999⟩, ⟨(4927 : Int), 1999⟩, ⟨(4927 : Int), 1999⟩, ⟨(4927 : Int), 1999⟩, ⟨(4927 : Int), 1999⟩]

def ribCq : Fin 6 → QR := ![⟨(6157791 : Int), 2499999⟩, ⟨(9807 : Int), 3999⟩, ⟨(9807 : Int), 3999⟩, ⟨(9807 : Int), 3999⟩, ⟨(9807 : Int), 3999⟩, ⟨(9807 : Int), 3999⟩]

def ribWq : Fin 6 → QR := ![⟨(959 : Int), 2499999⟩, ⟨(47 : Int), 3999⟩, ⟨(47 : Int), 3999⟩, ⟨(47 : Int), 3999⟩, ⟨(47 : Int), 3999⟩, ⟨(47 : Int), 3999⟩]

/-- The 413-node `gamma4fgcy` value DAG (tag-11 wide `atan`), evaluation order. -/
def ribCert : NLICert6 where
  lo := ribLo
  hi := ribHi
  cq := ribCq
  wq := ribWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 10, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 16, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 14, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 21, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 22, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 20, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 29, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 32, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 28, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 35, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 39, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 38, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 42, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 41, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 44, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 47, 0, ⟨(20890119008123 : Int), 999999999999⟩, ⟨(5222529752031 : Int), 249999999999⟩, ⟨(20629781413037 : Int), 999999999999⟩, ⟨(21147251906511 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 11⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 48, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, sol0Lit⟩,
    ⟨0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 53, 0, ⟨(1414213562373 : Int), 499999999999⟩, ⟨(2828427124747 : Int), 999999999999⟩, ⟨(1414213562373 : Int), 499999999999⟩, ⟨(2828427124747 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨4, 52, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, piLit⟩,
    ⟨4, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(20 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 59, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 58, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 61, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 51, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 57, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 64, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 57, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 70, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 71, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 74, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 73, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 76, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 77, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 81, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 82, 0, ⟨(102909589453721 : Int), 999999999999⟩, ⟨(51454794726861 : Int), 499999999999⟩, ⟨(50805229865671 : Int), 499999999999⟩, ⟨(10419252217051 : Int), 99999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 83, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 80, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 85, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 89, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 90, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 91, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 93, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 92, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 95, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 97, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 98, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 4, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 99, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 96, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 105, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 106, 0, ⟨(102434698556333 : Int), 999999999999⟩, ⟨(51217349278167 : Int), 499999999999⟩, ⟨(20129822134271 : Int), 199999999999⟩, ⟨(104189689786079 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 107, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 104, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 109, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 87, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 113, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 114, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 115, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 45, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 116, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 118, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 120, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 119, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 125, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 126, 0, ⟨(102434698556333 : Int), 999999999999⟩, ⟨(51217349278167 : Int), 499999999999⟩, ⟨(20129822134271 : Int), 199999999999⟩, ⟨(104189689786079 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 127, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 124, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 129, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 130, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 112, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 132, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 134, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 135, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 137, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 36, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 139, 140, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 141, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 143, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 144, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 9, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 145, 146, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 147, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 142, 148, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 150, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 151, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 154, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 155, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 156, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 157, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 159, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 158, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 161, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 163, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 164, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 165, 166, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 167, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 162, 168, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 169, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 171, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 172, 0, ⟨(102434698556333 : Int), 999999999999⟩, ⟨(51217349278167 : Int), 499999999999⟩, ⟨(100649110667789 : Int), 999999999999⟩, ⟨(104189689789523 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 173, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 170, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 175, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 153, 177, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 179, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 180, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 181, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 182, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 184, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 183, 185, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 186, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 188, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 189, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 190, 191, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 192, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 187, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 194, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 196, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 197, 0, ⟨(102434698556333 : Int), 999999999999⟩, ⟨(51217349278167 : Int), 499999999999⟩, ⟨(100649110558843 : Int), 999999999999⟩, ⟨(104189689894767 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 198, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 195, 199, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 200, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 201, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 178, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 203, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 133, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 206, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 207, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 209, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 210, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 212, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 211, 213, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 214, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 216, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 217, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 218, 219, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 220, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 215, 221, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 222, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 56, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 224, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 225, 0, ⟨(102434698556333 : Int), 999999999999⟩, ⟨(51217349278167 : Int), 499999999999⟩, ⟨(25162292211153 : Int), 249999999999⟩, ⟨(26047408397409 : Int), 249999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 226, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 223, 227, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 228, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 229, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 159, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 231, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 232, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 233, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 154, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 234, 235, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 236, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 238, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 239, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 240, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 241, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 237, 242, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 243, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 244, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 245, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 246, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 230, 247, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 249, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 250, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 251, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 42, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 252, 253, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 254, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 256, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 257, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 258, 259, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 260, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 255, 261, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 262, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 263, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 264, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 265, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 248, 266, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 267, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 212, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 269, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 270, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 271, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 206, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 272, 273, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 274, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 276, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 277, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 9, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 278, 279, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 280, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 275, 281, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 282, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 283, 227, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 284, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 285, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 287, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 288, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 289, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 88, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 290, 291, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 292, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 294, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 295, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 296, 297, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 298, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 293, 299, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 300, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 301, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 302, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 303, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 286, 304, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 184, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 306, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 307, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 308, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 179, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 309, 310, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 311, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 313, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 314, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 13, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 315, 316, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 317, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 312, 318, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 319, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 320, 199, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 321, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 322, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 305, 323, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 324, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 268, 325, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 205, 326, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 66, 327, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(6 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 329, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 330, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 51, 0, ⟨(1414213562373 : Int), 999999999999⟩, ⟨(707106781187 : Int), 499999999999⟩, ⟨(1414213562373 : Int), 999999999999⟩, ⟨(707106781187 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨4, 331, 332, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 329, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 334, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 333, 335, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 53, 336, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 337, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 49⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 339, 340, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(50 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 341, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 343, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 339, 345, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 346, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 347, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 344, 348, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 339, 350, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 351, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 352, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 339, 354, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 355, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 357, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 358, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 359, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 360, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 362, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 361, 363, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 364, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 366, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 367, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 7, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 368, 369, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 370, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 365, 371, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 372, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 373, 227, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 374, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 375, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 356, 376, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 339, 378, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 379, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 69, 381, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 382, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 383, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 384, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 386, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 385, 387, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 388, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 390, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 391, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 392, 393, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 13, 394, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 389, 395, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 396, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 397, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨11, 398, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 399, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 380, 400, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 339, 402, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 403, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 404, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 401, 405, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 377, 406, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 353, 407, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 349, 408, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 338, 409, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 328, 410, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 50, 411, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem ribCq_low (i : Fin 6) : ((ribCert.lo i).toQ : ℝ) ≤ ((ribCert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [ribCert, ribLo, ribCq, QR.toQ]

theorem ribCq_high (i : Fin 6) : ((ribCert.cq i).toQ : ℝ) ≤ ((ribCert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [ribCert, ribHi, ribCq, QR.toQ]

theorem ribW_ge_lo (i : Fin 6) :
    ((ribCert.cq i).toQ : ℝ) - ((ribCert.lo i).toQ : ℝ) ≤ ((ribCert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [ribCert, ribLo, ribCq, ribWq, QR.toQ]

theorem ribW_ge_hi (i : Fin 6) :
    ((ribCert.hi i).toQ : ℝ) - ((ribCert.cq i).toQ : ℝ) ≤ ((ribCert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [ribCert, ribHi, ribCq, ribWq, QR.toQ]

/-- The leaf's semantic context. -/
noncomputable def ribCtx : NLCtx ribCert :=
  mkCtx ribCert ribCq_low ribCq_high ribW_ge_lo ribW_ge_hi

/-- **The exact margin terminal**: one kernel decision, `gamma4_lin > 1/10`. -/
theorem ribCheckM : checkNLI6M preC ribCert (((1 : ℚ) / 10)) = true := by
  decide +kernel

/-- The same certificate passes the plain exact checker. -/
theorem ribCheck : checkNLI6 preC ribCert = true :=
  checkNLI6_of_checkNLI6M ribCheckM

/-- **Leaf positivity**: `sRoot.f > 1/10` on the whole leaf box. -/
theorem ribLeafPos : ∀ x ∈ ribCtx.D,
    (((1 : ℚ) / 10 : ℚ) : ℝ) < (sRoot ribCert ribCtx (sStepOf ribCtx)).f x :=
  checkNLI6M_sound ribCert ribCtx (((1 : ℚ) / 10)) ribCheckM

/-! ## Endpoint facts of the leaf box -/

theorem ribLo_0 : ((ribCert.lo 0).toQ : ℝ) = 2.4627328 := by
  have e : (ribCert.lo 0 : QR) = ⟨(192401 : Int), 78124⟩ := by decide
  rw [e]; norm_num [QR.toQ]

theorem ribLo_1 : ((ribCert.lo 1).toQ : ℝ) = 2.44 := by
  have e : (ribCert.lo 1 : QR) = ⟨(61 : Int), 24⟩ := by decide
  rw [e]; norm_num [QR.toQ]

theorem ribLo_2 : ((ribCert.lo 2).toQ : ℝ) = 2.44 := by
  have e : (ribCert.lo 2 : QR) = ⟨(61 : Int), 24⟩ := by decide
  rw [e]; norm_num [QR.toQ]

theorem ribLo_3 : ((ribCert.lo 3).toQ : ℝ) = 2.44 := by
  have e : (ribCert.lo 3 : QR) = ⟨(61 : Int), 24⟩ := by decide
  rw [e]; norm_num [QR.toQ]

theorem ribLo_4 : ((ribCert.lo 4).toQ : ℝ) = 2.44 := by
  have e : (ribCert.lo 4 : QR) = ⟨(61 : Int), 24⟩ := by decide
  rw [e]; norm_num [QR.toQ]

theorem ribLo_5 : ((ribCert.lo 5).toQ : ℝ) = 2.44 := by
  have e : (ribCert.lo 5 : QR) = ⟨(61 : Int), 24⟩ := by decide
  rw [e]; norm_num [QR.toQ]

theorem ribHi_all (i : Fin 6) : ((ribCert.hi i).toQ : ℝ) = 2.4635 := by
  have e : (ribCert.hi i : QR) = ⟨(4927 : Int), 1999⟩ := by
    fin_cases i <;> decide
  rw [e]; norm_num [QR.toQ]

/-- The statement box of `bank_TSKAJXYRIBCYXUsym` (HOL `ineq.hl:183`). -/
def ribBankBox (x : Fin 6 → ℝ) : Prop :=
  2.001 ≤ x 0 ∧ x 0 ≤ 2 * hminus ∧
  2 ≤ x 1 ∧ x 1 ≤ 2 * hminus ∧
  2 ≤ x 2 ∧ x 2 ≤ 2 * hminus ∧
  2 ≤ x 3 ∧ x 3 ≤ 2 * hminus ∧
  2 ≤ x 4 ∧ x 4 ≤ 2 * hminus ∧
  2 ≤ x 5 ∧ x 5 ≤ 2 * hminus

/-- **Boundary control**: the leaf box is inside the bank statement box. -/
theorem ribBox_in_bank {x : Fin 6 → ℝ} (hx : x ∈ ribCtx.D) : ribBankBox x := by
  unfold ribBankBox
  have h1 := hx 0
  have h2 := hx 1
  have h3 := hx 2
  have h4 := hx 3
  have h5 := hx 4
  have h6 := hx 5
  obtain ⟨h1l, h1h⟩ := h1
  obtain ⟨h2l, h2h⟩ := h2
  obtain ⟨h3l, h3h⟩ := h3
  obtain ⟨h4l, h4h⟩ := h4
  obtain ⟨h5l, h5h⟩ := h5
  obtain ⟨h6l, h6h⟩ := h6
  have hm := Kepler.Text.QitnpeaAlign.two_hminus_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ribLo_0] at h1l; linarith
  · rw [ribHi_all 0] at h1h; linarith [hm.1]
  · rw [ribLo_1] at h2l; linarith
  · rw [ribHi_all 1] at h2h; linarith [hm.1]
  · rw [ribLo_2] at h3l; linarith
  · rw [ribHi_all 2] at h3h; linarith [hm.1]
  · rw [ribLo_3] at h4l; linarith
  · rw [ribHi_all 3] at h4h; linarith [hm.1]
  · rw [ribLo_4] at h5l; linarith
  · rw [ribHi_all 4] at h5h; linarith [hm.1]
  · rw [ribLo_5] at h6l; linarith
  · rw [ribHi_all 5] at h6h; linarith [hm.1]

/-- **Negative control (inverted box)**: raising `lo 0` above `hi 0` is rejected. -/
theorem ribNegBoxInverted :
    checkNLI6M preC { ribCert with lo := fun i => if i = 0 then ⟨(53 : Int), 19⟩ else ribLo i }
      (((1 : ℚ) / 10)) = false := by
  decide +kernel

/-- **Boundary control**: the leaf box is well-formed. -/
theorem ribBoxOK : dBoxOK ribCert = true := by
  decide +kernel


end Kepler.Text.OxRibcyxu
