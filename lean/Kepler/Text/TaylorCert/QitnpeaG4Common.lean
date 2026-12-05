/-
Kepler.Text.TaylorCert.QitnpeaG4Common — lane `qitnpea-fleet-compact-w1` (2026-12-05).

**Shared g4 node table and leaf plumbing.**  The 413-node tag-10 table is fixed
up to the seven tag-`6` constant nodes (line indexes 48/83/107/127/173/198/226,
0-based), so the eight invariant chunks are named once and each leaf passes its
seven 4-tuples of `QR` constants.  `g4Shape` is the leaf-independent shape
alignment (`nodeShape` ignores the constants of a tag-`6` node), `mkCtxOf` is
the one-`boxOkB`-check context builder, and `g4LeafBank` is the generic bank.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaTermHybrid
import Kepler.Text.TaylorCert.QAL0000Leaf
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign
open Kepler.Text.QitnpeaRad2 (boxOkB boxOkB_spec BoxOk mkCtxOf rad2W rad2W_le rad2LeafBank)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- A tag-`6` node (constant rational) of the g4 DAG. -/
def g4Node6 (a b : Nat) (p0 p1 p2 p3 : QR) : NNode 6 :=
  ⟨6, a, b, p0, p1, p2, p3, 0, 0, dZeroJet 6⟩

/-- The four rational constants of one tag-`6` node. -/
structure G4C where
  p0 : QR
  p1 : QR
  p2 : QR
  p3 : QR


/-- Invariant nodes 0 of the 413-line g4 table. -/
def g4Pre0 : List (NNode 6) := [
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 8, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 10, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 12, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 11, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 15, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 16, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 14, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 5, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 7, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 21, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 22, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 4, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 23, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 20, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 19, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 9, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 29, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 30, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 31, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 32, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 28, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 27, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 36, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 35, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 39, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 38, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 42, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 41, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 45, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 44, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 1 of the 413-line g4 table. -/
def g4Pre1 : List (NNode 6) := [
  ⟨ 0, 0, 0, ⟨(1 : Int), 11⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 48, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, sol0Lit⟩,
  ⟨ 0, 0, 0, ⟨(8 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 6, 53, 0, ⟨(1414213562373 : Int), 499999999999⟩, ⟨(2828427124747 : Int), 999999999999⟩, ⟨(1414213562373 : Int), 499999999999⟩, ⟨(2828427124747 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 52, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, piLit⟩,
  ⟨ 4, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(20 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 59, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 58, 60, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 5, 61, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 51, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 5, 57, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 64, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(1 : Int), 1⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 57, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 70, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 71, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 72, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 74, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 73, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 76, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 77, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 56, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 81, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 2 of the 413-line g4 table. -/
def g4Pre2 : List (NNode 6) := [
  ⟨ 5, 83, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 80, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 85, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 86, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 9, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 89, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 90, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 91, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 16, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 93, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 92, 94, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 95, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 9, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 97, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 98, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 4, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 99, 100, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 7, 101, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 96, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 103, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 56, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 105, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 3 of the 413-line g4 table. -/
def g4Pre3 : List (NNode 6) := [
  ⟨ 5, 107, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 104, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 109, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 87, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 113, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 114, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 115, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 45, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 116, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 118, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 31, 120, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 9, 121, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 119, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 123, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 56, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 125, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 4 of the 413-line g4 table. -/
def g4Pre4 : List (NNode 6) := [
  ⟨ 5, 127, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 124, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 129, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 130, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 112, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 132, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 134, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 13, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 135, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 16, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 137, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 36, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 139, 140, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 141, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 13, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 143, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 144, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 9, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 145, 146, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 147, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 142, 148, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 149, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 150, 84, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 151, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 154, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 155, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 156, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 157, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 9, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 159, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 158, 160, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 161, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 163, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 164, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 165, 166, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 13, 167, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 162, 168, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 169, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 56, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 171, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 5 of the 413-line g4 table. -/
def g4Pre5 : List (NNode 6) := [
  ⟨ 5, 173, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 170, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 175, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 176, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 153, 177, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 179, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 180, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 181, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 182, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 184, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 183, 185, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 186, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 188, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 189, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 190, 191, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 16, 192, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 187, 193, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 194, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 56, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 196, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 6 of the 413-line g4 table. -/
def g4Pre6 : List (NNode 6) := [
  ⟨ 5, 198, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 195, 199, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 200, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 201, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 178, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 203, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 133, 204, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 13, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 206, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 207, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 209, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 210, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 7, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 212, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 211, 213, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 214, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 13, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 216, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 217, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 16, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 218, 219, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 220, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 215, 221, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 222, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 56, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 224, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- Invariant nodes 7 of the 413-line g4 table. -/
def g4Pre7 : List (NNode 6) := [
  ⟨ 5, 226, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 223, 227, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 228, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 229, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 159, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 231, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 232, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 233, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 154, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 234, 235, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 236, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 9, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 238, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 239, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 240, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 13, 241, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 237, 242, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 243, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 244, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 245, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 246, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 230, 247, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 249, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 250, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 251, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 42, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 252, 253, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 254, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 4, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 256, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 257, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 7, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 258, 259, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 9, 260, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 255, 261, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 262, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 263, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 264, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 265, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 248, 266, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 267, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 212, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 269, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 270, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 271, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 206, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 272, 273, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 274, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 7, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 276, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 277, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 9, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 278, 279, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 280, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 275, 281, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 282, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 283, 227, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 284, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 285, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 93, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 287, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 288, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 289, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 88, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 290, 291, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 292, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 16, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 294, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 295, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 2, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 296, 297, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 7, 298, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 293, 299, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 300, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 301, 108, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 302, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 303, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 286, 304, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 184, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 306, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 307, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 308, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 179, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 309, 310, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 311, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 4, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 313, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 314, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 13, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 315, 316, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 16, 317, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 312, 318, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 319, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 320, 199, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 321, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 322, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 305, 323, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 324, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 268, 325, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 205, 326, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 66, 327, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(6 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 329, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 330, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 6, 51, 0, ⟨(1414213562373 : Int), 999999999999⟩, ⟨(707106781187 : Int), 499999999999⟩, ⟨(1414213562373 : Int), 999999999999⟩, ⟨(707106781187 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 331, 332, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 329, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 5, 334, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 333, 335, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 53, 336, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 337, 65, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(63 : Int), 49⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 339, 340, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 0, 0, 0, ⟨(50 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 341, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 343, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 6, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 339, 345, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 346, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 347, 111, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 344, 348, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 8, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 339, 350, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 351, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 352, 131, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 3, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 339, 354, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 355, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 357, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 358, 208, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 359, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 360, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 16, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 362, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 361, 363, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 364, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 9, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 366, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 367, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 7, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 368, 369, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 370, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 365, 371, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 372, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 373, 227, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 374, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 375, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 356, 376, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 12, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 339, 378, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 379, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 2, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 69, 381, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 382, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 383, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 384, 138, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 4, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 386, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 385, 387, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 388, 69, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 2, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 390, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 391, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 392, 393, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 13, 394, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 389, 395, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 0, 396, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 397, 174, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 10, 398, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 68, 399, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 380, 400, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 15, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 339, 402, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 403, 342, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 404, 202, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 401, 405, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 377, 406, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 353, 407, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 2, 349, 408, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 4, 338, 409, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 328, 410, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨ 3, 50, 411, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-- The 413-node g4 table: eight invariant chunks around the seven
per-leaf tag-`6` constant nodes. -/
def g4Nodes (c0 c1 c2 c3 c4 c5 c6 : G4C) : List (NNode 6) :=
  g4Pre0 ++
    [g4Node6 47 0 c0.p0 c0.p1 c0.p2 c0.p3] ++
    g4Pre1 ++
    [g4Node6 82 0 c1.p0 c1.p1 c1.p2 c1.p3] ++
    g4Pre2 ++
    [g4Node6 106 0 c2.p0 c2.p1 c2.p2 c2.p3] ++
    g4Pre3 ++
    [g4Node6 126 0 c3.p0 c3.p1 c3.p2 c3.p3] ++
    g4Pre4 ++
    [g4Node6 172 0 c4.p0 c4.p1 c4.p2 c4.p3] ++
    g4Pre5 ++
    [g4Node6 197 0 c5.p0 c5.p1 c5.p2 c5.p3] ++
    g4Pre6 ++
    [g4Node6 225 0 c6.p0 c6.p1 c6.p2 c6.p3] ++
    g4Pre7

/-- The `L0000` constants, used as the shape witnesses. -/
def g4C0 : G4C := ⟨⟨(7194190889161 : Int), 499999999999⟩, ⟨(14388381778323 : Int), 999999999999⟩, ⟨(430864452319 : Int), 31249999999⟩, ⟨(14965006645333 : Int), 999999999999⟩⟩
def g4C1 : G4C := ⟨⟨(3561421250509 : Int), 49999999999⟩, ⟨(71228425010181 : Int), 999999999999⟩, ⟨(13603480174573 : Int), 199999999999⟩, ⟨(74300809129927 : Int), 999999999999⟩⟩
def g4C2 : G4C := ⟨⟨(29193594976763 : Int), 499999999999⟩, ⟨(58387189953527 : Int), 999999999999⟩, ⟨(11001339355363 : Int), 199999999999⟩, ⟨(6158239367743 : Int), 99999999999⟩⟩
def g4C3 : G4C := ⟨⟨(14313058599713 : Int), 199999999999⟩, ⟨(35782646499283 : Int), 499999999999⟩, ⟨(16957560003323 : Int), 249999999999⟩, ⟨(3755742557631 : Int), 49999999999⟩⟩
def g4C4 : G4C := ⟨⟨(1811573704169 : Int), 31249999999⟩, ⟨(57970358533409 : Int), 999999999999⟩, ⟨(440648201197 : Int), 7999999999⟩, ⟨(60722364952711 : Int), 999999999999⟩⟩
def g4C5 : G4C := ⟨⟨(1811573704169 : Int), 31249999999⟩, ⟨(57970358533409 : Int), 999999999999⟩, ⟨(27541487993673 : Int), 499999999999⟩, ⟨(60720595298147 : Int), 999999999999⟩⟩
def g4C6 : G4C := ⟨⟨(19230096706977 : Int), 249999999999⟩, ⟨(76920386827909 : Int), 999999999999⟩, ⟨(73553378009443 : Int), 999999999999⟩, ⟨(8014606916693 : Int), 99999999999⟩⟩

/-- The base table (shape witness). -/
def g4NodesBase : List (NNode 6) := g4Nodes g4C0 g4C1 g4C2 g4C3 g4C4 g4C5 g4C6

/-- **One shape decision for the whole fleet**: the builder never changes
`nodeShape` (a tag-`6` node has shape `⟨6, a, 0, dZero⟩` for every constant). -/
theorem g4Node6_shape (a b : Nat) (p0 p1 p2 p3 : QR) :
    nodeShape (g4Node6 a b p0 p1 p2 p3) = ⟨6, a, b, dZero⟩ := rfl

theorem g4Nodes_map_shape (c0 c1 c2 c3 c4 c5 c6 : G4C) :
    (g4Nodes c0 c1 c2 c3 c4 c5 c6).map nodeShape = g4NodesBase.map nodeShape := by
  simp only [g4Nodes, g4NodesBase, List.map_append, List.map_cons, List.map_nil,
    g4Node6_shape]

theorem g4ShapeBase : g4NodesBase.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem g4Shape (c0 c1 c2 c3 c4 c5 c6 : G4C) :
    (g4Nodes c0 c1 c2 c3 c4 c5 c6).map nodeShape = pshapes.map PShape6.src :=
  (g4Nodes_map_shape c0 c1 c2 c3 c4 c5 c6).trans g4ShapeBase

/-- **The g4 certificate**: the per-leaf box, centre, widths and the seven
constant nodes over the shared table. -/
def mkG4Cert (lo hi cq wq : Fin 6 → QR) (c0 c1 c2 c3 c4 c5 c6 : G4C) :
    NLICert 6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := g4Nodes c0 c1 c2 c3 c4 c5 c6

/-- **The g4 leaf bank from one box check and one packed terminal check**. -/
theorem g4LeafBank (lo hi cq wq : Fin 6 → QR) (c0 c1 c2 c3 c4 c5 c6 : G4C)
    (ctx : NLCtx (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6))
    (hok : boxOkB lo hi cq wq = true)
    (hcheck : pCheckTermH (rad2W (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6))
      (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6) ((57 : ℚ) / 5000) = true)
    (x : Fin 6 → ℝ) (hx : x ∈ ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  pCheckTermH_bank (cert := mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6) (ctx := ctx)
    (wp := rad2W (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6))
    (fun i => rad2W_le (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6) i)
    (boxOkB_spec hok).wq_nonneg
    (vocab_of_shape (g4Shape c0 c1 c2 c3 c4 c5 c6) posShapes_ops)
    (nodesPos_of_shape (g4Shape c0 c1 c2 c3 c4 c5 c6) posShapes_len)
    (g4Shape c0 c1 c2 c3 c4 c5 c6) hpos hfoldPS hcheck hx hs

end QitnpeaTerm
end Kepler.Text.TaylorCert

