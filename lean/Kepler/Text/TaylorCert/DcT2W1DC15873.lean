/-
Kepler.Text.TaylorCert.DcT2W1DC15873 — lane `wt1-dcjet-adapter-w1` (2026-12-03).

**Pilot: the landed wt1 leaf `W1DC15873` (152-node box + point DAGs) re-emitted
as a `DcT2` T2 certificate, end-to-end without `pjWfB` and without the leaf's
per-node literal chains.**

The two node lists are the leaf's own `def J… := DCJetKit.…` tree (in file
order, 13 shared jet constants first), with two classes of nodes collapsed to
`T2Lit` literals (each carrying the leaf's own `_mem` theorem):

* the 13 shared constants (`JSI`, `JPI`, `JMM1`, `JMM2`, the integer constants
  and the rational-constant sprays `JCH`, `JCH0`, `JCH0i`, `JC008`, `JC112`);
* the box `Dlt` corner bracket (`JDlt`, `DltCorner_mem`) and the six `matan`
  nodes per pass (`JMtA/B/C` = `dMatan9`, `JMgA/B/C` = `dMatanMir` — the arms
  the packed route delegates and gates with `pjWfB`).

Nodes unreachable from the root once those literals are in place (`JDltN` and
the `JTA/JGA` jet subtrees) are dropped; liveness is computed from the root.
Every remaining node is a structural recomputation checked by the kernel:
`coord`/`add`/`sub`/`mul`/`inv`, 94 per pass.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.DcT2
import Kepler.Text.TaylorSecond.W1DC15873

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text.TaylorCert
namespace DcT2W1DC15873

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.DCKit
open Kepler.Text.TaylorSecond.DCJetKit
open Kepler.Text.TaylorCert.DcT2
open Kepler.Text.TaylorSecond.W1DC15873

/-! ## The two node lists -/

noncomputable def nodesB : List (T2Node D) := [
  ⟨0, 0, 0, some (⟨JSI, fSI, JSI_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JPI, fPI, JPI_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JMM1, fMM1, JMM1_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JMM2, fMM2, JMM2_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC2, fC2, JC2_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC4, fC4, JC4_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC8, fC8, JC8_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCN2, fCN2, JCN2_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCH, fCH, JCH_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCH0, fCH0, JCH0_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCH0i, fCH0i, JCH0i_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC008, fC008, JC008_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC112, fC112, JC112_mem D⟩ : T2Lit D)⟩,
  ⟨1, 0, 0, none⟩,
  ⟨1, 1, 0, none⟩,
  ⟨1, 2, 0, none⟩,
  ⟨4, 13, 13, none⟩,
  ⟨4, 14, 14, none⟩,
  ⟨4, 15, 15, none⟩,
  ⟨4, 0, 14, none⟩,
  ⟨4, 19, 13, none⟩,
  ⟨4, 14, 16, none⟩,
  ⟨4, 21, 8, none⟩,
  ⟨2, 20, 22, none⟩,
  ⟨2, 17, 16, none⟩,
  ⟨3, 24, 18, none⟩,
  ⟨4, 0, 25, none⟩,
  ⟨4, 26, 8, none⟩,
  ⟨2, 23, 27, none⟩,
  ⟨4, 13, 17, none⟩,
  ⟨4, 29, 8, none⟩,
  ⟨2, 28, 30, none⟩,
  ⟨4, 0, 15, none⟩,
  ⟨4, 32, 14, none⟩,
  ⟨4, 15, 17, none⟩,
  ⟨4, 34, 8, none⟩,
  ⟨2, 33, 35, none⟩,
  ⟨2, 18, 17, none⟩,
  ⟨3, 37, 16, none⟩,
  ⟨4, 0, 38, none⟩,
  ⟨4, 39, 8, none⟩,
  ⟨2, 36, 40, none⟩,
  ⟨4, 14, 18, none⟩,
  ⟨4, 42, 8, none⟩,
  ⟨2, 41, 43, none⟩,
  ⟨4, 0, 13, none⟩,
  ⟨4, 45, 15, none⟩,
  ⟨4, 13, 18, none⟩,
  ⟨4, 47, 8, none⟩,
  ⟨2, 46, 48, none⟩,
  ⟨2, 16, 18, none⟩,
  ⟨3, 50, 17, none⟩,
  ⟨4, 0, 51, none⟩,
  ⟨4, 52, 8, none⟩,
  ⟨2, 49, 53, none⟩,
  ⟨4, 15, 16, none⟩,
  ⟨4, 55, 8, none⟩,
  ⟨2, 54, 56, none⟩,
  ⟨4, 17, 51, none⟩,
  ⟨4, 18, 25, none⟩,
  ⟨4, 16, 38, none⟩,
  ⟨4, 4, 14, none⟩,
  ⟨4, 4, 15, none⟩,
  ⟨4, 4, 13, none⟩,
  ⟨4, 14, 8, none⟩,
  ⟨4, 15, 8, none⟩,
  ⟨3, 9, 64, none⟩,
  ⟨3, 9, 65, none⟩,
  ⟨4, 66, 10, none⟩,
  ⟨4, 67, 10, none⟩,
  ⟨5, 1, 0, none⟩,
  ⟨4, 4, 2, none⟩,
  ⟨4, 71, 70, none⟩,
  ⟨4, 6, 3, none⟩,
  ⟨4, 73, 70, none⟩,
  ⟨5, 58, 0, none⟩,
  ⟨5, 59, 0, none⟩,
  ⟨5, 60, 0, none⟩,
  ⟨5, 31, 0, none⟩,
  ⟨5, 44, 0, none⟩,
  ⟨5, 57, 0, none⟩,
  ⟨4, 61, 75, none⟩,
  ⟨4, 62, 76, none⟩,
  ⟨4, 63, 77, none⟩,
  ⟨0, 0, 0, some (⟨Box.JMtA, fMtA, Box.JMtA_mem⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨Box.JMtB, fMtB, Box.JMtB_mem⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨Box.JMtC, fMtC, Box.JMtC_mem⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨Box.JMgA, fMgA, Box.JMgA_mem⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨Box.JMgB, fMgB, Box.JMgB_mem⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨Box.JMgC, fMgC, Box.JMgC_mem⟩ : T2Lit D)⟩,
  ⟨4, 81, 87, none⟩,
  ⟨4, 82, 88, none⟩,
  ⟨4, 83, 89, none⟩,
  ⟨4, 84, 78, none⟩,
  ⟨4, 85, 79, none⟩,
  ⟨4, 86, 80, none⟩,
  ⟨2, 93, 94, none⟩,
  ⟨2, 96, 95, none⟩,
  ⟨4, 72, 97, none⟩,
  ⟨3, 12, 98, none⟩,
  ⟨4, 68, 90, none⟩,
  ⟨4, 69, 91, none⟩,
  ⟨2, 100, 101, none⟩,
  ⟨4, 74, 102, none⟩,
  ⟨4, 11, 92, none⟩,
  ⟨2, 99, 103, none⟩,
  ⟨3, 105, 104, none⟩
]

noncomputable def nodesP : List (T2Node Dpt) := [
  ⟨0, 0, 0, some (⟨JSI, fSI, JSI_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JPI, fPI, JPI_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JMM1, fMM1, JMM1_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JMM2, fMM2, JMM2_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC2, fC2, JC2_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC4, fC4, JC4_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC8, fC8, JC8_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCN2, fCN2, JCN2_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCH, fCH, JCH_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCH0, fCH0, JCH0_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCH0i, fCH0i, JCH0i_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC008, fC008, JC008_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC112, fC112, JC112_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨1, 0, 0, none⟩,
  ⟨1, 1, 0, none⟩,
  ⟨1, 2, 0, none⟩,
  ⟨4, 13, 13, none⟩,
  ⟨4, 14, 14, none⟩,
  ⟨4, 15, 15, none⟩,
  ⟨4, 0, 14, none⟩,
  ⟨4, 19, 13, none⟩,
  ⟨4, 14, 16, none⟩,
  ⟨4, 21, 8, none⟩,
  ⟨2, 20, 22, none⟩,
  ⟨2, 17, 16, none⟩,
  ⟨3, 24, 18, none⟩,
  ⟨4, 0, 25, none⟩,
  ⟨4, 26, 8, none⟩,
  ⟨2, 23, 27, none⟩,
  ⟨4, 13, 17, none⟩,
  ⟨4, 29, 8, none⟩,
  ⟨2, 28, 30, none⟩,
  ⟨4, 0, 15, none⟩,
  ⟨4, 32, 14, none⟩,
  ⟨4, 15, 17, none⟩,
  ⟨4, 34, 8, none⟩,
  ⟨2, 33, 35, none⟩,
  ⟨2, 18, 17, none⟩,
  ⟨3, 37, 16, none⟩,
  ⟨4, 0, 38, none⟩,
  ⟨4, 39, 8, none⟩,
  ⟨2, 36, 40, none⟩,
  ⟨4, 14, 18, none⟩,
  ⟨4, 42, 8, none⟩,
  ⟨2, 41, 43, none⟩,
  ⟨4, 0, 13, none⟩,
  ⟨4, 45, 15, none⟩,
  ⟨4, 13, 18, none⟩,
  ⟨4, 47, 8, none⟩,
  ⟨2, 46, 48, none⟩,
  ⟨2, 16, 18, none⟩,
  ⟨3, 50, 17, none⟩,
  ⟨4, 0, 51, none⟩,
  ⟨4, 52, 8, none⟩,
  ⟨2, 49, 53, none⟩,
  ⟨4, 15, 16, none⟩,
  ⟨4, 55, 8, none⟩,
  ⟨2, 54, 56, none⟩,
  ⟨4, 17, 51, none⟩,
  ⟨4, 18, 25, none⟩,
  ⟨4, 16, 38, none⟩,
  ⟨4, 4, 14, none⟩,
  ⟨4, 4, 15, none⟩,
  ⟨4, 4, 13, none⟩,
  ⟨4, 14, 8, none⟩,
  ⟨4, 15, 8, none⟩,
  ⟨3, 9, 64, none⟩,
  ⟨3, 9, 65, none⟩,
  ⟨4, 66, 10, none⟩,
  ⟨4, 67, 10, none⟩,
  ⟨5, 1, 0, none⟩,
  ⟨4, 4, 2, none⟩,
  ⟨4, 71, 70, none⟩,
  ⟨4, 6, 3, none⟩,
  ⟨4, 73, 70, none⟩,
  ⟨5, 58, 0, none⟩,
  ⟨5, 59, 0, none⟩,
  ⟨5, 60, 0, none⟩,
  ⟨5, 31, 0, none⟩,
  ⟨5, 44, 0, none⟩,
  ⟨5, 57, 0, none⟩,
  ⟨4, 61, 75, none⟩,
  ⟨4, 62, 76, none⟩,
  ⟨4, 63, 77, none⟩,
  ⟨0, 0, 0, some (⟨Pt.JMtA, fMtA, Pt.JMtA_mem⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨Pt.JMtB, fMtB, Pt.JMtB_mem⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨Pt.JMtC, fMtC, Pt.JMtC_mem⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨Pt.JMgA, fMgA, Pt.JMgA_mem⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨Pt.JMgB, fMgB, Pt.JMgB_mem⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨Pt.JMgC, fMgC, Pt.JMgC_mem⟩ : T2Lit Dpt)⟩,
  ⟨4, 81, 87, none⟩,
  ⟨4, 82, 88, none⟩,
  ⟨4, 83, 89, none⟩,
  ⟨4, 84, 78, none⟩,
  ⟨4, 85, 79, none⟩,
  ⟨4, 86, 80, none⟩,
  ⟨2, 93, 94, none⟩,
  ⟨2, 96, 95, none⟩,
  ⟨4, 72, 97, none⟩,
  ⟨3, 12, 98, none⟩,
  ⟨4, 68, 90, none⟩,
  ⟨4, 69, 91, none⟩,
  ⟨2, 100, 101, none⟩,
  ⟨4, 74, 102, none⟩,
  ⟨4, 11, 92, none⟩,
  ⟨2, 99, 103, none⟩,
  ⟨3, 105, 104, none⟩
]

noncomputable def nodesB20 : List (T2Node D) := [
  ⟨0, 0, 0, some (⟨JSI, fSI, JSI_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JPI, fPI, JPI_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JMM1, fMM1, JMM1_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JMM2, fMM2, JMM2_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC2, fC2, JC2_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC4, fC4, JC4_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC8, fC8, JC8_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCN2, fCN2, JCN2_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCH, fCH, JCH_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCH0, fCH0, JCH0_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JCH0i, fCH0i, JCH0i_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC008, fC008, JC008_mem D⟩ : T2Lit D)⟩,
  ⟨0, 0, 0, some (⟨JC112, fC112, JC112_mem D⟩ : T2Lit D)⟩,
  ⟨1, 0, 0, none⟩,
  ⟨1, 1, 0, none⟩,
  ⟨1, 2, 0, none⟩,
  ⟨4, 13, 13, none⟩,
  ⟨4, 14, 14, none⟩,
  ⟨4, 15, 15, none⟩,
  ⟨4, 0, 14, none⟩
]

noncomputable def nodesP20 : List (T2Node Dpt) := [
  ⟨0, 0, 0, some (⟨JSI, fSI, JSI_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JPI, fPI, JPI_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JMM1, fMM1, JMM1_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JMM2, fMM2, JMM2_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC2, fC2, JC2_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC4, fC4, JC4_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC8, fC8, JC8_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCN2, fCN2, JCN2_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCH, fCH, JCH_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCH0, fCH0, JCH0_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JCH0i, fCH0i, JCH0i_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC008, fC008, JC008_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨0, 0, 0, some (⟨JC112, fC112, JC112_mem Dpt⟩ : T2Lit Dpt)⟩,
  ⟨1, 0, 0, none⟩,
  ⟨1, 1, 0, none⟩,
  ⟨1, 2, 0, none⟩,
  ⟨4, 13, 13, none⟩,
  ⟨4, 14, 14, none⟩,
  ⟨4, 15, 15, none⟩,
  ⟨4, 0, 14, none⟩
]

/-- The box domain's coordinate brackets. -/
def Bbox : Fin 3 → DC := fun i => match i with | 0 => I4 | 1 => I5 | 2 => I6

/-- The point domain's coordinate brackets. -/
def Bpt : Fin 3 → DC := fun i => match i with | 0 => P4 | 1 => P5 | 2 => P6

/-- The width scale: `w i = wz i · 2^-KW`. -/
def KW : ℤ := 201
/-- The slack scale. -/
def KZ : ℤ := 1024

noncomputable def passB : T2Pass D := ⟨Bbox, nodesB⟩
noncomputable def passP : T2Pass Dpt := ⟨Bpt, nodesP⟩

/-! ## Kernel checks (one decision per pass, plus the terminal facts) -/

/-- **Box pass accepted**: the recompute fold produces the leaf's own box root
jet `Box.JTop` (the DAG's 94 structural nodes + 20 literals). -/
theorem runB : t2RunIs passB Box.JTop = true := by decide +kernel

/-- **Point pass accepted**: the fold produces `Pt.JTop`. -/
theorem runP : t2RunIs passP Pt.JTop = true := by decide +kernel

/-- The point-pass root value's scale guard (from the leaf's `val_facts`,
transported along `Pt.ev_Top`). -/
theorem kP : Pt.JTop.value.k ≤ KZ := by
  rw [Pt.ev_Top]; decide

/-- The box-pass partial scales (from the leaf's `val_facts`, transported along
`G0_eq`/`G1_eq`/`G2_eq`). -/
theorem k0 : (Box.JTop.part 0).k ≤ KZ - KW := by
  rw [← G0_eq]; decide
theorem k1 : (Box.JTop.part 1).k ≤ KZ - KW := by
  rw [← G1_eq]; decide
theorem k2 : (Box.JTop.part 2).k ≤ KZ - KW := by
  rw [← G2_eq]; decide

/-- The integer terminal slack of the leaf (`V := Pt.JTop.value`,
`G := Box.JTop.part`, `wz`, 201, 1024) — the leaf's own `slackZ` sign. -/
theorem slack : 0 < t2SlackZ Pt.JTop.value (Box.JTop.part 0) (Box.JTop.part 1)
    (Box.JTop.part 2) wz0 wz1 wz2 KW KZ := by
  rw [Pt.ev_Top, ← G0_eq, ← G1_eq, ← G2_eq]
  decide +kernel

/-- The width representation `w i = wz i · 2^-201`. -/
theorem wrep0 : w 0 = ((wz0 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)) := by
  norm_num [w, w0, wz0, KW, s2]
theorem wrep1 : w 1 = ((wz1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)) := by
  norm_num [w, w1, wz1, KW, s2]
theorem wrep2 : w 2 = ((wz2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)) := by
  norm_num [w, w2, wz2, KW, s2]

/-! ## The domain membership facts -/

/-- The box brackets contain the box coordinates. -/
theorem hboxB : ∀ x ∈ D, ∀ i, (Bbox i).mem (x i) := by
  intro x hx i
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

/-- The point brackets contain the point domain (which is `{c}`). -/
theorem hboxP : ∀ x ∈ Dpt, ∀ i, (Bpt i).mem (x i) := by
  intro x hx i
  rw [show x = c from hx]
  fin_cases i
  · exact P4_mem
  · exact P5_mem
  · exact P6_mem

/-! ## End-to-end: the leaf's positivity statement through the adapter -/

/-- The width vector as the certificate's `wz` (scale `2^-201`). -/
def wz : Fin 3 → ℤ := fun i => match i with | 0 => wz0 | 1 => wz1 | 2 => wz2

/-- **The pilot end-to-end**: the T2 certificate's two folds carry `fTop`'s
centre value and box-wide gradient, the integer slack is positive, and
`dcT2_pos` gives positivity on the leaf's box — the same statement as the
landed `W1DC15873.Top_pos`, with no `pjWfB`, no per-node literal chains, and no
`ValidA.h_mem`. -/
theorem Top_pos_via_T2 : ∀ x ∈ D, 0 < fTop x := by
  have hB : t2Run passB = some Box.JTop := t2RunIs_sound runB
  have hP : t2Run passP = some Pt.JTop := t2RunIs_sound runP
  obtain ⟨SB, restB, hfoldB, hSBJ, hSBmem⟩ := t2Run_sound passB hboxB Box.JTop hB
  obtain ⟨SP, restP, hfoldP, hSPJ, hSPmem⟩ := t2Run_sound passP hboxP Pt.JTop hP
  have hfunB : rootFun (Fold2 (t2Sem passB.B (D := D) hboxB) passB.nodes []) = some fTop := by
    rfl
  have hfunP : rootFun (Fold2 (t2Sem passP.B (D := Dpt) hboxP) passP.nodes []) = some fTop := by
    rfl
  have hSBf : SB.f = fTop := by
    have h := hfunB
    rw [hfoldB] at h
    exact Option.some.inj (by simpa only [rootFun] using h)
  have hSPf : SP.f = fTop := by
    have h := hfunP
    rw [hfoldP] at h
    exact Option.some.inj (by simpa only [rootFun] using h)
  have hV : Pt.JTop.value.mem (fTop c) := by
    rw [hSPf] at hSPmem
    exact hSPmem.2.1 c rfl
  have hG : ∀ x ∈ D, ∀ i, (Box.JTop.part i).mem (partial1 i fTop x) := by
    intro x hx i
    rw [hSBf] at hSBmem
    exact hSBmem.2.2 x hx i
  have hC1 : ∀ x ∈ D, ContDiffAt ℝ 1 fTop x := by
    rw [hSBf] at hSBmem
    exact hSBmem.1
  exact t2Terminal_sound (f := fTop) (D := D) (c := c) (w := w)
    (rP := Pt.JTop) (rB := Box.JTop) (wz := wz) (KW := KW) (KZ := KZ)
    c_mem seg_mem hC1 w_abs hV hG wrep0 wrep1 wrep2 kP k0 k1 k2 slack

#print axioms runB
#print axioms runP
#print axioms slack
#print axioms kP
#print axioms k0
#print axioms k1
#print axioms k2
#print axioms wrep0
#print axioms wrep1
#print axioms wrep2
#print axioms hboxB
#print axioms hboxP
#print axioms Top_pos_via_T2

end DcT2W1DC15873
end Kepler.Text.TaylorCert
