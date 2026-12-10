/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaLeaf5 — lane `ixpotpa-collapse-pilot-w1` (2026-12-01).

**One real IXPOTPA leaf, 6D parent box + 5D child face (collapse).**

Provenance (real data, no fabrication):

* leaf: `docs/assets/p4wave1/run_tmB_IXPOTPA.log` `leaf 5` of the IXPOTPA
  `bb_arb` root box (`hminus`/`y1..y6`; the 6D data box is `y1..y6`; the
  polynomial does not use `hminus`).  Box (y1..y6) =
  `[2576980377/2^30, 711568707/2^28] × [4939212391/2^31, 10522669877/2^32]^2
   × [7347229491/2^31, 15967687475/2^32] × [4939212391/2^31, 2791728743/2^30]^2`;
* target: `deltaY` (branch-1 expression of `IXPOTPA`, `ineq.hl:1265`), emitted
  from the exact stack program `pipeline/interval/out/cases/IXPOTPA.json`
  `prog` (`0 - delta_y`, then negated here: 51 hash-consed nodes, tags
  0/1/2/3/4 only);
* the parent 6D Taylor certificate **fails** (`dSlackOk`), while the 5D child
  face `y5 = lo` **passes**; `checkCollapse` on axis `4` (`y5`) side `lo`
  passes with `dPB.lo ≈ 153.87 > 0`.

All numbers are the output of the exact `pipeline/nli6d/cert6.py` simulator
(QR/QI, `Int.ediv`, `roundQI` on the 2^-256 grid), cross-checked by the
`decide +kernel` checks below.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`
beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaCollapseKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaPilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)

set_option autoImplicit false

/-! ## The parent box (real IXPOTPA leaf 5) -/

def leafLo : Fin 6 → QR := ![⟨(2576980377 : Int), 1073741823⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(7347229491 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩]

def leafHi : Fin 6 → QR := ![⟨(711568707 : Int), 268435455⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(15967687475 : Int), 4294967295⟩, ⟨(2791728743 : Int), 1073741823⟩, ⟨(2791728743 : Int), 1073741823⟩]

def leafCq : Fin 6 → QR := ![⟨(5423255205 : Int), 2147483647⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(30662146457 : Int), 8589934591⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(10522669877 : Int), 4294967295⟩]

def leafWq : Fin 6 → QR := ![⟨(269294451 : Int), 2147483647⟩, ⟨(644245095 : Int), 8589934591⟩, ⟨(644245095 : Int), 8589934591⟩, ⟨(1273228493 : Int), 8589934591⟩, ⟨(644245095 : Int), 4294967295⟩, ⟨(644245095 : Int), 4294967295⟩]

/-- The 51-node `deltaY` DAG (branch-1 expression of IXPOTPA). -/
def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 12, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 17, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 24, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 21, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 30, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 33, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 29, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 36, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 40, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 39, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 43, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 42, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 46, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 45, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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

/-! ## Parent data checks -/

theorem parentPre : ∀ nd ∈ cert.nodes, preT nd = true :=
  List.all_eq_true.mp (by decide +kernel : cert.nodes.all preT = true)

/-- **The parent 6D Taylor certificate fails** (the collapse is necessary). -/
theorem parentCheckFalse : checkNLI6 preT cert = false := by decide +kernel

/-- The parent data fold is nonempty (51 nodes). -/
theorem parentFoldLen : (Fold (evalStep cert) cert.nodes []).map List.length = some 51 := by
  decide +kernel

/-- **The parent-box `Jet 6` literal** (`dataRoot cert`), and the collapse
directive on axis `4` (`y5`), lower face. -/
def collapseNode : CollapseNode 6 := ⟨4, CollapseSide.lo⟩

/-- `checkCollapse` passes on the parent literal: `dPB.lo ≈ 153.87 > 0`. -/
theorem collapseCheck : checkCollapse cert.wq (dataRoot cert) collapseNode = true := by
  decide +kernel

/-! ## The child face: `y5 = lo`, re-centred (`c' = lo`, `w' = 0`) -/

def childLo : Fin 6 → QR := ![⟨(2576980377 : Int), 1073741823⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(7347229491 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩]

def childHi : Fin 6 → QR := ![⟨(711568707 : Int), 268435455⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(15967687475 : Int), 4294967295⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(2791728743 : Int), 1073741823⟩]

def childCq : Fin 6 → QR := ![⟨(5423255205 : Int), 2147483647⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(30662146457 : Int), 8589934591⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(10522669877 : Int), 4294967295⟩]

def childWq : Fin 6 → QR := ![⟨(269294451 : Int), 2147483647⟩, ⟨(644245095 : Int), 8589934591⟩, ⟨(644245095 : Int), 8589934591⟩, ⟨(1273228493 : Int), 8589934591⟩, ⟨(0 : Int), 0⟩, ⟨(644245095 : Int), 4294967295⟩]

/-- Re-centring identity: `childLo = Function.update leafLo 4 (leafLo 4)`. -/
theorem childLo_eq : childLo = Function.update leafLo 4 (leafLo 4) := by
  funext i; fin_cases i <;> rfl

/-- Re-centring identity: `childHi = Function.update leafHi 4 (leafLo 4)`. -/
theorem childHi_eq : childHi = Function.update leafHi 4 (leafLo 4) := by
  funext i; fin_cases i <;> rfl

/-- Re-centring identity: `childCq = Function.update leafCq 4 (leafLo 4)`. -/
theorem childCq_eq : childCq = Function.update leafCq 4 (leafLo 4) := by
  funext i; fin_cases i <;> rfl

/-- Re-centring identity: `childWq = Function.update leafWq 4 0`. -/
theorem childWq_eq : childWq = Function.update leafWq 4 ⟨(0 : Int), 0⟩ := by
  funext i; fin_cases i <;> rfl

/-- The child certificate: the **same DAG**, re-centred on the face. -/
def childCert : NLICert6 where
  lo := childLo
  hi := childHi
  cq := childCq
  wq := childWq
  nodes := cert.nodes

theorem childCq_low (i : Fin 6) :
    ((childCert.lo i).toQ : ℝ) ≤ ((childCert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [childCert, childLo, childHi, childCq, leafLo, leafCq,
    Function.update, QR.toQ]

theorem childCq_high (i : Fin 6) :
    ((childCert.cq i).toQ : ℝ) ≤ ((childCert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [childCert, childLo, childHi, childCq, leafHi, leafCq,
    Function.update, QR.toQ]

theorem childW_ge_lo (i : Fin 6) :
    ((childCert.cq i).toQ : ℝ) - ((childCert.lo i).toQ : ℝ) ≤ ((childCert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [childCert, childLo, childHi, childCq, childWq, leafLo, leafCq,
    leafWq, Function.update, QR.toQ]

theorem childW_ge_hi (i : Fin 6) :
    ((childCert.hi i).toQ : ℝ) - ((childCert.cq i).toQ : ℝ) ≤ ((childCert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [childCert, childLo, childHi, childCq, childWq, leafHi, leafCq,
    leafWq, Function.update, QR.toQ]

noncomputable def childCtx : NLCtx childCert :=
  mkCtx childCert childCq_low childCq_high childW_ge_lo childW_ge_hi

theorem childPre : ∀ nd ∈ childCert.nodes, preT nd = true := by
  rw [show childCert.nodes = cert.nodes from rfl]
  exact parentPre

/-- **The child 5D face certificate passes** (the collapse terminal). -/
theorem childCheck : checkNLI6 preT childCert = true := by decide +kernel

theorem childFoldLen :
    (Fold (evalStep childCert) childCert.nodes []).map List.length = some 51 := by
  decide +kernel

#print axioms cert
#print axioms ctxC
#print axioms parentPre
#print axioms parentCheckFalse
#print axioms parentFoldLen
#print axioms collapseCheck
#print axioms childCtx
#print axioms childCheck
#print axioms childFoldLen

end IxpotpaPilot
end NLI6
end Kepler.Text.TaylorSecond
