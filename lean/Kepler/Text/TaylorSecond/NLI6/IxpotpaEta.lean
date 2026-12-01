/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaEta — lane `ixpotpa-eta-bridge-w1` (2026-12-02).

**The real `eta` disjuncts of `bank_IXPOTPA` (`ineq.hl:1265`, disjuncts 5 and 6)
proved on real `bb_arb` leaves and on a rational bank-cover slab, bridged to
`etaY`.**

Provenance (real data, no fabrication):

* eta DAG: 33 hash-consed nodes for `eta_y(y1,y2,y6)^2 - (67/50)^2` in the
  rational form `num * den^-1 - c` (`num = y1^2 y2^2 y6^2`,
  `den = -y1^4-y2^4-y6^4+2y1^2y6^2+2y1^2y2^2+2y2^2y6^2 = upsX(y1^2,y2^2,y6^2)`).
  This is the rational form of the interval pipeline stack program for the
  same disjunct (`pipeline/interval/out/cases/IXPOTPA.json` `disj[3]`, 143
  ops, `sqrt(N/D)*sqrt(N/D) - (67/50)^2`); on the box the two are the same
  function (the pipeline sqrt pair is `sqrt r * sqrt r = r`).
* boxes `leaf7` / `leaf14`: `docs/assets/p4wave1/run_tmB_IXPOTPA.log` leaves 7
  and 14 of the IXPOTPA `bb_arb` root box (y1..y6; `hminus` does not enter).
* box `slab`: the rational superset of the bank piece `y2,y6 >= 5/2`:
  `[2.4, 2.6508] x [2.5, 2.6] x [2, 2.6] x [3037000499/2^30, 5583457485/2^30]
   x [2, 2.6] x [2.5, 2.6]`; `2*hminus >= 2.4`, `2*hplus = 2.6508`,
  `2*hminus < 2.6`, `4*hminus < 5.2`, `sqrt 8 > 3037000499/2^30`.

The semantic bridge (`sRoot ... .f = etaY^2 - 1.34^2`) is proved below: the
DAG root function is identified with the closed form by a function-level fold
(`FoldS fStep`), and the kernel-checked Taylor positivity is carried to
`etaY (x 0) (x 1) (x 5) ^ 2 > 1.34 ^ 2`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`
beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaCollapseKit
import Kepler.Text.IneqClosureDefs

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaEta

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)
open Kepler.Text.TaylorSecond.NLI6.IxpotpaPilot

set_option autoImplicit false

/-! ## 1. The 33-node eta DAG (real data) -/

/-- The eta disjunct DAG: `eta_y(y1,y2,y6)^2 - (67/50)^2`. -/
def etaNodes : List (NNode 6) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 13, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 13, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 11, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 11, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 11, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 14, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 24, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 25, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 26, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 27, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨5, 28, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 10, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(4489 : Int), 2499⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 30, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

/-! ## 2. Boxes (rational supersets of the bank pieces) -/

/-- `leaf7` box (real leaf / bank slab). -/
def leaf7Lo : Fin 6 → QR := ![⟨(2576980377 : Int), 1073741823⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(7347229491 : Int), 2147483647⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(10522669877 : Int), 4294967295⟩]

def leaf7Hi : Fin 6 → QR := ![⟨(5423255205 : Int), 2147483647⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(2791728743 : Int), 1073741823⟩, ⟨(30662146457 : Int), 8589934591⟩, ⟨(10522669877 : Int), 4294967295⟩, ⟨(2791728743 : Int), 1073741823⟩]

def leaf7Cq : Fin 6 → QR := ![⟨(10577215959 : Int), 4294967295⟩, ⟨(40157944223 : Int), 17179869183⟩, ⟨(21689584849 : Int), 8589934591⟩, ⟨(60051064421 : Int), 17179869183⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(21689584849 : Int), 8589934591⟩]

def leaf7Wq : Fin 6 → QR := ![⟨(269294451 : Int), 4294967295⟩, ⟨(644245095 : Int), 17179869183⟩, ⟨(644245095 : Int), 8589934591⟩, ⟨(1273228493 : Int), 17179869183⟩, ⟨(644245095 : Int), 8589934591⟩, ⟨(644245095 : Int), 8589934591⟩]

/-- `leaf7` certificate: the same 33-node DAG, box data only. -/
def leaf7Cert : NLICert6 where
  lo := leaf7Lo
  hi := leaf7Hi
  cq := leaf7Cq
  wq := leaf7Wq
  nodes := etaNodes

theorem leaf7Cq_low (i : Fin 6) : ((leaf7Cert.lo i).toQ : ℝ) ≤ ((leaf7Cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf7Cert, leaf7Lo, leaf7Cq, QR.toQ]

theorem leaf7Cq_high (i : Fin 6) : ((leaf7Cert.cq i).toQ : ℝ) ≤ ((leaf7Cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf7Cert, leaf7Hi, leaf7Cq, QR.toQ]

theorem leaf7W_ge_lo (i : Fin 6) :
    ((leaf7Cert.cq i).toQ : ℝ) - ((leaf7Cert.lo i).toQ : ℝ) ≤ ((leaf7Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf7Cert, leaf7Lo, leaf7Cq, leaf7Wq, QR.toQ]

theorem leaf7W_ge_hi (i : Fin 6) :
    ((leaf7Cert.hi i).toQ : ℝ) - ((leaf7Cert.cq i).toQ : ℝ) ≤ ((leaf7Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf7Cert, leaf7Hi, leaf7Cq, leaf7Wq, QR.toQ]

noncomputable def leaf7Ctx : NLCtx leaf7Cert :=
  mkCtx leaf7Cert leaf7Cq_low leaf7Cq_high leaf7W_ge_lo leaf7W_ge_hi

theorem leaf7Pre : ∀ nd ∈ leaf7Cert.nodes, preT nd = true :=
  List.all_eq_true.mp (by decide +kernel : leaf7Cert.nodes.all preT = true)

/-- **The parent 6D Taylor certificate passes** (`decide +kernel`). -/
theorem leaf7Check : checkNLI6 preT leaf7Cert = true := by decide +kernel

theorem leaf7FoldLen :
    (Fold (evalStep leaf7Cert) leaf7Cert.nodes []).map List.length = some 33 := by
  decide +kernel

/-- `leaf14` box (real leaf / bank slab). -/
def leaf14Lo : Fin 6 → QR := ![⟨(41500980483 : Int), 17179869183⟩, ⟨(20401094659 : Int), 8589934591⟩, ⟨(86114094301 : Int), 34359738367⟩, ⟨(236384572205 : Int), 68719476735⟩, ⟨(4939212391 : Int), 2147483647⟩, ⟨(10522669877 : Int), 4294967295⟩]

def leaf14Hi : Fin 6 → QR := ![⟨(20885137467 : Int), 8589934591⟩, ⟨(82248623731 : Int), 34359738367⟩, ⟨(21689584849 : Int), 8589934591⟩, ⟨(118828900349 : Int), 34359738367⟩, ⟨(79671643351 : Int), 34359738367⟩, ⟨(84825604111 : Int), 34359738367⟩]

def leaf14Cq : Fin 6 → QR := ![⟨(83271255417 : Int), 34359738367⟩, ⟨(163853002367 : Int), 68719476735⟩, ⟨(172872433697 : Int), 68719476735⟩, ⟨(474042372903 : Int), 137438953471⟩, ⟨(158699041607 : Int), 68719476735⟩, ⟨(169006963127 : Int), 68719476735⟩]

def leaf14Wq : Fin 6 → QR := ![⟨(269294451 : Int), 34359738367⟩, ⟨(644245095 : Int), 68719476735⟩, ⟨(644245095 : Int), 68719476735⟩, ⟨(1273228493 : Int), 137438953471⟩, ⟨(644245095 : Int), 68719476735⟩, ⟨(644245095 : Int), 68719476735⟩]

/-- `leaf14` certificate: the same 33-node DAG, box data only. -/
def leaf14Cert : NLICert6 where
  lo := leaf14Lo
  hi := leaf14Hi
  cq := leaf14Cq
  wq := leaf14Wq
  nodes := etaNodes

theorem leaf14Cq_low (i : Fin 6) : ((leaf14Cert.lo i).toQ : ℝ) ≤ ((leaf14Cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf14Cert, leaf14Lo, leaf14Cq, QR.toQ]

theorem leaf14Cq_high (i : Fin 6) : ((leaf14Cert.cq i).toQ : ℝ) ≤ ((leaf14Cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf14Cert, leaf14Hi, leaf14Cq, QR.toQ]

theorem leaf14W_ge_lo (i : Fin 6) :
    ((leaf14Cert.cq i).toQ : ℝ) - ((leaf14Cert.lo i).toQ : ℝ) ≤ ((leaf14Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf14Cert, leaf14Lo, leaf14Cq, leaf14Wq, QR.toQ]

theorem leaf14W_ge_hi (i : Fin 6) :
    ((leaf14Cert.hi i).toQ : ℝ) - ((leaf14Cert.cq i).toQ : ℝ) ≤ ((leaf14Cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leaf14Cert, leaf14Hi, leaf14Cq, leaf14Wq, QR.toQ]

noncomputable def leaf14Ctx : NLCtx leaf14Cert :=
  mkCtx leaf14Cert leaf14Cq_low leaf14Cq_high leaf14W_ge_lo leaf14W_ge_hi

theorem leaf14Pre : ∀ nd ∈ leaf14Cert.nodes, preT nd = true :=
  List.all_eq_true.mp (by decide +kernel : leaf14Cert.nodes.all preT = true)

/-- **The parent 6D Taylor certificate passes** (`decide +kernel`). -/
theorem leaf14Check : checkNLI6 preT leaf14Cert = true := by decide +kernel

theorem leaf14FoldLen :
    (Fold (evalStep leaf14Cert) leaf14Cert.nodes []).map List.length = some 33 := by
  decide +kernel

/-- `slab` box (real leaf / bank slab). -/
def slabLo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(12 : Int), 4⟩, ⟨(2 : Int), 0⟩, ⟨(3037000499 : Int), 1073741823⟩, ⟨(2 : Int), 0⟩, ⟨(12 : Int), 4⟩]

def slabHi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩, ⟨(26 : Int), 4⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]

def slabCq : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(30397 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩, ⟨(43102289919 : Int), 10737418239⟩, ⟨(27897 : Int), 12499⟩, ⟨(30397 : Int), 12499⟩]

def slabWq : Fin 6 → QR := ![⟨(1873 : Int), 19999⟩, ⟨(397 : Int), 12499⟩, ⟨(2897 : Int), 12499⟩, ⟨(12732284929 : Int), 10737418239⟩, ⟨(2897 : Int), 12499⟩, ⟨(397 : Int), 12499⟩]

/-- `slab` certificate: the same 33-node DAG, box data only. -/
def slabCert : NLICert6 where
  lo := slabLo
  hi := slabHi
  cq := slabCq
  wq := slabWq
  nodes := etaNodes

theorem slabCq_low (i : Fin 6) : ((slabCert.lo i).toQ : ℝ) ≤ ((slabCert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [slabCert, slabLo, slabCq, QR.toQ]

theorem slabCq_high (i : Fin 6) : ((slabCert.cq i).toQ : ℝ) ≤ ((slabCert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [slabCert, slabHi, slabCq, QR.toQ]

theorem slabW_ge_lo (i : Fin 6) :
    ((slabCert.cq i).toQ : ℝ) - ((slabCert.lo i).toQ : ℝ) ≤ ((slabCert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [slabCert, slabLo, slabCq, slabWq, QR.toQ]

theorem slabW_ge_hi (i : Fin 6) :
    ((slabCert.hi i).toQ : ℝ) - ((slabCert.cq i).toQ : ℝ) ≤ ((slabCert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [slabCert, slabHi, slabCq, slabWq, QR.toQ]

noncomputable def slabCtx : NLCtx slabCert :=
  mkCtx slabCert slabCq_low slabCq_high slabW_ge_lo slabW_ge_hi

theorem slabPre : ∀ nd ∈ slabCert.nodes, preT nd = true :=
  List.all_eq_true.mp (by decide +kernel : slabCert.nodes.all preT = true)

/-- **The parent 6D Taylor certificate passes** (`decide +kernel`). -/
theorem slabCheck : checkNLI6 preT slabCert = true := by decide +kernel

theorem slabFoldLen :
    (Fold (evalStep slabCert) slabCert.nodes []).map List.length = some 33 := by
  decide +kernel

/-! ## 3. The function-level fold (node shapes → explicit lambdas) -/

/-- `fStep` value of node 0 (op 1). -/
noncomputable def e0 : (Fin 6 → ℝ) → ℝ := fun x => x 0

/-- `fStep` value of node 1 (op 1). -/
noncomputable def e1 : (Fin 6 → ℝ) → ℝ := fun x => x 1

/-- `fStep` value of node 2 (op 1). -/
noncomputable def e2 : (Fin 6 → ℝ) → ℝ := fun x => x 2

/-- `fStep` value of node 3 (op 1). -/
noncomputable def e3 : (Fin 6 → ℝ) → ℝ := fun x => x 3

/-- `fStep` value of node 4 (op 1). -/
noncomputable def e4 : (Fin 6 → ℝ) → ℝ := fun x => x 4

/-- `fStep` value of node 5 (op 1). -/
noncomputable def e5 : (Fin 6 → ℝ) → ℝ := fun x => x 5

noncomputable def e6 : (Fin 6 → ℝ) → ℝ := fun x => (e0 x) * (e0 x)

noncomputable def e7 : (Fin 6 → ℝ) → ℝ := fun x => (e1 x) * (e1 x)

noncomputable def e8 : (Fin 6 → ℝ) → ℝ := fun x => (e5 x) * (e5 x)

noncomputable def e9 : (Fin 6 → ℝ) → ℝ := fun x => (e6 x) * (e7 x)

noncomputable def e10 : (Fin 6 → ℝ) → ℝ := fun x => (e9 x) * (e8 x)

/-- `fStep` value of node 11 (op 0). -/
noncomputable def e11 : (Fin 6 → ℝ) → ℝ :=
  let q : ℚ := (((2 : Int) : ℚ) / (((0 + 1 : Nat)) : ℚ))
  fun _ => (q : ℝ)

noncomputable def e12 : (Fin 6 → ℝ) → ℝ := fun x => (e6 x) * (e6 x)

/-- `fStep` value of node 13 (op 0). -/
noncomputable def e13 : (Fin 6 → ℝ) → ℝ :=
  let q : ℚ := (((0 : Int) : ℚ) / (((0 + 1 : Nat)) : ℚ))
  fun _ => (q : ℝ)

noncomputable def e14 : (Fin 6 → ℝ) → ℝ := fun x => (e13 x) - (e12 x)

noncomputable def e15 : (Fin 6 → ℝ) → ℝ := fun x => (e7 x) * (e7 x)

noncomputable def e16 : (Fin 6 → ℝ) → ℝ := fun x => (e13 x) - (e15 x)

noncomputable def e17 : (Fin 6 → ℝ) → ℝ := fun x => (e8 x) * (e8 x)

noncomputable def e18 : (Fin 6 → ℝ) → ℝ := fun x => (e13 x) - (e17 x)

noncomputable def e19 : (Fin 6 → ℝ) → ℝ := fun x => (e6 x) * (e8 x)

noncomputable def e20 : (Fin 6 → ℝ) → ℝ := fun x => (e11 x) * (e19 x)

noncomputable def e21 : (Fin 6 → ℝ) → ℝ := fun x => (e11 x) * (e9 x)

noncomputable def e22 : (Fin 6 → ℝ) → ℝ := fun x => (e7 x) * (e8 x)

noncomputable def e23 : (Fin 6 → ℝ) → ℝ := fun x => (e11 x) * (e22 x)

noncomputable def e24 : (Fin 6 → ℝ) → ℝ := fun x => (e14 x) + (e16 x)

noncomputable def e25 : (Fin 6 → ℝ) → ℝ := fun x => (e24 x) + (e18 x)

noncomputable def e26 : (Fin 6 → ℝ) → ℝ := fun x => (e25 x) + (e20 x)

noncomputable def e27 : (Fin 6 → ℝ) → ℝ := fun x => (e26 x) + (e21 x)

noncomputable def e28 : (Fin 6 → ℝ) → ℝ := fun x => (e27 x) + (e23 x)

noncomputable def e29 : (Fin 6 → ℝ) → ℝ := fun x => (e28 x)⁻¹

noncomputable def e30 : (Fin 6 → ℝ) → ℝ := fun x => (e10 x) * (e29 x)

/-- `fStep` value of node 31 (op 0). -/
noncomputable def e31 : (Fin 6 → ℝ) → ℝ :=
  let q : ℚ := (((4489 : Int) : ℚ) / (((2499 + 1 : Nat)) : ℚ))
  fun _ => (q : ℝ)

noncomputable def e32 : (Fin 6 → ℝ) → ℝ := fun x => (e30 x) - (e31 x)

/-- The `fStep` fold over the 33 shapes is the explicit lambda list. -/
theorem foldShapes :
    FoldS fStep (etaNodes.map nodeShape) [] = some [e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] := by
  rfl

/-- **The DAG root function is the closed form**: `num * den^-1 - c`. -/
noncomputable def numF (x : Fin 6 → ℝ) : ℝ := e10 x

/-- The Gram minor `upsX (x0^2) (x1^2) (x5^2)` (DAG denominator node). -/
noncomputable def denF (x : Fin 6 → ℝ) : ℝ := e28 x

theorem e32_eq (x : Fin 6 → ℝ) :
    e32 x = numF x * (denF x)⁻¹ - e31 x := by
  unfold e32 e30 e29 numF denF
  rfl

theorem denF_eq_upsX (x : Fin 6 → ℝ) :
    denF x = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
  unfold denF e28 e27 e26 e25 e24 e23 e22 e21 e20 e19 e18 e17 e16 e15 e14 e13 e12
    e11 e9 e8 e7 e6 e5 e1 e0 upsX
  norm_num
  ring

/-! ## 4. `sRoot` function bridge -/

/-- The semantic root function of any certificate with the eta node list is `e32`. -/
theorem sRoot_f_eq (cert : NLICert 6) (ctx : NLCtx cert)
    (hnodes : cert.nodes = etaNodes)
    (hpre : ∀ nd ∈ cert.nodes, preT nd = true)
    {root : Jet 6} {rest : List (Jet 6)}
    (hfold : Fold (evalStep cert) cert.nodes [] = some (root :: rest)) :
    (sRoot cert ctx (stdStep cert ctx)).f = e32 := by
  obtain ⟨outP, houtP, hmapP⟩ :=
    fold_sound (evalStep cert) (stdStep cert ctx) preT (hstepT cert ctx)
      cert.nodes [] [] hpre rfl (root :: rest) hfold
  obtain ⟨outF, houtF, hmapF⟩ := fold_map_f cert ctx cert.nodes [] [] rfl hpre outP houtP
  have hS : FoldS fStep (cert.nodes.map nodeShape) [] = some [e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] := by
    rw [hnodes]; exact foldShapes
  rw [hS] at houtF
  have houtF' : outF = [e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] := (Option.some.inj houtF).symm
  cases outP with
  | nil => simp at hmapP
  | cons r rs =>
    have hrf : (sRoot cert ctx (stdStep cert ctx)).f = r.f := by
      simp only [sRoot, houtP]
    rw [hrf]
    have hm : (r :: rs).map (fun S => S.f) = [e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] := by
      rw [hmapF, houtF']
    have hm' : r.f = e32 ∧ List.map (fun S => S.f) rs = [e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] := by
      simpa using hm
    exact hm'.1

/-! ## 5. End-to-end: `etaY (x 0) (x 1) (x 5) ^ 2 > 1.34 ^ 2` -/

/-- Positivity transfer: the certificate slack is `etaY^2 - 1.34^2`. -/
theorem eta_sq_gt_of_slack (x : Fin 6 → ℝ)
    (hpos : 0 < e32 x) :
    Kepler.Text.etaY (x 0) (x 1) (x 5) ^ 2 > (1.34 : ℝ) ^ 2 := by
  have hc : e31 x = (1.34 : ℝ) ^ 2 := by
    unfold e31
    norm_num
  have hnd : 0 ≤ numF x / denF x := by
    by_contra h
    push_neg at h
    have hmul : numF x * (denF x)⁻¹ < 0 := by rwa [div_eq_mul_inv] at h
    have hlt : e32 x < 0 := by rw [e32_eq]; linarith
    linarith
  have heta : Kepler.Text.etaY (x 0) (x 1) (x 5) ^ 2 = numF x / denF x := by
    have hnum : (x 0 * x 0) * (x 1 * x 1) * (x 5 * x 5) = numF x := rfl
    have hden : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) = denF x :=
      (denF_eq_upsX x).symm
    unfold Kepler.Text.etaY Kepler.Text.etaX
    rw [hnum, hden]
    exact Real.sq_sqrt hnd
  have hpos2 : 0 < numF x * (denF x)⁻¹ - (1.34 : ℝ) ^ 2 := by
    rw [e32_eq, hc] at hpos
    exact hpos
  rw [heta, div_eq_mul_inv]
  linarith

/-- **leaf7**: the eta disjunct holds on the whole box. -/
theorem leaf7_eta_sq :
    ∀ x ∈ certBox leaf7Cert, Kepler.Text.etaY (x 0) (x 1) (x 5) ^ 2 > (1.34 : ℝ) ^ 2 := by
  intro x hx
  have hpos := leaf_pos_T leaf7Cert leaf7Ctx leaf7Check x hx
  obtain ⟨root, rest, hfold⟩ := fold_exists_of_length leaf7Cert leaf7FoldLen
  have hf := sRoot_f_eq leaf7Cert leaf7Ctx rfl leaf7Pre hfold
  rw [hf] at hpos
  exact eta_sq_gt_of_slack x hpos

/-- **leaf14**: the eta disjunct holds on the whole box. -/
theorem leaf14_eta_sq :
    ∀ x ∈ certBox leaf14Cert, Kepler.Text.etaY (x 0) (x 1) (x 5) ^ 2 > (1.34 : ℝ) ^ 2 := by
  intro x hx
  have hpos := leaf_pos_T leaf14Cert leaf14Ctx leaf14Check x hx
  obtain ⟨root, rest, hfold⟩ := fold_exists_of_length leaf14Cert leaf14FoldLen
  have hf := sRoot_f_eq leaf14Cert leaf14Ctx rfl leaf14Pre hfold
  rw [hf] at hpos
  exact eta_sq_gt_of_slack x hpos

/-- **slab**: the eta disjunct holds on the whole box. -/
theorem slab_eta_sq :
    ∀ x ∈ certBox slabCert, Kepler.Text.etaY (x 0) (x 1) (x 5) ^ 2 > (1.34 : ℝ) ^ 2 := by
  intro x hx
  have hpos := leaf_pos_T slabCert slabCtx slabCheck x hx
  obtain ⟨root, rest, hfold⟩ := fold_exists_of_length slabCert slabFoldLen
  have hf := sRoot_f_eq slabCert slabCtx rfl slabPre hfold
  rw [hf] at hpos
  exact eta_sq_gt_of_slack x hpos

/-! ## 6. Bank interface: the eta disjuncts on the `y2,y6 >= 12/5` pieces -/

/-- `etaY` is symmetric in its last two arguments (`upsX` is). -/
theorem etaY_swap (a b c : ℝ) : Kepler.Text.etaY a b c = Kepler.Text.etaY a c b := by
  unfold Kepler.Text.etaY Kepler.Text.etaX upsX
  congr 1
  ring

/-- **Bank piece, disjunct 5 of `bank_IXPOTPA`**: `eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2` on the
bank box whenever `y2, y6 >= 12/5` (with the landed `hminus`/`hplus` bounds
`nb17_two_hminus_bounds` / `w1_two_hplus` as hypotheses: `PackingAuto21.Part01/02`
has no oleans in the lane pool, so they are not imported here). -/
theorem bank_eta_piece
    (hmlo : (2.4635 : ℝ) ≤ 2 * hminus) (hmhi : 2 * hminus ≤ 2.46352)
    (hpl : 2 * hplus = (2.6508 : ℝ))
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2 * hminus)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2 * hminus)
    (h4 : Real.sqrt 8 ≤ y4) (h4' : y4 ≤ 4 * hminus)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus)
    (hy2 : (12 / 5 : ℝ) ≤ y2) (hy6 : (12 / 5 : ℝ) ≤ y6) :
    Kepler.Text.etaY y1 y2 y6 ^ 2 > (1.34 : ℝ) ^ 2 := by
  have hy4lo : ((3037000499 : ℝ) / 1073741824) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hm4 : 4 * hminus ≤ (26 / 5 : ℝ) := by linarith
  have hx : (![y1, y2, y3, y4, y5, y6] : Fin 6 → ℝ) ∈ certBox slabCert := by
    intro i
    fin_cases i <;>
      constructor <;> norm_num [slabCert, slabLo, slabHi, QR.toQ] <;> linarith
  have h := slab_eta_sq ![y1, y2, y3, y4, y5, y6] hx
  simpa using h

/-- **Bank piece, disjunct 6**: the `(y1,y3,y5)` eta branch on the same piece. -/
theorem bank_eta_piece_swap
    (hmlo : (2.4635 : ℝ) ≤ 2 * hminus) (hmhi : 2 * hminus ≤ 2.46352)
    (hpl : 2 * hplus = (2.6508 : ℝ))
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2 * hminus)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2 * hminus)
    (h4 : Real.sqrt 8 ≤ y4) (h4' : y4 ≤ 4 * hminus)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus)
    (hy3 : (12 / 5 : ℝ) ≤ y3) (hy5 : (12 / 5 : ℝ) ≤ y5) :
    Kepler.Text.etaY y1 y3 y5 ^ 2 > (1.34 : ℝ) ^ 2 := by
  exact bank_eta_piece hmlo hmhi hpl y1 y3 y5 y4 y2 y5
    h1 h1' h3 h3' h5 h5' h4 h4' h2 h2' h5 h5' hy3 hy5

/-! ## 7. Printed axiom surface -/

#print axioms leaf7Cq_low
#print axioms leaf7Cq_high
#print axioms leaf7W_ge_lo
#print axioms leaf7W_ge_hi
#print axioms leaf7Ctx
#print axioms leaf7Pre
#print axioms leaf7Check
#print axioms leaf7FoldLen
#print axioms leaf7_eta_sq
#print axioms leaf14Cq_low
#print axioms leaf14Cq_high
#print axioms leaf14W_ge_lo
#print axioms leaf14W_ge_hi
#print axioms leaf14Ctx
#print axioms leaf14Pre
#print axioms leaf14Check
#print axioms leaf14FoldLen
#print axioms leaf14_eta_sq
#print axioms slabCq_low
#print axioms slabCq_high
#print axioms slabW_ge_lo
#print axioms slabW_ge_hi
#print axioms slabCtx
#print axioms slabPre
#print axioms slabCheck
#print axioms slabFoldLen
#print axioms slab_eta_sq
#print axioms etaY_swap
#print axioms bank_eta_piece
#print axioms bank_eta_piece_swap
#print axioms foldShapes
#print axioms e32_eq
#print axioms denF_eq_upsX
#print axioms sRoot_f_eq
#print axioms eta_sq_gt_of_slack

end IxpotpaEta
end NLI6
end Kepler.Text.TaylorSecond
