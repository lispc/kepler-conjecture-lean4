/-
Kepler.Text.TaylorCert.QitnpeaRad2Ctrl — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

**Phase-1 controls** for the rad2 packed terminal, on the fleet leaf `L0000`:

* `C0000TermNegBox` — an inverted box (lower corner raised above the upper one)
  is rejected (`pCheckTerm … = false`);
* `C0000TermNegMargin` — a false margin (`m = 1`, far above the leaf slack)
  is rejected;
* `C0000TermDBoxOK` — the leaf's box is well formed (`dBoxOK = true`);
* `C0000TermMargin0` — the `m = 0` margin is accepted (restated);
* the (2*hminus, sqrt 8) statement-box edges are inside the cover root
  (`two_hminus_bounds` + `sqrt8_le_cover`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Common
import Kepler.Text.TaylorCert.QitnpeaTermCover

namespace Kepler.Text.QitnpeaRad2Ctrl

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaAlign
open Kepler.Text.QitnpeaRad2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def C0000Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def C0000Hi : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def C0000Cq : Fin 6 → QR := ![⟨(396033 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def C0000Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def C0000Cert : NLICert6 := mkRad2Cert C0000Lo C0000Hi C0000Cq C0000Wq
def L0000W : Fin 6 → PInt := rad2W C0000Cert

/-- **Positive restatement**: margin `0` accepted. -/
theorem C0000TermMargin0 : pCheckTerm L0000W C0000Cert 0 = true := by
  decide +kernel

/-- **Negative control (inverted box)**: raising the lower corner of coordinate
0 above the upper corner is rejected by the terminal. -/
theorem C0000TermNegBox :
    pCheckTerm L0000W
      { C0000Cert with lo := fun i => if i = 0 then ⟨(53 : Int), 19⟩ else C0000Lo i }
      0 = false := by
  decide +kernel

/-- **Negative control (false margin)**: `m = 1` is far above the leaf slack
(exact slack at this leaf is `> 0` but `< 1`), so the terminal is false. -/
theorem C0000TermNegMargin : pCheckTerm L0000W C0000Cert 1 = false := by
  decide +kernel

/-- **Boundary control**: the leaf box is well formed for the terminal. -/
theorem C0000TermDBoxOK : dBoxOK C0000Cert = true := by
  decide +kernel

/-- **Boundary control (statement-box edges inside the cover root)**: the
irrational statement-box edges are covered by the rational root box. -/
theorem C0000StmtEdges :
    (2 * hminus ≤ (2.46352 : ℝ)) ∧ Real.sqrt 8 ≤ (2.8284272 : ℝ) :=
  ⟨two_hminus_bounds.2, sqrt8_le_cover⟩

end Kepler.Text.QitnpeaRad2Ctrl
