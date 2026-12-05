/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_220 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03);
compact re-emission by lane `qitnpea-fleet-compact-w1` (2026-12-05).

rad2 cover leaves (bank form) over the shared 92-node DAG: each leaf's packed
terminal `pCheckTerm W Cert 0 = true` (one kernel decision) and its `yOfX rad2X > 2`
bank theorem on the leaf box.  Leaf data and statements are unchanged; the
per-leaf `W/W_le/W_nonneg/Shape/Hlo..Hwhi/Term/TermPos` plumbing lives in the
shared prelude (`rad2Shape` / `mkCtxOf` / `rad2LeafBank`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.QitnpeaRad2Fleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000


/-! ## L3520 -/
def L3520Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3520Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3520Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3520Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3520Cert : NLICert6 := mkRad2Cert L3520Lo L3520Hi L3520Cq L3520Wq

noncomputable def L3520Ctx : NLCtx L3520Cert := mkCtxOf L3520Cert (by decide +kernel)

theorem L3520Bank {x : Fin 6 → ℝ} (hx : x ∈ L3520Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3520Lo L3520Hi L3520Cq L3520Wq L3520Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3521 -/
def L3521Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3521Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3521Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3521Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3521Cert : NLICert6 := mkRad2Cert L3521Lo L3521Hi L3521Cq L3521Wq

noncomputable def L3521Ctx : NLCtx L3521Cert := mkCtxOf L3521Cert (by decide +kernel)

theorem L3521Bank {x : Fin 6 → ℝ} (hx : x ∈ L3521Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3521Lo L3521Hi L3521Cq L3521Wq L3521Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3522 -/
def L3522Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3522Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3522Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3522Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3522Cert : NLICert6 := mkRad2Cert L3522Lo L3522Hi L3522Cq L3522Wq

noncomputable def L3522Ctx : NLCtx L3522Cert := mkCtxOf L3522Cert (by decide +kernel)

theorem L3522Bank {x : Fin 6 → ℝ} (hx : x ∈ L3522Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3522Lo L3522Hi L3522Cq L3522Wq L3522Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3523 -/
def L3523Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3523Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3523Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3523Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3523Cert : NLICert6 := mkRad2Cert L3523Lo L3523Hi L3523Cq L3523Wq

noncomputable def L3523Ctx : NLCtx L3523Cert := mkCtxOf L3523Cert (by decide +kernel)

theorem L3523Bank {x : Fin 6 → ℝ} (hx : x ∈ L3523Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3523Lo L3523Hi L3523Cq L3523Wq L3523Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3524 -/
def L3524Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3524Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3524Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3524Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3524Cert : NLICert6 := mkRad2Cert L3524Lo L3524Hi L3524Cq L3524Wq

noncomputable def L3524Ctx : NLCtx L3524Cert := mkCtxOf L3524Cert (by decide +kernel)

theorem L3524Bank {x : Fin 6 → ℝ} (hx : x ∈ L3524Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3524Lo L3524Hi L3524Cq L3524Wq L3524Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3525 -/
def L3525Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3525Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3525Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3525Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3525Cert : NLICert6 := mkRad2Cert L3525Lo L3525Hi L3525Cq L3525Wq

noncomputable def L3525Ctx : NLCtx L3525Cert := mkCtxOf L3525Cert (by decide +kernel)

theorem L3525Bank {x : Fin 6 → ℝ} (hx : x ∈ L3525Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3525Lo L3525Hi L3525Cq L3525Wq L3525Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3526 -/
def L3526Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3526Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3526Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3526Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3526Cert : NLICert6 := mkRad2Cert L3526Lo L3526Hi L3526Cq L3526Wq

noncomputable def L3526Ctx : NLCtx L3526Cert := mkCtxOf L3526Cert (by decide +kernel)

theorem L3526Bank {x : Fin 6 → ℝ} (hx : x ∈ L3526Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3526Lo L3526Hi L3526Cq L3526Wq L3526Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3527 -/
def L3527Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3527Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3527Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3527Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3527Cert : NLICert6 := mkRad2Cert L3527Lo L3527Hi L3527Cq L3527Wq

noncomputable def L3527Ctx : NLCtx L3527Cert := mkCtxOf L3527Cert (by decide +kernel)

theorem L3527Bank {x : Fin 6 → ℝ} (hx : x ∈ L3527Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3527Lo L3527Hi L3527Cq L3527Wq L3527Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3528 -/
def L3528Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3528Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3528Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3528Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3528Cert : NLICert6 := mkRad2Cert L3528Lo L3528Hi L3528Cq L3528Wq

noncomputable def L3528Ctx : NLCtx L3528Cert := mkCtxOf L3528Cert (by decide +kernel)

theorem L3528Bank {x : Fin 6 → ℝ} (hx : x ∈ L3528Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3528Lo L3528Hi L3528Cq L3528Wq L3528Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3529 -/
def L3529Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3529Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3529Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3529Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3529Cert : NLICert6 := mkRad2Cert L3529Lo L3529Hi L3529Cq L3529Wq

noncomputable def L3529Ctx : NLCtx L3529Cert := mkCtxOf L3529Cert (by decide +kernel)

theorem L3529Bank {x : Fin 6 → ℝ} (hx : x ∈ L3529Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3529Lo L3529Hi L3529Cq L3529Wq L3529Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3530 -/
def L3530Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3530Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3530Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3530Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3530Cert : NLICert6 := mkRad2Cert L3530Lo L3530Hi L3530Cq L3530Wq

noncomputable def L3530Ctx : NLCtx L3530Cert := mkCtxOf L3530Cert (by decide +kernel)

theorem L3530Bank {x : Fin 6 → ℝ} (hx : x ∈ L3530Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3530Lo L3530Hi L3530Cq L3530Wq L3530Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3531 -/
def L3531Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3531Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3531Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3531Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3531Cert : NLICert6 := mkRad2Cert L3531Lo L3531Hi L3531Cq L3531Wq

noncomputable def L3531Ctx : NLCtx L3531Cert := mkCtxOf L3531Cert (by decide +kernel)

theorem L3531Bank {x : Fin 6 → ℝ} (hx : x ∈ L3531Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3531Lo L3531Hi L3531Cq L3531Wq L3531Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3532 -/
def L3532Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3532Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3532Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3532Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3532Cert : NLICert6 := mkRad2Cert L3532Lo L3532Hi L3532Cq L3532Wq

noncomputable def L3532Ctx : NLCtx L3532Cert := mkCtxOf L3532Cert (by decide +kernel)

theorem L3532Bank {x : Fin 6 → ℝ} (hx : x ∈ L3532Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3532Lo L3532Hi L3532Cq L3532Wq L3532Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3533 -/
def L3533Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3533Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3533Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3533Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3533Cert : NLICert6 := mkRad2Cert L3533Lo L3533Hi L3533Cq L3533Wq

noncomputable def L3533Ctx : NLCtx L3533Cert := mkCtxOf L3533Cert (by decide +kernel)

theorem L3533Bank {x : Fin 6 → ℝ} (hx : x ∈ L3533Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3533Lo L3533Hi L3533Cq L3533Wq L3533Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3534 -/
def L3534Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3534Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3534Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3534Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3534Cert : NLICert6 := mkRad2Cert L3534Lo L3534Hi L3534Cq L3534Wq

noncomputable def L3534Ctx : NLCtx L3534Cert := mkCtxOf L3534Cert (by decide +kernel)

theorem L3534Bank {x : Fin 6 → ℝ} (hx : x ∈ L3534Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3534Lo L3534Hi L3534Cq L3534Wq L3534Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3535 -/
def L3535Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3535Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3535Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3535Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3535Cert : NLICert6 := mkRad2Cert L3535Lo L3535Hi L3535Cq L3535Wq

noncomputable def L3535Ctx : NLCtx L3535Cert := mkCtxOf L3535Cert (by decide +kernel)

theorem L3535Bank {x : Fin 6 → ℝ} (hx : x ∈ L3535Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3535Lo L3535Hi L3535Cq L3535Wq L3535Ctx (by decide +kernel) (by decide +kernel) x hx

end Kepler.Text.QitnpeaRad2Fleet
