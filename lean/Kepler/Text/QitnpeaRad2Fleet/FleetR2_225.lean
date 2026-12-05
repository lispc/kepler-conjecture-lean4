/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_225 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03);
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


/-! ## L3600 -/
def L3600Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3600Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3600Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3600Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3600Cert : NLICert6 := mkRad2Cert L3600Lo L3600Hi L3600Cq L3600Wq

noncomputable def L3600Ctx : NLCtx L3600Cert := mkCtxOf L3600Cert (by decide +kernel)

theorem L3600Bank {x : Fin 6 → ℝ} (hx : x ∈ L3600Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3600Lo L3600Hi L3600Cq L3600Wq L3600Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3601 -/
def L3601Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3601Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3601Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3601Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3601Cert : NLICert6 := mkRad2Cert L3601Lo L3601Hi L3601Cq L3601Wq

noncomputable def L3601Ctx : NLCtx L3601Cert := mkCtxOf L3601Cert (by decide +kernel)

theorem L3601Bank {x : Fin 6 → ℝ} (hx : x ∈ L3601Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3601Lo L3601Hi L3601Cq L3601Wq L3601Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3602 -/
def L3602Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3602Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3602Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3602Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3602Cert : NLICert6 := mkRad2Cert L3602Lo L3602Hi L3602Cq L3602Wq

noncomputable def L3602Ctx : NLCtx L3602Cert := mkCtxOf L3602Cert (by decide +kernel)

theorem L3602Bank {x : Fin 6 → ℝ} (hx : x ∈ L3602Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3602Lo L3602Hi L3602Cq L3602Wq L3602Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3603 -/
def L3603Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3603Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3603Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3603Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3603Cert : NLICert6 := mkRad2Cert L3603Lo L3603Hi L3603Cq L3603Wq

noncomputable def L3603Ctx : NLCtx L3603Cert := mkCtxOf L3603Cert (by decide +kernel)

theorem L3603Bank {x : Fin 6 → ℝ} (hx : x ∈ L3603Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3603Lo L3603Hi L3603Cq L3603Wq L3603Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3604 -/
def L3604Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3604Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3604Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3604Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3604Cert : NLICert6 := mkRad2Cert L3604Lo L3604Hi L3604Cq L3604Wq

noncomputable def L3604Ctx : NLCtx L3604Cert := mkCtxOf L3604Cert (by decide +kernel)

theorem L3604Bank {x : Fin 6 → ℝ} (hx : x ∈ L3604Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3604Lo L3604Hi L3604Cq L3604Wq L3604Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3605 -/
def L3605Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3605Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3605Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3605Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3605Cert : NLICert6 := mkRad2Cert L3605Lo L3605Hi L3605Cq L3605Wq

noncomputable def L3605Ctx : NLCtx L3605Cert := mkCtxOf L3605Cert (by decide +kernel)

theorem L3605Bank {x : Fin 6 → ℝ} (hx : x ∈ L3605Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3605Lo L3605Hi L3605Cq L3605Wq L3605Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3606 -/
def L3606Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3606Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3606Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3606Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3606Cert : NLICert6 := mkRad2Cert L3606Lo L3606Hi L3606Cq L3606Wq

noncomputable def L3606Ctx : NLCtx L3606Cert := mkCtxOf L3606Cert (by decide +kernel)

theorem L3606Bank {x : Fin 6 → ℝ} (hx : x ∈ L3606Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3606Lo L3606Hi L3606Cq L3606Wq L3606Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3607 -/
def L3607Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3607Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3607Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3607Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3607Cert : NLICert6 := mkRad2Cert L3607Lo L3607Hi L3607Cq L3607Wq

noncomputable def L3607Ctx : NLCtx L3607Cert := mkCtxOf L3607Cert (by decide +kernel)

theorem L3607Bank {x : Fin 6 → ℝ} (hx : x ∈ L3607Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3607Lo L3607Hi L3607Cq L3607Wq L3607Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3608 -/
def L3608Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3608Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3608Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3608Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3608Cert : NLICert6 := mkRad2Cert L3608Lo L3608Hi L3608Cq L3608Wq

noncomputable def L3608Ctx : NLCtx L3608Cert := mkCtxOf L3608Cert (by decide +kernel)

theorem L3608Bank {x : Fin 6 → ℝ} (hx : x ∈ L3608Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3608Lo L3608Hi L3608Cq L3608Wq L3608Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3609 -/
def L3609Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3609Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3609Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3609Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3609Cert : NLICert6 := mkRad2Cert L3609Lo L3609Hi L3609Cq L3609Wq

noncomputable def L3609Ctx : NLCtx L3609Cert := mkCtxOf L3609Cert (by decide +kernel)

theorem L3609Bank {x : Fin 6 → ℝ} (hx : x ∈ L3609Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3609Lo L3609Hi L3609Cq L3609Wq L3609Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3610 -/
def L3610Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3610Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3610Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3610Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3610Cert : NLICert6 := mkRad2Cert L3610Lo L3610Hi L3610Cq L3610Wq

noncomputable def L3610Ctx : NLCtx L3610Cert := mkCtxOf L3610Cert (by decide +kernel)

theorem L3610Bank {x : Fin 6 → ℝ} (hx : x ∈ L3610Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3610Lo L3610Hi L3610Cq L3610Wq L3610Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3611 -/
def L3611Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3611Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3611Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3611Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3611Cert : NLICert6 := mkRad2Cert L3611Lo L3611Hi L3611Cq L3611Wq

noncomputable def L3611Ctx : NLCtx L3611Cert := mkCtxOf L3611Cert (by decide +kernel)

theorem L3611Bank {x : Fin 6 → ℝ} (hx : x ∈ L3611Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3611Lo L3611Hi L3611Cq L3611Wq L3611Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3612 -/
def L3612Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3612Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3612Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3612Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3612Cert : NLICert6 := mkRad2Cert L3612Lo L3612Hi L3612Cq L3612Wq

noncomputable def L3612Ctx : NLCtx L3612Cert := mkCtxOf L3612Cert (by decide +kernel)

theorem L3612Bank {x : Fin 6 → ℝ} (hx : x ∈ L3612Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3612Lo L3612Hi L3612Cq L3612Wq L3612Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3613 -/
def L3613Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3613Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3613Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3613Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3613Cert : NLICert6 := mkRad2Cert L3613Lo L3613Hi L3613Cq L3613Wq

noncomputable def L3613Ctx : NLCtx L3613Cert := mkCtxOf L3613Cert (by decide +kernel)

theorem L3613Bank {x : Fin 6 → ℝ} (hx : x ∈ L3613Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3613Lo L3613Hi L3613Cq L3613Wq L3613Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3614 -/
def L3614Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3614Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3614Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3614Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3614Cert : NLICert6 := mkRad2Cert L3614Lo L3614Hi L3614Cq L3614Wq

noncomputable def L3614Ctx : NLCtx L3614Cert := mkCtxOf L3614Cert (by decide +kernel)

theorem L3614Bank {x : Fin 6 → ℝ} (hx : x ∈ L3614Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3614Lo L3614Hi L3614Cq L3614Wq L3614Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3615 -/
def L3615Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3615Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3615Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3615Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3615Cert : NLICert6 := mkRad2Cert L3615Lo L3615Hi L3615Cq L3615Wq

noncomputable def L3615Ctx : NLCtx L3615Cert := mkCtxOf L3615Cert (by decide +kernel)

theorem L3615Bank {x : Fin 6 → ℝ} (hx : x ∈ L3615Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3615Lo L3615Hi L3615Cq L3615Wq L3615Ctx (by decide +kernel) (by decide +kernel) x hx

end Kepler.Text.QitnpeaRad2Fleet
