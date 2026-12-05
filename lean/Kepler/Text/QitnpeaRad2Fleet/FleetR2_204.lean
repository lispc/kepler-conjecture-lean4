/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_204 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03);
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


/-! ## L3264 -/
def L3264Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3264Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3264Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3264Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3264Cert : NLICert6 := mkRad2Cert L3264Lo L3264Hi L3264Cq L3264Wq

noncomputable def L3264Ctx : NLCtx L3264Cert := mkCtxOf L3264Cert (by decide +kernel)

theorem L3264Bank {x : Fin 6 → ℝ} (hx : x ∈ L3264Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3264Lo L3264Hi L3264Cq L3264Wq L3264Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3265 -/
def L3265Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3265Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3265Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3265Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3265Cert : NLICert6 := mkRad2Cert L3265Lo L3265Hi L3265Cq L3265Wq

noncomputable def L3265Ctx : NLCtx L3265Cert := mkCtxOf L3265Cert (by decide +kernel)

theorem L3265Bank {x : Fin 6 → ℝ} (hx : x ∈ L3265Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3265Lo L3265Hi L3265Cq L3265Wq L3265Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3266 -/
def L3266Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3266Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3266Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3266Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3266Cert : NLICert6 := mkRad2Cert L3266Lo L3266Hi L3266Cq L3266Wq

noncomputable def L3266Ctx : NLCtx L3266Cert := mkCtxOf L3266Cert (by decide +kernel)

theorem L3266Bank {x : Fin 6 → ℝ} (hx : x ∈ L3266Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3266Lo L3266Hi L3266Cq L3266Wq L3266Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3267 -/
def L3267Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3267Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3267Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3267Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3267Cert : NLICert6 := mkRad2Cert L3267Lo L3267Hi L3267Cq L3267Wq

noncomputable def L3267Ctx : NLCtx L3267Cert := mkCtxOf L3267Cert (by decide +kernel)

theorem L3267Bank {x : Fin 6 → ℝ} (hx : x ∈ L3267Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3267Lo L3267Hi L3267Cq L3267Wq L3267Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3268 -/
def L3268Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3268Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3268Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3268Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3268Cert : NLICert6 := mkRad2Cert L3268Lo L3268Hi L3268Cq L3268Wq

noncomputable def L3268Ctx : NLCtx L3268Cert := mkCtxOf L3268Cert (by decide +kernel)

theorem L3268Bank {x : Fin 6 → ℝ} (hx : x ∈ L3268Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3268Lo L3268Hi L3268Cq L3268Wq L3268Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3269 -/
def L3269Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3269Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3269Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3269Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3269Cert : NLICert6 := mkRad2Cert L3269Lo L3269Hi L3269Cq L3269Wq

noncomputable def L3269Ctx : NLCtx L3269Cert := mkCtxOf L3269Cert (by decide +kernel)

theorem L3269Bank {x : Fin 6 → ℝ} (hx : x ∈ L3269Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3269Lo L3269Hi L3269Cq L3269Wq L3269Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3270 -/
def L3270Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3270Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3270Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3270Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3270Cert : NLICert6 := mkRad2Cert L3270Lo L3270Hi L3270Cq L3270Wq

noncomputable def L3270Ctx : NLCtx L3270Cert := mkCtxOf L3270Cert (by decide +kernel)

theorem L3270Bank {x : Fin 6 → ℝ} (hx : x ∈ L3270Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3270Lo L3270Hi L3270Cq L3270Wq L3270Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3271 -/
def L3271Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3271Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3271Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3271Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3271Cert : NLICert6 := mkRad2Cert L3271Lo L3271Hi L3271Cq L3271Wq

noncomputable def L3271Ctx : NLCtx L3271Cert := mkCtxOf L3271Cert (by decide +kernel)

theorem L3271Bank {x : Fin 6 → ℝ} (hx : x ∈ L3271Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3271Lo L3271Hi L3271Cq L3271Wq L3271Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3272 -/
def L3272Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3272Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3272Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3272Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3272Cert : NLICert6 := mkRad2Cert L3272Lo L3272Hi L3272Cq L3272Wq

noncomputable def L3272Ctx : NLCtx L3272Cert := mkCtxOf L3272Cert (by decide +kernel)

theorem L3272Bank {x : Fin 6 → ℝ} (hx : x ∈ L3272Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3272Lo L3272Hi L3272Cq L3272Wq L3272Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3273 -/
def L3273Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3273Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3273Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3273Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3273Cert : NLICert6 := mkRad2Cert L3273Lo L3273Hi L3273Cq L3273Wq

noncomputable def L3273Ctx : NLCtx L3273Cert := mkCtxOf L3273Cert (by decide +kernel)

theorem L3273Bank {x : Fin 6 → ℝ} (hx : x ∈ L3273Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3273Lo L3273Hi L3273Cq L3273Wq L3273Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3274 -/
def L3274Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3274Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3274Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3274Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3274Cert : NLICert6 := mkRad2Cert L3274Lo L3274Hi L3274Cq L3274Wq

noncomputable def L3274Ctx : NLCtx L3274Cert := mkCtxOf L3274Cert (by decide +kernel)

theorem L3274Bank {x : Fin 6 → ℝ} (hx : x ∈ L3274Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3274Lo L3274Hi L3274Cq L3274Wq L3274Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3275 -/
def L3275Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3275Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3275Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3275Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3275Cert : NLICert6 := mkRad2Cert L3275Lo L3275Hi L3275Cq L3275Wq

noncomputable def L3275Ctx : NLCtx L3275Cert := mkCtxOf L3275Cert (by decide +kernel)

theorem L3275Bank {x : Fin 6 → ℝ} (hx : x ∈ L3275Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3275Lo L3275Hi L3275Cq L3275Wq L3275Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3276 -/
def L3276Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3276Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3276Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3276Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3276Cert : NLICert6 := mkRad2Cert L3276Lo L3276Hi L3276Cq L3276Wq

noncomputable def L3276Ctx : NLCtx L3276Cert := mkCtxOf L3276Cert (by decide +kernel)

theorem L3276Bank {x : Fin 6 → ℝ} (hx : x ∈ L3276Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3276Lo L3276Hi L3276Cq L3276Wq L3276Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3277 -/
def L3277Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3277Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3277Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3277Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3277Cert : NLICert6 := mkRad2Cert L3277Lo L3277Hi L3277Cq L3277Wq

noncomputable def L3277Ctx : NLCtx L3277Cert := mkCtxOf L3277Cert (by decide +kernel)

theorem L3277Bank {x : Fin 6 → ℝ} (hx : x ∈ L3277Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3277Lo L3277Hi L3277Cq L3277Wq L3277Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3278 -/
def L3278Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3278Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3278Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3278Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3278Cert : NLICert6 := mkRad2Cert L3278Lo L3278Hi L3278Cq L3278Wq

noncomputable def L3278Ctx : NLCtx L3278Cert := mkCtxOf L3278Cert (by decide +kernel)

theorem L3278Bank {x : Fin 6 → ℝ} (hx : x ∈ L3278Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3278Lo L3278Hi L3278Cq L3278Wq L3278Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L3279 -/
def L3279Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3279Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3279Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3279Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3279Cert : NLICert6 := mkRad2Cert L3279Lo L3279Hi L3279Cq L3279Wq

noncomputable def L3279Ctx : NLCtx L3279Cert := mkCtxOf L3279Cert (by decide +kernel)

theorem L3279Bank {x : Fin 6 → ℝ} (hx : x ∈ L3279Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L3279Lo L3279Hi L3279Cq L3279Wq L3279Ctx (by decide +kernel) (by decide +kernel) x hx

end Kepler.Text.QitnpeaRad2Fleet
