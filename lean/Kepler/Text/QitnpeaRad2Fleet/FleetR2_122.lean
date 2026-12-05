/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_122 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03);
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


/-! ## L1952 -/
def L1952Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1952Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1952Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1952Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1952Cert : NLICert6 := mkRad2Cert L1952Lo L1952Hi L1952Cq L1952Wq

noncomputable def L1952Ctx : NLCtx L1952Cert := mkCtxOf L1952Cert (by decide +kernel)

theorem L1952Bank {x : Fin 6 → ℝ} (hx : x ∈ L1952Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1952Lo L1952Hi L1952Cq L1952Wq L1952Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1953 -/
def L1953Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1953Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1953Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1953Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1953Cert : NLICert6 := mkRad2Cert L1953Lo L1953Hi L1953Cq L1953Wq

noncomputable def L1953Ctx : NLCtx L1953Cert := mkCtxOf L1953Cert (by decide +kernel)

theorem L1953Bank {x : Fin 6 → ℝ} (hx : x ∈ L1953Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1953Lo L1953Hi L1953Cq L1953Wq L1953Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1954 -/
def L1954Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1954Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1954Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1954Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1954Cert : NLICert6 := mkRad2Cert L1954Lo L1954Hi L1954Cq L1954Wq

noncomputable def L1954Ctx : NLCtx L1954Cert := mkCtxOf L1954Cert (by decide +kernel)

theorem L1954Bank {x : Fin 6 → ℝ} (hx : x ∈ L1954Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1954Lo L1954Hi L1954Cq L1954Wq L1954Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1955 -/
def L1955Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1955Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1955Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1955Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1955Cert : NLICert6 := mkRad2Cert L1955Lo L1955Hi L1955Cq L1955Wq

noncomputable def L1955Ctx : NLCtx L1955Cert := mkCtxOf L1955Cert (by decide +kernel)

theorem L1955Bank {x : Fin 6 → ℝ} (hx : x ∈ L1955Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1955Lo L1955Hi L1955Cq L1955Wq L1955Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1956 -/
def L1956Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1956Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1956Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1956Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1956Cert : NLICert6 := mkRad2Cert L1956Lo L1956Hi L1956Cq L1956Wq

noncomputable def L1956Ctx : NLCtx L1956Cert := mkCtxOf L1956Cert (by decide +kernel)

theorem L1956Bank {x : Fin 6 → ℝ} (hx : x ∈ L1956Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1956Lo L1956Hi L1956Cq L1956Wq L1956Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1957 -/
def L1957Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1957Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1957Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1957Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1957Cert : NLICert6 := mkRad2Cert L1957Lo L1957Hi L1957Cq L1957Wq

noncomputable def L1957Ctx : NLCtx L1957Cert := mkCtxOf L1957Cert (by decide +kernel)

theorem L1957Bank {x : Fin 6 → ℝ} (hx : x ∈ L1957Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1957Lo L1957Hi L1957Cq L1957Wq L1957Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1958 -/
def L1958Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1958Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1958Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1958Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1958Cert : NLICert6 := mkRad2Cert L1958Lo L1958Hi L1958Cq L1958Wq

noncomputable def L1958Ctx : NLCtx L1958Cert := mkCtxOf L1958Cert (by decide +kernel)

theorem L1958Bank {x : Fin 6 → ℝ} (hx : x ∈ L1958Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1958Lo L1958Hi L1958Cq L1958Wq L1958Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1959 -/
def L1959Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1959Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1959Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1959Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1959Cert : NLICert6 := mkRad2Cert L1959Lo L1959Hi L1959Cq L1959Wq

noncomputable def L1959Ctx : NLCtx L1959Cert := mkCtxOf L1959Cert (by decide +kernel)

theorem L1959Bank {x : Fin 6 → ℝ} (hx : x ∈ L1959Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1959Lo L1959Hi L1959Cq L1959Wq L1959Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1960 -/
def L1960Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1960Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1960Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1960Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1960Cert : NLICert6 := mkRad2Cert L1960Lo L1960Hi L1960Cq L1960Wq

noncomputable def L1960Ctx : NLCtx L1960Cert := mkCtxOf L1960Cert (by decide +kernel)

theorem L1960Bank {x : Fin 6 → ℝ} (hx : x ∈ L1960Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1960Lo L1960Hi L1960Cq L1960Wq L1960Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1961 -/
def L1961Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1961Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1961Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1961Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1961Cert : NLICert6 := mkRad2Cert L1961Lo L1961Hi L1961Cq L1961Wq

noncomputable def L1961Ctx : NLCtx L1961Cert := mkCtxOf L1961Cert (by decide +kernel)

theorem L1961Bank {x : Fin 6 → ℝ} (hx : x ∈ L1961Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1961Lo L1961Hi L1961Cq L1961Wq L1961Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1962 -/
def L1962Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1962Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1962Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1962Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1962Cert : NLICert6 := mkRad2Cert L1962Lo L1962Hi L1962Cq L1962Wq

noncomputable def L1962Ctx : NLCtx L1962Cert := mkCtxOf L1962Cert (by decide +kernel)

theorem L1962Bank {x : Fin 6 → ℝ} (hx : x ∈ L1962Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1962Lo L1962Hi L1962Cq L1962Wq L1962Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1963 -/
def L1963Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1963Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1963Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1963Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1963Cert : NLICert6 := mkRad2Cert L1963Lo L1963Hi L1963Cq L1963Wq

noncomputable def L1963Ctx : NLCtx L1963Cert := mkCtxOf L1963Cert (by decide +kernel)

theorem L1963Bank {x : Fin 6 → ℝ} (hx : x ∈ L1963Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1963Lo L1963Hi L1963Cq L1963Wq L1963Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1964 -/
def L1964Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1964Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1964Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1964Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1964Cert : NLICert6 := mkRad2Cert L1964Lo L1964Hi L1964Cq L1964Wq

noncomputable def L1964Ctx : NLCtx L1964Cert := mkCtxOf L1964Cert (by decide +kernel)

theorem L1964Bank {x : Fin 6 → ℝ} (hx : x ∈ L1964Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1964Lo L1964Hi L1964Cq L1964Wq L1964Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1965 -/
def L1965Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1965Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1965Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1965Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1965Cert : NLICert6 := mkRad2Cert L1965Lo L1965Hi L1965Cq L1965Wq

noncomputable def L1965Ctx : NLCtx L1965Cert := mkCtxOf L1965Cert (by decide +kernel)

theorem L1965Bank {x : Fin 6 → ℝ} (hx : x ∈ L1965Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1965Lo L1965Hi L1965Cq L1965Wq L1965Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1966 -/
def L1966Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1966Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1966Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1966Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1966Cert : NLICert6 := mkRad2Cert L1966Lo L1966Hi L1966Cq L1966Wq

noncomputable def L1966Ctx : NLCtx L1966Cert := mkCtxOf L1966Cert (by decide +kernel)

theorem L1966Bank {x : Fin 6 → ℝ} (hx : x ∈ L1966Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1966Lo L1966Hi L1966Cq L1966Wq L1966Ctx (by decide +kernel) (by decide +kernel) x hx

/-! ## L1967 -/
def L1967Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1967Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1967Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1967Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1967Cert : NLICert6 := mkRad2Cert L1967Lo L1967Hi L1967Cq L1967Wq

noncomputable def L1967Ctx : NLCtx L1967Cert := mkCtxOf L1967Cert (by decide +kernel)

theorem L1967Bank {x : Fin 6 → ℝ} (hx : x ∈ L1967Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank L1967Lo L1967Hi L1967Cq L1967Wq L1967Ctx (by decide +kernel) (by decide +kernel) x hx

end Kepler.Text.QitnpeaRad2Fleet
