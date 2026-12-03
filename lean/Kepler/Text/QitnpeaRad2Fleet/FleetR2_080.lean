/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_080 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

rad2 cover leaves (bank form) over the shared 92-node DAG: each leaf's packed
terminal `pCheckTerm W Cert 0 = true` (one kernel decision) and its `yOfX rad2X > 2`
bank theorem on the leaf box.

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

/-! ## L1280 -/

def L1280Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1280Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1280Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1280Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1280Cert : NLICert6 := mkRad2Cert L1280Lo L1280Hi L1280Cq L1280Wq

def L1280W : Fin 6 → PInt := rad2W L1280Cert

theorem L1280W_le : ∀ i, (L1280Cert.wq i).toQ ≤ (L1280W i).toQ := rad2W_le _

theorem L1280W_nonneg : ∀ i, 0 ≤ (L1280Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1280Wq i).toQ := by fin_cases i <;> norm_num [L1280Wq, QR.toQ]
  exact h

theorem L1280Shape : L1280Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1280Hlo : ∀ i, ((L1280Lo i).toQ : ℝ) ≤ ((L1280Cq i).toQ : ℝ) := by
  intro i
  have h : (L1280Lo i).toQ ≤ (L1280Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1280Hhi : ∀ i, ((L1280Cq i).toQ : ℝ) ≤ ((L1280Hi i).toQ : ℝ) := by
  intro i
  have h : (L1280Cq i).toQ ≤ (L1280Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1280Hwlo : ∀ i, ((L1280Cq i).toQ : ℝ) - ((L1280Lo i).toQ : ℝ) ≤ ((L1280Wq i).toQ : ℝ) := by
  intro i
  have h : (L1280Cq i).toQ - (L1280Lo i).toQ ≤ (L1280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1280Hwhi : ∀ i, ((L1280Hi i).toQ : ℝ) - ((L1280Cq i).toQ : ℝ) ≤ ((L1280Wq i).toQ : ℝ) := by
  intro i
  have h : (L1280Hi i).toQ - (L1280Cq i).toQ ≤ (L1280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1280Ctx : NLCtx L1280Cert :=
  mkCtx L1280Cert L1280Hlo L1280Hhi L1280Hwlo L1280Hwhi

/-- **The packed terminal accepts `L1280`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1280Term : pCheckTerm L1280W L1280Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1280TermPos : ∀ x ∈ L1280Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1280Ctx) L1280W_le L1280W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1280Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1280Shape pshapes_len)
    L1280Shape hpos hfoldPS L1280Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1280Bank {x : Fin 6 → ℝ} (hx : x ∈ L1280Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1280TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1281 -/

def L1281Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1281Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1281Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1281Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1281Cert : NLICert6 := mkRad2Cert L1281Lo L1281Hi L1281Cq L1281Wq

def L1281W : Fin 6 → PInt := rad2W L1281Cert

theorem L1281W_le : ∀ i, (L1281Cert.wq i).toQ ≤ (L1281W i).toQ := rad2W_le _

theorem L1281W_nonneg : ∀ i, 0 ≤ (L1281Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1281Wq i).toQ := by fin_cases i <;> norm_num [L1281Wq, QR.toQ]
  exact h

theorem L1281Shape : L1281Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1281Hlo : ∀ i, ((L1281Lo i).toQ : ℝ) ≤ ((L1281Cq i).toQ : ℝ) := by
  intro i
  have h : (L1281Lo i).toQ ≤ (L1281Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1281Hhi : ∀ i, ((L1281Cq i).toQ : ℝ) ≤ ((L1281Hi i).toQ : ℝ) := by
  intro i
  have h : (L1281Cq i).toQ ≤ (L1281Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1281Hwlo : ∀ i, ((L1281Cq i).toQ : ℝ) - ((L1281Lo i).toQ : ℝ) ≤ ((L1281Wq i).toQ : ℝ) := by
  intro i
  have h : (L1281Cq i).toQ - (L1281Lo i).toQ ≤ (L1281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1281Hwhi : ∀ i, ((L1281Hi i).toQ : ℝ) - ((L1281Cq i).toQ : ℝ) ≤ ((L1281Wq i).toQ : ℝ) := by
  intro i
  have h : (L1281Hi i).toQ - (L1281Cq i).toQ ≤ (L1281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1281Ctx : NLCtx L1281Cert :=
  mkCtx L1281Cert L1281Hlo L1281Hhi L1281Hwlo L1281Hwhi

/-- **The packed terminal accepts `L1281`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1281Term : pCheckTerm L1281W L1281Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1281TermPos : ∀ x ∈ L1281Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1281Ctx) L1281W_le L1281W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1281Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1281Shape pshapes_len)
    L1281Shape hpos hfoldPS L1281Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1281Bank {x : Fin 6 → ℝ} (hx : x ∈ L1281Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1281TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1282 -/

def L1282Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1282Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1282Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1282Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1282Cert : NLICert6 := mkRad2Cert L1282Lo L1282Hi L1282Cq L1282Wq

def L1282W : Fin 6 → PInt := rad2W L1282Cert

theorem L1282W_le : ∀ i, (L1282Cert.wq i).toQ ≤ (L1282W i).toQ := rad2W_le _

theorem L1282W_nonneg : ∀ i, 0 ≤ (L1282Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1282Wq i).toQ := by fin_cases i <;> norm_num [L1282Wq, QR.toQ]
  exact h

theorem L1282Shape : L1282Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1282Hlo : ∀ i, ((L1282Lo i).toQ : ℝ) ≤ ((L1282Cq i).toQ : ℝ) := by
  intro i
  have h : (L1282Lo i).toQ ≤ (L1282Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1282Hhi : ∀ i, ((L1282Cq i).toQ : ℝ) ≤ ((L1282Hi i).toQ : ℝ) := by
  intro i
  have h : (L1282Cq i).toQ ≤ (L1282Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1282Hwlo : ∀ i, ((L1282Cq i).toQ : ℝ) - ((L1282Lo i).toQ : ℝ) ≤ ((L1282Wq i).toQ : ℝ) := by
  intro i
  have h : (L1282Cq i).toQ - (L1282Lo i).toQ ≤ (L1282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1282Hwhi : ∀ i, ((L1282Hi i).toQ : ℝ) - ((L1282Cq i).toQ : ℝ) ≤ ((L1282Wq i).toQ : ℝ) := by
  intro i
  have h : (L1282Hi i).toQ - (L1282Cq i).toQ ≤ (L1282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1282Ctx : NLCtx L1282Cert :=
  mkCtx L1282Cert L1282Hlo L1282Hhi L1282Hwlo L1282Hwhi

/-- **The packed terminal accepts `L1282`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1282Term : pCheckTerm L1282W L1282Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1282TermPos : ∀ x ∈ L1282Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1282Ctx) L1282W_le L1282W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1282Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1282Shape pshapes_len)
    L1282Shape hpos hfoldPS L1282Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1282Bank {x : Fin 6 → ℝ} (hx : x ∈ L1282Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1282TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1283 -/

def L1283Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1283Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1283Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1283Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1283Cert : NLICert6 := mkRad2Cert L1283Lo L1283Hi L1283Cq L1283Wq

def L1283W : Fin 6 → PInt := rad2W L1283Cert

theorem L1283W_le : ∀ i, (L1283Cert.wq i).toQ ≤ (L1283W i).toQ := rad2W_le _

theorem L1283W_nonneg : ∀ i, 0 ≤ (L1283Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1283Wq i).toQ := by fin_cases i <;> norm_num [L1283Wq, QR.toQ]
  exact h

theorem L1283Shape : L1283Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1283Hlo : ∀ i, ((L1283Lo i).toQ : ℝ) ≤ ((L1283Cq i).toQ : ℝ) := by
  intro i
  have h : (L1283Lo i).toQ ≤ (L1283Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1283Hhi : ∀ i, ((L1283Cq i).toQ : ℝ) ≤ ((L1283Hi i).toQ : ℝ) := by
  intro i
  have h : (L1283Cq i).toQ ≤ (L1283Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1283Hwlo : ∀ i, ((L1283Cq i).toQ : ℝ) - ((L1283Lo i).toQ : ℝ) ≤ ((L1283Wq i).toQ : ℝ) := by
  intro i
  have h : (L1283Cq i).toQ - (L1283Lo i).toQ ≤ (L1283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1283Hwhi : ∀ i, ((L1283Hi i).toQ : ℝ) - ((L1283Cq i).toQ : ℝ) ≤ ((L1283Wq i).toQ : ℝ) := by
  intro i
  have h : (L1283Hi i).toQ - (L1283Cq i).toQ ≤ (L1283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1283Ctx : NLCtx L1283Cert :=
  mkCtx L1283Cert L1283Hlo L1283Hhi L1283Hwlo L1283Hwhi

/-- **The packed terminal accepts `L1283`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1283Term : pCheckTerm L1283W L1283Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1283TermPos : ∀ x ∈ L1283Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1283Ctx) L1283W_le L1283W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1283Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1283Shape pshapes_len)
    L1283Shape hpos hfoldPS L1283Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1283Bank {x : Fin 6 → ℝ} (hx : x ∈ L1283Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1283TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1284 -/

def L1284Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1284Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1284Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1284Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1284Cert : NLICert6 := mkRad2Cert L1284Lo L1284Hi L1284Cq L1284Wq

def L1284W : Fin 6 → PInt := rad2W L1284Cert

theorem L1284W_le : ∀ i, (L1284Cert.wq i).toQ ≤ (L1284W i).toQ := rad2W_le _

theorem L1284W_nonneg : ∀ i, 0 ≤ (L1284Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1284Wq i).toQ := by fin_cases i <;> norm_num [L1284Wq, QR.toQ]
  exact h

theorem L1284Shape : L1284Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1284Hlo : ∀ i, ((L1284Lo i).toQ : ℝ) ≤ ((L1284Cq i).toQ : ℝ) := by
  intro i
  have h : (L1284Lo i).toQ ≤ (L1284Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1284Hhi : ∀ i, ((L1284Cq i).toQ : ℝ) ≤ ((L1284Hi i).toQ : ℝ) := by
  intro i
  have h : (L1284Cq i).toQ ≤ (L1284Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1284Hwlo : ∀ i, ((L1284Cq i).toQ : ℝ) - ((L1284Lo i).toQ : ℝ) ≤ ((L1284Wq i).toQ : ℝ) := by
  intro i
  have h : (L1284Cq i).toQ - (L1284Lo i).toQ ≤ (L1284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1284Hwhi : ∀ i, ((L1284Hi i).toQ : ℝ) - ((L1284Cq i).toQ : ℝ) ≤ ((L1284Wq i).toQ : ℝ) := by
  intro i
  have h : (L1284Hi i).toQ - (L1284Cq i).toQ ≤ (L1284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1284Ctx : NLCtx L1284Cert :=
  mkCtx L1284Cert L1284Hlo L1284Hhi L1284Hwlo L1284Hwhi

/-- **The packed terminal accepts `L1284`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1284Term : pCheckTerm L1284W L1284Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1284TermPos : ∀ x ∈ L1284Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1284Ctx) L1284W_le L1284W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1284Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1284Shape pshapes_len)
    L1284Shape hpos hfoldPS L1284Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1284Bank {x : Fin 6 → ℝ} (hx : x ∈ L1284Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1284TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1285 -/

def L1285Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1285Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1285Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1285Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1285Cert : NLICert6 := mkRad2Cert L1285Lo L1285Hi L1285Cq L1285Wq

def L1285W : Fin 6 → PInt := rad2W L1285Cert

theorem L1285W_le : ∀ i, (L1285Cert.wq i).toQ ≤ (L1285W i).toQ := rad2W_le _

theorem L1285W_nonneg : ∀ i, 0 ≤ (L1285Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1285Wq i).toQ := by fin_cases i <;> norm_num [L1285Wq, QR.toQ]
  exact h

theorem L1285Shape : L1285Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1285Hlo : ∀ i, ((L1285Lo i).toQ : ℝ) ≤ ((L1285Cq i).toQ : ℝ) := by
  intro i
  have h : (L1285Lo i).toQ ≤ (L1285Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1285Hhi : ∀ i, ((L1285Cq i).toQ : ℝ) ≤ ((L1285Hi i).toQ : ℝ) := by
  intro i
  have h : (L1285Cq i).toQ ≤ (L1285Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1285Hwlo : ∀ i, ((L1285Cq i).toQ : ℝ) - ((L1285Lo i).toQ : ℝ) ≤ ((L1285Wq i).toQ : ℝ) := by
  intro i
  have h : (L1285Cq i).toQ - (L1285Lo i).toQ ≤ (L1285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1285Hwhi : ∀ i, ((L1285Hi i).toQ : ℝ) - ((L1285Cq i).toQ : ℝ) ≤ ((L1285Wq i).toQ : ℝ) := by
  intro i
  have h : (L1285Hi i).toQ - (L1285Cq i).toQ ≤ (L1285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1285Ctx : NLCtx L1285Cert :=
  mkCtx L1285Cert L1285Hlo L1285Hhi L1285Hwlo L1285Hwhi

/-- **The packed terminal accepts `L1285`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1285Term : pCheckTerm L1285W L1285Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1285TermPos : ∀ x ∈ L1285Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1285Ctx) L1285W_le L1285W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1285Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1285Shape pshapes_len)
    L1285Shape hpos hfoldPS L1285Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1285Bank {x : Fin 6 → ℝ} (hx : x ∈ L1285Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1285TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1286 -/

def L1286Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1286Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1286Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1286Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1286Cert : NLICert6 := mkRad2Cert L1286Lo L1286Hi L1286Cq L1286Wq

def L1286W : Fin 6 → PInt := rad2W L1286Cert

theorem L1286W_le : ∀ i, (L1286Cert.wq i).toQ ≤ (L1286W i).toQ := rad2W_le _

theorem L1286W_nonneg : ∀ i, 0 ≤ (L1286Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1286Wq i).toQ := by fin_cases i <;> norm_num [L1286Wq, QR.toQ]
  exact h

theorem L1286Shape : L1286Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1286Hlo : ∀ i, ((L1286Lo i).toQ : ℝ) ≤ ((L1286Cq i).toQ : ℝ) := by
  intro i
  have h : (L1286Lo i).toQ ≤ (L1286Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1286Hhi : ∀ i, ((L1286Cq i).toQ : ℝ) ≤ ((L1286Hi i).toQ : ℝ) := by
  intro i
  have h : (L1286Cq i).toQ ≤ (L1286Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1286Hwlo : ∀ i, ((L1286Cq i).toQ : ℝ) - ((L1286Lo i).toQ : ℝ) ≤ ((L1286Wq i).toQ : ℝ) := by
  intro i
  have h : (L1286Cq i).toQ - (L1286Lo i).toQ ≤ (L1286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1286Hwhi : ∀ i, ((L1286Hi i).toQ : ℝ) - ((L1286Cq i).toQ : ℝ) ≤ ((L1286Wq i).toQ : ℝ) := by
  intro i
  have h : (L1286Hi i).toQ - (L1286Cq i).toQ ≤ (L1286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1286Ctx : NLCtx L1286Cert :=
  mkCtx L1286Cert L1286Hlo L1286Hhi L1286Hwlo L1286Hwhi

/-- **The packed terminal accepts `L1286`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1286Term : pCheckTerm L1286W L1286Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1286TermPos : ∀ x ∈ L1286Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1286Ctx) L1286W_le L1286W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1286Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1286Shape pshapes_len)
    L1286Shape hpos hfoldPS L1286Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1286Bank {x : Fin 6 → ℝ} (hx : x ∈ L1286Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1286TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1287 -/

def L1287Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1287Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1287Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1287Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1287Cert : NLICert6 := mkRad2Cert L1287Lo L1287Hi L1287Cq L1287Wq

def L1287W : Fin 6 → PInt := rad2W L1287Cert

theorem L1287W_le : ∀ i, (L1287Cert.wq i).toQ ≤ (L1287W i).toQ := rad2W_le _

theorem L1287W_nonneg : ∀ i, 0 ≤ (L1287Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1287Wq i).toQ := by fin_cases i <;> norm_num [L1287Wq, QR.toQ]
  exact h

theorem L1287Shape : L1287Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1287Hlo : ∀ i, ((L1287Lo i).toQ : ℝ) ≤ ((L1287Cq i).toQ : ℝ) := by
  intro i
  have h : (L1287Lo i).toQ ≤ (L1287Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1287Hhi : ∀ i, ((L1287Cq i).toQ : ℝ) ≤ ((L1287Hi i).toQ : ℝ) := by
  intro i
  have h : (L1287Cq i).toQ ≤ (L1287Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1287Hwlo : ∀ i, ((L1287Cq i).toQ : ℝ) - ((L1287Lo i).toQ : ℝ) ≤ ((L1287Wq i).toQ : ℝ) := by
  intro i
  have h : (L1287Cq i).toQ - (L1287Lo i).toQ ≤ (L1287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1287Hwhi : ∀ i, ((L1287Hi i).toQ : ℝ) - ((L1287Cq i).toQ : ℝ) ≤ ((L1287Wq i).toQ : ℝ) := by
  intro i
  have h : (L1287Hi i).toQ - (L1287Cq i).toQ ≤ (L1287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1287Ctx : NLCtx L1287Cert :=
  mkCtx L1287Cert L1287Hlo L1287Hhi L1287Hwlo L1287Hwhi

/-- **The packed terminal accepts `L1287`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1287Term : pCheckTerm L1287W L1287Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1287TermPos : ∀ x ∈ L1287Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1287Ctx) L1287W_le L1287W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1287Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1287Shape pshapes_len)
    L1287Shape hpos hfoldPS L1287Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1287Bank {x : Fin 6 → ℝ} (hx : x ∈ L1287Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1287TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1288 -/

def L1288Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1288Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1288Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1288Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1288Cert : NLICert6 := mkRad2Cert L1288Lo L1288Hi L1288Cq L1288Wq

def L1288W : Fin 6 → PInt := rad2W L1288Cert

theorem L1288W_le : ∀ i, (L1288Cert.wq i).toQ ≤ (L1288W i).toQ := rad2W_le _

theorem L1288W_nonneg : ∀ i, 0 ≤ (L1288Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1288Wq i).toQ := by fin_cases i <;> norm_num [L1288Wq, QR.toQ]
  exact h

theorem L1288Shape : L1288Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1288Hlo : ∀ i, ((L1288Lo i).toQ : ℝ) ≤ ((L1288Cq i).toQ : ℝ) := by
  intro i
  have h : (L1288Lo i).toQ ≤ (L1288Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1288Hhi : ∀ i, ((L1288Cq i).toQ : ℝ) ≤ ((L1288Hi i).toQ : ℝ) := by
  intro i
  have h : (L1288Cq i).toQ ≤ (L1288Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1288Hwlo : ∀ i, ((L1288Cq i).toQ : ℝ) - ((L1288Lo i).toQ : ℝ) ≤ ((L1288Wq i).toQ : ℝ) := by
  intro i
  have h : (L1288Cq i).toQ - (L1288Lo i).toQ ≤ (L1288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1288Hwhi : ∀ i, ((L1288Hi i).toQ : ℝ) - ((L1288Cq i).toQ : ℝ) ≤ ((L1288Wq i).toQ : ℝ) := by
  intro i
  have h : (L1288Hi i).toQ - (L1288Cq i).toQ ≤ (L1288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1288Ctx : NLCtx L1288Cert :=
  mkCtx L1288Cert L1288Hlo L1288Hhi L1288Hwlo L1288Hwhi

/-- **The packed terminal accepts `L1288`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1288Term : pCheckTerm L1288W L1288Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1288TermPos : ∀ x ∈ L1288Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1288Ctx) L1288W_le L1288W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1288Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1288Shape pshapes_len)
    L1288Shape hpos hfoldPS L1288Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1288Bank {x : Fin 6 → ℝ} (hx : x ∈ L1288Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1288TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1289 -/

def L1289Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1289Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1289Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1289Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1289Cert : NLICert6 := mkRad2Cert L1289Lo L1289Hi L1289Cq L1289Wq

def L1289W : Fin 6 → PInt := rad2W L1289Cert

theorem L1289W_le : ∀ i, (L1289Cert.wq i).toQ ≤ (L1289W i).toQ := rad2W_le _

theorem L1289W_nonneg : ∀ i, 0 ≤ (L1289Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1289Wq i).toQ := by fin_cases i <;> norm_num [L1289Wq, QR.toQ]
  exact h

theorem L1289Shape : L1289Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1289Hlo : ∀ i, ((L1289Lo i).toQ : ℝ) ≤ ((L1289Cq i).toQ : ℝ) := by
  intro i
  have h : (L1289Lo i).toQ ≤ (L1289Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1289Hhi : ∀ i, ((L1289Cq i).toQ : ℝ) ≤ ((L1289Hi i).toQ : ℝ) := by
  intro i
  have h : (L1289Cq i).toQ ≤ (L1289Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1289Hwlo : ∀ i, ((L1289Cq i).toQ : ℝ) - ((L1289Lo i).toQ : ℝ) ≤ ((L1289Wq i).toQ : ℝ) := by
  intro i
  have h : (L1289Cq i).toQ - (L1289Lo i).toQ ≤ (L1289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1289Hwhi : ∀ i, ((L1289Hi i).toQ : ℝ) - ((L1289Cq i).toQ : ℝ) ≤ ((L1289Wq i).toQ : ℝ) := by
  intro i
  have h : (L1289Hi i).toQ - (L1289Cq i).toQ ≤ (L1289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1289Ctx : NLCtx L1289Cert :=
  mkCtx L1289Cert L1289Hlo L1289Hhi L1289Hwlo L1289Hwhi

/-- **The packed terminal accepts `L1289`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1289Term : pCheckTerm L1289W L1289Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1289TermPos : ∀ x ∈ L1289Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1289Ctx) L1289W_le L1289W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1289Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1289Shape pshapes_len)
    L1289Shape hpos hfoldPS L1289Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1289Bank {x : Fin 6 → ℝ} (hx : x ∈ L1289Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1289TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1290 -/

def L1290Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1290Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1290Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1290Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1290Cert : NLICert6 := mkRad2Cert L1290Lo L1290Hi L1290Cq L1290Wq

def L1290W : Fin 6 → PInt := rad2W L1290Cert

theorem L1290W_le : ∀ i, (L1290Cert.wq i).toQ ≤ (L1290W i).toQ := rad2W_le _

theorem L1290W_nonneg : ∀ i, 0 ≤ (L1290Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1290Wq i).toQ := by fin_cases i <;> norm_num [L1290Wq, QR.toQ]
  exact h

theorem L1290Shape : L1290Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1290Hlo : ∀ i, ((L1290Lo i).toQ : ℝ) ≤ ((L1290Cq i).toQ : ℝ) := by
  intro i
  have h : (L1290Lo i).toQ ≤ (L1290Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1290Hhi : ∀ i, ((L1290Cq i).toQ : ℝ) ≤ ((L1290Hi i).toQ : ℝ) := by
  intro i
  have h : (L1290Cq i).toQ ≤ (L1290Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1290Hwlo : ∀ i, ((L1290Cq i).toQ : ℝ) - ((L1290Lo i).toQ : ℝ) ≤ ((L1290Wq i).toQ : ℝ) := by
  intro i
  have h : (L1290Cq i).toQ - (L1290Lo i).toQ ≤ (L1290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1290Hwhi : ∀ i, ((L1290Hi i).toQ : ℝ) - ((L1290Cq i).toQ : ℝ) ≤ ((L1290Wq i).toQ : ℝ) := by
  intro i
  have h : (L1290Hi i).toQ - (L1290Cq i).toQ ≤ (L1290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1290Ctx : NLCtx L1290Cert :=
  mkCtx L1290Cert L1290Hlo L1290Hhi L1290Hwlo L1290Hwhi

/-- **The packed terminal accepts `L1290`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1290Term : pCheckTerm L1290W L1290Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1290TermPos : ∀ x ∈ L1290Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1290Ctx) L1290W_le L1290W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1290Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1290Shape pshapes_len)
    L1290Shape hpos hfoldPS L1290Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1290Bank {x : Fin 6 → ℝ} (hx : x ∈ L1290Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1290TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1291 -/

def L1291Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1291Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1291Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1291Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1291Cert : NLICert6 := mkRad2Cert L1291Lo L1291Hi L1291Cq L1291Wq

def L1291W : Fin 6 → PInt := rad2W L1291Cert

theorem L1291W_le : ∀ i, (L1291Cert.wq i).toQ ≤ (L1291W i).toQ := rad2W_le _

theorem L1291W_nonneg : ∀ i, 0 ≤ (L1291Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1291Wq i).toQ := by fin_cases i <;> norm_num [L1291Wq, QR.toQ]
  exact h

theorem L1291Shape : L1291Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1291Hlo : ∀ i, ((L1291Lo i).toQ : ℝ) ≤ ((L1291Cq i).toQ : ℝ) := by
  intro i
  have h : (L1291Lo i).toQ ≤ (L1291Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1291Hhi : ∀ i, ((L1291Cq i).toQ : ℝ) ≤ ((L1291Hi i).toQ : ℝ) := by
  intro i
  have h : (L1291Cq i).toQ ≤ (L1291Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1291Hwlo : ∀ i, ((L1291Cq i).toQ : ℝ) - ((L1291Lo i).toQ : ℝ) ≤ ((L1291Wq i).toQ : ℝ) := by
  intro i
  have h : (L1291Cq i).toQ - (L1291Lo i).toQ ≤ (L1291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1291Hwhi : ∀ i, ((L1291Hi i).toQ : ℝ) - ((L1291Cq i).toQ : ℝ) ≤ ((L1291Wq i).toQ : ℝ) := by
  intro i
  have h : (L1291Hi i).toQ - (L1291Cq i).toQ ≤ (L1291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1291Ctx : NLCtx L1291Cert :=
  mkCtx L1291Cert L1291Hlo L1291Hhi L1291Hwlo L1291Hwhi

/-- **The packed terminal accepts `L1291`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1291Term : pCheckTerm L1291W L1291Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1291TermPos : ∀ x ∈ L1291Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1291Ctx) L1291W_le L1291W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1291Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1291Shape pshapes_len)
    L1291Shape hpos hfoldPS L1291Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1291Bank {x : Fin 6 → ℝ} (hx : x ∈ L1291Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1291TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1292 -/

def L1292Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1292Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1292Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1292Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1292Cert : NLICert6 := mkRad2Cert L1292Lo L1292Hi L1292Cq L1292Wq

def L1292W : Fin 6 → PInt := rad2W L1292Cert

theorem L1292W_le : ∀ i, (L1292Cert.wq i).toQ ≤ (L1292W i).toQ := rad2W_le _

theorem L1292W_nonneg : ∀ i, 0 ≤ (L1292Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1292Wq i).toQ := by fin_cases i <;> norm_num [L1292Wq, QR.toQ]
  exact h

theorem L1292Shape : L1292Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1292Hlo : ∀ i, ((L1292Lo i).toQ : ℝ) ≤ ((L1292Cq i).toQ : ℝ) := by
  intro i
  have h : (L1292Lo i).toQ ≤ (L1292Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1292Hhi : ∀ i, ((L1292Cq i).toQ : ℝ) ≤ ((L1292Hi i).toQ : ℝ) := by
  intro i
  have h : (L1292Cq i).toQ ≤ (L1292Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1292Hwlo : ∀ i, ((L1292Cq i).toQ : ℝ) - ((L1292Lo i).toQ : ℝ) ≤ ((L1292Wq i).toQ : ℝ) := by
  intro i
  have h : (L1292Cq i).toQ - (L1292Lo i).toQ ≤ (L1292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1292Hwhi : ∀ i, ((L1292Hi i).toQ : ℝ) - ((L1292Cq i).toQ : ℝ) ≤ ((L1292Wq i).toQ : ℝ) := by
  intro i
  have h : (L1292Hi i).toQ - (L1292Cq i).toQ ≤ (L1292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1292Ctx : NLCtx L1292Cert :=
  mkCtx L1292Cert L1292Hlo L1292Hhi L1292Hwlo L1292Hwhi

/-- **The packed terminal accepts `L1292`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1292Term : pCheckTerm L1292W L1292Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1292TermPos : ∀ x ∈ L1292Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1292Ctx) L1292W_le L1292W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1292Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1292Shape pshapes_len)
    L1292Shape hpos hfoldPS L1292Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1292Bank {x : Fin 6 → ℝ} (hx : x ∈ L1292Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1292TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1293 -/

def L1293Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1293Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1293Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1293Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1293Cert : NLICert6 := mkRad2Cert L1293Lo L1293Hi L1293Cq L1293Wq

def L1293W : Fin 6 → PInt := rad2W L1293Cert

theorem L1293W_le : ∀ i, (L1293Cert.wq i).toQ ≤ (L1293W i).toQ := rad2W_le _

theorem L1293W_nonneg : ∀ i, 0 ≤ (L1293Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1293Wq i).toQ := by fin_cases i <;> norm_num [L1293Wq, QR.toQ]
  exact h

theorem L1293Shape : L1293Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1293Hlo : ∀ i, ((L1293Lo i).toQ : ℝ) ≤ ((L1293Cq i).toQ : ℝ) := by
  intro i
  have h : (L1293Lo i).toQ ≤ (L1293Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1293Hhi : ∀ i, ((L1293Cq i).toQ : ℝ) ≤ ((L1293Hi i).toQ : ℝ) := by
  intro i
  have h : (L1293Cq i).toQ ≤ (L1293Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1293Hwlo : ∀ i, ((L1293Cq i).toQ : ℝ) - ((L1293Lo i).toQ : ℝ) ≤ ((L1293Wq i).toQ : ℝ) := by
  intro i
  have h : (L1293Cq i).toQ - (L1293Lo i).toQ ≤ (L1293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1293Hwhi : ∀ i, ((L1293Hi i).toQ : ℝ) - ((L1293Cq i).toQ : ℝ) ≤ ((L1293Wq i).toQ : ℝ) := by
  intro i
  have h : (L1293Hi i).toQ - (L1293Cq i).toQ ≤ (L1293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1293Ctx : NLCtx L1293Cert :=
  mkCtx L1293Cert L1293Hlo L1293Hhi L1293Hwlo L1293Hwhi

/-- **The packed terminal accepts `L1293`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1293Term : pCheckTerm L1293W L1293Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1293TermPos : ∀ x ∈ L1293Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1293Ctx) L1293W_le L1293W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1293Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1293Shape pshapes_len)
    L1293Shape hpos hfoldPS L1293Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1293Bank {x : Fin 6 → ℝ} (hx : x ∈ L1293Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1293TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1294 -/

def L1294Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1294Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1294Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1294Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1294Cert : NLICert6 := mkRad2Cert L1294Lo L1294Hi L1294Cq L1294Wq

def L1294W : Fin 6 → PInt := rad2W L1294Cert

theorem L1294W_le : ∀ i, (L1294Cert.wq i).toQ ≤ (L1294W i).toQ := rad2W_le _

theorem L1294W_nonneg : ∀ i, 0 ≤ (L1294Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1294Wq i).toQ := by fin_cases i <;> norm_num [L1294Wq, QR.toQ]
  exact h

theorem L1294Shape : L1294Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1294Hlo : ∀ i, ((L1294Lo i).toQ : ℝ) ≤ ((L1294Cq i).toQ : ℝ) := by
  intro i
  have h : (L1294Lo i).toQ ≤ (L1294Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1294Hhi : ∀ i, ((L1294Cq i).toQ : ℝ) ≤ ((L1294Hi i).toQ : ℝ) := by
  intro i
  have h : (L1294Cq i).toQ ≤ (L1294Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1294Hwlo : ∀ i, ((L1294Cq i).toQ : ℝ) - ((L1294Lo i).toQ : ℝ) ≤ ((L1294Wq i).toQ : ℝ) := by
  intro i
  have h : (L1294Cq i).toQ - (L1294Lo i).toQ ≤ (L1294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1294Hwhi : ∀ i, ((L1294Hi i).toQ : ℝ) - ((L1294Cq i).toQ : ℝ) ≤ ((L1294Wq i).toQ : ℝ) := by
  intro i
  have h : (L1294Hi i).toQ - (L1294Cq i).toQ ≤ (L1294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1294Ctx : NLCtx L1294Cert :=
  mkCtx L1294Cert L1294Hlo L1294Hhi L1294Hwlo L1294Hwhi

/-- **The packed terminal accepts `L1294`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1294Term : pCheckTerm L1294W L1294Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1294TermPos : ∀ x ∈ L1294Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1294Ctx) L1294W_le L1294W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1294Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1294Shape pshapes_len)
    L1294Shape hpos hfoldPS L1294Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1294Bank {x : Fin 6 → ℝ} (hx : x ∈ L1294Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1294TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1295 -/

def L1295Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1295Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1295Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1295Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1295Cert : NLICert6 := mkRad2Cert L1295Lo L1295Hi L1295Cq L1295Wq

def L1295W : Fin 6 → PInt := rad2W L1295Cert

theorem L1295W_le : ∀ i, (L1295Cert.wq i).toQ ≤ (L1295W i).toQ := rad2W_le _

theorem L1295W_nonneg : ∀ i, 0 ≤ (L1295Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1295Wq i).toQ := by fin_cases i <;> norm_num [L1295Wq, QR.toQ]
  exact h

theorem L1295Shape : L1295Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1295Hlo : ∀ i, ((L1295Lo i).toQ : ℝ) ≤ ((L1295Cq i).toQ : ℝ) := by
  intro i
  have h : (L1295Lo i).toQ ≤ (L1295Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1295Hhi : ∀ i, ((L1295Cq i).toQ : ℝ) ≤ ((L1295Hi i).toQ : ℝ) := by
  intro i
  have h : (L1295Cq i).toQ ≤ (L1295Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1295Hwlo : ∀ i, ((L1295Cq i).toQ : ℝ) - ((L1295Lo i).toQ : ℝ) ≤ ((L1295Wq i).toQ : ℝ) := by
  intro i
  have h : (L1295Cq i).toQ - (L1295Lo i).toQ ≤ (L1295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1295Hwhi : ∀ i, ((L1295Hi i).toQ : ℝ) - ((L1295Cq i).toQ : ℝ) ≤ ((L1295Wq i).toQ : ℝ) := by
  intro i
  have h : (L1295Hi i).toQ - (L1295Cq i).toQ ≤ (L1295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1295Ctx : NLCtx L1295Cert :=
  mkCtx L1295Cert L1295Hlo L1295Hhi L1295Hwlo L1295Hwhi

/-- **The packed terminal accepts `L1295`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1295Term : pCheckTerm L1295W L1295Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1295TermPos : ∀ x ∈ L1295Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1295Ctx) L1295W_le L1295W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1295Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1295Shape pshapes_len)
    L1295Shape hpos hfoldPS L1295Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1295Bank {x : Fin 6 → ℝ} (hx : x ∈ L1295Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1295TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
