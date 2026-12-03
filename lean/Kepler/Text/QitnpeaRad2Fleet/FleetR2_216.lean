/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_216 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3456 -/

def L3456Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3456Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3456Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3456Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3456Cert : NLICert6 := mkRad2Cert L3456Lo L3456Hi L3456Cq L3456Wq

def L3456W : Fin 6 → PInt := rad2W L3456Cert

theorem L3456W_le : ∀ i, (L3456Cert.wq i).toQ ≤ (L3456W i).toQ := rad2W_le _

theorem L3456W_nonneg : ∀ i, 0 ≤ (L3456Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3456Wq i).toQ := by fin_cases i <;> norm_num [L3456Wq, QR.toQ]
  exact h

theorem L3456Shape : L3456Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3456Hlo : ∀ i, ((L3456Lo i).toQ : ℝ) ≤ ((L3456Cq i).toQ : ℝ) := by
  intro i
  have h : (L3456Lo i).toQ ≤ (L3456Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3456Hhi : ∀ i, ((L3456Cq i).toQ : ℝ) ≤ ((L3456Hi i).toQ : ℝ) := by
  intro i
  have h : (L3456Cq i).toQ ≤ (L3456Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3456Hwlo : ∀ i, ((L3456Cq i).toQ : ℝ) - ((L3456Lo i).toQ : ℝ) ≤ ((L3456Wq i).toQ : ℝ) := by
  intro i
  have h : (L3456Cq i).toQ - (L3456Lo i).toQ ≤ (L3456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3456Hwhi : ∀ i, ((L3456Hi i).toQ : ℝ) - ((L3456Cq i).toQ : ℝ) ≤ ((L3456Wq i).toQ : ℝ) := by
  intro i
  have h : (L3456Hi i).toQ - (L3456Cq i).toQ ≤ (L3456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3456Ctx : NLCtx L3456Cert :=
  mkCtx L3456Cert L3456Hlo L3456Hhi L3456Hwlo L3456Hwhi

/-- **The packed terminal accepts `L3456`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3456Term : pCheckTerm L3456W L3456Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3456TermPos : ∀ x ∈ L3456Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3456Ctx) L3456W_le L3456W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3456Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3456Shape pshapes_len)
    L3456Shape hpos hfoldPS L3456Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3456Bank {x : Fin 6 → ℝ} (hx : x ∈ L3456Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3456TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3457 -/

def L3457Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3457Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3457Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3457Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3457Cert : NLICert6 := mkRad2Cert L3457Lo L3457Hi L3457Cq L3457Wq

def L3457W : Fin 6 → PInt := rad2W L3457Cert

theorem L3457W_le : ∀ i, (L3457Cert.wq i).toQ ≤ (L3457W i).toQ := rad2W_le _

theorem L3457W_nonneg : ∀ i, 0 ≤ (L3457Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3457Wq i).toQ := by fin_cases i <;> norm_num [L3457Wq, QR.toQ]
  exact h

theorem L3457Shape : L3457Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3457Hlo : ∀ i, ((L3457Lo i).toQ : ℝ) ≤ ((L3457Cq i).toQ : ℝ) := by
  intro i
  have h : (L3457Lo i).toQ ≤ (L3457Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3457Hhi : ∀ i, ((L3457Cq i).toQ : ℝ) ≤ ((L3457Hi i).toQ : ℝ) := by
  intro i
  have h : (L3457Cq i).toQ ≤ (L3457Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3457Hwlo : ∀ i, ((L3457Cq i).toQ : ℝ) - ((L3457Lo i).toQ : ℝ) ≤ ((L3457Wq i).toQ : ℝ) := by
  intro i
  have h : (L3457Cq i).toQ - (L3457Lo i).toQ ≤ (L3457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3457Hwhi : ∀ i, ((L3457Hi i).toQ : ℝ) - ((L3457Cq i).toQ : ℝ) ≤ ((L3457Wq i).toQ : ℝ) := by
  intro i
  have h : (L3457Hi i).toQ - (L3457Cq i).toQ ≤ (L3457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3457Ctx : NLCtx L3457Cert :=
  mkCtx L3457Cert L3457Hlo L3457Hhi L3457Hwlo L3457Hwhi

/-- **The packed terminal accepts `L3457`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3457Term : pCheckTerm L3457W L3457Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3457TermPos : ∀ x ∈ L3457Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3457Ctx) L3457W_le L3457W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3457Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3457Shape pshapes_len)
    L3457Shape hpos hfoldPS L3457Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3457Bank {x : Fin 6 → ℝ} (hx : x ∈ L3457Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3457TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3458 -/

def L3458Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3458Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3458Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3458Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3458Cert : NLICert6 := mkRad2Cert L3458Lo L3458Hi L3458Cq L3458Wq

def L3458W : Fin 6 → PInt := rad2W L3458Cert

theorem L3458W_le : ∀ i, (L3458Cert.wq i).toQ ≤ (L3458W i).toQ := rad2W_le _

theorem L3458W_nonneg : ∀ i, 0 ≤ (L3458Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3458Wq i).toQ := by fin_cases i <;> norm_num [L3458Wq, QR.toQ]
  exact h

theorem L3458Shape : L3458Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3458Hlo : ∀ i, ((L3458Lo i).toQ : ℝ) ≤ ((L3458Cq i).toQ : ℝ) := by
  intro i
  have h : (L3458Lo i).toQ ≤ (L3458Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3458Hhi : ∀ i, ((L3458Cq i).toQ : ℝ) ≤ ((L3458Hi i).toQ : ℝ) := by
  intro i
  have h : (L3458Cq i).toQ ≤ (L3458Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3458Hwlo : ∀ i, ((L3458Cq i).toQ : ℝ) - ((L3458Lo i).toQ : ℝ) ≤ ((L3458Wq i).toQ : ℝ) := by
  intro i
  have h : (L3458Cq i).toQ - (L3458Lo i).toQ ≤ (L3458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3458Hwhi : ∀ i, ((L3458Hi i).toQ : ℝ) - ((L3458Cq i).toQ : ℝ) ≤ ((L3458Wq i).toQ : ℝ) := by
  intro i
  have h : (L3458Hi i).toQ - (L3458Cq i).toQ ≤ (L3458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3458Ctx : NLCtx L3458Cert :=
  mkCtx L3458Cert L3458Hlo L3458Hhi L3458Hwlo L3458Hwhi

/-- **The packed terminal accepts `L3458`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3458Term : pCheckTerm L3458W L3458Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3458TermPos : ∀ x ∈ L3458Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3458Ctx) L3458W_le L3458W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3458Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3458Shape pshapes_len)
    L3458Shape hpos hfoldPS L3458Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3458Bank {x : Fin 6 → ℝ} (hx : x ∈ L3458Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3458TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3459 -/

def L3459Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3459Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3459Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3459Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3459Cert : NLICert6 := mkRad2Cert L3459Lo L3459Hi L3459Cq L3459Wq

def L3459W : Fin 6 → PInt := rad2W L3459Cert

theorem L3459W_le : ∀ i, (L3459Cert.wq i).toQ ≤ (L3459W i).toQ := rad2W_le _

theorem L3459W_nonneg : ∀ i, 0 ≤ (L3459Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3459Wq i).toQ := by fin_cases i <;> norm_num [L3459Wq, QR.toQ]
  exact h

theorem L3459Shape : L3459Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3459Hlo : ∀ i, ((L3459Lo i).toQ : ℝ) ≤ ((L3459Cq i).toQ : ℝ) := by
  intro i
  have h : (L3459Lo i).toQ ≤ (L3459Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3459Hhi : ∀ i, ((L3459Cq i).toQ : ℝ) ≤ ((L3459Hi i).toQ : ℝ) := by
  intro i
  have h : (L3459Cq i).toQ ≤ (L3459Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3459Hwlo : ∀ i, ((L3459Cq i).toQ : ℝ) - ((L3459Lo i).toQ : ℝ) ≤ ((L3459Wq i).toQ : ℝ) := by
  intro i
  have h : (L3459Cq i).toQ - (L3459Lo i).toQ ≤ (L3459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3459Hwhi : ∀ i, ((L3459Hi i).toQ : ℝ) - ((L3459Cq i).toQ : ℝ) ≤ ((L3459Wq i).toQ : ℝ) := by
  intro i
  have h : (L3459Hi i).toQ - (L3459Cq i).toQ ≤ (L3459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3459Ctx : NLCtx L3459Cert :=
  mkCtx L3459Cert L3459Hlo L3459Hhi L3459Hwlo L3459Hwhi

/-- **The packed terminal accepts `L3459`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3459Term : pCheckTerm L3459W L3459Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3459TermPos : ∀ x ∈ L3459Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3459Ctx) L3459W_le L3459W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3459Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3459Shape pshapes_len)
    L3459Shape hpos hfoldPS L3459Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3459Bank {x : Fin 6 → ℝ} (hx : x ∈ L3459Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3459TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3460 -/

def L3460Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3460Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3460Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3460Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3460Cert : NLICert6 := mkRad2Cert L3460Lo L3460Hi L3460Cq L3460Wq

def L3460W : Fin 6 → PInt := rad2W L3460Cert

theorem L3460W_le : ∀ i, (L3460Cert.wq i).toQ ≤ (L3460W i).toQ := rad2W_le _

theorem L3460W_nonneg : ∀ i, 0 ≤ (L3460Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3460Wq i).toQ := by fin_cases i <;> norm_num [L3460Wq, QR.toQ]
  exact h

theorem L3460Shape : L3460Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3460Hlo : ∀ i, ((L3460Lo i).toQ : ℝ) ≤ ((L3460Cq i).toQ : ℝ) := by
  intro i
  have h : (L3460Lo i).toQ ≤ (L3460Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3460Hhi : ∀ i, ((L3460Cq i).toQ : ℝ) ≤ ((L3460Hi i).toQ : ℝ) := by
  intro i
  have h : (L3460Cq i).toQ ≤ (L3460Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3460Hwlo : ∀ i, ((L3460Cq i).toQ : ℝ) - ((L3460Lo i).toQ : ℝ) ≤ ((L3460Wq i).toQ : ℝ) := by
  intro i
  have h : (L3460Cq i).toQ - (L3460Lo i).toQ ≤ (L3460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3460Hwhi : ∀ i, ((L3460Hi i).toQ : ℝ) - ((L3460Cq i).toQ : ℝ) ≤ ((L3460Wq i).toQ : ℝ) := by
  intro i
  have h : (L3460Hi i).toQ - (L3460Cq i).toQ ≤ (L3460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3460Ctx : NLCtx L3460Cert :=
  mkCtx L3460Cert L3460Hlo L3460Hhi L3460Hwlo L3460Hwhi

/-- **The packed terminal accepts `L3460`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3460Term : pCheckTerm L3460W L3460Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3460TermPos : ∀ x ∈ L3460Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3460Ctx) L3460W_le L3460W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3460Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3460Shape pshapes_len)
    L3460Shape hpos hfoldPS L3460Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3460Bank {x : Fin 6 → ℝ} (hx : x ∈ L3460Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3460TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3461 -/

def L3461Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3461Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3461Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3461Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3461Cert : NLICert6 := mkRad2Cert L3461Lo L3461Hi L3461Cq L3461Wq

def L3461W : Fin 6 → PInt := rad2W L3461Cert

theorem L3461W_le : ∀ i, (L3461Cert.wq i).toQ ≤ (L3461W i).toQ := rad2W_le _

theorem L3461W_nonneg : ∀ i, 0 ≤ (L3461Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3461Wq i).toQ := by fin_cases i <;> norm_num [L3461Wq, QR.toQ]
  exact h

theorem L3461Shape : L3461Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3461Hlo : ∀ i, ((L3461Lo i).toQ : ℝ) ≤ ((L3461Cq i).toQ : ℝ) := by
  intro i
  have h : (L3461Lo i).toQ ≤ (L3461Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3461Hhi : ∀ i, ((L3461Cq i).toQ : ℝ) ≤ ((L3461Hi i).toQ : ℝ) := by
  intro i
  have h : (L3461Cq i).toQ ≤ (L3461Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3461Hwlo : ∀ i, ((L3461Cq i).toQ : ℝ) - ((L3461Lo i).toQ : ℝ) ≤ ((L3461Wq i).toQ : ℝ) := by
  intro i
  have h : (L3461Cq i).toQ - (L3461Lo i).toQ ≤ (L3461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3461Hwhi : ∀ i, ((L3461Hi i).toQ : ℝ) - ((L3461Cq i).toQ : ℝ) ≤ ((L3461Wq i).toQ : ℝ) := by
  intro i
  have h : (L3461Hi i).toQ - (L3461Cq i).toQ ≤ (L3461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3461Ctx : NLCtx L3461Cert :=
  mkCtx L3461Cert L3461Hlo L3461Hhi L3461Hwlo L3461Hwhi

/-- **The packed terminal accepts `L3461`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3461Term : pCheckTerm L3461W L3461Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3461TermPos : ∀ x ∈ L3461Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3461Ctx) L3461W_le L3461W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3461Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3461Shape pshapes_len)
    L3461Shape hpos hfoldPS L3461Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3461Bank {x : Fin 6 → ℝ} (hx : x ∈ L3461Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3461TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3462 -/

def L3462Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3462Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3462Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3462Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3462Cert : NLICert6 := mkRad2Cert L3462Lo L3462Hi L3462Cq L3462Wq

def L3462W : Fin 6 → PInt := rad2W L3462Cert

theorem L3462W_le : ∀ i, (L3462Cert.wq i).toQ ≤ (L3462W i).toQ := rad2W_le _

theorem L3462W_nonneg : ∀ i, 0 ≤ (L3462Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3462Wq i).toQ := by fin_cases i <;> norm_num [L3462Wq, QR.toQ]
  exact h

theorem L3462Shape : L3462Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3462Hlo : ∀ i, ((L3462Lo i).toQ : ℝ) ≤ ((L3462Cq i).toQ : ℝ) := by
  intro i
  have h : (L3462Lo i).toQ ≤ (L3462Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3462Hhi : ∀ i, ((L3462Cq i).toQ : ℝ) ≤ ((L3462Hi i).toQ : ℝ) := by
  intro i
  have h : (L3462Cq i).toQ ≤ (L3462Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3462Hwlo : ∀ i, ((L3462Cq i).toQ : ℝ) - ((L3462Lo i).toQ : ℝ) ≤ ((L3462Wq i).toQ : ℝ) := by
  intro i
  have h : (L3462Cq i).toQ - (L3462Lo i).toQ ≤ (L3462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3462Hwhi : ∀ i, ((L3462Hi i).toQ : ℝ) - ((L3462Cq i).toQ : ℝ) ≤ ((L3462Wq i).toQ : ℝ) := by
  intro i
  have h : (L3462Hi i).toQ - (L3462Cq i).toQ ≤ (L3462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3462Ctx : NLCtx L3462Cert :=
  mkCtx L3462Cert L3462Hlo L3462Hhi L3462Hwlo L3462Hwhi

/-- **The packed terminal accepts `L3462`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3462Term : pCheckTerm L3462W L3462Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3462TermPos : ∀ x ∈ L3462Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3462Ctx) L3462W_le L3462W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3462Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3462Shape pshapes_len)
    L3462Shape hpos hfoldPS L3462Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3462Bank {x : Fin 6 → ℝ} (hx : x ∈ L3462Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3462TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3463 -/

def L3463Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3463Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3463Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3463Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3463Cert : NLICert6 := mkRad2Cert L3463Lo L3463Hi L3463Cq L3463Wq

def L3463W : Fin 6 → PInt := rad2W L3463Cert

theorem L3463W_le : ∀ i, (L3463Cert.wq i).toQ ≤ (L3463W i).toQ := rad2W_le _

theorem L3463W_nonneg : ∀ i, 0 ≤ (L3463Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3463Wq i).toQ := by fin_cases i <;> norm_num [L3463Wq, QR.toQ]
  exact h

theorem L3463Shape : L3463Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3463Hlo : ∀ i, ((L3463Lo i).toQ : ℝ) ≤ ((L3463Cq i).toQ : ℝ) := by
  intro i
  have h : (L3463Lo i).toQ ≤ (L3463Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3463Hhi : ∀ i, ((L3463Cq i).toQ : ℝ) ≤ ((L3463Hi i).toQ : ℝ) := by
  intro i
  have h : (L3463Cq i).toQ ≤ (L3463Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3463Hwlo : ∀ i, ((L3463Cq i).toQ : ℝ) - ((L3463Lo i).toQ : ℝ) ≤ ((L3463Wq i).toQ : ℝ) := by
  intro i
  have h : (L3463Cq i).toQ - (L3463Lo i).toQ ≤ (L3463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3463Hwhi : ∀ i, ((L3463Hi i).toQ : ℝ) - ((L3463Cq i).toQ : ℝ) ≤ ((L3463Wq i).toQ : ℝ) := by
  intro i
  have h : (L3463Hi i).toQ - (L3463Cq i).toQ ≤ (L3463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3463Ctx : NLCtx L3463Cert :=
  mkCtx L3463Cert L3463Hlo L3463Hhi L3463Hwlo L3463Hwhi

/-- **The packed terminal accepts `L3463`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3463Term : pCheckTerm L3463W L3463Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3463TermPos : ∀ x ∈ L3463Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3463Ctx) L3463W_le L3463W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3463Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3463Shape pshapes_len)
    L3463Shape hpos hfoldPS L3463Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3463Bank {x : Fin 6 → ℝ} (hx : x ∈ L3463Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3463TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3464 -/

def L3464Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3464Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3464Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3464Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3464Cert : NLICert6 := mkRad2Cert L3464Lo L3464Hi L3464Cq L3464Wq

def L3464W : Fin 6 → PInt := rad2W L3464Cert

theorem L3464W_le : ∀ i, (L3464Cert.wq i).toQ ≤ (L3464W i).toQ := rad2W_le _

theorem L3464W_nonneg : ∀ i, 0 ≤ (L3464Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3464Wq i).toQ := by fin_cases i <;> norm_num [L3464Wq, QR.toQ]
  exact h

theorem L3464Shape : L3464Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3464Hlo : ∀ i, ((L3464Lo i).toQ : ℝ) ≤ ((L3464Cq i).toQ : ℝ) := by
  intro i
  have h : (L3464Lo i).toQ ≤ (L3464Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3464Hhi : ∀ i, ((L3464Cq i).toQ : ℝ) ≤ ((L3464Hi i).toQ : ℝ) := by
  intro i
  have h : (L3464Cq i).toQ ≤ (L3464Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3464Hwlo : ∀ i, ((L3464Cq i).toQ : ℝ) - ((L3464Lo i).toQ : ℝ) ≤ ((L3464Wq i).toQ : ℝ) := by
  intro i
  have h : (L3464Cq i).toQ - (L3464Lo i).toQ ≤ (L3464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3464Hwhi : ∀ i, ((L3464Hi i).toQ : ℝ) - ((L3464Cq i).toQ : ℝ) ≤ ((L3464Wq i).toQ : ℝ) := by
  intro i
  have h : (L3464Hi i).toQ - (L3464Cq i).toQ ≤ (L3464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3464Ctx : NLCtx L3464Cert :=
  mkCtx L3464Cert L3464Hlo L3464Hhi L3464Hwlo L3464Hwhi

/-- **The packed terminal accepts `L3464`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3464Term : pCheckTerm L3464W L3464Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3464TermPos : ∀ x ∈ L3464Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3464Ctx) L3464W_le L3464W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3464Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3464Shape pshapes_len)
    L3464Shape hpos hfoldPS L3464Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3464Bank {x : Fin 6 → ℝ} (hx : x ∈ L3464Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3464TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3465 -/

def L3465Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3465Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3465Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3465Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3465Cert : NLICert6 := mkRad2Cert L3465Lo L3465Hi L3465Cq L3465Wq

def L3465W : Fin 6 → PInt := rad2W L3465Cert

theorem L3465W_le : ∀ i, (L3465Cert.wq i).toQ ≤ (L3465W i).toQ := rad2W_le _

theorem L3465W_nonneg : ∀ i, 0 ≤ (L3465Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3465Wq i).toQ := by fin_cases i <;> norm_num [L3465Wq, QR.toQ]
  exact h

theorem L3465Shape : L3465Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3465Hlo : ∀ i, ((L3465Lo i).toQ : ℝ) ≤ ((L3465Cq i).toQ : ℝ) := by
  intro i
  have h : (L3465Lo i).toQ ≤ (L3465Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3465Hhi : ∀ i, ((L3465Cq i).toQ : ℝ) ≤ ((L3465Hi i).toQ : ℝ) := by
  intro i
  have h : (L3465Cq i).toQ ≤ (L3465Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3465Hwlo : ∀ i, ((L3465Cq i).toQ : ℝ) - ((L3465Lo i).toQ : ℝ) ≤ ((L3465Wq i).toQ : ℝ) := by
  intro i
  have h : (L3465Cq i).toQ - (L3465Lo i).toQ ≤ (L3465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3465Hwhi : ∀ i, ((L3465Hi i).toQ : ℝ) - ((L3465Cq i).toQ : ℝ) ≤ ((L3465Wq i).toQ : ℝ) := by
  intro i
  have h : (L3465Hi i).toQ - (L3465Cq i).toQ ≤ (L3465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3465Ctx : NLCtx L3465Cert :=
  mkCtx L3465Cert L3465Hlo L3465Hhi L3465Hwlo L3465Hwhi

/-- **The packed terminal accepts `L3465`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3465Term : pCheckTerm L3465W L3465Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3465TermPos : ∀ x ∈ L3465Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3465Ctx) L3465W_le L3465W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3465Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3465Shape pshapes_len)
    L3465Shape hpos hfoldPS L3465Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3465Bank {x : Fin 6 → ℝ} (hx : x ∈ L3465Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3465TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3466 -/

def L3466Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3466Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3466Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3466Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3466Cert : NLICert6 := mkRad2Cert L3466Lo L3466Hi L3466Cq L3466Wq

def L3466W : Fin 6 → PInt := rad2W L3466Cert

theorem L3466W_le : ∀ i, (L3466Cert.wq i).toQ ≤ (L3466W i).toQ := rad2W_le _

theorem L3466W_nonneg : ∀ i, 0 ≤ (L3466Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3466Wq i).toQ := by fin_cases i <;> norm_num [L3466Wq, QR.toQ]
  exact h

theorem L3466Shape : L3466Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3466Hlo : ∀ i, ((L3466Lo i).toQ : ℝ) ≤ ((L3466Cq i).toQ : ℝ) := by
  intro i
  have h : (L3466Lo i).toQ ≤ (L3466Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3466Hhi : ∀ i, ((L3466Cq i).toQ : ℝ) ≤ ((L3466Hi i).toQ : ℝ) := by
  intro i
  have h : (L3466Cq i).toQ ≤ (L3466Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3466Hwlo : ∀ i, ((L3466Cq i).toQ : ℝ) - ((L3466Lo i).toQ : ℝ) ≤ ((L3466Wq i).toQ : ℝ) := by
  intro i
  have h : (L3466Cq i).toQ - (L3466Lo i).toQ ≤ (L3466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3466Hwhi : ∀ i, ((L3466Hi i).toQ : ℝ) - ((L3466Cq i).toQ : ℝ) ≤ ((L3466Wq i).toQ : ℝ) := by
  intro i
  have h : (L3466Hi i).toQ - (L3466Cq i).toQ ≤ (L3466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3466Ctx : NLCtx L3466Cert :=
  mkCtx L3466Cert L3466Hlo L3466Hhi L3466Hwlo L3466Hwhi

/-- **The packed terminal accepts `L3466`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3466Term : pCheckTerm L3466W L3466Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3466TermPos : ∀ x ∈ L3466Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3466Ctx) L3466W_le L3466W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3466Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3466Shape pshapes_len)
    L3466Shape hpos hfoldPS L3466Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3466Bank {x : Fin 6 → ℝ} (hx : x ∈ L3466Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3466TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3467 -/

def L3467Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3467Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3467Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3467Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3467Cert : NLICert6 := mkRad2Cert L3467Lo L3467Hi L3467Cq L3467Wq

def L3467W : Fin 6 → PInt := rad2W L3467Cert

theorem L3467W_le : ∀ i, (L3467Cert.wq i).toQ ≤ (L3467W i).toQ := rad2W_le _

theorem L3467W_nonneg : ∀ i, 0 ≤ (L3467Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3467Wq i).toQ := by fin_cases i <;> norm_num [L3467Wq, QR.toQ]
  exact h

theorem L3467Shape : L3467Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3467Hlo : ∀ i, ((L3467Lo i).toQ : ℝ) ≤ ((L3467Cq i).toQ : ℝ) := by
  intro i
  have h : (L3467Lo i).toQ ≤ (L3467Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3467Hhi : ∀ i, ((L3467Cq i).toQ : ℝ) ≤ ((L3467Hi i).toQ : ℝ) := by
  intro i
  have h : (L3467Cq i).toQ ≤ (L3467Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3467Hwlo : ∀ i, ((L3467Cq i).toQ : ℝ) - ((L3467Lo i).toQ : ℝ) ≤ ((L3467Wq i).toQ : ℝ) := by
  intro i
  have h : (L3467Cq i).toQ - (L3467Lo i).toQ ≤ (L3467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3467Hwhi : ∀ i, ((L3467Hi i).toQ : ℝ) - ((L3467Cq i).toQ : ℝ) ≤ ((L3467Wq i).toQ : ℝ) := by
  intro i
  have h : (L3467Hi i).toQ - (L3467Cq i).toQ ≤ (L3467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3467Ctx : NLCtx L3467Cert :=
  mkCtx L3467Cert L3467Hlo L3467Hhi L3467Hwlo L3467Hwhi

/-- **The packed terminal accepts `L3467`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3467Term : pCheckTerm L3467W L3467Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3467TermPos : ∀ x ∈ L3467Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3467Ctx) L3467W_le L3467W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3467Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3467Shape pshapes_len)
    L3467Shape hpos hfoldPS L3467Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3467Bank {x : Fin 6 → ℝ} (hx : x ∈ L3467Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3467TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3468 -/

def L3468Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3468Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3468Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3468Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3468Cert : NLICert6 := mkRad2Cert L3468Lo L3468Hi L3468Cq L3468Wq

def L3468W : Fin 6 → PInt := rad2W L3468Cert

theorem L3468W_le : ∀ i, (L3468Cert.wq i).toQ ≤ (L3468W i).toQ := rad2W_le _

theorem L3468W_nonneg : ∀ i, 0 ≤ (L3468Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3468Wq i).toQ := by fin_cases i <;> norm_num [L3468Wq, QR.toQ]
  exact h

theorem L3468Shape : L3468Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3468Hlo : ∀ i, ((L3468Lo i).toQ : ℝ) ≤ ((L3468Cq i).toQ : ℝ) := by
  intro i
  have h : (L3468Lo i).toQ ≤ (L3468Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3468Hhi : ∀ i, ((L3468Cq i).toQ : ℝ) ≤ ((L3468Hi i).toQ : ℝ) := by
  intro i
  have h : (L3468Cq i).toQ ≤ (L3468Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3468Hwlo : ∀ i, ((L3468Cq i).toQ : ℝ) - ((L3468Lo i).toQ : ℝ) ≤ ((L3468Wq i).toQ : ℝ) := by
  intro i
  have h : (L3468Cq i).toQ - (L3468Lo i).toQ ≤ (L3468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3468Hwhi : ∀ i, ((L3468Hi i).toQ : ℝ) - ((L3468Cq i).toQ : ℝ) ≤ ((L3468Wq i).toQ : ℝ) := by
  intro i
  have h : (L3468Hi i).toQ - (L3468Cq i).toQ ≤ (L3468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3468Ctx : NLCtx L3468Cert :=
  mkCtx L3468Cert L3468Hlo L3468Hhi L3468Hwlo L3468Hwhi

/-- **The packed terminal accepts `L3468`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3468Term : pCheckTerm L3468W L3468Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3468TermPos : ∀ x ∈ L3468Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3468Ctx) L3468W_le L3468W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3468Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3468Shape pshapes_len)
    L3468Shape hpos hfoldPS L3468Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3468Bank {x : Fin 6 → ℝ} (hx : x ∈ L3468Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3468TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3469 -/

def L3469Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3469Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3469Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3469Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3469Cert : NLICert6 := mkRad2Cert L3469Lo L3469Hi L3469Cq L3469Wq

def L3469W : Fin 6 → PInt := rad2W L3469Cert

theorem L3469W_le : ∀ i, (L3469Cert.wq i).toQ ≤ (L3469W i).toQ := rad2W_le _

theorem L3469W_nonneg : ∀ i, 0 ≤ (L3469Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3469Wq i).toQ := by fin_cases i <;> norm_num [L3469Wq, QR.toQ]
  exact h

theorem L3469Shape : L3469Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3469Hlo : ∀ i, ((L3469Lo i).toQ : ℝ) ≤ ((L3469Cq i).toQ : ℝ) := by
  intro i
  have h : (L3469Lo i).toQ ≤ (L3469Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3469Hhi : ∀ i, ((L3469Cq i).toQ : ℝ) ≤ ((L3469Hi i).toQ : ℝ) := by
  intro i
  have h : (L3469Cq i).toQ ≤ (L3469Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3469Hwlo : ∀ i, ((L3469Cq i).toQ : ℝ) - ((L3469Lo i).toQ : ℝ) ≤ ((L3469Wq i).toQ : ℝ) := by
  intro i
  have h : (L3469Cq i).toQ - (L3469Lo i).toQ ≤ (L3469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3469Hwhi : ∀ i, ((L3469Hi i).toQ : ℝ) - ((L3469Cq i).toQ : ℝ) ≤ ((L3469Wq i).toQ : ℝ) := by
  intro i
  have h : (L3469Hi i).toQ - (L3469Cq i).toQ ≤ (L3469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3469Ctx : NLCtx L3469Cert :=
  mkCtx L3469Cert L3469Hlo L3469Hhi L3469Hwlo L3469Hwhi

/-- **The packed terminal accepts `L3469`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3469Term : pCheckTerm L3469W L3469Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3469TermPos : ∀ x ∈ L3469Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3469Ctx) L3469W_le L3469W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3469Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3469Shape pshapes_len)
    L3469Shape hpos hfoldPS L3469Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3469Bank {x : Fin 6 → ℝ} (hx : x ∈ L3469Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3469TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3470 -/

def L3470Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3470Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3470Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3470Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3470Cert : NLICert6 := mkRad2Cert L3470Lo L3470Hi L3470Cq L3470Wq

def L3470W : Fin 6 → PInt := rad2W L3470Cert

theorem L3470W_le : ∀ i, (L3470Cert.wq i).toQ ≤ (L3470W i).toQ := rad2W_le _

theorem L3470W_nonneg : ∀ i, 0 ≤ (L3470Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3470Wq i).toQ := by fin_cases i <;> norm_num [L3470Wq, QR.toQ]
  exact h

theorem L3470Shape : L3470Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3470Hlo : ∀ i, ((L3470Lo i).toQ : ℝ) ≤ ((L3470Cq i).toQ : ℝ) := by
  intro i
  have h : (L3470Lo i).toQ ≤ (L3470Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3470Hhi : ∀ i, ((L3470Cq i).toQ : ℝ) ≤ ((L3470Hi i).toQ : ℝ) := by
  intro i
  have h : (L3470Cq i).toQ ≤ (L3470Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3470Hwlo : ∀ i, ((L3470Cq i).toQ : ℝ) - ((L3470Lo i).toQ : ℝ) ≤ ((L3470Wq i).toQ : ℝ) := by
  intro i
  have h : (L3470Cq i).toQ - (L3470Lo i).toQ ≤ (L3470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3470Hwhi : ∀ i, ((L3470Hi i).toQ : ℝ) - ((L3470Cq i).toQ : ℝ) ≤ ((L3470Wq i).toQ : ℝ) := by
  intro i
  have h : (L3470Hi i).toQ - (L3470Cq i).toQ ≤ (L3470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3470Ctx : NLCtx L3470Cert :=
  mkCtx L3470Cert L3470Hlo L3470Hhi L3470Hwlo L3470Hwhi

/-- **The packed terminal accepts `L3470`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3470Term : pCheckTerm L3470W L3470Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3470TermPos : ∀ x ∈ L3470Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3470Ctx) L3470W_le L3470W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3470Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3470Shape pshapes_len)
    L3470Shape hpos hfoldPS L3470Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3470Bank {x : Fin 6 → ℝ} (hx : x ∈ L3470Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3470TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3471 -/

def L3471Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3471Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3471Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3471Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3471Cert : NLICert6 := mkRad2Cert L3471Lo L3471Hi L3471Cq L3471Wq

def L3471W : Fin 6 → PInt := rad2W L3471Cert

theorem L3471W_le : ∀ i, (L3471Cert.wq i).toQ ≤ (L3471W i).toQ := rad2W_le _

theorem L3471W_nonneg : ∀ i, 0 ≤ (L3471Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3471Wq i).toQ := by fin_cases i <;> norm_num [L3471Wq, QR.toQ]
  exact h

theorem L3471Shape : L3471Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3471Hlo : ∀ i, ((L3471Lo i).toQ : ℝ) ≤ ((L3471Cq i).toQ : ℝ) := by
  intro i
  have h : (L3471Lo i).toQ ≤ (L3471Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3471Hhi : ∀ i, ((L3471Cq i).toQ : ℝ) ≤ ((L3471Hi i).toQ : ℝ) := by
  intro i
  have h : (L3471Cq i).toQ ≤ (L3471Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3471Hwlo : ∀ i, ((L3471Cq i).toQ : ℝ) - ((L3471Lo i).toQ : ℝ) ≤ ((L3471Wq i).toQ : ℝ) := by
  intro i
  have h : (L3471Cq i).toQ - (L3471Lo i).toQ ≤ (L3471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3471Hwhi : ∀ i, ((L3471Hi i).toQ : ℝ) - ((L3471Cq i).toQ : ℝ) ≤ ((L3471Wq i).toQ : ℝ) := by
  intro i
  have h : (L3471Hi i).toQ - (L3471Cq i).toQ ≤ (L3471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3471Ctx : NLCtx L3471Cert :=
  mkCtx L3471Cert L3471Hlo L3471Hhi L3471Hwlo L3471Hwhi

/-- **The packed terminal accepts `L3471`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3471Term : pCheckTerm L3471W L3471Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3471TermPos : ∀ x ∈ L3471Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3471Ctx) L3471W_le L3471W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3471Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3471Shape pshapes_len)
    L3471Shape hpos hfoldPS L3471Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3471Bank {x : Fin 6 → ℝ} (hx : x ∈ L3471Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3471TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
