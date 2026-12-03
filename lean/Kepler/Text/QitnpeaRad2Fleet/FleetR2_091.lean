/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_091 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1456 -/

def L1456Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1456Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1456Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1456Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1456Cert : NLICert6 := mkRad2Cert L1456Lo L1456Hi L1456Cq L1456Wq

def L1456W : Fin 6 → PInt := rad2W L1456Cert

theorem L1456W_le : ∀ i, (L1456Cert.wq i).toQ ≤ (L1456W i).toQ := rad2W_le _

theorem L1456W_nonneg : ∀ i, 0 ≤ (L1456Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1456Wq i).toQ := by fin_cases i <;> norm_num [L1456Wq, QR.toQ]
  exact h

theorem L1456Shape : L1456Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1456Hlo : ∀ i, ((L1456Lo i).toQ : ℝ) ≤ ((L1456Cq i).toQ : ℝ) := by
  intro i
  have h : (L1456Lo i).toQ ≤ (L1456Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1456Hhi : ∀ i, ((L1456Cq i).toQ : ℝ) ≤ ((L1456Hi i).toQ : ℝ) := by
  intro i
  have h : (L1456Cq i).toQ ≤ (L1456Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1456Hwlo : ∀ i, ((L1456Cq i).toQ : ℝ) - ((L1456Lo i).toQ : ℝ) ≤ ((L1456Wq i).toQ : ℝ) := by
  intro i
  have h : (L1456Cq i).toQ - (L1456Lo i).toQ ≤ (L1456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1456Hwhi : ∀ i, ((L1456Hi i).toQ : ℝ) - ((L1456Cq i).toQ : ℝ) ≤ ((L1456Wq i).toQ : ℝ) := by
  intro i
  have h : (L1456Hi i).toQ - (L1456Cq i).toQ ≤ (L1456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1456Ctx : NLCtx L1456Cert :=
  mkCtx L1456Cert L1456Hlo L1456Hhi L1456Hwlo L1456Hwhi

/-- **The packed terminal accepts `L1456`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1456Term : pCheckTerm L1456W L1456Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1456TermPos : ∀ x ∈ L1456Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1456Ctx) L1456W_le L1456W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1456Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1456Shape pshapes_len)
    L1456Shape hpos hfoldPS L1456Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1456Bank {x : Fin 6 → ℝ} (hx : x ∈ L1456Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1456TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1457 -/

def L1457Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1457Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1457Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1457Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1457Cert : NLICert6 := mkRad2Cert L1457Lo L1457Hi L1457Cq L1457Wq

def L1457W : Fin 6 → PInt := rad2W L1457Cert

theorem L1457W_le : ∀ i, (L1457Cert.wq i).toQ ≤ (L1457W i).toQ := rad2W_le _

theorem L1457W_nonneg : ∀ i, 0 ≤ (L1457Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1457Wq i).toQ := by fin_cases i <;> norm_num [L1457Wq, QR.toQ]
  exact h

theorem L1457Shape : L1457Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1457Hlo : ∀ i, ((L1457Lo i).toQ : ℝ) ≤ ((L1457Cq i).toQ : ℝ) := by
  intro i
  have h : (L1457Lo i).toQ ≤ (L1457Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1457Hhi : ∀ i, ((L1457Cq i).toQ : ℝ) ≤ ((L1457Hi i).toQ : ℝ) := by
  intro i
  have h : (L1457Cq i).toQ ≤ (L1457Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1457Hwlo : ∀ i, ((L1457Cq i).toQ : ℝ) - ((L1457Lo i).toQ : ℝ) ≤ ((L1457Wq i).toQ : ℝ) := by
  intro i
  have h : (L1457Cq i).toQ - (L1457Lo i).toQ ≤ (L1457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1457Hwhi : ∀ i, ((L1457Hi i).toQ : ℝ) - ((L1457Cq i).toQ : ℝ) ≤ ((L1457Wq i).toQ : ℝ) := by
  intro i
  have h : (L1457Hi i).toQ - (L1457Cq i).toQ ≤ (L1457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1457Ctx : NLCtx L1457Cert :=
  mkCtx L1457Cert L1457Hlo L1457Hhi L1457Hwlo L1457Hwhi

/-- **The packed terminal accepts `L1457`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1457Term : pCheckTerm L1457W L1457Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1457TermPos : ∀ x ∈ L1457Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1457Ctx) L1457W_le L1457W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1457Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1457Shape pshapes_len)
    L1457Shape hpos hfoldPS L1457Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1457Bank {x : Fin 6 → ℝ} (hx : x ∈ L1457Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1457TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1458 -/

def L1458Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1458Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1458Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1458Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1458Cert : NLICert6 := mkRad2Cert L1458Lo L1458Hi L1458Cq L1458Wq

def L1458W : Fin 6 → PInt := rad2W L1458Cert

theorem L1458W_le : ∀ i, (L1458Cert.wq i).toQ ≤ (L1458W i).toQ := rad2W_le _

theorem L1458W_nonneg : ∀ i, 0 ≤ (L1458Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1458Wq i).toQ := by fin_cases i <;> norm_num [L1458Wq, QR.toQ]
  exact h

theorem L1458Shape : L1458Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1458Hlo : ∀ i, ((L1458Lo i).toQ : ℝ) ≤ ((L1458Cq i).toQ : ℝ) := by
  intro i
  have h : (L1458Lo i).toQ ≤ (L1458Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1458Hhi : ∀ i, ((L1458Cq i).toQ : ℝ) ≤ ((L1458Hi i).toQ : ℝ) := by
  intro i
  have h : (L1458Cq i).toQ ≤ (L1458Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1458Hwlo : ∀ i, ((L1458Cq i).toQ : ℝ) - ((L1458Lo i).toQ : ℝ) ≤ ((L1458Wq i).toQ : ℝ) := by
  intro i
  have h : (L1458Cq i).toQ - (L1458Lo i).toQ ≤ (L1458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1458Hwhi : ∀ i, ((L1458Hi i).toQ : ℝ) - ((L1458Cq i).toQ : ℝ) ≤ ((L1458Wq i).toQ : ℝ) := by
  intro i
  have h : (L1458Hi i).toQ - (L1458Cq i).toQ ≤ (L1458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1458Ctx : NLCtx L1458Cert :=
  mkCtx L1458Cert L1458Hlo L1458Hhi L1458Hwlo L1458Hwhi

/-- **The packed terminal accepts `L1458`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1458Term : pCheckTerm L1458W L1458Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1458TermPos : ∀ x ∈ L1458Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1458Ctx) L1458W_le L1458W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1458Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1458Shape pshapes_len)
    L1458Shape hpos hfoldPS L1458Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1458Bank {x : Fin 6 → ℝ} (hx : x ∈ L1458Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1458TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1459 -/

def L1459Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1459Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1459Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1459Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1459Cert : NLICert6 := mkRad2Cert L1459Lo L1459Hi L1459Cq L1459Wq

def L1459W : Fin 6 → PInt := rad2W L1459Cert

theorem L1459W_le : ∀ i, (L1459Cert.wq i).toQ ≤ (L1459W i).toQ := rad2W_le _

theorem L1459W_nonneg : ∀ i, 0 ≤ (L1459Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1459Wq i).toQ := by fin_cases i <;> norm_num [L1459Wq, QR.toQ]
  exact h

theorem L1459Shape : L1459Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1459Hlo : ∀ i, ((L1459Lo i).toQ : ℝ) ≤ ((L1459Cq i).toQ : ℝ) := by
  intro i
  have h : (L1459Lo i).toQ ≤ (L1459Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1459Hhi : ∀ i, ((L1459Cq i).toQ : ℝ) ≤ ((L1459Hi i).toQ : ℝ) := by
  intro i
  have h : (L1459Cq i).toQ ≤ (L1459Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1459Hwlo : ∀ i, ((L1459Cq i).toQ : ℝ) - ((L1459Lo i).toQ : ℝ) ≤ ((L1459Wq i).toQ : ℝ) := by
  intro i
  have h : (L1459Cq i).toQ - (L1459Lo i).toQ ≤ (L1459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1459Hwhi : ∀ i, ((L1459Hi i).toQ : ℝ) - ((L1459Cq i).toQ : ℝ) ≤ ((L1459Wq i).toQ : ℝ) := by
  intro i
  have h : (L1459Hi i).toQ - (L1459Cq i).toQ ≤ (L1459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1459Ctx : NLCtx L1459Cert :=
  mkCtx L1459Cert L1459Hlo L1459Hhi L1459Hwlo L1459Hwhi

/-- **The packed terminal accepts `L1459`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1459Term : pCheckTerm L1459W L1459Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1459TermPos : ∀ x ∈ L1459Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1459Ctx) L1459W_le L1459W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1459Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1459Shape pshapes_len)
    L1459Shape hpos hfoldPS L1459Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1459Bank {x : Fin 6 → ℝ} (hx : x ∈ L1459Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1459TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1460 -/

def L1460Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1460Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1460Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1460Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1460Cert : NLICert6 := mkRad2Cert L1460Lo L1460Hi L1460Cq L1460Wq

def L1460W : Fin 6 → PInt := rad2W L1460Cert

theorem L1460W_le : ∀ i, (L1460Cert.wq i).toQ ≤ (L1460W i).toQ := rad2W_le _

theorem L1460W_nonneg : ∀ i, 0 ≤ (L1460Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1460Wq i).toQ := by fin_cases i <;> norm_num [L1460Wq, QR.toQ]
  exact h

theorem L1460Shape : L1460Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1460Hlo : ∀ i, ((L1460Lo i).toQ : ℝ) ≤ ((L1460Cq i).toQ : ℝ) := by
  intro i
  have h : (L1460Lo i).toQ ≤ (L1460Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1460Hhi : ∀ i, ((L1460Cq i).toQ : ℝ) ≤ ((L1460Hi i).toQ : ℝ) := by
  intro i
  have h : (L1460Cq i).toQ ≤ (L1460Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1460Hwlo : ∀ i, ((L1460Cq i).toQ : ℝ) - ((L1460Lo i).toQ : ℝ) ≤ ((L1460Wq i).toQ : ℝ) := by
  intro i
  have h : (L1460Cq i).toQ - (L1460Lo i).toQ ≤ (L1460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1460Hwhi : ∀ i, ((L1460Hi i).toQ : ℝ) - ((L1460Cq i).toQ : ℝ) ≤ ((L1460Wq i).toQ : ℝ) := by
  intro i
  have h : (L1460Hi i).toQ - (L1460Cq i).toQ ≤ (L1460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1460Ctx : NLCtx L1460Cert :=
  mkCtx L1460Cert L1460Hlo L1460Hhi L1460Hwlo L1460Hwhi

/-- **The packed terminal accepts `L1460`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1460Term : pCheckTerm L1460W L1460Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1460TermPos : ∀ x ∈ L1460Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1460Ctx) L1460W_le L1460W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1460Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1460Shape pshapes_len)
    L1460Shape hpos hfoldPS L1460Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1460Bank {x : Fin 6 → ℝ} (hx : x ∈ L1460Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1460TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1461 -/

def L1461Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1461Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1461Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1461Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1461Cert : NLICert6 := mkRad2Cert L1461Lo L1461Hi L1461Cq L1461Wq

def L1461W : Fin 6 → PInt := rad2W L1461Cert

theorem L1461W_le : ∀ i, (L1461Cert.wq i).toQ ≤ (L1461W i).toQ := rad2W_le _

theorem L1461W_nonneg : ∀ i, 0 ≤ (L1461Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1461Wq i).toQ := by fin_cases i <;> norm_num [L1461Wq, QR.toQ]
  exact h

theorem L1461Shape : L1461Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1461Hlo : ∀ i, ((L1461Lo i).toQ : ℝ) ≤ ((L1461Cq i).toQ : ℝ) := by
  intro i
  have h : (L1461Lo i).toQ ≤ (L1461Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1461Hhi : ∀ i, ((L1461Cq i).toQ : ℝ) ≤ ((L1461Hi i).toQ : ℝ) := by
  intro i
  have h : (L1461Cq i).toQ ≤ (L1461Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1461Hwlo : ∀ i, ((L1461Cq i).toQ : ℝ) - ((L1461Lo i).toQ : ℝ) ≤ ((L1461Wq i).toQ : ℝ) := by
  intro i
  have h : (L1461Cq i).toQ - (L1461Lo i).toQ ≤ (L1461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1461Hwhi : ∀ i, ((L1461Hi i).toQ : ℝ) - ((L1461Cq i).toQ : ℝ) ≤ ((L1461Wq i).toQ : ℝ) := by
  intro i
  have h : (L1461Hi i).toQ - (L1461Cq i).toQ ≤ (L1461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1461Ctx : NLCtx L1461Cert :=
  mkCtx L1461Cert L1461Hlo L1461Hhi L1461Hwlo L1461Hwhi

/-- **The packed terminal accepts `L1461`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1461Term : pCheckTerm L1461W L1461Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1461TermPos : ∀ x ∈ L1461Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1461Ctx) L1461W_le L1461W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1461Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1461Shape pshapes_len)
    L1461Shape hpos hfoldPS L1461Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1461Bank {x : Fin 6 → ℝ} (hx : x ∈ L1461Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1461TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1462 -/

def L1462Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1462Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1462Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1462Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1462Cert : NLICert6 := mkRad2Cert L1462Lo L1462Hi L1462Cq L1462Wq

def L1462W : Fin 6 → PInt := rad2W L1462Cert

theorem L1462W_le : ∀ i, (L1462Cert.wq i).toQ ≤ (L1462W i).toQ := rad2W_le _

theorem L1462W_nonneg : ∀ i, 0 ≤ (L1462Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1462Wq i).toQ := by fin_cases i <;> norm_num [L1462Wq, QR.toQ]
  exact h

theorem L1462Shape : L1462Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1462Hlo : ∀ i, ((L1462Lo i).toQ : ℝ) ≤ ((L1462Cq i).toQ : ℝ) := by
  intro i
  have h : (L1462Lo i).toQ ≤ (L1462Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1462Hhi : ∀ i, ((L1462Cq i).toQ : ℝ) ≤ ((L1462Hi i).toQ : ℝ) := by
  intro i
  have h : (L1462Cq i).toQ ≤ (L1462Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1462Hwlo : ∀ i, ((L1462Cq i).toQ : ℝ) - ((L1462Lo i).toQ : ℝ) ≤ ((L1462Wq i).toQ : ℝ) := by
  intro i
  have h : (L1462Cq i).toQ - (L1462Lo i).toQ ≤ (L1462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1462Hwhi : ∀ i, ((L1462Hi i).toQ : ℝ) - ((L1462Cq i).toQ : ℝ) ≤ ((L1462Wq i).toQ : ℝ) := by
  intro i
  have h : (L1462Hi i).toQ - (L1462Cq i).toQ ≤ (L1462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1462Ctx : NLCtx L1462Cert :=
  mkCtx L1462Cert L1462Hlo L1462Hhi L1462Hwlo L1462Hwhi

/-- **The packed terminal accepts `L1462`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1462Term : pCheckTerm L1462W L1462Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1462TermPos : ∀ x ∈ L1462Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1462Ctx) L1462W_le L1462W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1462Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1462Shape pshapes_len)
    L1462Shape hpos hfoldPS L1462Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1462Bank {x : Fin 6 → ℝ} (hx : x ∈ L1462Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1462TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1463 -/

def L1463Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1463Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1463Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1463Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1463Cert : NLICert6 := mkRad2Cert L1463Lo L1463Hi L1463Cq L1463Wq

def L1463W : Fin 6 → PInt := rad2W L1463Cert

theorem L1463W_le : ∀ i, (L1463Cert.wq i).toQ ≤ (L1463W i).toQ := rad2W_le _

theorem L1463W_nonneg : ∀ i, 0 ≤ (L1463Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1463Wq i).toQ := by fin_cases i <;> norm_num [L1463Wq, QR.toQ]
  exact h

theorem L1463Shape : L1463Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1463Hlo : ∀ i, ((L1463Lo i).toQ : ℝ) ≤ ((L1463Cq i).toQ : ℝ) := by
  intro i
  have h : (L1463Lo i).toQ ≤ (L1463Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1463Hhi : ∀ i, ((L1463Cq i).toQ : ℝ) ≤ ((L1463Hi i).toQ : ℝ) := by
  intro i
  have h : (L1463Cq i).toQ ≤ (L1463Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1463Hwlo : ∀ i, ((L1463Cq i).toQ : ℝ) - ((L1463Lo i).toQ : ℝ) ≤ ((L1463Wq i).toQ : ℝ) := by
  intro i
  have h : (L1463Cq i).toQ - (L1463Lo i).toQ ≤ (L1463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1463Hwhi : ∀ i, ((L1463Hi i).toQ : ℝ) - ((L1463Cq i).toQ : ℝ) ≤ ((L1463Wq i).toQ : ℝ) := by
  intro i
  have h : (L1463Hi i).toQ - (L1463Cq i).toQ ≤ (L1463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1463Ctx : NLCtx L1463Cert :=
  mkCtx L1463Cert L1463Hlo L1463Hhi L1463Hwlo L1463Hwhi

/-- **The packed terminal accepts `L1463`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1463Term : pCheckTerm L1463W L1463Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1463TermPos : ∀ x ∈ L1463Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1463Ctx) L1463W_le L1463W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1463Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1463Shape pshapes_len)
    L1463Shape hpos hfoldPS L1463Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1463Bank {x : Fin 6 → ℝ} (hx : x ∈ L1463Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1463TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1464 -/

def L1464Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1464Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1464Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1464Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1464Cert : NLICert6 := mkRad2Cert L1464Lo L1464Hi L1464Cq L1464Wq

def L1464W : Fin 6 → PInt := rad2W L1464Cert

theorem L1464W_le : ∀ i, (L1464Cert.wq i).toQ ≤ (L1464W i).toQ := rad2W_le _

theorem L1464W_nonneg : ∀ i, 0 ≤ (L1464Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1464Wq i).toQ := by fin_cases i <;> norm_num [L1464Wq, QR.toQ]
  exact h

theorem L1464Shape : L1464Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1464Hlo : ∀ i, ((L1464Lo i).toQ : ℝ) ≤ ((L1464Cq i).toQ : ℝ) := by
  intro i
  have h : (L1464Lo i).toQ ≤ (L1464Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1464Hhi : ∀ i, ((L1464Cq i).toQ : ℝ) ≤ ((L1464Hi i).toQ : ℝ) := by
  intro i
  have h : (L1464Cq i).toQ ≤ (L1464Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1464Hwlo : ∀ i, ((L1464Cq i).toQ : ℝ) - ((L1464Lo i).toQ : ℝ) ≤ ((L1464Wq i).toQ : ℝ) := by
  intro i
  have h : (L1464Cq i).toQ - (L1464Lo i).toQ ≤ (L1464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1464Hwhi : ∀ i, ((L1464Hi i).toQ : ℝ) - ((L1464Cq i).toQ : ℝ) ≤ ((L1464Wq i).toQ : ℝ) := by
  intro i
  have h : (L1464Hi i).toQ - (L1464Cq i).toQ ≤ (L1464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1464Ctx : NLCtx L1464Cert :=
  mkCtx L1464Cert L1464Hlo L1464Hhi L1464Hwlo L1464Hwhi

/-- **The packed terminal accepts `L1464`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1464Term : pCheckTerm L1464W L1464Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1464TermPos : ∀ x ∈ L1464Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1464Ctx) L1464W_le L1464W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1464Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1464Shape pshapes_len)
    L1464Shape hpos hfoldPS L1464Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1464Bank {x : Fin 6 → ℝ} (hx : x ∈ L1464Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1464TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1465 -/

def L1465Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1465Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1465Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1465Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1465Cert : NLICert6 := mkRad2Cert L1465Lo L1465Hi L1465Cq L1465Wq

def L1465W : Fin 6 → PInt := rad2W L1465Cert

theorem L1465W_le : ∀ i, (L1465Cert.wq i).toQ ≤ (L1465W i).toQ := rad2W_le _

theorem L1465W_nonneg : ∀ i, 0 ≤ (L1465Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1465Wq i).toQ := by fin_cases i <;> norm_num [L1465Wq, QR.toQ]
  exact h

theorem L1465Shape : L1465Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1465Hlo : ∀ i, ((L1465Lo i).toQ : ℝ) ≤ ((L1465Cq i).toQ : ℝ) := by
  intro i
  have h : (L1465Lo i).toQ ≤ (L1465Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1465Hhi : ∀ i, ((L1465Cq i).toQ : ℝ) ≤ ((L1465Hi i).toQ : ℝ) := by
  intro i
  have h : (L1465Cq i).toQ ≤ (L1465Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1465Hwlo : ∀ i, ((L1465Cq i).toQ : ℝ) - ((L1465Lo i).toQ : ℝ) ≤ ((L1465Wq i).toQ : ℝ) := by
  intro i
  have h : (L1465Cq i).toQ - (L1465Lo i).toQ ≤ (L1465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1465Hwhi : ∀ i, ((L1465Hi i).toQ : ℝ) - ((L1465Cq i).toQ : ℝ) ≤ ((L1465Wq i).toQ : ℝ) := by
  intro i
  have h : (L1465Hi i).toQ - (L1465Cq i).toQ ≤ (L1465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1465Ctx : NLCtx L1465Cert :=
  mkCtx L1465Cert L1465Hlo L1465Hhi L1465Hwlo L1465Hwhi

/-- **The packed terminal accepts `L1465`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1465Term : pCheckTerm L1465W L1465Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1465TermPos : ∀ x ∈ L1465Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1465Ctx) L1465W_le L1465W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1465Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1465Shape pshapes_len)
    L1465Shape hpos hfoldPS L1465Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1465Bank {x : Fin 6 → ℝ} (hx : x ∈ L1465Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1465TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1466 -/

def L1466Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1466Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1466Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1466Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1466Cert : NLICert6 := mkRad2Cert L1466Lo L1466Hi L1466Cq L1466Wq

def L1466W : Fin 6 → PInt := rad2W L1466Cert

theorem L1466W_le : ∀ i, (L1466Cert.wq i).toQ ≤ (L1466W i).toQ := rad2W_le _

theorem L1466W_nonneg : ∀ i, 0 ≤ (L1466Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1466Wq i).toQ := by fin_cases i <;> norm_num [L1466Wq, QR.toQ]
  exact h

theorem L1466Shape : L1466Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1466Hlo : ∀ i, ((L1466Lo i).toQ : ℝ) ≤ ((L1466Cq i).toQ : ℝ) := by
  intro i
  have h : (L1466Lo i).toQ ≤ (L1466Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1466Hhi : ∀ i, ((L1466Cq i).toQ : ℝ) ≤ ((L1466Hi i).toQ : ℝ) := by
  intro i
  have h : (L1466Cq i).toQ ≤ (L1466Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1466Hwlo : ∀ i, ((L1466Cq i).toQ : ℝ) - ((L1466Lo i).toQ : ℝ) ≤ ((L1466Wq i).toQ : ℝ) := by
  intro i
  have h : (L1466Cq i).toQ - (L1466Lo i).toQ ≤ (L1466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1466Hwhi : ∀ i, ((L1466Hi i).toQ : ℝ) - ((L1466Cq i).toQ : ℝ) ≤ ((L1466Wq i).toQ : ℝ) := by
  intro i
  have h : (L1466Hi i).toQ - (L1466Cq i).toQ ≤ (L1466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1466Ctx : NLCtx L1466Cert :=
  mkCtx L1466Cert L1466Hlo L1466Hhi L1466Hwlo L1466Hwhi

/-- **The packed terminal accepts `L1466`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1466Term : pCheckTerm L1466W L1466Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1466TermPos : ∀ x ∈ L1466Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1466Ctx) L1466W_le L1466W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1466Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1466Shape pshapes_len)
    L1466Shape hpos hfoldPS L1466Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1466Bank {x : Fin 6 → ℝ} (hx : x ∈ L1466Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1466TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1467 -/

def L1467Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1467Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1467Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1467Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1467Cert : NLICert6 := mkRad2Cert L1467Lo L1467Hi L1467Cq L1467Wq

def L1467W : Fin 6 → PInt := rad2W L1467Cert

theorem L1467W_le : ∀ i, (L1467Cert.wq i).toQ ≤ (L1467W i).toQ := rad2W_le _

theorem L1467W_nonneg : ∀ i, 0 ≤ (L1467Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1467Wq i).toQ := by fin_cases i <;> norm_num [L1467Wq, QR.toQ]
  exact h

theorem L1467Shape : L1467Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1467Hlo : ∀ i, ((L1467Lo i).toQ : ℝ) ≤ ((L1467Cq i).toQ : ℝ) := by
  intro i
  have h : (L1467Lo i).toQ ≤ (L1467Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1467Hhi : ∀ i, ((L1467Cq i).toQ : ℝ) ≤ ((L1467Hi i).toQ : ℝ) := by
  intro i
  have h : (L1467Cq i).toQ ≤ (L1467Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1467Hwlo : ∀ i, ((L1467Cq i).toQ : ℝ) - ((L1467Lo i).toQ : ℝ) ≤ ((L1467Wq i).toQ : ℝ) := by
  intro i
  have h : (L1467Cq i).toQ - (L1467Lo i).toQ ≤ (L1467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1467Hwhi : ∀ i, ((L1467Hi i).toQ : ℝ) - ((L1467Cq i).toQ : ℝ) ≤ ((L1467Wq i).toQ : ℝ) := by
  intro i
  have h : (L1467Hi i).toQ - (L1467Cq i).toQ ≤ (L1467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1467Ctx : NLCtx L1467Cert :=
  mkCtx L1467Cert L1467Hlo L1467Hhi L1467Hwlo L1467Hwhi

/-- **The packed terminal accepts `L1467`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1467Term : pCheckTerm L1467W L1467Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1467TermPos : ∀ x ∈ L1467Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1467Ctx) L1467W_le L1467W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1467Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1467Shape pshapes_len)
    L1467Shape hpos hfoldPS L1467Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1467Bank {x : Fin 6 → ℝ} (hx : x ∈ L1467Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1467TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1468 -/

def L1468Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1468Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1468Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1468Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1468Cert : NLICert6 := mkRad2Cert L1468Lo L1468Hi L1468Cq L1468Wq

def L1468W : Fin 6 → PInt := rad2W L1468Cert

theorem L1468W_le : ∀ i, (L1468Cert.wq i).toQ ≤ (L1468W i).toQ := rad2W_le _

theorem L1468W_nonneg : ∀ i, 0 ≤ (L1468Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1468Wq i).toQ := by fin_cases i <;> norm_num [L1468Wq, QR.toQ]
  exact h

theorem L1468Shape : L1468Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1468Hlo : ∀ i, ((L1468Lo i).toQ : ℝ) ≤ ((L1468Cq i).toQ : ℝ) := by
  intro i
  have h : (L1468Lo i).toQ ≤ (L1468Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1468Hhi : ∀ i, ((L1468Cq i).toQ : ℝ) ≤ ((L1468Hi i).toQ : ℝ) := by
  intro i
  have h : (L1468Cq i).toQ ≤ (L1468Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1468Hwlo : ∀ i, ((L1468Cq i).toQ : ℝ) - ((L1468Lo i).toQ : ℝ) ≤ ((L1468Wq i).toQ : ℝ) := by
  intro i
  have h : (L1468Cq i).toQ - (L1468Lo i).toQ ≤ (L1468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1468Hwhi : ∀ i, ((L1468Hi i).toQ : ℝ) - ((L1468Cq i).toQ : ℝ) ≤ ((L1468Wq i).toQ : ℝ) := by
  intro i
  have h : (L1468Hi i).toQ - (L1468Cq i).toQ ≤ (L1468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1468Ctx : NLCtx L1468Cert :=
  mkCtx L1468Cert L1468Hlo L1468Hhi L1468Hwlo L1468Hwhi

/-- **The packed terminal accepts `L1468`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1468Term : pCheckTerm L1468W L1468Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1468TermPos : ∀ x ∈ L1468Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1468Ctx) L1468W_le L1468W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1468Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1468Shape pshapes_len)
    L1468Shape hpos hfoldPS L1468Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1468Bank {x : Fin 6 → ℝ} (hx : x ∈ L1468Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1468TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1469 -/

def L1469Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1469Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1469Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1469Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1469Cert : NLICert6 := mkRad2Cert L1469Lo L1469Hi L1469Cq L1469Wq

def L1469W : Fin 6 → PInt := rad2W L1469Cert

theorem L1469W_le : ∀ i, (L1469Cert.wq i).toQ ≤ (L1469W i).toQ := rad2W_le _

theorem L1469W_nonneg : ∀ i, 0 ≤ (L1469Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1469Wq i).toQ := by fin_cases i <;> norm_num [L1469Wq, QR.toQ]
  exact h

theorem L1469Shape : L1469Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1469Hlo : ∀ i, ((L1469Lo i).toQ : ℝ) ≤ ((L1469Cq i).toQ : ℝ) := by
  intro i
  have h : (L1469Lo i).toQ ≤ (L1469Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1469Hhi : ∀ i, ((L1469Cq i).toQ : ℝ) ≤ ((L1469Hi i).toQ : ℝ) := by
  intro i
  have h : (L1469Cq i).toQ ≤ (L1469Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1469Hwlo : ∀ i, ((L1469Cq i).toQ : ℝ) - ((L1469Lo i).toQ : ℝ) ≤ ((L1469Wq i).toQ : ℝ) := by
  intro i
  have h : (L1469Cq i).toQ - (L1469Lo i).toQ ≤ (L1469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1469Hwhi : ∀ i, ((L1469Hi i).toQ : ℝ) - ((L1469Cq i).toQ : ℝ) ≤ ((L1469Wq i).toQ : ℝ) := by
  intro i
  have h : (L1469Hi i).toQ - (L1469Cq i).toQ ≤ (L1469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1469Ctx : NLCtx L1469Cert :=
  mkCtx L1469Cert L1469Hlo L1469Hhi L1469Hwlo L1469Hwhi

/-- **The packed terminal accepts `L1469`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1469Term : pCheckTerm L1469W L1469Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1469TermPos : ∀ x ∈ L1469Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1469Ctx) L1469W_le L1469W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1469Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1469Shape pshapes_len)
    L1469Shape hpos hfoldPS L1469Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1469Bank {x : Fin 6 → ℝ} (hx : x ∈ L1469Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1469TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1470 -/

def L1470Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1470Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1470Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1470Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1470Cert : NLICert6 := mkRad2Cert L1470Lo L1470Hi L1470Cq L1470Wq

def L1470W : Fin 6 → PInt := rad2W L1470Cert

theorem L1470W_le : ∀ i, (L1470Cert.wq i).toQ ≤ (L1470W i).toQ := rad2W_le _

theorem L1470W_nonneg : ∀ i, 0 ≤ (L1470Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1470Wq i).toQ := by fin_cases i <;> norm_num [L1470Wq, QR.toQ]
  exact h

theorem L1470Shape : L1470Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1470Hlo : ∀ i, ((L1470Lo i).toQ : ℝ) ≤ ((L1470Cq i).toQ : ℝ) := by
  intro i
  have h : (L1470Lo i).toQ ≤ (L1470Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1470Hhi : ∀ i, ((L1470Cq i).toQ : ℝ) ≤ ((L1470Hi i).toQ : ℝ) := by
  intro i
  have h : (L1470Cq i).toQ ≤ (L1470Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1470Hwlo : ∀ i, ((L1470Cq i).toQ : ℝ) - ((L1470Lo i).toQ : ℝ) ≤ ((L1470Wq i).toQ : ℝ) := by
  intro i
  have h : (L1470Cq i).toQ - (L1470Lo i).toQ ≤ (L1470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1470Hwhi : ∀ i, ((L1470Hi i).toQ : ℝ) - ((L1470Cq i).toQ : ℝ) ≤ ((L1470Wq i).toQ : ℝ) := by
  intro i
  have h : (L1470Hi i).toQ - (L1470Cq i).toQ ≤ (L1470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1470Ctx : NLCtx L1470Cert :=
  mkCtx L1470Cert L1470Hlo L1470Hhi L1470Hwlo L1470Hwhi

/-- **The packed terminal accepts `L1470`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1470Term : pCheckTerm L1470W L1470Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1470TermPos : ∀ x ∈ L1470Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1470Ctx) L1470W_le L1470W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1470Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1470Shape pshapes_len)
    L1470Shape hpos hfoldPS L1470Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1470Bank {x : Fin 6 → ℝ} (hx : x ∈ L1470Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1470TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1471 -/

def L1471Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1471Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1471Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1471Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1471Cert : NLICert6 := mkRad2Cert L1471Lo L1471Hi L1471Cq L1471Wq

def L1471W : Fin 6 → PInt := rad2W L1471Cert

theorem L1471W_le : ∀ i, (L1471Cert.wq i).toQ ≤ (L1471W i).toQ := rad2W_le _

theorem L1471W_nonneg : ∀ i, 0 ≤ (L1471Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1471Wq i).toQ := by fin_cases i <;> norm_num [L1471Wq, QR.toQ]
  exact h

theorem L1471Shape : L1471Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1471Hlo : ∀ i, ((L1471Lo i).toQ : ℝ) ≤ ((L1471Cq i).toQ : ℝ) := by
  intro i
  have h : (L1471Lo i).toQ ≤ (L1471Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1471Hhi : ∀ i, ((L1471Cq i).toQ : ℝ) ≤ ((L1471Hi i).toQ : ℝ) := by
  intro i
  have h : (L1471Cq i).toQ ≤ (L1471Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1471Hwlo : ∀ i, ((L1471Cq i).toQ : ℝ) - ((L1471Lo i).toQ : ℝ) ≤ ((L1471Wq i).toQ : ℝ) := by
  intro i
  have h : (L1471Cq i).toQ - (L1471Lo i).toQ ≤ (L1471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1471Hwhi : ∀ i, ((L1471Hi i).toQ : ℝ) - ((L1471Cq i).toQ : ℝ) ≤ ((L1471Wq i).toQ : ℝ) := by
  intro i
  have h : (L1471Hi i).toQ - (L1471Cq i).toQ ≤ (L1471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1471Ctx : NLCtx L1471Cert :=
  mkCtx L1471Cert L1471Hlo L1471Hhi L1471Hwlo L1471Hwhi

/-- **The packed terminal accepts `L1471`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1471Term : pCheckTerm L1471W L1471Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1471TermPos : ∀ x ∈ L1471Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1471Ctx) L1471W_le L1471W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1471Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1471Shape pshapes_len)
    L1471Shape hpos hfoldPS L1471Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1471Bank {x : Fin 6 → ℝ} (hx : x ∈ L1471Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1471TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
