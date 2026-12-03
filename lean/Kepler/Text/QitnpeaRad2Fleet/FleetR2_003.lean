/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_003 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0048 -/

def L0048Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0048Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0048Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0048Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0048Cert : NLICert6 := mkRad2Cert L0048Lo L0048Hi L0048Cq L0048Wq

def L0048W : Fin 6 → PInt := rad2W L0048Cert

theorem L0048W_le : ∀ i, (L0048Cert.wq i).toQ ≤ (L0048W i).toQ := rad2W_le _

theorem L0048W_nonneg : ∀ i, 0 ≤ (L0048Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0048Wq i).toQ := by fin_cases i <;> norm_num [L0048Wq, QR.toQ]
  exact h

theorem L0048Shape : L0048Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0048Hlo : ∀ i, ((L0048Lo i).toQ : ℝ) ≤ ((L0048Cq i).toQ : ℝ) := by
  intro i
  have h : (L0048Lo i).toQ ≤ (L0048Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0048Hhi : ∀ i, ((L0048Cq i).toQ : ℝ) ≤ ((L0048Hi i).toQ : ℝ) := by
  intro i
  have h : (L0048Cq i).toQ ≤ (L0048Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0048Hwlo : ∀ i, ((L0048Cq i).toQ : ℝ) - ((L0048Lo i).toQ : ℝ) ≤ ((L0048Wq i).toQ : ℝ) := by
  intro i
  have h : (L0048Cq i).toQ - (L0048Lo i).toQ ≤ (L0048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0048Hwhi : ∀ i, ((L0048Hi i).toQ : ℝ) - ((L0048Cq i).toQ : ℝ) ≤ ((L0048Wq i).toQ : ℝ) := by
  intro i
  have h : (L0048Hi i).toQ - (L0048Cq i).toQ ≤ (L0048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0048Ctx : NLCtx L0048Cert :=
  mkCtx L0048Cert L0048Hlo L0048Hhi L0048Hwlo L0048Hwhi

/-- **The packed terminal accepts `L0048`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0048Term : pCheckTerm L0048W L0048Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0048TermPos : ∀ x ∈ L0048Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0048Ctx) L0048W_le L0048W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0048Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0048Shape pshapes_len)
    L0048Shape hpos hfoldPS L0048Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0048Bank {x : Fin 6 → ℝ} (hx : x ∈ L0048Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0048TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0049 -/

def L0049Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0049Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0049Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0049Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0049Cert : NLICert6 := mkRad2Cert L0049Lo L0049Hi L0049Cq L0049Wq

def L0049W : Fin 6 → PInt := rad2W L0049Cert

theorem L0049W_le : ∀ i, (L0049Cert.wq i).toQ ≤ (L0049W i).toQ := rad2W_le _

theorem L0049W_nonneg : ∀ i, 0 ≤ (L0049Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0049Wq i).toQ := by fin_cases i <;> norm_num [L0049Wq, QR.toQ]
  exact h

theorem L0049Shape : L0049Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0049Hlo : ∀ i, ((L0049Lo i).toQ : ℝ) ≤ ((L0049Cq i).toQ : ℝ) := by
  intro i
  have h : (L0049Lo i).toQ ≤ (L0049Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0049Hhi : ∀ i, ((L0049Cq i).toQ : ℝ) ≤ ((L0049Hi i).toQ : ℝ) := by
  intro i
  have h : (L0049Cq i).toQ ≤ (L0049Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0049Hwlo : ∀ i, ((L0049Cq i).toQ : ℝ) - ((L0049Lo i).toQ : ℝ) ≤ ((L0049Wq i).toQ : ℝ) := by
  intro i
  have h : (L0049Cq i).toQ - (L0049Lo i).toQ ≤ (L0049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0049Hwhi : ∀ i, ((L0049Hi i).toQ : ℝ) - ((L0049Cq i).toQ : ℝ) ≤ ((L0049Wq i).toQ : ℝ) := by
  intro i
  have h : (L0049Hi i).toQ - (L0049Cq i).toQ ≤ (L0049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0049Ctx : NLCtx L0049Cert :=
  mkCtx L0049Cert L0049Hlo L0049Hhi L0049Hwlo L0049Hwhi

/-- **The packed terminal accepts `L0049`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0049Term : pCheckTerm L0049W L0049Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0049TermPos : ∀ x ∈ L0049Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0049Ctx) L0049W_le L0049W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0049Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0049Shape pshapes_len)
    L0049Shape hpos hfoldPS L0049Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0049Bank {x : Fin 6 → ℝ} (hx : x ∈ L0049Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0049TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0050 -/

def L0050Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0050Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0050Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0050Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0050Cert : NLICert6 := mkRad2Cert L0050Lo L0050Hi L0050Cq L0050Wq

def L0050W : Fin 6 → PInt := rad2W L0050Cert

theorem L0050W_le : ∀ i, (L0050Cert.wq i).toQ ≤ (L0050W i).toQ := rad2W_le _

theorem L0050W_nonneg : ∀ i, 0 ≤ (L0050Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0050Wq i).toQ := by fin_cases i <;> norm_num [L0050Wq, QR.toQ]
  exact h

theorem L0050Shape : L0050Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0050Hlo : ∀ i, ((L0050Lo i).toQ : ℝ) ≤ ((L0050Cq i).toQ : ℝ) := by
  intro i
  have h : (L0050Lo i).toQ ≤ (L0050Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0050Hhi : ∀ i, ((L0050Cq i).toQ : ℝ) ≤ ((L0050Hi i).toQ : ℝ) := by
  intro i
  have h : (L0050Cq i).toQ ≤ (L0050Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0050Hwlo : ∀ i, ((L0050Cq i).toQ : ℝ) - ((L0050Lo i).toQ : ℝ) ≤ ((L0050Wq i).toQ : ℝ) := by
  intro i
  have h : (L0050Cq i).toQ - (L0050Lo i).toQ ≤ (L0050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0050Hwhi : ∀ i, ((L0050Hi i).toQ : ℝ) - ((L0050Cq i).toQ : ℝ) ≤ ((L0050Wq i).toQ : ℝ) := by
  intro i
  have h : (L0050Hi i).toQ - (L0050Cq i).toQ ≤ (L0050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0050Ctx : NLCtx L0050Cert :=
  mkCtx L0050Cert L0050Hlo L0050Hhi L0050Hwlo L0050Hwhi

/-- **The packed terminal accepts `L0050`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0050Term : pCheckTerm L0050W L0050Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0050TermPos : ∀ x ∈ L0050Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0050Ctx) L0050W_le L0050W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0050Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0050Shape pshapes_len)
    L0050Shape hpos hfoldPS L0050Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0050Bank {x : Fin 6 → ℝ} (hx : x ∈ L0050Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0050TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0051 -/

def L0051Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0051Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0051Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0051Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0051Cert : NLICert6 := mkRad2Cert L0051Lo L0051Hi L0051Cq L0051Wq

def L0051W : Fin 6 → PInt := rad2W L0051Cert

theorem L0051W_le : ∀ i, (L0051Cert.wq i).toQ ≤ (L0051W i).toQ := rad2W_le _

theorem L0051W_nonneg : ∀ i, 0 ≤ (L0051Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0051Wq i).toQ := by fin_cases i <;> norm_num [L0051Wq, QR.toQ]
  exact h

theorem L0051Shape : L0051Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0051Hlo : ∀ i, ((L0051Lo i).toQ : ℝ) ≤ ((L0051Cq i).toQ : ℝ) := by
  intro i
  have h : (L0051Lo i).toQ ≤ (L0051Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0051Hhi : ∀ i, ((L0051Cq i).toQ : ℝ) ≤ ((L0051Hi i).toQ : ℝ) := by
  intro i
  have h : (L0051Cq i).toQ ≤ (L0051Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0051Hwlo : ∀ i, ((L0051Cq i).toQ : ℝ) - ((L0051Lo i).toQ : ℝ) ≤ ((L0051Wq i).toQ : ℝ) := by
  intro i
  have h : (L0051Cq i).toQ - (L0051Lo i).toQ ≤ (L0051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0051Hwhi : ∀ i, ((L0051Hi i).toQ : ℝ) - ((L0051Cq i).toQ : ℝ) ≤ ((L0051Wq i).toQ : ℝ) := by
  intro i
  have h : (L0051Hi i).toQ - (L0051Cq i).toQ ≤ (L0051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0051Ctx : NLCtx L0051Cert :=
  mkCtx L0051Cert L0051Hlo L0051Hhi L0051Hwlo L0051Hwhi

/-- **The packed terminal accepts `L0051`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0051Term : pCheckTerm L0051W L0051Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0051TermPos : ∀ x ∈ L0051Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0051Ctx) L0051W_le L0051W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0051Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0051Shape pshapes_len)
    L0051Shape hpos hfoldPS L0051Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0051Bank {x : Fin 6 → ℝ} (hx : x ∈ L0051Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0051TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0052 -/

def L0052Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0052Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0052Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0052Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0052Cert : NLICert6 := mkRad2Cert L0052Lo L0052Hi L0052Cq L0052Wq

def L0052W : Fin 6 → PInt := rad2W L0052Cert

theorem L0052W_le : ∀ i, (L0052Cert.wq i).toQ ≤ (L0052W i).toQ := rad2W_le _

theorem L0052W_nonneg : ∀ i, 0 ≤ (L0052Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0052Wq i).toQ := by fin_cases i <;> norm_num [L0052Wq, QR.toQ]
  exact h

theorem L0052Shape : L0052Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0052Hlo : ∀ i, ((L0052Lo i).toQ : ℝ) ≤ ((L0052Cq i).toQ : ℝ) := by
  intro i
  have h : (L0052Lo i).toQ ≤ (L0052Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0052Hhi : ∀ i, ((L0052Cq i).toQ : ℝ) ≤ ((L0052Hi i).toQ : ℝ) := by
  intro i
  have h : (L0052Cq i).toQ ≤ (L0052Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0052Hwlo : ∀ i, ((L0052Cq i).toQ : ℝ) - ((L0052Lo i).toQ : ℝ) ≤ ((L0052Wq i).toQ : ℝ) := by
  intro i
  have h : (L0052Cq i).toQ - (L0052Lo i).toQ ≤ (L0052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0052Hwhi : ∀ i, ((L0052Hi i).toQ : ℝ) - ((L0052Cq i).toQ : ℝ) ≤ ((L0052Wq i).toQ : ℝ) := by
  intro i
  have h : (L0052Hi i).toQ - (L0052Cq i).toQ ≤ (L0052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0052Ctx : NLCtx L0052Cert :=
  mkCtx L0052Cert L0052Hlo L0052Hhi L0052Hwlo L0052Hwhi

/-- **The packed terminal accepts `L0052`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0052Term : pCheckTerm L0052W L0052Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0052TermPos : ∀ x ∈ L0052Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0052Ctx) L0052W_le L0052W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0052Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0052Shape pshapes_len)
    L0052Shape hpos hfoldPS L0052Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0052Bank {x : Fin 6 → ℝ} (hx : x ∈ L0052Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0052TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0053 -/

def L0053Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0053Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0053Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0053Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0053Cert : NLICert6 := mkRad2Cert L0053Lo L0053Hi L0053Cq L0053Wq

def L0053W : Fin 6 → PInt := rad2W L0053Cert

theorem L0053W_le : ∀ i, (L0053Cert.wq i).toQ ≤ (L0053W i).toQ := rad2W_le _

theorem L0053W_nonneg : ∀ i, 0 ≤ (L0053Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0053Wq i).toQ := by fin_cases i <;> norm_num [L0053Wq, QR.toQ]
  exact h

theorem L0053Shape : L0053Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0053Hlo : ∀ i, ((L0053Lo i).toQ : ℝ) ≤ ((L0053Cq i).toQ : ℝ) := by
  intro i
  have h : (L0053Lo i).toQ ≤ (L0053Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0053Hhi : ∀ i, ((L0053Cq i).toQ : ℝ) ≤ ((L0053Hi i).toQ : ℝ) := by
  intro i
  have h : (L0053Cq i).toQ ≤ (L0053Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0053Hwlo : ∀ i, ((L0053Cq i).toQ : ℝ) - ((L0053Lo i).toQ : ℝ) ≤ ((L0053Wq i).toQ : ℝ) := by
  intro i
  have h : (L0053Cq i).toQ - (L0053Lo i).toQ ≤ (L0053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0053Hwhi : ∀ i, ((L0053Hi i).toQ : ℝ) - ((L0053Cq i).toQ : ℝ) ≤ ((L0053Wq i).toQ : ℝ) := by
  intro i
  have h : (L0053Hi i).toQ - (L0053Cq i).toQ ≤ (L0053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0053Ctx : NLCtx L0053Cert :=
  mkCtx L0053Cert L0053Hlo L0053Hhi L0053Hwlo L0053Hwhi

/-- **The packed terminal accepts `L0053`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0053Term : pCheckTerm L0053W L0053Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0053TermPos : ∀ x ∈ L0053Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0053Ctx) L0053W_le L0053W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0053Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0053Shape pshapes_len)
    L0053Shape hpos hfoldPS L0053Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0053Bank {x : Fin 6 → ℝ} (hx : x ∈ L0053Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0053TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0054 -/

def L0054Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0054Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0054Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0054Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0054Cert : NLICert6 := mkRad2Cert L0054Lo L0054Hi L0054Cq L0054Wq

def L0054W : Fin 6 → PInt := rad2W L0054Cert

theorem L0054W_le : ∀ i, (L0054Cert.wq i).toQ ≤ (L0054W i).toQ := rad2W_le _

theorem L0054W_nonneg : ∀ i, 0 ≤ (L0054Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0054Wq i).toQ := by fin_cases i <;> norm_num [L0054Wq, QR.toQ]
  exact h

theorem L0054Shape : L0054Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0054Hlo : ∀ i, ((L0054Lo i).toQ : ℝ) ≤ ((L0054Cq i).toQ : ℝ) := by
  intro i
  have h : (L0054Lo i).toQ ≤ (L0054Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0054Hhi : ∀ i, ((L0054Cq i).toQ : ℝ) ≤ ((L0054Hi i).toQ : ℝ) := by
  intro i
  have h : (L0054Cq i).toQ ≤ (L0054Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0054Hwlo : ∀ i, ((L0054Cq i).toQ : ℝ) - ((L0054Lo i).toQ : ℝ) ≤ ((L0054Wq i).toQ : ℝ) := by
  intro i
  have h : (L0054Cq i).toQ - (L0054Lo i).toQ ≤ (L0054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0054Hwhi : ∀ i, ((L0054Hi i).toQ : ℝ) - ((L0054Cq i).toQ : ℝ) ≤ ((L0054Wq i).toQ : ℝ) := by
  intro i
  have h : (L0054Hi i).toQ - (L0054Cq i).toQ ≤ (L0054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0054Ctx : NLCtx L0054Cert :=
  mkCtx L0054Cert L0054Hlo L0054Hhi L0054Hwlo L0054Hwhi

/-- **The packed terminal accepts `L0054`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0054Term : pCheckTerm L0054W L0054Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0054TermPos : ∀ x ∈ L0054Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0054Ctx) L0054W_le L0054W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0054Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0054Shape pshapes_len)
    L0054Shape hpos hfoldPS L0054Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0054Bank {x : Fin 6 → ℝ} (hx : x ∈ L0054Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0054TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0055 -/

def L0055Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0055Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0055Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0055Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0055Cert : NLICert6 := mkRad2Cert L0055Lo L0055Hi L0055Cq L0055Wq

def L0055W : Fin 6 → PInt := rad2W L0055Cert

theorem L0055W_le : ∀ i, (L0055Cert.wq i).toQ ≤ (L0055W i).toQ := rad2W_le _

theorem L0055W_nonneg : ∀ i, 0 ≤ (L0055Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0055Wq i).toQ := by fin_cases i <;> norm_num [L0055Wq, QR.toQ]
  exact h

theorem L0055Shape : L0055Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0055Hlo : ∀ i, ((L0055Lo i).toQ : ℝ) ≤ ((L0055Cq i).toQ : ℝ) := by
  intro i
  have h : (L0055Lo i).toQ ≤ (L0055Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0055Hhi : ∀ i, ((L0055Cq i).toQ : ℝ) ≤ ((L0055Hi i).toQ : ℝ) := by
  intro i
  have h : (L0055Cq i).toQ ≤ (L0055Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0055Hwlo : ∀ i, ((L0055Cq i).toQ : ℝ) - ((L0055Lo i).toQ : ℝ) ≤ ((L0055Wq i).toQ : ℝ) := by
  intro i
  have h : (L0055Cq i).toQ - (L0055Lo i).toQ ≤ (L0055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0055Hwhi : ∀ i, ((L0055Hi i).toQ : ℝ) - ((L0055Cq i).toQ : ℝ) ≤ ((L0055Wq i).toQ : ℝ) := by
  intro i
  have h : (L0055Hi i).toQ - (L0055Cq i).toQ ≤ (L0055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0055Ctx : NLCtx L0055Cert :=
  mkCtx L0055Cert L0055Hlo L0055Hhi L0055Hwlo L0055Hwhi

/-- **The packed terminal accepts `L0055`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0055Term : pCheckTerm L0055W L0055Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0055TermPos : ∀ x ∈ L0055Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0055Ctx) L0055W_le L0055W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0055Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0055Shape pshapes_len)
    L0055Shape hpos hfoldPS L0055Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0055Bank {x : Fin 6 → ℝ} (hx : x ∈ L0055Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0055TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0056 -/

def L0056Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0056Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0056Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0056Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0056Cert : NLICert6 := mkRad2Cert L0056Lo L0056Hi L0056Cq L0056Wq

def L0056W : Fin 6 → PInt := rad2W L0056Cert

theorem L0056W_le : ∀ i, (L0056Cert.wq i).toQ ≤ (L0056W i).toQ := rad2W_le _

theorem L0056W_nonneg : ∀ i, 0 ≤ (L0056Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0056Wq i).toQ := by fin_cases i <;> norm_num [L0056Wq, QR.toQ]
  exact h

theorem L0056Shape : L0056Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0056Hlo : ∀ i, ((L0056Lo i).toQ : ℝ) ≤ ((L0056Cq i).toQ : ℝ) := by
  intro i
  have h : (L0056Lo i).toQ ≤ (L0056Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0056Hhi : ∀ i, ((L0056Cq i).toQ : ℝ) ≤ ((L0056Hi i).toQ : ℝ) := by
  intro i
  have h : (L0056Cq i).toQ ≤ (L0056Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0056Hwlo : ∀ i, ((L0056Cq i).toQ : ℝ) - ((L0056Lo i).toQ : ℝ) ≤ ((L0056Wq i).toQ : ℝ) := by
  intro i
  have h : (L0056Cq i).toQ - (L0056Lo i).toQ ≤ (L0056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0056Hwhi : ∀ i, ((L0056Hi i).toQ : ℝ) - ((L0056Cq i).toQ : ℝ) ≤ ((L0056Wq i).toQ : ℝ) := by
  intro i
  have h : (L0056Hi i).toQ - (L0056Cq i).toQ ≤ (L0056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0056Ctx : NLCtx L0056Cert :=
  mkCtx L0056Cert L0056Hlo L0056Hhi L0056Hwlo L0056Hwhi

/-- **The packed terminal accepts `L0056`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0056Term : pCheckTerm L0056W L0056Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0056TermPos : ∀ x ∈ L0056Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0056Ctx) L0056W_le L0056W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0056Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0056Shape pshapes_len)
    L0056Shape hpos hfoldPS L0056Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0056Bank {x : Fin 6 → ℝ} (hx : x ∈ L0056Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0056TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0057 -/

def L0057Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0057Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0057Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0057Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0057Cert : NLICert6 := mkRad2Cert L0057Lo L0057Hi L0057Cq L0057Wq

def L0057W : Fin 6 → PInt := rad2W L0057Cert

theorem L0057W_le : ∀ i, (L0057Cert.wq i).toQ ≤ (L0057W i).toQ := rad2W_le _

theorem L0057W_nonneg : ∀ i, 0 ≤ (L0057Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0057Wq i).toQ := by fin_cases i <;> norm_num [L0057Wq, QR.toQ]
  exact h

theorem L0057Shape : L0057Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0057Hlo : ∀ i, ((L0057Lo i).toQ : ℝ) ≤ ((L0057Cq i).toQ : ℝ) := by
  intro i
  have h : (L0057Lo i).toQ ≤ (L0057Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0057Hhi : ∀ i, ((L0057Cq i).toQ : ℝ) ≤ ((L0057Hi i).toQ : ℝ) := by
  intro i
  have h : (L0057Cq i).toQ ≤ (L0057Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0057Hwlo : ∀ i, ((L0057Cq i).toQ : ℝ) - ((L0057Lo i).toQ : ℝ) ≤ ((L0057Wq i).toQ : ℝ) := by
  intro i
  have h : (L0057Cq i).toQ - (L0057Lo i).toQ ≤ (L0057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0057Hwhi : ∀ i, ((L0057Hi i).toQ : ℝ) - ((L0057Cq i).toQ : ℝ) ≤ ((L0057Wq i).toQ : ℝ) := by
  intro i
  have h : (L0057Hi i).toQ - (L0057Cq i).toQ ≤ (L0057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0057Ctx : NLCtx L0057Cert :=
  mkCtx L0057Cert L0057Hlo L0057Hhi L0057Hwlo L0057Hwhi

/-- **The packed terminal accepts `L0057`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0057Term : pCheckTerm L0057W L0057Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0057TermPos : ∀ x ∈ L0057Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0057Ctx) L0057W_le L0057W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0057Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0057Shape pshapes_len)
    L0057Shape hpos hfoldPS L0057Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0057Bank {x : Fin 6 → ℝ} (hx : x ∈ L0057Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0057TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0058 -/

def L0058Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0058Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0058Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0058Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0058Cert : NLICert6 := mkRad2Cert L0058Lo L0058Hi L0058Cq L0058Wq

def L0058W : Fin 6 → PInt := rad2W L0058Cert

theorem L0058W_le : ∀ i, (L0058Cert.wq i).toQ ≤ (L0058W i).toQ := rad2W_le _

theorem L0058W_nonneg : ∀ i, 0 ≤ (L0058Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0058Wq i).toQ := by fin_cases i <;> norm_num [L0058Wq, QR.toQ]
  exact h

theorem L0058Shape : L0058Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0058Hlo : ∀ i, ((L0058Lo i).toQ : ℝ) ≤ ((L0058Cq i).toQ : ℝ) := by
  intro i
  have h : (L0058Lo i).toQ ≤ (L0058Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0058Hhi : ∀ i, ((L0058Cq i).toQ : ℝ) ≤ ((L0058Hi i).toQ : ℝ) := by
  intro i
  have h : (L0058Cq i).toQ ≤ (L0058Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0058Hwlo : ∀ i, ((L0058Cq i).toQ : ℝ) - ((L0058Lo i).toQ : ℝ) ≤ ((L0058Wq i).toQ : ℝ) := by
  intro i
  have h : (L0058Cq i).toQ - (L0058Lo i).toQ ≤ (L0058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0058Hwhi : ∀ i, ((L0058Hi i).toQ : ℝ) - ((L0058Cq i).toQ : ℝ) ≤ ((L0058Wq i).toQ : ℝ) := by
  intro i
  have h : (L0058Hi i).toQ - (L0058Cq i).toQ ≤ (L0058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0058Ctx : NLCtx L0058Cert :=
  mkCtx L0058Cert L0058Hlo L0058Hhi L0058Hwlo L0058Hwhi

/-- **The packed terminal accepts `L0058`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0058Term : pCheckTerm L0058W L0058Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0058TermPos : ∀ x ∈ L0058Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0058Ctx) L0058W_le L0058W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0058Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0058Shape pshapes_len)
    L0058Shape hpos hfoldPS L0058Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0058Bank {x : Fin 6 → ℝ} (hx : x ∈ L0058Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0058TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0059 -/

def L0059Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0059Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0059Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0059Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0059Cert : NLICert6 := mkRad2Cert L0059Lo L0059Hi L0059Cq L0059Wq

def L0059W : Fin 6 → PInt := rad2W L0059Cert

theorem L0059W_le : ∀ i, (L0059Cert.wq i).toQ ≤ (L0059W i).toQ := rad2W_le _

theorem L0059W_nonneg : ∀ i, 0 ≤ (L0059Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0059Wq i).toQ := by fin_cases i <;> norm_num [L0059Wq, QR.toQ]
  exact h

theorem L0059Shape : L0059Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0059Hlo : ∀ i, ((L0059Lo i).toQ : ℝ) ≤ ((L0059Cq i).toQ : ℝ) := by
  intro i
  have h : (L0059Lo i).toQ ≤ (L0059Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0059Hhi : ∀ i, ((L0059Cq i).toQ : ℝ) ≤ ((L0059Hi i).toQ : ℝ) := by
  intro i
  have h : (L0059Cq i).toQ ≤ (L0059Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0059Hwlo : ∀ i, ((L0059Cq i).toQ : ℝ) - ((L0059Lo i).toQ : ℝ) ≤ ((L0059Wq i).toQ : ℝ) := by
  intro i
  have h : (L0059Cq i).toQ - (L0059Lo i).toQ ≤ (L0059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0059Hwhi : ∀ i, ((L0059Hi i).toQ : ℝ) - ((L0059Cq i).toQ : ℝ) ≤ ((L0059Wq i).toQ : ℝ) := by
  intro i
  have h : (L0059Hi i).toQ - (L0059Cq i).toQ ≤ (L0059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0059Ctx : NLCtx L0059Cert :=
  mkCtx L0059Cert L0059Hlo L0059Hhi L0059Hwlo L0059Hwhi

/-- **The packed terminal accepts `L0059`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0059Term : pCheckTerm L0059W L0059Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0059TermPos : ∀ x ∈ L0059Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0059Ctx) L0059W_le L0059W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0059Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0059Shape pshapes_len)
    L0059Shape hpos hfoldPS L0059Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0059Bank {x : Fin 6 → ℝ} (hx : x ∈ L0059Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0059TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0060 -/

def L0060Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0060Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0060Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0060Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0060Cert : NLICert6 := mkRad2Cert L0060Lo L0060Hi L0060Cq L0060Wq

def L0060W : Fin 6 → PInt := rad2W L0060Cert

theorem L0060W_le : ∀ i, (L0060Cert.wq i).toQ ≤ (L0060W i).toQ := rad2W_le _

theorem L0060W_nonneg : ∀ i, 0 ≤ (L0060Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0060Wq i).toQ := by fin_cases i <;> norm_num [L0060Wq, QR.toQ]
  exact h

theorem L0060Shape : L0060Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0060Hlo : ∀ i, ((L0060Lo i).toQ : ℝ) ≤ ((L0060Cq i).toQ : ℝ) := by
  intro i
  have h : (L0060Lo i).toQ ≤ (L0060Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0060Hhi : ∀ i, ((L0060Cq i).toQ : ℝ) ≤ ((L0060Hi i).toQ : ℝ) := by
  intro i
  have h : (L0060Cq i).toQ ≤ (L0060Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0060Hwlo : ∀ i, ((L0060Cq i).toQ : ℝ) - ((L0060Lo i).toQ : ℝ) ≤ ((L0060Wq i).toQ : ℝ) := by
  intro i
  have h : (L0060Cq i).toQ - (L0060Lo i).toQ ≤ (L0060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0060Hwhi : ∀ i, ((L0060Hi i).toQ : ℝ) - ((L0060Cq i).toQ : ℝ) ≤ ((L0060Wq i).toQ : ℝ) := by
  intro i
  have h : (L0060Hi i).toQ - (L0060Cq i).toQ ≤ (L0060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0060Ctx : NLCtx L0060Cert :=
  mkCtx L0060Cert L0060Hlo L0060Hhi L0060Hwlo L0060Hwhi

/-- **The packed terminal accepts `L0060`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0060Term : pCheckTerm L0060W L0060Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0060TermPos : ∀ x ∈ L0060Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0060Ctx) L0060W_le L0060W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0060Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0060Shape pshapes_len)
    L0060Shape hpos hfoldPS L0060Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0060Bank {x : Fin 6 → ℝ} (hx : x ∈ L0060Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0060TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0061 -/

def L0061Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0061Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0061Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0061Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0061Cert : NLICert6 := mkRad2Cert L0061Lo L0061Hi L0061Cq L0061Wq

def L0061W : Fin 6 → PInt := rad2W L0061Cert

theorem L0061W_le : ∀ i, (L0061Cert.wq i).toQ ≤ (L0061W i).toQ := rad2W_le _

theorem L0061W_nonneg : ∀ i, 0 ≤ (L0061Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0061Wq i).toQ := by fin_cases i <;> norm_num [L0061Wq, QR.toQ]
  exact h

theorem L0061Shape : L0061Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0061Hlo : ∀ i, ((L0061Lo i).toQ : ℝ) ≤ ((L0061Cq i).toQ : ℝ) := by
  intro i
  have h : (L0061Lo i).toQ ≤ (L0061Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0061Hhi : ∀ i, ((L0061Cq i).toQ : ℝ) ≤ ((L0061Hi i).toQ : ℝ) := by
  intro i
  have h : (L0061Cq i).toQ ≤ (L0061Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0061Hwlo : ∀ i, ((L0061Cq i).toQ : ℝ) - ((L0061Lo i).toQ : ℝ) ≤ ((L0061Wq i).toQ : ℝ) := by
  intro i
  have h : (L0061Cq i).toQ - (L0061Lo i).toQ ≤ (L0061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0061Hwhi : ∀ i, ((L0061Hi i).toQ : ℝ) - ((L0061Cq i).toQ : ℝ) ≤ ((L0061Wq i).toQ : ℝ) := by
  intro i
  have h : (L0061Hi i).toQ - (L0061Cq i).toQ ≤ (L0061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0061Ctx : NLCtx L0061Cert :=
  mkCtx L0061Cert L0061Hlo L0061Hhi L0061Hwlo L0061Hwhi

/-- **The packed terminal accepts `L0061`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0061Term : pCheckTerm L0061W L0061Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0061TermPos : ∀ x ∈ L0061Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0061Ctx) L0061W_le L0061W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0061Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0061Shape pshapes_len)
    L0061Shape hpos hfoldPS L0061Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0061Bank {x : Fin 6 → ℝ} (hx : x ∈ L0061Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0061TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0062 -/

def L0062Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0062Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0062Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0062Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0062Cert : NLICert6 := mkRad2Cert L0062Lo L0062Hi L0062Cq L0062Wq

def L0062W : Fin 6 → PInt := rad2W L0062Cert

theorem L0062W_le : ∀ i, (L0062Cert.wq i).toQ ≤ (L0062W i).toQ := rad2W_le _

theorem L0062W_nonneg : ∀ i, 0 ≤ (L0062Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0062Wq i).toQ := by fin_cases i <;> norm_num [L0062Wq, QR.toQ]
  exact h

theorem L0062Shape : L0062Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0062Hlo : ∀ i, ((L0062Lo i).toQ : ℝ) ≤ ((L0062Cq i).toQ : ℝ) := by
  intro i
  have h : (L0062Lo i).toQ ≤ (L0062Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0062Hhi : ∀ i, ((L0062Cq i).toQ : ℝ) ≤ ((L0062Hi i).toQ : ℝ) := by
  intro i
  have h : (L0062Cq i).toQ ≤ (L0062Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0062Hwlo : ∀ i, ((L0062Cq i).toQ : ℝ) - ((L0062Lo i).toQ : ℝ) ≤ ((L0062Wq i).toQ : ℝ) := by
  intro i
  have h : (L0062Cq i).toQ - (L0062Lo i).toQ ≤ (L0062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0062Hwhi : ∀ i, ((L0062Hi i).toQ : ℝ) - ((L0062Cq i).toQ : ℝ) ≤ ((L0062Wq i).toQ : ℝ) := by
  intro i
  have h : (L0062Hi i).toQ - (L0062Cq i).toQ ≤ (L0062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0062Ctx : NLCtx L0062Cert :=
  mkCtx L0062Cert L0062Hlo L0062Hhi L0062Hwlo L0062Hwhi

/-- **The packed terminal accepts `L0062`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0062Term : pCheckTerm L0062W L0062Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0062TermPos : ∀ x ∈ L0062Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0062Ctx) L0062W_le L0062W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0062Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0062Shape pshapes_len)
    L0062Shape hpos hfoldPS L0062Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0062Bank {x : Fin 6 → ℝ} (hx : x ∈ L0062Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0062TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0063 -/

def L0063Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0063Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0063Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0063Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0063Cert : NLICert6 := mkRad2Cert L0063Lo L0063Hi L0063Cq L0063Wq

def L0063W : Fin 6 → PInt := rad2W L0063Cert

theorem L0063W_le : ∀ i, (L0063Cert.wq i).toQ ≤ (L0063W i).toQ := rad2W_le _

theorem L0063W_nonneg : ∀ i, 0 ≤ (L0063Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0063Wq i).toQ := by fin_cases i <;> norm_num [L0063Wq, QR.toQ]
  exact h

theorem L0063Shape : L0063Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0063Hlo : ∀ i, ((L0063Lo i).toQ : ℝ) ≤ ((L0063Cq i).toQ : ℝ) := by
  intro i
  have h : (L0063Lo i).toQ ≤ (L0063Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0063Hhi : ∀ i, ((L0063Cq i).toQ : ℝ) ≤ ((L0063Hi i).toQ : ℝ) := by
  intro i
  have h : (L0063Cq i).toQ ≤ (L0063Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0063Hwlo : ∀ i, ((L0063Cq i).toQ : ℝ) - ((L0063Lo i).toQ : ℝ) ≤ ((L0063Wq i).toQ : ℝ) := by
  intro i
  have h : (L0063Cq i).toQ - (L0063Lo i).toQ ≤ (L0063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0063Hwhi : ∀ i, ((L0063Hi i).toQ : ℝ) - ((L0063Cq i).toQ : ℝ) ≤ ((L0063Wq i).toQ : ℝ) := by
  intro i
  have h : (L0063Hi i).toQ - (L0063Cq i).toQ ≤ (L0063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0063Ctx : NLCtx L0063Cert :=
  mkCtx L0063Cert L0063Hlo L0063Hhi L0063Hwlo L0063Hwhi

/-- **The packed terminal accepts `L0063`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0063Term : pCheckTerm L0063W L0063Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0063TermPos : ∀ x ∈ L0063Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0063Ctx) L0063W_le L0063W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0063Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0063Shape pshapes_len)
    L0063Shape hpos hfoldPS L0063Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0063Bank {x : Fin 6 → ℝ} (hx : x ∈ L0063Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0063TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
