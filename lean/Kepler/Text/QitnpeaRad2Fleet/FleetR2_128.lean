/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_128 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2048 -/

def L2048Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2048Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2048Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2048Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2048Cert : NLICert6 := mkRad2Cert L2048Lo L2048Hi L2048Cq L2048Wq

def L2048W : Fin 6 → PInt := rad2W L2048Cert

theorem L2048W_le : ∀ i, (L2048Cert.wq i).toQ ≤ (L2048W i).toQ := rad2W_le _

theorem L2048W_nonneg : ∀ i, 0 ≤ (L2048Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2048Wq i).toQ := by fin_cases i <;> norm_num [L2048Wq, QR.toQ]
  exact h

theorem L2048Shape : L2048Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2048Hlo : ∀ i, ((L2048Lo i).toQ : ℝ) ≤ ((L2048Cq i).toQ : ℝ) := by
  intro i
  have h : (L2048Lo i).toQ ≤ (L2048Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2048Hhi : ∀ i, ((L2048Cq i).toQ : ℝ) ≤ ((L2048Hi i).toQ : ℝ) := by
  intro i
  have h : (L2048Cq i).toQ ≤ (L2048Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2048Hwlo : ∀ i, ((L2048Cq i).toQ : ℝ) - ((L2048Lo i).toQ : ℝ) ≤ ((L2048Wq i).toQ : ℝ) := by
  intro i
  have h : (L2048Cq i).toQ - (L2048Lo i).toQ ≤ (L2048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2048Hwhi : ∀ i, ((L2048Hi i).toQ : ℝ) - ((L2048Cq i).toQ : ℝ) ≤ ((L2048Wq i).toQ : ℝ) := by
  intro i
  have h : (L2048Hi i).toQ - (L2048Cq i).toQ ≤ (L2048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2048Ctx : NLCtx L2048Cert :=
  mkCtx L2048Cert L2048Hlo L2048Hhi L2048Hwlo L2048Hwhi

/-- **The packed terminal accepts `L2048`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2048Term : pCheckTerm L2048W L2048Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2048TermPos : ∀ x ∈ L2048Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2048Ctx) L2048W_le L2048W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2048Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2048Shape pshapes_len)
    L2048Shape hpos hfoldPS L2048Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2048Bank {x : Fin 6 → ℝ} (hx : x ∈ L2048Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2048TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2049 -/

def L2049Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2049Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2049Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2049Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2049Cert : NLICert6 := mkRad2Cert L2049Lo L2049Hi L2049Cq L2049Wq

def L2049W : Fin 6 → PInt := rad2W L2049Cert

theorem L2049W_le : ∀ i, (L2049Cert.wq i).toQ ≤ (L2049W i).toQ := rad2W_le _

theorem L2049W_nonneg : ∀ i, 0 ≤ (L2049Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2049Wq i).toQ := by fin_cases i <;> norm_num [L2049Wq, QR.toQ]
  exact h

theorem L2049Shape : L2049Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2049Hlo : ∀ i, ((L2049Lo i).toQ : ℝ) ≤ ((L2049Cq i).toQ : ℝ) := by
  intro i
  have h : (L2049Lo i).toQ ≤ (L2049Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2049Hhi : ∀ i, ((L2049Cq i).toQ : ℝ) ≤ ((L2049Hi i).toQ : ℝ) := by
  intro i
  have h : (L2049Cq i).toQ ≤ (L2049Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2049Hwlo : ∀ i, ((L2049Cq i).toQ : ℝ) - ((L2049Lo i).toQ : ℝ) ≤ ((L2049Wq i).toQ : ℝ) := by
  intro i
  have h : (L2049Cq i).toQ - (L2049Lo i).toQ ≤ (L2049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2049Hwhi : ∀ i, ((L2049Hi i).toQ : ℝ) - ((L2049Cq i).toQ : ℝ) ≤ ((L2049Wq i).toQ : ℝ) := by
  intro i
  have h : (L2049Hi i).toQ - (L2049Cq i).toQ ≤ (L2049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2049Ctx : NLCtx L2049Cert :=
  mkCtx L2049Cert L2049Hlo L2049Hhi L2049Hwlo L2049Hwhi

/-- **The packed terminal accepts `L2049`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2049Term : pCheckTerm L2049W L2049Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2049TermPos : ∀ x ∈ L2049Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2049Ctx) L2049W_le L2049W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2049Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2049Shape pshapes_len)
    L2049Shape hpos hfoldPS L2049Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2049Bank {x : Fin 6 → ℝ} (hx : x ∈ L2049Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2049TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2050 -/

def L2050Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2050Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2050Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2050Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2050Cert : NLICert6 := mkRad2Cert L2050Lo L2050Hi L2050Cq L2050Wq

def L2050W : Fin 6 → PInt := rad2W L2050Cert

theorem L2050W_le : ∀ i, (L2050Cert.wq i).toQ ≤ (L2050W i).toQ := rad2W_le _

theorem L2050W_nonneg : ∀ i, 0 ≤ (L2050Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2050Wq i).toQ := by fin_cases i <;> norm_num [L2050Wq, QR.toQ]
  exact h

theorem L2050Shape : L2050Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2050Hlo : ∀ i, ((L2050Lo i).toQ : ℝ) ≤ ((L2050Cq i).toQ : ℝ) := by
  intro i
  have h : (L2050Lo i).toQ ≤ (L2050Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2050Hhi : ∀ i, ((L2050Cq i).toQ : ℝ) ≤ ((L2050Hi i).toQ : ℝ) := by
  intro i
  have h : (L2050Cq i).toQ ≤ (L2050Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2050Hwlo : ∀ i, ((L2050Cq i).toQ : ℝ) - ((L2050Lo i).toQ : ℝ) ≤ ((L2050Wq i).toQ : ℝ) := by
  intro i
  have h : (L2050Cq i).toQ - (L2050Lo i).toQ ≤ (L2050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2050Hwhi : ∀ i, ((L2050Hi i).toQ : ℝ) - ((L2050Cq i).toQ : ℝ) ≤ ((L2050Wq i).toQ : ℝ) := by
  intro i
  have h : (L2050Hi i).toQ - (L2050Cq i).toQ ≤ (L2050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2050Ctx : NLCtx L2050Cert :=
  mkCtx L2050Cert L2050Hlo L2050Hhi L2050Hwlo L2050Hwhi

/-- **The packed terminal accepts `L2050`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2050Term : pCheckTerm L2050W L2050Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2050TermPos : ∀ x ∈ L2050Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2050Ctx) L2050W_le L2050W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2050Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2050Shape pshapes_len)
    L2050Shape hpos hfoldPS L2050Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2050Bank {x : Fin 6 → ℝ} (hx : x ∈ L2050Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2050TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2051 -/

def L2051Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2051Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2051Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2051Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2051Cert : NLICert6 := mkRad2Cert L2051Lo L2051Hi L2051Cq L2051Wq

def L2051W : Fin 6 → PInt := rad2W L2051Cert

theorem L2051W_le : ∀ i, (L2051Cert.wq i).toQ ≤ (L2051W i).toQ := rad2W_le _

theorem L2051W_nonneg : ∀ i, 0 ≤ (L2051Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2051Wq i).toQ := by fin_cases i <;> norm_num [L2051Wq, QR.toQ]
  exact h

theorem L2051Shape : L2051Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2051Hlo : ∀ i, ((L2051Lo i).toQ : ℝ) ≤ ((L2051Cq i).toQ : ℝ) := by
  intro i
  have h : (L2051Lo i).toQ ≤ (L2051Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2051Hhi : ∀ i, ((L2051Cq i).toQ : ℝ) ≤ ((L2051Hi i).toQ : ℝ) := by
  intro i
  have h : (L2051Cq i).toQ ≤ (L2051Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2051Hwlo : ∀ i, ((L2051Cq i).toQ : ℝ) - ((L2051Lo i).toQ : ℝ) ≤ ((L2051Wq i).toQ : ℝ) := by
  intro i
  have h : (L2051Cq i).toQ - (L2051Lo i).toQ ≤ (L2051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2051Hwhi : ∀ i, ((L2051Hi i).toQ : ℝ) - ((L2051Cq i).toQ : ℝ) ≤ ((L2051Wq i).toQ : ℝ) := by
  intro i
  have h : (L2051Hi i).toQ - (L2051Cq i).toQ ≤ (L2051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2051Ctx : NLCtx L2051Cert :=
  mkCtx L2051Cert L2051Hlo L2051Hhi L2051Hwlo L2051Hwhi

/-- **The packed terminal accepts `L2051`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2051Term : pCheckTerm L2051W L2051Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2051TermPos : ∀ x ∈ L2051Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2051Ctx) L2051W_le L2051W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2051Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2051Shape pshapes_len)
    L2051Shape hpos hfoldPS L2051Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2051Bank {x : Fin 6 → ℝ} (hx : x ∈ L2051Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2051TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2052 -/

def L2052Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2052Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2052Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2052Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2052Cert : NLICert6 := mkRad2Cert L2052Lo L2052Hi L2052Cq L2052Wq

def L2052W : Fin 6 → PInt := rad2W L2052Cert

theorem L2052W_le : ∀ i, (L2052Cert.wq i).toQ ≤ (L2052W i).toQ := rad2W_le _

theorem L2052W_nonneg : ∀ i, 0 ≤ (L2052Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2052Wq i).toQ := by fin_cases i <;> norm_num [L2052Wq, QR.toQ]
  exact h

theorem L2052Shape : L2052Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2052Hlo : ∀ i, ((L2052Lo i).toQ : ℝ) ≤ ((L2052Cq i).toQ : ℝ) := by
  intro i
  have h : (L2052Lo i).toQ ≤ (L2052Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2052Hhi : ∀ i, ((L2052Cq i).toQ : ℝ) ≤ ((L2052Hi i).toQ : ℝ) := by
  intro i
  have h : (L2052Cq i).toQ ≤ (L2052Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2052Hwlo : ∀ i, ((L2052Cq i).toQ : ℝ) - ((L2052Lo i).toQ : ℝ) ≤ ((L2052Wq i).toQ : ℝ) := by
  intro i
  have h : (L2052Cq i).toQ - (L2052Lo i).toQ ≤ (L2052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2052Hwhi : ∀ i, ((L2052Hi i).toQ : ℝ) - ((L2052Cq i).toQ : ℝ) ≤ ((L2052Wq i).toQ : ℝ) := by
  intro i
  have h : (L2052Hi i).toQ - (L2052Cq i).toQ ≤ (L2052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2052Ctx : NLCtx L2052Cert :=
  mkCtx L2052Cert L2052Hlo L2052Hhi L2052Hwlo L2052Hwhi

/-- **The packed terminal accepts `L2052`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2052Term : pCheckTerm L2052W L2052Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2052TermPos : ∀ x ∈ L2052Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2052Ctx) L2052W_le L2052W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2052Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2052Shape pshapes_len)
    L2052Shape hpos hfoldPS L2052Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2052Bank {x : Fin 6 → ℝ} (hx : x ∈ L2052Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2052TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2053 -/

def L2053Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2053Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2053Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2053Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2053Cert : NLICert6 := mkRad2Cert L2053Lo L2053Hi L2053Cq L2053Wq

def L2053W : Fin 6 → PInt := rad2W L2053Cert

theorem L2053W_le : ∀ i, (L2053Cert.wq i).toQ ≤ (L2053W i).toQ := rad2W_le _

theorem L2053W_nonneg : ∀ i, 0 ≤ (L2053Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2053Wq i).toQ := by fin_cases i <;> norm_num [L2053Wq, QR.toQ]
  exact h

theorem L2053Shape : L2053Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2053Hlo : ∀ i, ((L2053Lo i).toQ : ℝ) ≤ ((L2053Cq i).toQ : ℝ) := by
  intro i
  have h : (L2053Lo i).toQ ≤ (L2053Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2053Hhi : ∀ i, ((L2053Cq i).toQ : ℝ) ≤ ((L2053Hi i).toQ : ℝ) := by
  intro i
  have h : (L2053Cq i).toQ ≤ (L2053Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2053Hwlo : ∀ i, ((L2053Cq i).toQ : ℝ) - ((L2053Lo i).toQ : ℝ) ≤ ((L2053Wq i).toQ : ℝ) := by
  intro i
  have h : (L2053Cq i).toQ - (L2053Lo i).toQ ≤ (L2053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2053Hwhi : ∀ i, ((L2053Hi i).toQ : ℝ) - ((L2053Cq i).toQ : ℝ) ≤ ((L2053Wq i).toQ : ℝ) := by
  intro i
  have h : (L2053Hi i).toQ - (L2053Cq i).toQ ≤ (L2053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2053Ctx : NLCtx L2053Cert :=
  mkCtx L2053Cert L2053Hlo L2053Hhi L2053Hwlo L2053Hwhi

/-- **The packed terminal accepts `L2053`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2053Term : pCheckTerm L2053W L2053Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2053TermPos : ∀ x ∈ L2053Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2053Ctx) L2053W_le L2053W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2053Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2053Shape pshapes_len)
    L2053Shape hpos hfoldPS L2053Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2053Bank {x : Fin 6 → ℝ} (hx : x ∈ L2053Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2053TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2054 -/

def L2054Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2054Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2054Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2054Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2054Cert : NLICert6 := mkRad2Cert L2054Lo L2054Hi L2054Cq L2054Wq

def L2054W : Fin 6 → PInt := rad2W L2054Cert

theorem L2054W_le : ∀ i, (L2054Cert.wq i).toQ ≤ (L2054W i).toQ := rad2W_le _

theorem L2054W_nonneg : ∀ i, 0 ≤ (L2054Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2054Wq i).toQ := by fin_cases i <;> norm_num [L2054Wq, QR.toQ]
  exact h

theorem L2054Shape : L2054Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2054Hlo : ∀ i, ((L2054Lo i).toQ : ℝ) ≤ ((L2054Cq i).toQ : ℝ) := by
  intro i
  have h : (L2054Lo i).toQ ≤ (L2054Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2054Hhi : ∀ i, ((L2054Cq i).toQ : ℝ) ≤ ((L2054Hi i).toQ : ℝ) := by
  intro i
  have h : (L2054Cq i).toQ ≤ (L2054Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2054Hwlo : ∀ i, ((L2054Cq i).toQ : ℝ) - ((L2054Lo i).toQ : ℝ) ≤ ((L2054Wq i).toQ : ℝ) := by
  intro i
  have h : (L2054Cq i).toQ - (L2054Lo i).toQ ≤ (L2054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2054Hwhi : ∀ i, ((L2054Hi i).toQ : ℝ) - ((L2054Cq i).toQ : ℝ) ≤ ((L2054Wq i).toQ : ℝ) := by
  intro i
  have h : (L2054Hi i).toQ - (L2054Cq i).toQ ≤ (L2054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2054Ctx : NLCtx L2054Cert :=
  mkCtx L2054Cert L2054Hlo L2054Hhi L2054Hwlo L2054Hwhi

/-- **The packed terminal accepts `L2054`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2054Term : pCheckTerm L2054W L2054Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2054TermPos : ∀ x ∈ L2054Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2054Ctx) L2054W_le L2054W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2054Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2054Shape pshapes_len)
    L2054Shape hpos hfoldPS L2054Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2054Bank {x : Fin 6 → ℝ} (hx : x ∈ L2054Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2054TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2055 -/

def L2055Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2055Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2055Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2055Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2055Cert : NLICert6 := mkRad2Cert L2055Lo L2055Hi L2055Cq L2055Wq

def L2055W : Fin 6 → PInt := rad2W L2055Cert

theorem L2055W_le : ∀ i, (L2055Cert.wq i).toQ ≤ (L2055W i).toQ := rad2W_le _

theorem L2055W_nonneg : ∀ i, 0 ≤ (L2055Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2055Wq i).toQ := by fin_cases i <;> norm_num [L2055Wq, QR.toQ]
  exact h

theorem L2055Shape : L2055Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2055Hlo : ∀ i, ((L2055Lo i).toQ : ℝ) ≤ ((L2055Cq i).toQ : ℝ) := by
  intro i
  have h : (L2055Lo i).toQ ≤ (L2055Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2055Hhi : ∀ i, ((L2055Cq i).toQ : ℝ) ≤ ((L2055Hi i).toQ : ℝ) := by
  intro i
  have h : (L2055Cq i).toQ ≤ (L2055Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2055Hwlo : ∀ i, ((L2055Cq i).toQ : ℝ) - ((L2055Lo i).toQ : ℝ) ≤ ((L2055Wq i).toQ : ℝ) := by
  intro i
  have h : (L2055Cq i).toQ - (L2055Lo i).toQ ≤ (L2055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2055Hwhi : ∀ i, ((L2055Hi i).toQ : ℝ) - ((L2055Cq i).toQ : ℝ) ≤ ((L2055Wq i).toQ : ℝ) := by
  intro i
  have h : (L2055Hi i).toQ - (L2055Cq i).toQ ≤ (L2055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2055Ctx : NLCtx L2055Cert :=
  mkCtx L2055Cert L2055Hlo L2055Hhi L2055Hwlo L2055Hwhi

/-- **The packed terminal accepts `L2055`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2055Term : pCheckTerm L2055W L2055Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2055TermPos : ∀ x ∈ L2055Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2055Ctx) L2055W_le L2055W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2055Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2055Shape pshapes_len)
    L2055Shape hpos hfoldPS L2055Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2055Bank {x : Fin 6 → ℝ} (hx : x ∈ L2055Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2055TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2056 -/

def L2056Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2056Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2056Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2056Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2056Cert : NLICert6 := mkRad2Cert L2056Lo L2056Hi L2056Cq L2056Wq

def L2056W : Fin 6 → PInt := rad2W L2056Cert

theorem L2056W_le : ∀ i, (L2056Cert.wq i).toQ ≤ (L2056W i).toQ := rad2W_le _

theorem L2056W_nonneg : ∀ i, 0 ≤ (L2056Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2056Wq i).toQ := by fin_cases i <;> norm_num [L2056Wq, QR.toQ]
  exact h

theorem L2056Shape : L2056Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2056Hlo : ∀ i, ((L2056Lo i).toQ : ℝ) ≤ ((L2056Cq i).toQ : ℝ) := by
  intro i
  have h : (L2056Lo i).toQ ≤ (L2056Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2056Hhi : ∀ i, ((L2056Cq i).toQ : ℝ) ≤ ((L2056Hi i).toQ : ℝ) := by
  intro i
  have h : (L2056Cq i).toQ ≤ (L2056Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2056Hwlo : ∀ i, ((L2056Cq i).toQ : ℝ) - ((L2056Lo i).toQ : ℝ) ≤ ((L2056Wq i).toQ : ℝ) := by
  intro i
  have h : (L2056Cq i).toQ - (L2056Lo i).toQ ≤ (L2056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2056Hwhi : ∀ i, ((L2056Hi i).toQ : ℝ) - ((L2056Cq i).toQ : ℝ) ≤ ((L2056Wq i).toQ : ℝ) := by
  intro i
  have h : (L2056Hi i).toQ - (L2056Cq i).toQ ≤ (L2056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2056Ctx : NLCtx L2056Cert :=
  mkCtx L2056Cert L2056Hlo L2056Hhi L2056Hwlo L2056Hwhi

/-- **The packed terminal accepts `L2056`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2056Term : pCheckTerm L2056W L2056Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2056TermPos : ∀ x ∈ L2056Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2056Ctx) L2056W_le L2056W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2056Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2056Shape pshapes_len)
    L2056Shape hpos hfoldPS L2056Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2056Bank {x : Fin 6 → ℝ} (hx : x ∈ L2056Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2056TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2057 -/

def L2057Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2057Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2057Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2057Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2057Cert : NLICert6 := mkRad2Cert L2057Lo L2057Hi L2057Cq L2057Wq

def L2057W : Fin 6 → PInt := rad2W L2057Cert

theorem L2057W_le : ∀ i, (L2057Cert.wq i).toQ ≤ (L2057W i).toQ := rad2W_le _

theorem L2057W_nonneg : ∀ i, 0 ≤ (L2057Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2057Wq i).toQ := by fin_cases i <;> norm_num [L2057Wq, QR.toQ]
  exact h

theorem L2057Shape : L2057Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2057Hlo : ∀ i, ((L2057Lo i).toQ : ℝ) ≤ ((L2057Cq i).toQ : ℝ) := by
  intro i
  have h : (L2057Lo i).toQ ≤ (L2057Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2057Hhi : ∀ i, ((L2057Cq i).toQ : ℝ) ≤ ((L2057Hi i).toQ : ℝ) := by
  intro i
  have h : (L2057Cq i).toQ ≤ (L2057Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2057Hwlo : ∀ i, ((L2057Cq i).toQ : ℝ) - ((L2057Lo i).toQ : ℝ) ≤ ((L2057Wq i).toQ : ℝ) := by
  intro i
  have h : (L2057Cq i).toQ - (L2057Lo i).toQ ≤ (L2057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2057Hwhi : ∀ i, ((L2057Hi i).toQ : ℝ) - ((L2057Cq i).toQ : ℝ) ≤ ((L2057Wq i).toQ : ℝ) := by
  intro i
  have h : (L2057Hi i).toQ - (L2057Cq i).toQ ≤ (L2057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2057Ctx : NLCtx L2057Cert :=
  mkCtx L2057Cert L2057Hlo L2057Hhi L2057Hwlo L2057Hwhi

/-- **The packed terminal accepts `L2057`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2057Term : pCheckTerm L2057W L2057Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2057TermPos : ∀ x ∈ L2057Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2057Ctx) L2057W_le L2057W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2057Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2057Shape pshapes_len)
    L2057Shape hpos hfoldPS L2057Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2057Bank {x : Fin 6 → ℝ} (hx : x ∈ L2057Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2057TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2058 -/

def L2058Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2058Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2058Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2058Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2058Cert : NLICert6 := mkRad2Cert L2058Lo L2058Hi L2058Cq L2058Wq

def L2058W : Fin 6 → PInt := rad2W L2058Cert

theorem L2058W_le : ∀ i, (L2058Cert.wq i).toQ ≤ (L2058W i).toQ := rad2W_le _

theorem L2058W_nonneg : ∀ i, 0 ≤ (L2058Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2058Wq i).toQ := by fin_cases i <;> norm_num [L2058Wq, QR.toQ]
  exact h

theorem L2058Shape : L2058Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2058Hlo : ∀ i, ((L2058Lo i).toQ : ℝ) ≤ ((L2058Cq i).toQ : ℝ) := by
  intro i
  have h : (L2058Lo i).toQ ≤ (L2058Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2058Hhi : ∀ i, ((L2058Cq i).toQ : ℝ) ≤ ((L2058Hi i).toQ : ℝ) := by
  intro i
  have h : (L2058Cq i).toQ ≤ (L2058Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2058Hwlo : ∀ i, ((L2058Cq i).toQ : ℝ) - ((L2058Lo i).toQ : ℝ) ≤ ((L2058Wq i).toQ : ℝ) := by
  intro i
  have h : (L2058Cq i).toQ - (L2058Lo i).toQ ≤ (L2058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2058Hwhi : ∀ i, ((L2058Hi i).toQ : ℝ) - ((L2058Cq i).toQ : ℝ) ≤ ((L2058Wq i).toQ : ℝ) := by
  intro i
  have h : (L2058Hi i).toQ - (L2058Cq i).toQ ≤ (L2058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2058Ctx : NLCtx L2058Cert :=
  mkCtx L2058Cert L2058Hlo L2058Hhi L2058Hwlo L2058Hwhi

/-- **The packed terminal accepts `L2058`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2058Term : pCheckTerm L2058W L2058Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2058TermPos : ∀ x ∈ L2058Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2058Ctx) L2058W_le L2058W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2058Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2058Shape pshapes_len)
    L2058Shape hpos hfoldPS L2058Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2058Bank {x : Fin 6 → ℝ} (hx : x ∈ L2058Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2058TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2059 -/

def L2059Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2059Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2059Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2059Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2059Cert : NLICert6 := mkRad2Cert L2059Lo L2059Hi L2059Cq L2059Wq

def L2059W : Fin 6 → PInt := rad2W L2059Cert

theorem L2059W_le : ∀ i, (L2059Cert.wq i).toQ ≤ (L2059W i).toQ := rad2W_le _

theorem L2059W_nonneg : ∀ i, 0 ≤ (L2059Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2059Wq i).toQ := by fin_cases i <;> norm_num [L2059Wq, QR.toQ]
  exact h

theorem L2059Shape : L2059Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2059Hlo : ∀ i, ((L2059Lo i).toQ : ℝ) ≤ ((L2059Cq i).toQ : ℝ) := by
  intro i
  have h : (L2059Lo i).toQ ≤ (L2059Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2059Hhi : ∀ i, ((L2059Cq i).toQ : ℝ) ≤ ((L2059Hi i).toQ : ℝ) := by
  intro i
  have h : (L2059Cq i).toQ ≤ (L2059Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2059Hwlo : ∀ i, ((L2059Cq i).toQ : ℝ) - ((L2059Lo i).toQ : ℝ) ≤ ((L2059Wq i).toQ : ℝ) := by
  intro i
  have h : (L2059Cq i).toQ - (L2059Lo i).toQ ≤ (L2059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2059Hwhi : ∀ i, ((L2059Hi i).toQ : ℝ) - ((L2059Cq i).toQ : ℝ) ≤ ((L2059Wq i).toQ : ℝ) := by
  intro i
  have h : (L2059Hi i).toQ - (L2059Cq i).toQ ≤ (L2059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2059Ctx : NLCtx L2059Cert :=
  mkCtx L2059Cert L2059Hlo L2059Hhi L2059Hwlo L2059Hwhi

/-- **The packed terminal accepts `L2059`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2059Term : pCheckTerm L2059W L2059Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2059TermPos : ∀ x ∈ L2059Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2059Ctx) L2059W_le L2059W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2059Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2059Shape pshapes_len)
    L2059Shape hpos hfoldPS L2059Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2059Bank {x : Fin 6 → ℝ} (hx : x ∈ L2059Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2059TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2060 -/

def L2060Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2060Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2060Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2060Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2060Cert : NLICert6 := mkRad2Cert L2060Lo L2060Hi L2060Cq L2060Wq

def L2060W : Fin 6 → PInt := rad2W L2060Cert

theorem L2060W_le : ∀ i, (L2060Cert.wq i).toQ ≤ (L2060W i).toQ := rad2W_le _

theorem L2060W_nonneg : ∀ i, 0 ≤ (L2060Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2060Wq i).toQ := by fin_cases i <;> norm_num [L2060Wq, QR.toQ]
  exact h

theorem L2060Shape : L2060Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2060Hlo : ∀ i, ((L2060Lo i).toQ : ℝ) ≤ ((L2060Cq i).toQ : ℝ) := by
  intro i
  have h : (L2060Lo i).toQ ≤ (L2060Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2060Hhi : ∀ i, ((L2060Cq i).toQ : ℝ) ≤ ((L2060Hi i).toQ : ℝ) := by
  intro i
  have h : (L2060Cq i).toQ ≤ (L2060Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2060Hwlo : ∀ i, ((L2060Cq i).toQ : ℝ) - ((L2060Lo i).toQ : ℝ) ≤ ((L2060Wq i).toQ : ℝ) := by
  intro i
  have h : (L2060Cq i).toQ - (L2060Lo i).toQ ≤ (L2060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2060Hwhi : ∀ i, ((L2060Hi i).toQ : ℝ) - ((L2060Cq i).toQ : ℝ) ≤ ((L2060Wq i).toQ : ℝ) := by
  intro i
  have h : (L2060Hi i).toQ - (L2060Cq i).toQ ≤ (L2060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2060Ctx : NLCtx L2060Cert :=
  mkCtx L2060Cert L2060Hlo L2060Hhi L2060Hwlo L2060Hwhi

/-- **The packed terminal accepts `L2060`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2060Term : pCheckTerm L2060W L2060Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2060TermPos : ∀ x ∈ L2060Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2060Ctx) L2060W_le L2060W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2060Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2060Shape pshapes_len)
    L2060Shape hpos hfoldPS L2060Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2060Bank {x : Fin 6 → ℝ} (hx : x ∈ L2060Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2060TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2061 -/

def L2061Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2061Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2061Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2061Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2061Cert : NLICert6 := mkRad2Cert L2061Lo L2061Hi L2061Cq L2061Wq

def L2061W : Fin 6 → PInt := rad2W L2061Cert

theorem L2061W_le : ∀ i, (L2061Cert.wq i).toQ ≤ (L2061W i).toQ := rad2W_le _

theorem L2061W_nonneg : ∀ i, 0 ≤ (L2061Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2061Wq i).toQ := by fin_cases i <;> norm_num [L2061Wq, QR.toQ]
  exact h

theorem L2061Shape : L2061Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2061Hlo : ∀ i, ((L2061Lo i).toQ : ℝ) ≤ ((L2061Cq i).toQ : ℝ) := by
  intro i
  have h : (L2061Lo i).toQ ≤ (L2061Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2061Hhi : ∀ i, ((L2061Cq i).toQ : ℝ) ≤ ((L2061Hi i).toQ : ℝ) := by
  intro i
  have h : (L2061Cq i).toQ ≤ (L2061Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2061Hwlo : ∀ i, ((L2061Cq i).toQ : ℝ) - ((L2061Lo i).toQ : ℝ) ≤ ((L2061Wq i).toQ : ℝ) := by
  intro i
  have h : (L2061Cq i).toQ - (L2061Lo i).toQ ≤ (L2061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2061Hwhi : ∀ i, ((L2061Hi i).toQ : ℝ) - ((L2061Cq i).toQ : ℝ) ≤ ((L2061Wq i).toQ : ℝ) := by
  intro i
  have h : (L2061Hi i).toQ - (L2061Cq i).toQ ≤ (L2061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2061Ctx : NLCtx L2061Cert :=
  mkCtx L2061Cert L2061Hlo L2061Hhi L2061Hwlo L2061Hwhi

/-- **The packed terminal accepts `L2061`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2061Term : pCheckTerm L2061W L2061Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2061TermPos : ∀ x ∈ L2061Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2061Ctx) L2061W_le L2061W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2061Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2061Shape pshapes_len)
    L2061Shape hpos hfoldPS L2061Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2061Bank {x : Fin 6 → ℝ} (hx : x ∈ L2061Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2061TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2062 -/

def L2062Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2062Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2062Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2062Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2062Cert : NLICert6 := mkRad2Cert L2062Lo L2062Hi L2062Cq L2062Wq

def L2062W : Fin 6 → PInt := rad2W L2062Cert

theorem L2062W_le : ∀ i, (L2062Cert.wq i).toQ ≤ (L2062W i).toQ := rad2W_le _

theorem L2062W_nonneg : ∀ i, 0 ≤ (L2062Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2062Wq i).toQ := by fin_cases i <;> norm_num [L2062Wq, QR.toQ]
  exact h

theorem L2062Shape : L2062Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2062Hlo : ∀ i, ((L2062Lo i).toQ : ℝ) ≤ ((L2062Cq i).toQ : ℝ) := by
  intro i
  have h : (L2062Lo i).toQ ≤ (L2062Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2062Hhi : ∀ i, ((L2062Cq i).toQ : ℝ) ≤ ((L2062Hi i).toQ : ℝ) := by
  intro i
  have h : (L2062Cq i).toQ ≤ (L2062Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2062Hwlo : ∀ i, ((L2062Cq i).toQ : ℝ) - ((L2062Lo i).toQ : ℝ) ≤ ((L2062Wq i).toQ : ℝ) := by
  intro i
  have h : (L2062Cq i).toQ - (L2062Lo i).toQ ≤ (L2062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2062Hwhi : ∀ i, ((L2062Hi i).toQ : ℝ) - ((L2062Cq i).toQ : ℝ) ≤ ((L2062Wq i).toQ : ℝ) := by
  intro i
  have h : (L2062Hi i).toQ - (L2062Cq i).toQ ≤ (L2062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2062Ctx : NLCtx L2062Cert :=
  mkCtx L2062Cert L2062Hlo L2062Hhi L2062Hwlo L2062Hwhi

/-- **The packed terminal accepts `L2062`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2062Term : pCheckTerm L2062W L2062Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2062TermPos : ∀ x ∈ L2062Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2062Ctx) L2062W_le L2062W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2062Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2062Shape pshapes_len)
    L2062Shape hpos hfoldPS L2062Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2062Bank {x : Fin 6 → ℝ} (hx : x ∈ L2062Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2062TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2063 -/

def L2063Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2063Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2063Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2063Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2063Cert : NLICert6 := mkRad2Cert L2063Lo L2063Hi L2063Cq L2063Wq

def L2063W : Fin 6 → PInt := rad2W L2063Cert

theorem L2063W_le : ∀ i, (L2063Cert.wq i).toQ ≤ (L2063W i).toQ := rad2W_le _

theorem L2063W_nonneg : ∀ i, 0 ≤ (L2063Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2063Wq i).toQ := by fin_cases i <;> norm_num [L2063Wq, QR.toQ]
  exact h

theorem L2063Shape : L2063Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2063Hlo : ∀ i, ((L2063Lo i).toQ : ℝ) ≤ ((L2063Cq i).toQ : ℝ) := by
  intro i
  have h : (L2063Lo i).toQ ≤ (L2063Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2063Hhi : ∀ i, ((L2063Cq i).toQ : ℝ) ≤ ((L2063Hi i).toQ : ℝ) := by
  intro i
  have h : (L2063Cq i).toQ ≤ (L2063Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2063Hwlo : ∀ i, ((L2063Cq i).toQ : ℝ) - ((L2063Lo i).toQ : ℝ) ≤ ((L2063Wq i).toQ : ℝ) := by
  intro i
  have h : (L2063Cq i).toQ - (L2063Lo i).toQ ≤ (L2063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2063Hwhi : ∀ i, ((L2063Hi i).toQ : ℝ) - ((L2063Cq i).toQ : ℝ) ≤ ((L2063Wq i).toQ : ℝ) := by
  intro i
  have h : (L2063Hi i).toQ - (L2063Cq i).toQ ≤ (L2063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2063Ctx : NLCtx L2063Cert :=
  mkCtx L2063Cert L2063Hlo L2063Hhi L2063Hwlo L2063Hwhi

/-- **The packed terminal accepts `L2063`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2063Term : pCheckTerm L2063W L2063Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2063TermPos : ∀ x ∈ L2063Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2063Ctx) L2063W_le L2063W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2063Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2063Shape pshapes_len)
    L2063Shape hpos hfoldPS L2063Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2063Bank {x : Fin 6 → ℝ} (hx : x ∈ L2063Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2063TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
