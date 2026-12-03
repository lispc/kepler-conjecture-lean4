/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_066 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1056 -/

def L1056Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1056Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1056Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1056Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1056Cert : NLICert6 := mkRad2Cert L1056Lo L1056Hi L1056Cq L1056Wq

def L1056W : Fin 6 → PInt := rad2W L1056Cert

theorem L1056W_le : ∀ i, (L1056Cert.wq i).toQ ≤ (L1056W i).toQ := rad2W_le _

theorem L1056W_nonneg : ∀ i, 0 ≤ (L1056Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1056Wq i).toQ := by fin_cases i <;> norm_num [L1056Wq, QR.toQ]
  exact h

theorem L1056Shape : L1056Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1056Hlo : ∀ i, ((L1056Lo i).toQ : ℝ) ≤ ((L1056Cq i).toQ : ℝ) := by
  intro i
  have h : (L1056Lo i).toQ ≤ (L1056Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1056Hhi : ∀ i, ((L1056Cq i).toQ : ℝ) ≤ ((L1056Hi i).toQ : ℝ) := by
  intro i
  have h : (L1056Cq i).toQ ≤ (L1056Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1056Hwlo : ∀ i, ((L1056Cq i).toQ : ℝ) - ((L1056Lo i).toQ : ℝ) ≤ ((L1056Wq i).toQ : ℝ) := by
  intro i
  have h : (L1056Cq i).toQ - (L1056Lo i).toQ ≤ (L1056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1056Hwhi : ∀ i, ((L1056Hi i).toQ : ℝ) - ((L1056Cq i).toQ : ℝ) ≤ ((L1056Wq i).toQ : ℝ) := by
  intro i
  have h : (L1056Hi i).toQ - (L1056Cq i).toQ ≤ (L1056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1056Ctx : NLCtx L1056Cert :=
  mkCtx L1056Cert L1056Hlo L1056Hhi L1056Hwlo L1056Hwhi

/-- **The packed terminal accepts `L1056`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1056Term : pCheckTerm L1056W L1056Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1056TermPos : ∀ x ∈ L1056Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1056Ctx) L1056W_le L1056W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1056Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1056Shape pshapes_len)
    L1056Shape hpos hfoldPS L1056Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1056Bank {x : Fin 6 → ℝ} (hx : x ∈ L1056Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1056TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1057 -/

def L1057Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1057Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1057Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1057Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1057Cert : NLICert6 := mkRad2Cert L1057Lo L1057Hi L1057Cq L1057Wq

def L1057W : Fin 6 → PInt := rad2W L1057Cert

theorem L1057W_le : ∀ i, (L1057Cert.wq i).toQ ≤ (L1057W i).toQ := rad2W_le _

theorem L1057W_nonneg : ∀ i, 0 ≤ (L1057Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1057Wq i).toQ := by fin_cases i <;> norm_num [L1057Wq, QR.toQ]
  exact h

theorem L1057Shape : L1057Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1057Hlo : ∀ i, ((L1057Lo i).toQ : ℝ) ≤ ((L1057Cq i).toQ : ℝ) := by
  intro i
  have h : (L1057Lo i).toQ ≤ (L1057Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1057Hhi : ∀ i, ((L1057Cq i).toQ : ℝ) ≤ ((L1057Hi i).toQ : ℝ) := by
  intro i
  have h : (L1057Cq i).toQ ≤ (L1057Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1057Hwlo : ∀ i, ((L1057Cq i).toQ : ℝ) - ((L1057Lo i).toQ : ℝ) ≤ ((L1057Wq i).toQ : ℝ) := by
  intro i
  have h : (L1057Cq i).toQ - (L1057Lo i).toQ ≤ (L1057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1057Hwhi : ∀ i, ((L1057Hi i).toQ : ℝ) - ((L1057Cq i).toQ : ℝ) ≤ ((L1057Wq i).toQ : ℝ) := by
  intro i
  have h : (L1057Hi i).toQ - (L1057Cq i).toQ ≤ (L1057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1057Ctx : NLCtx L1057Cert :=
  mkCtx L1057Cert L1057Hlo L1057Hhi L1057Hwlo L1057Hwhi

/-- **The packed terminal accepts `L1057`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1057Term : pCheckTerm L1057W L1057Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1057TermPos : ∀ x ∈ L1057Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1057Ctx) L1057W_le L1057W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1057Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1057Shape pshapes_len)
    L1057Shape hpos hfoldPS L1057Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1057Bank {x : Fin 6 → ℝ} (hx : x ∈ L1057Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1057TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1058 -/

def L1058Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1058Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1058Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1058Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1058Cert : NLICert6 := mkRad2Cert L1058Lo L1058Hi L1058Cq L1058Wq

def L1058W : Fin 6 → PInt := rad2W L1058Cert

theorem L1058W_le : ∀ i, (L1058Cert.wq i).toQ ≤ (L1058W i).toQ := rad2W_le _

theorem L1058W_nonneg : ∀ i, 0 ≤ (L1058Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1058Wq i).toQ := by fin_cases i <;> norm_num [L1058Wq, QR.toQ]
  exact h

theorem L1058Shape : L1058Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1058Hlo : ∀ i, ((L1058Lo i).toQ : ℝ) ≤ ((L1058Cq i).toQ : ℝ) := by
  intro i
  have h : (L1058Lo i).toQ ≤ (L1058Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1058Hhi : ∀ i, ((L1058Cq i).toQ : ℝ) ≤ ((L1058Hi i).toQ : ℝ) := by
  intro i
  have h : (L1058Cq i).toQ ≤ (L1058Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1058Hwlo : ∀ i, ((L1058Cq i).toQ : ℝ) - ((L1058Lo i).toQ : ℝ) ≤ ((L1058Wq i).toQ : ℝ) := by
  intro i
  have h : (L1058Cq i).toQ - (L1058Lo i).toQ ≤ (L1058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1058Hwhi : ∀ i, ((L1058Hi i).toQ : ℝ) - ((L1058Cq i).toQ : ℝ) ≤ ((L1058Wq i).toQ : ℝ) := by
  intro i
  have h : (L1058Hi i).toQ - (L1058Cq i).toQ ≤ (L1058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1058Ctx : NLCtx L1058Cert :=
  mkCtx L1058Cert L1058Hlo L1058Hhi L1058Hwlo L1058Hwhi

/-- **The packed terminal accepts `L1058`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1058Term : pCheckTerm L1058W L1058Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1058TermPos : ∀ x ∈ L1058Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1058Ctx) L1058W_le L1058W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1058Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1058Shape pshapes_len)
    L1058Shape hpos hfoldPS L1058Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1058Bank {x : Fin 6 → ℝ} (hx : x ∈ L1058Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1058TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1059 -/

def L1059Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1059Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1059Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1059Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1059Cert : NLICert6 := mkRad2Cert L1059Lo L1059Hi L1059Cq L1059Wq

def L1059W : Fin 6 → PInt := rad2W L1059Cert

theorem L1059W_le : ∀ i, (L1059Cert.wq i).toQ ≤ (L1059W i).toQ := rad2W_le _

theorem L1059W_nonneg : ∀ i, 0 ≤ (L1059Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1059Wq i).toQ := by fin_cases i <;> norm_num [L1059Wq, QR.toQ]
  exact h

theorem L1059Shape : L1059Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1059Hlo : ∀ i, ((L1059Lo i).toQ : ℝ) ≤ ((L1059Cq i).toQ : ℝ) := by
  intro i
  have h : (L1059Lo i).toQ ≤ (L1059Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1059Hhi : ∀ i, ((L1059Cq i).toQ : ℝ) ≤ ((L1059Hi i).toQ : ℝ) := by
  intro i
  have h : (L1059Cq i).toQ ≤ (L1059Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1059Hwlo : ∀ i, ((L1059Cq i).toQ : ℝ) - ((L1059Lo i).toQ : ℝ) ≤ ((L1059Wq i).toQ : ℝ) := by
  intro i
  have h : (L1059Cq i).toQ - (L1059Lo i).toQ ≤ (L1059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1059Hwhi : ∀ i, ((L1059Hi i).toQ : ℝ) - ((L1059Cq i).toQ : ℝ) ≤ ((L1059Wq i).toQ : ℝ) := by
  intro i
  have h : (L1059Hi i).toQ - (L1059Cq i).toQ ≤ (L1059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1059Ctx : NLCtx L1059Cert :=
  mkCtx L1059Cert L1059Hlo L1059Hhi L1059Hwlo L1059Hwhi

/-- **The packed terminal accepts `L1059`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1059Term : pCheckTerm L1059W L1059Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1059TermPos : ∀ x ∈ L1059Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1059Ctx) L1059W_le L1059W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1059Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1059Shape pshapes_len)
    L1059Shape hpos hfoldPS L1059Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1059Bank {x : Fin 6 → ℝ} (hx : x ∈ L1059Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1059TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1060 -/

def L1060Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1060Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1060Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1060Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1060Cert : NLICert6 := mkRad2Cert L1060Lo L1060Hi L1060Cq L1060Wq

def L1060W : Fin 6 → PInt := rad2W L1060Cert

theorem L1060W_le : ∀ i, (L1060Cert.wq i).toQ ≤ (L1060W i).toQ := rad2W_le _

theorem L1060W_nonneg : ∀ i, 0 ≤ (L1060Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1060Wq i).toQ := by fin_cases i <;> norm_num [L1060Wq, QR.toQ]
  exact h

theorem L1060Shape : L1060Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1060Hlo : ∀ i, ((L1060Lo i).toQ : ℝ) ≤ ((L1060Cq i).toQ : ℝ) := by
  intro i
  have h : (L1060Lo i).toQ ≤ (L1060Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1060Hhi : ∀ i, ((L1060Cq i).toQ : ℝ) ≤ ((L1060Hi i).toQ : ℝ) := by
  intro i
  have h : (L1060Cq i).toQ ≤ (L1060Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1060Hwlo : ∀ i, ((L1060Cq i).toQ : ℝ) - ((L1060Lo i).toQ : ℝ) ≤ ((L1060Wq i).toQ : ℝ) := by
  intro i
  have h : (L1060Cq i).toQ - (L1060Lo i).toQ ≤ (L1060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1060Hwhi : ∀ i, ((L1060Hi i).toQ : ℝ) - ((L1060Cq i).toQ : ℝ) ≤ ((L1060Wq i).toQ : ℝ) := by
  intro i
  have h : (L1060Hi i).toQ - (L1060Cq i).toQ ≤ (L1060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1060Ctx : NLCtx L1060Cert :=
  mkCtx L1060Cert L1060Hlo L1060Hhi L1060Hwlo L1060Hwhi

/-- **The packed terminal accepts `L1060`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1060Term : pCheckTerm L1060W L1060Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1060TermPos : ∀ x ∈ L1060Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1060Ctx) L1060W_le L1060W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1060Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1060Shape pshapes_len)
    L1060Shape hpos hfoldPS L1060Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1060Bank {x : Fin 6 → ℝ} (hx : x ∈ L1060Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1060TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1061 -/

def L1061Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1061Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1061Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1061Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1061Cert : NLICert6 := mkRad2Cert L1061Lo L1061Hi L1061Cq L1061Wq

def L1061W : Fin 6 → PInt := rad2W L1061Cert

theorem L1061W_le : ∀ i, (L1061Cert.wq i).toQ ≤ (L1061W i).toQ := rad2W_le _

theorem L1061W_nonneg : ∀ i, 0 ≤ (L1061Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1061Wq i).toQ := by fin_cases i <;> norm_num [L1061Wq, QR.toQ]
  exact h

theorem L1061Shape : L1061Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1061Hlo : ∀ i, ((L1061Lo i).toQ : ℝ) ≤ ((L1061Cq i).toQ : ℝ) := by
  intro i
  have h : (L1061Lo i).toQ ≤ (L1061Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1061Hhi : ∀ i, ((L1061Cq i).toQ : ℝ) ≤ ((L1061Hi i).toQ : ℝ) := by
  intro i
  have h : (L1061Cq i).toQ ≤ (L1061Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1061Hwlo : ∀ i, ((L1061Cq i).toQ : ℝ) - ((L1061Lo i).toQ : ℝ) ≤ ((L1061Wq i).toQ : ℝ) := by
  intro i
  have h : (L1061Cq i).toQ - (L1061Lo i).toQ ≤ (L1061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1061Hwhi : ∀ i, ((L1061Hi i).toQ : ℝ) - ((L1061Cq i).toQ : ℝ) ≤ ((L1061Wq i).toQ : ℝ) := by
  intro i
  have h : (L1061Hi i).toQ - (L1061Cq i).toQ ≤ (L1061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1061Ctx : NLCtx L1061Cert :=
  mkCtx L1061Cert L1061Hlo L1061Hhi L1061Hwlo L1061Hwhi

/-- **The packed terminal accepts `L1061`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1061Term : pCheckTerm L1061W L1061Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1061TermPos : ∀ x ∈ L1061Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1061Ctx) L1061W_le L1061W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1061Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1061Shape pshapes_len)
    L1061Shape hpos hfoldPS L1061Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1061Bank {x : Fin 6 → ℝ} (hx : x ∈ L1061Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1061TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1062 -/

def L1062Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1062Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1062Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1062Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1062Cert : NLICert6 := mkRad2Cert L1062Lo L1062Hi L1062Cq L1062Wq

def L1062W : Fin 6 → PInt := rad2W L1062Cert

theorem L1062W_le : ∀ i, (L1062Cert.wq i).toQ ≤ (L1062W i).toQ := rad2W_le _

theorem L1062W_nonneg : ∀ i, 0 ≤ (L1062Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1062Wq i).toQ := by fin_cases i <;> norm_num [L1062Wq, QR.toQ]
  exact h

theorem L1062Shape : L1062Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1062Hlo : ∀ i, ((L1062Lo i).toQ : ℝ) ≤ ((L1062Cq i).toQ : ℝ) := by
  intro i
  have h : (L1062Lo i).toQ ≤ (L1062Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1062Hhi : ∀ i, ((L1062Cq i).toQ : ℝ) ≤ ((L1062Hi i).toQ : ℝ) := by
  intro i
  have h : (L1062Cq i).toQ ≤ (L1062Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1062Hwlo : ∀ i, ((L1062Cq i).toQ : ℝ) - ((L1062Lo i).toQ : ℝ) ≤ ((L1062Wq i).toQ : ℝ) := by
  intro i
  have h : (L1062Cq i).toQ - (L1062Lo i).toQ ≤ (L1062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1062Hwhi : ∀ i, ((L1062Hi i).toQ : ℝ) - ((L1062Cq i).toQ : ℝ) ≤ ((L1062Wq i).toQ : ℝ) := by
  intro i
  have h : (L1062Hi i).toQ - (L1062Cq i).toQ ≤ (L1062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1062Ctx : NLCtx L1062Cert :=
  mkCtx L1062Cert L1062Hlo L1062Hhi L1062Hwlo L1062Hwhi

/-- **The packed terminal accepts `L1062`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1062Term : pCheckTerm L1062W L1062Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1062TermPos : ∀ x ∈ L1062Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1062Ctx) L1062W_le L1062W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1062Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1062Shape pshapes_len)
    L1062Shape hpos hfoldPS L1062Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1062Bank {x : Fin 6 → ℝ} (hx : x ∈ L1062Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1062TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1063 -/

def L1063Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1063Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1063Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1063Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1063Cert : NLICert6 := mkRad2Cert L1063Lo L1063Hi L1063Cq L1063Wq

def L1063W : Fin 6 → PInt := rad2W L1063Cert

theorem L1063W_le : ∀ i, (L1063Cert.wq i).toQ ≤ (L1063W i).toQ := rad2W_le _

theorem L1063W_nonneg : ∀ i, 0 ≤ (L1063Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1063Wq i).toQ := by fin_cases i <;> norm_num [L1063Wq, QR.toQ]
  exact h

theorem L1063Shape : L1063Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1063Hlo : ∀ i, ((L1063Lo i).toQ : ℝ) ≤ ((L1063Cq i).toQ : ℝ) := by
  intro i
  have h : (L1063Lo i).toQ ≤ (L1063Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1063Hhi : ∀ i, ((L1063Cq i).toQ : ℝ) ≤ ((L1063Hi i).toQ : ℝ) := by
  intro i
  have h : (L1063Cq i).toQ ≤ (L1063Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1063Hwlo : ∀ i, ((L1063Cq i).toQ : ℝ) - ((L1063Lo i).toQ : ℝ) ≤ ((L1063Wq i).toQ : ℝ) := by
  intro i
  have h : (L1063Cq i).toQ - (L1063Lo i).toQ ≤ (L1063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1063Hwhi : ∀ i, ((L1063Hi i).toQ : ℝ) - ((L1063Cq i).toQ : ℝ) ≤ ((L1063Wq i).toQ : ℝ) := by
  intro i
  have h : (L1063Hi i).toQ - (L1063Cq i).toQ ≤ (L1063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1063Ctx : NLCtx L1063Cert :=
  mkCtx L1063Cert L1063Hlo L1063Hhi L1063Hwlo L1063Hwhi

/-- **The packed terminal accepts `L1063`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1063Term : pCheckTerm L1063W L1063Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1063TermPos : ∀ x ∈ L1063Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1063Ctx) L1063W_le L1063W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1063Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1063Shape pshapes_len)
    L1063Shape hpos hfoldPS L1063Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1063Bank {x : Fin 6 → ℝ} (hx : x ∈ L1063Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1063TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1064 -/

def L1064Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1064Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1064Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1064Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1064Cert : NLICert6 := mkRad2Cert L1064Lo L1064Hi L1064Cq L1064Wq

def L1064W : Fin 6 → PInt := rad2W L1064Cert

theorem L1064W_le : ∀ i, (L1064Cert.wq i).toQ ≤ (L1064W i).toQ := rad2W_le _

theorem L1064W_nonneg : ∀ i, 0 ≤ (L1064Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1064Wq i).toQ := by fin_cases i <;> norm_num [L1064Wq, QR.toQ]
  exact h

theorem L1064Shape : L1064Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1064Hlo : ∀ i, ((L1064Lo i).toQ : ℝ) ≤ ((L1064Cq i).toQ : ℝ) := by
  intro i
  have h : (L1064Lo i).toQ ≤ (L1064Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1064Hhi : ∀ i, ((L1064Cq i).toQ : ℝ) ≤ ((L1064Hi i).toQ : ℝ) := by
  intro i
  have h : (L1064Cq i).toQ ≤ (L1064Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1064Hwlo : ∀ i, ((L1064Cq i).toQ : ℝ) - ((L1064Lo i).toQ : ℝ) ≤ ((L1064Wq i).toQ : ℝ) := by
  intro i
  have h : (L1064Cq i).toQ - (L1064Lo i).toQ ≤ (L1064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1064Hwhi : ∀ i, ((L1064Hi i).toQ : ℝ) - ((L1064Cq i).toQ : ℝ) ≤ ((L1064Wq i).toQ : ℝ) := by
  intro i
  have h : (L1064Hi i).toQ - (L1064Cq i).toQ ≤ (L1064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1064Ctx : NLCtx L1064Cert :=
  mkCtx L1064Cert L1064Hlo L1064Hhi L1064Hwlo L1064Hwhi

/-- **The packed terminal accepts `L1064`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1064Term : pCheckTerm L1064W L1064Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1064TermPos : ∀ x ∈ L1064Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1064Ctx) L1064W_le L1064W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1064Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1064Shape pshapes_len)
    L1064Shape hpos hfoldPS L1064Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1064Bank {x : Fin 6 → ℝ} (hx : x ∈ L1064Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1064TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1065 -/

def L1065Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1065Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1065Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1065Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1065Cert : NLICert6 := mkRad2Cert L1065Lo L1065Hi L1065Cq L1065Wq

def L1065W : Fin 6 → PInt := rad2W L1065Cert

theorem L1065W_le : ∀ i, (L1065Cert.wq i).toQ ≤ (L1065W i).toQ := rad2W_le _

theorem L1065W_nonneg : ∀ i, 0 ≤ (L1065Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1065Wq i).toQ := by fin_cases i <;> norm_num [L1065Wq, QR.toQ]
  exact h

theorem L1065Shape : L1065Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1065Hlo : ∀ i, ((L1065Lo i).toQ : ℝ) ≤ ((L1065Cq i).toQ : ℝ) := by
  intro i
  have h : (L1065Lo i).toQ ≤ (L1065Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1065Hhi : ∀ i, ((L1065Cq i).toQ : ℝ) ≤ ((L1065Hi i).toQ : ℝ) := by
  intro i
  have h : (L1065Cq i).toQ ≤ (L1065Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1065Hwlo : ∀ i, ((L1065Cq i).toQ : ℝ) - ((L1065Lo i).toQ : ℝ) ≤ ((L1065Wq i).toQ : ℝ) := by
  intro i
  have h : (L1065Cq i).toQ - (L1065Lo i).toQ ≤ (L1065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1065Hwhi : ∀ i, ((L1065Hi i).toQ : ℝ) - ((L1065Cq i).toQ : ℝ) ≤ ((L1065Wq i).toQ : ℝ) := by
  intro i
  have h : (L1065Hi i).toQ - (L1065Cq i).toQ ≤ (L1065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1065Ctx : NLCtx L1065Cert :=
  mkCtx L1065Cert L1065Hlo L1065Hhi L1065Hwlo L1065Hwhi

/-- **The packed terminal accepts `L1065`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1065Term : pCheckTerm L1065W L1065Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1065TermPos : ∀ x ∈ L1065Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1065Ctx) L1065W_le L1065W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1065Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1065Shape pshapes_len)
    L1065Shape hpos hfoldPS L1065Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1065Bank {x : Fin 6 → ℝ} (hx : x ∈ L1065Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1065TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1066 -/

def L1066Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1066Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1066Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1066Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1066Cert : NLICert6 := mkRad2Cert L1066Lo L1066Hi L1066Cq L1066Wq

def L1066W : Fin 6 → PInt := rad2W L1066Cert

theorem L1066W_le : ∀ i, (L1066Cert.wq i).toQ ≤ (L1066W i).toQ := rad2W_le _

theorem L1066W_nonneg : ∀ i, 0 ≤ (L1066Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1066Wq i).toQ := by fin_cases i <;> norm_num [L1066Wq, QR.toQ]
  exact h

theorem L1066Shape : L1066Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1066Hlo : ∀ i, ((L1066Lo i).toQ : ℝ) ≤ ((L1066Cq i).toQ : ℝ) := by
  intro i
  have h : (L1066Lo i).toQ ≤ (L1066Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1066Hhi : ∀ i, ((L1066Cq i).toQ : ℝ) ≤ ((L1066Hi i).toQ : ℝ) := by
  intro i
  have h : (L1066Cq i).toQ ≤ (L1066Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1066Hwlo : ∀ i, ((L1066Cq i).toQ : ℝ) - ((L1066Lo i).toQ : ℝ) ≤ ((L1066Wq i).toQ : ℝ) := by
  intro i
  have h : (L1066Cq i).toQ - (L1066Lo i).toQ ≤ (L1066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1066Hwhi : ∀ i, ((L1066Hi i).toQ : ℝ) - ((L1066Cq i).toQ : ℝ) ≤ ((L1066Wq i).toQ : ℝ) := by
  intro i
  have h : (L1066Hi i).toQ - (L1066Cq i).toQ ≤ (L1066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1066Ctx : NLCtx L1066Cert :=
  mkCtx L1066Cert L1066Hlo L1066Hhi L1066Hwlo L1066Hwhi

/-- **The packed terminal accepts `L1066`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1066Term : pCheckTerm L1066W L1066Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1066TermPos : ∀ x ∈ L1066Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1066Ctx) L1066W_le L1066W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1066Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1066Shape pshapes_len)
    L1066Shape hpos hfoldPS L1066Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1066Bank {x : Fin 6 → ℝ} (hx : x ∈ L1066Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1066TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1067 -/

def L1067Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1067Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1067Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1067Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1067Cert : NLICert6 := mkRad2Cert L1067Lo L1067Hi L1067Cq L1067Wq

def L1067W : Fin 6 → PInt := rad2W L1067Cert

theorem L1067W_le : ∀ i, (L1067Cert.wq i).toQ ≤ (L1067W i).toQ := rad2W_le _

theorem L1067W_nonneg : ∀ i, 0 ≤ (L1067Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1067Wq i).toQ := by fin_cases i <;> norm_num [L1067Wq, QR.toQ]
  exact h

theorem L1067Shape : L1067Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1067Hlo : ∀ i, ((L1067Lo i).toQ : ℝ) ≤ ((L1067Cq i).toQ : ℝ) := by
  intro i
  have h : (L1067Lo i).toQ ≤ (L1067Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1067Hhi : ∀ i, ((L1067Cq i).toQ : ℝ) ≤ ((L1067Hi i).toQ : ℝ) := by
  intro i
  have h : (L1067Cq i).toQ ≤ (L1067Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1067Hwlo : ∀ i, ((L1067Cq i).toQ : ℝ) - ((L1067Lo i).toQ : ℝ) ≤ ((L1067Wq i).toQ : ℝ) := by
  intro i
  have h : (L1067Cq i).toQ - (L1067Lo i).toQ ≤ (L1067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1067Hwhi : ∀ i, ((L1067Hi i).toQ : ℝ) - ((L1067Cq i).toQ : ℝ) ≤ ((L1067Wq i).toQ : ℝ) := by
  intro i
  have h : (L1067Hi i).toQ - (L1067Cq i).toQ ≤ (L1067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1067Ctx : NLCtx L1067Cert :=
  mkCtx L1067Cert L1067Hlo L1067Hhi L1067Hwlo L1067Hwhi

/-- **The packed terminal accepts `L1067`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1067Term : pCheckTerm L1067W L1067Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1067TermPos : ∀ x ∈ L1067Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1067Ctx) L1067W_le L1067W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1067Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1067Shape pshapes_len)
    L1067Shape hpos hfoldPS L1067Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1067Bank {x : Fin 6 → ℝ} (hx : x ∈ L1067Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1067TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1068 -/

def L1068Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1068Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1068Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1068Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1068Cert : NLICert6 := mkRad2Cert L1068Lo L1068Hi L1068Cq L1068Wq

def L1068W : Fin 6 → PInt := rad2W L1068Cert

theorem L1068W_le : ∀ i, (L1068Cert.wq i).toQ ≤ (L1068W i).toQ := rad2W_le _

theorem L1068W_nonneg : ∀ i, 0 ≤ (L1068Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1068Wq i).toQ := by fin_cases i <;> norm_num [L1068Wq, QR.toQ]
  exact h

theorem L1068Shape : L1068Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1068Hlo : ∀ i, ((L1068Lo i).toQ : ℝ) ≤ ((L1068Cq i).toQ : ℝ) := by
  intro i
  have h : (L1068Lo i).toQ ≤ (L1068Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1068Hhi : ∀ i, ((L1068Cq i).toQ : ℝ) ≤ ((L1068Hi i).toQ : ℝ) := by
  intro i
  have h : (L1068Cq i).toQ ≤ (L1068Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1068Hwlo : ∀ i, ((L1068Cq i).toQ : ℝ) - ((L1068Lo i).toQ : ℝ) ≤ ((L1068Wq i).toQ : ℝ) := by
  intro i
  have h : (L1068Cq i).toQ - (L1068Lo i).toQ ≤ (L1068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1068Hwhi : ∀ i, ((L1068Hi i).toQ : ℝ) - ((L1068Cq i).toQ : ℝ) ≤ ((L1068Wq i).toQ : ℝ) := by
  intro i
  have h : (L1068Hi i).toQ - (L1068Cq i).toQ ≤ (L1068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1068Ctx : NLCtx L1068Cert :=
  mkCtx L1068Cert L1068Hlo L1068Hhi L1068Hwlo L1068Hwhi

/-- **The packed terminal accepts `L1068`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1068Term : pCheckTerm L1068W L1068Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1068TermPos : ∀ x ∈ L1068Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1068Ctx) L1068W_le L1068W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1068Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1068Shape pshapes_len)
    L1068Shape hpos hfoldPS L1068Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1068Bank {x : Fin 6 → ℝ} (hx : x ∈ L1068Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1068TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1069 -/

def L1069Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1069Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1069Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1069Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1069Cert : NLICert6 := mkRad2Cert L1069Lo L1069Hi L1069Cq L1069Wq

def L1069W : Fin 6 → PInt := rad2W L1069Cert

theorem L1069W_le : ∀ i, (L1069Cert.wq i).toQ ≤ (L1069W i).toQ := rad2W_le _

theorem L1069W_nonneg : ∀ i, 0 ≤ (L1069Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1069Wq i).toQ := by fin_cases i <;> norm_num [L1069Wq, QR.toQ]
  exact h

theorem L1069Shape : L1069Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1069Hlo : ∀ i, ((L1069Lo i).toQ : ℝ) ≤ ((L1069Cq i).toQ : ℝ) := by
  intro i
  have h : (L1069Lo i).toQ ≤ (L1069Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1069Hhi : ∀ i, ((L1069Cq i).toQ : ℝ) ≤ ((L1069Hi i).toQ : ℝ) := by
  intro i
  have h : (L1069Cq i).toQ ≤ (L1069Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1069Hwlo : ∀ i, ((L1069Cq i).toQ : ℝ) - ((L1069Lo i).toQ : ℝ) ≤ ((L1069Wq i).toQ : ℝ) := by
  intro i
  have h : (L1069Cq i).toQ - (L1069Lo i).toQ ≤ (L1069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1069Hwhi : ∀ i, ((L1069Hi i).toQ : ℝ) - ((L1069Cq i).toQ : ℝ) ≤ ((L1069Wq i).toQ : ℝ) := by
  intro i
  have h : (L1069Hi i).toQ - (L1069Cq i).toQ ≤ (L1069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1069Ctx : NLCtx L1069Cert :=
  mkCtx L1069Cert L1069Hlo L1069Hhi L1069Hwlo L1069Hwhi

/-- **The packed terminal accepts `L1069`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1069Term : pCheckTerm L1069W L1069Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1069TermPos : ∀ x ∈ L1069Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1069Ctx) L1069W_le L1069W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1069Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1069Shape pshapes_len)
    L1069Shape hpos hfoldPS L1069Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1069Bank {x : Fin 6 → ℝ} (hx : x ∈ L1069Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1069TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1070 -/

def L1070Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1070Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1070Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1070Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1070Cert : NLICert6 := mkRad2Cert L1070Lo L1070Hi L1070Cq L1070Wq

def L1070W : Fin 6 → PInt := rad2W L1070Cert

theorem L1070W_le : ∀ i, (L1070Cert.wq i).toQ ≤ (L1070W i).toQ := rad2W_le _

theorem L1070W_nonneg : ∀ i, 0 ≤ (L1070Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1070Wq i).toQ := by fin_cases i <;> norm_num [L1070Wq, QR.toQ]
  exact h

theorem L1070Shape : L1070Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1070Hlo : ∀ i, ((L1070Lo i).toQ : ℝ) ≤ ((L1070Cq i).toQ : ℝ) := by
  intro i
  have h : (L1070Lo i).toQ ≤ (L1070Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1070Hhi : ∀ i, ((L1070Cq i).toQ : ℝ) ≤ ((L1070Hi i).toQ : ℝ) := by
  intro i
  have h : (L1070Cq i).toQ ≤ (L1070Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1070Hwlo : ∀ i, ((L1070Cq i).toQ : ℝ) - ((L1070Lo i).toQ : ℝ) ≤ ((L1070Wq i).toQ : ℝ) := by
  intro i
  have h : (L1070Cq i).toQ - (L1070Lo i).toQ ≤ (L1070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1070Hwhi : ∀ i, ((L1070Hi i).toQ : ℝ) - ((L1070Cq i).toQ : ℝ) ≤ ((L1070Wq i).toQ : ℝ) := by
  intro i
  have h : (L1070Hi i).toQ - (L1070Cq i).toQ ≤ (L1070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1070Ctx : NLCtx L1070Cert :=
  mkCtx L1070Cert L1070Hlo L1070Hhi L1070Hwlo L1070Hwhi

/-- **The packed terminal accepts `L1070`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1070Term : pCheckTerm L1070W L1070Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1070TermPos : ∀ x ∈ L1070Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1070Ctx) L1070W_le L1070W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1070Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1070Shape pshapes_len)
    L1070Shape hpos hfoldPS L1070Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1070Bank {x : Fin 6 → ℝ} (hx : x ∈ L1070Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1070TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1071 -/

def L1071Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1071Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1071Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1071Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1071Cert : NLICert6 := mkRad2Cert L1071Lo L1071Hi L1071Cq L1071Wq

def L1071W : Fin 6 → PInt := rad2W L1071Cert

theorem L1071W_le : ∀ i, (L1071Cert.wq i).toQ ≤ (L1071W i).toQ := rad2W_le _

theorem L1071W_nonneg : ∀ i, 0 ≤ (L1071Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1071Wq i).toQ := by fin_cases i <;> norm_num [L1071Wq, QR.toQ]
  exact h

theorem L1071Shape : L1071Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1071Hlo : ∀ i, ((L1071Lo i).toQ : ℝ) ≤ ((L1071Cq i).toQ : ℝ) := by
  intro i
  have h : (L1071Lo i).toQ ≤ (L1071Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1071Hhi : ∀ i, ((L1071Cq i).toQ : ℝ) ≤ ((L1071Hi i).toQ : ℝ) := by
  intro i
  have h : (L1071Cq i).toQ ≤ (L1071Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1071Hwlo : ∀ i, ((L1071Cq i).toQ : ℝ) - ((L1071Lo i).toQ : ℝ) ≤ ((L1071Wq i).toQ : ℝ) := by
  intro i
  have h : (L1071Cq i).toQ - (L1071Lo i).toQ ≤ (L1071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1071Hwhi : ∀ i, ((L1071Hi i).toQ : ℝ) - ((L1071Cq i).toQ : ℝ) ≤ ((L1071Wq i).toQ : ℝ) := by
  intro i
  have h : (L1071Hi i).toQ - (L1071Cq i).toQ ≤ (L1071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1071Ctx : NLCtx L1071Cert :=
  mkCtx L1071Cert L1071Hlo L1071Hhi L1071Hwlo L1071Hwhi

/-- **The packed terminal accepts `L1071`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1071Term : pCheckTerm L1071W L1071Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1071TermPos : ∀ x ∈ L1071Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1071Ctx) L1071W_le L1071W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1071Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1071Shape pshapes_len)
    L1071Shape hpos hfoldPS L1071Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1071Bank {x : Fin 6 → ℝ} (hx : x ∈ L1071Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1071TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
