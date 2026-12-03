/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_207 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3312 -/

def L3312Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3312Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3312Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3312Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3312Cert : NLICert6 := mkRad2Cert L3312Lo L3312Hi L3312Cq L3312Wq

def L3312W : Fin 6 → PInt := rad2W L3312Cert

theorem L3312W_le : ∀ i, (L3312Cert.wq i).toQ ≤ (L3312W i).toQ := rad2W_le _

theorem L3312W_nonneg : ∀ i, 0 ≤ (L3312Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3312Wq i).toQ := by fin_cases i <;> norm_num [L3312Wq, QR.toQ]
  exact h

theorem L3312Shape : L3312Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3312Hlo : ∀ i, ((L3312Lo i).toQ : ℝ) ≤ ((L3312Cq i).toQ : ℝ) := by
  intro i
  have h : (L3312Lo i).toQ ≤ (L3312Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3312Hhi : ∀ i, ((L3312Cq i).toQ : ℝ) ≤ ((L3312Hi i).toQ : ℝ) := by
  intro i
  have h : (L3312Cq i).toQ ≤ (L3312Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3312Hwlo : ∀ i, ((L3312Cq i).toQ : ℝ) - ((L3312Lo i).toQ : ℝ) ≤ ((L3312Wq i).toQ : ℝ) := by
  intro i
  have h : (L3312Cq i).toQ - (L3312Lo i).toQ ≤ (L3312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3312Hwhi : ∀ i, ((L3312Hi i).toQ : ℝ) - ((L3312Cq i).toQ : ℝ) ≤ ((L3312Wq i).toQ : ℝ) := by
  intro i
  have h : (L3312Hi i).toQ - (L3312Cq i).toQ ≤ (L3312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3312Ctx : NLCtx L3312Cert :=
  mkCtx L3312Cert L3312Hlo L3312Hhi L3312Hwlo L3312Hwhi

/-- **The packed terminal accepts `L3312`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3312Term : pCheckTerm L3312W L3312Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3312TermPos : ∀ x ∈ L3312Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3312Ctx) L3312W_le L3312W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3312Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3312Shape pshapes_len)
    L3312Shape hpos hfoldPS L3312Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3312Bank {x : Fin 6 → ℝ} (hx : x ∈ L3312Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3312TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3313 -/

def L3313Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3313Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3313Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3313Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3313Cert : NLICert6 := mkRad2Cert L3313Lo L3313Hi L3313Cq L3313Wq

def L3313W : Fin 6 → PInt := rad2W L3313Cert

theorem L3313W_le : ∀ i, (L3313Cert.wq i).toQ ≤ (L3313W i).toQ := rad2W_le _

theorem L3313W_nonneg : ∀ i, 0 ≤ (L3313Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3313Wq i).toQ := by fin_cases i <;> norm_num [L3313Wq, QR.toQ]
  exact h

theorem L3313Shape : L3313Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3313Hlo : ∀ i, ((L3313Lo i).toQ : ℝ) ≤ ((L3313Cq i).toQ : ℝ) := by
  intro i
  have h : (L3313Lo i).toQ ≤ (L3313Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3313Hhi : ∀ i, ((L3313Cq i).toQ : ℝ) ≤ ((L3313Hi i).toQ : ℝ) := by
  intro i
  have h : (L3313Cq i).toQ ≤ (L3313Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3313Hwlo : ∀ i, ((L3313Cq i).toQ : ℝ) - ((L3313Lo i).toQ : ℝ) ≤ ((L3313Wq i).toQ : ℝ) := by
  intro i
  have h : (L3313Cq i).toQ - (L3313Lo i).toQ ≤ (L3313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3313Hwhi : ∀ i, ((L3313Hi i).toQ : ℝ) - ((L3313Cq i).toQ : ℝ) ≤ ((L3313Wq i).toQ : ℝ) := by
  intro i
  have h : (L3313Hi i).toQ - (L3313Cq i).toQ ≤ (L3313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3313Ctx : NLCtx L3313Cert :=
  mkCtx L3313Cert L3313Hlo L3313Hhi L3313Hwlo L3313Hwhi

/-- **The packed terminal accepts `L3313`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3313Term : pCheckTerm L3313W L3313Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3313TermPos : ∀ x ∈ L3313Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3313Ctx) L3313W_le L3313W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3313Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3313Shape pshapes_len)
    L3313Shape hpos hfoldPS L3313Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3313Bank {x : Fin 6 → ℝ} (hx : x ∈ L3313Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3313TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3314 -/

def L3314Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3314Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3314Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3314Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3314Cert : NLICert6 := mkRad2Cert L3314Lo L3314Hi L3314Cq L3314Wq

def L3314W : Fin 6 → PInt := rad2W L3314Cert

theorem L3314W_le : ∀ i, (L3314Cert.wq i).toQ ≤ (L3314W i).toQ := rad2W_le _

theorem L3314W_nonneg : ∀ i, 0 ≤ (L3314Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3314Wq i).toQ := by fin_cases i <;> norm_num [L3314Wq, QR.toQ]
  exact h

theorem L3314Shape : L3314Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3314Hlo : ∀ i, ((L3314Lo i).toQ : ℝ) ≤ ((L3314Cq i).toQ : ℝ) := by
  intro i
  have h : (L3314Lo i).toQ ≤ (L3314Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3314Hhi : ∀ i, ((L3314Cq i).toQ : ℝ) ≤ ((L3314Hi i).toQ : ℝ) := by
  intro i
  have h : (L3314Cq i).toQ ≤ (L3314Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3314Hwlo : ∀ i, ((L3314Cq i).toQ : ℝ) - ((L3314Lo i).toQ : ℝ) ≤ ((L3314Wq i).toQ : ℝ) := by
  intro i
  have h : (L3314Cq i).toQ - (L3314Lo i).toQ ≤ (L3314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3314Hwhi : ∀ i, ((L3314Hi i).toQ : ℝ) - ((L3314Cq i).toQ : ℝ) ≤ ((L3314Wq i).toQ : ℝ) := by
  intro i
  have h : (L3314Hi i).toQ - (L3314Cq i).toQ ≤ (L3314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3314Ctx : NLCtx L3314Cert :=
  mkCtx L3314Cert L3314Hlo L3314Hhi L3314Hwlo L3314Hwhi

/-- **The packed terminal accepts `L3314`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3314Term : pCheckTerm L3314W L3314Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3314TermPos : ∀ x ∈ L3314Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3314Ctx) L3314W_le L3314W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3314Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3314Shape pshapes_len)
    L3314Shape hpos hfoldPS L3314Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3314Bank {x : Fin 6 → ℝ} (hx : x ∈ L3314Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3314TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3315 -/

def L3315Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3315Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3315Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3315Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3315Cert : NLICert6 := mkRad2Cert L3315Lo L3315Hi L3315Cq L3315Wq

def L3315W : Fin 6 → PInt := rad2W L3315Cert

theorem L3315W_le : ∀ i, (L3315Cert.wq i).toQ ≤ (L3315W i).toQ := rad2W_le _

theorem L3315W_nonneg : ∀ i, 0 ≤ (L3315Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3315Wq i).toQ := by fin_cases i <;> norm_num [L3315Wq, QR.toQ]
  exact h

theorem L3315Shape : L3315Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3315Hlo : ∀ i, ((L3315Lo i).toQ : ℝ) ≤ ((L3315Cq i).toQ : ℝ) := by
  intro i
  have h : (L3315Lo i).toQ ≤ (L3315Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3315Hhi : ∀ i, ((L3315Cq i).toQ : ℝ) ≤ ((L3315Hi i).toQ : ℝ) := by
  intro i
  have h : (L3315Cq i).toQ ≤ (L3315Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3315Hwlo : ∀ i, ((L3315Cq i).toQ : ℝ) - ((L3315Lo i).toQ : ℝ) ≤ ((L3315Wq i).toQ : ℝ) := by
  intro i
  have h : (L3315Cq i).toQ - (L3315Lo i).toQ ≤ (L3315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3315Hwhi : ∀ i, ((L3315Hi i).toQ : ℝ) - ((L3315Cq i).toQ : ℝ) ≤ ((L3315Wq i).toQ : ℝ) := by
  intro i
  have h : (L3315Hi i).toQ - (L3315Cq i).toQ ≤ (L3315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3315Ctx : NLCtx L3315Cert :=
  mkCtx L3315Cert L3315Hlo L3315Hhi L3315Hwlo L3315Hwhi

/-- **The packed terminal accepts `L3315`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3315Term : pCheckTerm L3315W L3315Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3315TermPos : ∀ x ∈ L3315Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3315Ctx) L3315W_le L3315W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3315Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3315Shape pshapes_len)
    L3315Shape hpos hfoldPS L3315Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3315Bank {x : Fin 6 → ℝ} (hx : x ∈ L3315Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3315TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3316 -/

def L3316Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3316Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3316Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3316Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3316Cert : NLICert6 := mkRad2Cert L3316Lo L3316Hi L3316Cq L3316Wq

def L3316W : Fin 6 → PInt := rad2W L3316Cert

theorem L3316W_le : ∀ i, (L3316Cert.wq i).toQ ≤ (L3316W i).toQ := rad2W_le _

theorem L3316W_nonneg : ∀ i, 0 ≤ (L3316Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3316Wq i).toQ := by fin_cases i <;> norm_num [L3316Wq, QR.toQ]
  exact h

theorem L3316Shape : L3316Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3316Hlo : ∀ i, ((L3316Lo i).toQ : ℝ) ≤ ((L3316Cq i).toQ : ℝ) := by
  intro i
  have h : (L3316Lo i).toQ ≤ (L3316Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3316Hhi : ∀ i, ((L3316Cq i).toQ : ℝ) ≤ ((L3316Hi i).toQ : ℝ) := by
  intro i
  have h : (L3316Cq i).toQ ≤ (L3316Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3316Hwlo : ∀ i, ((L3316Cq i).toQ : ℝ) - ((L3316Lo i).toQ : ℝ) ≤ ((L3316Wq i).toQ : ℝ) := by
  intro i
  have h : (L3316Cq i).toQ - (L3316Lo i).toQ ≤ (L3316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3316Hwhi : ∀ i, ((L3316Hi i).toQ : ℝ) - ((L3316Cq i).toQ : ℝ) ≤ ((L3316Wq i).toQ : ℝ) := by
  intro i
  have h : (L3316Hi i).toQ - (L3316Cq i).toQ ≤ (L3316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3316Ctx : NLCtx L3316Cert :=
  mkCtx L3316Cert L3316Hlo L3316Hhi L3316Hwlo L3316Hwhi

/-- **The packed terminal accepts `L3316`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3316Term : pCheckTerm L3316W L3316Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3316TermPos : ∀ x ∈ L3316Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3316Ctx) L3316W_le L3316W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3316Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3316Shape pshapes_len)
    L3316Shape hpos hfoldPS L3316Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3316Bank {x : Fin 6 → ℝ} (hx : x ∈ L3316Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3316TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3317 -/

def L3317Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3317Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3317Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3317Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3317Cert : NLICert6 := mkRad2Cert L3317Lo L3317Hi L3317Cq L3317Wq

def L3317W : Fin 6 → PInt := rad2W L3317Cert

theorem L3317W_le : ∀ i, (L3317Cert.wq i).toQ ≤ (L3317W i).toQ := rad2W_le _

theorem L3317W_nonneg : ∀ i, 0 ≤ (L3317Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3317Wq i).toQ := by fin_cases i <;> norm_num [L3317Wq, QR.toQ]
  exact h

theorem L3317Shape : L3317Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3317Hlo : ∀ i, ((L3317Lo i).toQ : ℝ) ≤ ((L3317Cq i).toQ : ℝ) := by
  intro i
  have h : (L3317Lo i).toQ ≤ (L3317Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3317Hhi : ∀ i, ((L3317Cq i).toQ : ℝ) ≤ ((L3317Hi i).toQ : ℝ) := by
  intro i
  have h : (L3317Cq i).toQ ≤ (L3317Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3317Hwlo : ∀ i, ((L3317Cq i).toQ : ℝ) - ((L3317Lo i).toQ : ℝ) ≤ ((L3317Wq i).toQ : ℝ) := by
  intro i
  have h : (L3317Cq i).toQ - (L3317Lo i).toQ ≤ (L3317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3317Hwhi : ∀ i, ((L3317Hi i).toQ : ℝ) - ((L3317Cq i).toQ : ℝ) ≤ ((L3317Wq i).toQ : ℝ) := by
  intro i
  have h : (L3317Hi i).toQ - (L3317Cq i).toQ ≤ (L3317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3317Ctx : NLCtx L3317Cert :=
  mkCtx L3317Cert L3317Hlo L3317Hhi L3317Hwlo L3317Hwhi

/-- **The packed terminal accepts `L3317`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3317Term : pCheckTerm L3317W L3317Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3317TermPos : ∀ x ∈ L3317Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3317Ctx) L3317W_le L3317W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3317Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3317Shape pshapes_len)
    L3317Shape hpos hfoldPS L3317Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3317Bank {x : Fin 6 → ℝ} (hx : x ∈ L3317Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3317TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3318 -/

def L3318Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3318Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3318Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3318Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3318Cert : NLICert6 := mkRad2Cert L3318Lo L3318Hi L3318Cq L3318Wq

def L3318W : Fin 6 → PInt := rad2W L3318Cert

theorem L3318W_le : ∀ i, (L3318Cert.wq i).toQ ≤ (L3318W i).toQ := rad2W_le _

theorem L3318W_nonneg : ∀ i, 0 ≤ (L3318Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3318Wq i).toQ := by fin_cases i <;> norm_num [L3318Wq, QR.toQ]
  exact h

theorem L3318Shape : L3318Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3318Hlo : ∀ i, ((L3318Lo i).toQ : ℝ) ≤ ((L3318Cq i).toQ : ℝ) := by
  intro i
  have h : (L3318Lo i).toQ ≤ (L3318Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3318Hhi : ∀ i, ((L3318Cq i).toQ : ℝ) ≤ ((L3318Hi i).toQ : ℝ) := by
  intro i
  have h : (L3318Cq i).toQ ≤ (L3318Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3318Hwlo : ∀ i, ((L3318Cq i).toQ : ℝ) - ((L3318Lo i).toQ : ℝ) ≤ ((L3318Wq i).toQ : ℝ) := by
  intro i
  have h : (L3318Cq i).toQ - (L3318Lo i).toQ ≤ (L3318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3318Hwhi : ∀ i, ((L3318Hi i).toQ : ℝ) - ((L3318Cq i).toQ : ℝ) ≤ ((L3318Wq i).toQ : ℝ) := by
  intro i
  have h : (L3318Hi i).toQ - (L3318Cq i).toQ ≤ (L3318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3318Ctx : NLCtx L3318Cert :=
  mkCtx L3318Cert L3318Hlo L3318Hhi L3318Hwlo L3318Hwhi

/-- **The packed terminal accepts `L3318`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3318Term : pCheckTerm L3318W L3318Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3318TermPos : ∀ x ∈ L3318Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3318Ctx) L3318W_le L3318W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3318Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3318Shape pshapes_len)
    L3318Shape hpos hfoldPS L3318Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3318Bank {x : Fin 6 → ℝ} (hx : x ∈ L3318Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3318TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3319 -/

def L3319Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3319Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3319Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3319Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3319Cert : NLICert6 := mkRad2Cert L3319Lo L3319Hi L3319Cq L3319Wq

def L3319W : Fin 6 → PInt := rad2W L3319Cert

theorem L3319W_le : ∀ i, (L3319Cert.wq i).toQ ≤ (L3319W i).toQ := rad2W_le _

theorem L3319W_nonneg : ∀ i, 0 ≤ (L3319Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3319Wq i).toQ := by fin_cases i <;> norm_num [L3319Wq, QR.toQ]
  exact h

theorem L3319Shape : L3319Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3319Hlo : ∀ i, ((L3319Lo i).toQ : ℝ) ≤ ((L3319Cq i).toQ : ℝ) := by
  intro i
  have h : (L3319Lo i).toQ ≤ (L3319Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3319Hhi : ∀ i, ((L3319Cq i).toQ : ℝ) ≤ ((L3319Hi i).toQ : ℝ) := by
  intro i
  have h : (L3319Cq i).toQ ≤ (L3319Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3319Hwlo : ∀ i, ((L3319Cq i).toQ : ℝ) - ((L3319Lo i).toQ : ℝ) ≤ ((L3319Wq i).toQ : ℝ) := by
  intro i
  have h : (L3319Cq i).toQ - (L3319Lo i).toQ ≤ (L3319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3319Hwhi : ∀ i, ((L3319Hi i).toQ : ℝ) - ((L3319Cq i).toQ : ℝ) ≤ ((L3319Wq i).toQ : ℝ) := by
  intro i
  have h : (L3319Hi i).toQ - (L3319Cq i).toQ ≤ (L3319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3319Ctx : NLCtx L3319Cert :=
  mkCtx L3319Cert L3319Hlo L3319Hhi L3319Hwlo L3319Hwhi

/-- **The packed terminal accepts `L3319`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3319Term : pCheckTerm L3319W L3319Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3319TermPos : ∀ x ∈ L3319Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3319Ctx) L3319W_le L3319W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3319Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3319Shape pshapes_len)
    L3319Shape hpos hfoldPS L3319Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3319Bank {x : Fin 6 → ℝ} (hx : x ∈ L3319Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3319TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3320 -/

def L3320Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3320Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3320Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3320Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3320Cert : NLICert6 := mkRad2Cert L3320Lo L3320Hi L3320Cq L3320Wq

def L3320W : Fin 6 → PInt := rad2W L3320Cert

theorem L3320W_le : ∀ i, (L3320Cert.wq i).toQ ≤ (L3320W i).toQ := rad2W_le _

theorem L3320W_nonneg : ∀ i, 0 ≤ (L3320Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3320Wq i).toQ := by fin_cases i <;> norm_num [L3320Wq, QR.toQ]
  exact h

theorem L3320Shape : L3320Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3320Hlo : ∀ i, ((L3320Lo i).toQ : ℝ) ≤ ((L3320Cq i).toQ : ℝ) := by
  intro i
  have h : (L3320Lo i).toQ ≤ (L3320Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3320Hhi : ∀ i, ((L3320Cq i).toQ : ℝ) ≤ ((L3320Hi i).toQ : ℝ) := by
  intro i
  have h : (L3320Cq i).toQ ≤ (L3320Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3320Hwlo : ∀ i, ((L3320Cq i).toQ : ℝ) - ((L3320Lo i).toQ : ℝ) ≤ ((L3320Wq i).toQ : ℝ) := by
  intro i
  have h : (L3320Cq i).toQ - (L3320Lo i).toQ ≤ (L3320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3320Hwhi : ∀ i, ((L3320Hi i).toQ : ℝ) - ((L3320Cq i).toQ : ℝ) ≤ ((L3320Wq i).toQ : ℝ) := by
  intro i
  have h : (L3320Hi i).toQ - (L3320Cq i).toQ ≤ (L3320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3320Ctx : NLCtx L3320Cert :=
  mkCtx L3320Cert L3320Hlo L3320Hhi L3320Hwlo L3320Hwhi

/-- **The packed terminal accepts `L3320`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3320Term : pCheckTerm L3320W L3320Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3320TermPos : ∀ x ∈ L3320Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3320Ctx) L3320W_le L3320W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3320Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3320Shape pshapes_len)
    L3320Shape hpos hfoldPS L3320Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3320Bank {x : Fin 6 → ℝ} (hx : x ∈ L3320Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3320TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3321 -/

def L3321Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3321Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3321Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3321Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3321Cert : NLICert6 := mkRad2Cert L3321Lo L3321Hi L3321Cq L3321Wq

def L3321W : Fin 6 → PInt := rad2W L3321Cert

theorem L3321W_le : ∀ i, (L3321Cert.wq i).toQ ≤ (L3321W i).toQ := rad2W_le _

theorem L3321W_nonneg : ∀ i, 0 ≤ (L3321Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3321Wq i).toQ := by fin_cases i <;> norm_num [L3321Wq, QR.toQ]
  exact h

theorem L3321Shape : L3321Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3321Hlo : ∀ i, ((L3321Lo i).toQ : ℝ) ≤ ((L3321Cq i).toQ : ℝ) := by
  intro i
  have h : (L3321Lo i).toQ ≤ (L3321Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3321Hhi : ∀ i, ((L3321Cq i).toQ : ℝ) ≤ ((L3321Hi i).toQ : ℝ) := by
  intro i
  have h : (L3321Cq i).toQ ≤ (L3321Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3321Hwlo : ∀ i, ((L3321Cq i).toQ : ℝ) - ((L3321Lo i).toQ : ℝ) ≤ ((L3321Wq i).toQ : ℝ) := by
  intro i
  have h : (L3321Cq i).toQ - (L3321Lo i).toQ ≤ (L3321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3321Hwhi : ∀ i, ((L3321Hi i).toQ : ℝ) - ((L3321Cq i).toQ : ℝ) ≤ ((L3321Wq i).toQ : ℝ) := by
  intro i
  have h : (L3321Hi i).toQ - (L3321Cq i).toQ ≤ (L3321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3321Ctx : NLCtx L3321Cert :=
  mkCtx L3321Cert L3321Hlo L3321Hhi L3321Hwlo L3321Hwhi

/-- **The packed terminal accepts `L3321`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3321Term : pCheckTerm L3321W L3321Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3321TermPos : ∀ x ∈ L3321Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3321Ctx) L3321W_le L3321W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3321Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3321Shape pshapes_len)
    L3321Shape hpos hfoldPS L3321Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3321Bank {x : Fin 6 → ℝ} (hx : x ∈ L3321Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3321TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3322 -/

def L3322Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3322Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3322Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3322Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3322Cert : NLICert6 := mkRad2Cert L3322Lo L3322Hi L3322Cq L3322Wq

def L3322W : Fin 6 → PInt := rad2W L3322Cert

theorem L3322W_le : ∀ i, (L3322Cert.wq i).toQ ≤ (L3322W i).toQ := rad2W_le _

theorem L3322W_nonneg : ∀ i, 0 ≤ (L3322Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3322Wq i).toQ := by fin_cases i <;> norm_num [L3322Wq, QR.toQ]
  exact h

theorem L3322Shape : L3322Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3322Hlo : ∀ i, ((L3322Lo i).toQ : ℝ) ≤ ((L3322Cq i).toQ : ℝ) := by
  intro i
  have h : (L3322Lo i).toQ ≤ (L3322Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3322Hhi : ∀ i, ((L3322Cq i).toQ : ℝ) ≤ ((L3322Hi i).toQ : ℝ) := by
  intro i
  have h : (L3322Cq i).toQ ≤ (L3322Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3322Hwlo : ∀ i, ((L3322Cq i).toQ : ℝ) - ((L3322Lo i).toQ : ℝ) ≤ ((L3322Wq i).toQ : ℝ) := by
  intro i
  have h : (L3322Cq i).toQ - (L3322Lo i).toQ ≤ (L3322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3322Hwhi : ∀ i, ((L3322Hi i).toQ : ℝ) - ((L3322Cq i).toQ : ℝ) ≤ ((L3322Wq i).toQ : ℝ) := by
  intro i
  have h : (L3322Hi i).toQ - (L3322Cq i).toQ ≤ (L3322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3322Ctx : NLCtx L3322Cert :=
  mkCtx L3322Cert L3322Hlo L3322Hhi L3322Hwlo L3322Hwhi

/-- **The packed terminal accepts `L3322`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3322Term : pCheckTerm L3322W L3322Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3322TermPos : ∀ x ∈ L3322Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3322Ctx) L3322W_le L3322W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3322Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3322Shape pshapes_len)
    L3322Shape hpos hfoldPS L3322Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3322Bank {x : Fin 6 → ℝ} (hx : x ∈ L3322Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3322TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3323 -/

def L3323Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3323Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3323Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3323Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3323Cert : NLICert6 := mkRad2Cert L3323Lo L3323Hi L3323Cq L3323Wq

def L3323W : Fin 6 → PInt := rad2W L3323Cert

theorem L3323W_le : ∀ i, (L3323Cert.wq i).toQ ≤ (L3323W i).toQ := rad2W_le _

theorem L3323W_nonneg : ∀ i, 0 ≤ (L3323Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3323Wq i).toQ := by fin_cases i <;> norm_num [L3323Wq, QR.toQ]
  exact h

theorem L3323Shape : L3323Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3323Hlo : ∀ i, ((L3323Lo i).toQ : ℝ) ≤ ((L3323Cq i).toQ : ℝ) := by
  intro i
  have h : (L3323Lo i).toQ ≤ (L3323Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3323Hhi : ∀ i, ((L3323Cq i).toQ : ℝ) ≤ ((L3323Hi i).toQ : ℝ) := by
  intro i
  have h : (L3323Cq i).toQ ≤ (L3323Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3323Hwlo : ∀ i, ((L3323Cq i).toQ : ℝ) - ((L3323Lo i).toQ : ℝ) ≤ ((L3323Wq i).toQ : ℝ) := by
  intro i
  have h : (L3323Cq i).toQ - (L3323Lo i).toQ ≤ (L3323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3323Hwhi : ∀ i, ((L3323Hi i).toQ : ℝ) - ((L3323Cq i).toQ : ℝ) ≤ ((L3323Wq i).toQ : ℝ) := by
  intro i
  have h : (L3323Hi i).toQ - (L3323Cq i).toQ ≤ (L3323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3323Ctx : NLCtx L3323Cert :=
  mkCtx L3323Cert L3323Hlo L3323Hhi L3323Hwlo L3323Hwhi

/-- **The packed terminal accepts `L3323`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3323Term : pCheckTerm L3323W L3323Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3323TermPos : ∀ x ∈ L3323Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3323Ctx) L3323W_le L3323W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3323Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3323Shape pshapes_len)
    L3323Shape hpos hfoldPS L3323Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3323Bank {x : Fin 6 → ℝ} (hx : x ∈ L3323Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3323TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3324 -/

def L3324Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3324Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3324Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3324Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3324Cert : NLICert6 := mkRad2Cert L3324Lo L3324Hi L3324Cq L3324Wq

def L3324W : Fin 6 → PInt := rad2W L3324Cert

theorem L3324W_le : ∀ i, (L3324Cert.wq i).toQ ≤ (L3324W i).toQ := rad2W_le _

theorem L3324W_nonneg : ∀ i, 0 ≤ (L3324Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3324Wq i).toQ := by fin_cases i <;> norm_num [L3324Wq, QR.toQ]
  exact h

theorem L3324Shape : L3324Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3324Hlo : ∀ i, ((L3324Lo i).toQ : ℝ) ≤ ((L3324Cq i).toQ : ℝ) := by
  intro i
  have h : (L3324Lo i).toQ ≤ (L3324Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3324Hhi : ∀ i, ((L3324Cq i).toQ : ℝ) ≤ ((L3324Hi i).toQ : ℝ) := by
  intro i
  have h : (L3324Cq i).toQ ≤ (L3324Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3324Hwlo : ∀ i, ((L3324Cq i).toQ : ℝ) - ((L3324Lo i).toQ : ℝ) ≤ ((L3324Wq i).toQ : ℝ) := by
  intro i
  have h : (L3324Cq i).toQ - (L3324Lo i).toQ ≤ (L3324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3324Hwhi : ∀ i, ((L3324Hi i).toQ : ℝ) - ((L3324Cq i).toQ : ℝ) ≤ ((L3324Wq i).toQ : ℝ) := by
  intro i
  have h : (L3324Hi i).toQ - (L3324Cq i).toQ ≤ (L3324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3324Ctx : NLCtx L3324Cert :=
  mkCtx L3324Cert L3324Hlo L3324Hhi L3324Hwlo L3324Hwhi

/-- **The packed terminal accepts `L3324`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3324Term : pCheckTerm L3324W L3324Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3324TermPos : ∀ x ∈ L3324Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3324Ctx) L3324W_le L3324W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3324Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3324Shape pshapes_len)
    L3324Shape hpos hfoldPS L3324Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3324Bank {x : Fin 6 → ℝ} (hx : x ∈ L3324Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3324TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3325 -/

def L3325Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3325Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3325Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3325Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3325Cert : NLICert6 := mkRad2Cert L3325Lo L3325Hi L3325Cq L3325Wq

def L3325W : Fin 6 → PInt := rad2W L3325Cert

theorem L3325W_le : ∀ i, (L3325Cert.wq i).toQ ≤ (L3325W i).toQ := rad2W_le _

theorem L3325W_nonneg : ∀ i, 0 ≤ (L3325Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3325Wq i).toQ := by fin_cases i <;> norm_num [L3325Wq, QR.toQ]
  exact h

theorem L3325Shape : L3325Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3325Hlo : ∀ i, ((L3325Lo i).toQ : ℝ) ≤ ((L3325Cq i).toQ : ℝ) := by
  intro i
  have h : (L3325Lo i).toQ ≤ (L3325Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3325Hhi : ∀ i, ((L3325Cq i).toQ : ℝ) ≤ ((L3325Hi i).toQ : ℝ) := by
  intro i
  have h : (L3325Cq i).toQ ≤ (L3325Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3325Hwlo : ∀ i, ((L3325Cq i).toQ : ℝ) - ((L3325Lo i).toQ : ℝ) ≤ ((L3325Wq i).toQ : ℝ) := by
  intro i
  have h : (L3325Cq i).toQ - (L3325Lo i).toQ ≤ (L3325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3325Hwhi : ∀ i, ((L3325Hi i).toQ : ℝ) - ((L3325Cq i).toQ : ℝ) ≤ ((L3325Wq i).toQ : ℝ) := by
  intro i
  have h : (L3325Hi i).toQ - (L3325Cq i).toQ ≤ (L3325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3325Ctx : NLCtx L3325Cert :=
  mkCtx L3325Cert L3325Hlo L3325Hhi L3325Hwlo L3325Hwhi

/-- **The packed terminal accepts `L3325`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3325Term : pCheckTerm L3325W L3325Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3325TermPos : ∀ x ∈ L3325Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3325Ctx) L3325W_le L3325W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3325Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3325Shape pshapes_len)
    L3325Shape hpos hfoldPS L3325Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3325Bank {x : Fin 6 → ℝ} (hx : x ∈ L3325Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3325TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3326 -/

def L3326Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3326Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3326Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3326Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3326Cert : NLICert6 := mkRad2Cert L3326Lo L3326Hi L3326Cq L3326Wq

def L3326W : Fin 6 → PInt := rad2W L3326Cert

theorem L3326W_le : ∀ i, (L3326Cert.wq i).toQ ≤ (L3326W i).toQ := rad2W_le _

theorem L3326W_nonneg : ∀ i, 0 ≤ (L3326Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3326Wq i).toQ := by fin_cases i <;> norm_num [L3326Wq, QR.toQ]
  exact h

theorem L3326Shape : L3326Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3326Hlo : ∀ i, ((L3326Lo i).toQ : ℝ) ≤ ((L3326Cq i).toQ : ℝ) := by
  intro i
  have h : (L3326Lo i).toQ ≤ (L3326Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3326Hhi : ∀ i, ((L3326Cq i).toQ : ℝ) ≤ ((L3326Hi i).toQ : ℝ) := by
  intro i
  have h : (L3326Cq i).toQ ≤ (L3326Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3326Hwlo : ∀ i, ((L3326Cq i).toQ : ℝ) - ((L3326Lo i).toQ : ℝ) ≤ ((L3326Wq i).toQ : ℝ) := by
  intro i
  have h : (L3326Cq i).toQ - (L3326Lo i).toQ ≤ (L3326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3326Hwhi : ∀ i, ((L3326Hi i).toQ : ℝ) - ((L3326Cq i).toQ : ℝ) ≤ ((L3326Wq i).toQ : ℝ) := by
  intro i
  have h : (L3326Hi i).toQ - (L3326Cq i).toQ ≤ (L3326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3326Ctx : NLCtx L3326Cert :=
  mkCtx L3326Cert L3326Hlo L3326Hhi L3326Hwlo L3326Hwhi

/-- **The packed terminal accepts `L3326`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3326Term : pCheckTerm L3326W L3326Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3326TermPos : ∀ x ∈ L3326Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3326Ctx) L3326W_le L3326W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3326Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3326Shape pshapes_len)
    L3326Shape hpos hfoldPS L3326Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3326Bank {x : Fin 6 → ℝ} (hx : x ∈ L3326Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3326TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3327 -/

def L3327Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3327Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3327Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3327Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3327Cert : NLICert6 := mkRad2Cert L3327Lo L3327Hi L3327Cq L3327Wq

def L3327W : Fin 6 → PInt := rad2W L3327Cert

theorem L3327W_le : ∀ i, (L3327Cert.wq i).toQ ≤ (L3327W i).toQ := rad2W_le _

theorem L3327W_nonneg : ∀ i, 0 ≤ (L3327Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3327Wq i).toQ := by fin_cases i <;> norm_num [L3327Wq, QR.toQ]
  exact h

theorem L3327Shape : L3327Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3327Hlo : ∀ i, ((L3327Lo i).toQ : ℝ) ≤ ((L3327Cq i).toQ : ℝ) := by
  intro i
  have h : (L3327Lo i).toQ ≤ (L3327Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3327Hhi : ∀ i, ((L3327Cq i).toQ : ℝ) ≤ ((L3327Hi i).toQ : ℝ) := by
  intro i
  have h : (L3327Cq i).toQ ≤ (L3327Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3327Hwlo : ∀ i, ((L3327Cq i).toQ : ℝ) - ((L3327Lo i).toQ : ℝ) ≤ ((L3327Wq i).toQ : ℝ) := by
  intro i
  have h : (L3327Cq i).toQ - (L3327Lo i).toQ ≤ (L3327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3327Hwhi : ∀ i, ((L3327Hi i).toQ : ℝ) - ((L3327Cq i).toQ : ℝ) ≤ ((L3327Wq i).toQ : ℝ) := by
  intro i
  have h : (L3327Hi i).toQ - (L3327Cq i).toQ ≤ (L3327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3327Ctx : NLCtx L3327Cert :=
  mkCtx L3327Cert L3327Hlo L3327Hhi L3327Hwlo L3327Hwhi

/-- **The packed terminal accepts `L3327`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3327Term : pCheckTerm L3327W L3327Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3327TermPos : ∀ x ∈ L3327Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3327Ctx) L3327W_le L3327W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3327Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3327Shape pshapes_len)
    L3327Shape hpos hfoldPS L3327Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3327Bank {x : Fin 6 → ℝ} (hx : x ∈ L3327Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3327TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
