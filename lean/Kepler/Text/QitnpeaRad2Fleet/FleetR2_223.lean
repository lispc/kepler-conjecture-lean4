/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_223 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3568 -/

def L3568Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3568Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3568Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3568Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3568Cert : NLICert6 := mkRad2Cert L3568Lo L3568Hi L3568Cq L3568Wq

def L3568W : Fin 6 → PInt := rad2W L3568Cert

theorem L3568W_le : ∀ i, (L3568Cert.wq i).toQ ≤ (L3568W i).toQ := rad2W_le _

theorem L3568W_nonneg : ∀ i, 0 ≤ (L3568Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3568Wq i).toQ := by fin_cases i <;> norm_num [L3568Wq, QR.toQ]
  exact h

theorem L3568Shape : L3568Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3568Hlo : ∀ i, ((L3568Lo i).toQ : ℝ) ≤ ((L3568Cq i).toQ : ℝ) := by
  intro i
  have h : (L3568Lo i).toQ ≤ (L3568Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3568Hhi : ∀ i, ((L3568Cq i).toQ : ℝ) ≤ ((L3568Hi i).toQ : ℝ) := by
  intro i
  have h : (L3568Cq i).toQ ≤ (L3568Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3568Hwlo : ∀ i, ((L3568Cq i).toQ : ℝ) - ((L3568Lo i).toQ : ℝ) ≤ ((L3568Wq i).toQ : ℝ) := by
  intro i
  have h : (L3568Cq i).toQ - (L3568Lo i).toQ ≤ (L3568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3568Hwhi : ∀ i, ((L3568Hi i).toQ : ℝ) - ((L3568Cq i).toQ : ℝ) ≤ ((L3568Wq i).toQ : ℝ) := by
  intro i
  have h : (L3568Hi i).toQ - (L3568Cq i).toQ ≤ (L3568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3568Ctx : NLCtx L3568Cert :=
  mkCtx L3568Cert L3568Hlo L3568Hhi L3568Hwlo L3568Hwhi

/-- **The packed terminal accepts `L3568`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3568Term : pCheckTerm L3568W L3568Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3568TermPos : ∀ x ∈ L3568Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3568Ctx) L3568W_le L3568W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3568Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3568Shape pshapes_len)
    L3568Shape hpos hfoldPS L3568Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3568Bank {x : Fin 6 → ℝ} (hx : x ∈ L3568Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3568TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3569 -/

def L3569Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3569Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3569Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3569Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3569Cert : NLICert6 := mkRad2Cert L3569Lo L3569Hi L3569Cq L3569Wq

def L3569W : Fin 6 → PInt := rad2W L3569Cert

theorem L3569W_le : ∀ i, (L3569Cert.wq i).toQ ≤ (L3569W i).toQ := rad2W_le _

theorem L3569W_nonneg : ∀ i, 0 ≤ (L3569Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3569Wq i).toQ := by fin_cases i <;> norm_num [L3569Wq, QR.toQ]
  exact h

theorem L3569Shape : L3569Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3569Hlo : ∀ i, ((L3569Lo i).toQ : ℝ) ≤ ((L3569Cq i).toQ : ℝ) := by
  intro i
  have h : (L3569Lo i).toQ ≤ (L3569Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3569Hhi : ∀ i, ((L3569Cq i).toQ : ℝ) ≤ ((L3569Hi i).toQ : ℝ) := by
  intro i
  have h : (L3569Cq i).toQ ≤ (L3569Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3569Hwlo : ∀ i, ((L3569Cq i).toQ : ℝ) - ((L3569Lo i).toQ : ℝ) ≤ ((L3569Wq i).toQ : ℝ) := by
  intro i
  have h : (L3569Cq i).toQ - (L3569Lo i).toQ ≤ (L3569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3569Hwhi : ∀ i, ((L3569Hi i).toQ : ℝ) - ((L3569Cq i).toQ : ℝ) ≤ ((L3569Wq i).toQ : ℝ) := by
  intro i
  have h : (L3569Hi i).toQ - (L3569Cq i).toQ ≤ (L3569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3569Ctx : NLCtx L3569Cert :=
  mkCtx L3569Cert L3569Hlo L3569Hhi L3569Hwlo L3569Hwhi

/-- **The packed terminal accepts `L3569`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3569Term : pCheckTerm L3569W L3569Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3569TermPos : ∀ x ∈ L3569Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3569Ctx) L3569W_le L3569W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3569Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3569Shape pshapes_len)
    L3569Shape hpos hfoldPS L3569Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3569Bank {x : Fin 6 → ℝ} (hx : x ∈ L3569Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3569TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3570 -/

def L3570Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3570Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3570Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3570Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3570Cert : NLICert6 := mkRad2Cert L3570Lo L3570Hi L3570Cq L3570Wq

def L3570W : Fin 6 → PInt := rad2W L3570Cert

theorem L3570W_le : ∀ i, (L3570Cert.wq i).toQ ≤ (L3570W i).toQ := rad2W_le _

theorem L3570W_nonneg : ∀ i, 0 ≤ (L3570Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3570Wq i).toQ := by fin_cases i <;> norm_num [L3570Wq, QR.toQ]
  exact h

theorem L3570Shape : L3570Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3570Hlo : ∀ i, ((L3570Lo i).toQ : ℝ) ≤ ((L3570Cq i).toQ : ℝ) := by
  intro i
  have h : (L3570Lo i).toQ ≤ (L3570Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3570Hhi : ∀ i, ((L3570Cq i).toQ : ℝ) ≤ ((L3570Hi i).toQ : ℝ) := by
  intro i
  have h : (L3570Cq i).toQ ≤ (L3570Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3570Hwlo : ∀ i, ((L3570Cq i).toQ : ℝ) - ((L3570Lo i).toQ : ℝ) ≤ ((L3570Wq i).toQ : ℝ) := by
  intro i
  have h : (L3570Cq i).toQ - (L3570Lo i).toQ ≤ (L3570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3570Hwhi : ∀ i, ((L3570Hi i).toQ : ℝ) - ((L3570Cq i).toQ : ℝ) ≤ ((L3570Wq i).toQ : ℝ) := by
  intro i
  have h : (L3570Hi i).toQ - (L3570Cq i).toQ ≤ (L3570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3570Ctx : NLCtx L3570Cert :=
  mkCtx L3570Cert L3570Hlo L3570Hhi L3570Hwlo L3570Hwhi

/-- **The packed terminal accepts `L3570`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3570Term : pCheckTerm L3570W L3570Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3570TermPos : ∀ x ∈ L3570Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3570Ctx) L3570W_le L3570W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3570Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3570Shape pshapes_len)
    L3570Shape hpos hfoldPS L3570Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3570Bank {x : Fin 6 → ℝ} (hx : x ∈ L3570Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3570TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3571 -/

def L3571Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3571Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3571Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3571Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3571Cert : NLICert6 := mkRad2Cert L3571Lo L3571Hi L3571Cq L3571Wq

def L3571W : Fin 6 → PInt := rad2W L3571Cert

theorem L3571W_le : ∀ i, (L3571Cert.wq i).toQ ≤ (L3571W i).toQ := rad2W_le _

theorem L3571W_nonneg : ∀ i, 0 ≤ (L3571Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3571Wq i).toQ := by fin_cases i <;> norm_num [L3571Wq, QR.toQ]
  exact h

theorem L3571Shape : L3571Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3571Hlo : ∀ i, ((L3571Lo i).toQ : ℝ) ≤ ((L3571Cq i).toQ : ℝ) := by
  intro i
  have h : (L3571Lo i).toQ ≤ (L3571Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3571Hhi : ∀ i, ((L3571Cq i).toQ : ℝ) ≤ ((L3571Hi i).toQ : ℝ) := by
  intro i
  have h : (L3571Cq i).toQ ≤ (L3571Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3571Hwlo : ∀ i, ((L3571Cq i).toQ : ℝ) - ((L3571Lo i).toQ : ℝ) ≤ ((L3571Wq i).toQ : ℝ) := by
  intro i
  have h : (L3571Cq i).toQ - (L3571Lo i).toQ ≤ (L3571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3571Hwhi : ∀ i, ((L3571Hi i).toQ : ℝ) - ((L3571Cq i).toQ : ℝ) ≤ ((L3571Wq i).toQ : ℝ) := by
  intro i
  have h : (L3571Hi i).toQ - (L3571Cq i).toQ ≤ (L3571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3571Ctx : NLCtx L3571Cert :=
  mkCtx L3571Cert L3571Hlo L3571Hhi L3571Hwlo L3571Hwhi

/-- **The packed terminal accepts `L3571`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3571Term : pCheckTerm L3571W L3571Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3571TermPos : ∀ x ∈ L3571Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3571Ctx) L3571W_le L3571W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3571Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3571Shape pshapes_len)
    L3571Shape hpos hfoldPS L3571Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3571Bank {x : Fin 6 → ℝ} (hx : x ∈ L3571Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3571TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3572 -/

def L3572Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3572Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3572Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3572Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3572Cert : NLICert6 := mkRad2Cert L3572Lo L3572Hi L3572Cq L3572Wq

def L3572W : Fin 6 → PInt := rad2W L3572Cert

theorem L3572W_le : ∀ i, (L3572Cert.wq i).toQ ≤ (L3572W i).toQ := rad2W_le _

theorem L3572W_nonneg : ∀ i, 0 ≤ (L3572Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3572Wq i).toQ := by fin_cases i <;> norm_num [L3572Wq, QR.toQ]
  exact h

theorem L3572Shape : L3572Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3572Hlo : ∀ i, ((L3572Lo i).toQ : ℝ) ≤ ((L3572Cq i).toQ : ℝ) := by
  intro i
  have h : (L3572Lo i).toQ ≤ (L3572Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3572Hhi : ∀ i, ((L3572Cq i).toQ : ℝ) ≤ ((L3572Hi i).toQ : ℝ) := by
  intro i
  have h : (L3572Cq i).toQ ≤ (L3572Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3572Hwlo : ∀ i, ((L3572Cq i).toQ : ℝ) - ((L3572Lo i).toQ : ℝ) ≤ ((L3572Wq i).toQ : ℝ) := by
  intro i
  have h : (L3572Cq i).toQ - (L3572Lo i).toQ ≤ (L3572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3572Hwhi : ∀ i, ((L3572Hi i).toQ : ℝ) - ((L3572Cq i).toQ : ℝ) ≤ ((L3572Wq i).toQ : ℝ) := by
  intro i
  have h : (L3572Hi i).toQ - (L3572Cq i).toQ ≤ (L3572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3572Ctx : NLCtx L3572Cert :=
  mkCtx L3572Cert L3572Hlo L3572Hhi L3572Hwlo L3572Hwhi

/-- **The packed terminal accepts `L3572`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3572Term : pCheckTerm L3572W L3572Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3572TermPos : ∀ x ∈ L3572Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3572Ctx) L3572W_le L3572W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3572Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3572Shape pshapes_len)
    L3572Shape hpos hfoldPS L3572Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3572Bank {x : Fin 6 → ℝ} (hx : x ∈ L3572Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3572TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3573 -/

def L3573Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3573Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3573Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3573Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3573Cert : NLICert6 := mkRad2Cert L3573Lo L3573Hi L3573Cq L3573Wq

def L3573W : Fin 6 → PInt := rad2W L3573Cert

theorem L3573W_le : ∀ i, (L3573Cert.wq i).toQ ≤ (L3573W i).toQ := rad2W_le _

theorem L3573W_nonneg : ∀ i, 0 ≤ (L3573Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3573Wq i).toQ := by fin_cases i <;> norm_num [L3573Wq, QR.toQ]
  exact h

theorem L3573Shape : L3573Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3573Hlo : ∀ i, ((L3573Lo i).toQ : ℝ) ≤ ((L3573Cq i).toQ : ℝ) := by
  intro i
  have h : (L3573Lo i).toQ ≤ (L3573Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3573Hhi : ∀ i, ((L3573Cq i).toQ : ℝ) ≤ ((L3573Hi i).toQ : ℝ) := by
  intro i
  have h : (L3573Cq i).toQ ≤ (L3573Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3573Hwlo : ∀ i, ((L3573Cq i).toQ : ℝ) - ((L3573Lo i).toQ : ℝ) ≤ ((L3573Wq i).toQ : ℝ) := by
  intro i
  have h : (L3573Cq i).toQ - (L3573Lo i).toQ ≤ (L3573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3573Hwhi : ∀ i, ((L3573Hi i).toQ : ℝ) - ((L3573Cq i).toQ : ℝ) ≤ ((L3573Wq i).toQ : ℝ) := by
  intro i
  have h : (L3573Hi i).toQ - (L3573Cq i).toQ ≤ (L3573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3573Ctx : NLCtx L3573Cert :=
  mkCtx L3573Cert L3573Hlo L3573Hhi L3573Hwlo L3573Hwhi

/-- **The packed terminal accepts `L3573`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3573Term : pCheckTerm L3573W L3573Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3573TermPos : ∀ x ∈ L3573Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3573Ctx) L3573W_le L3573W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3573Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3573Shape pshapes_len)
    L3573Shape hpos hfoldPS L3573Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3573Bank {x : Fin 6 → ℝ} (hx : x ∈ L3573Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3573TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3574 -/

def L3574Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3574Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3574Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3574Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3574Cert : NLICert6 := mkRad2Cert L3574Lo L3574Hi L3574Cq L3574Wq

def L3574W : Fin 6 → PInt := rad2W L3574Cert

theorem L3574W_le : ∀ i, (L3574Cert.wq i).toQ ≤ (L3574W i).toQ := rad2W_le _

theorem L3574W_nonneg : ∀ i, 0 ≤ (L3574Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3574Wq i).toQ := by fin_cases i <;> norm_num [L3574Wq, QR.toQ]
  exact h

theorem L3574Shape : L3574Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3574Hlo : ∀ i, ((L3574Lo i).toQ : ℝ) ≤ ((L3574Cq i).toQ : ℝ) := by
  intro i
  have h : (L3574Lo i).toQ ≤ (L3574Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3574Hhi : ∀ i, ((L3574Cq i).toQ : ℝ) ≤ ((L3574Hi i).toQ : ℝ) := by
  intro i
  have h : (L3574Cq i).toQ ≤ (L3574Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3574Hwlo : ∀ i, ((L3574Cq i).toQ : ℝ) - ((L3574Lo i).toQ : ℝ) ≤ ((L3574Wq i).toQ : ℝ) := by
  intro i
  have h : (L3574Cq i).toQ - (L3574Lo i).toQ ≤ (L3574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3574Hwhi : ∀ i, ((L3574Hi i).toQ : ℝ) - ((L3574Cq i).toQ : ℝ) ≤ ((L3574Wq i).toQ : ℝ) := by
  intro i
  have h : (L3574Hi i).toQ - (L3574Cq i).toQ ≤ (L3574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3574Ctx : NLCtx L3574Cert :=
  mkCtx L3574Cert L3574Hlo L3574Hhi L3574Hwlo L3574Hwhi

/-- **The packed terminal accepts `L3574`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3574Term : pCheckTerm L3574W L3574Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3574TermPos : ∀ x ∈ L3574Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3574Ctx) L3574W_le L3574W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3574Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3574Shape pshapes_len)
    L3574Shape hpos hfoldPS L3574Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3574Bank {x : Fin 6 → ℝ} (hx : x ∈ L3574Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3574TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3575 -/

def L3575Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3575Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3575Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3575Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3575Cert : NLICert6 := mkRad2Cert L3575Lo L3575Hi L3575Cq L3575Wq

def L3575W : Fin 6 → PInt := rad2W L3575Cert

theorem L3575W_le : ∀ i, (L3575Cert.wq i).toQ ≤ (L3575W i).toQ := rad2W_le _

theorem L3575W_nonneg : ∀ i, 0 ≤ (L3575Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3575Wq i).toQ := by fin_cases i <;> norm_num [L3575Wq, QR.toQ]
  exact h

theorem L3575Shape : L3575Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3575Hlo : ∀ i, ((L3575Lo i).toQ : ℝ) ≤ ((L3575Cq i).toQ : ℝ) := by
  intro i
  have h : (L3575Lo i).toQ ≤ (L3575Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3575Hhi : ∀ i, ((L3575Cq i).toQ : ℝ) ≤ ((L3575Hi i).toQ : ℝ) := by
  intro i
  have h : (L3575Cq i).toQ ≤ (L3575Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3575Hwlo : ∀ i, ((L3575Cq i).toQ : ℝ) - ((L3575Lo i).toQ : ℝ) ≤ ((L3575Wq i).toQ : ℝ) := by
  intro i
  have h : (L3575Cq i).toQ - (L3575Lo i).toQ ≤ (L3575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3575Hwhi : ∀ i, ((L3575Hi i).toQ : ℝ) - ((L3575Cq i).toQ : ℝ) ≤ ((L3575Wq i).toQ : ℝ) := by
  intro i
  have h : (L3575Hi i).toQ - (L3575Cq i).toQ ≤ (L3575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3575Ctx : NLCtx L3575Cert :=
  mkCtx L3575Cert L3575Hlo L3575Hhi L3575Hwlo L3575Hwhi

/-- **The packed terminal accepts `L3575`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3575Term : pCheckTerm L3575W L3575Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3575TermPos : ∀ x ∈ L3575Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3575Ctx) L3575W_le L3575W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3575Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3575Shape pshapes_len)
    L3575Shape hpos hfoldPS L3575Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3575Bank {x : Fin 6 → ℝ} (hx : x ∈ L3575Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3575TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3576 -/

def L3576Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3576Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3576Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3576Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3576Cert : NLICert6 := mkRad2Cert L3576Lo L3576Hi L3576Cq L3576Wq

def L3576W : Fin 6 → PInt := rad2W L3576Cert

theorem L3576W_le : ∀ i, (L3576Cert.wq i).toQ ≤ (L3576W i).toQ := rad2W_le _

theorem L3576W_nonneg : ∀ i, 0 ≤ (L3576Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3576Wq i).toQ := by fin_cases i <;> norm_num [L3576Wq, QR.toQ]
  exact h

theorem L3576Shape : L3576Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3576Hlo : ∀ i, ((L3576Lo i).toQ : ℝ) ≤ ((L3576Cq i).toQ : ℝ) := by
  intro i
  have h : (L3576Lo i).toQ ≤ (L3576Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3576Hhi : ∀ i, ((L3576Cq i).toQ : ℝ) ≤ ((L3576Hi i).toQ : ℝ) := by
  intro i
  have h : (L3576Cq i).toQ ≤ (L3576Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3576Hwlo : ∀ i, ((L3576Cq i).toQ : ℝ) - ((L3576Lo i).toQ : ℝ) ≤ ((L3576Wq i).toQ : ℝ) := by
  intro i
  have h : (L3576Cq i).toQ - (L3576Lo i).toQ ≤ (L3576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3576Hwhi : ∀ i, ((L3576Hi i).toQ : ℝ) - ((L3576Cq i).toQ : ℝ) ≤ ((L3576Wq i).toQ : ℝ) := by
  intro i
  have h : (L3576Hi i).toQ - (L3576Cq i).toQ ≤ (L3576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3576Ctx : NLCtx L3576Cert :=
  mkCtx L3576Cert L3576Hlo L3576Hhi L3576Hwlo L3576Hwhi

/-- **The packed terminal accepts `L3576`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3576Term : pCheckTerm L3576W L3576Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3576TermPos : ∀ x ∈ L3576Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3576Ctx) L3576W_le L3576W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3576Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3576Shape pshapes_len)
    L3576Shape hpos hfoldPS L3576Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3576Bank {x : Fin 6 → ℝ} (hx : x ∈ L3576Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3576TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3577 -/

def L3577Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3577Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3577Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3577Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3577Cert : NLICert6 := mkRad2Cert L3577Lo L3577Hi L3577Cq L3577Wq

def L3577W : Fin 6 → PInt := rad2W L3577Cert

theorem L3577W_le : ∀ i, (L3577Cert.wq i).toQ ≤ (L3577W i).toQ := rad2W_le _

theorem L3577W_nonneg : ∀ i, 0 ≤ (L3577Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3577Wq i).toQ := by fin_cases i <;> norm_num [L3577Wq, QR.toQ]
  exact h

theorem L3577Shape : L3577Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3577Hlo : ∀ i, ((L3577Lo i).toQ : ℝ) ≤ ((L3577Cq i).toQ : ℝ) := by
  intro i
  have h : (L3577Lo i).toQ ≤ (L3577Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3577Hhi : ∀ i, ((L3577Cq i).toQ : ℝ) ≤ ((L3577Hi i).toQ : ℝ) := by
  intro i
  have h : (L3577Cq i).toQ ≤ (L3577Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3577Hwlo : ∀ i, ((L3577Cq i).toQ : ℝ) - ((L3577Lo i).toQ : ℝ) ≤ ((L3577Wq i).toQ : ℝ) := by
  intro i
  have h : (L3577Cq i).toQ - (L3577Lo i).toQ ≤ (L3577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3577Hwhi : ∀ i, ((L3577Hi i).toQ : ℝ) - ((L3577Cq i).toQ : ℝ) ≤ ((L3577Wq i).toQ : ℝ) := by
  intro i
  have h : (L3577Hi i).toQ - (L3577Cq i).toQ ≤ (L3577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3577Ctx : NLCtx L3577Cert :=
  mkCtx L3577Cert L3577Hlo L3577Hhi L3577Hwlo L3577Hwhi

/-- **The packed terminal accepts `L3577`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3577Term : pCheckTerm L3577W L3577Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3577TermPos : ∀ x ∈ L3577Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3577Ctx) L3577W_le L3577W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3577Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3577Shape pshapes_len)
    L3577Shape hpos hfoldPS L3577Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3577Bank {x : Fin 6 → ℝ} (hx : x ∈ L3577Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3577TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3578 -/

def L3578Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3578Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3578Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3578Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3578Cert : NLICert6 := mkRad2Cert L3578Lo L3578Hi L3578Cq L3578Wq

def L3578W : Fin 6 → PInt := rad2W L3578Cert

theorem L3578W_le : ∀ i, (L3578Cert.wq i).toQ ≤ (L3578W i).toQ := rad2W_le _

theorem L3578W_nonneg : ∀ i, 0 ≤ (L3578Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3578Wq i).toQ := by fin_cases i <;> norm_num [L3578Wq, QR.toQ]
  exact h

theorem L3578Shape : L3578Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3578Hlo : ∀ i, ((L3578Lo i).toQ : ℝ) ≤ ((L3578Cq i).toQ : ℝ) := by
  intro i
  have h : (L3578Lo i).toQ ≤ (L3578Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3578Hhi : ∀ i, ((L3578Cq i).toQ : ℝ) ≤ ((L3578Hi i).toQ : ℝ) := by
  intro i
  have h : (L3578Cq i).toQ ≤ (L3578Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3578Hwlo : ∀ i, ((L3578Cq i).toQ : ℝ) - ((L3578Lo i).toQ : ℝ) ≤ ((L3578Wq i).toQ : ℝ) := by
  intro i
  have h : (L3578Cq i).toQ - (L3578Lo i).toQ ≤ (L3578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3578Hwhi : ∀ i, ((L3578Hi i).toQ : ℝ) - ((L3578Cq i).toQ : ℝ) ≤ ((L3578Wq i).toQ : ℝ) := by
  intro i
  have h : (L3578Hi i).toQ - (L3578Cq i).toQ ≤ (L3578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3578Ctx : NLCtx L3578Cert :=
  mkCtx L3578Cert L3578Hlo L3578Hhi L3578Hwlo L3578Hwhi

/-- **The packed terminal accepts `L3578`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3578Term : pCheckTerm L3578W L3578Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3578TermPos : ∀ x ∈ L3578Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3578Ctx) L3578W_le L3578W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3578Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3578Shape pshapes_len)
    L3578Shape hpos hfoldPS L3578Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3578Bank {x : Fin 6 → ℝ} (hx : x ∈ L3578Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3578TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3579 -/

def L3579Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3579Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3579Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3579Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3579Cert : NLICert6 := mkRad2Cert L3579Lo L3579Hi L3579Cq L3579Wq

def L3579W : Fin 6 → PInt := rad2W L3579Cert

theorem L3579W_le : ∀ i, (L3579Cert.wq i).toQ ≤ (L3579W i).toQ := rad2W_le _

theorem L3579W_nonneg : ∀ i, 0 ≤ (L3579Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3579Wq i).toQ := by fin_cases i <;> norm_num [L3579Wq, QR.toQ]
  exact h

theorem L3579Shape : L3579Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3579Hlo : ∀ i, ((L3579Lo i).toQ : ℝ) ≤ ((L3579Cq i).toQ : ℝ) := by
  intro i
  have h : (L3579Lo i).toQ ≤ (L3579Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3579Hhi : ∀ i, ((L3579Cq i).toQ : ℝ) ≤ ((L3579Hi i).toQ : ℝ) := by
  intro i
  have h : (L3579Cq i).toQ ≤ (L3579Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3579Hwlo : ∀ i, ((L3579Cq i).toQ : ℝ) - ((L3579Lo i).toQ : ℝ) ≤ ((L3579Wq i).toQ : ℝ) := by
  intro i
  have h : (L3579Cq i).toQ - (L3579Lo i).toQ ≤ (L3579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3579Hwhi : ∀ i, ((L3579Hi i).toQ : ℝ) - ((L3579Cq i).toQ : ℝ) ≤ ((L3579Wq i).toQ : ℝ) := by
  intro i
  have h : (L3579Hi i).toQ - (L3579Cq i).toQ ≤ (L3579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3579Ctx : NLCtx L3579Cert :=
  mkCtx L3579Cert L3579Hlo L3579Hhi L3579Hwlo L3579Hwhi

/-- **The packed terminal accepts `L3579`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3579Term : pCheckTerm L3579W L3579Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3579TermPos : ∀ x ∈ L3579Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3579Ctx) L3579W_le L3579W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3579Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3579Shape pshapes_len)
    L3579Shape hpos hfoldPS L3579Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3579Bank {x : Fin 6 → ℝ} (hx : x ∈ L3579Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3579TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3580 -/

def L3580Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3580Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3580Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3580Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3580Cert : NLICert6 := mkRad2Cert L3580Lo L3580Hi L3580Cq L3580Wq

def L3580W : Fin 6 → PInt := rad2W L3580Cert

theorem L3580W_le : ∀ i, (L3580Cert.wq i).toQ ≤ (L3580W i).toQ := rad2W_le _

theorem L3580W_nonneg : ∀ i, 0 ≤ (L3580Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3580Wq i).toQ := by fin_cases i <;> norm_num [L3580Wq, QR.toQ]
  exact h

theorem L3580Shape : L3580Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3580Hlo : ∀ i, ((L3580Lo i).toQ : ℝ) ≤ ((L3580Cq i).toQ : ℝ) := by
  intro i
  have h : (L3580Lo i).toQ ≤ (L3580Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3580Hhi : ∀ i, ((L3580Cq i).toQ : ℝ) ≤ ((L3580Hi i).toQ : ℝ) := by
  intro i
  have h : (L3580Cq i).toQ ≤ (L3580Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3580Hwlo : ∀ i, ((L3580Cq i).toQ : ℝ) - ((L3580Lo i).toQ : ℝ) ≤ ((L3580Wq i).toQ : ℝ) := by
  intro i
  have h : (L3580Cq i).toQ - (L3580Lo i).toQ ≤ (L3580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3580Hwhi : ∀ i, ((L3580Hi i).toQ : ℝ) - ((L3580Cq i).toQ : ℝ) ≤ ((L3580Wq i).toQ : ℝ) := by
  intro i
  have h : (L3580Hi i).toQ - (L3580Cq i).toQ ≤ (L3580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3580Ctx : NLCtx L3580Cert :=
  mkCtx L3580Cert L3580Hlo L3580Hhi L3580Hwlo L3580Hwhi

/-- **The packed terminal accepts `L3580`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3580Term : pCheckTerm L3580W L3580Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3580TermPos : ∀ x ∈ L3580Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3580Ctx) L3580W_le L3580W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3580Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3580Shape pshapes_len)
    L3580Shape hpos hfoldPS L3580Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3580Bank {x : Fin 6 → ℝ} (hx : x ∈ L3580Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3580TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3581 -/

def L3581Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3581Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3581Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3581Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3581Cert : NLICert6 := mkRad2Cert L3581Lo L3581Hi L3581Cq L3581Wq

def L3581W : Fin 6 → PInt := rad2W L3581Cert

theorem L3581W_le : ∀ i, (L3581Cert.wq i).toQ ≤ (L3581W i).toQ := rad2W_le _

theorem L3581W_nonneg : ∀ i, 0 ≤ (L3581Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3581Wq i).toQ := by fin_cases i <;> norm_num [L3581Wq, QR.toQ]
  exact h

theorem L3581Shape : L3581Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3581Hlo : ∀ i, ((L3581Lo i).toQ : ℝ) ≤ ((L3581Cq i).toQ : ℝ) := by
  intro i
  have h : (L3581Lo i).toQ ≤ (L3581Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3581Hhi : ∀ i, ((L3581Cq i).toQ : ℝ) ≤ ((L3581Hi i).toQ : ℝ) := by
  intro i
  have h : (L3581Cq i).toQ ≤ (L3581Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3581Hwlo : ∀ i, ((L3581Cq i).toQ : ℝ) - ((L3581Lo i).toQ : ℝ) ≤ ((L3581Wq i).toQ : ℝ) := by
  intro i
  have h : (L3581Cq i).toQ - (L3581Lo i).toQ ≤ (L3581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3581Hwhi : ∀ i, ((L3581Hi i).toQ : ℝ) - ((L3581Cq i).toQ : ℝ) ≤ ((L3581Wq i).toQ : ℝ) := by
  intro i
  have h : (L3581Hi i).toQ - (L3581Cq i).toQ ≤ (L3581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3581Ctx : NLCtx L3581Cert :=
  mkCtx L3581Cert L3581Hlo L3581Hhi L3581Hwlo L3581Hwhi

/-- **The packed terminal accepts `L3581`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3581Term : pCheckTerm L3581W L3581Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3581TermPos : ∀ x ∈ L3581Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3581Ctx) L3581W_le L3581W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3581Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3581Shape pshapes_len)
    L3581Shape hpos hfoldPS L3581Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3581Bank {x : Fin 6 → ℝ} (hx : x ∈ L3581Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3581TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3582 -/

def L3582Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3582Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3582Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3582Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3582Cert : NLICert6 := mkRad2Cert L3582Lo L3582Hi L3582Cq L3582Wq

def L3582W : Fin 6 → PInt := rad2W L3582Cert

theorem L3582W_le : ∀ i, (L3582Cert.wq i).toQ ≤ (L3582W i).toQ := rad2W_le _

theorem L3582W_nonneg : ∀ i, 0 ≤ (L3582Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3582Wq i).toQ := by fin_cases i <;> norm_num [L3582Wq, QR.toQ]
  exact h

theorem L3582Shape : L3582Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3582Hlo : ∀ i, ((L3582Lo i).toQ : ℝ) ≤ ((L3582Cq i).toQ : ℝ) := by
  intro i
  have h : (L3582Lo i).toQ ≤ (L3582Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3582Hhi : ∀ i, ((L3582Cq i).toQ : ℝ) ≤ ((L3582Hi i).toQ : ℝ) := by
  intro i
  have h : (L3582Cq i).toQ ≤ (L3582Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3582Hwlo : ∀ i, ((L3582Cq i).toQ : ℝ) - ((L3582Lo i).toQ : ℝ) ≤ ((L3582Wq i).toQ : ℝ) := by
  intro i
  have h : (L3582Cq i).toQ - (L3582Lo i).toQ ≤ (L3582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3582Hwhi : ∀ i, ((L3582Hi i).toQ : ℝ) - ((L3582Cq i).toQ : ℝ) ≤ ((L3582Wq i).toQ : ℝ) := by
  intro i
  have h : (L3582Hi i).toQ - (L3582Cq i).toQ ≤ (L3582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3582Ctx : NLCtx L3582Cert :=
  mkCtx L3582Cert L3582Hlo L3582Hhi L3582Hwlo L3582Hwhi

/-- **The packed terminal accepts `L3582`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3582Term : pCheckTerm L3582W L3582Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3582TermPos : ∀ x ∈ L3582Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3582Ctx) L3582W_le L3582W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3582Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3582Shape pshapes_len)
    L3582Shape hpos hfoldPS L3582Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3582Bank {x : Fin 6 → ℝ} (hx : x ∈ L3582Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3582TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3583 -/

def L3583Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3583Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3583Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3583Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3583Cert : NLICert6 := mkRad2Cert L3583Lo L3583Hi L3583Cq L3583Wq

def L3583W : Fin 6 → PInt := rad2W L3583Cert

theorem L3583W_le : ∀ i, (L3583Cert.wq i).toQ ≤ (L3583W i).toQ := rad2W_le _

theorem L3583W_nonneg : ∀ i, 0 ≤ (L3583Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3583Wq i).toQ := by fin_cases i <;> norm_num [L3583Wq, QR.toQ]
  exact h

theorem L3583Shape : L3583Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3583Hlo : ∀ i, ((L3583Lo i).toQ : ℝ) ≤ ((L3583Cq i).toQ : ℝ) := by
  intro i
  have h : (L3583Lo i).toQ ≤ (L3583Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3583Hhi : ∀ i, ((L3583Cq i).toQ : ℝ) ≤ ((L3583Hi i).toQ : ℝ) := by
  intro i
  have h : (L3583Cq i).toQ ≤ (L3583Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3583Hwlo : ∀ i, ((L3583Cq i).toQ : ℝ) - ((L3583Lo i).toQ : ℝ) ≤ ((L3583Wq i).toQ : ℝ) := by
  intro i
  have h : (L3583Cq i).toQ - (L3583Lo i).toQ ≤ (L3583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3583Hwhi : ∀ i, ((L3583Hi i).toQ : ℝ) - ((L3583Cq i).toQ : ℝ) ≤ ((L3583Wq i).toQ : ℝ) := by
  intro i
  have h : (L3583Hi i).toQ - (L3583Cq i).toQ ≤ (L3583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3583Ctx : NLCtx L3583Cert :=
  mkCtx L3583Cert L3583Hlo L3583Hhi L3583Hwlo L3583Hwhi

/-- **The packed terminal accepts `L3583`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3583Term : pCheckTerm L3583W L3583Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3583TermPos : ∀ x ∈ L3583Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3583Ctx) L3583W_le L3583W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3583Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3583Shape pshapes_len)
    L3583Shape hpos hfoldPS L3583Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3583Bank {x : Fin 6 → ℝ} (hx : x ∈ L3583Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3583TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
