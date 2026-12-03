/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_098 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1568 -/

def L1568Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1568Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1568Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1568Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1568Cert : NLICert6 := mkRad2Cert L1568Lo L1568Hi L1568Cq L1568Wq

def L1568W : Fin 6 → PInt := rad2W L1568Cert

theorem L1568W_le : ∀ i, (L1568Cert.wq i).toQ ≤ (L1568W i).toQ := rad2W_le _

theorem L1568W_nonneg : ∀ i, 0 ≤ (L1568Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1568Wq i).toQ := by fin_cases i <;> norm_num [L1568Wq, QR.toQ]
  exact h

theorem L1568Shape : L1568Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1568Hlo : ∀ i, ((L1568Lo i).toQ : ℝ) ≤ ((L1568Cq i).toQ : ℝ) := by
  intro i
  have h : (L1568Lo i).toQ ≤ (L1568Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1568Hhi : ∀ i, ((L1568Cq i).toQ : ℝ) ≤ ((L1568Hi i).toQ : ℝ) := by
  intro i
  have h : (L1568Cq i).toQ ≤ (L1568Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1568Hwlo : ∀ i, ((L1568Cq i).toQ : ℝ) - ((L1568Lo i).toQ : ℝ) ≤ ((L1568Wq i).toQ : ℝ) := by
  intro i
  have h : (L1568Cq i).toQ - (L1568Lo i).toQ ≤ (L1568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1568Hwhi : ∀ i, ((L1568Hi i).toQ : ℝ) - ((L1568Cq i).toQ : ℝ) ≤ ((L1568Wq i).toQ : ℝ) := by
  intro i
  have h : (L1568Hi i).toQ - (L1568Cq i).toQ ≤ (L1568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1568Ctx : NLCtx L1568Cert :=
  mkCtx L1568Cert L1568Hlo L1568Hhi L1568Hwlo L1568Hwhi

/-- **The packed terminal accepts `L1568`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1568Term : pCheckTerm L1568W L1568Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1568TermPos : ∀ x ∈ L1568Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1568Ctx) L1568W_le L1568W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1568Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1568Shape pshapes_len)
    L1568Shape hpos hfoldPS L1568Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1568Bank {x : Fin 6 → ℝ} (hx : x ∈ L1568Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1568TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1569 -/

def L1569Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1569Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1569Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1569Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1569Cert : NLICert6 := mkRad2Cert L1569Lo L1569Hi L1569Cq L1569Wq

def L1569W : Fin 6 → PInt := rad2W L1569Cert

theorem L1569W_le : ∀ i, (L1569Cert.wq i).toQ ≤ (L1569W i).toQ := rad2W_le _

theorem L1569W_nonneg : ∀ i, 0 ≤ (L1569Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1569Wq i).toQ := by fin_cases i <;> norm_num [L1569Wq, QR.toQ]
  exact h

theorem L1569Shape : L1569Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1569Hlo : ∀ i, ((L1569Lo i).toQ : ℝ) ≤ ((L1569Cq i).toQ : ℝ) := by
  intro i
  have h : (L1569Lo i).toQ ≤ (L1569Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1569Hhi : ∀ i, ((L1569Cq i).toQ : ℝ) ≤ ((L1569Hi i).toQ : ℝ) := by
  intro i
  have h : (L1569Cq i).toQ ≤ (L1569Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1569Hwlo : ∀ i, ((L1569Cq i).toQ : ℝ) - ((L1569Lo i).toQ : ℝ) ≤ ((L1569Wq i).toQ : ℝ) := by
  intro i
  have h : (L1569Cq i).toQ - (L1569Lo i).toQ ≤ (L1569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1569Hwhi : ∀ i, ((L1569Hi i).toQ : ℝ) - ((L1569Cq i).toQ : ℝ) ≤ ((L1569Wq i).toQ : ℝ) := by
  intro i
  have h : (L1569Hi i).toQ - (L1569Cq i).toQ ≤ (L1569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1569Ctx : NLCtx L1569Cert :=
  mkCtx L1569Cert L1569Hlo L1569Hhi L1569Hwlo L1569Hwhi

/-- **The packed terminal accepts `L1569`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1569Term : pCheckTerm L1569W L1569Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1569TermPos : ∀ x ∈ L1569Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1569Ctx) L1569W_le L1569W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1569Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1569Shape pshapes_len)
    L1569Shape hpos hfoldPS L1569Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1569Bank {x : Fin 6 → ℝ} (hx : x ∈ L1569Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1569TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1570 -/

def L1570Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1570Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1570Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1570Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1570Cert : NLICert6 := mkRad2Cert L1570Lo L1570Hi L1570Cq L1570Wq

def L1570W : Fin 6 → PInt := rad2W L1570Cert

theorem L1570W_le : ∀ i, (L1570Cert.wq i).toQ ≤ (L1570W i).toQ := rad2W_le _

theorem L1570W_nonneg : ∀ i, 0 ≤ (L1570Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1570Wq i).toQ := by fin_cases i <;> norm_num [L1570Wq, QR.toQ]
  exact h

theorem L1570Shape : L1570Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1570Hlo : ∀ i, ((L1570Lo i).toQ : ℝ) ≤ ((L1570Cq i).toQ : ℝ) := by
  intro i
  have h : (L1570Lo i).toQ ≤ (L1570Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1570Hhi : ∀ i, ((L1570Cq i).toQ : ℝ) ≤ ((L1570Hi i).toQ : ℝ) := by
  intro i
  have h : (L1570Cq i).toQ ≤ (L1570Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1570Hwlo : ∀ i, ((L1570Cq i).toQ : ℝ) - ((L1570Lo i).toQ : ℝ) ≤ ((L1570Wq i).toQ : ℝ) := by
  intro i
  have h : (L1570Cq i).toQ - (L1570Lo i).toQ ≤ (L1570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1570Hwhi : ∀ i, ((L1570Hi i).toQ : ℝ) - ((L1570Cq i).toQ : ℝ) ≤ ((L1570Wq i).toQ : ℝ) := by
  intro i
  have h : (L1570Hi i).toQ - (L1570Cq i).toQ ≤ (L1570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1570Ctx : NLCtx L1570Cert :=
  mkCtx L1570Cert L1570Hlo L1570Hhi L1570Hwlo L1570Hwhi

/-- **The packed terminal accepts `L1570`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1570Term : pCheckTerm L1570W L1570Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1570TermPos : ∀ x ∈ L1570Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1570Ctx) L1570W_le L1570W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1570Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1570Shape pshapes_len)
    L1570Shape hpos hfoldPS L1570Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1570Bank {x : Fin 6 → ℝ} (hx : x ∈ L1570Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1570TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1571 -/

def L1571Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1571Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1571Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1571Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1571Cert : NLICert6 := mkRad2Cert L1571Lo L1571Hi L1571Cq L1571Wq

def L1571W : Fin 6 → PInt := rad2W L1571Cert

theorem L1571W_le : ∀ i, (L1571Cert.wq i).toQ ≤ (L1571W i).toQ := rad2W_le _

theorem L1571W_nonneg : ∀ i, 0 ≤ (L1571Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1571Wq i).toQ := by fin_cases i <;> norm_num [L1571Wq, QR.toQ]
  exact h

theorem L1571Shape : L1571Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1571Hlo : ∀ i, ((L1571Lo i).toQ : ℝ) ≤ ((L1571Cq i).toQ : ℝ) := by
  intro i
  have h : (L1571Lo i).toQ ≤ (L1571Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1571Hhi : ∀ i, ((L1571Cq i).toQ : ℝ) ≤ ((L1571Hi i).toQ : ℝ) := by
  intro i
  have h : (L1571Cq i).toQ ≤ (L1571Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1571Hwlo : ∀ i, ((L1571Cq i).toQ : ℝ) - ((L1571Lo i).toQ : ℝ) ≤ ((L1571Wq i).toQ : ℝ) := by
  intro i
  have h : (L1571Cq i).toQ - (L1571Lo i).toQ ≤ (L1571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1571Hwhi : ∀ i, ((L1571Hi i).toQ : ℝ) - ((L1571Cq i).toQ : ℝ) ≤ ((L1571Wq i).toQ : ℝ) := by
  intro i
  have h : (L1571Hi i).toQ - (L1571Cq i).toQ ≤ (L1571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1571Ctx : NLCtx L1571Cert :=
  mkCtx L1571Cert L1571Hlo L1571Hhi L1571Hwlo L1571Hwhi

/-- **The packed terminal accepts `L1571`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1571Term : pCheckTerm L1571W L1571Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1571TermPos : ∀ x ∈ L1571Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1571Ctx) L1571W_le L1571W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1571Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1571Shape pshapes_len)
    L1571Shape hpos hfoldPS L1571Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1571Bank {x : Fin 6 → ℝ} (hx : x ∈ L1571Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1571TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1572 -/

def L1572Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1572Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1572Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1572Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1572Cert : NLICert6 := mkRad2Cert L1572Lo L1572Hi L1572Cq L1572Wq

def L1572W : Fin 6 → PInt := rad2W L1572Cert

theorem L1572W_le : ∀ i, (L1572Cert.wq i).toQ ≤ (L1572W i).toQ := rad2W_le _

theorem L1572W_nonneg : ∀ i, 0 ≤ (L1572Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1572Wq i).toQ := by fin_cases i <;> norm_num [L1572Wq, QR.toQ]
  exact h

theorem L1572Shape : L1572Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1572Hlo : ∀ i, ((L1572Lo i).toQ : ℝ) ≤ ((L1572Cq i).toQ : ℝ) := by
  intro i
  have h : (L1572Lo i).toQ ≤ (L1572Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1572Hhi : ∀ i, ((L1572Cq i).toQ : ℝ) ≤ ((L1572Hi i).toQ : ℝ) := by
  intro i
  have h : (L1572Cq i).toQ ≤ (L1572Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1572Hwlo : ∀ i, ((L1572Cq i).toQ : ℝ) - ((L1572Lo i).toQ : ℝ) ≤ ((L1572Wq i).toQ : ℝ) := by
  intro i
  have h : (L1572Cq i).toQ - (L1572Lo i).toQ ≤ (L1572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1572Hwhi : ∀ i, ((L1572Hi i).toQ : ℝ) - ((L1572Cq i).toQ : ℝ) ≤ ((L1572Wq i).toQ : ℝ) := by
  intro i
  have h : (L1572Hi i).toQ - (L1572Cq i).toQ ≤ (L1572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1572Ctx : NLCtx L1572Cert :=
  mkCtx L1572Cert L1572Hlo L1572Hhi L1572Hwlo L1572Hwhi

/-- **The packed terminal accepts `L1572`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1572Term : pCheckTerm L1572W L1572Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1572TermPos : ∀ x ∈ L1572Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1572Ctx) L1572W_le L1572W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1572Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1572Shape pshapes_len)
    L1572Shape hpos hfoldPS L1572Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1572Bank {x : Fin 6 → ℝ} (hx : x ∈ L1572Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1572TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1573 -/

def L1573Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1573Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1573Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1573Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1573Cert : NLICert6 := mkRad2Cert L1573Lo L1573Hi L1573Cq L1573Wq

def L1573W : Fin 6 → PInt := rad2W L1573Cert

theorem L1573W_le : ∀ i, (L1573Cert.wq i).toQ ≤ (L1573W i).toQ := rad2W_le _

theorem L1573W_nonneg : ∀ i, 0 ≤ (L1573Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1573Wq i).toQ := by fin_cases i <;> norm_num [L1573Wq, QR.toQ]
  exact h

theorem L1573Shape : L1573Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1573Hlo : ∀ i, ((L1573Lo i).toQ : ℝ) ≤ ((L1573Cq i).toQ : ℝ) := by
  intro i
  have h : (L1573Lo i).toQ ≤ (L1573Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1573Hhi : ∀ i, ((L1573Cq i).toQ : ℝ) ≤ ((L1573Hi i).toQ : ℝ) := by
  intro i
  have h : (L1573Cq i).toQ ≤ (L1573Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1573Hwlo : ∀ i, ((L1573Cq i).toQ : ℝ) - ((L1573Lo i).toQ : ℝ) ≤ ((L1573Wq i).toQ : ℝ) := by
  intro i
  have h : (L1573Cq i).toQ - (L1573Lo i).toQ ≤ (L1573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1573Hwhi : ∀ i, ((L1573Hi i).toQ : ℝ) - ((L1573Cq i).toQ : ℝ) ≤ ((L1573Wq i).toQ : ℝ) := by
  intro i
  have h : (L1573Hi i).toQ - (L1573Cq i).toQ ≤ (L1573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1573Ctx : NLCtx L1573Cert :=
  mkCtx L1573Cert L1573Hlo L1573Hhi L1573Hwlo L1573Hwhi

/-- **The packed terminal accepts `L1573`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1573Term : pCheckTerm L1573W L1573Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1573TermPos : ∀ x ∈ L1573Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1573Ctx) L1573W_le L1573W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1573Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1573Shape pshapes_len)
    L1573Shape hpos hfoldPS L1573Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1573Bank {x : Fin 6 → ℝ} (hx : x ∈ L1573Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1573TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1574 -/

def L1574Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1574Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1574Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1574Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1574Cert : NLICert6 := mkRad2Cert L1574Lo L1574Hi L1574Cq L1574Wq

def L1574W : Fin 6 → PInt := rad2W L1574Cert

theorem L1574W_le : ∀ i, (L1574Cert.wq i).toQ ≤ (L1574W i).toQ := rad2W_le _

theorem L1574W_nonneg : ∀ i, 0 ≤ (L1574Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1574Wq i).toQ := by fin_cases i <;> norm_num [L1574Wq, QR.toQ]
  exact h

theorem L1574Shape : L1574Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1574Hlo : ∀ i, ((L1574Lo i).toQ : ℝ) ≤ ((L1574Cq i).toQ : ℝ) := by
  intro i
  have h : (L1574Lo i).toQ ≤ (L1574Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1574Hhi : ∀ i, ((L1574Cq i).toQ : ℝ) ≤ ((L1574Hi i).toQ : ℝ) := by
  intro i
  have h : (L1574Cq i).toQ ≤ (L1574Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1574Hwlo : ∀ i, ((L1574Cq i).toQ : ℝ) - ((L1574Lo i).toQ : ℝ) ≤ ((L1574Wq i).toQ : ℝ) := by
  intro i
  have h : (L1574Cq i).toQ - (L1574Lo i).toQ ≤ (L1574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1574Hwhi : ∀ i, ((L1574Hi i).toQ : ℝ) - ((L1574Cq i).toQ : ℝ) ≤ ((L1574Wq i).toQ : ℝ) := by
  intro i
  have h : (L1574Hi i).toQ - (L1574Cq i).toQ ≤ (L1574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1574Ctx : NLCtx L1574Cert :=
  mkCtx L1574Cert L1574Hlo L1574Hhi L1574Hwlo L1574Hwhi

/-- **The packed terminal accepts `L1574`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1574Term : pCheckTerm L1574W L1574Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1574TermPos : ∀ x ∈ L1574Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1574Ctx) L1574W_le L1574W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1574Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1574Shape pshapes_len)
    L1574Shape hpos hfoldPS L1574Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1574Bank {x : Fin 6 → ℝ} (hx : x ∈ L1574Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1574TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1575 -/

def L1575Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1575Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1575Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1575Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1575Cert : NLICert6 := mkRad2Cert L1575Lo L1575Hi L1575Cq L1575Wq

def L1575W : Fin 6 → PInt := rad2W L1575Cert

theorem L1575W_le : ∀ i, (L1575Cert.wq i).toQ ≤ (L1575W i).toQ := rad2W_le _

theorem L1575W_nonneg : ∀ i, 0 ≤ (L1575Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1575Wq i).toQ := by fin_cases i <;> norm_num [L1575Wq, QR.toQ]
  exact h

theorem L1575Shape : L1575Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1575Hlo : ∀ i, ((L1575Lo i).toQ : ℝ) ≤ ((L1575Cq i).toQ : ℝ) := by
  intro i
  have h : (L1575Lo i).toQ ≤ (L1575Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1575Hhi : ∀ i, ((L1575Cq i).toQ : ℝ) ≤ ((L1575Hi i).toQ : ℝ) := by
  intro i
  have h : (L1575Cq i).toQ ≤ (L1575Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1575Hwlo : ∀ i, ((L1575Cq i).toQ : ℝ) - ((L1575Lo i).toQ : ℝ) ≤ ((L1575Wq i).toQ : ℝ) := by
  intro i
  have h : (L1575Cq i).toQ - (L1575Lo i).toQ ≤ (L1575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1575Hwhi : ∀ i, ((L1575Hi i).toQ : ℝ) - ((L1575Cq i).toQ : ℝ) ≤ ((L1575Wq i).toQ : ℝ) := by
  intro i
  have h : (L1575Hi i).toQ - (L1575Cq i).toQ ≤ (L1575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1575Ctx : NLCtx L1575Cert :=
  mkCtx L1575Cert L1575Hlo L1575Hhi L1575Hwlo L1575Hwhi

/-- **The packed terminal accepts `L1575`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1575Term : pCheckTerm L1575W L1575Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1575TermPos : ∀ x ∈ L1575Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1575Ctx) L1575W_le L1575W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1575Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1575Shape pshapes_len)
    L1575Shape hpos hfoldPS L1575Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1575Bank {x : Fin 6 → ℝ} (hx : x ∈ L1575Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1575TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1576 -/

def L1576Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1576Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1576Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1576Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1576Cert : NLICert6 := mkRad2Cert L1576Lo L1576Hi L1576Cq L1576Wq

def L1576W : Fin 6 → PInt := rad2W L1576Cert

theorem L1576W_le : ∀ i, (L1576Cert.wq i).toQ ≤ (L1576W i).toQ := rad2W_le _

theorem L1576W_nonneg : ∀ i, 0 ≤ (L1576Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1576Wq i).toQ := by fin_cases i <;> norm_num [L1576Wq, QR.toQ]
  exact h

theorem L1576Shape : L1576Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1576Hlo : ∀ i, ((L1576Lo i).toQ : ℝ) ≤ ((L1576Cq i).toQ : ℝ) := by
  intro i
  have h : (L1576Lo i).toQ ≤ (L1576Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1576Hhi : ∀ i, ((L1576Cq i).toQ : ℝ) ≤ ((L1576Hi i).toQ : ℝ) := by
  intro i
  have h : (L1576Cq i).toQ ≤ (L1576Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1576Hwlo : ∀ i, ((L1576Cq i).toQ : ℝ) - ((L1576Lo i).toQ : ℝ) ≤ ((L1576Wq i).toQ : ℝ) := by
  intro i
  have h : (L1576Cq i).toQ - (L1576Lo i).toQ ≤ (L1576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1576Hwhi : ∀ i, ((L1576Hi i).toQ : ℝ) - ((L1576Cq i).toQ : ℝ) ≤ ((L1576Wq i).toQ : ℝ) := by
  intro i
  have h : (L1576Hi i).toQ - (L1576Cq i).toQ ≤ (L1576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1576Ctx : NLCtx L1576Cert :=
  mkCtx L1576Cert L1576Hlo L1576Hhi L1576Hwlo L1576Hwhi

/-- **The packed terminal accepts `L1576`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1576Term : pCheckTerm L1576W L1576Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1576TermPos : ∀ x ∈ L1576Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1576Ctx) L1576W_le L1576W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1576Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1576Shape pshapes_len)
    L1576Shape hpos hfoldPS L1576Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1576Bank {x : Fin 6 → ℝ} (hx : x ∈ L1576Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1576TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1577 -/

def L1577Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1577Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1577Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1577Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1577Cert : NLICert6 := mkRad2Cert L1577Lo L1577Hi L1577Cq L1577Wq

def L1577W : Fin 6 → PInt := rad2W L1577Cert

theorem L1577W_le : ∀ i, (L1577Cert.wq i).toQ ≤ (L1577W i).toQ := rad2W_le _

theorem L1577W_nonneg : ∀ i, 0 ≤ (L1577Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1577Wq i).toQ := by fin_cases i <;> norm_num [L1577Wq, QR.toQ]
  exact h

theorem L1577Shape : L1577Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1577Hlo : ∀ i, ((L1577Lo i).toQ : ℝ) ≤ ((L1577Cq i).toQ : ℝ) := by
  intro i
  have h : (L1577Lo i).toQ ≤ (L1577Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1577Hhi : ∀ i, ((L1577Cq i).toQ : ℝ) ≤ ((L1577Hi i).toQ : ℝ) := by
  intro i
  have h : (L1577Cq i).toQ ≤ (L1577Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1577Hwlo : ∀ i, ((L1577Cq i).toQ : ℝ) - ((L1577Lo i).toQ : ℝ) ≤ ((L1577Wq i).toQ : ℝ) := by
  intro i
  have h : (L1577Cq i).toQ - (L1577Lo i).toQ ≤ (L1577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1577Hwhi : ∀ i, ((L1577Hi i).toQ : ℝ) - ((L1577Cq i).toQ : ℝ) ≤ ((L1577Wq i).toQ : ℝ) := by
  intro i
  have h : (L1577Hi i).toQ - (L1577Cq i).toQ ≤ (L1577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1577Ctx : NLCtx L1577Cert :=
  mkCtx L1577Cert L1577Hlo L1577Hhi L1577Hwlo L1577Hwhi

/-- **The packed terminal accepts `L1577`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1577Term : pCheckTerm L1577W L1577Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1577TermPos : ∀ x ∈ L1577Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1577Ctx) L1577W_le L1577W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1577Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1577Shape pshapes_len)
    L1577Shape hpos hfoldPS L1577Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1577Bank {x : Fin 6 → ℝ} (hx : x ∈ L1577Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1577TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1578 -/

def L1578Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1578Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1578Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1578Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1578Cert : NLICert6 := mkRad2Cert L1578Lo L1578Hi L1578Cq L1578Wq

def L1578W : Fin 6 → PInt := rad2W L1578Cert

theorem L1578W_le : ∀ i, (L1578Cert.wq i).toQ ≤ (L1578W i).toQ := rad2W_le _

theorem L1578W_nonneg : ∀ i, 0 ≤ (L1578Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1578Wq i).toQ := by fin_cases i <;> norm_num [L1578Wq, QR.toQ]
  exact h

theorem L1578Shape : L1578Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1578Hlo : ∀ i, ((L1578Lo i).toQ : ℝ) ≤ ((L1578Cq i).toQ : ℝ) := by
  intro i
  have h : (L1578Lo i).toQ ≤ (L1578Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1578Hhi : ∀ i, ((L1578Cq i).toQ : ℝ) ≤ ((L1578Hi i).toQ : ℝ) := by
  intro i
  have h : (L1578Cq i).toQ ≤ (L1578Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1578Hwlo : ∀ i, ((L1578Cq i).toQ : ℝ) - ((L1578Lo i).toQ : ℝ) ≤ ((L1578Wq i).toQ : ℝ) := by
  intro i
  have h : (L1578Cq i).toQ - (L1578Lo i).toQ ≤ (L1578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1578Hwhi : ∀ i, ((L1578Hi i).toQ : ℝ) - ((L1578Cq i).toQ : ℝ) ≤ ((L1578Wq i).toQ : ℝ) := by
  intro i
  have h : (L1578Hi i).toQ - (L1578Cq i).toQ ≤ (L1578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1578Ctx : NLCtx L1578Cert :=
  mkCtx L1578Cert L1578Hlo L1578Hhi L1578Hwlo L1578Hwhi

/-- **The packed terminal accepts `L1578`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1578Term : pCheckTerm L1578W L1578Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1578TermPos : ∀ x ∈ L1578Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1578Ctx) L1578W_le L1578W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1578Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1578Shape pshapes_len)
    L1578Shape hpos hfoldPS L1578Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1578Bank {x : Fin 6 → ℝ} (hx : x ∈ L1578Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1578TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1579 -/

def L1579Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1579Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1579Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1579Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1579Cert : NLICert6 := mkRad2Cert L1579Lo L1579Hi L1579Cq L1579Wq

def L1579W : Fin 6 → PInt := rad2W L1579Cert

theorem L1579W_le : ∀ i, (L1579Cert.wq i).toQ ≤ (L1579W i).toQ := rad2W_le _

theorem L1579W_nonneg : ∀ i, 0 ≤ (L1579Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1579Wq i).toQ := by fin_cases i <;> norm_num [L1579Wq, QR.toQ]
  exact h

theorem L1579Shape : L1579Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1579Hlo : ∀ i, ((L1579Lo i).toQ : ℝ) ≤ ((L1579Cq i).toQ : ℝ) := by
  intro i
  have h : (L1579Lo i).toQ ≤ (L1579Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1579Hhi : ∀ i, ((L1579Cq i).toQ : ℝ) ≤ ((L1579Hi i).toQ : ℝ) := by
  intro i
  have h : (L1579Cq i).toQ ≤ (L1579Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1579Hwlo : ∀ i, ((L1579Cq i).toQ : ℝ) - ((L1579Lo i).toQ : ℝ) ≤ ((L1579Wq i).toQ : ℝ) := by
  intro i
  have h : (L1579Cq i).toQ - (L1579Lo i).toQ ≤ (L1579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1579Hwhi : ∀ i, ((L1579Hi i).toQ : ℝ) - ((L1579Cq i).toQ : ℝ) ≤ ((L1579Wq i).toQ : ℝ) := by
  intro i
  have h : (L1579Hi i).toQ - (L1579Cq i).toQ ≤ (L1579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1579Ctx : NLCtx L1579Cert :=
  mkCtx L1579Cert L1579Hlo L1579Hhi L1579Hwlo L1579Hwhi

/-- **The packed terminal accepts `L1579`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1579Term : pCheckTerm L1579W L1579Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1579TermPos : ∀ x ∈ L1579Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1579Ctx) L1579W_le L1579W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1579Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1579Shape pshapes_len)
    L1579Shape hpos hfoldPS L1579Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1579Bank {x : Fin 6 → ℝ} (hx : x ∈ L1579Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1579TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1580 -/

def L1580Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1580Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1580Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1580Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1580Cert : NLICert6 := mkRad2Cert L1580Lo L1580Hi L1580Cq L1580Wq

def L1580W : Fin 6 → PInt := rad2W L1580Cert

theorem L1580W_le : ∀ i, (L1580Cert.wq i).toQ ≤ (L1580W i).toQ := rad2W_le _

theorem L1580W_nonneg : ∀ i, 0 ≤ (L1580Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1580Wq i).toQ := by fin_cases i <;> norm_num [L1580Wq, QR.toQ]
  exact h

theorem L1580Shape : L1580Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1580Hlo : ∀ i, ((L1580Lo i).toQ : ℝ) ≤ ((L1580Cq i).toQ : ℝ) := by
  intro i
  have h : (L1580Lo i).toQ ≤ (L1580Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1580Hhi : ∀ i, ((L1580Cq i).toQ : ℝ) ≤ ((L1580Hi i).toQ : ℝ) := by
  intro i
  have h : (L1580Cq i).toQ ≤ (L1580Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1580Hwlo : ∀ i, ((L1580Cq i).toQ : ℝ) - ((L1580Lo i).toQ : ℝ) ≤ ((L1580Wq i).toQ : ℝ) := by
  intro i
  have h : (L1580Cq i).toQ - (L1580Lo i).toQ ≤ (L1580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1580Hwhi : ∀ i, ((L1580Hi i).toQ : ℝ) - ((L1580Cq i).toQ : ℝ) ≤ ((L1580Wq i).toQ : ℝ) := by
  intro i
  have h : (L1580Hi i).toQ - (L1580Cq i).toQ ≤ (L1580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1580Ctx : NLCtx L1580Cert :=
  mkCtx L1580Cert L1580Hlo L1580Hhi L1580Hwlo L1580Hwhi

/-- **The packed terminal accepts `L1580`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1580Term : pCheckTerm L1580W L1580Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1580TermPos : ∀ x ∈ L1580Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1580Ctx) L1580W_le L1580W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1580Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1580Shape pshapes_len)
    L1580Shape hpos hfoldPS L1580Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1580Bank {x : Fin 6 → ℝ} (hx : x ∈ L1580Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1580TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1581 -/

def L1581Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1581Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1581Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1581Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1581Cert : NLICert6 := mkRad2Cert L1581Lo L1581Hi L1581Cq L1581Wq

def L1581W : Fin 6 → PInt := rad2W L1581Cert

theorem L1581W_le : ∀ i, (L1581Cert.wq i).toQ ≤ (L1581W i).toQ := rad2W_le _

theorem L1581W_nonneg : ∀ i, 0 ≤ (L1581Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1581Wq i).toQ := by fin_cases i <;> norm_num [L1581Wq, QR.toQ]
  exact h

theorem L1581Shape : L1581Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1581Hlo : ∀ i, ((L1581Lo i).toQ : ℝ) ≤ ((L1581Cq i).toQ : ℝ) := by
  intro i
  have h : (L1581Lo i).toQ ≤ (L1581Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1581Hhi : ∀ i, ((L1581Cq i).toQ : ℝ) ≤ ((L1581Hi i).toQ : ℝ) := by
  intro i
  have h : (L1581Cq i).toQ ≤ (L1581Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1581Hwlo : ∀ i, ((L1581Cq i).toQ : ℝ) - ((L1581Lo i).toQ : ℝ) ≤ ((L1581Wq i).toQ : ℝ) := by
  intro i
  have h : (L1581Cq i).toQ - (L1581Lo i).toQ ≤ (L1581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1581Hwhi : ∀ i, ((L1581Hi i).toQ : ℝ) - ((L1581Cq i).toQ : ℝ) ≤ ((L1581Wq i).toQ : ℝ) := by
  intro i
  have h : (L1581Hi i).toQ - (L1581Cq i).toQ ≤ (L1581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1581Ctx : NLCtx L1581Cert :=
  mkCtx L1581Cert L1581Hlo L1581Hhi L1581Hwlo L1581Hwhi

/-- **The packed terminal accepts `L1581`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1581Term : pCheckTerm L1581W L1581Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1581TermPos : ∀ x ∈ L1581Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1581Ctx) L1581W_le L1581W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1581Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1581Shape pshapes_len)
    L1581Shape hpos hfoldPS L1581Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1581Bank {x : Fin 6 → ℝ} (hx : x ∈ L1581Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1581TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1582 -/

def L1582Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1582Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1582Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1582Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1582Cert : NLICert6 := mkRad2Cert L1582Lo L1582Hi L1582Cq L1582Wq

def L1582W : Fin 6 → PInt := rad2W L1582Cert

theorem L1582W_le : ∀ i, (L1582Cert.wq i).toQ ≤ (L1582W i).toQ := rad2W_le _

theorem L1582W_nonneg : ∀ i, 0 ≤ (L1582Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1582Wq i).toQ := by fin_cases i <;> norm_num [L1582Wq, QR.toQ]
  exact h

theorem L1582Shape : L1582Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1582Hlo : ∀ i, ((L1582Lo i).toQ : ℝ) ≤ ((L1582Cq i).toQ : ℝ) := by
  intro i
  have h : (L1582Lo i).toQ ≤ (L1582Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1582Hhi : ∀ i, ((L1582Cq i).toQ : ℝ) ≤ ((L1582Hi i).toQ : ℝ) := by
  intro i
  have h : (L1582Cq i).toQ ≤ (L1582Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1582Hwlo : ∀ i, ((L1582Cq i).toQ : ℝ) - ((L1582Lo i).toQ : ℝ) ≤ ((L1582Wq i).toQ : ℝ) := by
  intro i
  have h : (L1582Cq i).toQ - (L1582Lo i).toQ ≤ (L1582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1582Hwhi : ∀ i, ((L1582Hi i).toQ : ℝ) - ((L1582Cq i).toQ : ℝ) ≤ ((L1582Wq i).toQ : ℝ) := by
  intro i
  have h : (L1582Hi i).toQ - (L1582Cq i).toQ ≤ (L1582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1582Ctx : NLCtx L1582Cert :=
  mkCtx L1582Cert L1582Hlo L1582Hhi L1582Hwlo L1582Hwhi

/-- **The packed terminal accepts `L1582`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1582Term : pCheckTerm L1582W L1582Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1582TermPos : ∀ x ∈ L1582Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1582Ctx) L1582W_le L1582W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1582Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1582Shape pshapes_len)
    L1582Shape hpos hfoldPS L1582Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1582Bank {x : Fin 6 → ℝ} (hx : x ∈ L1582Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1582TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1583 -/

def L1583Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1583Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1583Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1583Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1583Cert : NLICert6 := mkRad2Cert L1583Lo L1583Hi L1583Cq L1583Wq

def L1583W : Fin 6 → PInt := rad2W L1583Cert

theorem L1583W_le : ∀ i, (L1583Cert.wq i).toQ ≤ (L1583W i).toQ := rad2W_le _

theorem L1583W_nonneg : ∀ i, 0 ≤ (L1583Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1583Wq i).toQ := by fin_cases i <;> norm_num [L1583Wq, QR.toQ]
  exact h

theorem L1583Shape : L1583Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1583Hlo : ∀ i, ((L1583Lo i).toQ : ℝ) ≤ ((L1583Cq i).toQ : ℝ) := by
  intro i
  have h : (L1583Lo i).toQ ≤ (L1583Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1583Hhi : ∀ i, ((L1583Cq i).toQ : ℝ) ≤ ((L1583Hi i).toQ : ℝ) := by
  intro i
  have h : (L1583Cq i).toQ ≤ (L1583Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1583Hwlo : ∀ i, ((L1583Cq i).toQ : ℝ) - ((L1583Lo i).toQ : ℝ) ≤ ((L1583Wq i).toQ : ℝ) := by
  intro i
  have h : (L1583Cq i).toQ - (L1583Lo i).toQ ≤ (L1583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1583Hwhi : ∀ i, ((L1583Hi i).toQ : ℝ) - ((L1583Cq i).toQ : ℝ) ≤ ((L1583Wq i).toQ : ℝ) := by
  intro i
  have h : (L1583Hi i).toQ - (L1583Cq i).toQ ≤ (L1583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1583Ctx : NLCtx L1583Cert :=
  mkCtx L1583Cert L1583Hlo L1583Hhi L1583Hwlo L1583Hwhi

/-- **The packed terminal accepts `L1583`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1583Term : pCheckTerm L1583W L1583Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1583TermPos : ∀ x ∈ L1583Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1583Ctx) L1583W_le L1583W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1583Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1583Shape pshapes_len)
    L1583Shape hpos hfoldPS L1583Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1583Bank {x : Fin 6 → ℝ} (hx : x ∈ L1583Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1583TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
