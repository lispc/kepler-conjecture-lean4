/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_106 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1696 -/

def L1696Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1696Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1696Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1696Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1696Cert : NLICert6 := mkRad2Cert L1696Lo L1696Hi L1696Cq L1696Wq

def L1696W : Fin 6 → PInt := rad2W L1696Cert

theorem L1696W_le : ∀ i, (L1696Cert.wq i).toQ ≤ (L1696W i).toQ := rad2W_le _

theorem L1696W_nonneg : ∀ i, 0 ≤ (L1696Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1696Wq i).toQ := by fin_cases i <;> norm_num [L1696Wq, QR.toQ]
  exact h

theorem L1696Shape : L1696Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1696Hlo : ∀ i, ((L1696Lo i).toQ : ℝ) ≤ ((L1696Cq i).toQ : ℝ) := by
  intro i
  have h : (L1696Lo i).toQ ≤ (L1696Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1696Hhi : ∀ i, ((L1696Cq i).toQ : ℝ) ≤ ((L1696Hi i).toQ : ℝ) := by
  intro i
  have h : (L1696Cq i).toQ ≤ (L1696Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1696Hwlo : ∀ i, ((L1696Cq i).toQ : ℝ) - ((L1696Lo i).toQ : ℝ) ≤ ((L1696Wq i).toQ : ℝ) := by
  intro i
  have h : (L1696Cq i).toQ - (L1696Lo i).toQ ≤ (L1696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1696Hwhi : ∀ i, ((L1696Hi i).toQ : ℝ) - ((L1696Cq i).toQ : ℝ) ≤ ((L1696Wq i).toQ : ℝ) := by
  intro i
  have h : (L1696Hi i).toQ - (L1696Cq i).toQ ≤ (L1696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1696Ctx : NLCtx L1696Cert :=
  mkCtx L1696Cert L1696Hlo L1696Hhi L1696Hwlo L1696Hwhi

/-- **The packed terminal accepts `L1696`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1696Term : pCheckTerm L1696W L1696Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1696TermPos : ∀ x ∈ L1696Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1696Ctx) L1696W_le L1696W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1696Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1696Shape pshapes_len)
    L1696Shape hpos hfoldPS L1696Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1696Bank {x : Fin 6 → ℝ} (hx : x ∈ L1696Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1696TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1697 -/

def L1697Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1697Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1697Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1697Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1697Cert : NLICert6 := mkRad2Cert L1697Lo L1697Hi L1697Cq L1697Wq

def L1697W : Fin 6 → PInt := rad2W L1697Cert

theorem L1697W_le : ∀ i, (L1697Cert.wq i).toQ ≤ (L1697W i).toQ := rad2W_le _

theorem L1697W_nonneg : ∀ i, 0 ≤ (L1697Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1697Wq i).toQ := by fin_cases i <;> norm_num [L1697Wq, QR.toQ]
  exact h

theorem L1697Shape : L1697Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1697Hlo : ∀ i, ((L1697Lo i).toQ : ℝ) ≤ ((L1697Cq i).toQ : ℝ) := by
  intro i
  have h : (L1697Lo i).toQ ≤ (L1697Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1697Hhi : ∀ i, ((L1697Cq i).toQ : ℝ) ≤ ((L1697Hi i).toQ : ℝ) := by
  intro i
  have h : (L1697Cq i).toQ ≤ (L1697Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1697Hwlo : ∀ i, ((L1697Cq i).toQ : ℝ) - ((L1697Lo i).toQ : ℝ) ≤ ((L1697Wq i).toQ : ℝ) := by
  intro i
  have h : (L1697Cq i).toQ - (L1697Lo i).toQ ≤ (L1697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1697Hwhi : ∀ i, ((L1697Hi i).toQ : ℝ) - ((L1697Cq i).toQ : ℝ) ≤ ((L1697Wq i).toQ : ℝ) := by
  intro i
  have h : (L1697Hi i).toQ - (L1697Cq i).toQ ≤ (L1697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1697Ctx : NLCtx L1697Cert :=
  mkCtx L1697Cert L1697Hlo L1697Hhi L1697Hwlo L1697Hwhi

/-- **The packed terminal accepts `L1697`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1697Term : pCheckTerm L1697W L1697Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1697TermPos : ∀ x ∈ L1697Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1697Ctx) L1697W_le L1697W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1697Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1697Shape pshapes_len)
    L1697Shape hpos hfoldPS L1697Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1697Bank {x : Fin 6 → ℝ} (hx : x ∈ L1697Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1697TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1698 -/

def L1698Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1698Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1698Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1698Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1698Cert : NLICert6 := mkRad2Cert L1698Lo L1698Hi L1698Cq L1698Wq

def L1698W : Fin 6 → PInt := rad2W L1698Cert

theorem L1698W_le : ∀ i, (L1698Cert.wq i).toQ ≤ (L1698W i).toQ := rad2W_le _

theorem L1698W_nonneg : ∀ i, 0 ≤ (L1698Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1698Wq i).toQ := by fin_cases i <;> norm_num [L1698Wq, QR.toQ]
  exact h

theorem L1698Shape : L1698Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1698Hlo : ∀ i, ((L1698Lo i).toQ : ℝ) ≤ ((L1698Cq i).toQ : ℝ) := by
  intro i
  have h : (L1698Lo i).toQ ≤ (L1698Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1698Hhi : ∀ i, ((L1698Cq i).toQ : ℝ) ≤ ((L1698Hi i).toQ : ℝ) := by
  intro i
  have h : (L1698Cq i).toQ ≤ (L1698Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1698Hwlo : ∀ i, ((L1698Cq i).toQ : ℝ) - ((L1698Lo i).toQ : ℝ) ≤ ((L1698Wq i).toQ : ℝ) := by
  intro i
  have h : (L1698Cq i).toQ - (L1698Lo i).toQ ≤ (L1698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1698Hwhi : ∀ i, ((L1698Hi i).toQ : ℝ) - ((L1698Cq i).toQ : ℝ) ≤ ((L1698Wq i).toQ : ℝ) := by
  intro i
  have h : (L1698Hi i).toQ - (L1698Cq i).toQ ≤ (L1698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1698Ctx : NLCtx L1698Cert :=
  mkCtx L1698Cert L1698Hlo L1698Hhi L1698Hwlo L1698Hwhi

/-- **The packed terminal accepts `L1698`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1698Term : pCheckTerm L1698W L1698Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1698TermPos : ∀ x ∈ L1698Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1698Ctx) L1698W_le L1698W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1698Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1698Shape pshapes_len)
    L1698Shape hpos hfoldPS L1698Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1698Bank {x : Fin 6 → ℝ} (hx : x ∈ L1698Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1698TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1699 -/

def L1699Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1699Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1699Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1699Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1699Cert : NLICert6 := mkRad2Cert L1699Lo L1699Hi L1699Cq L1699Wq

def L1699W : Fin 6 → PInt := rad2W L1699Cert

theorem L1699W_le : ∀ i, (L1699Cert.wq i).toQ ≤ (L1699W i).toQ := rad2W_le _

theorem L1699W_nonneg : ∀ i, 0 ≤ (L1699Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1699Wq i).toQ := by fin_cases i <;> norm_num [L1699Wq, QR.toQ]
  exact h

theorem L1699Shape : L1699Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1699Hlo : ∀ i, ((L1699Lo i).toQ : ℝ) ≤ ((L1699Cq i).toQ : ℝ) := by
  intro i
  have h : (L1699Lo i).toQ ≤ (L1699Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1699Hhi : ∀ i, ((L1699Cq i).toQ : ℝ) ≤ ((L1699Hi i).toQ : ℝ) := by
  intro i
  have h : (L1699Cq i).toQ ≤ (L1699Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1699Hwlo : ∀ i, ((L1699Cq i).toQ : ℝ) - ((L1699Lo i).toQ : ℝ) ≤ ((L1699Wq i).toQ : ℝ) := by
  intro i
  have h : (L1699Cq i).toQ - (L1699Lo i).toQ ≤ (L1699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1699Hwhi : ∀ i, ((L1699Hi i).toQ : ℝ) - ((L1699Cq i).toQ : ℝ) ≤ ((L1699Wq i).toQ : ℝ) := by
  intro i
  have h : (L1699Hi i).toQ - (L1699Cq i).toQ ≤ (L1699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1699Ctx : NLCtx L1699Cert :=
  mkCtx L1699Cert L1699Hlo L1699Hhi L1699Hwlo L1699Hwhi

/-- **The packed terminal accepts `L1699`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1699Term : pCheckTerm L1699W L1699Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1699TermPos : ∀ x ∈ L1699Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1699Ctx) L1699W_le L1699W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1699Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1699Shape pshapes_len)
    L1699Shape hpos hfoldPS L1699Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1699Bank {x : Fin 6 → ℝ} (hx : x ∈ L1699Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1699TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1700 -/

def L1700Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1700Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1700Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1700Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1700Cert : NLICert6 := mkRad2Cert L1700Lo L1700Hi L1700Cq L1700Wq

def L1700W : Fin 6 → PInt := rad2W L1700Cert

theorem L1700W_le : ∀ i, (L1700Cert.wq i).toQ ≤ (L1700W i).toQ := rad2W_le _

theorem L1700W_nonneg : ∀ i, 0 ≤ (L1700Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1700Wq i).toQ := by fin_cases i <;> norm_num [L1700Wq, QR.toQ]
  exact h

theorem L1700Shape : L1700Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1700Hlo : ∀ i, ((L1700Lo i).toQ : ℝ) ≤ ((L1700Cq i).toQ : ℝ) := by
  intro i
  have h : (L1700Lo i).toQ ≤ (L1700Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1700Hhi : ∀ i, ((L1700Cq i).toQ : ℝ) ≤ ((L1700Hi i).toQ : ℝ) := by
  intro i
  have h : (L1700Cq i).toQ ≤ (L1700Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1700Hwlo : ∀ i, ((L1700Cq i).toQ : ℝ) - ((L1700Lo i).toQ : ℝ) ≤ ((L1700Wq i).toQ : ℝ) := by
  intro i
  have h : (L1700Cq i).toQ - (L1700Lo i).toQ ≤ (L1700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1700Hwhi : ∀ i, ((L1700Hi i).toQ : ℝ) - ((L1700Cq i).toQ : ℝ) ≤ ((L1700Wq i).toQ : ℝ) := by
  intro i
  have h : (L1700Hi i).toQ - (L1700Cq i).toQ ≤ (L1700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1700Ctx : NLCtx L1700Cert :=
  mkCtx L1700Cert L1700Hlo L1700Hhi L1700Hwlo L1700Hwhi

/-- **The packed terminal accepts `L1700`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1700Term : pCheckTerm L1700W L1700Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1700TermPos : ∀ x ∈ L1700Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1700Ctx) L1700W_le L1700W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1700Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1700Shape pshapes_len)
    L1700Shape hpos hfoldPS L1700Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1700Bank {x : Fin 6 → ℝ} (hx : x ∈ L1700Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1700TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1701 -/

def L1701Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1701Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1701Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1701Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1701Cert : NLICert6 := mkRad2Cert L1701Lo L1701Hi L1701Cq L1701Wq

def L1701W : Fin 6 → PInt := rad2W L1701Cert

theorem L1701W_le : ∀ i, (L1701Cert.wq i).toQ ≤ (L1701W i).toQ := rad2W_le _

theorem L1701W_nonneg : ∀ i, 0 ≤ (L1701Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1701Wq i).toQ := by fin_cases i <;> norm_num [L1701Wq, QR.toQ]
  exact h

theorem L1701Shape : L1701Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1701Hlo : ∀ i, ((L1701Lo i).toQ : ℝ) ≤ ((L1701Cq i).toQ : ℝ) := by
  intro i
  have h : (L1701Lo i).toQ ≤ (L1701Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1701Hhi : ∀ i, ((L1701Cq i).toQ : ℝ) ≤ ((L1701Hi i).toQ : ℝ) := by
  intro i
  have h : (L1701Cq i).toQ ≤ (L1701Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1701Hwlo : ∀ i, ((L1701Cq i).toQ : ℝ) - ((L1701Lo i).toQ : ℝ) ≤ ((L1701Wq i).toQ : ℝ) := by
  intro i
  have h : (L1701Cq i).toQ - (L1701Lo i).toQ ≤ (L1701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1701Hwhi : ∀ i, ((L1701Hi i).toQ : ℝ) - ((L1701Cq i).toQ : ℝ) ≤ ((L1701Wq i).toQ : ℝ) := by
  intro i
  have h : (L1701Hi i).toQ - (L1701Cq i).toQ ≤ (L1701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1701Ctx : NLCtx L1701Cert :=
  mkCtx L1701Cert L1701Hlo L1701Hhi L1701Hwlo L1701Hwhi

/-- **The packed terminal accepts `L1701`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1701Term : pCheckTerm L1701W L1701Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1701TermPos : ∀ x ∈ L1701Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1701Ctx) L1701W_le L1701W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1701Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1701Shape pshapes_len)
    L1701Shape hpos hfoldPS L1701Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1701Bank {x : Fin 6 → ℝ} (hx : x ∈ L1701Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1701TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1702 -/

def L1702Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1702Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1702Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1702Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1702Cert : NLICert6 := mkRad2Cert L1702Lo L1702Hi L1702Cq L1702Wq

def L1702W : Fin 6 → PInt := rad2W L1702Cert

theorem L1702W_le : ∀ i, (L1702Cert.wq i).toQ ≤ (L1702W i).toQ := rad2W_le _

theorem L1702W_nonneg : ∀ i, 0 ≤ (L1702Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1702Wq i).toQ := by fin_cases i <;> norm_num [L1702Wq, QR.toQ]
  exact h

theorem L1702Shape : L1702Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1702Hlo : ∀ i, ((L1702Lo i).toQ : ℝ) ≤ ((L1702Cq i).toQ : ℝ) := by
  intro i
  have h : (L1702Lo i).toQ ≤ (L1702Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1702Hhi : ∀ i, ((L1702Cq i).toQ : ℝ) ≤ ((L1702Hi i).toQ : ℝ) := by
  intro i
  have h : (L1702Cq i).toQ ≤ (L1702Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1702Hwlo : ∀ i, ((L1702Cq i).toQ : ℝ) - ((L1702Lo i).toQ : ℝ) ≤ ((L1702Wq i).toQ : ℝ) := by
  intro i
  have h : (L1702Cq i).toQ - (L1702Lo i).toQ ≤ (L1702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1702Hwhi : ∀ i, ((L1702Hi i).toQ : ℝ) - ((L1702Cq i).toQ : ℝ) ≤ ((L1702Wq i).toQ : ℝ) := by
  intro i
  have h : (L1702Hi i).toQ - (L1702Cq i).toQ ≤ (L1702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1702Ctx : NLCtx L1702Cert :=
  mkCtx L1702Cert L1702Hlo L1702Hhi L1702Hwlo L1702Hwhi

/-- **The packed terminal accepts `L1702`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1702Term : pCheckTerm L1702W L1702Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1702TermPos : ∀ x ∈ L1702Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1702Ctx) L1702W_le L1702W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1702Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1702Shape pshapes_len)
    L1702Shape hpos hfoldPS L1702Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1702Bank {x : Fin 6 → ℝ} (hx : x ∈ L1702Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1702TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1703 -/

def L1703Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1703Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1703Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1703Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1703Cert : NLICert6 := mkRad2Cert L1703Lo L1703Hi L1703Cq L1703Wq

def L1703W : Fin 6 → PInt := rad2W L1703Cert

theorem L1703W_le : ∀ i, (L1703Cert.wq i).toQ ≤ (L1703W i).toQ := rad2W_le _

theorem L1703W_nonneg : ∀ i, 0 ≤ (L1703Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1703Wq i).toQ := by fin_cases i <;> norm_num [L1703Wq, QR.toQ]
  exact h

theorem L1703Shape : L1703Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1703Hlo : ∀ i, ((L1703Lo i).toQ : ℝ) ≤ ((L1703Cq i).toQ : ℝ) := by
  intro i
  have h : (L1703Lo i).toQ ≤ (L1703Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1703Hhi : ∀ i, ((L1703Cq i).toQ : ℝ) ≤ ((L1703Hi i).toQ : ℝ) := by
  intro i
  have h : (L1703Cq i).toQ ≤ (L1703Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1703Hwlo : ∀ i, ((L1703Cq i).toQ : ℝ) - ((L1703Lo i).toQ : ℝ) ≤ ((L1703Wq i).toQ : ℝ) := by
  intro i
  have h : (L1703Cq i).toQ - (L1703Lo i).toQ ≤ (L1703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1703Hwhi : ∀ i, ((L1703Hi i).toQ : ℝ) - ((L1703Cq i).toQ : ℝ) ≤ ((L1703Wq i).toQ : ℝ) := by
  intro i
  have h : (L1703Hi i).toQ - (L1703Cq i).toQ ≤ (L1703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1703Ctx : NLCtx L1703Cert :=
  mkCtx L1703Cert L1703Hlo L1703Hhi L1703Hwlo L1703Hwhi

/-- **The packed terminal accepts `L1703`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1703Term : pCheckTerm L1703W L1703Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1703TermPos : ∀ x ∈ L1703Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1703Ctx) L1703W_le L1703W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1703Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1703Shape pshapes_len)
    L1703Shape hpos hfoldPS L1703Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1703Bank {x : Fin 6 → ℝ} (hx : x ∈ L1703Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1703TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1704 -/

def L1704Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1704Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1704Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1704Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1704Cert : NLICert6 := mkRad2Cert L1704Lo L1704Hi L1704Cq L1704Wq

def L1704W : Fin 6 → PInt := rad2W L1704Cert

theorem L1704W_le : ∀ i, (L1704Cert.wq i).toQ ≤ (L1704W i).toQ := rad2W_le _

theorem L1704W_nonneg : ∀ i, 0 ≤ (L1704Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1704Wq i).toQ := by fin_cases i <;> norm_num [L1704Wq, QR.toQ]
  exact h

theorem L1704Shape : L1704Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1704Hlo : ∀ i, ((L1704Lo i).toQ : ℝ) ≤ ((L1704Cq i).toQ : ℝ) := by
  intro i
  have h : (L1704Lo i).toQ ≤ (L1704Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1704Hhi : ∀ i, ((L1704Cq i).toQ : ℝ) ≤ ((L1704Hi i).toQ : ℝ) := by
  intro i
  have h : (L1704Cq i).toQ ≤ (L1704Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1704Hwlo : ∀ i, ((L1704Cq i).toQ : ℝ) - ((L1704Lo i).toQ : ℝ) ≤ ((L1704Wq i).toQ : ℝ) := by
  intro i
  have h : (L1704Cq i).toQ - (L1704Lo i).toQ ≤ (L1704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1704Hwhi : ∀ i, ((L1704Hi i).toQ : ℝ) - ((L1704Cq i).toQ : ℝ) ≤ ((L1704Wq i).toQ : ℝ) := by
  intro i
  have h : (L1704Hi i).toQ - (L1704Cq i).toQ ≤ (L1704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1704Ctx : NLCtx L1704Cert :=
  mkCtx L1704Cert L1704Hlo L1704Hhi L1704Hwlo L1704Hwhi

/-- **The packed terminal accepts `L1704`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1704Term : pCheckTerm L1704W L1704Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1704TermPos : ∀ x ∈ L1704Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1704Ctx) L1704W_le L1704W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1704Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1704Shape pshapes_len)
    L1704Shape hpos hfoldPS L1704Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1704Bank {x : Fin 6 → ℝ} (hx : x ∈ L1704Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1704TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1705 -/

def L1705Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1705Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1705Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1705Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1705Cert : NLICert6 := mkRad2Cert L1705Lo L1705Hi L1705Cq L1705Wq

def L1705W : Fin 6 → PInt := rad2W L1705Cert

theorem L1705W_le : ∀ i, (L1705Cert.wq i).toQ ≤ (L1705W i).toQ := rad2W_le _

theorem L1705W_nonneg : ∀ i, 0 ≤ (L1705Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1705Wq i).toQ := by fin_cases i <;> norm_num [L1705Wq, QR.toQ]
  exact h

theorem L1705Shape : L1705Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1705Hlo : ∀ i, ((L1705Lo i).toQ : ℝ) ≤ ((L1705Cq i).toQ : ℝ) := by
  intro i
  have h : (L1705Lo i).toQ ≤ (L1705Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1705Hhi : ∀ i, ((L1705Cq i).toQ : ℝ) ≤ ((L1705Hi i).toQ : ℝ) := by
  intro i
  have h : (L1705Cq i).toQ ≤ (L1705Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1705Hwlo : ∀ i, ((L1705Cq i).toQ : ℝ) - ((L1705Lo i).toQ : ℝ) ≤ ((L1705Wq i).toQ : ℝ) := by
  intro i
  have h : (L1705Cq i).toQ - (L1705Lo i).toQ ≤ (L1705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1705Hwhi : ∀ i, ((L1705Hi i).toQ : ℝ) - ((L1705Cq i).toQ : ℝ) ≤ ((L1705Wq i).toQ : ℝ) := by
  intro i
  have h : (L1705Hi i).toQ - (L1705Cq i).toQ ≤ (L1705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1705Ctx : NLCtx L1705Cert :=
  mkCtx L1705Cert L1705Hlo L1705Hhi L1705Hwlo L1705Hwhi

/-- **The packed terminal accepts `L1705`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1705Term : pCheckTerm L1705W L1705Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1705TermPos : ∀ x ∈ L1705Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1705Ctx) L1705W_le L1705W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1705Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1705Shape pshapes_len)
    L1705Shape hpos hfoldPS L1705Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1705Bank {x : Fin 6 → ℝ} (hx : x ∈ L1705Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1705TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1706 -/

def L1706Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1706Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1706Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1706Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1706Cert : NLICert6 := mkRad2Cert L1706Lo L1706Hi L1706Cq L1706Wq

def L1706W : Fin 6 → PInt := rad2W L1706Cert

theorem L1706W_le : ∀ i, (L1706Cert.wq i).toQ ≤ (L1706W i).toQ := rad2W_le _

theorem L1706W_nonneg : ∀ i, 0 ≤ (L1706Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1706Wq i).toQ := by fin_cases i <;> norm_num [L1706Wq, QR.toQ]
  exact h

theorem L1706Shape : L1706Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1706Hlo : ∀ i, ((L1706Lo i).toQ : ℝ) ≤ ((L1706Cq i).toQ : ℝ) := by
  intro i
  have h : (L1706Lo i).toQ ≤ (L1706Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1706Hhi : ∀ i, ((L1706Cq i).toQ : ℝ) ≤ ((L1706Hi i).toQ : ℝ) := by
  intro i
  have h : (L1706Cq i).toQ ≤ (L1706Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1706Hwlo : ∀ i, ((L1706Cq i).toQ : ℝ) - ((L1706Lo i).toQ : ℝ) ≤ ((L1706Wq i).toQ : ℝ) := by
  intro i
  have h : (L1706Cq i).toQ - (L1706Lo i).toQ ≤ (L1706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1706Hwhi : ∀ i, ((L1706Hi i).toQ : ℝ) - ((L1706Cq i).toQ : ℝ) ≤ ((L1706Wq i).toQ : ℝ) := by
  intro i
  have h : (L1706Hi i).toQ - (L1706Cq i).toQ ≤ (L1706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1706Ctx : NLCtx L1706Cert :=
  mkCtx L1706Cert L1706Hlo L1706Hhi L1706Hwlo L1706Hwhi

/-- **The packed terminal accepts `L1706`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1706Term : pCheckTerm L1706W L1706Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1706TermPos : ∀ x ∈ L1706Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1706Ctx) L1706W_le L1706W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1706Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1706Shape pshapes_len)
    L1706Shape hpos hfoldPS L1706Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1706Bank {x : Fin 6 → ℝ} (hx : x ∈ L1706Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1706TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1707 -/

def L1707Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1707Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1707Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1707Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1707Cert : NLICert6 := mkRad2Cert L1707Lo L1707Hi L1707Cq L1707Wq

def L1707W : Fin 6 → PInt := rad2W L1707Cert

theorem L1707W_le : ∀ i, (L1707Cert.wq i).toQ ≤ (L1707W i).toQ := rad2W_le _

theorem L1707W_nonneg : ∀ i, 0 ≤ (L1707Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1707Wq i).toQ := by fin_cases i <;> norm_num [L1707Wq, QR.toQ]
  exact h

theorem L1707Shape : L1707Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1707Hlo : ∀ i, ((L1707Lo i).toQ : ℝ) ≤ ((L1707Cq i).toQ : ℝ) := by
  intro i
  have h : (L1707Lo i).toQ ≤ (L1707Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1707Hhi : ∀ i, ((L1707Cq i).toQ : ℝ) ≤ ((L1707Hi i).toQ : ℝ) := by
  intro i
  have h : (L1707Cq i).toQ ≤ (L1707Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1707Hwlo : ∀ i, ((L1707Cq i).toQ : ℝ) - ((L1707Lo i).toQ : ℝ) ≤ ((L1707Wq i).toQ : ℝ) := by
  intro i
  have h : (L1707Cq i).toQ - (L1707Lo i).toQ ≤ (L1707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1707Hwhi : ∀ i, ((L1707Hi i).toQ : ℝ) - ((L1707Cq i).toQ : ℝ) ≤ ((L1707Wq i).toQ : ℝ) := by
  intro i
  have h : (L1707Hi i).toQ - (L1707Cq i).toQ ≤ (L1707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1707Ctx : NLCtx L1707Cert :=
  mkCtx L1707Cert L1707Hlo L1707Hhi L1707Hwlo L1707Hwhi

/-- **The packed terminal accepts `L1707`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1707Term : pCheckTerm L1707W L1707Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1707TermPos : ∀ x ∈ L1707Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1707Ctx) L1707W_le L1707W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1707Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1707Shape pshapes_len)
    L1707Shape hpos hfoldPS L1707Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1707Bank {x : Fin 6 → ℝ} (hx : x ∈ L1707Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1707TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1708 -/

def L1708Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1708Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1708Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1708Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1708Cert : NLICert6 := mkRad2Cert L1708Lo L1708Hi L1708Cq L1708Wq

def L1708W : Fin 6 → PInt := rad2W L1708Cert

theorem L1708W_le : ∀ i, (L1708Cert.wq i).toQ ≤ (L1708W i).toQ := rad2W_le _

theorem L1708W_nonneg : ∀ i, 0 ≤ (L1708Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1708Wq i).toQ := by fin_cases i <;> norm_num [L1708Wq, QR.toQ]
  exact h

theorem L1708Shape : L1708Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1708Hlo : ∀ i, ((L1708Lo i).toQ : ℝ) ≤ ((L1708Cq i).toQ : ℝ) := by
  intro i
  have h : (L1708Lo i).toQ ≤ (L1708Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1708Hhi : ∀ i, ((L1708Cq i).toQ : ℝ) ≤ ((L1708Hi i).toQ : ℝ) := by
  intro i
  have h : (L1708Cq i).toQ ≤ (L1708Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1708Hwlo : ∀ i, ((L1708Cq i).toQ : ℝ) - ((L1708Lo i).toQ : ℝ) ≤ ((L1708Wq i).toQ : ℝ) := by
  intro i
  have h : (L1708Cq i).toQ - (L1708Lo i).toQ ≤ (L1708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1708Hwhi : ∀ i, ((L1708Hi i).toQ : ℝ) - ((L1708Cq i).toQ : ℝ) ≤ ((L1708Wq i).toQ : ℝ) := by
  intro i
  have h : (L1708Hi i).toQ - (L1708Cq i).toQ ≤ (L1708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1708Ctx : NLCtx L1708Cert :=
  mkCtx L1708Cert L1708Hlo L1708Hhi L1708Hwlo L1708Hwhi

/-- **The packed terminal accepts `L1708`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1708Term : pCheckTerm L1708W L1708Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1708TermPos : ∀ x ∈ L1708Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1708Ctx) L1708W_le L1708W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1708Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1708Shape pshapes_len)
    L1708Shape hpos hfoldPS L1708Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1708Bank {x : Fin 6 → ℝ} (hx : x ∈ L1708Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1708TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1709 -/

def L1709Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1709Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1709Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1709Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1709Cert : NLICert6 := mkRad2Cert L1709Lo L1709Hi L1709Cq L1709Wq

def L1709W : Fin 6 → PInt := rad2W L1709Cert

theorem L1709W_le : ∀ i, (L1709Cert.wq i).toQ ≤ (L1709W i).toQ := rad2W_le _

theorem L1709W_nonneg : ∀ i, 0 ≤ (L1709Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1709Wq i).toQ := by fin_cases i <;> norm_num [L1709Wq, QR.toQ]
  exact h

theorem L1709Shape : L1709Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1709Hlo : ∀ i, ((L1709Lo i).toQ : ℝ) ≤ ((L1709Cq i).toQ : ℝ) := by
  intro i
  have h : (L1709Lo i).toQ ≤ (L1709Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1709Hhi : ∀ i, ((L1709Cq i).toQ : ℝ) ≤ ((L1709Hi i).toQ : ℝ) := by
  intro i
  have h : (L1709Cq i).toQ ≤ (L1709Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1709Hwlo : ∀ i, ((L1709Cq i).toQ : ℝ) - ((L1709Lo i).toQ : ℝ) ≤ ((L1709Wq i).toQ : ℝ) := by
  intro i
  have h : (L1709Cq i).toQ - (L1709Lo i).toQ ≤ (L1709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1709Hwhi : ∀ i, ((L1709Hi i).toQ : ℝ) - ((L1709Cq i).toQ : ℝ) ≤ ((L1709Wq i).toQ : ℝ) := by
  intro i
  have h : (L1709Hi i).toQ - (L1709Cq i).toQ ≤ (L1709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1709Ctx : NLCtx L1709Cert :=
  mkCtx L1709Cert L1709Hlo L1709Hhi L1709Hwlo L1709Hwhi

/-- **The packed terminal accepts `L1709`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1709Term : pCheckTerm L1709W L1709Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1709TermPos : ∀ x ∈ L1709Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1709Ctx) L1709W_le L1709W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1709Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1709Shape pshapes_len)
    L1709Shape hpos hfoldPS L1709Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1709Bank {x : Fin 6 → ℝ} (hx : x ∈ L1709Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1709TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1710 -/

def L1710Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1710Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1710Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1710Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1710Cert : NLICert6 := mkRad2Cert L1710Lo L1710Hi L1710Cq L1710Wq

def L1710W : Fin 6 → PInt := rad2W L1710Cert

theorem L1710W_le : ∀ i, (L1710Cert.wq i).toQ ≤ (L1710W i).toQ := rad2W_le _

theorem L1710W_nonneg : ∀ i, 0 ≤ (L1710Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1710Wq i).toQ := by fin_cases i <;> norm_num [L1710Wq, QR.toQ]
  exact h

theorem L1710Shape : L1710Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1710Hlo : ∀ i, ((L1710Lo i).toQ : ℝ) ≤ ((L1710Cq i).toQ : ℝ) := by
  intro i
  have h : (L1710Lo i).toQ ≤ (L1710Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1710Hhi : ∀ i, ((L1710Cq i).toQ : ℝ) ≤ ((L1710Hi i).toQ : ℝ) := by
  intro i
  have h : (L1710Cq i).toQ ≤ (L1710Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1710Hwlo : ∀ i, ((L1710Cq i).toQ : ℝ) - ((L1710Lo i).toQ : ℝ) ≤ ((L1710Wq i).toQ : ℝ) := by
  intro i
  have h : (L1710Cq i).toQ - (L1710Lo i).toQ ≤ (L1710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1710Hwhi : ∀ i, ((L1710Hi i).toQ : ℝ) - ((L1710Cq i).toQ : ℝ) ≤ ((L1710Wq i).toQ : ℝ) := by
  intro i
  have h : (L1710Hi i).toQ - (L1710Cq i).toQ ≤ (L1710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1710Ctx : NLCtx L1710Cert :=
  mkCtx L1710Cert L1710Hlo L1710Hhi L1710Hwlo L1710Hwhi

/-- **The packed terminal accepts `L1710`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1710Term : pCheckTerm L1710W L1710Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1710TermPos : ∀ x ∈ L1710Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1710Ctx) L1710W_le L1710W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1710Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1710Shape pshapes_len)
    L1710Shape hpos hfoldPS L1710Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1710Bank {x : Fin 6 → ℝ} (hx : x ∈ L1710Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1710TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1711 -/

def L1711Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1711Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1711Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1711Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1711Cert : NLICert6 := mkRad2Cert L1711Lo L1711Hi L1711Cq L1711Wq

def L1711W : Fin 6 → PInt := rad2W L1711Cert

theorem L1711W_le : ∀ i, (L1711Cert.wq i).toQ ≤ (L1711W i).toQ := rad2W_le _

theorem L1711W_nonneg : ∀ i, 0 ≤ (L1711Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1711Wq i).toQ := by fin_cases i <;> norm_num [L1711Wq, QR.toQ]
  exact h

theorem L1711Shape : L1711Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1711Hlo : ∀ i, ((L1711Lo i).toQ : ℝ) ≤ ((L1711Cq i).toQ : ℝ) := by
  intro i
  have h : (L1711Lo i).toQ ≤ (L1711Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1711Hhi : ∀ i, ((L1711Cq i).toQ : ℝ) ≤ ((L1711Hi i).toQ : ℝ) := by
  intro i
  have h : (L1711Cq i).toQ ≤ (L1711Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1711Hwlo : ∀ i, ((L1711Cq i).toQ : ℝ) - ((L1711Lo i).toQ : ℝ) ≤ ((L1711Wq i).toQ : ℝ) := by
  intro i
  have h : (L1711Cq i).toQ - (L1711Lo i).toQ ≤ (L1711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1711Hwhi : ∀ i, ((L1711Hi i).toQ : ℝ) - ((L1711Cq i).toQ : ℝ) ≤ ((L1711Wq i).toQ : ℝ) := by
  intro i
  have h : (L1711Hi i).toQ - (L1711Cq i).toQ ≤ (L1711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1711Ctx : NLCtx L1711Cert :=
  mkCtx L1711Cert L1711Hlo L1711Hhi L1711Hwlo L1711Hwhi

/-- **The packed terminal accepts `L1711`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1711Term : pCheckTerm L1711W L1711Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1711TermPos : ∀ x ∈ L1711Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1711Ctx) L1711W_le L1711W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1711Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1711Shape pshapes_len)
    L1711Shape hpos hfoldPS L1711Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1711Bank {x : Fin 6 → ℝ} (hx : x ∈ L1711Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1711TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
