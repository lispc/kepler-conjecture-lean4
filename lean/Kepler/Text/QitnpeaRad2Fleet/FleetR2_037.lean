/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_037 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0592 -/

def L0592Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0592Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0592Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0592Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0592Cert : NLICert6 := mkRad2Cert L0592Lo L0592Hi L0592Cq L0592Wq

def L0592W : Fin 6 → PInt := rad2W L0592Cert

theorem L0592W_le : ∀ i, (L0592Cert.wq i).toQ ≤ (L0592W i).toQ := rad2W_le _

theorem L0592W_nonneg : ∀ i, 0 ≤ (L0592Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0592Wq i).toQ := by fin_cases i <;> norm_num [L0592Wq, QR.toQ]
  exact h

theorem L0592Shape : L0592Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0592Hlo : ∀ i, ((L0592Lo i).toQ : ℝ) ≤ ((L0592Cq i).toQ : ℝ) := by
  intro i
  have h : (L0592Lo i).toQ ≤ (L0592Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0592Hhi : ∀ i, ((L0592Cq i).toQ : ℝ) ≤ ((L0592Hi i).toQ : ℝ) := by
  intro i
  have h : (L0592Cq i).toQ ≤ (L0592Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0592Hwlo : ∀ i, ((L0592Cq i).toQ : ℝ) - ((L0592Lo i).toQ : ℝ) ≤ ((L0592Wq i).toQ : ℝ) := by
  intro i
  have h : (L0592Cq i).toQ - (L0592Lo i).toQ ≤ (L0592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0592Hwhi : ∀ i, ((L0592Hi i).toQ : ℝ) - ((L0592Cq i).toQ : ℝ) ≤ ((L0592Wq i).toQ : ℝ) := by
  intro i
  have h : (L0592Hi i).toQ - (L0592Cq i).toQ ≤ (L0592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0592Ctx : NLCtx L0592Cert :=
  mkCtx L0592Cert L0592Hlo L0592Hhi L0592Hwlo L0592Hwhi

/-- **The packed terminal accepts `L0592`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0592Term : pCheckTerm L0592W L0592Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0592TermPos : ∀ x ∈ L0592Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0592Ctx) L0592W_le L0592W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0592Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0592Shape pshapes_len)
    L0592Shape hpos hfoldPS L0592Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0592Bank {x : Fin 6 → ℝ} (hx : x ∈ L0592Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0592TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0593 -/

def L0593Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0593Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0593Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0593Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0593Cert : NLICert6 := mkRad2Cert L0593Lo L0593Hi L0593Cq L0593Wq

def L0593W : Fin 6 → PInt := rad2W L0593Cert

theorem L0593W_le : ∀ i, (L0593Cert.wq i).toQ ≤ (L0593W i).toQ := rad2W_le _

theorem L0593W_nonneg : ∀ i, 0 ≤ (L0593Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0593Wq i).toQ := by fin_cases i <;> norm_num [L0593Wq, QR.toQ]
  exact h

theorem L0593Shape : L0593Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0593Hlo : ∀ i, ((L0593Lo i).toQ : ℝ) ≤ ((L0593Cq i).toQ : ℝ) := by
  intro i
  have h : (L0593Lo i).toQ ≤ (L0593Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0593Hhi : ∀ i, ((L0593Cq i).toQ : ℝ) ≤ ((L0593Hi i).toQ : ℝ) := by
  intro i
  have h : (L0593Cq i).toQ ≤ (L0593Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0593Hwlo : ∀ i, ((L0593Cq i).toQ : ℝ) - ((L0593Lo i).toQ : ℝ) ≤ ((L0593Wq i).toQ : ℝ) := by
  intro i
  have h : (L0593Cq i).toQ - (L0593Lo i).toQ ≤ (L0593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0593Hwhi : ∀ i, ((L0593Hi i).toQ : ℝ) - ((L0593Cq i).toQ : ℝ) ≤ ((L0593Wq i).toQ : ℝ) := by
  intro i
  have h : (L0593Hi i).toQ - (L0593Cq i).toQ ≤ (L0593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0593Ctx : NLCtx L0593Cert :=
  mkCtx L0593Cert L0593Hlo L0593Hhi L0593Hwlo L0593Hwhi

/-- **The packed terminal accepts `L0593`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0593Term : pCheckTerm L0593W L0593Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0593TermPos : ∀ x ∈ L0593Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0593Ctx) L0593W_le L0593W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0593Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0593Shape pshapes_len)
    L0593Shape hpos hfoldPS L0593Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0593Bank {x : Fin 6 → ℝ} (hx : x ∈ L0593Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0593TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0594 -/

def L0594Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0594Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0594Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0594Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0594Cert : NLICert6 := mkRad2Cert L0594Lo L0594Hi L0594Cq L0594Wq

def L0594W : Fin 6 → PInt := rad2W L0594Cert

theorem L0594W_le : ∀ i, (L0594Cert.wq i).toQ ≤ (L0594W i).toQ := rad2W_le _

theorem L0594W_nonneg : ∀ i, 0 ≤ (L0594Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0594Wq i).toQ := by fin_cases i <;> norm_num [L0594Wq, QR.toQ]
  exact h

theorem L0594Shape : L0594Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0594Hlo : ∀ i, ((L0594Lo i).toQ : ℝ) ≤ ((L0594Cq i).toQ : ℝ) := by
  intro i
  have h : (L0594Lo i).toQ ≤ (L0594Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0594Hhi : ∀ i, ((L0594Cq i).toQ : ℝ) ≤ ((L0594Hi i).toQ : ℝ) := by
  intro i
  have h : (L0594Cq i).toQ ≤ (L0594Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0594Hwlo : ∀ i, ((L0594Cq i).toQ : ℝ) - ((L0594Lo i).toQ : ℝ) ≤ ((L0594Wq i).toQ : ℝ) := by
  intro i
  have h : (L0594Cq i).toQ - (L0594Lo i).toQ ≤ (L0594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0594Hwhi : ∀ i, ((L0594Hi i).toQ : ℝ) - ((L0594Cq i).toQ : ℝ) ≤ ((L0594Wq i).toQ : ℝ) := by
  intro i
  have h : (L0594Hi i).toQ - (L0594Cq i).toQ ≤ (L0594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0594Ctx : NLCtx L0594Cert :=
  mkCtx L0594Cert L0594Hlo L0594Hhi L0594Hwlo L0594Hwhi

/-- **The packed terminal accepts `L0594`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0594Term : pCheckTerm L0594W L0594Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0594TermPos : ∀ x ∈ L0594Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0594Ctx) L0594W_le L0594W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0594Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0594Shape pshapes_len)
    L0594Shape hpos hfoldPS L0594Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0594Bank {x : Fin 6 → ℝ} (hx : x ∈ L0594Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0594TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0595 -/

def L0595Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0595Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0595Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0595Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0595Cert : NLICert6 := mkRad2Cert L0595Lo L0595Hi L0595Cq L0595Wq

def L0595W : Fin 6 → PInt := rad2W L0595Cert

theorem L0595W_le : ∀ i, (L0595Cert.wq i).toQ ≤ (L0595W i).toQ := rad2W_le _

theorem L0595W_nonneg : ∀ i, 0 ≤ (L0595Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0595Wq i).toQ := by fin_cases i <;> norm_num [L0595Wq, QR.toQ]
  exact h

theorem L0595Shape : L0595Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0595Hlo : ∀ i, ((L0595Lo i).toQ : ℝ) ≤ ((L0595Cq i).toQ : ℝ) := by
  intro i
  have h : (L0595Lo i).toQ ≤ (L0595Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0595Hhi : ∀ i, ((L0595Cq i).toQ : ℝ) ≤ ((L0595Hi i).toQ : ℝ) := by
  intro i
  have h : (L0595Cq i).toQ ≤ (L0595Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0595Hwlo : ∀ i, ((L0595Cq i).toQ : ℝ) - ((L0595Lo i).toQ : ℝ) ≤ ((L0595Wq i).toQ : ℝ) := by
  intro i
  have h : (L0595Cq i).toQ - (L0595Lo i).toQ ≤ (L0595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0595Hwhi : ∀ i, ((L0595Hi i).toQ : ℝ) - ((L0595Cq i).toQ : ℝ) ≤ ((L0595Wq i).toQ : ℝ) := by
  intro i
  have h : (L0595Hi i).toQ - (L0595Cq i).toQ ≤ (L0595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0595Ctx : NLCtx L0595Cert :=
  mkCtx L0595Cert L0595Hlo L0595Hhi L0595Hwlo L0595Hwhi

/-- **The packed terminal accepts `L0595`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0595Term : pCheckTerm L0595W L0595Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0595TermPos : ∀ x ∈ L0595Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0595Ctx) L0595W_le L0595W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0595Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0595Shape pshapes_len)
    L0595Shape hpos hfoldPS L0595Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0595Bank {x : Fin 6 → ℝ} (hx : x ∈ L0595Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0595TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0596 -/

def L0596Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0596Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0596Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0596Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0596Cert : NLICert6 := mkRad2Cert L0596Lo L0596Hi L0596Cq L0596Wq

def L0596W : Fin 6 → PInt := rad2W L0596Cert

theorem L0596W_le : ∀ i, (L0596Cert.wq i).toQ ≤ (L0596W i).toQ := rad2W_le _

theorem L0596W_nonneg : ∀ i, 0 ≤ (L0596Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0596Wq i).toQ := by fin_cases i <;> norm_num [L0596Wq, QR.toQ]
  exact h

theorem L0596Shape : L0596Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0596Hlo : ∀ i, ((L0596Lo i).toQ : ℝ) ≤ ((L0596Cq i).toQ : ℝ) := by
  intro i
  have h : (L0596Lo i).toQ ≤ (L0596Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0596Hhi : ∀ i, ((L0596Cq i).toQ : ℝ) ≤ ((L0596Hi i).toQ : ℝ) := by
  intro i
  have h : (L0596Cq i).toQ ≤ (L0596Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0596Hwlo : ∀ i, ((L0596Cq i).toQ : ℝ) - ((L0596Lo i).toQ : ℝ) ≤ ((L0596Wq i).toQ : ℝ) := by
  intro i
  have h : (L0596Cq i).toQ - (L0596Lo i).toQ ≤ (L0596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0596Hwhi : ∀ i, ((L0596Hi i).toQ : ℝ) - ((L0596Cq i).toQ : ℝ) ≤ ((L0596Wq i).toQ : ℝ) := by
  intro i
  have h : (L0596Hi i).toQ - (L0596Cq i).toQ ≤ (L0596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0596Ctx : NLCtx L0596Cert :=
  mkCtx L0596Cert L0596Hlo L0596Hhi L0596Hwlo L0596Hwhi

/-- **The packed terminal accepts `L0596`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0596Term : pCheckTerm L0596W L0596Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0596TermPos : ∀ x ∈ L0596Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0596Ctx) L0596W_le L0596W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0596Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0596Shape pshapes_len)
    L0596Shape hpos hfoldPS L0596Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0596Bank {x : Fin 6 → ℝ} (hx : x ∈ L0596Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0596TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0597 -/

def L0597Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0597Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0597Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0597Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0597Cert : NLICert6 := mkRad2Cert L0597Lo L0597Hi L0597Cq L0597Wq

def L0597W : Fin 6 → PInt := rad2W L0597Cert

theorem L0597W_le : ∀ i, (L0597Cert.wq i).toQ ≤ (L0597W i).toQ := rad2W_le _

theorem L0597W_nonneg : ∀ i, 0 ≤ (L0597Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0597Wq i).toQ := by fin_cases i <;> norm_num [L0597Wq, QR.toQ]
  exact h

theorem L0597Shape : L0597Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0597Hlo : ∀ i, ((L0597Lo i).toQ : ℝ) ≤ ((L0597Cq i).toQ : ℝ) := by
  intro i
  have h : (L0597Lo i).toQ ≤ (L0597Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0597Hhi : ∀ i, ((L0597Cq i).toQ : ℝ) ≤ ((L0597Hi i).toQ : ℝ) := by
  intro i
  have h : (L0597Cq i).toQ ≤ (L0597Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0597Hwlo : ∀ i, ((L0597Cq i).toQ : ℝ) - ((L0597Lo i).toQ : ℝ) ≤ ((L0597Wq i).toQ : ℝ) := by
  intro i
  have h : (L0597Cq i).toQ - (L0597Lo i).toQ ≤ (L0597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0597Hwhi : ∀ i, ((L0597Hi i).toQ : ℝ) - ((L0597Cq i).toQ : ℝ) ≤ ((L0597Wq i).toQ : ℝ) := by
  intro i
  have h : (L0597Hi i).toQ - (L0597Cq i).toQ ≤ (L0597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0597Ctx : NLCtx L0597Cert :=
  mkCtx L0597Cert L0597Hlo L0597Hhi L0597Hwlo L0597Hwhi

/-- **The packed terminal accepts `L0597`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0597Term : pCheckTerm L0597W L0597Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0597TermPos : ∀ x ∈ L0597Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0597Ctx) L0597W_le L0597W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0597Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0597Shape pshapes_len)
    L0597Shape hpos hfoldPS L0597Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0597Bank {x : Fin 6 → ℝ} (hx : x ∈ L0597Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0597TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0598 -/

def L0598Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0598Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0598Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0598Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0598Cert : NLICert6 := mkRad2Cert L0598Lo L0598Hi L0598Cq L0598Wq

def L0598W : Fin 6 → PInt := rad2W L0598Cert

theorem L0598W_le : ∀ i, (L0598Cert.wq i).toQ ≤ (L0598W i).toQ := rad2W_le _

theorem L0598W_nonneg : ∀ i, 0 ≤ (L0598Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0598Wq i).toQ := by fin_cases i <;> norm_num [L0598Wq, QR.toQ]
  exact h

theorem L0598Shape : L0598Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0598Hlo : ∀ i, ((L0598Lo i).toQ : ℝ) ≤ ((L0598Cq i).toQ : ℝ) := by
  intro i
  have h : (L0598Lo i).toQ ≤ (L0598Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0598Hhi : ∀ i, ((L0598Cq i).toQ : ℝ) ≤ ((L0598Hi i).toQ : ℝ) := by
  intro i
  have h : (L0598Cq i).toQ ≤ (L0598Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0598Hwlo : ∀ i, ((L0598Cq i).toQ : ℝ) - ((L0598Lo i).toQ : ℝ) ≤ ((L0598Wq i).toQ : ℝ) := by
  intro i
  have h : (L0598Cq i).toQ - (L0598Lo i).toQ ≤ (L0598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0598Hwhi : ∀ i, ((L0598Hi i).toQ : ℝ) - ((L0598Cq i).toQ : ℝ) ≤ ((L0598Wq i).toQ : ℝ) := by
  intro i
  have h : (L0598Hi i).toQ - (L0598Cq i).toQ ≤ (L0598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0598Ctx : NLCtx L0598Cert :=
  mkCtx L0598Cert L0598Hlo L0598Hhi L0598Hwlo L0598Hwhi

/-- **The packed terminal accepts `L0598`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0598Term : pCheckTerm L0598W L0598Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0598TermPos : ∀ x ∈ L0598Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0598Ctx) L0598W_le L0598W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0598Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0598Shape pshapes_len)
    L0598Shape hpos hfoldPS L0598Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0598Bank {x : Fin 6 → ℝ} (hx : x ∈ L0598Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0598TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0599 -/

def L0599Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0599Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0599Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0599Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0599Cert : NLICert6 := mkRad2Cert L0599Lo L0599Hi L0599Cq L0599Wq

def L0599W : Fin 6 → PInt := rad2W L0599Cert

theorem L0599W_le : ∀ i, (L0599Cert.wq i).toQ ≤ (L0599W i).toQ := rad2W_le _

theorem L0599W_nonneg : ∀ i, 0 ≤ (L0599Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0599Wq i).toQ := by fin_cases i <;> norm_num [L0599Wq, QR.toQ]
  exact h

theorem L0599Shape : L0599Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0599Hlo : ∀ i, ((L0599Lo i).toQ : ℝ) ≤ ((L0599Cq i).toQ : ℝ) := by
  intro i
  have h : (L0599Lo i).toQ ≤ (L0599Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0599Hhi : ∀ i, ((L0599Cq i).toQ : ℝ) ≤ ((L0599Hi i).toQ : ℝ) := by
  intro i
  have h : (L0599Cq i).toQ ≤ (L0599Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0599Hwlo : ∀ i, ((L0599Cq i).toQ : ℝ) - ((L0599Lo i).toQ : ℝ) ≤ ((L0599Wq i).toQ : ℝ) := by
  intro i
  have h : (L0599Cq i).toQ - (L0599Lo i).toQ ≤ (L0599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0599Hwhi : ∀ i, ((L0599Hi i).toQ : ℝ) - ((L0599Cq i).toQ : ℝ) ≤ ((L0599Wq i).toQ : ℝ) := by
  intro i
  have h : (L0599Hi i).toQ - (L0599Cq i).toQ ≤ (L0599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0599Ctx : NLCtx L0599Cert :=
  mkCtx L0599Cert L0599Hlo L0599Hhi L0599Hwlo L0599Hwhi

/-- **The packed terminal accepts `L0599`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0599Term : pCheckTerm L0599W L0599Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0599TermPos : ∀ x ∈ L0599Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0599Ctx) L0599W_le L0599W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0599Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0599Shape pshapes_len)
    L0599Shape hpos hfoldPS L0599Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0599Bank {x : Fin 6 → ℝ} (hx : x ∈ L0599Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0599TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0600 -/

def L0600Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0600Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0600Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0600Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0600Cert : NLICert6 := mkRad2Cert L0600Lo L0600Hi L0600Cq L0600Wq

def L0600W : Fin 6 → PInt := rad2W L0600Cert

theorem L0600W_le : ∀ i, (L0600Cert.wq i).toQ ≤ (L0600W i).toQ := rad2W_le _

theorem L0600W_nonneg : ∀ i, 0 ≤ (L0600Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0600Wq i).toQ := by fin_cases i <;> norm_num [L0600Wq, QR.toQ]
  exact h

theorem L0600Shape : L0600Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0600Hlo : ∀ i, ((L0600Lo i).toQ : ℝ) ≤ ((L0600Cq i).toQ : ℝ) := by
  intro i
  have h : (L0600Lo i).toQ ≤ (L0600Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0600Hhi : ∀ i, ((L0600Cq i).toQ : ℝ) ≤ ((L0600Hi i).toQ : ℝ) := by
  intro i
  have h : (L0600Cq i).toQ ≤ (L0600Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0600Hwlo : ∀ i, ((L0600Cq i).toQ : ℝ) - ((L0600Lo i).toQ : ℝ) ≤ ((L0600Wq i).toQ : ℝ) := by
  intro i
  have h : (L0600Cq i).toQ - (L0600Lo i).toQ ≤ (L0600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0600Hwhi : ∀ i, ((L0600Hi i).toQ : ℝ) - ((L0600Cq i).toQ : ℝ) ≤ ((L0600Wq i).toQ : ℝ) := by
  intro i
  have h : (L0600Hi i).toQ - (L0600Cq i).toQ ≤ (L0600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0600Ctx : NLCtx L0600Cert :=
  mkCtx L0600Cert L0600Hlo L0600Hhi L0600Hwlo L0600Hwhi

/-- **The packed terminal accepts `L0600`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0600Term : pCheckTerm L0600W L0600Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0600TermPos : ∀ x ∈ L0600Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0600Ctx) L0600W_le L0600W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0600Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0600Shape pshapes_len)
    L0600Shape hpos hfoldPS L0600Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0600Bank {x : Fin 6 → ℝ} (hx : x ∈ L0600Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0600TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0601 -/

def L0601Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0601Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0601Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0601Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0601Cert : NLICert6 := mkRad2Cert L0601Lo L0601Hi L0601Cq L0601Wq

def L0601W : Fin 6 → PInt := rad2W L0601Cert

theorem L0601W_le : ∀ i, (L0601Cert.wq i).toQ ≤ (L0601W i).toQ := rad2W_le _

theorem L0601W_nonneg : ∀ i, 0 ≤ (L0601Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0601Wq i).toQ := by fin_cases i <;> norm_num [L0601Wq, QR.toQ]
  exact h

theorem L0601Shape : L0601Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0601Hlo : ∀ i, ((L0601Lo i).toQ : ℝ) ≤ ((L0601Cq i).toQ : ℝ) := by
  intro i
  have h : (L0601Lo i).toQ ≤ (L0601Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0601Hhi : ∀ i, ((L0601Cq i).toQ : ℝ) ≤ ((L0601Hi i).toQ : ℝ) := by
  intro i
  have h : (L0601Cq i).toQ ≤ (L0601Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0601Hwlo : ∀ i, ((L0601Cq i).toQ : ℝ) - ((L0601Lo i).toQ : ℝ) ≤ ((L0601Wq i).toQ : ℝ) := by
  intro i
  have h : (L0601Cq i).toQ - (L0601Lo i).toQ ≤ (L0601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0601Hwhi : ∀ i, ((L0601Hi i).toQ : ℝ) - ((L0601Cq i).toQ : ℝ) ≤ ((L0601Wq i).toQ : ℝ) := by
  intro i
  have h : (L0601Hi i).toQ - (L0601Cq i).toQ ≤ (L0601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0601Ctx : NLCtx L0601Cert :=
  mkCtx L0601Cert L0601Hlo L0601Hhi L0601Hwlo L0601Hwhi

/-- **The packed terminal accepts `L0601`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0601Term : pCheckTerm L0601W L0601Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0601TermPos : ∀ x ∈ L0601Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0601Ctx) L0601W_le L0601W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0601Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0601Shape pshapes_len)
    L0601Shape hpos hfoldPS L0601Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0601Bank {x : Fin 6 → ℝ} (hx : x ∈ L0601Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0601TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0602 -/

def L0602Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0602Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0602Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0602Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0602Cert : NLICert6 := mkRad2Cert L0602Lo L0602Hi L0602Cq L0602Wq

def L0602W : Fin 6 → PInt := rad2W L0602Cert

theorem L0602W_le : ∀ i, (L0602Cert.wq i).toQ ≤ (L0602W i).toQ := rad2W_le _

theorem L0602W_nonneg : ∀ i, 0 ≤ (L0602Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0602Wq i).toQ := by fin_cases i <;> norm_num [L0602Wq, QR.toQ]
  exact h

theorem L0602Shape : L0602Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0602Hlo : ∀ i, ((L0602Lo i).toQ : ℝ) ≤ ((L0602Cq i).toQ : ℝ) := by
  intro i
  have h : (L0602Lo i).toQ ≤ (L0602Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0602Hhi : ∀ i, ((L0602Cq i).toQ : ℝ) ≤ ((L0602Hi i).toQ : ℝ) := by
  intro i
  have h : (L0602Cq i).toQ ≤ (L0602Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0602Hwlo : ∀ i, ((L0602Cq i).toQ : ℝ) - ((L0602Lo i).toQ : ℝ) ≤ ((L0602Wq i).toQ : ℝ) := by
  intro i
  have h : (L0602Cq i).toQ - (L0602Lo i).toQ ≤ (L0602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0602Hwhi : ∀ i, ((L0602Hi i).toQ : ℝ) - ((L0602Cq i).toQ : ℝ) ≤ ((L0602Wq i).toQ : ℝ) := by
  intro i
  have h : (L0602Hi i).toQ - (L0602Cq i).toQ ≤ (L0602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0602Ctx : NLCtx L0602Cert :=
  mkCtx L0602Cert L0602Hlo L0602Hhi L0602Hwlo L0602Hwhi

/-- **The packed terminal accepts `L0602`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0602Term : pCheckTerm L0602W L0602Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0602TermPos : ∀ x ∈ L0602Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0602Ctx) L0602W_le L0602W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0602Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0602Shape pshapes_len)
    L0602Shape hpos hfoldPS L0602Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0602Bank {x : Fin 6 → ℝ} (hx : x ∈ L0602Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0602TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0603 -/

def L0603Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0603Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0603Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0603Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0603Cert : NLICert6 := mkRad2Cert L0603Lo L0603Hi L0603Cq L0603Wq

def L0603W : Fin 6 → PInt := rad2W L0603Cert

theorem L0603W_le : ∀ i, (L0603Cert.wq i).toQ ≤ (L0603W i).toQ := rad2W_le _

theorem L0603W_nonneg : ∀ i, 0 ≤ (L0603Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0603Wq i).toQ := by fin_cases i <;> norm_num [L0603Wq, QR.toQ]
  exact h

theorem L0603Shape : L0603Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0603Hlo : ∀ i, ((L0603Lo i).toQ : ℝ) ≤ ((L0603Cq i).toQ : ℝ) := by
  intro i
  have h : (L0603Lo i).toQ ≤ (L0603Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0603Hhi : ∀ i, ((L0603Cq i).toQ : ℝ) ≤ ((L0603Hi i).toQ : ℝ) := by
  intro i
  have h : (L0603Cq i).toQ ≤ (L0603Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0603Hwlo : ∀ i, ((L0603Cq i).toQ : ℝ) - ((L0603Lo i).toQ : ℝ) ≤ ((L0603Wq i).toQ : ℝ) := by
  intro i
  have h : (L0603Cq i).toQ - (L0603Lo i).toQ ≤ (L0603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0603Hwhi : ∀ i, ((L0603Hi i).toQ : ℝ) - ((L0603Cq i).toQ : ℝ) ≤ ((L0603Wq i).toQ : ℝ) := by
  intro i
  have h : (L0603Hi i).toQ - (L0603Cq i).toQ ≤ (L0603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0603Ctx : NLCtx L0603Cert :=
  mkCtx L0603Cert L0603Hlo L0603Hhi L0603Hwlo L0603Hwhi

/-- **The packed terminal accepts `L0603`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0603Term : pCheckTerm L0603W L0603Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0603TermPos : ∀ x ∈ L0603Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0603Ctx) L0603W_le L0603W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0603Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0603Shape pshapes_len)
    L0603Shape hpos hfoldPS L0603Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0603Bank {x : Fin 6 → ℝ} (hx : x ∈ L0603Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0603TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0604 -/

def L0604Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0604Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0604Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0604Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0604Cert : NLICert6 := mkRad2Cert L0604Lo L0604Hi L0604Cq L0604Wq

def L0604W : Fin 6 → PInt := rad2W L0604Cert

theorem L0604W_le : ∀ i, (L0604Cert.wq i).toQ ≤ (L0604W i).toQ := rad2W_le _

theorem L0604W_nonneg : ∀ i, 0 ≤ (L0604Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0604Wq i).toQ := by fin_cases i <;> norm_num [L0604Wq, QR.toQ]
  exact h

theorem L0604Shape : L0604Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0604Hlo : ∀ i, ((L0604Lo i).toQ : ℝ) ≤ ((L0604Cq i).toQ : ℝ) := by
  intro i
  have h : (L0604Lo i).toQ ≤ (L0604Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0604Hhi : ∀ i, ((L0604Cq i).toQ : ℝ) ≤ ((L0604Hi i).toQ : ℝ) := by
  intro i
  have h : (L0604Cq i).toQ ≤ (L0604Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0604Hwlo : ∀ i, ((L0604Cq i).toQ : ℝ) - ((L0604Lo i).toQ : ℝ) ≤ ((L0604Wq i).toQ : ℝ) := by
  intro i
  have h : (L0604Cq i).toQ - (L0604Lo i).toQ ≤ (L0604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0604Hwhi : ∀ i, ((L0604Hi i).toQ : ℝ) - ((L0604Cq i).toQ : ℝ) ≤ ((L0604Wq i).toQ : ℝ) := by
  intro i
  have h : (L0604Hi i).toQ - (L0604Cq i).toQ ≤ (L0604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0604Ctx : NLCtx L0604Cert :=
  mkCtx L0604Cert L0604Hlo L0604Hhi L0604Hwlo L0604Hwhi

/-- **The packed terminal accepts `L0604`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0604Term : pCheckTerm L0604W L0604Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0604TermPos : ∀ x ∈ L0604Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0604Ctx) L0604W_le L0604W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0604Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0604Shape pshapes_len)
    L0604Shape hpos hfoldPS L0604Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0604Bank {x : Fin 6 → ℝ} (hx : x ∈ L0604Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0604TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0605 -/

def L0605Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0605Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0605Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0605Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0605Cert : NLICert6 := mkRad2Cert L0605Lo L0605Hi L0605Cq L0605Wq

def L0605W : Fin 6 → PInt := rad2W L0605Cert

theorem L0605W_le : ∀ i, (L0605Cert.wq i).toQ ≤ (L0605W i).toQ := rad2W_le _

theorem L0605W_nonneg : ∀ i, 0 ≤ (L0605Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0605Wq i).toQ := by fin_cases i <;> norm_num [L0605Wq, QR.toQ]
  exact h

theorem L0605Shape : L0605Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0605Hlo : ∀ i, ((L0605Lo i).toQ : ℝ) ≤ ((L0605Cq i).toQ : ℝ) := by
  intro i
  have h : (L0605Lo i).toQ ≤ (L0605Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0605Hhi : ∀ i, ((L0605Cq i).toQ : ℝ) ≤ ((L0605Hi i).toQ : ℝ) := by
  intro i
  have h : (L0605Cq i).toQ ≤ (L0605Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0605Hwlo : ∀ i, ((L0605Cq i).toQ : ℝ) - ((L0605Lo i).toQ : ℝ) ≤ ((L0605Wq i).toQ : ℝ) := by
  intro i
  have h : (L0605Cq i).toQ - (L0605Lo i).toQ ≤ (L0605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0605Hwhi : ∀ i, ((L0605Hi i).toQ : ℝ) - ((L0605Cq i).toQ : ℝ) ≤ ((L0605Wq i).toQ : ℝ) := by
  intro i
  have h : (L0605Hi i).toQ - (L0605Cq i).toQ ≤ (L0605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0605Ctx : NLCtx L0605Cert :=
  mkCtx L0605Cert L0605Hlo L0605Hhi L0605Hwlo L0605Hwhi

/-- **The packed terminal accepts `L0605`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0605Term : pCheckTerm L0605W L0605Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0605TermPos : ∀ x ∈ L0605Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0605Ctx) L0605W_le L0605W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0605Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0605Shape pshapes_len)
    L0605Shape hpos hfoldPS L0605Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0605Bank {x : Fin 6 → ℝ} (hx : x ∈ L0605Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0605TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0606 -/

def L0606Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0606Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0606Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0606Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0606Cert : NLICert6 := mkRad2Cert L0606Lo L0606Hi L0606Cq L0606Wq

def L0606W : Fin 6 → PInt := rad2W L0606Cert

theorem L0606W_le : ∀ i, (L0606Cert.wq i).toQ ≤ (L0606W i).toQ := rad2W_le _

theorem L0606W_nonneg : ∀ i, 0 ≤ (L0606Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0606Wq i).toQ := by fin_cases i <;> norm_num [L0606Wq, QR.toQ]
  exact h

theorem L0606Shape : L0606Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0606Hlo : ∀ i, ((L0606Lo i).toQ : ℝ) ≤ ((L0606Cq i).toQ : ℝ) := by
  intro i
  have h : (L0606Lo i).toQ ≤ (L0606Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0606Hhi : ∀ i, ((L0606Cq i).toQ : ℝ) ≤ ((L0606Hi i).toQ : ℝ) := by
  intro i
  have h : (L0606Cq i).toQ ≤ (L0606Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0606Hwlo : ∀ i, ((L0606Cq i).toQ : ℝ) - ((L0606Lo i).toQ : ℝ) ≤ ((L0606Wq i).toQ : ℝ) := by
  intro i
  have h : (L0606Cq i).toQ - (L0606Lo i).toQ ≤ (L0606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0606Hwhi : ∀ i, ((L0606Hi i).toQ : ℝ) - ((L0606Cq i).toQ : ℝ) ≤ ((L0606Wq i).toQ : ℝ) := by
  intro i
  have h : (L0606Hi i).toQ - (L0606Cq i).toQ ≤ (L0606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0606Ctx : NLCtx L0606Cert :=
  mkCtx L0606Cert L0606Hlo L0606Hhi L0606Hwlo L0606Hwhi

/-- **The packed terminal accepts `L0606`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0606Term : pCheckTerm L0606W L0606Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0606TermPos : ∀ x ∈ L0606Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0606Ctx) L0606W_le L0606W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0606Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0606Shape pshapes_len)
    L0606Shape hpos hfoldPS L0606Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0606Bank {x : Fin 6 → ℝ} (hx : x ∈ L0606Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0606TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0607 -/

def L0607Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0607Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0607Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0607Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0607Cert : NLICert6 := mkRad2Cert L0607Lo L0607Hi L0607Cq L0607Wq

def L0607W : Fin 6 → PInt := rad2W L0607Cert

theorem L0607W_le : ∀ i, (L0607Cert.wq i).toQ ≤ (L0607W i).toQ := rad2W_le _

theorem L0607W_nonneg : ∀ i, 0 ≤ (L0607Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0607Wq i).toQ := by fin_cases i <;> norm_num [L0607Wq, QR.toQ]
  exact h

theorem L0607Shape : L0607Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0607Hlo : ∀ i, ((L0607Lo i).toQ : ℝ) ≤ ((L0607Cq i).toQ : ℝ) := by
  intro i
  have h : (L0607Lo i).toQ ≤ (L0607Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0607Hhi : ∀ i, ((L0607Cq i).toQ : ℝ) ≤ ((L0607Hi i).toQ : ℝ) := by
  intro i
  have h : (L0607Cq i).toQ ≤ (L0607Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0607Hwlo : ∀ i, ((L0607Cq i).toQ : ℝ) - ((L0607Lo i).toQ : ℝ) ≤ ((L0607Wq i).toQ : ℝ) := by
  intro i
  have h : (L0607Cq i).toQ - (L0607Lo i).toQ ≤ (L0607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0607Hwhi : ∀ i, ((L0607Hi i).toQ : ℝ) - ((L0607Cq i).toQ : ℝ) ≤ ((L0607Wq i).toQ : ℝ) := by
  intro i
  have h : (L0607Hi i).toQ - (L0607Cq i).toQ ≤ (L0607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0607Ctx : NLCtx L0607Cert :=
  mkCtx L0607Cert L0607Hlo L0607Hhi L0607Hwlo L0607Hwhi

/-- **The packed terminal accepts `L0607`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0607Term : pCheckTerm L0607W L0607Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0607TermPos : ∀ x ∈ L0607Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0607Ctx) L0607W_le L0607W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0607Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0607Shape pshapes_len)
    L0607Shape hpos hfoldPS L0607Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0607Bank {x : Fin 6 → ℝ} (hx : x ∈ L0607Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0607TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
