/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_038 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0608 -/

def L0608Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0608Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0608Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0608Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0608Cert : NLICert6 := mkRad2Cert L0608Lo L0608Hi L0608Cq L0608Wq

def L0608W : Fin 6 → PInt := rad2W L0608Cert

theorem L0608W_le : ∀ i, (L0608Cert.wq i).toQ ≤ (L0608W i).toQ := rad2W_le _

theorem L0608W_nonneg : ∀ i, 0 ≤ (L0608Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0608Wq i).toQ := by fin_cases i <;> norm_num [L0608Wq, QR.toQ]
  exact h

theorem L0608Shape : L0608Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0608Hlo : ∀ i, ((L0608Lo i).toQ : ℝ) ≤ ((L0608Cq i).toQ : ℝ) := by
  intro i
  have h : (L0608Lo i).toQ ≤ (L0608Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0608Hhi : ∀ i, ((L0608Cq i).toQ : ℝ) ≤ ((L0608Hi i).toQ : ℝ) := by
  intro i
  have h : (L0608Cq i).toQ ≤ (L0608Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0608Hwlo : ∀ i, ((L0608Cq i).toQ : ℝ) - ((L0608Lo i).toQ : ℝ) ≤ ((L0608Wq i).toQ : ℝ) := by
  intro i
  have h : (L0608Cq i).toQ - (L0608Lo i).toQ ≤ (L0608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0608Hwhi : ∀ i, ((L0608Hi i).toQ : ℝ) - ((L0608Cq i).toQ : ℝ) ≤ ((L0608Wq i).toQ : ℝ) := by
  intro i
  have h : (L0608Hi i).toQ - (L0608Cq i).toQ ≤ (L0608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0608Ctx : NLCtx L0608Cert :=
  mkCtx L0608Cert L0608Hlo L0608Hhi L0608Hwlo L0608Hwhi

/-- **The packed terminal accepts `L0608`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0608Term : pCheckTerm L0608W L0608Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0608TermPos : ∀ x ∈ L0608Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0608Ctx) L0608W_le L0608W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0608Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0608Shape pshapes_len)
    L0608Shape hpos hfoldPS L0608Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0608Bank {x : Fin 6 → ℝ} (hx : x ∈ L0608Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0608TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0609 -/

def L0609Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0609Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0609Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0609Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0609Cert : NLICert6 := mkRad2Cert L0609Lo L0609Hi L0609Cq L0609Wq

def L0609W : Fin 6 → PInt := rad2W L0609Cert

theorem L0609W_le : ∀ i, (L0609Cert.wq i).toQ ≤ (L0609W i).toQ := rad2W_le _

theorem L0609W_nonneg : ∀ i, 0 ≤ (L0609Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0609Wq i).toQ := by fin_cases i <;> norm_num [L0609Wq, QR.toQ]
  exact h

theorem L0609Shape : L0609Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0609Hlo : ∀ i, ((L0609Lo i).toQ : ℝ) ≤ ((L0609Cq i).toQ : ℝ) := by
  intro i
  have h : (L0609Lo i).toQ ≤ (L0609Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0609Hhi : ∀ i, ((L0609Cq i).toQ : ℝ) ≤ ((L0609Hi i).toQ : ℝ) := by
  intro i
  have h : (L0609Cq i).toQ ≤ (L0609Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0609Hwlo : ∀ i, ((L0609Cq i).toQ : ℝ) - ((L0609Lo i).toQ : ℝ) ≤ ((L0609Wq i).toQ : ℝ) := by
  intro i
  have h : (L0609Cq i).toQ - (L0609Lo i).toQ ≤ (L0609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0609Hwhi : ∀ i, ((L0609Hi i).toQ : ℝ) - ((L0609Cq i).toQ : ℝ) ≤ ((L0609Wq i).toQ : ℝ) := by
  intro i
  have h : (L0609Hi i).toQ - (L0609Cq i).toQ ≤ (L0609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0609Ctx : NLCtx L0609Cert :=
  mkCtx L0609Cert L0609Hlo L0609Hhi L0609Hwlo L0609Hwhi

/-- **The packed terminal accepts `L0609`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0609Term : pCheckTerm L0609W L0609Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0609TermPos : ∀ x ∈ L0609Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0609Ctx) L0609W_le L0609W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0609Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0609Shape pshapes_len)
    L0609Shape hpos hfoldPS L0609Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0609Bank {x : Fin 6 → ℝ} (hx : x ∈ L0609Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0609TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0610 -/

def L0610Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0610Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0610Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0610Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0610Cert : NLICert6 := mkRad2Cert L0610Lo L0610Hi L0610Cq L0610Wq

def L0610W : Fin 6 → PInt := rad2W L0610Cert

theorem L0610W_le : ∀ i, (L0610Cert.wq i).toQ ≤ (L0610W i).toQ := rad2W_le _

theorem L0610W_nonneg : ∀ i, 0 ≤ (L0610Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0610Wq i).toQ := by fin_cases i <;> norm_num [L0610Wq, QR.toQ]
  exact h

theorem L0610Shape : L0610Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0610Hlo : ∀ i, ((L0610Lo i).toQ : ℝ) ≤ ((L0610Cq i).toQ : ℝ) := by
  intro i
  have h : (L0610Lo i).toQ ≤ (L0610Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0610Hhi : ∀ i, ((L0610Cq i).toQ : ℝ) ≤ ((L0610Hi i).toQ : ℝ) := by
  intro i
  have h : (L0610Cq i).toQ ≤ (L0610Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0610Hwlo : ∀ i, ((L0610Cq i).toQ : ℝ) - ((L0610Lo i).toQ : ℝ) ≤ ((L0610Wq i).toQ : ℝ) := by
  intro i
  have h : (L0610Cq i).toQ - (L0610Lo i).toQ ≤ (L0610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0610Hwhi : ∀ i, ((L0610Hi i).toQ : ℝ) - ((L0610Cq i).toQ : ℝ) ≤ ((L0610Wq i).toQ : ℝ) := by
  intro i
  have h : (L0610Hi i).toQ - (L0610Cq i).toQ ≤ (L0610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0610Ctx : NLCtx L0610Cert :=
  mkCtx L0610Cert L0610Hlo L0610Hhi L0610Hwlo L0610Hwhi

/-- **The packed terminal accepts `L0610`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0610Term : pCheckTerm L0610W L0610Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0610TermPos : ∀ x ∈ L0610Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0610Ctx) L0610W_le L0610W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0610Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0610Shape pshapes_len)
    L0610Shape hpos hfoldPS L0610Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0610Bank {x : Fin 6 → ℝ} (hx : x ∈ L0610Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0610TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0611 -/

def L0611Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0611Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0611Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0611Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0611Cert : NLICert6 := mkRad2Cert L0611Lo L0611Hi L0611Cq L0611Wq

def L0611W : Fin 6 → PInt := rad2W L0611Cert

theorem L0611W_le : ∀ i, (L0611Cert.wq i).toQ ≤ (L0611W i).toQ := rad2W_le _

theorem L0611W_nonneg : ∀ i, 0 ≤ (L0611Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0611Wq i).toQ := by fin_cases i <;> norm_num [L0611Wq, QR.toQ]
  exact h

theorem L0611Shape : L0611Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0611Hlo : ∀ i, ((L0611Lo i).toQ : ℝ) ≤ ((L0611Cq i).toQ : ℝ) := by
  intro i
  have h : (L0611Lo i).toQ ≤ (L0611Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0611Hhi : ∀ i, ((L0611Cq i).toQ : ℝ) ≤ ((L0611Hi i).toQ : ℝ) := by
  intro i
  have h : (L0611Cq i).toQ ≤ (L0611Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0611Hwlo : ∀ i, ((L0611Cq i).toQ : ℝ) - ((L0611Lo i).toQ : ℝ) ≤ ((L0611Wq i).toQ : ℝ) := by
  intro i
  have h : (L0611Cq i).toQ - (L0611Lo i).toQ ≤ (L0611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0611Hwhi : ∀ i, ((L0611Hi i).toQ : ℝ) - ((L0611Cq i).toQ : ℝ) ≤ ((L0611Wq i).toQ : ℝ) := by
  intro i
  have h : (L0611Hi i).toQ - (L0611Cq i).toQ ≤ (L0611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0611Ctx : NLCtx L0611Cert :=
  mkCtx L0611Cert L0611Hlo L0611Hhi L0611Hwlo L0611Hwhi

/-- **The packed terminal accepts `L0611`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0611Term : pCheckTerm L0611W L0611Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0611TermPos : ∀ x ∈ L0611Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0611Ctx) L0611W_le L0611W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0611Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0611Shape pshapes_len)
    L0611Shape hpos hfoldPS L0611Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0611Bank {x : Fin 6 → ℝ} (hx : x ∈ L0611Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0611TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0612 -/

def L0612Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0612Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0612Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0612Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0612Cert : NLICert6 := mkRad2Cert L0612Lo L0612Hi L0612Cq L0612Wq

def L0612W : Fin 6 → PInt := rad2W L0612Cert

theorem L0612W_le : ∀ i, (L0612Cert.wq i).toQ ≤ (L0612W i).toQ := rad2W_le _

theorem L0612W_nonneg : ∀ i, 0 ≤ (L0612Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0612Wq i).toQ := by fin_cases i <;> norm_num [L0612Wq, QR.toQ]
  exact h

theorem L0612Shape : L0612Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0612Hlo : ∀ i, ((L0612Lo i).toQ : ℝ) ≤ ((L0612Cq i).toQ : ℝ) := by
  intro i
  have h : (L0612Lo i).toQ ≤ (L0612Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0612Hhi : ∀ i, ((L0612Cq i).toQ : ℝ) ≤ ((L0612Hi i).toQ : ℝ) := by
  intro i
  have h : (L0612Cq i).toQ ≤ (L0612Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0612Hwlo : ∀ i, ((L0612Cq i).toQ : ℝ) - ((L0612Lo i).toQ : ℝ) ≤ ((L0612Wq i).toQ : ℝ) := by
  intro i
  have h : (L0612Cq i).toQ - (L0612Lo i).toQ ≤ (L0612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0612Hwhi : ∀ i, ((L0612Hi i).toQ : ℝ) - ((L0612Cq i).toQ : ℝ) ≤ ((L0612Wq i).toQ : ℝ) := by
  intro i
  have h : (L0612Hi i).toQ - (L0612Cq i).toQ ≤ (L0612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0612Ctx : NLCtx L0612Cert :=
  mkCtx L0612Cert L0612Hlo L0612Hhi L0612Hwlo L0612Hwhi

/-- **The packed terminal accepts `L0612`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0612Term : pCheckTerm L0612W L0612Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0612TermPos : ∀ x ∈ L0612Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0612Ctx) L0612W_le L0612W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0612Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0612Shape pshapes_len)
    L0612Shape hpos hfoldPS L0612Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0612Bank {x : Fin 6 → ℝ} (hx : x ∈ L0612Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0612TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0613 -/

def L0613Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0613Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0613Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0613Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0613Cert : NLICert6 := mkRad2Cert L0613Lo L0613Hi L0613Cq L0613Wq

def L0613W : Fin 6 → PInt := rad2W L0613Cert

theorem L0613W_le : ∀ i, (L0613Cert.wq i).toQ ≤ (L0613W i).toQ := rad2W_le _

theorem L0613W_nonneg : ∀ i, 0 ≤ (L0613Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0613Wq i).toQ := by fin_cases i <;> norm_num [L0613Wq, QR.toQ]
  exact h

theorem L0613Shape : L0613Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0613Hlo : ∀ i, ((L0613Lo i).toQ : ℝ) ≤ ((L0613Cq i).toQ : ℝ) := by
  intro i
  have h : (L0613Lo i).toQ ≤ (L0613Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0613Hhi : ∀ i, ((L0613Cq i).toQ : ℝ) ≤ ((L0613Hi i).toQ : ℝ) := by
  intro i
  have h : (L0613Cq i).toQ ≤ (L0613Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0613Hwlo : ∀ i, ((L0613Cq i).toQ : ℝ) - ((L0613Lo i).toQ : ℝ) ≤ ((L0613Wq i).toQ : ℝ) := by
  intro i
  have h : (L0613Cq i).toQ - (L0613Lo i).toQ ≤ (L0613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0613Hwhi : ∀ i, ((L0613Hi i).toQ : ℝ) - ((L0613Cq i).toQ : ℝ) ≤ ((L0613Wq i).toQ : ℝ) := by
  intro i
  have h : (L0613Hi i).toQ - (L0613Cq i).toQ ≤ (L0613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0613Ctx : NLCtx L0613Cert :=
  mkCtx L0613Cert L0613Hlo L0613Hhi L0613Hwlo L0613Hwhi

/-- **The packed terminal accepts `L0613`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0613Term : pCheckTerm L0613W L0613Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0613TermPos : ∀ x ∈ L0613Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0613Ctx) L0613W_le L0613W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0613Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0613Shape pshapes_len)
    L0613Shape hpos hfoldPS L0613Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0613Bank {x : Fin 6 → ℝ} (hx : x ∈ L0613Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0613TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0614 -/

def L0614Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0614Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0614Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0614Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0614Cert : NLICert6 := mkRad2Cert L0614Lo L0614Hi L0614Cq L0614Wq

def L0614W : Fin 6 → PInt := rad2W L0614Cert

theorem L0614W_le : ∀ i, (L0614Cert.wq i).toQ ≤ (L0614W i).toQ := rad2W_le _

theorem L0614W_nonneg : ∀ i, 0 ≤ (L0614Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0614Wq i).toQ := by fin_cases i <;> norm_num [L0614Wq, QR.toQ]
  exact h

theorem L0614Shape : L0614Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0614Hlo : ∀ i, ((L0614Lo i).toQ : ℝ) ≤ ((L0614Cq i).toQ : ℝ) := by
  intro i
  have h : (L0614Lo i).toQ ≤ (L0614Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0614Hhi : ∀ i, ((L0614Cq i).toQ : ℝ) ≤ ((L0614Hi i).toQ : ℝ) := by
  intro i
  have h : (L0614Cq i).toQ ≤ (L0614Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0614Hwlo : ∀ i, ((L0614Cq i).toQ : ℝ) - ((L0614Lo i).toQ : ℝ) ≤ ((L0614Wq i).toQ : ℝ) := by
  intro i
  have h : (L0614Cq i).toQ - (L0614Lo i).toQ ≤ (L0614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0614Hwhi : ∀ i, ((L0614Hi i).toQ : ℝ) - ((L0614Cq i).toQ : ℝ) ≤ ((L0614Wq i).toQ : ℝ) := by
  intro i
  have h : (L0614Hi i).toQ - (L0614Cq i).toQ ≤ (L0614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0614Ctx : NLCtx L0614Cert :=
  mkCtx L0614Cert L0614Hlo L0614Hhi L0614Hwlo L0614Hwhi

/-- **The packed terminal accepts `L0614`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0614Term : pCheckTerm L0614W L0614Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0614TermPos : ∀ x ∈ L0614Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0614Ctx) L0614W_le L0614W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0614Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0614Shape pshapes_len)
    L0614Shape hpos hfoldPS L0614Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0614Bank {x : Fin 6 → ℝ} (hx : x ∈ L0614Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0614TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0615 -/

def L0615Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0615Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0615Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0615Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0615Cert : NLICert6 := mkRad2Cert L0615Lo L0615Hi L0615Cq L0615Wq

def L0615W : Fin 6 → PInt := rad2W L0615Cert

theorem L0615W_le : ∀ i, (L0615Cert.wq i).toQ ≤ (L0615W i).toQ := rad2W_le _

theorem L0615W_nonneg : ∀ i, 0 ≤ (L0615Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0615Wq i).toQ := by fin_cases i <;> norm_num [L0615Wq, QR.toQ]
  exact h

theorem L0615Shape : L0615Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0615Hlo : ∀ i, ((L0615Lo i).toQ : ℝ) ≤ ((L0615Cq i).toQ : ℝ) := by
  intro i
  have h : (L0615Lo i).toQ ≤ (L0615Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0615Hhi : ∀ i, ((L0615Cq i).toQ : ℝ) ≤ ((L0615Hi i).toQ : ℝ) := by
  intro i
  have h : (L0615Cq i).toQ ≤ (L0615Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0615Hwlo : ∀ i, ((L0615Cq i).toQ : ℝ) - ((L0615Lo i).toQ : ℝ) ≤ ((L0615Wq i).toQ : ℝ) := by
  intro i
  have h : (L0615Cq i).toQ - (L0615Lo i).toQ ≤ (L0615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0615Hwhi : ∀ i, ((L0615Hi i).toQ : ℝ) - ((L0615Cq i).toQ : ℝ) ≤ ((L0615Wq i).toQ : ℝ) := by
  intro i
  have h : (L0615Hi i).toQ - (L0615Cq i).toQ ≤ (L0615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0615Ctx : NLCtx L0615Cert :=
  mkCtx L0615Cert L0615Hlo L0615Hhi L0615Hwlo L0615Hwhi

/-- **The packed terminal accepts `L0615`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0615Term : pCheckTerm L0615W L0615Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0615TermPos : ∀ x ∈ L0615Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0615Ctx) L0615W_le L0615W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0615Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0615Shape pshapes_len)
    L0615Shape hpos hfoldPS L0615Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0615Bank {x : Fin 6 → ℝ} (hx : x ∈ L0615Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0615TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0616 -/

def L0616Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0616Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0616Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0616Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0616Cert : NLICert6 := mkRad2Cert L0616Lo L0616Hi L0616Cq L0616Wq

def L0616W : Fin 6 → PInt := rad2W L0616Cert

theorem L0616W_le : ∀ i, (L0616Cert.wq i).toQ ≤ (L0616W i).toQ := rad2W_le _

theorem L0616W_nonneg : ∀ i, 0 ≤ (L0616Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0616Wq i).toQ := by fin_cases i <;> norm_num [L0616Wq, QR.toQ]
  exact h

theorem L0616Shape : L0616Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0616Hlo : ∀ i, ((L0616Lo i).toQ : ℝ) ≤ ((L0616Cq i).toQ : ℝ) := by
  intro i
  have h : (L0616Lo i).toQ ≤ (L0616Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0616Hhi : ∀ i, ((L0616Cq i).toQ : ℝ) ≤ ((L0616Hi i).toQ : ℝ) := by
  intro i
  have h : (L0616Cq i).toQ ≤ (L0616Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0616Hwlo : ∀ i, ((L0616Cq i).toQ : ℝ) - ((L0616Lo i).toQ : ℝ) ≤ ((L0616Wq i).toQ : ℝ) := by
  intro i
  have h : (L0616Cq i).toQ - (L0616Lo i).toQ ≤ (L0616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0616Hwhi : ∀ i, ((L0616Hi i).toQ : ℝ) - ((L0616Cq i).toQ : ℝ) ≤ ((L0616Wq i).toQ : ℝ) := by
  intro i
  have h : (L0616Hi i).toQ - (L0616Cq i).toQ ≤ (L0616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0616Ctx : NLCtx L0616Cert :=
  mkCtx L0616Cert L0616Hlo L0616Hhi L0616Hwlo L0616Hwhi

/-- **The packed terminal accepts `L0616`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0616Term : pCheckTerm L0616W L0616Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0616TermPos : ∀ x ∈ L0616Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0616Ctx) L0616W_le L0616W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0616Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0616Shape pshapes_len)
    L0616Shape hpos hfoldPS L0616Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0616Bank {x : Fin 6 → ℝ} (hx : x ∈ L0616Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0616TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0617 -/

def L0617Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0617Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0617Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0617Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0617Cert : NLICert6 := mkRad2Cert L0617Lo L0617Hi L0617Cq L0617Wq

def L0617W : Fin 6 → PInt := rad2W L0617Cert

theorem L0617W_le : ∀ i, (L0617Cert.wq i).toQ ≤ (L0617W i).toQ := rad2W_le _

theorem L0617W_nonneg : ∀ i, 0 ≤ (L0617Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0617Wq i).toQ := by fin_cases i <;> norm_num [L0617Wq, QR.toQ]
  exact h

theorem L0617Shape : L0617Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0617Hlo : ∀ i, ((L0617Lo i).toQ : ℝ) ≤ ((L0617Cq i).toQ : ℝ) := by
  intro i
  have h : (L0617Lo i).toQ ≤ (L0617Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0617Hhi : ∀ i, ((L0617Cq i).toQ : ℝ) ≤ ((L0617Hi i).toQ : ℝ) := by
  intro i
  have h : (L0617Cq i).toQ ≤ (L0617Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0617Hwlo : ∀ i, ((L0617Cq i).toQ : ℝ) - ((L0617Lo i).toQ : ℝ) ≤ ((L0617Wq i).toQ : ℝ) := by
  intro i
  have h : (L0617Cq i).toQ - (L0617Lo i).toQ ≤ (L0617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0617Hwhi : ∀ i, ((L0617Hi i).toQ : ℝ) - ((L0617Cq i).toQ : ℝ) ≤ ((L0617Wq i).toQ : ℝ) := by
  intro i
  have h : (L0617Hi i).toQ - (L0617Cq i).toQ ≤ (L0617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0617Ctx : NLCtx L0617Cert :=
  mkCtx L0617Cert L0617Hlo L0617Hhi L0617Hwlo L0617Hwhi

/-- **The packed terminal accepts `L0617`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0617Term : pCheckTerm L0617W L0617Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0617TermPos : ∀ x ∈ L0617Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0617Ctx) L0617W_le L0617W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0617Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0617Shape pshapes_len)
    L0617Shape hpos hfoldPS L0617Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0617Bank {x : Fin 6 → ℝ} (hx : x ∈ L0617Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0617TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0618 -/

def L0618Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0618Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0618Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0618Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0618Cert : NLICert6 := mkRad2Cert L0618Lo L0618Hi L0618Cq L0618Wq

def L0618W : Fin 6 → PInt := rad2W L0618Cert

theorem L0618W_le : ∀ i, (L0618Cert.wq i).toQ ≤ (L0618W i).toQ := rad2W_le _

theorem L0618W_nonneg : ∀ i, 0 ≤ (L0618Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0618Wq i).toQ := by fin_cases i <;> norm_num [L0618Wq, QR.toQ]
  exact h

theorem L0618Shape : L0618Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0618Hlo : ∀ i, ((L0618Lo i).toQ : ℝ) ≤ ((L0618Cq i).toQ : ℝ) := by
  intro i
  have h : (L0618Lo i).toQ ≤ (L0618Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0618Hhi : ∀ i, ((L0618Cq i).toQ : ℝ) ≤ ((L0618Hi i).toQ : ℝ) := by
  intro i
  have h : (L0618Cq i).toQ ≤ (L0618Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0618Hwlo : ∀ i, ((L0618Cq i).toQ : ℝ) - ((L0618Lo i).toQ : ℝ) ≤ ((L0618Wq i).toQ : ℝ) := by
  intro i
  have h : (L0618Cq i).toQ - (L0618Lo i).toQ ≤ (L0618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0618Hwhi : ∀ i, ((L0618Hi i).toQ : ℝ) - ((L0618Cq i).toQ : ℝ) ≤ ((L0618Wq i).toQ : ℝ) := by
  intro i
  have h : (L0618Hi i).toQ - (L0618Cq i).toQ ≤ (L0618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0618Ctx : NLCtx L0618Cert :=
  mkCtx L0618Cert L0618Hlo L0618Hhi L0618Hwlo L0618Hwhi

/-- **The packed terminal accepts `L0618`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0618Term : pCheckTerm L0618W L0618Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0618TermPos : ∀ x ∈ L0618Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0618Ctx) L0618W_le L0618W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0618Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0618Shape pshapes_len)
    L0618Shape hpos hfoldPS L0618Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0618Bank {x : Fin 6 → ℝ} (hx : x ∈ L0618Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0618TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0619 -/

def L0619Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0619Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0619Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0619Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0619Cert : NLICert6 := mkRad2Cert L0619Lo L0619Hi L0619Cq L0619Wq

def L0619W : Fin 6 → PInt := rad2W L0619Cert

theorem L0619W_le : ∀ i, (L0619Cert.wq i).toQ ≤ (L0619W i).toQ := rad2W_le _

theorem L0619W_nonneg : ∀ i, 0 ≤ (L0619Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0619Wq i).toQ := by fin_cases i <;> norm_num [L0619Wq, QR.toQ]
  exact h

theorem L0619Shape : L0619Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0619Hlo : ∀ i, ((L0619Lo i).toQ : ℝ) ≤ ((L0619Cq i).toQ : ℝ) := by
  intro i
  have h : (L0619Lo i).toQ ≤ (L0619Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0619Hhi : ∀ i, ((L0619Cq i).toQ : ℝ) ≤ ((L0619Hi i).toQ : ℝ) := by
  intro i
  have h : (L0619Cq i).toQ ≤ (L0619Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0619Hwlo : ∀ i, ((L0619Cq i).toQ : ℝ) - ((L0619Lo i).toQ : ℝ) ≤ ((L0619Wq i).toQ : ℝ) := by
  intro i
  have h : (L0619Cq i).toQ - (L0619Lo i).toQ ≤ (L0619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0619Hwhi : ∀ i, ((L0619Hi i).toQ : ℝ) - ((L0619Cq i).toQ : ℝ) ≤ ((L0619Wq i).toQ : ℝ) := by
  intro i
  have h : (L0619Hi i).toQ - (L0619Cq i).toQ ≤ (L0619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0619Ctx : NLCtx L0619Cert :=
  mkCtx L0619Cert L0619Hlo L0619Hhi L0619Hwlo L0619Hwhi

/-- **The packed terminal accepts `L0619`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0619Term : pCheckTerm L0619W L0619Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0619TermPos : ∀ x ∈ L0619Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0619Ctx) L0619W_le L0619W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0619Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0619Shape pshapes_len)
    L0619Shape hpos hfoldPS L0619Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0619Bank {x : Fin 6 → ℝ} (hx : x ∈ L0619Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0619TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0620 -/

def L0620Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0620Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0620Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0620Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0620Cert : NLICert6 := mkRad2Cert L0620Lo L0620Hi L0620Cq L0620Wq

def L0620W : Fin 6 → PInt := rad2W L0620Cert

theorem L0620W_le : ∀ i, (L0620Cert.wq i).toQ ≤ (L0620W i).toQ := rad2W_le _

theorem L0620W_nonneg : ∀ i, 0 ≤ (L0620Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0620Wq i).toQ := by fin_cases i <;> norm_num [L0620Wq, QR.toQ]
  exact h

theorem L0620Shape : L0620Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0620Hlo : ∀ i, ((L0620Lo i).toQ : ℝ) ≤ ((L0620Cq i).toQ : ℝ) := by
  intro i
  have h : (L0620Lo i).toQ ≤ (L0620Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0620Hhi : ∀ i, ((L0620Cq i).toQ : ℝ) ≤ ((L0620Hi i).toQ : ℝ) := by
  intro i
  have h : (L0620Cq i).toQ ≤ (L0620Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0620Hwlo : ∀ i, ((L0620Cq i).toQ : ℝ) - ((L0620Lo i).toQ : ℝ) ≤ ((L0620Wq i).toQ : ℝ) := by
  intro i
  have h : (L0620Cq i).toQ - (L0620Lo i).toQ ≤ (L0620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0620Hwhi : ∀ i, ((L0620Hi i).toQ : ℝ) - ((L0620Cq i).toQ : ℝ) ≤ ((L0620Wq i).toQ : ℝ) := by
  intro i
  have h : (L0620Hi i).toQ - (L0620Cq i).toQ ≤ (L0620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0620Ctx : NLCtx L0620Cert :=
  mkCtx L0620Cert L0620Hlo L0620Hhi L0620Hwlo L0620Hwhi

/-- **The packed terminal accepts `L0620`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0620Term : pCheckTerm L0620W L0620Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0620TermPos : ∀ x ∈ L0620Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0620Ctx) L0620W_le L0620W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0620Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0620Shape pshapes_len)
    L0620Shape hpos hfoldPS L0620Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0620Bank {x : Fin 6 → ℝ} (hx : x ∈ L0620Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0620TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0621 -/

def L0621Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0621Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0621Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0621Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0621Cert : NLICert6 := mkRad2Cert L0621Lo L0621Hi L0621Cq L0621Wq

def L0621W : Fin 6 → PInt := rad2W L0621Cert

theorem L0621W_le : ∀ i, (L0621Cert.wq i).toQ ≤ (L0621W i).toQ := rad2W_le _

theorem L0621W_nonneg : ∀ i, 0 ≤ (L0621Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0621Wq i).toQ := by fin_cases i <;> norm_num [L0621Wq, QR.toQ]
  exact h

theorem L0621Shape : L0621Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0621Hlo : ∀ i, ((L0621Lo i).toQ : ℝ) ≤ ((L0621Cq i).toQ : ℝ) := by
  intro i
  have h : (L0621Lo i).toQ ≤ (L0621Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0621Hhi : ∀ i, ((L0621Cq i).toQ : ℝ) ≤ ((L0621Hi i).toQ : ℝ) := by
  intro i
  have h : (L0621Cq i).toQ ≤ (L0621Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0621Hwlo : ∀ i, ((L0621Cq i).toQ : ℝ) - ((L0621Lo i).toQ : ℝ) ≤ ((L0621Wq i).toQ : ℝ) := by
  intro i
  have h : (L0621Cq i).toQ - (L0621Lo i).toQ ≤ (L0621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0621Hwhi : ∀ i, ((L0621Hi i).toQ : ℝ) - ((L0621Cq i).toQ : ℝ) ≤ ((L0621Wq i).toQ : ℝ) := by
  intro i
  have h : (L0621Hi i).toQ - (L0621Cq i).toQ ≤ (L0621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0621Ctx : NLCtx L0621Cert :=
  mkCtx L0621Cert L0621Hlo L0621Hhi L0621Hwlo L0621Hwhi

/-- **The packed terminal accepts `L0621`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0621Term : pCheckTerm L0621W L0621Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0621TermPos : ∀ x ∈ L0621Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0621Ctx) L0621W_le L0621W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0621Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0621Shape pshapes_len)
    L0621Shape hpos hfoldPS L0621Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0621Bank {x : Fin 6 → ℝ} (hx : x ∈ L0621Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0621TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0622 -/

def L0622Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0622Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0622Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0622Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0622Cert : NLICert6 := mkRad2Cert L0622Lo L0622Hi L0622Cq L0622Wq

def L0622W : Fin 6 → PInt := rad2W L0622Cert

theorem L0622W_le : ∀ i, (L0622Cert.wq i).toQ ≤ (L0622W i).toQ := rad2W_le _

theorem L0622W_nonneg : ∀ i, 0 ≤ (L0622Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0622Wq i).toQ := by fin_cases i <;> norm_num [L0622Wq, QR.toQ]
  exact h

theorem L0622Shape : L0622Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0622Hlo : ∀ i, ((L0622Lo i).toQ : ℝ) ≤ ((L0622Cq i).toQ : ℝ) := by
  intro i
  have h : (L0622Lo i).toQ ≤ (L0622Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0622Hhi : ∀ i, ((L0622Cq i).toQ : ℝ) ≤ ((L0622Hi i).toQ : ℝ) := by
  intro i
  have h : (L0622Cq i).toQ ≤ (L0622Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0622Hwlo : ∀ i, ((L0622Cq i).toQ : ℝ) - ((L0622Lo i).toQ : ℝ) ≤ ((L0622Wq i).toQ : ℝ) := by
  intro i
  have h : (L0622Cq i).toQ - (L0622Lo i).toQ ≤ (L0622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0622Hwhi : ∀ i, ((L0622Hi i).toQ : ℝ) - ((L0622Cq i).toQ : ℝ) ≤ ((L0622Wq i).toQ : ℝ) := by
  intro i
  have h : (L0622Hi i).toQ - (L0622Cq i).toQ ≤ (L0622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0622Ctx : NLCtx L0622Cert :=
  mkCtx L0622Cert L0622Hlo L0622Hhi L0622Hwlo L0622Hwhi

/-- **The packed terminal accepts `L0622`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0622Term : pCheckTerm L0622W L0622Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0622TermPos : ∀ x ∈ L0622Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0622Ctx) L0622W_le L0622W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0622Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0622Shape pshapes_len)
    L0622Shape hpos hfoldPS L0622Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0622Bank {x : Fin 6 → ℝ} (hx : x ∈ L0622Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0622TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0623 -/

def L0623Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0623Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0623Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0623Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0623Cert : NLICert6 := mkRad2Cert L0623Lo L0623Hi L0623Cq L0623Wq

def L0623W : Fin 6 → PInt := rad2W L0623Cert

theorem L0623W_le : ∀ i, (L0623Cert.wq i).toQ ≤ (L0623W i).toQ := rad2W_le _

theorem L0623W_nonneg : ∀ i, 0 ≤ (L0623Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0623Wq i).toQ := by fin_cases i <;> norm_num [L0623Wq, QR.toQ]
  exact h

theorem L0623Shape : L0623Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0623Hlo : ∀ i, ((L0623Lo i).toQ : ℝ) ≤ ((L0623Cq i).toQ : ℝ) := by
  intro i
  have h : (L0623Lo i).toQ ≤ (L0623Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0623Hhi : ∀ i, ((L0623Cq i).toQ : ℝ) ≤ ((L0623Hi i).toQ : ℝ) := by
  intro i
  have h : (L0623Cq i).toQ ≤ (L0623Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0623Hwlo : ∀ i, ((L0623Cq i).toQ : ℝ) - ((L0623Lo i).toQ : ℝ) ≤ ((L0623Wq i).toQ : ℝ) := by
  intro i
  have h : (L0623Cq i).toQ - (L0623Lo i).toQ ≤ (L0623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0623Hwhi : ∀ i, ((L0623Hi i).toQ : ℝ) - ((L0623Cq i).toQ : ℝ) ≤ ((L0623Wq i).toQ : ℝ) := by
  intro i
  have h : (L0623Hi i).toQ - (L0623Cq i).toQ ≤ (L0623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0623Ctx : NLCtx L0623Cert :=
  mkCtx L0623Cert L0623Hlo L0623Hhi L0623Hwlo L0623Hwhi

/-- **The packed terminal accepts `L0623`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0623Term : pCheckTerm L0623W L0623Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0623TermPos : ∀ x ∈ L0623Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0623Ctx) L0623W_le L0623W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0623Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0623Shape pshapes_len)
    L0623Shape hpos hfoldPS L0623Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0623Bank {x : Fin 6 → ℝ} (hx : x ∈ L0623Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0623TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
