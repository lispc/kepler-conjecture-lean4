/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_163 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2608 -/

def L2608Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2608Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2608Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2608Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2608Cert : NLICert6 := mkRad2Cert L2608Lo L2608Hi L2608Cq L2608Wq

def L2608W : Fin 6 → PInt := rad2W L2608Cert

theorem L2608W_le : ∀ i, (L2608Cert.wq i).toQ ≤ (L2608W i).toQ := rad2W_le _

theorem L2608W_nonneg : ∀ i, 0 ≤ (L2608Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2608Wq i).toQ := by fin_cases i <;> norm_num [L2608Wq, QR.toQ]
  exact h

theorem L2608Shape : L2608Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2608Hlo : ∀ i, ((L2608Lo i).toQ : ℝ) ≤ ((L2608Cq i).toQ : ℝ) := by
  intro i
  have h : (L2608Lo i).toQ ≤ (L2608Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2608Hhi : ∀ i, ((L2608Cq i).toQ : ℝ) ≤ ((L2608Hi i).toQ : ℝ) := by
  intro i
  have h : (L2608Cq i).toQ ≤ (L2608Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2608Hwlo : ∀ i, ((L2608Cq i).toQ : ℝ) - ((L2608Lo i).toQ : ℝ) ≤ ((L2608Wq i).toQ : ℝ) := by
  intro i
  have h : (L2608Cq i).toQ - (L2608Lo i).toQ ≤ (L2608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2608Hwhi : ∀ i, ((L2608Hi i).toQ : ℝ) - ((L2608Cq i).toQ : ℝ) ≤ ((L2608Wq i).toQ : ℝ) := by
  intro i
  have h : (L2608Hi i).toQ - (L2608Cq i).toQ ≤ (L2608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2608Ctx : NLCtx L2608Cert :=
  mkCtx L2608Cert L2608Hlo L2608Hhi L2608Hwlo L2608Hwhi

/-- **The packed terminal accepts `L2608`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2608Term : pCheckTerm L2608W L2608Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2608TermPos : ∀ x ∈ L2608Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2608Ctx) L2608W_le L2608W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2608Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2608Shape pshapes_len)
    L2608Shape hpos hfoldPS L2608Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2608Bank {x : Fin 6 → ℝ} (hx : x ∈ L2608Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2608TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2609 -/

def L2609Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2609Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2609Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2609Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2609Cert : NLICert6 := mkRad2Cert L2609Lo L2609Hi L2609Cq L2609Wq

def L2609W : Fin 6 → PInt := rad2W L2609Cert

theorem L2609W_le : ∀ i, (L2609Cert.wq i).toQ ≤ (L2609W i).toQ := rad2W_le _

theorem L2609W_nonneg : ∀ i, 0 ≤ (L2609Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2609Wq i).toQ := by fin_cases i <;> norm_num [L2609Wq, QR.toQ]
  exact h

theorem L2609Shape : L2609Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2609Hlo : ∀ i, ((L2609Lo i).toQ : ℝ) ≤ ((L2609Cq i).toQ : ℝ) := by
  intro i
  have h : (L2609Lo i).toQ ≤ (L2609Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2609Hhi : ∀ i, ((L2609Cq i).toQ : ℝ) ≤ ((L2609Hi i).toQ : ℝ) := by
  intro i
  have h : (L2609Cq i).toQ ≤ (L2609Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2609Hwlo : ∀ i, ((L2609Cq i).toQ : ℝ) - ((L2609Lo i).toQ : ℝ) ≤ ((L2609Wq i).toQ : ℝ) := by
  intro i
  have h : (L2609Cq i).toQ - (L2609Lo i).toQ ≤ (L2609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2609Hwhi : ∀ i, ((L2609Hi i).toQ : ℝ) - ((L2609Cq i).toQ : ℝ) ≤ ((L2609Wq i).toQ : ℝ) := by
  intro i
  have h : (L2609Hi i).toQ - (L2609Cq i).toQ ≤ (L2609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2609Ctx : NLCtx L2609Cert :=
  mkCtx L2609Cert L2609Hlo L2609Hhi L2609Hwlo L2609Hwhi

/-- **The packed terminal accepts `L2609`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2609Term : pCheckTerm L2609W L2609Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2609TermPos : ∀ x ∈ L2609Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2609Ctx) L2609W_le L2609W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2609Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2609Shape pshapes_len)
    L2609Shape hpos hfoldPS L2609Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2609Bank {x : Fin 6 → ℝ} (hx : x ∈ L2609Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2609TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2610 -/

def L2610Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2610Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2610Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2610Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2610Cert : NLICert6 := mkRad2Cert L2610Lo L2610Hi L2610Cq L2610Wq

def L2610W : Fin 6 → PInt := rad2W L2610Cert

theorem L2610W_le : ∀ i, (L2610Cert.wq i).toQ ≤ (L2610W i).toQ := rad2W_le _

theorem L2610W_nonneg : ∀ i, 0 ≤ (L2610Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2610Wq i).toQ := by fin_cases i <;> norm_num [L2610Wq, QR.toQ]
  exact h

theorem L2610Shape : L2610Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2610Hlo : ∀ i, ((L2610Lo i).toQ : ℝ) ≤ ((L2610Cq i).toQ : ℝ) := by
  intro i
  have h : (L2610Lo i).toQ ≤ (L2610Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2610Hhi : ∀ i, ((L2610Cq i).toQ : ℝ) ≤ ((L2610Hi i).toQ : ℝ) := by
  intro i
  have h : (L2610Cq i).toQ ≤ (L2610Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2610Hwlo : ∀ i, ((L2610Cq i).toQ : ℝ) - ((L2610Lo i).toQ : ℝ) ≤ ((L2610Wq i).toQ : ℝ) := by
  intro i
  have h : (L2610Cq i).toQ - (L2610Lo i).toQ ≤ (L2610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2610Hwhi : ∀ i, ((L2610Hi i).toQ : ℝ) - ((L2610Cq i).toQ : ℝ) ≤ ((L2610Wq i).toQ : ℝ) := by
  intro i
  have h : (L2610Hi i).toQ - (L2610Cq i).toQ ≤ (L2610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2610Ctx : NLCtx L2610Cert :=
  mkCtx L2610Cert L2610Hlo L2610Hhi L2610Hwlo L2610Hwhi

/-- **The packed terminal accepts `L2610`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2610Term : pCheckTerm L2610W L2610Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2610TermPos : ∀ x ∈ L2610Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2610Ctx) L2610W_le L2610W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2610Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2610Shape pshapes_len)
    L2610Shape hpos hfoldPS L2610Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2610Bank {x : Fin 6 → ℝ} (hx : x ∈ L2610Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2610TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2611 -/

def L2611Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2611Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2611Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2611Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2611Cert : NLICert6 := mkRad2Cert L2611Lo L2611Hi L2611Cq L2611Wq

def L2611W : Fin 6 → PInt := rad2W L2611Cert

theorem L2611W_le : ∀ i, (L2611Cert.wq i).toQ ≤ (L2611W i).toQ := rad2W_le _

theorem L2611W_nonneg : ∀ i, 0 ≤ (L2611Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2611Wq i).toQ := by fin_cases i <;> norm_num [L2611Wq, QR.toQ]
  exact h

theorem L2611Shape : L2611Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2611Hlo : ∀ i, ((L2611Lo i).toQ : ℝ) ≤ ((L2611Cq i).toQ : ℝ) := by
  intro i
  have h : (L2611Lo i).toQ ≤ (L2611Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2611Hhi : ∀ i, ((L2611Cq i).toQ : ℝ) ≤ ((L2611Hi i).toQ : ℝ) := by
  intro i
  have h : (L2611Cq i).toQ ≤ (L2611Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2611Hwlo : ∀ i, ((L2611Cq i).toQ : ℝ) - ((L2611Lo i).toQ : ℝ) ≤ ((L2611Wq i).toQ : ℝ) := by
  intro i
  have h : (L2611Cq i).toQ - (L2611Lo i).toQ ≤ (L2611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2611Hwhi : ∀ i, ((L2611Hi i).toQ : ℝ) - ((L2611Cq i).toQ : ℝ) ≤ ((L2611Wq i).toQ : ℝ) := by
  intro i
  have h : (L2611Hi i).toQ - (L2611Cq i).toQ ≤ (L2611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2611Ctx : NLCtx L2611Cert :=
  mkCtx L2611Cert L2611Hlo L2611Hhi L2611Hwlo L2611Hwhi

/-- **The packed terminal accepts `L2611`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2611Term : pCheckTerm L2611W L2611Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2611TermPos : ∀ x ∈ L2611Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2611Ctx) L2611W_le L2611W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2611Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2611Shape pshapes_len)
    L2611Shape hpos hfoldPS L2611Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2611Bank {x : Fin 6 → ℝ} (hx : x ∈ L2611Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2611TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2612 -/

def L2612Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2612Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2612Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L2612Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2612Cert : NLICert6 := mkRad2Cert L2612Lo L2612Hi L2612Cq L2612Wq

def L2612W : Fin 6 → PInt := rad2W L2612Cert

theorem L2612W_le : ∀ i, (L2612Cert.wq i).toQ ≤ (L2612W i).toQ := rad2W_le _

theorem L2612W_nonneg : ∀ i, 0 ≤ (L2612Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2612Wq i).toQ := by fin_cases i <;> norm_num [L2612Wq, QR.toQ]
  exact h

theorem L2612Shape : L2612Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2612Hlo : ∀ i, ((L2612Lo i).toQ : ℝ) ≤ ((L2612Cq i).toQ : ℝ) := by
  intro i
  have h : (L2612Lo i).toQ ≤ (L2612Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2612Hhi : ∀ i, ((L2612Cq i).toQ : ℝ) ≤ ((L2612Hi i).toQ : ℝ) := by
  intro i
  have h : (L2612Cq i).toQ ≤ (L2612Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2612Hwlo : ∀ i, ((L2612Cq i).toQ : ℝ) - ((L2612Lo i).toQ : ℝ) ≤ ((L2612Wq i).toQ : ℝ) := by
  intro i
  have h : (L2612Cq i).toQ - (L2612Lo i).toQ ≤ (L2612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2612Hwhi : ∀ i, ((L2612Hi i).toQ : ℝ) - ((L2612Cq i).toQ : ℝ) ≤ ((L2612Wq i).toQ : ℝ) := by
  intro i
  have h : (L2612Hi i).toQ - (L2612Cq i).toQ ≤ (L2612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2612Ctx : NLCtx L2612Cert :=
  mkCtx L2612Cert L2612Hlo L2612Hhi L2612Hwlo L2612Hwhi

/-- **The packed terminal accepts `L2612`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2612Term : pCheckTerm L2612W L2612Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2612TermPos : ∀ x ∈ L2612Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2612Ctx) L2612W_le L2612W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2612Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2612Shape pshapes_len)
    L2612Shape hpos hfoldPS L2612Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2612Bank {x : Fin 6 → ℝ} (hx : x ∈ L2612Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2612TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2613 -/

def L2613Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2613Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2613Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2613Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2613Cert : NLICert6 := mkRad2Cert L2613Lo L2613Hi L2613Cq L2613Wq

def L2613W : Fin 6 → PInt := rad2W L2613Cert

theorem L2613W_le : ∀ i, (L2613Cert.wq i).toQ ≤ (L2613W i).toQ := rad2W_le _

theorem L2613W_nonneg : ∀ i, 0 ≤ (L2613Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2613Wq i).toQ := by fin_cases i <;> norm_num [L2613Wq, QR.toQ]
  exact h

theorem L2613Shape : L2613Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2613Hlo : ∀ i, ((L2613Lo i).toQ : ℝ) ≤ ((L2613Cq i).toQ : ℝ) := by
  intro i
  have h : (L2613Lo i).toQ ≤ (L2613Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2613Hhi : ∀ i, ((L2613Cq i).toQ : ℝ) ≤ ((L2613Hi i).toQ : ℝ) := by
  intro i
  have h : (L2613Cq i).toQ ≤ (L2613Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2613Hwlo : ∀ i, ((L2613Cq i).toQ : ℝ) - ((L2613Lo i).toQ : ℝ) ≤ ((L2613Wq i).toQ : ℝ) := by
  intro i
  have h : (L2613Cq i).toQ - (L2613Lo i).toQ ≤ (L2613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2613Hwhi : ∀ i, ((L2613Hi i).toQ : ℝ) - ((L2613Cq i).toQ : ℝ) ≤ ((L2613Wq i).toQ : ℝ) := by
  intro i
  have h : (L2613Hi i).toQ - (L2613Cq i).toQ ≤ (L2613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2613Ctx : NLCtx L2613Cert :=
  mkCtx L2613Cert L2613Hlo L2613Hhi L2613Hwlo L2613Hwhi

/-- **The packed terminal accepts `L2613`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2613Term : pCheckTerm L2613W L2613Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2613TermPos : ∀ x ∈ L2613Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2613Ctx) L2613W_le L2613W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2613Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2613Shape pshapes_len)
    L2613Shape hpos hfoldPS L2613Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2613Bank {x : Fin 6 → ℝ} (hx : x ∈ L2613Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2613TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2614 -/

def L2614Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2614Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2614Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2614Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2614Cert : NLICert6 := mkRad2Cert L2614Lo L2614Hi L2614Cq L2614Wq

def L2614W : Fin 6 → PInt := rad2W L2614Cert

theorem L2614W_le : ∀ i, (L2614Cert.wq i).toQ ≤ (L2614W i).toQ := rad2W_le _

theorem L2614W_nonneg : ∀ i, 0 ≤ (L2614Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2614Wq i).toQ := by fin_cases i <;> norm_num [L2614Wq, QR.toQ]
  exact h

theorem L2614Shape : L2614Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2614Hlo : ∀ i, ((L2614Lo i).toQ : ℝ) ≤ ((L2614Cq i).toQ : ℝ) := by
  intro i
  have h : (L2614Lo i).toQ ≤ (L2614Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2614Hhi : ∀ i, ((L2614Cq i).toQ : ℝ) ≤ ((L2614Hi i).toQ : ℝ) := by
  intro i
  have h : (L2614Cq i).toQ ≤ (L2614Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2614Hwlo : ∀ i, ((L2614Cq i).toQ : ℝ) - ((L2614Lo i).toQ : ℝ) ≤ ((L2614Wq i).toQ : ℝ) := by
  intro i
  have h : (L2614Cq i).toQ - (L2614Lo i).toQ ≤ (L2614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2614Hwhi : ∀ i, ((L2614Hi i).toQ : ℝ) - ((L2614Cq i).toQ : ℝ) ≤ ((L2614Wq i).toQ : ℝ) := by
  intro i
  have h : (L2614Hi i).toQ - (L2614Cq i).toQ ≤ (L2614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2614Ctx : NLCtx L2614Cert :=
  mkCtx L2614Cert L2614Hlo L2614Hhi L2614Hwlo L2614Hwhi

/-- **The packed terminal accepts `L2614`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2614Term : pCheckTerm L2614W L2614Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2614TermPos : ∀ x ∈ L2614Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2614Ctx) L2614W_le L2614W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2614Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2614Shape pshapes_len)
    L2614Shape hpos hfoldPS L2614Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2614Bank {x : Fin 6 → ℝ} (hx : x ∈ L2614Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2614TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2615 -/

def L2615Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2615Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2615Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2615Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2615Cert : NLICert6 := mkRad2Cert L2615Lo L2615Hi L2615Cq L2615Wq

def L2615W : Fin 6 → PInt := rad2W L2615Cert

theorem L2615W_le : ∀ i, (L2615Cert.wq i).toQ ≤ (L2615W i).toQ := rad2W_le _

theorem L2615W_nonneg : ∀ i, 0 ≤ (L2615Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2615Wq i).toQ := by fin_cases i <;> norm_num [L2615Wq, QR.toQ]
  exact h

theorem L2615Shape : L2615Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2615Hlo : ∀ i, ((L2615Lo i).toQ : ℝ) ≤ ((L2615Cq i).toQ : ℝ) := by
  intro i
  have h : (L2615Lo i).toQ ≤ (L2615Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2615Hhi : ∀ i, ((L2615Cq i).toQ : ℝ) ≤ ((L2615Hi i).toQ : ℝ) := by
  intro i
  have h : (L2615Cq i).toQ ≤ (L2615Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2615Hwlo : ∀ i, ((L2615Cq i).toQ : ℝ) - ((L2615Lo i).toQ : ℝ) ≤ ((L2615Wq i).toQ : ℝ) := by
  intro i
  have h : (L2615Cq i).toQ - (L2615Lo i).toQ ≤ (L2615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2615Hwhi : ∀ i, ((L2615Hi i).toQ : ℝ) - ((L2615Cq i).toQ : ℝ) ≤ ((L2615Wq i).toQ : ℝ) := by
  intro i
  have h : (L2615Hi i).toQ - (L2615Cq i).toQ ≤ (L2615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2615Ctx : NLCtx L2615Cert :=
  mkCtx L2615Cert L2615Hlo L2615Hhi L2615Hwlo L2615Hwhi

/-- **The packed terminal accepts `L2615`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2615Term : pCheckTerm L2615W L2615Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2615TermPos : ∀ x ∈ L2615Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2615Ctx) L2615W_le L2615W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2615Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2615Shape pshapes_len)
    L2615Shape hpos hfoldPS L2615Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2615Bank {x : Fin 6 → ℝ} (hx : x ∈ L2615Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2615TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2616 -/

def L2616Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2616Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2616Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2616Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2616Cert : NLICert6 := mkRad2Cert L2616Lo L2616Hi L2616Cq L2616Wq

def L2616W : Fin 6 → PInt := rad2W L2616Cert

theorem L2616W_le : ∀ i, (L2616Cert.wq i).toQ ≤ (L2616W i).toQ := rad2W_le _

theorem L2616W_nonneg : ∀ i, 0 ≤ (L2616Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2616Wq i).toQ := by fin_cases i <;> norm_num [L2616Wq, QR.toQ]
  exact h

theorem L2616Shape : L2616Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2616Hlo : ∀ i, ((L2616Lo i).toQ : ℝ) ≤ ((L2616Cq i).toQ : ℝ) := by
  intro i
  have h : (L2616Lo i).toQ ≤ (L2616Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2616Hhi : ∀ i, ((L2616Cq i).toQ : ℝ) ≤ ((L2616Hi i).toQ : ℝ) := by
  intro i
  have h : (L2616Cq i).toQ ≤ (L2616Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2616Hwlo : ∀ i, ((L2616Cq i).toQ : ℝ) - ((L2616Lo i).toQ : ℝ) ≤ ((L2616Wq i).toQ : ℝ) := by
  intro i
  have h : (L2616Cq i).toQ - (L2616Lo i).toQ ≤ (L2616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2616Hwhi : ∀ i, ((L2616Hi i).toQ : ℝ) - ((L2616Cq i).toQ : ℝ) ≤ ((L2616Wq i).toQ : ℝ) := by
  intro i
  have h : (L2616Hi i).toQ - (L2616Cq i).toQ ≤ (L2616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2616Ctx : NLCtx L2616Cert :=
  mkCtx L2616Cert L2616Hlo L2616Hhi L2616Hwlo L2616Hwhi

/-- **The packed terminal accepts `L2616`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2616Term : pCheckTerm L2616W L2616Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2616TermPos : ∀ x ∈ L2616Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2616Ctx) L2616W_le L2616W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2616Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2616Shape pshapes_len)
    L2616Shape hpos hfoldPS L2616Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2616Bank {x : Fin 6 → ℝ} (hx : x ∈ L2616Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2616TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2617 -/

def L2617Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2617Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2617Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2617Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2617Cert : NLICert6 := mkRad2Cert L2617Lo L2617Hi L2617Cq L2617Wq

def L2617W : Fin 6 → PInt := rad2W L2617Cert

theorem L2617W_le : ∀ i, (L2617Cert.wq i).toQ ≤ (L2617W i).toQ := rad2W_le _

theorem L2617W_nonneg : ∀ i, 0 ≤ (L2617Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2617Wq i).toQ := by fin_cases i <;> norm_num [L2617Wq, QR.toQ]
  exact h

theorem L2617Shape : L2617Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2617Hlo : ∀ i, ((L2617Lo i).toQ : ℝ) ≤ ((L2617Cq i).toQ : ℝ) := by
  intro i
  have h : (L2617Lo i).toQ ≤ (L2617Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2617Hhi : ∀ i, ((L2617Cq i).toQ : ℝ) ≤ ((L2617Hi i).toQ : ℝ) := by
  intro i
  have h : (L2617Cq i).toQ ≤ (L2617Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2617Hwlo : ∀ i, ((L2617Cq i).toQ : ℝ) - ((L2617Lo i).toQ : ℝ) ≤ ((L2617Wq i).toQ : ℝ) := by
  intro i
  have h : (L2617Cq i).toQ - (L2617Lo i).toQ ≤ (L2617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2617Hwhi : ∀ i, ((L2617Hi i).toQ : ℝ) - ((L2617Cq i).toQ : ℝ) ≤ ((L2617Wq i).toQ : ℝ) := by
  intro i
  have h : (L2617Hi i).toQ - (L2617Cq i).toQ ≤ (L2617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2617Ctx : NLCtx L2617Cert :=
  mkCtx L2617Cert L2617Hlo L2617Hhi L2617Hwlo L2617Hwhi

/-- **The packed terminal accepts `L2617`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2617Term : pCheckTerm L2617W L2617Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2617TermPos : ∀ x ∈ L2617Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2617Ctx) L2617W_le L2617W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2617Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2617Shape pshapes_len)
    L2617Shape hpos hfoldPS L2617Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2617Bank {x : Fin 6 → ℝ} (hx : x ∈ L2617Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2617TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2618 -/

def L2618Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2618Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2618Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2618Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2618Cert : NLICert6 := mkRad2Cert L2618Lo L2618Hi L2618Cq L2618Wq

def L2618W : Fin 6 → PInt := rad2W L2618Cert

theorem L2618W_le : ∀ i, (L2618Cert.wq i).toQ ≤ (L2618W i).toQ := rad2W_le _

theorem L2618W_nonneg : ∀ i, 0 ≤ (L2618Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2618Wq i).toQ := by fin_cases i <;> norm_num [L2618Wq, QR.toQ]
  exact h

theorem L2618Shape : L2618Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2618Hlo : ∀ i, ((L2618Lo i).toQ : ℝ) ≤ ((L2618Cq i).toQ : ℝ) := by
  intro i
  have h : (L2618Lo i).toQ ≤ (L2618Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2618Hhi : ∀ i, ((L2618Cq i).toQ : ℝ) ≤ ((L2618Hi i).toQ : ℝ) := by
  intro i
  have h : (L2618Cq i).toQ ≤ (L2618Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2618Hwlo : ∀ i, ((L2618Cq i).toQ : ℝ) - ((L2618Lo i).toQ : ℝ) ≤ ((L2618Wq i).toQ : ℝ) := by
  intro i
  have h : (L2618Cq i).toQ - (L2618Lo i).toQ ≤ (L2618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2618Hwhi : ∀ i, ((L2618Hi i).toQ : ℝ) - ((L2618Cq i).toQ : ℝ) ≤ ((L2618Wq i).toQ : ℝ) := by
  intro i
  have h : (L2618Hi i).toQ - (L2618Cq i).toQ ≤ (L2618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2618Ctx : NLCtx L2618Cert :=
  mkCtx L2618Cert L2618Hlo L2618Hhi L2618Hwlo L2618Hwhi

/-- **The packed terminal accepts `L2618`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2618Term : pCheckTerm L2618W L2618Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2618TermPos : ∀ x ∈ L2618Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2618Ctx) L2618W_le L2618W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2618Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2618Shape pshapes_len)
    L2618Shape hpos hfoldPS L2618Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2618Bank {x : Fin 6 → ℝ} (hx : x ∈ L2618Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2618TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2619 -/

def L2619Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2619Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2619Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L2619Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2619Cert : NLICert6 := mkRad2Cert L2619Lo L2619Hi L2619Cq L2619Wq

def L2619W : Fin 6 → PInt := rad2W L2619Cert

theorem L2619W_le : ∀ i, (L2619Cert.wq i).toQ ≤ (L2619W i).toQ := rad2W_le _

theorem L2619W_nonneg : ∀ i, 0 ≤ (L2619Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2619Wq i).toQ := by fin_cases i <;> norm_num [L2619Wq, QR.toQ]
  exact h

theorem L2619Shape : L2619Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2619Hlo : ∀ i, ((L2619Lo i).toQ : ℝ) ≤ ((L2619Cq i).toQ : ℝ) := by
  intro i
  have h : (L2619Lo i).toQ ≤ (L2619Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2619Hhi : ∀ i, ((L2619Cq i).toQ : ℝ) ≤ ((L2619Hi i).toQ : ℝ) := by
  intro i
  have h : (L2619Cq i).toQ ≤ (L2619Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2619Hwlo : ∀ i, ((L2619Cq i).toQ : ℝ) - ((L2619Lo i).toQ : ℝ) ≤ ((L2619Wq i).toQ : ℝ) := by
  intro i
  have h : (L2619Cq i).toQ - (L2619Lo i).toQ ≤ (L2619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2619Hwhi : ∀ i, ((L2619Hi i).toQ : ℝ) - ((L2619Cq i).toQ : ℝ) ≤ ((L2619Wq i).toQ : ℝ) := by
  intro i
  have h : (L2619Hi i).toQ - (L2619Cq i).toQ ≤ (L2619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2619Ctx : NLCtx L2619Cert :=
  mkCtx L2619Cert L2619Hlo L2619Hhi L2619Hwlo L2619Hwhi

/-- **The packed terminal accepts `L2619`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2619Term : pCheckTerm L2619W L2619Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2619TermPos : ∀ x ∈ L2619Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2619Ctx) L2619W_le L2619W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2619Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2619Shape pshapes_len)
    L2619Shape hpos hfoldPS L2619Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2619Bank {x : Fin 6 → ℝ} (hx : x ∈ L2619Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2619TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2620 -/

def L2620Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2620Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2620Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2620Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2620Cert : NLICert6 := mkRad2Cert L2620Lo L2620Hi L2620Cq L2620Wq

def L2620W : Fin 6 → PInt := rad2W L2620Cert

theorem L2620W_le : ∀ i, (L2620Cert.wq i).toQ ≤ (L2620W i).toQ := rad2W_le _

theorem L2620W_nonneg : ∀ i, 0 ≤ (L2620Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2620Wq i).toQ := by fin_cases i <;> norm_num [L2620Wq, QR.toQ]
  exact h

theorem L2620Shape : L2620Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2620Hlo : ∀ i, ((L2620Lo i).toQ : ℝ) ≤ ((L2620Cq i).toQ : ℝ) := by
  intro i
  have h : (L2620Lo i).toQ ≤ (L2620Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2620Hhi : ∀ i, ((L2620Cq i).toQ : ℝ) ≤ ((L2620Hi i).toQ : ℝ) := by
  intro i
  have h : (L2620Cq i).toQ ≤ (L2620Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2620Hwlo : ∀ i, ((L2620Cq i).toQ : ℝ) - ((L2620Lo i).toQ : ℝ) ≤ ((L2620Wq i).toQ : ℝ) := by
  intro i
  have h : (L2620Cq i).toQ - (L2620Lo i).toQ ≤ (L2620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2620Hwhi : ∀ i, ((L2620Hi i).toQ : ℝ) - ((L2620Cq i).toQ : ℝ) ≤ ((L2620Wq i).toQ : ℝ) := by
  intro i
  have h : (L2620Hi i).toQ - (L2620Cq i).toQ ≤ (L2620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2620Ctx : NLCtx L2620Cert :=
  mkCtx L2620Cert L2620Hlo L2620Hhi L2620Hwlo L2620Hwhi

/-- **The packed terminal accepts `L2620`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2620Term : pCheckTerm L2620W L2620Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2620TermPos : ∀ x ∈ L2620Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2620Ctx) L2620W_le L2620W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2620Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2620Shape pshapes_len)
    L2620Shape hpos hfoldPS L2620Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2620Bank {x : Fin 6 → ℝ} (hx : x ∈ L2620Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2620TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2621 -/

def L2621Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2621Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2621Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2621Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2621Cert : NLICert6 := mkRad2Cert L2621Lo L2621Hi L2621Cq L2621Wq

def L2621W : Fin 6 → PInt := rad2W L2621Cert

theorem L2621W_le : ∀ i, (L2621Cert.wq i).toQ ≤ (L2621W i).toQ := rad2W_le _

theorem L2621W_nonneg : ∀ i, 0 ≤ (L2621Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2621Wq i).toQ := by fin_cases i <;> norm_num [L2621Wq, QR.toQ]
  exact h

theorem L2621Shape : L2621Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2621Hlo : ∀ i, ((L2621Lo i).toQ : ℝ) ≤ ((L2621Cq i).toQ : ℝ) := by
  intro i
  have h : (L2621Lo i).toQ ≤ (L2621Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2621Hhi : ∀ i, ((L2621Cq i).toQ : ℝ) ≤ ((L2621Hi i).toQ : ℝ) := by
  intro i
  have h : (L2621Cq i).toQ ≤ (L2621Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2621Hwlo : ∀ i, ((L2621Cq i).toQ : ℝ) - ((L2621Lo i).toQ : ℝ) ≤ ((L2621Wq i).toQ : ℝ) := by
  intro i
  have h : (L2621Cq i).toQ - (L2621Lo i).toQ ≤ (L2621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2621Hwhi : ∀ i, ((L2621Hi i).toQ : ℝ) - ((L2621Cq i).toQ : ℝ) ≤ ((L2621Wq i).toQ : ℝ) := by
  intro i
  have h : (L2621Hi i).toQ - (L2621Cq i).toQ ≤ (L2621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2621Ctx : NLCtx L2621Cert :=
  mkCtx L2621Cert L2621Hlo L2621Hhi L2621Hwlo L2621Hwhi

/-- **The packed terminal accepts `L2621`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2621Term : pCheckTerm L2621W L2621Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2621TermPos : ∀ x ∈ L2621Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2621Ctx) L2621W_le L2621W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2621Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2621Shape pshapes_len)
    L2621Shape hpos hfoldPS L2621Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2621Bank {x : Fin 6 → ℝ} (hx : x ∈ L2621Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2621TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2622 -/

def L2622Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2622Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2622Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2622Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2622Cert : NLICert6 := mkRad2Cert L2622Lo L2622Hi L2622Cq L2622Wq

def L2622W : Fin 6 → PInt := rad2W L2622Cert

theorem L2622W_le : ∀ i, (L2622Cert.wq i).toQ ≤ (L2622W i).toQ := rad2W_le _

theorem L2622W_nonneg : ∀ i, 0 ≤ (L2622Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2622Wq i).toQ := by fin_cases i <;> norm_num [L2622Wq, QR.toQ]
  exact h

theorem L2622Shape : L2622Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2622Hlo : ∀ i, ((L2622Lo i).toQ : ℝ) ≤ ((L2622Cq i).toQ : ℝ) := by
  intro i
  have h : (L2622Lo i).toQ ≤ (L2622Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2622Hhi : ∀ i, ((L2622Cq i).toQ : ℝ) ≤ ((L2622Hi i).toQ : ℝ) := by
  intro i
  have h : (L2622Cq i).toQ ≤ (L2622Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2622Hwlo : ∀ i, ((L2622Cq i).toQ : ℝ) - ((L2622Lo i).toQ : ℝ) ≤ ((L2622Wq i).toQ : ℝ) := by
  intro i
  have h : (L2622Cq i).toQ - (L2622Lo i).toQ ≤ (L2622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2622Hwhi : ∀ i, ((L2622Hi i).toQ : ℝ) - ((L2622Cq i).toQ : ℝ) ≤ ((L2622Wq i).toQ : ℝ) := by
  intro i
  have h : (L2622Hi i).toQ - (L2622Cq i).toQ ≤ (L2622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2622Ctx : NLCtx L2622Cert :=
  mkCtx L2622Cert L2622Hlo L2622Hhi L2622Hwlo L2622Hwhi

/-- **The packed terminal accepts `L2622`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2622Term : pCheckTerm L2622W L2622Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2622TermPos : ∀ x ∈ L2622Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2622Ctx) L2622W_le L2622W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2622Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2622Shape pshapes_len)
    L2622Shape hpos hfoldPS L2622Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2622Bank {x : Fin 6 → ℝ} (hx : x ∈ L2622Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2622TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2623 -/

def L2623Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2623Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2623Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2623Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2623Cert : NLICert6 := mkRad2Cert L2623Lo L2623Hi L2623Cq L2623Wq

def L2623W : Fin 6 → PInt := rad2W L2623Cert

theorem L2623W_le : ∀ i, (L2623Cert.wq i).toQ ≤ (L2623W i).toQ := rad2W_le _

theorem L2623W_nonneg : ∀ i, 0 ≤ (L2623Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2623Wq i).toQ := by fin_cases i <;> norm_num [L2623Wq, QR.toQ]
  exact h

theorem L2623Shape : L2623Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2623Hlo : ∀ i, ((L2623Lo i).toQ : ℝ) ≤ ((L2623Cq i).toQ : ℝ) := by
  intro i
  have h : (L2623Lo i).toQ ≤ (L2623Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2623Hhi : ∀ i, ((L2623Cq i).toQ : ℝ) ≤ ((L2623Hi i).toQ : ℝ) := by
  intro i
  have h : (L2623Cq i).toQ ≤ (L2623Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2623Hwlo : ∀ i, ((L2623Cq i).toQ : ℝ) - ((L2623Lo i).toQ : ℝ) ≤ ((L2623Wq i).toQ : ℝ) := by
  intro i
  have h : (L2623Cq i).toQ - (L2623Lo i).toQ ≤ (L2623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2623Hwhi : ∀ i, ((L2623Hi i).toQ : ℝ) - ((L2623Cq i).toQ : ℝ) ≤ ((L2623Wq i).toQ : ℝ) := by
  intro i
  have h : (L2623Hi i).toQ - (L2623Cq i).toQ ≤ (L2623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2623Ctx : NLCtx L2623Cert :=
  mkCtx L2623Cert L2623Hlo L2623Hhi L2623Hwlo L2623Hwhi

/-- **The packed terminal accepts `L2623`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2623Term : pCheckTerm L2623W L2623Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2623TermPos : ∀ x ∈ L2623Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2623Ctx) L2623W_le L2623W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2623Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2623Shape pshapes_len)
    L2623Shape hpos hfoldPS L2623Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2623Bank {x : Fin 6 → ℝ} (hx : x ∈ L2623Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2623TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
